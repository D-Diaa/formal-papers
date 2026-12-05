/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypoEst

/-!
# Macroscopic Hypocoercive Differentiation

This module defines the total macroscopic gradient squared `macroGradTotal`, establishes pairing
and remainder estimates for the Guo PDE right-hand side against macroscopic coordinates and
velocity weights, and differentiates the single-multiindex cross functional `macroCrossC` along
approximate Guo PDE solutions.

## Main definitions

* `MeasureTheory.macroGradTotal`: total macroscopic gradient squared summed over spatial
  multiindices up to order `m - 1`.

## Main results

* `MeasureTheory.abs_integral_guoPdeRhs_guoBasis_mul_orthog_le`: bounds the pairing of the Guo PDE
  right-hand side with a macroscopic basis function and an orthogonal velocity weight.
* `MeasureTheory.integral_macroPairing_guoPdeRhs_split`: splits and estimates the macroscopic
  pairing with the Guo PDE right-hand side.
* `MeasureTheory.hasDerivWithinAt_macroCrossC_single`: differentiates the single-multiindex
  macroscopic cross functional `macroCrossC` along an approximate Guo PDE solution.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section MacroHypoDiffHelpers

/-- Total macroscopic gradient squared summed over spatial multiindices up to order `m - 1`. -/
@[expose] noncomputable def macroGradTotal (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ torusMultiIndices d (m - 1), macroGradSq d (phasePartialDeriv α 0 H)

@[simp]
lemma macroGradTotal_def (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroGradTotal d m H =
      ∑ α ∈ torusMultiIndices d (m - 1), macroGradSq d (phasePartialDeriv α 0 H) := rfl

lemma macroGradTotal_nonneg (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ macroGradTotal d m H :=
  Finset.sum_nonneg fun α _ ↦ macroGradSq_nonneg d (phasePartialDeriv α 0 H)

lemma sq_sum_le_card_mul_sum_sq_diff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ i ∈ s, 2 * f a * f i)
          ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
        _ = (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith [sq_nonneg (f a), ih]

lemma hasPhaseNuNorm_of_le {d : ℕ} {γ : ℝ} {b : ℝ → ℝ} {k m : ℕ}
    (hkm : k ≤ m)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseNuNorm d γ b m H) :
    HasPhaseNuNorm d γ b k H := fun p hp ↦
  hh p (mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hkm))

lemma continuous_guoBasis_diff (d : ℕ) (j : Fin (d + 2)) :
    Continuous (guoBasis d j) := by
  have hsqrtM : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d v)) :=
    (contDiff_standardMaxwellian d).continuous.sqrt
  by_cases hj0 : j.1 = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    simpa [funext (guoBasis_zero d)] using hsqrtM
  · by_cases hjd : j.1 ≤ d
    · let i : Fin d := ⟨j.1 - 1, by omega⟩
      have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hj']
      have heq : guoBasis d ⟨i.1 + 1, by omega⟩ =
          fun v ↦ v i * Real.sqrt (standardMaxwellian d v) := funext (guoBasis_coord i)
      rw [heq]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul hsqrtM
    · have hj_lt : j.1 < d + 2 := j.isLt
      have hj_eq : j.1 = d + 1 := by omega
      have hj' : j = ⟨d + 1, by omega⟩ := Fin.ext hj_eq
      rw [hj']
      have heq : guoBasis d ⟨d + 1, by omega⟩ = fun v ↦
          ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
            Real.sqrt (standardMaxwellian d v) := funext (guoBasis_energy d)
      rw [heq]
      exact (((continuous_norm.pow 2).sub continuous_const).div_const _).mul hsqrtM

lemma continuous_macroCoord_diff {d : ℕ}
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : HasPhaseBoundedDerivs d 0 G) (j : Fin (d + 2)) :
    Continuous (macroCoord d j G) := by
  obtain ⟨C₀, _, hC₀⟩ := hG.2 0 0 (by simp)
  have hC₀' : ∀ x w, |G x w| ≤ C₀ := fun x w ↦ by
    simpa [phasePartialDeriv_zero_zero] using hC₀ x w
  obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
  have hζ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |guoBasis d j w|) volume :=
    integrable_abs_of_le_qM (measurable_guoBasis d j).aestronglyMeasurable hbj
  refine continuous_of_dominated
    (F := fun (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) ↦
      G x w * guoBasis d j w)
    (bound := fun w ↦ C₀ * |guoBasis d j w|) ?_ ?_ (hζ_int.const_mul C₀) ?_
  · intro x
    exact ((hG.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (measurable_guoBasis d j).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC₀' x w) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    exact (hG.1.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const

lemma continuous_finset_sum_diff {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma torus_coord_proj_any_sq_le_macroGradSq {d : ℕ} (hd : 2 ≤ d)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v)
    (k r : Fin d) (α : Fin d → ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        HasPhaseBoundedDerivs d (∑ i, α i + 2) H →
        Integrable (fun x : UnitAddTorus (Fin d) ↦
          (∫ w, w k * guoMacroProj d (phasePartialDeriv (α + Pi.single r 1) 0 H x) w * ζ w) ^ 2)
          volume ∧
        (∫ x : UnitAddTorus (Fin d),
          (∫ w, w k * guoMacroProj d (phasePartialDeriv (α + Pi.single r 1) 0 H x) w * ζ w) ^ 2)
          ≤ K * macroGradSq d (phasePartialDeriv α 0 H) := by
  let _ := hd
  let c_l : Fin (d + 2) → ℝ := fun l ↦ ∫ w, w k * guoBasis d l w * ζ w
  let K : ℝ := ((d : ℝ) + 2) * ∑ l : Fin (d + 2), (c_l l) ^ 2
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨K, hK_nn, fun {H} hh_bdd ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  let Hr := phasePartialDeriv (α + Pi.single r 1) 0 H
  have hHα_ord : 1 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ ∑ i, α i + 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    (hh_bdd.of_le hHα_ord).phasePartialDeriv_bdd α 0
  have hHr_ord :
      0 + (∑ i, (α + Pi.single r 1 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤
      ∑ i, α i + 2 := by
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    omega
  have hHr_bdd0 : HasPhaseBoundedDerivs d 0 Hr :=
    (hh_bdd.of_le hHr_ord).phasePartialDeriv_bdd (α + Pi.single r 1) 0
  have hint_l : ∀ l : Fin (d + 2),
      Integrable (fun w ↦ w k * guoBasis d l w * ζ w) volume := fun l ↦ by
    obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
    have hC_nn : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hζ_bd 0)) (qM_pos 0)
    have hCl_nn : 0 ≤ Cl := nonneg_of_mul_nonneg_left
      ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
    have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
      simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cl * C)
    have hm : AEStronglyMeasurable (fun w ↦ w k * guoBasis d l w * ζ w) volume :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
        (measurable_guoBasis d l).aestronglyMeasurable).mul hζ_m)
    refine hbase.mono' hm (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
      have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
      nlinarith [sq_nonneg (‖w‖ - 1)]
    have hq2 : qM d w * qM d w ≤ 1 * qM d w :=
      mul_le_mul_of_nonneg_right (qM_le_one w) (qM_pos w).le
    calc |w k| * |guoBasis d l w| * |ζ w|
        ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cl * qM d w) * (C * qM d w) :=
          mul_le_mul (mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity))
            (hζ_bd w) (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hCl_nn (qM_pos w).le))
      _ = (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * (qM d w * qM d w)) := by ring
      _ ≤ (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * (1 * qM d w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 (by positivity))
            (mul_nonneg (mul_nonneg (by positivity) hCl_nn) hC_nn)
      _ = (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
  have hmc_cont : ∀ l : Fin (d + 2), Continuous (macroCoord d l Hr) := fun l ↦
    continuous_macroCoord_diff hHr_bdd0 l
  have hmc_sq_int : ∀ l : Fin (d + 2),
      Integrable (fun x : UnitAddTorus (Fin d) ↦ (macroCoord d l Hr x) ^ 2) volume := fun l ↦
    ((hmc_cont l).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmc_eq_deriv : ∀ l : Fin (d + 2), ∀ x : UnitAddTorus (Fin d),
      macroCoord d l Hr x = torusOnlyDeriv r (macroCoord d l Hα) x := fun l x ↦ by
    obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
    exact macroPairing_add_single_eq_torusOnlyDeriv hh_bdd
      (measurable_guoBasis d l).aestronglyMeasurable hbl r x
  have hmc_le_grad : ∀ l : Fin (d + 2),
      (∫ x : UnitAddTorus (Fin d), (macroCoord d l Hr x) ^ 2) ≤ macroGradSq d Hα := by
    intro l
    have heq : (fun x : UnitAddTorus (Fin d) ↦ (macroCoord d l Hr x) ^ 2) =
        fun x ↦ (torusOnlyDeriv r (macroCoord d l Hα) x) ^ 2 := funext fun x ↦ by
      rw [hmc_eq_deriv l x]
    rw [heq, macroGradSq_eq_split hHα_bdd1]
    by_cases hl0 : l.1 = 0
    · obtain rfl : l = 0 := Fin.ext hl0
      have ha : (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv r (macroCoord d 0 Hα) x) ^ 2) ≤
          ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin d ↦
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ r)
      have hb_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
      have hc_nn : 0 ≤ ∑ i : Fin d,
          ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    · by_cases hld : l.1 ≤ d
      · let s : Fin d := ⟨l.1 - 1, by omega⟩
        have hl' : l = ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
        rw [hl']
        have hb1 : (∫ x : UnitAddTorus (Fin d),
              (torusOnlyDeriv r (macroCoord d ⟨s.1 + 1, by omega⟩ Hα) x) ^ 2) ≤
            ∑ j : Fin d,
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv r (macroB d Hα j) x) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin d ↦
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv r (macroB d Hα j) x) ^ 2)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ s)
        have hb2 : (∑ j : Fin d,
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv r (macroB d Hα j) x) ^ 2) ≤
            ∑ i : Fin d, ∑ j : Fin d,
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦
              ∑ j : Fin d,
                ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (Finset.mem_univ r)
        have ha_nn : 0 ≤ ∑ i : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hc_nn : 0 ≤ ∑ i : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      · have hl_lt : l.1 < d + 2 := l.isLt
        have hl_eq : l.1 = d + 1 := by omega
        have hl' : l = ⟨d + 1, by omega⟩ := Fin.ext hl_eq
        rw [hl']
        have hc : (∫ x : UnitAddTorus (Fin d),
              (torusOnlyDeriv r (macroCoord d ⟨d + 1, by omega⟩ Hα) x) ^ 2) ≤
            ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ r)
        have ha_nn : 0 ≤ ∑ i : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hb_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ sq_nonneg _
        linarith
  have hF_eq : (fun x : UnitAddTorus (Fin d) ↦
        ∫ w, w k * guoMacroProj d (Hr x) w * ζ w) =
      fun x ↦ ∑ l : Fin (d + 2), c_l l * macroCoord d l Hr x := by
    ext x
    have hpt : (fun w ↦ w k * guoMacroProj d (Hr x) w * ζ w) =
        fun w ↦ ∑ l : Fin (d + 2), macroCoord d l Hr x * (w k * guoBasis d l w * ζ w) := by
      ext w
      change w k * (∑ l : Fin (d + 2), macroCoord d l Hr x * guoBasis d l w) * ζ w = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpt, integral_finset_sum_macro Finset.univ fun l _ ↦ (hint_l l).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  have hF_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, w k * guoMacroProj d (Hr x) w * ζ w) := by
    rw [hF_eq]
    exact continuous_finset_sum_diff Finset.univ fun l _ ↦ continuous_const.mul (hmc_cont l)
  have hF_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∫ w, w k * guoMacroProj d (Hr x) w * ζ w) ^ 2) volume :=
    (hF_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hF_sq_int, ?_⟩
  have hmaj_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ((d : ℝ) + 2) * ∑ l : Fin (d + 2), (c_l l) ^ 2 * (macroCoord d l Hr x) ^ 2) volume :=
    (integrable_finset_sum_macro Finset.univ fun l _ ↦
      (hmc_sq_int l).const_mul ((c_l l) ^ 2)).const_mul _
  have hmono := integral_mono hF_sq_int hmaj_int fun x ↦ by
    have hx_eq := congrFun hF_eq x
    dsimp only at hx_eq
    rw [hx_eq]
    have hcs := sq_sum_le_card_mul_sum_sq_diff Finset.univ
      (fun l : Fin (d + 2) ↦ c_l l * macroCoord d l Hr x)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at hcs
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [integral_const_mul, integral_finset_sum_macro Finset.univ fun l _ ↦
    (hmc_sq_int l).const_mul ((c_l l) ^ 2)] at hmono
  refine hmono.trans ?_
  dsimp only [K]
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hmc_le_grad l) (sq_nonneg _)

private lemma integrable_coord_mul_of_le_qM_diff {d : ℕ}
    (k : Fin d) {ζ₁ ζ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ₁_m : AEStronglyMeasurable ζ₁ volume)
    {C₁ : ℝ} (hζ₁_bd : ∀ v, |ζ₁ v| ≤ C₁ * qM d v)
    (hζ₂_m : AEStronglyMeasurable ζ₂ volume)
    {C₂ : ℝ} (hζ₂_bd : ∀ v, |ζ₂ v| ≤ C₂ * qM d v) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ w k * ζ₁ w * ζ₂ w) volume := by
  have hC₁_nn : 0 ≤ C₁ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (ζ₁ 0)).trans (hζ₁_bd 0)) (qM_pos 0)
  have hC₂_nn : 0 ≤ C₂ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (ζ₂ 0)).trans (hζ₂_bd 0)) (qM_pos 0)
  have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (2 * C₁ * C₂) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
    simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * C₁ * C₂)
  have hm : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ w k * ζ₁ w * ζ₂ w) volume :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
      hζ₁_m).mul hζ₂_m
  refine hbase.mono' hm (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
    have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
    nlinarith [sq_nonneg (‖w‖ - 1)]
  have hq2 : qM d w * qM d w ≤ 1 * qM d w :=
    mul_le_mul_of_nonneg_right (qM_le_one w) (qM_pos w).le
  calc |w k| * |ζ₁ w| * |ζ₂ w|
      ≤ (2 * (1 + ‖w‖ ^ 2)) * (C₁ * qM d w) * (C₂ * qM d w) :=
        mul_le_mul (mul_le_mul hwk (hζ₁_bd w) (abs_nonneg _) (by positivity))
          (hζ₂_bd w) (abs_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hC₁_nn (qM_pos w).le))
    _ = (2 * C₁ * C₂) * ((1 + ‖w‖ ^ 2) * (qM d w * qM d w)) := by ring
    _ ≤ (2 * C₁ * C₂) * ((1 + ‖w‖ ^ 2) * (1 * qM d w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 (by positivity))
          (mul_nonneg (mul_nonneg (by positivity) hC₁_nn) hC₂_nn)
    _ = (2 * C₁ * C₂) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring

lemma abs_integral_guoPdeRhs_guoBasis_mul_orthog_le
    {d m : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ i, α i ≤ m - 1) (hm1 : 1 ≤ m)
    (r : Fin d) (l : Fin (d + 2))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {Cζ : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ Cζ * qM d v)
    (horth : ∀ j : Fin (d + 2), (∫ v, guoBasis d j v * ζ v) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b m H →
          |∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (guoPdeRhs d γ b θ H))
              (guoBasis d l) x *
            macroPairing d (phasePartialDeriv α 0 H) ζ x| ≤
            K * (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 H)) +
              Real.sqrt (phaseZeroDissSq d γ b m H)) *
              Real.sqrt (phaseZeroDissSq d γ b m H) := by
  have hα_s : ∀ s : Fin d, ∑ i, (α + Pi.single s 1 : Fin d → ℕ) i ≤ m := fun s ↦ by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    omega
  obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
  have hl_m : AEStronglyMeasurable (guoBasis d l) volume :=
    (measurable_guoBasis d l).aestronglyMeasurable
  choose K1 hK1_nn hK1 using fun k : Fin d ↦
    torus_coord_proj_any_sq_le_macroGradSq hd hl_m hbl k r α
  choose K2 hK2_nn hK2 using fun k : Fin d ↦
    torus_coord_sub_proj_sq_le_phaseZeroDissSq hd hγ₀ hγ₁ hb hl_m hbl k
      (α + Pi.single r 1) (hα_s r)
  choose K3 hK3_nn hK3 using fun k : Fin d ↦
    torus_macroPairing_orthog_sq_le_phaseZeroDissSq hd hγ₀ hγ₁ hb hζ_m hζ_bd horth
      (α + Pi.single k 1) (hα_s k)
  let K : ℝ := ∑ k : Fin d, (Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (K3 k)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {H} hh_sm hh_fin hh_nu ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  let Hr := phasePartialDeriv (α + Pi.single r 1) 0 H
  have hhh_bdd : ∀ n : ℕ, HasPhaseBoundedDerivs d n H := fun n ↦
    hasPhaseBoundedDerivs_of_infty hh_sm hh_fin n
  have hα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    ((hhh_bdd (∑ i, α i + 2)).of_le (by
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega)).phasePartialDeriv_bdd
      α 0
  have hr_bdd1 : HasPhaseBoundedDerivs d 1 Hr :=
    ((hhh_bdd (∑ i, α i + 3)).of_le (by
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      omega)).phasePartialDeriv_bdd (α + Pi.single r 1) 0
  have hr_bdd0 : HasPhaseBoundedDerivs d 0 Hr := hr_bdd1.of_le (by norm_num)
  have hζ_l1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |ζ w|) volume :=
    integrable_abs_of_le_qM hζ_m hζ_bd
  have hae := macroPairing_phasePartialDeriv_torus_guoPdeRhs_guoBasis_ae hd hγ₀ hγ₁ hb
    hθ_m hθ_bd hθ_rad (α + Pi.single r 1) hh_sm hh_fin
    (hasPhaseNuNorm_of_le (hα_s r) hh_nu) l
  have hζ_cd1 := (macroPairing_contDiff_one hα_bdd1 hζ_m hζ_l1).1
  have hQ_cont : Continuous (macroPairing d Hα ζ) :=
    continuous_of_torus fun x₀ ↦ (hζ_cd1 x₀).of_le (by norm_num)
  have hterm_val : ∀ k : Fin d,
      ∃ (P_k R_k Q_k : UnitAddTorus (Fin d) → ℝ),
        AEStronglyMeasurable P_k volume ∧ Integrable (fun x ↦ (P_k x) ^ 2) volume ∧
        (∫ x, (P_k x) ^ 2) ≤ K1 k * macroGradSq d Hα ∧
        AEStronglyMeasurable R_k volume ∧ Integrable (fun x ↦ (R_k x) ^ 2) volume ∧
        (∫ x, (R_k x) ^ 2) ≤ K2 k * phaseZeroDissSq d γ b m H ∧
        AEStronglyMeasurable Q_k volume ∧ Integrable (fun x ↦ (Q_k x) ^ 2) volume ∧
        (∫ x, (Q_k x) ^ 2) ≤ K3 k * phaseZeroDissSq d γ b m H ∧
        (∀ x, (∫ w, w k * torusDeriv k Hr x w * guoBasis d l w) * macroPairing d Hα ζ x =
          torusOnlyDeriv k (macroPairing d Hr (fun w ↦ w k * guoBasis d l w)) x *
            macroPairing d Hα ζ x) ∧
        (∫ x, torusOnlyDeriv k (macroPairing d Hr (fun w ↦ w k * guoBasis d l w)) x *
            macroPairing d Hα ζ x) =
          -((∫ x, P_k x * Q_k x) + ∫ x, R_k x * Q_k x) := by
    intro k
    let ζk : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ w k * guoBasis d l w
    have hζk_m : AEStronglyMeasurable ζk volume :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hl_m
    have hCl_nn : 0 ≤ Cl :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
    have hζk_l1 : Integrable (fun w ↦ |ζk w|) volume := by
      have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * Cl) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
        simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cl)
      refine hbase.mono' (continuous_abs.comp_aestronglyMeasurable hζk_m) (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
        have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
        nlinarith [sq_nonneg (‖w‖ - 1)]
      dsimp only [ζk]
      rw [abs_mul]
      calc |w k| * |guoBasis d l w| ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cl * qM d w) :=
            mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity)
        _ = (2 * Cl) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
    have hmpk := macroPairing_contDiff_one hr_bdd1 hζk_m hζk_l1
    let P_k : UnitAddTorus (Fin d) → ℝ := fun x ↦
      ∫ w, w k * guoMacroProj d (Hr x) w * guoBasis d l w
    let R_k : UnitAddTorus (Fin d) → ℝ := fun x ↦
      ∫ w, w k * (Hr x w - guoMacroProj d (Hr x) w) * guoBasis d l w
    let Q_k : UnitAddTorus (Fin d) → ℝ :=
      macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H) ζ
    have hP1 := hK1 k ((hhh_bdd (∑ i, α i + 2)).of_le (by omega))
    have hR1 := hK2 k hh_sm hh_fin hh_nu
    have hQ1 := hK3 k hh_sm hh_fin hh_nu
    have hP_m : AEStronglyMeasurable P_k volume := by
      have hP_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoMacroProj d (Hr q.1) q.2) := by
        have hsum : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoMacroProj d (Hr q.1) q.2) =
            fun q ↦ ∑ j : Fin (d + 2), macroCoord d j Hr q.1 * guoBasis d j q.2 := rfl
        rw [hsum]
        exact continuous_finset_sum_diff Finset.univ fun j _ ↦
          ((continuous_macroCoord_diff hr_bdd0 j).comp continuous_fst).mul
            ((continuous_guoBasis_diff d j).comp continuous_snd)
      have hae_m : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            q.2 k * guoMacroProj d (Hr q.1) q.2 * guoBasis d l q.2) (volume.prod volume) :=
        ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd).mul
          hP_cont).aestronglyMeasurable).mul
          (hl_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      exact hae_m.integral_prod_right'
    have hR_m : AEStronglyMeasurable R_k volume := by
      have hP_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoMacroProj d (Hr q.1) q.2) := by
        have hsum : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoMacroProj d (Hr q.1) q.2) =
            fun q ↦ ∑ j : Fin (d + 2), macroCoord d j Hr q.1 * guoBasis d j q.2 := rfl
        rw [hsum]
        exact continuous_finset_sum_diff Finset.univ fun j _ ↦
          ((continuous_macroCoord_diff hr_bdd0 j).comp continuous_fst).mul
            ((continuous_guoBasis_diff d j).comp continuous_snd)
      have hae_m : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            q.2 k * (Hr q.1 q.2 - guoMacroProj d (Hr q.1) q.2) * guoBasis d l q.2)
          (volume.prod volume) :=
        ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd).mul
          (hr_bdd0.1.continuous.sub hP_cont)).aestronglyMeasurable).mul
          (hl_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      exact hae_m.integral_prod_right'
    have hQ_m : AEStronglyMeasurable Q_k volume := by
      have hHk_sm := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) (α + Pi.single k 1) 0
        (hh_sm.of_infty)
      exact (hHk_sm.continuous.aestronglyMeasurable.mul
        (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
    refine ⟨P_k, R_k, Q_k, hP_m, hP1.1, hP1.2, hR_m, hR1.1, hR1.2, hQ_m, hQ1.1, hQ1.2,
      fun x ↦ ?_, ?_⟩
    · congr 1
      rw [hmpk.2 k x]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only [ζk]; ring
    · have hibp := integral_torusOnlyDeriv_mul_eq_neg hmpk.1 hζ_cd1 k
      have hQ_eq : torusOnlyDeriv k (macroPairing d Hα ζ) = Q_k := funext fun x ↦ by
        exact (macroPairing_add_single_eq_torusOnlyDeriv (hhh_bdd (∑ i, α i + 2))
          hζ_m hζ_bd k x).symm
      rw [hibp, hQ_eq]
      have hsplit_x : ∀ x : UnitAddTorus (Fin d),
          macroPairing d Hr ζk x = P_k x + R_k x := fun x ↦ by
        obtain ⟨Mr, hMr_nn, hMr⟩ := hr_bdd0.2 0 0 (by simp)
        have hMr' : ∀ w, |Hr x w| ≤ Mr := fun w ↦ by
          simpa [phasePartialDeriv_zero_zero] using hMr x w
        have hint_Hr : Integrable (fun w ↦ Hr x w * ζk w) volume := by
          refine (hζk_l1.const_mul Mr).mono'
            (((hr_bdd0.1.continuous.comp (continuous_const.prodMk continuous_id)
              ).aestronglyMeasurable).mul hζk_m) (.of_forall fun w ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMr' w) le_rfl (abs_nonneg _) hMr_nn
        have hint_P : Integrable (fun w ↦ w k * guoMacroProj d (Hr x) w * guoBasis d l w)
            volume := by
          have heq : (fun w ↦ w k * guoMacroProj d (Hr x) w * guoBasis d l w) =
              fun w ↦ ∑ j : Fin (d + 2),
                macroCoord d j Hr x * (w k * guoBasis d j w * guoBasis d l w) := by
            ext w
            change w k * (∑ j : Fin (d + 2),
              macroCoord d j Hr x * guoBasis d j w) * guoBasis d l w = _
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [heq]
          exact integrable_finset_sum_macro Finset.univ fun j _ ↦ by
            obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
            exact (integrable_coord_mul_of_le_qM_diff k
              (measurable_guoBasis d j).aestronglyMeasurable hbj hl_m hbl).const_mul _
        have hint_R : Integrable
            (fun w ↦ w k * (Hr x w - guoMacroProj d (Hr x) w) * guoBasis d l w) volume := by
          have heq : (fun w ↦ w k * (Hr x w - guoMacroProj d (Hr x) w) * guoBasis d l w) =
              fun w ↦ Hr x w * ζk w - w k * guoMacroProj d (Hr x) w * guoBasis d l w := by
            ext w; dsimp only [ζk]; ring
          rw [heq]
          exact hint_Hr.sub hint_P
        have hadd : (fun w ↦ Hr x w * ζk w) =
            fun w ↦ w k * guoMacroProj d (Hr x) w * guoBasis d l w +
              w k * (Hr x w - guoMacroProj d (Hr x) w) * guoBasis d l w := by
          ext w; dsimp only [ζk]; ring
        change (∫ w, Hr x w * ζk w) = P_k x + R_k x
        rw [hadd, integral_add hint_P hint_R]
      have hPQ_int : Integrable (fun x ↦ P_k x * Q_k x) volume :=
        (abs_integral_mul_le_sq_avg hP_m hQ_m hP1.1 hQ1.1).1
      have hRQ_int : Integrable (fun x ↦ R_k x * Q_k x) volume :=
        (abs_integral_mul_le_sq_avg hR_m hQ_m hR1.1 hQ1.1).1
      have heq_f : (fun x ↦ macroPairing d Hr ζk x * Q_k x) =
          fun x ↦ P_k x * Q_k x + R_k x * Q_k x := funext fun x ↦ by
        rw [hsplit_x x, add_mul]
      rw [heq_f, integral_add hPQ_int hRQ_int]
  choose P_k R_k Q_k hP_m hP_sq hP_bd hR_m hR_sq hR_bd hQ_m hQ_sq hQ_bd hterm_eq hterm_int
    using hterm_val
  have hI_k_int : ∀ k : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∫ w, w k * torusDeriv k Hr x w * guoBasis d l w) * macroPairing d Hα ζ x) volume := by
    intro k
    let ζk : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ w k * guoBasis d l w
    have hζk_m : AEStronglyMeasurable ζk volume :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hl_m
    have hCl_nn : 0 ≤ Cl :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
    have hζk_l1 : Integrable (fun w ↦ |ζk w|) volume := by
      have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * Cl) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
        simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cl)
      refine hbase.mono' (continuous_abs.comp_aestronglyMeasurable hζk_m) (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
        have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
        nlinarith [sq_nonneg (‖w‖ - 1)]
      dsimp only [ζk]
      rw [abs_mul]
      calc |w k| * |guoBasis d l w| ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cl * qM d w) :=
            mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity)
        _ = (2 * Cl) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
    have hmpk := (macroPairing_contDiff_one hr_bdd1 hζk_m hζk_l1).1
    have hderiv_cont : Continuous
        (torusOnlyDeriv k (macroPairing d Hr (fun w ↦ w k * guoBasis d l w))) :=
      continuous_of_torus (torusOnlyDeriv_smooth hmpk k)
    have heq_f : (fun x : UnitAddTorus (Fin d) ↦
          (∫ w, w k * torusDeriv k Hr x w * guoBasis d l w) * macroPairing d Hα ζ x) =
        fun x ↦ torusOnlyDeriv k (macroPairing d Hr (fun w ↦ w k * guoBasis d l w)) x *
          macroPairing d Hα ζ x := funext (hterm_eq k)
    rw [heq_f]
    exact (hderiv_cont.mul hQ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun x : UnitAddTorus (Fin d) ↦
        macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (guoPdeRhs d γ b θ H))
          (guoBasis d l) x *
        macroPairing d Hα ζ x) =ᵐ[volume]
      fun x ↦ - ∑ k : Fin d,
        (∫ w, w k * torusDeriv k Hr x w * guoBasis d l w) * macroPairing d Hα ζ x := by
    filter_upwards [hae] with x hx
    rw [hx, neg_mul, Finset.sum_mul]
  rw [integral_congr_ae hpt, integral_neg, abs_neg,
    integral_finset_sum_macro Finset.univ fun k _ ↦ hI_k_int k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have heq1 : (∫ x, (∫ w, w k * torusDeriv k Hr x w * guoBasis d l w) *
        macroPairing d Hα ζ x) =
      -((∫ x, P_k k x * Q_k k x) + ∫ x, R_k k x * Q_k k x) := by
    rw [show (fun x ↦ (∫ w, w k * torusDeriv k Hr x w * guoBasis d l w) *
          macroPairing d Hα ζ x) =
        fun x ↦ torusOnlyDeriv k (macroPairing d Hr (fun w ↦ w k * guoBasis d l w)) x *
          macroPairing d Hα ζ x from funext (hterm_eq k)]
    exact hterm_int k
  rw [heq1, abs_neg]
  have hcs1 := (abs_integral_mul_le_sq_avg (hP_m k) (hQ_m k) (hP_sq k) (hQ_sq k)).2
  have hcs2 := (abs_integral_mul_le_sq_avg (hR_m k) (hQ_m k) (hR_sq k) (hQ_sq k)).2
  have h1 : Real.sqrt (∫ x, (P_k k x) ^ 2) ≤
      Real.sqrt (K1 k) * Real.sqrt (macroGradSq d Hα) := by
    rw [← Real.sqrt_mul (hK1_nn k)]
    exact Real.sqrt_le_sqrt (hP_bd k)
  have h2 : Real.sqrt (∫ x, (R_k k x) ^ 2) ≤
      Real.sqrt (K2 k) * Real.sqrt (phaseZeroDissSq d γ b m H) := by
    rw [← Real.sqrt_mul (hK2_nn k)]
    exact Real.sqrt_le_sqrt (hR_bd k)
  have h3 : Real.sqrt (∫ x, (Q_k k x) ^ 2) ≤
      Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H) := by
    rw [← Real.sqrt_mul (hK3_nn k)]
    exact Real.sqrt_le_sqrt (hQ_bd k)
  have hK1s : 0 ≤ Real.sqrt (K1 k) := Real.sqrt_nonneg _
  have hK2s : 0 ≤ Real.sqrt (K2 k) := Real.sqrt_nonneg _
  have hK3s : 0 ≤ Real.sqrt (K3 k) := Real.sqrt_nonneg _
  have hMs : 0 ≤ Real.sqrt (macroGradSq d Hα) := Real.sqrt_nonneg _
  have hDs : 0 ≤ Real.sqrt (phaseZeroDissSq d γ b m H) := Real.sqrt_nonneg _
  calc |((∫ x, P_k k x * Q_k k x) + ∫ x, R_k k x * Q_k k x)|
      ≤ |∫ x, P_k k x * Q_k k x| + |∫ x, R_k k x * Q_k k x| := abs_add_le _ _
    _ ≤ Real.sqrt (∫ x, (P_k k x) ^ 2) * Real.sqrt (∫ x, (Q_k k x) ^ 2) +
          Real.sqrt (∫ x, (R_k k x) ^ 2) * Real.sqrt (∫ x, (Q_k k x) ^ 2) :=
        add_le_add hcs1 hcs2
    _ ≤ (Real.sqrt (K1 k) * Real.sqrt (macroGradSq d Hα)) *
            (Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) +
          (Real.sqrt (K2 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) *
            (Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) := by gcongr
    _ ≤ (Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (K3 k) *
          (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m H)) *
          Real.sqrt (phaseZeroDissSq d γ b m H) := by
        have hcross1 : Real.sqrt (K1 k) * Real.sqrt (macroGradSq d Hα) ≤
            (Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (macroGradSq d Hα) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK2s) hMs
        have hcross2 : Real.sqrt (K2 k) * Real.sqrt (phaseZeroDissSq d γ b m H) ≤
            (Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (phaseZeroDissSq d γ b m H) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK1s) hDs
        calc (Real.sqrt (K1 k) * Real.sqrt (macroGradSq d Hα)) *
                (Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) +
              (Real.sqrt (K2 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) *
                (Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H))
            ≤ ((Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (macroGradSq d Hα)) *
                  (Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) +
                ((Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (phaseZeroDissSq d γ b m H)) *
                  (Real.sqrt (K3 k) * Real.sqrt (phaseZeroDissSq d γ b m H)) := by gcongr
          _ = (Real.sqrt (K1 k) + Real.sqrt (K2 k)) * Real.sqrt (K3 k) *
                (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m H)) *
                Real.sqrt (phaseZeroDissSq d γ b m H) := by ring

lemma integral_macroPairing_guoPdeRhs_split
    {d m : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ i, α i + 1 ≤ m)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {Cζ : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ Cζ * qM d v) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b m H →
          ∀ {u : UnitAddTorus (Fin d) → ℝ}, Continuous u →
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
                (u q.1 * ζ q.2)) (volume.prod volume) →
            |(∫ x : UnitAddTorus (Fin d),
                u x * macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ H)) ζ x) +
              (∫ x : UnitAddTorus (Fin d), u x * ∑ k : Fin d,
                ∫ w, w k * guoMacroProj d (torusDeriv k (phasePartialDeriv α 0 H) x) w * ζ w) -
              (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
                  (u q.1 * ζ q.2))| ≤
              K * Real.sqrt (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) *
                Real.sqrt (phaseZeroDissSq d γ b m H) := by
  have hα_m : ∑ i, α i ≤ m := by omega
  have hα_s : ∀ k : Fin d, ∑ i, (α + Pi.single k 1 : Fin d → ℕ) i ≤ m := fun k ↦ by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    omega
  choose K_t hKt_nn hKt using fun k : Fin d ↦
    torus_coord_sub_proj_sq_le_phaseZeroDissSq hd hγ₀ hγ₁ hb hζ_m hζ_bd k
      (α + Pi.single k 1) (hα_s k)
  obtain ⟨K_L, hKL_nn, hKL⟩ :=
    torus_guoLinearL_sq_le_phaseZeroDissSq hd hγ₀ hγ₁ hb hζ_m hζ_bd α hα_m
  let K : ℝ := (∑ k : Fin d, Real.sqrt (K_t k)) + Real.sqrt K_L
  have hK_nn : 0 ≤ K :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd {H} hh_sm hh_fin hh_nu
      {u} hu_cont hG_int ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  have hu_m : AEStronglyMeasurable u volume := hu_cont.aestronglyMeasurable
  have hu_sq : Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x) ^ 2) volume :=
    (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhh_bdd : ∀ n : ℕ, HasPhaseBoundedDerivs d n H := fun n ↦
    hasPhaseBoundedDerivs_of_infty hh_sm hh_fin n
  have hHα_ord : 1 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ ∑ i, α i + 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    ((hhh_bdd (∑ i, α i + 2)).of_le hHα_ord).phasePartialDeriv_bdd α 0
  have hae := macroPairing_phasePartialDeriv_torus_guoPdeRhs_ae hd hγ₀ hγ₁ hb hθ_m hθ_bd
    α hh_sm hh_fin (hasPhaseNuNorm_of_le hα_m hh_nu) hζ_m hζ_bd
  have hP_cont : ∀ k : Fin d, Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) := fun k ↦ by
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
    let c_l : Fin (d + 2) → ℝ := fun l ↦ ∫ w, w k * guoBasis d l w * ζ w
    have hint_l : ∀ l : Fin (d + 2),
        Integrable (fun w ↦ w k * guoBasis d l w * ζ w) volume := fun l ↦ by
      obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
      exact integrable_coord_mul_of_le_qM_diff k
        (measurable_guoBasis d l).aestronglyMeasurable hbl hζ_m hζ_bd
    have hF_eq : (fun x : UnitAddTorus (Fin d) ↦
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) =
        fun x ↦ ∑ l : Fin (d + 2),
          c_l l * macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x := by
      ext x
      rw [htd_eq]
      have hpt : (fun w ↦ w k *
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w * ζ w) =
          fun w ↦ ∑ l : Fin (d + 2),
            macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
              (w k * guoBasis d l w * ζ w) := by
        ext w
        change w k * (∑ l : Fin (d + 2),
            macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
              guoBasis d l w) * ζ w = _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hpt, integral_finset_sum_macro Finset.univ fun l _ ↦ (hint_l l).const_mul _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, mul_comm]
    rw [hF_eq]
    exact continuous_finset_sum_diff Finset.univ fun l _ ↦
      continuous_const.mul (continuous_macroCoord_diff hHk_bdd0 l)
  have huP_int : ∀ k : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
      u x * ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) volume := fun k ↦
    (hu_cont.mul (hP_cont k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have huP_sum_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      u x * ∑ k : Fin d, ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) volume := by
    have heq : (fun x : UnitAddTorus (Fin d) ↦
          u x * ∑ k : Fin d, ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) =
        fun x ↦ ∑ k : Fin d, u x * ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w :=
      funext fun x ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finset_sum_macro Finset.univ fun k _ ↦ huP_int k
  have hR_info : ∀ k : Fin d,
      Integrable (fun x ↦ u x * ∫ w, w k *
        (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
          guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w) volume ∧
      |∫ x, u x * ∫ w, w k *
        (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
          guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w| ≤
        Real.sqrt (K_t k) * Real.sqrt (∫ x, (u x) ^ 2) *
          Real.sqrt (phaseZeroDissSq d γ b m H) := by
    intro k
    let Rk : UnitAddTorus (Fin d) → ℝ := fun x ↦
      ∫ w, w k * (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
        guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w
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
            fun q ↦ ∑ j : Fin (d + 2),
              macroCoord d j (phasePartialDeriv (α + Pi.single k 1) 0 H) q.1 *
                guoBasis d j q.2 := rfl
        rw [hsum]
        exact continuous_finset_sum_diff Finset.univ fun j _ ↦
          ((continuous_macroCoord_diff hHk_bdd0 j).comp continuous_fst).mul
            ((continuous_guoBasis_diff d j).comp continuous_snd)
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
  obtain ⟨hL_sq, hL_le⟩ := hKL hh_sm hh_fin hh_nu
  have hL_m : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, guoLinearL d γ b (Hα x) w * ζ w) volume := by
    have hL_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoLinearL d γ b (Hα q.1) q.2) :=
      (isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb 0 (hHα_bdd1.of_le (by norm_num))).continuous
    exact (hL_cont.aestronglyMeasurable.mul
      (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      ).integral_prod_right'
  obtain ⟨huL_int, huL_cs⟩ := abs_integral_mul_le_sq_avg hu_m hL_m hu_sq hL_sq
  have hG_prod : (∫ x : UnitAddTorus (Fin d), u x * ∫ w,
        phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') q.1 q.2 *
          (u q.1 * ζ q.2) := by
    rw [Measure.volume_eq_prod, integral_prod _ hG_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have heq : (fun w ↦ phasePartialDeriv α 0
          (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * (u x * ζ w)) =
        fun w ↦ u x * (phasePartialDeriv α 0
          (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w) := by
      ext w; ring
    rw [heq, integral_const_mul]
  have hG_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      u x * ∫ w, phasePartialDeriv α 0
        (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w) volume := by
    have heq : (fun x : UnitAddTorus (Fin d) ↦
          u x * ∫ w, phasePartialDeriv α 0
            (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w) =
        fun x ↦ ∫ w, phasePartialDeriv α 0
          (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * (u x * ζ w) := by
      ext x
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w ↦ by ring)
    rw [heq]
    exact hG_int.integral_prod_left
  let F1 : UnitAddTorus (Fin d) → ℝ := fun x ↦ -(u x * ∑ k : Fin d,
    ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w)
  let F2 : UnitAddTorus (Fin d) → ℝ := fun x ↦ ∑ k : Fin d, u x * ∫ w, w k *
    (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
      guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w
  let F3 : UnitAddTorus (Fin d) → ℝ := fun x ↦ u x * ∫ w, guoLinearL d γ b (Hα x) w * ζ w
  let F4 : UnitAddTorus (Fin d) → ℝ := fun x ↦ u x * ∫ w, phasePartialDeriv α 0
    (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w
  have hF1_int : Integrable F1 volume := huP_sum_int.neg
  have hF2_int : Integrable F2 volume :=
    integrable_finset_sum_macro Finset.univ fun k _ ↦ (hR_info k).1
  have hF3_int : Integrable F3 volume := huL_int
  have hF4_int : Integrable F4 volume := hG_x_int
  have h_eq_split : (fun x : UnitAddTorus (Fin d) ↦
        u x * macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ H)) ζ x) =ᵐ[volume]
      fun x ↦ ((F1 x - F2 x) - F3 x) + F4 x := by
    filter_upwards [hae] with x hx
    rw [hx]
    have hsplit_T : (∑ k : Fin d, ∫ w, w k * torusDeriv k Hα x w * ζ w) =
        (∑ k : Fin d, ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) +
          ∑ k : Fin d, ∫ w, w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w := by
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
      have hζ_k_l1 : Integrable (fun w ↦ |w k * ζ w|) volume := by
        have hCζ_nn : 0 ≤ Cζ :=
          nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hζ_bd 0)) (qM_pos 0)
        have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            (2 * Cζ) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
          simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cζ)
        refine hbase.mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hζ_m))
          (.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
        have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
          have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
          nlinarith [sq_nonneg (‖w‖ - 1)]
        calc |w k| * |ζ w|
            ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cζ * qM d w) :=
              mul_le_mul hwk (hζ_bd w) (abs_nonneg _) (by positivity)
          _ = (2 * Cζ) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
      have hint_Hk : Integrable (fun w ↦ w k * torusDeriv k Hα x w * ζ w) volume := by
        rw [htd_eq]
        have hm : AEStronglyMeasurable (fun w ↦
            w k * phasePartialDeriv (α + Pi.single k 1) 0 H x w * ζ w) volume :=
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
            (hHk_bdd0.1.continuous.comp (continuous_const.prodMk continuous_id)
              ).aestronglyMeasurable).mul hζ_m)
        refine (hζ_k_l1.const_mul Mk).mono' hm (.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, show w k * phasePartialDeriv (α + Pi.single k 1) 0 H x w * ζ w =
            phasePartialDeriv (α + Pi.single k 1) 0 H x w * (w k * ζ w) by ring, abs_mul]
        have hbd_w : |phasePartialDeriv (α + Pi.single k 1) 0 H x w| ≤ Mk := by
          simpa [phasePartialDeriv_zero_zero] using hMk x w
        exact mul_le_mul hbd_w le_rfl (abs_nonneg _) hMk_nn
      have hint_P : Integrable
          (fun w ↦ w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) volume := by
        rw [htd_eq]
        have heq : (fun w ↦
              w k * guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w * ζ w) =
            fun w ↦ ∑ j : Fin (d + 2),
              macroCoord d j (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
                (w k * guoBasis d j w * ζ w) := by
          ext w
          change w k * (∑ j : Fin (d + 2),
              macroCoord d j (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
                guoBasis d j w) * ζ w = _
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq]
        exact integrable_finset_sum_macro Finset.univ fun j _ ↦ by
          obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
          exact (integrable_coord_mul_of_le_qM_diff k
            (measurable_guoBasis d j).aestronglyMeasurable hbj hζ_m hζ_bd).const_mul _
      have hint_R : Integrable (fun w ↦ w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w)
          volume := by
        have heq : (fun w ↦ w k * (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w) =
            fun w ↦ w k * torusDeriv k Hα x w * ζ w -
              w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w := by
          ext w; rw [htd_eq]; ring
        rw [heq]
        exact hint_Hk.sub hint_P
      have hadd : (fun w ↦ w k * torusDeriv k Hα x w * ζ w) =
          fun w ↦ w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w +
            w k * (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w := by
        ext w; rw [htd_eq]; ring
      rw [hadd, integral_add hint_P hint_R]
    dsimp only [F1, F2, F3, F4, Hα]
    rw [hsplit_T]
    simp only [mul_neg, mul_add, mul_sub, Finset.mul_sum]
    ring
  rw [integral_congr_ae h_eq_split,
    integral_add (f := fun a ↦ F1 a - F2 a - F3 a) (g := F4)
      ((hF1_int.sub hF2_int).sub hF3_int) hF4_int,
    integral_sub (f := fun a ↦ F1 a - F2 a) (g := F3)
      (hF1_int.sub hF2_int) hF3_int,
    integral_sub (f := F1) (g := F2) hF1_int hF2_int]
  have hF1_eq : (∫ x, F1 x) = -(∫ x, u x * ∑ k : Fin d,
      ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) := by
    dsimp only [F1]; exact integral_neg _
  have hF2_eq : (∫ x, F2 x) = ∑ k : Fin d, ∫ x, u x * ∫ w, w k *
      (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
        guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w := by
    dsimp only [F2]
    exact integral_finset_sum_macro Finset.univ fun k _ ↦ (hR_info k).1
  rw [hF1_eq, hF2_eq, hG_prod]
  have hcancel : ((-(∫ x, u x * ∑ k : Fin d,
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) -
        (∑ k : Fin d, ∫ x, u x * ∫ w, w k *
          (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w) -
        ∫ x, F3 x) +
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
            (u q.1 * ζ q.2))) +
      (∫ x, u x * ∑ k : Fin d, ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * ζ w) -
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
          (u q.1 * ζ q.2)) =
      -(∑ k : Fin d, ∫ x, u x * ∫ w, w k *
          (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w) -
        ∫ x, F3 x := by dsimp only [Hα]; ring
  dsimp only [Hα] at hcancel ⊢
  rw [hcancel]
  have hL_bd : |∫ x, F3 x| ≤
      Real.sqrt K_L * Real.sqrt (∫ x, (u x) ^ 2) *
        Real.sqrt (phaseZeroDissSq d γ b m H) := by
    refine huL_cs.trans ?_
    have hsq : Real.sqrt (∫ x, (∫ w, guoLinearL d γ b (Hα x) w * ζ w) ^ 2) ≤
        Real.sqrt K_L * Real.sqrt (phaseZeroDissSq d γ b m H) := by
      rw [← Real.sqrt_mul hKL_nn]
      exact Real.sqrt_le_sqrt hL_le
    calc Real.sqrt (∫ x, (u x) ^ 2) *
            Real.sqrt (∫ x, (∫ w, guoLinearL d γ b (Hα x) w * ζ w) ^ 2)
        ≤ Real.sqrt (∫ x, (u x) ^ 2) *
            (Real.sqrt K_L * Real.sqrt (phaseZeroDissSq d γ b m H)) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = Real.sqrt K_L * Real.sqrt (∫ x, (u x) ^ 2) *
            Real.sqrt (phaseZeroDissSq d γ b m H) := by ring
  calc |-(∑ k : Fin d, ∫ x, u x * ∫ w, w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w) -
          ∫ x, F3 x|
      ≤ |∑ k : Fin d, ∫ x, u x * ∫ w, w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w| +
          |∫ x, F3 x| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (-(∑ k : Fin d, _)) (-(∫ x, F3 x))
    _ ≤ (∑ k : Fin d, |∫ x, u x * ∫ w, w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * ζ w|) +
          |∫ x, F3 x| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ k : Fin d, Real.sqrt (K_t k) * Real.sqrt (∫ x, (u x) ^ 2) *
            Real.sqrt (phaseZeroDissSq d γ b m H)) +
          Real.sqrt K_L * Real.sqrt (∫ x, (u x) ^ 2) *
            Real.sqrt (phaseZeroDissSq d γ b m H) :=
        add_le_add (Finset.sum_le_sum fun k _ ↦ (hR_info k).2) hL_bd
    _ = K * Real.sqrt (∫ x, (u x) ^ 2) * Real.sqrt (phaseZeroDissSq d γ b m H) := by
        dsimp only [K]
        simp only [← Finset.sum_mul]
        ring

end MacroHypoDiffHelpers

section MacroCrossDiff

lemma hasDerivWithinAt_finset_sum_diff {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {S : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) S t) :
    HasDerivWithinAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) S t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t S (0 : ℝ)
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma hasDerivWithinAt_macroCrossC_single {d m : ℕ} (hd : 2 ≤ d) (hm1 : 1 ≤ m)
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
            (∀ i : Fin d,
              Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                phasePartialDeriv α 0
                    (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                  (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                    (guoBasis d ⟨d + 1, by omega⟩) q.1 * dualZetaC d i q.2))
                (volume.prod volume)) →
            ∃ Dc : ℝ, HasDerivWithinAt (fun s ↦ macroCrossC d α (h s)) Dc
                (Set.Icc (0 : ℝ) T) t ∧
              Dc ≤ -(kappaC d) * (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
                  (torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2) +
                K * (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
                    Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
                  Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
                ∑ i : Fin d,
                  ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    phasePartialDeriv α 0
                        (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                      (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                        (guoBasis d ⟨d + 1, by omega⟩) q.1 * dualZetaC d i q.2) := by
  have hord_succ : ∑ k, α k + 1 ≤ m := by omega
  choose K1 hK1_nn hK1 using fun i : Fin d ↦
    abs_integral_guoPdeRhs_guoBasis_mul_orthog_le hd hγ₀ hγ₁ hb α hα hm1 i
      ⟨d + 1, by omega⟩ (measurable_dualZetaC d i).aestronglyMeasurable
      (dualZetaC_abs_le_qM d i).choose_spec.2
      (fun j ↦ integral_guoBasis_mul_dualZetaC j i)
  choose K2 hK2_nn hK2 using fun i : Fin d ↦
    integral_macroPairing_guoPdeRhs_split hd hγ₀ hγ₁ hb α hord_succ
      (measurable_dualZetaC d i).aestronglyMeasurable
      (dualZetaC_abs_le_qM d i).choose_spec.2
  let K : ℝ := ∑ i : Fin d, (K1 i + K2 i)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ add_nonneg (hK1_nn i) (hK2_nn i)
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht hG_int ↦ ?_⟩
  have hfun_eq : (fun s ↦ macroCrossC d α (h s)) = fun s ↦
      ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
            (guoBasis d ⟨d + 1, by omega⟩) x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaC d i) x :=
    funext fun s ↦ macroCrossC_def d α (h s)
  rw [hfun_eq]
  obtain ⟨_, _, hbd_d1⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
  have hd1_m : AEStronglyMeasurable (guoBasis d ⟨d + 1, by omega⟩) volume :=
    (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
  have hpair_deriv : ∀ i : Fin d,
      HasDerivWithinAt
        (fun s ↦ ∫ x : UnitAddTorus (Fin d),
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
              (guoBasis d ⟨d + 1, by omega⟩) x *
            macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaC d i) x)
        ((∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
                (guoPdeRhs d γ b θ (h t))) (guoBasis d ⟨d + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h t)) (dualZetaC d i) x) +
          ∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                (guoBasis d ⟨d + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                (dualZetaC d i) x)
        (Set.Icc (0 : ℝ) T) t := fun i ↦
    hasDerivWithinAt_integral_macroPairing_mul hd hγ₀ hγ₁ hb hθ_m hθ_bd hs
      hd1_m hbd_d1 (measurable_dualZetaC d i).aestronglyMeasurable
      (dualZetaC_abs_le_qM d i).choose_spec.2 (α + Pi.single i 1) 0 α 0 ht
  refine ⟨_, hasDerivWithinAt_finset_sum_diff _ (fun i _ ↦ hpair_deriv i), ?_⟩
  have hh_sm := hs.smooth t ht
  have hh_fin := hs.enorm_fin t ht
  have hh_nu : HasPhaseNuNorm d γ b m (h t) := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
  have hterm_bd : ∀ i : Fin d,
      ((∫ x : UnitAddTorus (Fin d),
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
              (guoPdeRhs d γ b θ (h t))) (guoBasis d ⟨d + 1, by omega⟩) x *
            macroPairing d (phasePartialDeriv α 0 (h t)) (dualZetaC d i) x) +
        ∫ x : UnitAddTorus (Fin d),
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
              (guoBasis d ⟨d + 1, by omega⟩) x *
            macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
              (dualZetaC d i) x) ≤
        -(kappaC d) * (∫ x : UnitAddTorus (Fin d),
            (torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2) +
          (K1 i + K2 i) *
            (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
              Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
            Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α 0
                (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                (guoBasis d ⟨d + 1, by omega⟩) q.1 * dualZetaC d i q.2) := by
    intro i
    let Hα := phasePartialDeriv α 0 (h t)
    let Hi := phasePartialDeriv (α + Pi.single i 1) 0 (h t)
    let u : UnitAddTorus (Fin d) → ℝ := macroPairing d Hi (guoBasis d ⟨d + 1, by omega⟩)
    have hHi_ord : 0 + (∑ k, (α + Pi.single i 1 : Fin d → ℕ) k +
        ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      omega
    have hbdd_sm2 := hs.hasPhaseBoundedDerivs ht (∑ k, α k + 2)
    have hHi_bdd0 : HasPhaseBoundedDerivs d 0 Hi :=
      (hbdd_sm2.of_le hHi_ord).phasePartialDeriv_bdd (α + Pi.single i 1) 0
    have hHα_ord : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
    have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
      (hbdd_sm2.of_le hHα_ord).phasePartialDeriv_bdd α 0
    have hu_cont : Continuous u := continuous_macroCoord_diff hHi_bdd0 ⟨d + 1, by omega⟩
    have hu_eq : u = torusOnlyDeriv i (macroC d Hα) := funext fun x ↦
      macroPairing_add_single_eq_torusOnlyDeriv hbdd_sm2 hd1_m hbd_d1 i x
    have hu_sq_le_grad : (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) ≤ macroGradSq d Hα := by
      rw [hu_eq, macroGradSq_eq_split hHα_bdd1]
      have h1 : (∫ x, (torusOnlyDeriv i (macroC d Hα) x) ^ 2) ≤
          ∑ r : Fin d, ∫ x, (torusOnlyDeriv r (macroC d Hα) x) ^ 2 :=
        Finset.single_le_sum (f := fun r : Fin d ↦
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv r (macroC d Hα) x) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have ha_nn : 0 ≤ ∑ r : Fin d, ∫ x, (torusOnlyDeriv r (macroA d Hα) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hb_nn : 0 ≤ ∑ r : Fin d, ∑ j : Fin d,
          ∫ x, (torusOnlyDeriv r (macroB d Hα j) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hI1_bd := (le_trans (le_abs_self _)
      (hK1 i hθ_m hθ_bd hθ_rad hh_sm hh_fin hh_nu))
    have hI2_split := hK2 i hθ_m hθ_bd hh_sm hh_fin hh_nu hu_cont (hG_int i)
    have hsplit_val : (∫ x : UnitAddTorus (Fin d), u x * ∑ k : Fin d,
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * dualZetaC d i w) =
        kappaC d * ∫ x : UnitAddTorus (Fin d), (u x) ^ 2 := by
      have heq_x : (fun x : UnitAddTorus (Fin d) ↦ u x * ∑ k : Fin d,
            ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * dualZetaC d i w) =
          fun x ↦ kappaC d * (u x) ^ 2 := funext fun x ↦ by
        rw [sum_macroPairing_coord_guoMacroProj_dualZetaC hd hHα_bdd1 i x, ← hu_eq]
        ring
      rw [heq_x, integral_const_mul]
    rw [hsplit_val] at hI2_split
    have hI2_bd : (∫ x : UnitAddTorus (Fin d),
          u x * macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaC d i) x) ≤
        -(kappaC d * ∫ x : UnitAddTorus (Fin d), (u x) ^ 2) +
          K2 i * Real.sqrt (∫ x, (u x) ^ 2) *
            Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α 0
                (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              (u q.1 * dualZetaC d i q.2) := by
      linarith [(abs_le.mp hI2_split).2]
    have hsqrt_u : Real.sqrt (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) ≤
        Real.sqrt (macroGradSq d Hα) := Real.sqrt_le_sqrt hu_sq_le_grad
    have hD_nn : 0 ≤ Real.sqrt (phaseZeroDissSq d γ b m (h t)) := Real.sqrt_nonneg _
    have h2_step : K2 i * Real.sqrt (∫ x, (u x) ^ 2) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) ≤
        K2 i * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
      have hle_sum : Real.sqrt (∫ x, (u x) ^ 2) ≤
          Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t)) :=
        hsqrt_u.trans (le_add_of_nonneg_right hD_nn)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_sum (hK2_nn i)) hD_nn
    rw [← hu_eq]
    linarith
  have hsum_bd := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_bd i
  refine hsum_bd.trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  dsimp only [K]
  rw [Finset.sum_add_distrib]

end MacroCrossDiff

end MeasureTheory
