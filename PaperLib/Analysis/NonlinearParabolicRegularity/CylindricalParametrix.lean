/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalDriftOp

import PaperLib.Analysis.Normed.NeumannExpansion
import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Short-Time Cylindrical Parabolic Neumann Parametrix

This module proves uniform short-time linear parabolic Neumann solvability on the smooth cylinder
`cylDomain Ω = ℝ × Ω` (`n ≥ 2`) via a Fermi-atlas boundary parametrix and Banach Neumann series.

## Main declarations

* `TauCeti.PDE.exists_shortTime_cylNeumann_sol`: given a `FermiAtlas` `A` for a smooth bounded
  domain `Ω ⊆ ℝⁿ⁻¹`, a localized `C¹` drift `k`, and a shift `Λ : ℝ`, there exists a uniform step
  `δ₀ ∈ (0, 1]` such that on every slab `[t₀, t₁]` with `t₁ - t₀ ≤ δ₀`, every forcing
  `f ∈ HolderSpace (1 / 2) (slab t₀ t₁) ℝ` and every initial datum `u₀ ∈ CkHolderSpace 2 (1 / 2)`
  with `HasHomogLateralNeumann Ω u₀` admit a classical `ParabolicC2HolderSpace (1 / 2)` solution
  `u` of `cylParabolicOpL ... Λ ht u = f` on `closure (cylDomain Ω) × [t₀, t₁]` with
  `u.spatialTrace ⟨t₀, _⟩ = u₀` and homogeneous lateral Neumann BC on every time slice.
-/

public section
noncomputable section

open Filter Set Topology Metric InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity PaperLib.Analysis.PDE PaperLib.Analysis.Normed
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction Laplacian

namespace TauCeti.PDE

section ShortTimeParametrix

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Constant-coefficient heat operator `∂ₜ - Δ + Λ` on a slab. -/
private def heatOpL {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (Λ : ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
  euclideanParabolicOperatorL hα
    (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
    0 (HolderSpace.const (-Λ))

/-- Pointwise multiplication by a fixed `ParabolicC2HolderSpace` cutoff `χ`. -/
private def mulParabolicL {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht →L[ℝ]
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht :=
  (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα χ

private lemma mulParabolicL_apply {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    mulParabolicL hα χ u p = χ p * u p := by
  simp [mulParabolicL]

private lemma norm_mulParabolicL_le {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht) :
    ‖mulParabolicL hα χ‖ ≤ 1200 * ‖χ‖ :=
  norm_mulParabolicC2_le hα χ

private lemma norm_mulParabolicL_apply_le {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    {ht : t₀ < t₁}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht)
    {C_χ B : ℝ} (hχ : ‖χ‖ ≤ C_χ) (hu : ‖u‖ ≤ B) :
    ‖mulParabolicL hα χ u‖ ≤ 1200 * C_χ * B := by
  have h1 : ‖mulParabolicL hα χ‖ ≤ 1200 * C_χ :=
    (norm_mulParabolicL_le hα χ).trans (mul_le_mul_of_nonneg_left hχ (by norm_num))
  have h2 := (mulParabolicL hα χ).le_opNorm u
  have hCχ_nn : 0 ≤ C_χ := (norm_nonneg χ).trans hχ
  have h3 : ‖mulParabolicL hα χ‖ * ‖u‖ ≤ (1200 * C_χ) * B :=
    mul_le_mul h1 hu (norm_nonneg u) (by positivity)
  linarith

/-- Pointwise PDE identity for a single boundary chart parametrix piece
`χ_m * (v ∘ cylInvFunExt)` at any point `p` with `p.space ∈ closure (cylDomain Ω)`. -/
private lemma chart_heat_apply_eq (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hα : (1 / 2 : ℝ≥0) ≤ 1)
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hLip_inv : IsBoundedC2Lip (cylInvFunExt A m) L₀ M₁ L₁ M₂ L₂)
    {L_to : ℝ≥0} (hLip_to : LipschitzWith L_to (cylToFunExt A m))
    (a_m : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (ha_m : ∀ i j p, a_m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space)
    (Λ : ℝ)
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (hv : euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) v =
      evenReflectHolderL hn (compSpatialHolderL hLip_to g))
    {p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁}
    (hp_cl : (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω)) :
    heatOpL hα ht Λ
      (mulParabolicL hα
        (parabolicC2OfCrossSupport (by omega) hα ht
          (A.contDiff_chi m) (A.hasCompactSupport_chi m))
        (compSmoothSpatialParabolicC2 hα hLip_inv v)) p =
      A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * g p +
        heatCommutatorL hα
          (parabolicC2OfCrossSupport (by omega) hα ht
            (A.contDiff_chi m) (A.hasCompactSupport_chi m))
          (compSmoothSpatialParabolicC2 hα hLip_inv v) p -
        parabolicC2OfCrossSupport (by omega) hα ht
          (A.contDiff_chi m) (A.hasCompactSupport_chi m) p *
          ∑ i : Fin n,
            cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space) *
              spatialFDerivL v (slabSpatialMap (cylInvFunExt A m) p)
                (EuclideanSpace.single i 1) := by
  have hn0 : 0 < n := by omega
  let χ := parabolicC2OfCrossSupport hn0 hα ht (A.contDiff_chi m) (A.hasCompactSupport_chi m)
  let w := compSmoothSpatialParabolicC2 hα hLip_inv v
  change heatOpL hα ht Λ (mulParabolicL hα χ w) p =
    A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * g p +
      heatCommutatorL hα χ w p -
      χ p * ∑ i : Fin n,
        cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space) *
          spatialFDerivL v (slabSpatialMap (cylInvFunExt A m) p)
            (EuclideanSpace.single i 1)
  have hleib := heat_mul_eq_mul_heat_add_heatCommutatorL hα χ w
    (timeDerivL_parabolicC2OfCrossSupport hn0 hα ht (A.contDiff_chi m)
      (A.hasCompactSupport_chi m)) Λ p
  change euclideanParabolicOperatorL hα _ 0 (HolderSpace.const (-Λ))
    (mulParabolicL hα χ w) p = _
  rw [mulParabolicL, hleib]
  have hmain : χ p * euclideanParabolicOperatorL hα
      (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
      (HolderSpace.const (-Λ)) w p =
      A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * g p -
        χ p * ∑ i : Fin n,
          cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space) *
            spatialFDerivL v (slabSpatialMap (cylInvFunExt A m) p)
              (EuclideanSpace.single i 1) := by
    by_cases hchi : cylCrossProj (p : ParabolicSpaceTime _).space ∈ tsupport (A.chi m)
    · obtain ⟨hw_nn, hx_box, hto_inv⟩ :=
        cylInvFunExt_nonneg_of_mem_tsupport_chi hn A m hp_cl hchi
      let q := slabSpatialMap (cylInvFunExt A m) p
      have hW_t : timeDerivL w p = timeDerivL v q :=
        timeDerivL_compSmoothSpatialParabolicC2 hα hLip_inv v p
      have hW_val : w p = v q :=
        compSmoothSpatialParabolicC2_apply hα hLip_inv v p
      have hW_lap : ∑ i : Fin n, spatialSecondFDerivL w p
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          ∑ i : Fin n, ∑ j : Fin n,
            cylMetricExt A m i j (cylInvFunExt A m (p : ParabolicSpaceTime _).space) *
              spatialSecondFDerivL v q
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space) *
              spatialFDerivL v q (EuclideanSpace.single i 1) := by
        have h1 := euclideanParabolicOperatorL_one_apply hα w p
        rw [euclideanParabolicOperatorL_apply] at h1
        simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
        have hlapW : ∑ i : Fin n, spatialSecondFDerivL w p
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
            Δ (fun y ↦ w (slabMk y (slabTime p))) (p : ParabolicSpaceTime _).space := by
          linarith
        rw [hlapW]
        have hslice : (fun y ↦ w (slabMk y (slabTime p))) =
            (fun z ↦ v (slabMk z (slabTime p))) ∘ cylInvFunExt A m := by
          ext y
          exact (compSmoothSpatialParabolicC2_apply hα hLip_inv v
            (slabMk y (slabTime p))).trans (by rw [slabSpatialMap_slabMk]; rfl)
        rw [hslice]
        have hv_c2 : ContDiffAt ℝ 2 (fun z ↦ v (slabMk z (slabTime p)))
            (cylInvFunExt A m (p : ParabolicSpaceTime _).space) :=
          (v.contDiff_spatialSlice (slabTime p)).contDiffAt
        rw [laplacian_comp_cylInvFunExt hn A m hp_cl hx_box hv_c2]
        have hq_eq : slabMk (cylInvFunExt A m (p : ParabolicSpaceTime _).space)
            (slabTime p) = q := by
          rw [← slabSpatialMap_slabMk, slabMk_space_slabTime]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [v.fderiv_fderiv_eq (slabTime p), hq_eq]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [v.fderiv_eq (slabTime p), hq_eq]
      have hPm_q : euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) v q = g p := by
        rw [hv, evenReflectHolderL_apply, ← slabMk_space_slabTime q, slabSpaceMap_slabMk,
          absNormal_eq_self_of_nonneg hn (by simpa [q] using hw_nn), slabMk_space_slabTime,
          compSpatialHolderL_apply]
        have hqp : slabSpatialMap (cylToFunExt A m) q = p := by
          apply Subtype.ext
          apply ParabolicSpaceTime.ext
          · rw [space_slabSpatialMap, space_slabSpatialMap]; exact hto_inv
          · rw [time_slabSpatialMap, time_slabSpatialMap]
        rw [hqp]
      have hW_op : euclideanParabolicOperatorL hα
          (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
          (HolderSpace.const (-Λ)) w p =
          g p - ∑ i : Fin n,
            cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space) *
              spatialFDerivL v q (EuclideanSpace.single i 1) := by
        rw [← hPm_q, euclideanParabolicOperatorL_apply, euclideanParabolicOperatorL_apply]
        simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ha_m]
        rw [hW_t, hW_val, hW_lap]
        have hq_sp : (q : ParabolicSpaceTime _).space =
            cylInvFunExt A m (p : ParabolicSpaceTime _).space :=
          space_slabSpatialMap (cylInvFunExt A m) p
        rw [hq_sp]
        ring
      rw [hW_op]
      have hχp : χ p = A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) :=
        parabolicC2OfCrossSupport_apply hn0 hα ht (A.contDiff_chi m)
          (A.hasCompactSupport_chi m) p
      rw [hχp]; ring
    · have h0 : A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) = 0 :=
        image_eq_zero_of_notMem_tsupport hchi
      have hχp : χ p = 0 := by
        rw [parabolicC2OfCrossSupport_apply]; exact h0
      rw [hχp, h0]; ring
  rw [hmain]; ring

/-- Remainder norm estimate for a single boundary chart piece when initial trace vanishes. -/
private lemma norm_chart_rem_le {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hlen1 : t₁ - t₀ ≤ 1)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ≥0}
    (hΦ : LipschitzWith L₀ Φ)
    (χ w v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (d : Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    {C_χ B_w B_v K_d G : ℝ}
    (hχ : ‖χ‖ ≤ C_χ) (hw : ‖w‖ ≤ B_w * G) (hv : ‖v‖ ≤ B_v * G)
    (hK_d_nn : 0 ≤ K_d) (hd : ∀ i, ‖d i‖ ≤ K_d)
    (hw0 : ∀ x, w (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0)
    (hv0 : ∀ x, v (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0) :
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    let C_invH : ℝ := max 1 (((max L₀ 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ))
    ‖heatCommutatorL hα χ w -
      mulHolderL (valueHolderL hα χ)
        (∑ i : Fin n, mulHolderL (d i)
          (compSpatialHolderL hΦ (partialDerivHolderL hα i v)))‖ ≤
      (48 * (n : ℝ) * C_χ * (24 * B_w) +
        24 * C_χ * ((n : ℝ) * K_d * (C_invH * (24 * B_v)))) *
        (t₁ - t₀) ^ (1 / 4 : ℝ) * G := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  intro hα' C_invH
  have hC_χ_nn : 0 ≤ C_χ := (norm_nonneg χ).trans hχ
  have hC_invH_nn : 0 ≤ C_invH := le_trans zero_le_one (le_max_left _ _)
  have hpart1 : ‖heatCommutatorL hα χ w‖ ≤
      48 * (n : ℝ) * C_χ * (24 * B_w) * (t₁ - t₀) ^ (1 / 4 : ℝ) * G := by
    have hc := norm_heatCommutatorL_apply_le hα χ w
    have htz := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero hlen1 w hw0
    have h1 : ‖heatCommutatorL hα χ w‖ ≤
        48 * (n : ℝ) * C_χ * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_w * G)) :=
      hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hχ (by positivity))
        (htz.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
        (by positivity) (by positivity))
    linarith
  have hpart2 : ‖mulHolderL (valueHolderL hα χ)
      (∑ i : Fin n, mulHolderL (d i)
        (compSpatialHolderL hΦ (partialDerivHolderL hα i v)))‖ ≤
      24 * C_χ * ((n : ℝ) * K_d * (C_invH * (24 * B_v))) *
        (t₁ - t₀) ^ (1 / 4 : ℝ) * G := by
    have hχv : ‖valueHolderL hα χ‖ ≤ 24 * C_χ := by
      have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα χ
      linarith [norm_nonneg (spatialFDerivHolderL hα χ)]
    have htzV := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero hlen1 v hv0
    have hVf : ‖spatialFDerivHolderL hα v‖ ≤
        24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_v * G) := by
      have h1 := htzV.trans (mul_le_mul_of_nonneg_left hv (by positivity))
      linarith [norm_nonneg (valueHolderL hα v)]
    have hsum_le : ‖∑ i : Fin n, mulHolderL (d i)
        (compSpatialHolderL hΦ (partialDerivHolderL hα i v))‖ ≤
        (n : ℝ) * K_d * (C_invH * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_v * G))) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin n, ‖mulHolderL (d i)
            (compSpatialHolderL hΦ (partialDerivHolderL hα i v))‖
          ≤ ∑ _i : Fin n,
              K_d * (C_invH * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_v * G))) := by
            refine Finset.sum_le_sum fun i _ ↦ (norm_mulHolderL_apply_le _ _).trans ?_
            have hcomp := (compSpatialHolderL (α := 1 / 2) (F := ℝ) (a := t₀) (b := t₁)
              hΦ).le_of_opNorm_le (norm_compSpatialHolderL_le hΦ) (partialDerivHolderL hα i v)
            have hci : ‖compSpatialHolderL hΦ (partialDerivHolderL hα i v)‖ ≤
                C_invH * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_v * G)) :=
              hcomp.trans (mul_le_mul_of_nonneg_left
                ((norm_partialDerivHolderL_apply_le hα i v).trans hVf) hC_invH_nn)
            exact mul_le_mul (hd i) hci (norm_nonneg _) hK_d_nn
        _ = (n : ℝ) * K_d * (C_invH * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_v * G))) := by
            simp [mul_assoc]
    have hprod := (norm_mulHolderL_apply_le _ _).trans
      (mul_le_mul hχv hsum_le (norm_nonneg _) (by positivity))
    linarith
  exact (norm_sub_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

/-- Remainder norm estimate for the first-order cylindrical drift applied to a zero-trace function.
-/
private lemma norm_drift_rem_le {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hlen1 : t₁ - t₀ ≤ 1)
    (b : Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht)
    {K_k B_u G : ℝ} (hK_nn : 0 ≤ K_k) (hb : ∀ i, ‖b i‖ ≤ K_k) (hu : ‖u‖ ≤ B_u * G)
    (hu0 : ∀ x, u (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0) :
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    ‖-(∑ i : Fin n, mulHolderL (b i) (partialDerivHolderL hα i u))‖ ≤
      (n : ℝ) * K_k * (24 * B_u) * (t₁ - t₀) ^ (1 / 4 : ℝ) * G := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  intro hα'
  rw [norm_neg]
  have htz := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero hlen1 u hu0
  have huf : ‖spatialFDerivHolderL hα u‖ ≤
      24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_u * G) := by
    have h1 := htz.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    linarith [norm_nonneg (valueHolderL hα u)]
  have hsum : ‖∑ i : Fin n, mulHolderL (b i) (partialDerivHolderL hα i u)‖ ≤
      (n : ℝ) * (K_k * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_u * G))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖mulHolderL (b i) (partialDerivHolderL hα i u)‖
        ≤ ∑ _i : Fin n, (K_k * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_u * G))) := by
          refine Finset.sum_le_sum fun i _ ↦ (norm_mulHolderL_apply_le _ _).trans ?_
          exact mul_le_mul (hb i)
            ((norm_partialDerivHolderL_apply_le hα i u).trans huf)
            (norm_nonneg _) hK_nn
      _ = (n : ℝ) * (K_k * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (B_u * G))) := by simp
  linarith

/-- Every boundary chart parametrix piece `χ_m * (v ∘ cylInvFunExt)` built from an even-in-`w₁`
function `v` satisfies the homogeneous lateral Neumann boundary condition at every time slice. -/
private lemma hasHomogLateralNeumann_chart_piece (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain Ω)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : (1 / 2 : ℝ≥0) ≤ 1)
    {L₀ : ℝ≥0} {M₁ : ℝ} {L₁ : ℝ≥0} {M₂ : ℝ} {L₂ : ℝ≥0}
    (hLip_inv : IsBoundedC2Lip (cylInvFunExt A m) L₀ M₁ L₁ M₂ L₂)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (hv_even : compSpatialL (1 / 2 : ℝ≥0) ℝ ht (reflectNormalCLM hn) v = v)
    (t : Icc t₀ t₁) :
    HasHomogLateralNeumann Ω
      (fun x ↦ mulParabolicL hα
        (parabolicC2OfCrossSupport (by omega) hα ht
          (A.contDiff_chi m) (A.hasCompactSupport_chi m))
        (compSmoothSpatialParabolicC2 hα hLip_inv v) (slabMk x t)) := by
  have hn0 : 0 < n := by omega
  let χ := parabolicC2OfCrossSupport hn0 hα ht (A.contDiff_chi m) (A.hasCompactSupport_chi m)
  rw [hasHomogLateralNeumann_iff]
  intro x hx ν' hν
  have heq : (fun x' ↦ mulParabolicL hα χ
      (compSmoothSpatialParabolicC2 hα hLip_inv v) (slabMk x' t)) =
      fun x' ↦ A.chi m (cylCrossProj x') * v (slabMk (cylInvFunExt A m x') t) := by
    ext x'
    rw [mulParabolicL_apply, parabolicC2OfCrossSupport_apply, space_slabMk]
    exact congrArg (A.chi m (cylCrossProj x') * ·)
      ((compSmoothSpatialParabolicC2_apply hα hLip_inv v (slabMk x' t)).trans
        (by rw [slabSpatialMap_slabMk]))
  change inner ℝ (gradient (fun x' ↦ mulParabolicL hα χ
    (compSmoothSpatialParabolicC2 hα hLip_inv v) (slabMk x' t)) x) (cylLiftNormal ν') = 0
  rw [heq]
  exact inner_grad_pushChart_cylLiftNormal_eq_zero hn hΩ A m
    (fun w ↦ (v.hasSpatialFDerivAt t w).differentiableAt)
    (fun w hw ↦ fderiv_single_one_eq_zero_of_compSpatialL_reflect_eq_self hn hv_even t hw) hx hν

/-- **Short-time linear Neumann existence on the smooth cylinder `ℝ × Ω`**: for `n ≥ 2`, a smooth
bounded cross-section `Ω ⊆ ℝⁿ⁻¹` with `FermiAtlas` `A`, a localized `C¹` drift `k` on `[-x₀, 0]`,
and a shift `Λ : ℝ`, there exists a uniform time step `δ₀ ∈ (0, 1]` depending only on
`(A, k, x₀, Λ)` such that on every slab `[t₀, t₁]` with `t₁ - t₀ ≤ δ₀`, every
`f ∈ HolderSpace (1 / 2) (slab t₀ t₁) ℝ` and every `u₀ ∈ CkHolderSpace 2 (1 / 2)` satisfying
`HasHomogLateralNeumann Ω u₀` admit a `ParabolicC2HolderSpace (1 / 2)` solution `u` of
`∂ₜ u - Δ u + ⟪k, ∇u⟫ + Λ u = f` (`cylParabolicOpL`) on `closure (cylDomain Ω) × [t₀, t₁]` with
`u.spatialTrace ⟨t₀, _⟩ = u₀` and homogeneous lateral Neumann BC at every time slice. -/
theorem exists_shortTime_cylNeumann_sol (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ δ₀ →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0)
              (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
          (u₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
          HasHomogLateralNeumann Ω u₀ →
          ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht,
            (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
              (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
                cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
                  (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
                  Λ ht u p = f p) ∧
            u.spatialTrace ⟨t₀, left_mem_Icc.mpr ht.le⟩ = u₀ ∧
            (∀ t : Icc t₀ t₁, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))) := by
  have hn0 : 0 < n := by omega
  have hα0 : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := hα1.le
  have hk_cd : ContDiff ℝ 1 k := (hasLocalizedCylDrift_iff.mp hk).2.1
  have hk_R : (0 : ℝ) ≤ x₀ := (hasLocalizedCylDrift_iff.mp hk).1.le
  obtain ⟨K_A, hK_A_nn, hA_met⟩ := exists_cylMetricHolder hn hα A
  obtain ⟨K_k, hK_k_nn, hK_k_all⟩ := exists_norm_cylDriftField_le hn0 A hk_cd hk_R
  have hK_k : ∀ {t₀ t₁ : ℝ} (i : Fin n),
      ‖cylDriftField hn0 A hk_cd hk_R hα t₀ t₁ i‖ ≤ K_k :=
    fun {t₀ t₁} i ↦ hK_k_all hα i
  obtain ⟨K_d, hK_d_nn, hK_d_all⟩ := exists_cylChartDriftHolder hn A
  have hK_d : ∀ {t₀ t₁ : ℝ} (m : Fin A.numCharts) (i : Fin n),
      ∃ d : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ,
        (∀ p, d p = cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space)) ∧
        ‖d‖ ≤ K_d :=
    fun {t₀ t₁} m i ↦ hK_d_all hα m i
  have hinv_ex : ∀ m : Fin A.numCharts,
      ∃ L₀ M₁ L₁ M₂ L₂,
        IsBoundedC2Lip (cylInvFunExt A m) L₀ M₁ L₁ M₂ L₂ := fun m ↦
    exists_isBoundedC2Lip_cylInvFunExt hn0 A m
  have hto_ex : ∀ m : Fin A.numCharts,
      ∃ L₀ : ℝ≥0, LipschitzWith L₀ (cylToFunExt A m) := fun m ↦ by
    obtain ⟨L₀, M₁, L₁, M₂, L₂, hLip⟩ := exists_isBoundedC2Lip_cylToFunExt hn0 A m
    exact ⟨L₀, (isBoundedC2Lip_iff.mp hLip).2.1⟩
  let L_inv : Fin A.numCharts → ℝ≥0 := fun m ↦ (hinv_ex m).choose
  let M₁_inv : Fin A.numCharts → ℝ := fun m ↦ (hinv_ex m).choose_spec.choose
  let L₁_inv : Fin A.numCharts → ℝ≥0 := fun m ↦ (hinv_ex m).choose_spec.choose_spec.choose
  let M₂_inv : Fin A.numCharts → ℝ :=
    fun m ↦ (hinv_ex m).choose_spec.choose_spec.choose_spec.choose
  let L₂_inv : Fin A.numCharts → ℝ≥0 :=
    fun m ↦ (hinv_ex m).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hLip_inv : ∀ m : Fin A.numCharts,
      IsBoundedC2Lip (cylInvFunExt A m)
        (L_inv m) (M₁_inv m) (L₁_inv m) (M₂_inv m) (L₂_inv m) :=
    fun m ↦ (hinv_ex m).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let L_to : Fin A.numCharts → ℝ≥0 := fun m ↦ (hto_ex m).choose
  have hLip_to : ∀ m : Fin A.numCharts, LipschitzWith (L_to m) (cylToFunExt A m) :=
    fun m ↦ (hto_ex m).choose_spec
  let M_coeff : ℝ := max (max 1 K_A) |Λ|
  have hM_coeff_nn : 0 ≤ M_coeff :=
    le_trans zero_le_one ((le_max_left 1 K_A).trans (le_max_left _ _))
  obtain ⟨C_par, hC_par_pos, hC_par⟩ := exists_norm_euclideanCauchyDataCLE_symm_le
    (ι := Fin n) hα0 hα1 (by norm_num : (0 : ℝ) < 1 / 2) (3 : ℝ) hM_coeff_nn zero_le_one
  let C_χ0 : ℝ := ‖ckHolder2OfCrossSupport hn0 hα A.contDiff_chi0 A.hasCompactSupport_chi0‖
  let C_χ : Fin A.numCharts → ℝ := fun m ↦
    ‖ckHolder2OfCrossSupport hn0 hα (A.contDiff_chi m) (A.hasCompactSupport_chi m)‖
  let C_to : Fin A.numCharts → ℝ :=
    fun m ↦ max 1 (((max (L_to m) 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ))
  let C_invH : Fin A.numCharts → ℝ :=
    fun m ↦ max 1 (((max (L_inv m) 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ))
  let C_comp : Fin A.numCharts → ℝ := fun m ↦
    compSmoothBound (1 / 2 : ℝ≥0) (L_inv m) (M₁_inv m) (L₁_inv m) (M₂_inv m) (L₂_inv m)
  have hC_comp_nn : ∀ m, 0 ≤ C_comp m := fun m ↦
    compSmoothBound_nonneg _ _ (isBoundedC2Lip_iff.mp (hLip_inv m)).2.2.1 _
      (isBoundedC2Lip_iff.mp (hLip_inv m)).2.2.2.2.2.1 _
  have hC_to_nn : ∀ m, 0 ≤ C_to m := fun m ↦ le_trans zero_le_one (le_max_left _ _)
  have hC_invH_nn : ∀ m, 0 ≤ C_invH m := fun m ↦ le_trans zero_le_one (le_max_left _ _)
  let C_Q : ℝ := 1200 * C_χ0 * C_par +
    ∑ m : Fin A.numCharts, 1200 * C_χ m * (C_comp m * (C_par * C_to m))
  let C_R : ℝ :=
    48 * (n : ℝ) * C_χ0 * (24 * C_par) +
    (∑ m : Fin A.numCharts,
      (48 * (n : ℝ) * C_χ m * (24 * (C_comp m * (C_par * C_to m))) +
       24 * C_χ m * ((n : ℝ) * K_d * (C_invH m * (24 * (C_par * C_to m)))))) +
    (n : ℝ) * K_k * (24 * C_Q)
  have hC_Q_nn : 0 ≤ C_Q := by
    have hsum_nn : 0 ≤ ∑ m : Fin A.numCharts,
        1200 * C_χ m * (C_comp m * (C_par * C_to m)) :=
      Finset.sum_nonneg fun m _ ↦ by
        have := hC_comp_nn m; have := hC_to_nn m; positivity
    positivity
  have hC_R_nn : 0 ≤ C_R := by
    have hsum_nn : 0 ≤ ∑ m : Fin A.numCharts,
        (48 * (n : ℝ) * C_χ m * (24 * (C_comp m * (C_par * C_to m))) +
         24 * C_χ m * ((n : ℝ) * K_d * (C_invH m * (24 * (C_par * C_to m))))) :=
      Finset.sum_nonneg fun m _ ↦ by
        have := hC_comp_nn m; have := hC_to_nn m; have := hC_invH_nn m; positivity
    positivity
  let δ₀ : ℝ := min 1 ((1 / (2 * (C_R + 1))) ^ 4)
  have hden_pos : 0 < 2 * (C_R + 1) := by linarith
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (pow_pos (div_pos one_pos hden_pos) 4)
  have hδ₀_le : δ₀ ≤ 1 := min_le_left _ _
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, fun {t₀ t₁} ht hlen f u₀ hu₀_neu ↦ ?_⟩
  have hlen1 : t₁ - t₀ ≤ 1 := hlen.trans hδ₀_le
  let a_id : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    fun i j ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  let c_Λ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.const (-Λ)
  have ha_id_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun i j ↦ a_id i j p).toQuadraticForm' ξ := fun p ξ ↦ by
    have h1 : (Matrix.of fun i j ↦ a_id i j p) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [a_id]
    rw [h1, PDE.toQuadraticForm'_one]; nlinarith [sq_nonneg ‖ξ‖]
  have ha_id_high : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      (Matrix.of fun i j ↦ a_id i j p).toQuadraticForm' ξ ≤ 3 * ‖ξ‖ ^ 2 := fun p ξ ↦ by
    have h1 : (Matrix.of fun i j ↦ a_id i j p) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [a_id]
    rw [h1, PDE.toQuadraticForm'_one]; nlinarith [sq_nonneg ‖ξ‖]
  have ha_id_norm : ∀ i j, ‖a_id i j‖ ≤ M_coeff := fun i j ↦ by
    have h1 : ‖a_id i j‖ ≤ 1 := (HolderSpace.norm_const_le _).trans (by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
    exact h1.trans ((le_max_left 1 K_A).trans (le_max_left _ _))
  have hc_Λ_norm : ‖c_Λ‖ ≤ M_coeff :=
    (HolderSpace.norm_const_le _).trans (by
      rw [Real.norm_eq_abs, abs_neg]; exact le_max_right (max 1 K_A) |Λ|)
  have hzero_norm : ∀ i : Fin n,
      ‖(0 : Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ) i‖ ≤ M_coeff := fun _ ↦ by
    simp [hM_coeff_nn]
  -- Interior solver `S₀`, cutoff `χ₀_par`, piece `Q₀`, and remainder `R₀`.
  let e₀ := euclideanCauchyDataCLE ht hα0 hα1 a_id 0 c_Λ
    (by norm_num : (0 : ℝ) < 1 / 2) ha_id_low
  let S₀ : HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    e₀.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ
        (HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
        (CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ))
  have hS₀_norm : ∀ g, ‖S₀ g‖ ≤ C_par * ‖g‖ := fun g ↦ by
    have h := (hC_par ht hlen1 a_id 0 c_Λ ha_id_low ha_id_high ha_id_norm hzero_norm hc_Λ_norm).1
      g 0
    have hEq : S₀ g = e₀.symm (g, 0) := rfl
    rw [hEq]
    simpa [e₀] using h
  have hS₀_eq : ∀ g, heatOpL hα ht Λ (S₀ g) = g ∧
      (S₀ g).spatialTrace ⟨t₀, left_mem_Icc.mpr ht.le⟩ = 0 := fun g ↦
    (euclideanCauchyDataCLE_symm_eq_iff ht hα0 hα1 a_id 0 c_Λ (by norm_num) ha_id_low g 0
      (S₀ g)).mp rfl
  let χ₀_par := parabolicC2OfCrossSupport hn0 hα ht A.contDiff_chi0 A.hasCompactSupport_chi0
  have hχ₀_norm : ‖χ₀_par‖ ≤ C_χ0 := by
    dsimp only [χ₀_par, C_χ0]
    exact norm_parabolicC2OfCrossSupport_le hn0 hα ht A.contDiff_chi0 A.hasCompactSupport_chi0
  let Q₀ := (mulParabolicL hα χ₀_par).comp S₀
  let R₀ := (heatCommutatorL hα χ₀_par).comp S₀
  -- Boundary chart metrics, drift lifts, solvers `S_m`, pullbacks `W_m`, and pieces `Q_m`.
  let a_m : Fin A.numCharts → Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    fun m ↦ (hA_met (a := t₀) (b := t₁) m).choose
  have ha_m_eq : ∀ m i j p,
      a_m m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space :=
    fun m ↦ (hA_met (a := t₀) (b := t₁) m).choose_spec.1
  have ha_m_par : ∀ m, IsUniformlyParabolic (a_m m) (1 / 2) 3 :=
    fun m ↦ (hA_met (a := t₀) (b := t₁) m).choose_spec.2.1
  have ha_m_norm : ∀ m i j, ‖a_m m i j‖ ≤ M_coeff := fun m i j ↦
    ((hA_met (a := t₀) (b := t₁) m).choose_spec.2.2 i j).trans
      ((le_max_right 1 K_A).trans (le_max_left _ _))
  have ha_m_low : ∀ m p (ξ : EuclideanSpace ℝ (Fin n)),
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_m m i j p).toQuadraticForm' ξ :=
    fun m p ξ ↦ ((isUniformlyParabolic_iff.mp (ha_m_par m)).2 p ξ).1
  have ha_m_high : ∀ m p (ξ : EuclideanSpace ℝ (Fin n)),
      (Matrix.of fun i j ↦ a_m m i j p).toQuadraticForm' ξ ≤ 3 * ‖ξ‖ ^ 2 :=
    fun m p ξ ↦ ((isUniformlyParabolic_iff.mp (ha_m_par m)).2 p ξ).2
  let d_m : Fin A.numCharts → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    fun m i ↦ (hK_d (t₀ := t₀) (t₁ := t₁) m i).choose
  have hd_m_eq : ∀ m i p,
      d_m m i p = cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space) :=
    fun m i ↦ (hK_d (t₀ := t₀) (t₁ := t₁) m i).choose_spec.1
  have hd_m_norm : ∀ m i, ‖d_m m i‖ ≤ K_d :=
    fun m i ↦ (hK_d (t₀ := t₀) (t₁ := t₁) m i).choose_spec.2
  let PullH : Fin A.numCharts →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    fun m ↦ (evenReflectHolderL hn (α := 1 / 2) (a := t₀) (b := t₁)).comp
      (compSpatialHolderL (hLip_to m))
  have hPullH_norm : ∀ m g, ‖PullH m g‖ ≤ C_to m * ‖g‖ := fun m g ↦ by
    have h1 := (evenReflectHolderL hn (α := 1 / 2) (Y := ℝ)
      (a := t₀) (b := t₁)).le_of_opNorm_le
      (norm_evenReflectHolderL_le_one hn) (compSpatialHolderL (hLip_to m) g)
    have h2 := (compSpatialHolderL (α := 1 / 2) (F := ℝ) (a := t₀) (b := t₁)
      (hLip_to m)).le_of_opNorm_le (norm_compSpatialHolderL_le (hLip_to m)) g
    rw [one_mul] at h1
    exact h1.trans h2
  let S_m : Fin A.numCharts →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht := fun m ↦
    ((euclideanCauchyDataCLE ht hα0 hα1 (a_m m) 0 c_Λ (by norm_num : (0 : ℝ) < 1 / 2)
      (ha_m_low m)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ _ _)).comp (PullH m)
  have hS_m_norm : ∀ m g, ‖S_m m g‖ ≤ C_par * C_to m * ‖g‖ := fun m g ↦ by
    have h := (hC_par ht hlen1 (a_m m) 0 c_Λ (ha_m_low m) (ha_m_high m) (ha_m_norm m)
      hzero_norm hc_Λ_norm).1 (PullH m g) 0
    simp only [norm_zero, add_zero] at h
    have hEq : S_m m g = (euclideanCauchyDataCLE ht hα0 hα1 (a_m m) 0 c_Λ
      (by norm_num : (0 : ℝ) < 1 / 2) (ha_m_low m)).symm (PullH m g, 0) := rfl
    rw [hEq]
    calc _ ≤ C_par * ‖PullH m g‖ := h
      _ ≤ C_par * (C_to m * ‖g‖) := mul_le_mul_of_nonneg_left (hPullH_norm m g) hC_par_pos.le
      _ = C_par * C_to m * ‖g‖ := by ring
  have hS_m_eq : ∀ m g,
      euclideanParabolicOperatorL hα (a_m m) 0 c_Λ (S_m m g) = PullH m g ∧
      (S_m m g).spatialTrace ⟨t₀, left_mem_Icc.mpr ht.le⟩ = 0 := fun m g ↦
    (euclideanCauchyDataCLE_symm_eq_iff ht hα0 hα1 (a_m m) 0 c_Λ (by norm_num) (ha_m_low m)
      (PullH m g) 0 (S_m m g)).mp rfl
  have hS_m_even : ∀ m g,
      compSpatialL (1 / 2 : ℝ≥0) ℝ ht (reflectNormalCLM hn) (S_m m g) = S_m m g := fun m g ↦
    compSpatialL_reflect_eq_self_of_even_cauchy hn hα0 hα1 A m ht (a_m m) (ha_m_eq m)
      (by norm_num) (ha_m_low m) Λ (PullH m g)
      (fun p ↦ by
        rw [slabSpaceMap_reflectNormalCLM_eq]
        exact evenReflectHolderL_reflect hn (compSpatialHolderL (hLip_to m) g) p) 0
      (fun _ ↦ by simp)
  let W_m : Fin A.numCharts →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    fun m ↦ (compSmoothSpatialParabolicC2 hα (hLip_inv m)).comp (S_m m)
  have hW_m_norm : ∀ m g,
      ‖W_m m g‖ ≤ C_comp m * (C_par * C_to m) * ‖g‖ := fun m g ↦ by
    have h1 := norm_compSmoothSpatialParabolicC2_le (F := ℝ) (hab := ht) hα (hLip_inv m)
    have h2 := (compSmoothSpatialParabolicC2 (F := ℝ) (hab := ht) hα (hLip_inv m)).le_opNorm
      (S_m m g)
    have h3 : ‖compSmoothSpatialParabolicC2 (F := ℝ) (hab := ht) hα (hLip_inv m)‖ *
        ‖S_m m g‖ ≤ C_comp m * ‖S_m m g‖ := by
      dsimp only [C_comp]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (S_m m g))
    have h4 : C_comp m * ‖S_m m g‖ ≤ C_comp m * (C_par * C_to m * ‖g‖) :=
      mul_le_mul_of_nonneg_left (hS_m_norm m g) (hC_comp_nn m)
    have hEq : W_m m g = compSmoothSpatialParabolicC2 (F := ℝ) (hab := ht) hα
        (hLip_inv m) (S_m m g) := rfl
    rw [hEq]
    linarith
  let χ_par : Fin A.numCharts →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    fun m ↦ parabolicC2OfCrossSupport hn0 hα ht (A.contDiff_chi m) (A.hasCompactSupport_chi m)
  have hχ_norm : ∀ m, ‖χ_par m‖ ≤ C_χ m := fun m ↦ by
    dsimp only [χ_par, C_χ]
    exact norm_parabolicC2OfCrossSupport_le hn0 hα ht (A.contDiff_chi m) (A.hasCompactSupport_chi m)
  let Q_m : Fin A.numCharts →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    fun m ↦ (mulParabolicL hα (χ_par m)).comp (W_m m)
  let Q : HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    Q₀ + ∑ m : Fin A.numCharts, Q_m m
  have hQ_norm : ∀ g, ‖Q g‖ ≤ C_Q * ‖g‖ := fun g ↦ by
    have hQ0_g : ‖Q₀ g‖ ≤ 1200 * C_χ0 * C_par * ‖g‖ := by
      have hEq : Q₀ g = mulParabolicL hα χ₀_par (S₀ g) := rfl
      rw [hEq]
      exact (norm_mulParabolicL_apply_le hα χ₀_par (S₀ g) hχ₀_norm
        (hS₀_norm g)).trans_eq (by ring)
    have hQm_g : ∀ m,
        ‖Q_m m g‖ ≤ 1200 * C_χ m * (C_comp m * (C_par * C_to m)) * ‖g‖ := fun m ↦ by
      have hEq : Q_m m g = mulParabolicL hα (χ_par m) (W_m m g) := rfl
      rw [hEq]
      exact (norm_mulParabolicL_apply_le hα (χ_par m) (W_m m g) (hχ_norm m)
        (hW_m_norm m g)).trans_eq (by ring)
    have hQ_eq : Q g = Q₀ g + ∑ m : Fin A.numCharts, Q_m m g := by
      simp [Q]
    rw [hQ_eq]
    have hna := norm_add_le (Q₀ g) (∑ m : Fin A.numCharts, Q_m m g)
    have hns := norm_sum_le (Finset.univ : Finset (Fin A.numCharts)) (fun m ↦ Q_m m g)
    have hsum : ∑ m : Fin A.numCharts, ‖Q_m m g‖ ≤
        ∑ m : Fin A.numCharts, 1200 * C_χ m * (C_comp m * (C_par * C_to m)) * ‖g‖ :=
      Finset.sum_le_sum fun m _ ↦ hQm_g m
    have hC : 1200 * C_χ0 * C_par * ‖g‖ +
        ∑ m : Fin A.numCharts, 1200 * C_χ m * (C_comp m * (C_par * C_to m)) * ‖g‖ =
        C_Q * ‖g‖ := by
      rw [← Finset.sum_mul]; dsimp only [C_Q]; ring
    linarith
  -- Zero initial trace of `S₀ g`, `S_m m g`, `W_m m g`, and `Q g`.
  have hS₀_zero : ∀ g x,
      S₀ g (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0 := fun g x ↦ by
    rw [← spatialTrace_apply, (hS₀_eq g).2]; simp
  have hS_m_zero : ∀ m g x,
      S_m m g (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0 := fun m g x ↦ by
    rw [← spatialTrace_apply, (hS_m_eq m g).2]; simp
  have hW_m_zero : ∀ m g x,
      W_m m g (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0 := fun m g x ↦ by
    change compSmoothSpatialParabolicC2 hα (hLip_inv m) (S_m m g)
      (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0
    rw [compSmoothSpatialParabolicC2_apply, slabSpatialMap_slabMk]
    exact hS_m_zero m g (cylInvFunExt A m x)
  have hQ_zero : ∀ g x, Q g (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0 := fun g x ↦ by
    have hQ_eq : Q g = Q₀ g + ∑ m : Fin A.numCharts, Q_m m g := by
      simp [Q]
    rw [hQ_eq, ParabolicC2HolderSpace.add_apply, eval_finset_sum_parabolicC2]
    have h0 : Q₀ g (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0 := by
      change mulParabolicL hα χ₀_par (S₀ g) _ = 0
      rw [mulParabolicL_apply, hS₀_zero g x, mul_zero]
    have hm : ∑ m : Fin A.numCharts,
        Q_m m g (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      change mulParabolicL hα (χ_par m) (W_m m g) _ = 0
      rw [mulParabolicL_apply, hW_m_zero m g x, mul_zero]
    rw [h0, hm, add_zero]
  -- Remainder operators `R_m`, `D_k`, and total remainder `R`.
  let R_m : Fin A.numCharts →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ := fun m ↦
    (heatCommutatorL hα (χ_par m)).comp (W_m m) -
    (mulHolderL (valueHolderL hα (χ_par m))).comp
      (∑ i : Fin n,
        (mulHolderL (d_m m i)).comp
          ((compSpatialHolderL (isBoundedC2Lip_iff.mp (hLip_inv m)).2.1).comp
            ((partialDerivHolderL hα i).comp (S_m m))))
  let D_k : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht →L[ℝ]
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    -(∑ i : Fin n,
      (mulHolderL (cylDriftField hn0 A hk_cd hk_R hα t₀ t₁ i)).comp (partialDerivHolderL hα i))
  let R : HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ →L[ℝ]
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    R₀ + (∑ m : Fin A.numCharts, R_m m) + D_k.comp Q
  have hR_bound : ‖R‖ ≤ 1 / 2 := by
    have hR_le : ‖R‖ ≤ C_R * (t₁ - t₀) ^ (1 / 4 : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
      have hR0_g : ‖R₀ g‖ ≤ 48 * (n : ℝ) * C_χ0 * (24 * C_par) *
          (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖g‖ := by
        have hc := norm_heatCommutatorL_apply_le hα χ₀_par (S₀ g)
        have htz := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero hlen1
          (S₀ g) (hS₀_zero g)
        have h1 : ‖R₀ g‖ ≤
            48 * (n : ℝ) * C_χ0 * (24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * (C_par * ‖g‖)) :=
          hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hχ₀_norm (by positivity))
            (htz.trans (mul_le_mul_of_nonneg_left (hS₀_norm g) (by positivity)))
            (by positivity) (by positivity))
        linarith
      have hRm_g : ∀ m, ‖R_m m g‖ ≤
          (48 * (n : ℝ) * C_χ m * (24 * (C_comp m * (C_par * C_to m))) +
           24 * C_χ m * ((n : ℝ) * K_d * (C_invH m * (24 * (C_par * C_to m))))) *
            (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖g‖ := fun m ↦ by
        have hEq : R_m m g = heatCommutatorL hα (χ_par m) (W_m m g) -
            mulHolderL (valueHolderL hα (χ_par m))
              (∑ i : Fin n, mulHolderL (d_m m i)
                (compSpatialHolderL (isBoundedC2Lip_iff.mp (hLip_inv m)).2.1
                  (partialDerivHolderL hα i (S_m m g)))) := by
          simp [R_m]
        rw [hEq]
        exact norm_chart_rem_le hlen1 (isBoundedC2Lip_iff.mp (hLip_inv m)).2.1
          (χ_par m) (W_m m g) (S_m m g) (d_m m) (hχ_norm m) (hW_m_norm m g) (hS_m_norm m g)
          hK_d_nn (hd_m_norm m) (hW_m_zero m g) (hS_m_zero m g)
      have hDk_g : ‖D_k (Q g)‖ ≤
          (n : ℝ) * K_k * (24 * C_Q) * (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖g‖ := by
        have hEq : D_k (Q g) = -(∑ i : Fin n, mulHolderL (cylDriftField hn0 A hk_cd hk_R hα t₀ t₁ i)
            (partialDerivHolderL hα i (Q g))) := by
          simp [D_k]
        rw [hEq]
        exact norm_drift_rem_le hlen1 (cylDriftField hn0 A hk_cd hk_R hα t₀ t₁) (Q g)
          hK_k_nn hK_k (hQ_norm g) (hQ_zero g)
      have hRg_eq : R g = R₀ g + (∑ m : Fin A.numCharts, R_m m g) + D_k (Q g) := by
        simp [R]
      rw [hRg_eq]
      have hsum_Rm : ‖∑ m : Fin A.numCharts, R_m m g‖ ≤
          (∑ m : Fin A.numCharts,
            (48 * (n : ℝ) * C_χ m * (24 * (C_comp m * (C_par * C_to m))) +
             24 * C_χ m * ((n : ℝ) * K_d * (C_invH m * (24 * (C_par * C_to m)))))) *
            (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖g‖ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ m : Fin A.numCharts, ‖R_m m g‖
            ≤ ∑ m : Fin A.numCharts,
                (48 * (n : ℝ) * C_χ m * (24 * (C_comp m * (C_par * C_to m))) +
                 24 * C_χ m * ((n : ℝ) * K_d * (C_invH m * (24 * (C_par * C_to m))))) *
                (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖g‖ := Finset.sum_le_sum fun m _ ↦ hRm_g m
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      calc ‖R₀ g + (∑ m : Fin A.numCharts, R_m m g) + D_k (Q g)‖
          ≤ ‖R₀ g‖ + ‖∑ m : Fin A.numCharts, R_m m g‖ + ‖D_k (Q g)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := add_le_add (add_le_add hR0_g hsum_Rm) hDk_g
        _ = C_R * (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖g‖ := by dsimp only [C_R]; ring
    have hpow : (t₁ - t₀) ^ (1 / 4 : ℝ) ≤ 1 / (2 * (C_R + 1)) := by
      have h1 : t₁ - t₀ ≤ (1 / (2 * (C_R + 1))) ^ 4 := hlen.trans (min_le_right _ _)
      have h2 := Real.rpow_le_rpow (sub_nonneg.mpr ht.le) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h3 : ((1 / (2 * (C_R + 1))) ^ 4) ^ (1 / 4 : ℝ) = 1 / (2 * (C_R + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    calc ‖R‖ ≤ C_R * (t₁ - t₀) ^ (1 / 4 : ℝ) := hR_le
      _ ≤ C_R * (1 / (2 * (C_R + 1))) := mul_le_mul_of_nonneg_left hpow hC_R_nn
      _ ≤ (C_R + 1) * (1 / (2 * (C_R + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show C_R + 1 ≠ 0 by linarith]
  -- Parametrix identity on `closure (cylDomain Ω) × [t₀, t₁]`.
  have hparam_id : ∀ (g : HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
      (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL hn0 A hk_cd hk_R hα Λ ht (Q g) p = (g + R g) p := by
    intro g p hp_cl
    have hsplit : cylParabolicOpL hn0 A hk_cd hk_R hα Λ ht (Q g) p =
        heatOpL hα ht Λ (Q g) p + D_k (Q g) p := by
      rw [cylParabolicOpL_eq_euclidean, heatOpL, euclideanParabolicOperatorL_apply,
        euclideanParabolicOperatorL_apply]
      simp only [Pi.zero_apply, HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        D_k, _root_.neg_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, HolderSpace.neg_apply, HolderSpace.sum_apply,
        mulHolderL_apply, partialDerivHolderL_apply]
      ring
    have hheat_Q : heatOpL hα ht Λ (Q g) p =
        heatOpL hα ht Λ (Q₀ g) p + ∑ m : Fin A.numCharts, heatOpL hα ht Λ (Q_m m g) p := by
      have hQ_eq : Q g = Q₀ g + ∑ m : Fin A.numCharts, Q_m m g := by
        simp [Q]
      rw [hQ_eq, map_add, map_sum, HolderSpace.add_apply, HolderSpace.sum_apply]
    have hheat_Q0 : heatOpL hα ht Λ (Q₀ g) p =
        A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * g p + R₀ g p := by
      have h := heat_mul_eq_mul_heat_add_heatCommutatorL hα χ₀_par (S₀ g)
        (timeDerivL_parabolicC2OfCrossSupport hn0 hα ht A.contDiff_chi0 A.hasCompactSupport_chi0)
        Λ p
      have hS := (hS₀_eq g).1
      rw [heatOpL] at hS
      rw [hS] at h
      simpa [heatOpL, Q₀, mulParabolicL, R₀, χ₀_par] using h
    have hheat_Qm : ∀ m : Fin A.numCharts, heatOpL hα ht Λ (Q_m m g) p =
        A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * g p + R_m m g p := fun m ↦ by
      have h := chart_heat_apply_eq hn A m hα (hLip_inv m) (hLip_to m) (a_m m) (ha_m_eq m) Λ g
        (S_m m g) (hS_m_eq m g).1 hp_cl
      change heatOpL hα ht Λ
        (mulParabolicL hα
          (parabolicC2OfCrossSupport hn0 hα ht (A.contDiff_chi m) (A.hasCompactSupport_chi m))
          (compSmoothSpatialParabolicC2 hα (hLip_inv m) (S_m m g))) p = _
      rw [h]
      simp only [R_m, _root_.sub_apply, ContinuousLinearMap.comp_apply, HolderSpace.sub_apply,
        mulHolderL_apply, valueHolderL_apply, FunLike.coe_sum, Finset.sum_apply,
        HolderSpace.sum_apply, compSpatialHolderL_apply, partialDerivHolderL_apply, hd_m_eq,
        χ_par, W_m]
      ring
    rw [hsplit, hheat_Q, hheat_Q0]
    simp_rw [hheat_Qm, Finset.sum_add_distrib]
    have hpu : A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * g p +
        ∑ m : Fin A.numCharts, A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * g p =
        g p := by
      rw [← Finset.sum_mul, ← add_mul, A.sum_eq_one_on_closure
        (by rwa [closure_cylDomain hn0] at hp_cl), one_mul]
    simp only [HolderSpace.add_apply, R, _root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, HolderSpace.sum_apply]
    linarith
  -- Solve `g + R g = f - P_cyl Λ (constTimeParabolicC2 ht u₀)` via Banach Neumann series.
  let U₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    constTimeParabolicC2 ht u₀
  let f₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    f - cylParabolicOpL hn0 A hk_cd hk_R hα Λ ht U₀
  obtain ⟨g, hg_eq, -⟩ := exists_add_apply_eq_of_opNorm_lt_one (by linarith : ‖R‖ < 1) f₁
  refine ⟨U₀ + Q g, ?_, ?_, ?_⟩
  · intro p hp_cl
    rw [map_add, HolderSpace.add_apply, hparam_id g p hp_cl, hg_eq]
    simp [f₁]
  · ext x
    rw [spatialTrace_apply, ParabolicC2HolderSpace.add_apply, ← spatialTrace_apply,
      spatialTrace_constTimeParabolicC2, hQ_zero g x, add_zero]
  · intro t
    have hU₀_d : Differentiable ℝ (fun x ↦ U₀ (slabMk x t)) := fun x ↦
      (U₀.hasSpatialFDerivAt t x).differentiableAt
    have hQ_d : Differentiable ℝ (fun x ↦ Q g (slabMk x t)) := fun x ↦
      ((Q g).hasSpatialFDerivAt t x).differentiableAt
    have hU₀_neu : HasHomogLateralNeumann Ω (fun x ↦ U₀ (slabMk x t)) := by
      have heq : (fun x ↦ U₀ (slabMk x t)) = u₀ := by
        ext x; rw [constTimeParabolicC2_apply, space_slabMk]
      rwa [heq]
    have hQ_neu : HasHomogLateralNeumann Ω (fun x ↦ Q g (slabMk x t)) := by
      have hQ_eq : (fun x ↦ Q g (slabMk x t)) =
          fun x ↦ Q₀ g (slabMk x t) + ∑ m : Fin A.numCharts, Q_m m g (slabMk x t) := by
        ext x
        have h1 : Q g = Q₀ g + ∑ m : Fin A.numCharts, Q_m m g := by
          simp [Q]
        rw [h1, ParabolicC2HolderSpace.add_apply, eval_finset_sum_parabolicC2]
      rw [hQ_eq]
      have hQ0_d : Differentiable ℝ (fun x ↦ Q₀ g (slabMk x t)) := fun x ↦
        ((Q₀ g).hasSpatialFDerivAt t x).differentiableAt
      have hQm_d : ∀ m ∈ (Finset.univ : Finset (Fin A.numCharts)),
          Differentiable ℝ (fun x ↦ Q_m m g (slabMk x t)) := fun m _ x ↦
        ((Q_m m g).hasSpatialFDerivAt t x).differentiableAt
      have hQsum_d : Differentiable ℝ (fun x ↦ ∑ m : Fin A.numCharts, Q_m m g (slabMk x t)) :=
        fun x ↦ DifferentiableAt.fun_sum fun m hm ↦ hQm_d m hm x
      have hQ0_neu : HasHomogLateralNeumann Ω (fun x ↦ Q₀ g (slabMk x t)) := by
        have heq : (fun x ↦ Q₀ g (slabMk x t)) =
            fun x ↦ A.chi0 (cylCrossProj x) * S₀ g (slabMk x t) := by
          ext x
          change mulParabolicL hα χ₀_par (S₀ g) (slabMk x t) = _
          rw [mulParabolicL_apply, parabolicC2OfCrossSupport_apply, space_slabMk]
        rw [heq]
        exact hasHomogLateralNeumann_chi0_mul hΩ A (fun x ↦ S₀ g (slabMk x t))
      have hQm_neu : ∀ m ∈ (Finset.univ : Finset (Fin A.numCharts)),
          HasHomogLateralNeumann Ω (fun x ↦ Q_m m g (slabMk x t)) := fun m _ ↦
        hasHomogLateralNeumann_chart_piece hn hΩ A m hα (hLip_inv m) (S_m m g) (hS_m_even m g) t
      exact hasHomogLateralNeumann_add hQ0_d hQsum_d hQ0_neu
        (hasHomogLateralNeumann_finset_sum Finset.univ hQm_d hQm_neu)
    have hsum_eq : (fun x ↦ (U₀ + Q g) (slabMk x t)) =
        fun x ↦ U₀ (slabMk x t) + Q g (slabMk x t) := by
      ext x; exact ParabolicC2HolderSpace.add_apply U₀ (Q g) (slabMk x t)
    rw [hsum_eq]
    exact hasHomogLateralNeumann_add hU₀_d hQ_d hU₀_neu hQ_neu

end ShortTimeParametrix

end TauCeti.PDE
