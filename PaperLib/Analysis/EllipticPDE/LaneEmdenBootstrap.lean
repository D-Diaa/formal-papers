/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Higher-Order Interior Schauder `C^{s,\beta}` Bootstrap for Lane--Emden Equations

This module establishes higher-order interior $C^{s,\beta}$ Schauder estimates and
$C^s_{\mathrm{loc}}$ diagonal compactness for nonnegative classical solutions of
$-\Delta u = u^{\lambda}$ ($\lambda > 1$) on exhausting Euclidean balls:

1. **Interior Harnack bound** via superharmonic mean-value control and absorption.
2. **De Giorgi normalization** yielding a uniform lower bound $1/2 \le w \le C_H$ and
   $C^{0,\beta}$ Hölder control for $w = u(z)^{-1} u$.
3. **Inductive $C^{m,\beta}$ Schauder bootstrap** using Faà di Bruno estimates on $w^\lambda$
   and commuting directional derivatives with $\Delta$.
4. **$C^s_{\mathrm{loc}}$ diagonal Arzelà--Ascoli compactness**
   (`TauCeti.PDE.exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow`).

## Main declarations

* `TauCeti.PDE.exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section SchauderCompactness

private lemma exists_le_mul_center_of_neg_laplacian_eq_rpow (N : ℕ) (hN : 1 ≤ N) :
    ∃ C_H : ℝ, 1 ≤ C_H ∧ ∀ {lam M₀ r₁ : ℝ} {z : EuclideanSpace ℝ (Fin N)}
      {u : EuclideanSpace ℝ (Fin N) → ℝ},
      1 < lam → 0 ≤ M₀ → 0 < r₁ → M₀ ^ (lam - 1) * r₁ ^ 2 ≤ 1 →
      ContDiffOn ℝ 2 u (ball z (2 * r₁)) →
      (∀ x ∈ ball z (2 * r₁), 0 ≤ u x ∧ u x ≤ M₀ ∧ -Δ u x = u x ^ lam) →
      ∀ x ∈ closedBall z (r₁ / 2), u x ≤ C_H * u z := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C_abs, _, habs⟩ := TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add
    (θ := 1 / 2) (by norm_num) (by norm_num) (N : ℝ)
  refine ⟨max 1 (C_abs * 2 ^ N), le_max_left _ _, fun {lam M₀ r₁ z u}
      hlam hM₀ hr₁ hscale hu_cd hu_pde x hx ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hcb_sub : closedBall z r₁ ⊆ ball z (2 * r₁) := closedBall_subset_ball (by linarith)
  have hu_cont : ContinuousOn u (closedBall z r₁) := hu_cd.continuousOn.mono hcb_sub
  have hvol_unit : 0 < volume.real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h_avg : ∫ y in ball z r₁, u y ∂volume ≤ volume.real (ball z r₁) * u z := by
    have hsub := TauCeti.le_setAverage_ball_of_laplacian_nonneg (μ := volume) (f := -u)
      (hu_cd.neg.mono (ball_subset_ball (by linarith))) hu_cont.neg
      (fun y hy ↦ by
        rw [laplacian_neg, Pi.neg_apply]
        have hy2 := ball_subset_ball (by linarith : r₁ ≤ 2 * r₁) hy
        linarith [(hu_pde y hy2).2.2, Real.rpow_nonneg (hu_pde y hy2).1 lam]) hr₁
    have hvol : 0 < volume.real (ball z r₁) := by
      rw [volume.addHaar_real_ball_of_pos z hr₁]; positivity
    rw [setAverage_eq, smul_eq_mul,
      show (∫ y in ball z r₁, (-u) y ∂volume) = -∫ y in ball z r₁, u y ∂volume from
        integral_neg u, Pi.neg_apply, mul_neg, neg_le_neg_iff] at hsub
    exact (inv_mul_le_iff₀ hvol).mp hsub
  set f : ℝ → ℝ := fun t ↦ sSup (u '' closedBall z t)
  have hf_bdd : ∀ t ∈ Icc (r₁ / 2) r₁, BddAbove (u '' closedBall z t) := fun t ht ↦
    ⟨M₀, by
      rintro _ ⟨y, hy, rfl⟩
      exact (hu_pde y (hcb_sub (closedBall_subset_closedBall ht.2 hy))).2.1⟩
  have hf_top : BddAbove (f '' Icc (r₁ / 2) r₁) := ⟨M₀, by
    rintro _ ⟨t, ht, rfl⟩
    exact csSup_le ⟨u z, z, mem_closedBall_self (by linarith [ht.1]), rfl⟩
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact (hu_pde y (hcb_sub (closedBall_subset_closedBall ht.2 hy))).2.1)⟩
  have hstep : ∀ s t, r₁ / 2 ≤ s → s < t → t ≤ r₁ →
      f s ≤ (1 / 2) * f t + (r₁ ^ N * u z) * (t - s) ^ (-(N : ℝ)) + 0 :=
    fun s t hs hst ht ↦ by
      set ρ : ℝ := t - s; have hρ : 0 < ρ := sub_pos.mpr hst
      have ht_nn : 0 ≤ t := (half_pos hr₁).le.trans (hs.trans hst.le)
      refine csSup_le
        ⟨u z, z, mem_closedBall_self (lt_of_lt_of_le (half_pos hr₁) hs).le, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩; have hy_s : dist y z ≤ s := mem_closedBall.mp hy
      have hby_sub_t : ball y ρ ⊆ closedBall z t := fun w hw ↦
        mem_closedBall.mpr (by linarith [dist_triangle w y z, mem_ball.mp hw])
      have hcby_sub_t : closedBall y ρ ⊆ closedBall z t := fun w hw ↦
        mem_closedBall.mpr (by linarith [dist_triangle w y z, mem_closedBall.mp hw])
      have hby_sub_2r₁ : ball y ρ ⊆ ball z (2 * r₁) := fun w hw ↦
        mem_ball.mpr (by linarith [dist_triangle w y z, mem_ball.mp hw])
      have hby_sub_r₁ : ball y ρ ⊆ ball z r₁ := fun w hw ↦
        mem_ball.mpr (by linarith [dist_triangle w y z, mem_ball.mp hw])
      have hft_nn : 0 ≤ f t := (hu_pde z (mem_ball_self (by positivity))).1.trans
        (le_csSup (hf_bdd t ⟨hs.trans hst.le, ht⟩) ⟨z, mem_closedBall_self ht_nn, rfl⟩)
      have hmvi := TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume)
        (K := M₀ ^ (lam - 1) * f t) (hu_cd.mono hby_sub_2r₁)
        (hu_cont.mono (hcby_sub_t.trans (closedBall_subset_closedBall ht)))
        (fun w hw ↦ by
          have hwu := hu_pde w (hcb_sub (closedBall_subset_closedBall ht (hby_sub_t hw)))
          have hft_w := le_csSup (hf_bdd t ⟨hs.trans hst.le, ht⟩) ⟨w, hby_sub_t hw, rfl⟩
          have hpow : u w ^ lam ≤ M₀ ^ (lam - 1) * u w := by
            rcases eq_or_lt_of_le hwu.1 with h0 | hpos
            · rw [← h0, Real.zero_rpow hlam_pos.ne']; positivity
            · calc u w ^ lam = u w ^ (lam - 1) * u w := by
                    rw [← Real.rpow_add_one hpos.ne']; ring_nf
                _ ≤ M₀ ^ (lam - 1) * u w := by gcongr; exact hwu.2.1
          linarith [hwu.2.2,
            mul_le_mul_of_nonneg_left hft_w (Real.rpow_nonneg hM₀ (lam - 1))])
      have hint_le : ∫ w in ball y ρ, u w ∂volume ≤ ∫ w in ball z r₁, u w ∂volume :=
        setIntegral_mono_set
          ((hu_cont.integrableOn_compact (isCompact_closedBall z r₁)).mono_set
            ball_subset_closedBall)
          (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
            (hu_pde w (ball_subset_ball (by linarith) hw)).1)
          (Eventually.of_forall fun w hw ↦ hby_sub_r₁ hw)
      have hvol_ρ : 0 < volume.real (ball y ρ) := by
        rw [volume.addHaar_real_ball_of_pos y hρ]; positivity
      have hratio : volume.real (ball z r₁) / volume.real (ball y ρ) =
          r₁ ^ N * (t - s) ^ (-(N : ℝ)) := by
        rw [volume.addHaar_real_ball_of_pos z hr₁, volume.addHaar_real_ball_of_pos y hρ,
          finrank_euclideanSpace_fin, mul_div_mul_right _ _ hvol_unit.ne', Real.rpow_neg hρ.le,
          Real.rpow_natCast, div_eq_mul_inv]
      have hcoeff : M₀ ^ (lam - 1) * f t * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2)) ≤
          1 / 2 * f t := by
        have h1 : M₀ ^ (lam - 1) * ρ ^ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le (by linarith) 2)
            (Real.rpow_nonneg hM₀ _)).trans hscale
        have hdim : (2 : ℝ) ≤ 2 * ((Module.finrank ℝ E : ℝ) + 2) := by
          have : (1 : ℝ) ≤ Module.finrank ℝ E := by
            rw [finrank_euclideanSpace_fin]; exact_mod_cast hN
          linarith
        calc M₀ ^ (lam - 1) * f t * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2))
            = (M₀ ^ (lam - 1) * ρ ^ 2) / (2 * (Module.finrank ℝ E + 2)) * f t := by ring
          _ ≤ 1 / 2 * f t := by gcongr
      have h1 : u y ≤ (∫ w in ball z r₁, u w ∂volume) / volume.real (ball y ρ) +
          1 / 2 * f t := by
        have h_le : volume.real (ball y ρ) * u y ≤ ∫ w in ball z r₁, u w ∂volume +
            M₀ ^ (lam - 1) * f t * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2)) *
              volume.real (ball y ρ) := by linarith
        calc u y = (volume.real (ball y ρ) * u y) / volume.real (ball y ρ) := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right h_le hvol_ρ.le
          _ = (∫ w in ball z r₁, u w ∂volume) / volume.real (ball y ρ) +
                M₀ ^ (lam - 1) * f t * ρ ^ 2 / (2 * (Module.finrank ℝ E + 2)) := by
              rw [add_div, mul_div_cancel_right₀ _ hvol_ρ.ne']
          _ ≤ _ := by linarith
      have h2 : (∫ w in ball z r₁, u w ∂volume) / volume.real (ball y ρ) ≤
          (r₁ ^ N * u z) * (t - s) ^ (-(N : ℝ)) := by
        calc (∫ w in ball z r₁, u w ∂volume) / volume.real (ball y ρ)
            ≤ (volume.real (ball z r₁) * u z) / volume.real (ball y ρ) :=
              div_le_div_of_nonneg_right h_avg hvol_ρ.le
          _ = (volume.real (ball z r₁) / volume.real (ball y ρ)) * u z := by ring
          _ = (r₁ ^ N * u z) * (t - s) ^ (-(N : ℝ)) := by rw [hratio]; ring
      linarith
  have huz_nn := (hu_pde z (mem_ball_self (by positivity))).1
  have habs_le :=
    habs (half_lt_self hr₁) (mul_nonneg (pow_nonneg hr₁.le N) huz_nn) le_rfl hf_top hstep
  rw [show r₁ - r₁ / 2 = r₁ / 2 by ring, Real.rpow_neg (half_pos hr₁).le, Real.rpow_natCast,
    div_pow, inv_div, add_zero] at habs_le
  have hfin : f (r₁ / 2) ≤ C_abs * 2 ^ N * u z := by
    calc f (r₁ / 2) ≤ C_abs * (r₁ ^ N * u z * (2 ^ N / r₁ ^ N)) := habs_le
      _ = C_abs * 2 ^ N * u z := by field_simp
  exact (le_csSup (hf_bdd (r₁ / 2) ⟨le_rfl, (half_lt_self hr₁).le⟩) ⟨x, hx, rfl⟩).trans
    (hfin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) huz_nn))

private lemma exists_holderOnWith_and_lower_bound_normalized (N : ℕ) (hN : 1 ≤ N)
    {lam M₀ r₁ C_H : ℝ} (hlam : 1 < lam) (hM₀ : 0 ≤ M₀) (hr₁ : 0 < r₁) (hC_H : 1 ≤ C_H) :
    ∃ (β : ℝ≥0) (δ₀ : ℝ) (H₀ : ℝ≥0), 0 < β ∧ β < 1 ∧ 0 < δ₀ ∧ δ₀ ≤ r₁ / 4 ∧
      ∀ {z : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 2 u (ball z (2 * r₁)) →
        (∀ x ∈ ball z (2 * r₁), 0 < u x ∧ u x ≤ M₀ ∧ -Δ u x = u x ^ lam) →
        (∀ x ∈ closedBall z (r₁ / 2), u x ≤ C_H * u z) →
        (∀ x ∈ ball z δ₀, 1 / 2 ≤ ((u z)⁻¹ • u) x ∧ ((u z)⁻¹ • u) x ≤ C_H) ∧
        HolderOnWith H₀ β ((u z)⁻¹ • u) (ball z δ₀) := by
  let E := EuclideanSpace ℝ (Fin N); have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨α, C_DG, hα, hα1, _, hDG⟩ :=
    TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp (ι := Fin N) (mu := volume)
      (lam := 1) (Lam := 1) (r := ((N + 1 : ℕ) : ℝ≥0))
      (by exact_mod_cast (by omega : 1 < N + 1))
      (by simp only [Fintype.card_fin]; exact_mod_cast (by omega : N < 2 * (N + 1)))
  set β : ℝ≥0 := α / 2
  have hβ : 0 < β := half_pos hα; have hβ_le_α : β ≤ α := half_le_self α.coe_nonneg
  have hβ1 : β < 1 := (half_lt_self hα).trans_le hα1
  set R : ℝ := r₁ / 16; have hR : 0 < R := by positivity
  set V_b : ℝ := (r₁ * 3 / 8) ^ N * volume.real (ball (0 : E) 1)
  set F_max : ℝ := M₀ ^ (lam - 1) * C_H ^ lam
  set K_DG : ℝ≥0 := (C_DG * R ^ (-(α : ℝ)) *
    (R ^ (-(N : ℝ) / 2) * √(V_b * C_H ^ 2) + R ^ (2 - (N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
      (V_b ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) * F_max) / 1)).toNNReal
  set δ_ho : ℝ≥0 := ⟨r₁, hr₁.le⟩
  set H₀ : ℝ≥0 := K_DG * δ_ho ^ ((α : ℝ) - β) + ⟨2 * C_H, by positivity⟩ * δ_ho ^ (-(β : ℝ))
  set δ₀ : ℝ := min (r₁ / 4) ((1 / (2 * ((H₀ : ℝ) + 1))) ^ ((1 : ℝ) / (β : ℝ)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨β, δ₀, H₀, hβ, hβ1, hδ₀, min_le_left _ _, fun {z u} hu_cd hu_pde hhar ↦ ?_⟩
  set w : E → ℝ := (u z)⁻¹ • u
  have huz : 0 < u z := (hu_pde z (mem_ball_self (by positivity))).1
  have huz_le : u z ≤ M₀ := (hu_pde z (mem_ball_self (by positivity))).2.1
  have hw_bd : ∀ x ∈ closedBall z (r₁ / 2), 0 < w x ∧ w x ≤ C_H := fun x hx ↦
    ⟨mul_pos (inv_pos.mpr huz) (hu_pde x (closedBall_subset_ball (by linarith) hx)).1,
      (mul_le_mul_of_nonneg_left (hhar x hx) (inv_nonneg.mpr huz.le)).trans_eq (by field_simp)⟩
  have hw_cd : ContDiffOn ℝ 2 w (ball z (r₁ / 2)) :=
    (hu_cd.mono (ball_subset_ball (by linarith))).const_smul (u z)⁻¹
  have hw_pde : ∀ x ∈ ball z (r₁ / 2), 0 ≤ -Δ w x ∧ -Δ w x ≤ F_max := fun x hx ↦ by
    have hca := hu_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
    rw [show w = (u z)⁻¹ • u from rfl, laplacian_smul (u z)⁻¹ hca, smul_eq_mul, ← mul_neg,
      (hu_pde x (ball_subset_ball (by linarith) hx)).2.2]
    have hux_eq : u x = u z * w x := by simp [w, huz.ne']
    refine ⟨mul_nonneg (inv_nonneg.mpr huz.le) (Real.rpow_nonneg
        (hu_pde x (ball_subset_ball (by linarith) hx)).1.le _), ?_⟩
    rw [hux_eq, Real.mul_rpow huz.le (hw_bd x (ball_subset_closedBall hx)).1.le, ← mul_assoc,
      show (u z)⁻¹ * u z ^ lam = u z ^ (lam - 1) by
        rw [← Real.rpow_neg_one (u z), ← Real.rpow_add huz, neg_add_eq_sub]]
    exact mul_le_mul (Real.rpow_le_rpow huz.le huz_le (by linarith))
      (Real.rpow_le_rpow (hw_bd x (ball_subset_closedBall hx)).1.le
        (hw_bd x (ball_subset_closedBall hx)).2 (by linarith))
      (Real.rpow_nonneg (hw_bd x (ball_subset_closedBall hx)).1.le _) (Real.rpow_nonneg hM₀ _)
  let Omega : Opens E := ⟨ball z (r₁ * 3 / 8), isOpen_ball⟩
  have hOm_sub : (Omega : Set E) ⊆ ball z (r₁ / 2) := ball_subset_ball (by linarith)
  have hOm_vol : volume.real (Omega : Set E) = V_b := by
    rw [show (Omega : Set E) = ball z (r₁ * 3 / 8) from rfl,
      volume.addHaar_real_ball_of_pos z (by positivity), finrank_euclideanSpace_fin]
  obtain ⟨W, hW_val, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Omega) (p := 2) isOpen_ball (hw_cd.of_le one_le_two)
    (isCompact_closedBall z (r₁ * 3 / 8)) ball_subset_closedBall
    (closedBall_subset_ball (by linarith))
  have hΔ_mem2 : MemLp (Δ w) 2 (volume.restrict Omega) :=
    ((hw_cd.continuousOn_laplacian isOpen_ball).mono
      (closedBall_subset_ball (by linarith))).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall z (r₁ * 3 / 8)) Omega.isOpen.measurableSet ball_subset_closedBall 2
  have hweak := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    (hw_cd.mono hOm_sub) hW_val hΔ_mem2
  have hΔ_memr : MemLp (fun x ↦ -Δ w x) ((N + 1 : ℕ) : ℝ≥0) (volume.restrict Omega) :=
    ((hw_cd.continuousOn_laplacian isOpen_ball).neg.mono
      (closedBall_subset_ball (by linarith))).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall z (r₁ * 3 / 8)) Omega.isOpen.measurableSet ball_subset_closedBall _
  have hthick : cthickening R (closedBall z (r₁ / 4)) ⊆ (Omega : Set E) := by
    rw [cthickening_closedBall hR.le (by positivity)]
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hhol_pr := hDG (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const hΔ_memr hweak hR hthick
  have hL2_bd : ∫ y in Omega, W1p.value W y ^ 2 ∂volume ≤ V_b * C_H ^ 2 := by
    have h_ae : (fun y ↦ W1p.value W y ^ 2) =ᵐ[volume.restrict (Omega : Set E)] fun y ↦ w y ^ 2 :=
      hW_val.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [MeasureTheory.integral_congr_ae h_ae]
    have hw_int2 : IntegrableOn (fun y ↦ w y ^ 2) Omega volume :=
      ((hw_cd.continuousOn.mono (closedBall_subset_ball (by linarith))).pow 2).integrableOn_compact
        (isCompact_closedBall z (r₁ * 3 / 8)) |>.mono_set ball_subset_closedBall
    calc ∫ y in (Omega : Set E), w y ^ 2 ∂volume
        ≤ ∫ _ in (Omega : Set E), C_H ^ 2 ∂volume := setIntegral_mono_on hw_int2
            (integrableOn_const (C := C_H ^ 2) (hs := measure_ball_lt_top.ne))
            Omega.isOpen.measurableSet fun y hy ↦ pow_le_pow_left₀
              (hw_bd y (ball_subset_closedBall (hOm_sub hy))).1.le
              (hw_bd y (ball_subset_closedBall (hOm_sub hy))).2 2
      _ = V_b * C_H ^ 2 := by rw [setIntegral_const, smul_eq_mul, hOm_vol]
  have hLr_bd : (eLpNorm (fun x ↦ -Δ w x) ((N + 1 : ℕ) : ℝ≥0) (volume.restrict Omega)).toReal ≤
      V_b ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) * F_max := by
    have _ : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have he := MeasureTheory.eLpNorm_le_of_ae_bound hΔ_memr.aestronglyMeasurable
      (p := ((N + 1 : ℕ) : ℝ≥0)) (C := F_max) (by
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        rw [Real.norm_of_nonneg (hw_pde x (hOm_sub hx)).1]; exact (hw_pde x (hOm_sub hx)).2)
    rw [Measure.restrict_apply_univ, ENNReal.coe_toReal, NNReal.coe_natCast] at he
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top) he
    have hvol_eq : volume.real (ball z (r₁ * 3 / 8)) = V_b := hOm_vol
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      ← measureReal_def, hvol_eq, ← one_div] at htoReal
  have hK_le : ((C_DG * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card (Fin N) : ℝ) / 2) *
      √(∫ y in Omega, W1p.value W y ^ 2 ∂volume) + R ^ (2 - (Fintype.card (Fin N) : ℝ) /
        ((N + 1 : ℕ) : ℝ)) * (eLpNorm (fun x ↦ -Δ w x) ((N + 1 : ℕ) : ℝ≥0)
        (volume.restrict Omega)).toReal / 1)).toNNReal : ℝ≥0) ≤ K_DG := by
    refine Real.toNNReal_mono ?_; simp only [Fintype.card_fin]; gcongr
  have hw_int : IntegrableOn (W1p.value W) Omega volume :=
    Integrable.congr (((hw_cd.continuousOn.mono
      (closedBall_subset_ball (by linarith))).integrableOn_compact
      (isCompact_closedBall z (r₁ * 3 / 8))).mono_set ball_subset_closedBall) hW_val.symm
  have hw_pr_eq := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Omega.isOpen
    hw_int.locallyIntegrableOn hW_val (hw_cd.continuousOn.mono hOm_sub)
  have hhol_w : HolderOnWith K_DG α w (closedBall z (r₁ / 4)) := fun x hx y hy ↦ by
    rw [← hw_pr_eq (closedBall_subset_ball (by linarith) hx),
      ← hw_pr_eq (closedBall_subset_ball (by linarith) hy)]
    exact (hhol_pr.mono_const hK_le) x hx y hy
  have hhol_β : HolderOnWith H₀ β w (closedBall z (r₁ / 4)) := by
    refine HolderOnWith.of_le_of_dist_le (K := K_DG) (D := ⟨2 * C_H, by positivity⟩) (δ := δ_ho)
      (fun x hx y hy _ ↦ hhol_w.dist_le hx hy) (fun x hx y hy ↦ ?_) hβ_le_α (by exact_mod_cast hr₁)
    rw [dist_eq_norm]
    have hwx := hw_bd x (closedBall_subset_closedBall (by linarith) hx)
    have hwy := hw_bd y (closedBall_subset_closedBall (by linarith) hy)
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg hwx.1.le, Real.norm_of_nonneg hwy.1.le]
    exact (add_le_add hwx.2 hwy.2).trans_eq (by change C_H + C_H = 2 * C_H; ring)
  have hball_sub : ball z δ₀ ⊆ closedBall z (r₁ / 4) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))
  refine ⟨fun x hx ↦ ?_, hhol_β.mono hball_sub⟩
  have hdist := hhol_β.dist_le (hball_sub hx) (mem_closedBall_self (by positivity))
  have hδ₀_pow : (H₀ : ℝ) * δ₀ ^ (β : ℝ) ≤ 1 / 2 := by
    have h1 : δ₀ ^ (β : ℝ) ≤ 1 / (2 * ((H₀ : ℝ) + 1)) :=
      (Real.rpow_le_rpow hδ₀.le (min_le_right _ _) β.coe_nonneg).trans_eq (by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (NNReal.coe_pos.mpr hβ).ne',
          Real.rpow_one])
    calc (H₀ : ℝ) * δ₀ ^ (β : ℝ) ≤ ((H₀ : ℝ) + 1) * (1 / (2 * ((H₀ : ℝ) + 1))) := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hdx := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le β.coe_nonneg) H₀.coe_nonneg
  rw [show w z = 1 by simp [w, huz.ne'], Real.dist_eq, abs_le] at hdist
  exact ⟨by linarith, (hw_bd x (closedBall_subset_closedBall (by linarith) (hball_sub hx))).2⟩

private lemma contDiffAt_iteratedFDerivAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {m : ℕ} (vs : List E) (hf : ContDiffAt ℝ (m + vs.length) f x) :
    ContDiffAt ℝ m (TauCeti.iteratedFDerivAlong ℝ vs f) x := by
  induction vs generalizing m x with
  | nil => simpa using hf
  | cons v vs ih =>
    have hsub : ContDiffAt ℝ ((m + 1 : ℕ) + vs.length) f x :=
      hf.of_le (by simp [List.length_cons]; norm_cast; omega)
    rw [TauCeti.iteratedFDerivAlong_cons]
    exact ((ih hsub).fderiv_right (by rw [Nat.cast_succ])).clm_apply contDiffAt_const

private lemma iteratedFDeriv_fderiv_apply_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x v : E} {i : ℕ} (hf : ContDiffAt ℝ (i + 1) f x) :
    iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) x = fderiv ℝ (iteratedFDeriv ℝ i f) x v := by
  induction i generalizing x with
  | zero => ext m; simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ i ih =>
    have hg : ContDiffAt ℝ 2 (iteratedFDeriv ℝ i f) x :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) x :=
      (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hev : iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (iteratedFDeriv ℝ i f) y v := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (by norm_cast; omega))
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) ℝ).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ i f)) (x := x)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      hev.fderiv_eq, hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1; ext w : 1
    rw [TauCeti.fderiv_clm_apply_const_apply hD]
    exact hg.isSymmSndFDerivAt (by simp) w v

private lemma iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {k : ℕ} {x : E}
    (hf : ContDiffAt ℝ k f x) (m : Fin k → E) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) f x = iteratedFDeriv ℝ k f x m := by
  induction k generalizing x with
  | zero => simp [Subsingleton.elim m Fin.elim0]
  | succ k ih =>
    have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin k ↦ m i.succ) f =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ k f y (fun i ↦ m i.succ) := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (by exact_mod_cast Nat.le_succ k)) _
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hD, iteratedFDeriv_succ_apply_left]; rfl

private lemma iteratedFDerivAlong_pair_eq_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x v₀ v₁ : E} (hg : ContDiffAt ℝ 2 g x) :
    TauCeti.iteratedFDerivAlong ℝ [v₀, v₁] g x = iteratedFDeriv ℝ 2 g x ![v₀, v₁] := by
  have hD : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
    TauCeti.iteratedFDerivAlong_nil, TauCeti.fderiv_clm_apply_const_apply hD,
    iteratedFDeriv_two_apply]; rfl

private lemma laplacian_iteratedFDerivAlong_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length + 2) f x) :
    Δ (TauCeti.iteratedFDerivAlong ℝ vs f) x = TauCeti.iteratedFDerivAlong ℝ vs (Δ f) x := by
  induction vs generalizing x with
  | nil => simp only [TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    rw [List.length_cons] at hf
    have h3 : ContDiffAt ℝ 3 (TauCeti.iteratedFDerivAlong ℝ vs f) x :=
      contDiffAt_iteratedFDerivAlong vs (hf.of_le (by norm_cast; omega))
    have hf' : ContDiffAt ℝ ((vs.length + 2 : ℕ) : ℕ∞ω) f x := hf.of_le (by norm_cast; omega)
    have hev : Δ (TauCeti.iteratedFDerivAlong ℝ vs f) =ᶠ[𝓝 x]
        TauCeti.iteratedFDerivAlong ℝ vs (Δ f) := by
      filter_upwards [hf'.eventually (by intro h; cases h)] with y hy
      exact ih hy
    let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
    have hΔ_eq : ∀ g : E → ℝ, Δ g = fun y ↦ L (iteratedFDeriv ℝ 2 g y) := fun g ↦
      funext fun y ↦ TauCeti.laplacian_eq_traceL_iteratedFDeriv g y
    have hD2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs f)) x :=
      h3.differentiableAt_iteratedFDeriv (by norm_num)
    have hfderiv : fderiv ℝ (Δ (TauCeti.iteratedFDerivAlong ℝ vs f)) x =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs f)) x) := by
      rw [hΔ_eq]; exact (L.hasFDerivAt.comp x hD2.hasFDerivAt).fderiv
    rw [TauCeti.iteratedFDerivAlong_cons, hΔ_eq]
    dsimp only
    rw [iteratedFDeriv_fderiv_apply_of_contDiffAt h3, ← ContinuousLinearMap.comp_apply,
      ← hfderiv, hev.fderiv_eq, TauCeti.iteratedFDerivAlong_cons_apply]

private lemma opNorm_le_card_pow_mul_of_norm_apply_le {N k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin N)) ℝ) {B : ℝ}
    (hB : ∀ f : Fin k → Fin N, ‖M (fun i ↦ EuclideanSpace.basisFun (Fin N) ℝ (f i))‖ ≤ B) :
    ‖M‖ ≤ (N : ℝ) ^ k * B := by
  refine (M.opNorm_le_sum_norm_apply_orthonormalBasis
    (fun _ ↦ EuclideanSpace.basisFun (Fin N) ℝ)).trans ?_
  refine (Finset.sum_le_sum fun r _ ↦ hB r).trans_eq ?_
  simp [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul]

private lemma finiteDimensional_continuousMultilinearMap (N k : ℕ) :
    FiniteDimensional ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin N)) ℝ) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ
      (EuclideanSpace ℝ (Fin N)) ℝ).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    have _ : FiniteDimensional ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin N)) ℝ) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin N))
      ℝ).symm.toLinearEquiv.finiteDimensional

private lemma exists_laplacian_schauder_closedBall_of_ball (n : ℕ) {β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) {R_lo R_hi : ℝ} (_hlo : 0 < R_lo) (hlohi : R_lo < R_hi) :
    ∃ (C₁ C₂ : ℝ) (C_H : ℝ≥0), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {z : EuclideanSpace ℝ (Fin (n + 1))} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {Mu K : ℝ≥0},
        ContDiffOn ℝ 2 g (ball z R_hi) → (∀ x ∈ ball z R_hi, |g x| ≤ Mu) →
        HolderOnWith K β (Δ g) (ball z R_hi) →
        (∀ x ∈ closedBall z R_lo, ‖fderiv ℝ g x‖ ≤ C₁ * (Mu + K)) ∧
        (∀ x ∈ closedBall z R_lo, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂ * (Mu + K)) ∧
        HolderOnWith (C_H * (Mu + K)) β (iteratedFDeriv ℝ 2 g) (closedBall z R_lo) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set r : ℝ := (R_hi - R_lo) / 2; have hr : 0 < r := by positivity
  obtain ⟨C₀, _, hsch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      hβ hβ1 (n := n) 1 1 0
  set C_loc : ℝ := max (C₀ * r ^ (-(2 + (β : ℝ)))) C₀; have hC_loc : 0 ≤ C_loc := by positivity
  set C₁ : ℝ := 1 / r + C_loc * r ^ (1 + (β : ℝ))
  set C₂ : ℝ := 2 / (r / 2) ^ 2 + 3 * C_loc * (r / 2) ^ (β : ℝ)
  set C_H : ℝ≥0 := ⟨C_loc + 2 * C₂ * r ^ (-(β : ℝ)), by positivity⟩
  refine ⟨C₁, C₂, C_H, by positivity, by positivity, fun {z g Mu K} hg_cd hg_bd hg_Δ ↦ ?_⟩
  have hsub : ∀ x₀ ∈ closedBall z R_lo, ball x₀ (2 * r) ⊆ ball z R_hi := fun x₀ hx₀ w hw ↦
    mem_ball.mpr (by
      have h2r : 2 * r = R_hi - R_lo := by dsimp [r]; ring
      linarith [dist_triangle w x₀ z, mem_ball.mp hw, mem_closedBall.mp hx₀])
  have h_sum_eq : ∀ x, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j • fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = Δ g x := fun x ↦ by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, iteratedFDeriv_two_apply]
  have hqual : ∀ x₀ ∈ closedBall z R_lo, ∀ ρ < 2 * r,
      ∃ V : ℝ≥0, HolderOnWith V β (iteratedFDeriv ℝ 2 g) (closedBall x₀ ρ) := fun x₀ hx₀ ρ hρ ↦ by
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · by_cases hρ_lt : ρ < 0
      · exact ⟨0, by simp [closedBall_eq_empty.mpr hρ_lt]⟩
      · refine ⟨0, HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
        rw [le_antisymm hρ0 (not_lt.mp hρ_lt), closedBall_zero] at ha hb
        rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, dist_self]; positivity
    · obtain ⟨δ, hδ, L, _, hL, -⟩ :=
        (isCompact_closedBall x₀ ρ).exists_holderOnWith_thickening_and_norm_le fun y hy ↦ by
          obtain ⟨T, hT, L_y, hLy⟩ :=
            TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian
              (n := n) hβ1 isOpen_ball hg_cd
              (fun w hw ↦ ⟨ball z R_hi, isOpen_ball.mem_nhds hw, K, hg_Δ⟩)
              ((closedBall_subset_ball hρ).trans (hsub x₀ hx₀) hy)
          obtain ⟨r_y, hr_y, hball_T⟩ := Metric.mem_nhds_iff.mp hT
          exact ⟨r_y, hr_y, L_y, hLy.mono hball_T⟩
      exact ⟨L, hL.mono (self_subset_thickening hδ _)⟩
  have hhol_loc : ∀ x₀ ∈ closedBall z R_lo,
      HolderOnWith (C_loc * ((Mu : ℝ) + K)).toNNReal β (iteratedFDeriv ℝ 2 g) (closedBall x₀ r) :=
    fun x₀ hx₀ ↦ by
      have hK_eq : HolderOnWith K β (fun x ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j • fderiv ℝ (fderiv ℝ g) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
        simpa only [h_sum_eq] using hg_Δ.mono (hsub x₀ hx₀)
      refine (hsch (a := fun _ ↦ 1) (x₀ := x₀) (r := r) (Ka := 0) (Mu := Mu) (K := K) hr
        (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
        (fun _ _ ↦ HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) (by simp)
        (hg_cd.mono (hsub x₀ hx₀)) (fun x hx ↦ hg_bd x (hsub x₀ hx₀ hx)) (hqual x₀ hx₀)
        hK_eq).mono_const (Real.toNNReal_mono ?_)
      calc C₀ * (r ^ (-(2 + (β : ℝ))) * Mu + K)
          = (C₀ * r ^ (-(2 + (β : ℝ)))) * Mu + C₀ * K := by ring
        _ ≤ C_loc * Mu + C_loc * K := by gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = C_loc * ((Mu : ℝ) + K) := by ring
  have hNN : ((C_loc * ((Mu : ℝ) + K)).toNNReal : ℝ) = C_loc * ((Mu : ℝ) + K) :=
    Real.coe_toNNReal _ (by positivity)
  have hB1 : ∀ x ∈ closedBall z R_lo, ‖fderiv ℝ g x‖ ≤ C₁ * (Mu + K) := fun x hx ↦ by
    have h1 := (hhol_loc x hx).norm_fderiv_le_of_contDiffOn isOpen_ball (hg_cd.mono (hsub x hx))
      (closedBall_subset_ball (by linarith)) (M := (Mu : ℝ))
      (fun y hy ↦ by
        simpa [Real.norm_eq_abs] using
          hg_bd y (hsub x hx (closedBall_subset_ball (by linarith) hy)))
      hr le_rfl
    rw [hNN] at h1
    have hdiv : (Mu : ℝ) / r ≤ ((Mu : ℝ) + K) / r :=
      div_le_div_of_nonneg_right (by linarith [K.coe_nonneg]) hr.le
    calc ‖fderiv ℝ g x‖ ≤ (Mu : ℝ) / r + C_loc * ((Mu : ℝ) + K) * r ^ (1 + (β : ℝ)) := h1
      _ ≤ ((Mu : ℝ) + K) / r + C_loc * ((Mu : ℝ) + K) * r ^ (1 + (β : ℝ)) := by linarith
      _ = C₁ * ((Mu : ℝ) + K) := by dsimp [C₁]; ring
  have hB2 : ∀ x ∈ closedBall z R_lo, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂ * (Mu + K) := fun x hx ↦ by
    have h2 := (hhol_loc x hx).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball
      (hg_cd.mono (hsub x hx)) (closedBall_subset_ball (by linarith)) (M := (Mu : ℝ))
      (fun y hy ↦ by
        simpa [Real.norm_eq_abs] using
          hg_bd y (hsub x hx (closedBall_subset_ball (by linarith) hy)))
      (half_pos hr) (by rw [mul_div_cancel₀ _ two_ne_zero])
    rw [hNN] at h2
    have hdiv : 2 * (Mu : ℝ) / (r / 2) ^ 2 ≤ 2 * ((Mu : ℝ) + K) / (r / 2) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [K.coe_nonneg]) (by positivity)
    calc ‖iteratedFDeriv ℝ 2 g x‖ ≤ 2 * (Mu : ℝ) / (r / 2) ^ 2 +
          3 * (C_loc * ((Mu : ℝ) + K)) * (r / 2) ^ (β : ℝ) := h2
      _ ≤ 2 * ((Mu : ℝ) + K) / (r / 2) ^ 2 + 3 * (C_loc * ((Mu : ℝ) + K)) * (r / 2) ^ (β : ℝ) := by
          linarith
      _ = C₂ * ((Mu : ℝ) + K) := by dsimp [C₂]; ring
  refine ⟨hB1, hB2, (HolderOnWith.of_dist_lt_of_dist_le (K := (C_loc * ((Mu : ℝ) + K)).toNNReal)
    (D := (2 * (C₂ * ((Mu : ℝ) + K))).toNNReal) (δ := ⟨r, hr.le⟩) (by exact_mod_cast hr)
    (fun x hx y hy hxy ↦ (hhol_loc x hx).dist_le (mem_closedBall_self hr.le)
      (mem_closedBall.mpr (by rw [dist_comm]; exact hxy.le)))
    (fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hB2 x hx, hB2 y hy]))).mono_const ?_⟩
  rw [← NNReal.coe_le_coe]; push_cast; rw [hNN, Real.coe_toNNReal _ (by positivity)]
  have heq : C_loc * ((Mu : ℝ) + K) + 2 * (C₂ * ((Mu : ℝ) + K)) * r ^ (-(β : ℝ)) =
      (C_loc + 2 * C₂ * r ^ (-(β : ℝ))) * ((Mu : ℝ) + K) := by ring
  exact heq.le

private lemma exists_rpow_iteratedFDeriv_bounds_of_Icc (lam C_H : ℝ) (_hC_H : 1 ≤ C_H) (k : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Icc (1 / 2 : ℝ) C_H,
      ‖iteratedFDeriv ℝ k (fun s : ℝ ↦ s ^ lam) t‖ ≤ G := by
  have hcd : ContDiffOn ℝ k (fun s : ℝ ↦ s ^ lam) (Ioi 0) := fun t ht ↦
    (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp ht).ne').contDiffWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖iteratedFDeriv ℝ k (fun s : ℝ ↦ s ^ lam) t‖)
      (Icc (1 / 2 : ℝ) C_H) :=
    ((hcd.continuousOn_iteratedFDerivWithin le_rfl isOpen_Ioi.uniqueDiffOn).congr fun t ht ↦
      (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioi.uniqueDiffOn
        ((Real.contDiffAt_rpow_const_of_ne (p := lam) (mem_Ioi.mp ht).ne').of_le
          (m := (k : ℕ∞ω)) le_top) ht).symm).norm.mono
      fun t (ht : t ∈ Icc (1 / 2 : ℝ) C_H) ↦ mem_Ioi.mpr (by linarith [ht.1])
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max G 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have h1 := hG t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

private lemma exists_uniform_c_m_beta_normalized (n : ℕ) {lam M₀ C_H : ℝ} {β H₀ : ℝ≥0}
    (hlam : 1 < lam) (hM₀ : 0 ≤ M₀) (hC_H : 1 ≤ C_H) (hβ : 0 < β) (hβ1 : β < 1) :
    ∀ (m : ℕ), 2 ≤ m → ∀ {R_lo R_hi : ℝ}, 0 < R_lo → R_lo < R_hi →
      ∃ (B_m : ℝ) (H_m : ℝ≥0), 0 ≤ B_m ∧
        ∀ {z : EuclideanSpace ℝ (Fin (n + 1))} {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {c₀ : ℝ},
          0 ≤ c₀ → c₀ ≤ M₀ ^ (lam - 1) → ContDiffOn ℝ m w (ball z R_hi) →
          (∀ x ∈ ball z R_hi, 1 / 2 ≤ w x ∧ w x ≤ C_H) → HolderOnWith H₀ β w (ball z R_hi) →
          (∀ x ∈ ball z R_hi, -Δ w x = c₀ * w x ^ lam) →
          (∀ j ≤ m, ∀ x ∈ closedBall z R_lo, ‖iteratedFDeriv ℝ j w x‖ ≤ B_m) ∧
          HolderOnWith H_m β (iteratedFDeriv ℝ m w) (closedBall z R_lo) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  intro m hm2
  induction m, hm2 using Nat.le_induction with
  | base =>
    intro R_lo R_hi hlo hlohi
    obtain ⟨C₁, C₂, C_H2, _, _, hsch⟩ :=
      exists_laplacian_schauder_closedBall_of_ball n hβ hβ1 hlo hlohi
    set L_p : ℝ := lam * max ((1 / 2 : ℝ) ^ (lam - 1)) (C_H ^ (lam - 1))
    set K_Δ : ℝ≥0 := (M₀ ^ (lam - 1) * L_p).toNNReal * H₀; set Mu : ℝ≥0 := ⟨C_H, by positivity⟩
    refine ⟨max C_H (max (C₁ * (Mu + K_Δ)) (C₂ * (Mu + K_Δ))), C_H2 * (Mu + K_Δ), by positivity,
      fun {z w c₀} hc₀ hc₀M hw_cd hw_bd hw_hol hw_pde ↦ ?_⟩
    have hΔ_hol : HolderOnWith K_Δ β (Δ w) (ball z R_hi) :=
      HolderOnWith.of_dist_le fun x hx y hy ↦ by
        have hmvt : |w y ^ lam - w x ^ lam| ≤ L_p * |w y - w x| := by
          simpa [Real.norm_eq_abs] using
            (convex_Icc (1 / 2 : ℝ) C_H).norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := fun s : ℝ ↦ s ^ lam) (f' := fun t : ℝ ↦ lam * t ^ (lam - 1)) (C := L_p)
              (fun t ht ↦
                (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).hasDerivWithinAt)
              (fun t ht ↦ by
                have ht0 : 0 < t := by linarith [ht.1]
                rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _))]
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                rcases le_or_gt (lam - 1) 0 with h | h
                · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 h).trans (le_max_left _ _)
                · exact (Real.rpow_le_rpow ht0.le ht.2 h.le).trans (le_max_right _ _))
              (hw_bd x hx) (hw_bd y hy)
        have hmvt' : |w x ^ lam - w y ^ lam| ≤ L_p * |w x - w y| := by
          simpa [abs_sub_comm] using hmvt
        have hLp_nn : 0 ≤ M₀ ^ (lam - 1) * L_p :=
          mul_nonneg (Real.rpow_nonneg hM₀ _) (mul_nonneg (by linarith) (by positivity))
        rw [Real.dist_eq, show Δ w x - Δ w y = -c₀ * (w x ^ lam - w y ^ lam) by
          linarith [hw_pde x hx, hw_pde y hy], abs_mul, abs_neg, abs_of_nonneg hc₀]
        calc c₀ * |w x ^ lam - w y ^ lam|
            ≤ M₀ ^ (lam - 1) * (L_p * |w x - w y|) :=
              mul_le_mul hc₀M hmvt' (abs_nonneg _) (Real.rpow_nonneg hM₀ _)
          _ = (M₀ ^ (lam - 1) * L_p) * dist (w x) (w y) := by rw [Real.dist_eq]; ring
          _ ≤ (M₀ ^ (lam - 1) * L_p) * ((H₀ : ℝ) * dist x y ^ (β : ℝ)) :=
              mul_le_mul_of_nonneg_left (hw_hol.dist_le hx hy) hLp_nn
          _ = (K_Δ : ℝ) * dist x y ^ (β : ℝ) := by
              change _ = (((M₀ ^ (lam - 1) * L_p).toNNReal : ℝ) * (H₀ : ℝ)) * _
              rw [Real.coe_toNNReal _ hLp_nn]; ring
    obtain ⟨hB1, hB2, hH2⟩ := hsch (Mu := Mu) (K := K_Δ) hw_cd
      (fun x hx ↦ abs_le.mpr ⟨by linarith [(hw_bd x hx).1, show (Mu : ℝ) = C_H from rfl],
        (hw_bd x hx).2⟩) hΔ_hol
    refine ⟨fun j hj x hx ↦ ?_, hH2⟩
    have hx_hi : x ∈ ball z R_hi := closedBall_subset_ball hlohi hx
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (by linarith [(hw_bd x hx_hi).1])]
      exact (hw_bd x hx_hi).2.trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hB1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  | succ m hm2 ih =>
    intro R_lo R_hi hlo hlohi; set R_mid : ℝ := (R_lo + R_hi) / 2
    have hlo_mid : R_lo < R_mid := by dsimp [R_mid]; linarith
    have hmid_hi : R_mid < R_hi := by dsimp [R_mid]; linarith
    have hmid_pos : 0 < R_mid := hlo.trans hlo_mid
    obtain ⟨B_m, H_m, hB_m, hIH⟩ := ih hmid_pos hmid_hi
    obtain ⟨_, C₂, C_Hm, _, _, hsch⟩ :=
      exists_laplacian_schauder_closedBall_of_ball n hβ hβ1 hlo hlo_mid
    let G_fun : ℕ → ℝ := fun k ↦
      (exists_rpow_iteratedFDeriv_bounds_of_Icc lam C_H hC_H k).choose
    have hG_spec : ∀ k, ∀ t ∈ Icc (1 / 2 : ℝ) C_H,
        ‖iteratedFDeriv ℝ k (fun s : ℝ ↦ s ^ lam) t‖ ≤ G_fun k :=
      fun k ↦ (exists_rpow_iteratedFDeriv_bounds_of_Icc lam C_H hC_H k).choose_spec.2
    have hG_nn : ∀ k, 0 ≤ G_fun k :=
      fun k ↦ (exists_rpow_iteratedFDeriv_bounds_of_Icc lam C_H hC_H k).choose_spec.1
    set B_f : ℝ := max (max 1 B_m ^ (m - 1) * ∑ c : OrderedFinpartition (m - 1), G_fun c.length)
      (max 1 B_m ^ m * ∑ c : OrderedFinpartition m, G_fun c.length)
    have hB_f : 0 ≤ B_f := le_max_of_le_left
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ hG_nn c.length))
    set Mu : ℝ≥0 := ⟨B_m, hB_m⟩; set L_f : ℝ≥0 := ⟨B_f, hB_f⟩ + 2 * ⟨B_f, hB_f⟩
    set K_f : ℝ≥0 := ⟨M₀ ^ (lam - 1), Real.rpow_nonneg hM₀ _⟩ * L_f
    refine ⟨max B_m (((n + 1 : ℕ) : ℝ) ^ (m + 1) * (C₂ * (Mu + K_f))),
      ((n + 1 : ℕ) : ℝ≥0) ^ (m + 1) * (C_Hm * (Mu + K_f)), by positivity,
      fun {z w c₀} hc₀ hc₀M hw_cd hw_bd hw_hol hw_pde ↦ ?_⟩
    obtain ⟨hB_prev, _⟩ := hIH hc₀ hc₀M (hw_cd.of_le (by exact_mod_cast Nat.le_succ m))
      hw_bd hw_hol hw_pde
    have hbm_sub : ball z R_mid ⊆ ball z R_hi := ball_subset_ball hmid_hi.le
    have hpow_cd : ContDiffOn ℝ m (fun y ↦ w y ^ lam) (ball z R_mid) := fun y hy ↦
      (Real.contDiffAt_rpow_const_of_ne
        (by linarith [(hw_bd y (hbm_sub hy)).1])).comp_contDiffWithinAt
        y (((hw_cd.mono hbm_sub).of_le (by exact_mod_cast Nat.le_succ m) y hy).of_le le_rfl)
    have hpow_bd : ∀ k ∈ ({m - 1, m} : Finset ℕ), ∀ y ∈ ball z R_mid,
        ‖iteratedFDeriv ℝ k (fun t ↦ w t ^ lam) y‖ ≤ B_f := fun k hk y hy ↦ by
      have hy_hi := hbm_sub hy
      have hk_le : k ≤ m := by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · omega
        · rw [Finset.mem_singleton.mp hk']
      have hca_w : ContDiffAt ℝ k w y := (hw_cd.contDiffAt (isOpen_ball.mem_nhds hy_hi)).of_le
        (by exact_mod_cast hk_le.trans (Nat.le_succ m))
      have hca_p : ContDiffAt ℝ k (fun s : ℝ ↦ s ^ lam) (w y) :=
        Real.contDiffAt_rpow_const_of_ne (by linarith [(hw_bd y hy_hi).1])
      have hfaa := hca_p.norm_iteratedFDeriv_comp_le_sum hca_w (B := B_m)
        (fun j _ hj ↦ hB_prev j (hj.trans hk_le) y (ball_subset_closedBall hy))
      refine hfaa.trans ?_
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
          hG_spec c.length (w y) (hw_bd y hy_hi)) (by positivity)).trans (le_max_left _ _)
      · rw [Finset.mem_singleton.mp hk']
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
          hG_spec c.length (w y) (hw_bd y hy_hi)) (by positivity)).trans (le_max_right _ _)
    have hpow_hol := hpow_cd.holderOnWith_iteratedFDeriv_of_lt isOpen_ball (convex_ball z R_mid)
      (by omega : m - 1 < m) hβ1.le (M := ⟨B_f, hB_f⟩) (L := ⟨B_f, hB_f⟩)
      (fun y hy ↦ hpow_bd (m - 1) (by simp) y hy)
      (fun y hy ↦ by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hpow_bd m (by simp) y hy)
    have h_dir : ∀ (vs : List E), vs.length = m - 1 → (∀ v ∈ vs, ‖v‖ = 1) →
        (∀ x ∈ closedBall z R_lo,
          ‖iteratedFDeriv ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs w) x‖ ≤ C₂ * (Mu + K_f)) ∧
        HolderOnWith (C_Hm * (Mu + K_f)) β
          (iteratedFDeriv ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs w)) (closedBall z R_lo) :=
      fun vs hvs_len hvs_n ↦ by
        let g : E → ℝ := TauCeti.iteratedFDerivAlong ℝ vs w
        let m_vs : Fin (m - 1) → E := fun i ↦ vs.get (i.cast hvs_len.symm)
        have heq_ofFn : List.ofFn m_vs = vs := by
          refine List.ext_getElem? fun i ↦ ?_; simp only [List.getElem?_ofFn, m_vs]; split_ifs
          · rw [List.get_eq_getElem, List.getElem?_eq_getElem (by omega)]; rfl
          · rw [List.getElem?_eq_none (by omega)]
        have hprod : ∏ i : Fin (m - 1), ‖m_vs i‖ = 1 :=
          Finset.prod_eq_one fun i _ ↦ hvs_n _ (List.get_mem _ _)
        have hg_cd : ContDiffOn ℝ 2 g (ball z R_mid) :=
          (hw_cd.mono hbm_sub).iteratedFDerivAlong isOpen_ball vs
            (by rw [hvs_len]; exact_mod_cast (by omega : 2 + (m - 1) ≤ m + 1))
        have hg_bd : ∀ y ∈ ball z R_mid, |g y| ≤ Mu := fun y hy ↦ by
          have hca_w : ContDiffAt ℝ (m - 1) w y :=
            (hw_cd.contDiffAt (isOpen_ball.mem_nhds (hbm_sub hy))).of_le
              (m := ((m - 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (by omega : m - 1 ≤ m + 1))
          rw [show g y = iteratedFDeriv ℝ (m - 1) w y m_vs by
              rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt hca_w, heq_ofFn],
            ← Real.norm_eq_abs]
          exact ((iteratedFDeriv ℝ (m - 1) w y).le_opNorm _).trans (by
            rw [hprod, mul_one]; exact hB_prev (m - 1) (by omega) y (ball_subset_closedBall hy))
        have hΔg_eq : ∀ t ∈ ball z R_mid,
            Δ g t = -c₀ * iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) t m_vs := fun t ht ↦ by
          have hca_t : ContDiffAt ℝ (vs.length + 2) w t := by
            rw [hvs_len]
            exact (hw_cd.contDiffAt (isOpen_ball.mem_nhds (hbm_sub ht))).of_le
              (m := ((m - 1 + 2 : ℕ) : ℕ∞ω)) (by exact_mod_cast (by omega : m - 1 + 2 ≤ m + 1))
          have hev_Δ : Δ w =ᶠ[𝓝 t] (-c₀) • (fun s ↦ w s ^ lam) := by
            filter_upwards [isOpen_ball.mem_nhds (hbm_sub ht)] with s hs
            simp only [Pi.smul_apply, smul_eq_mul]; linarith [hw_pde s hs]
          have hca_p : ContDiffAt ℝ (m - 1) (fun s ↦ w s ^ lam) t :=
            (hpow_cd.contDiffAt (isOpen_ball.mem_nhds ht)).of_le
              (m := ((m - 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (by omega : m - 1 ≤ m))
          have hsmul := iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt
            (hca_p.const_smul (-c₀)) m_vs
          rw [laplacian_iteratedFDerivAlong_of_contDiffAt vs hca_t,
            (hev_Δ.iteratedFDerivAlong (𝕜 := ℝ) vs).eq_of_nhds, ← heq_ofFn,
            show (-c₀) • (fun s : E ↦ w s ^ lam) = fun s ↦ (-c₀) • w s ^ lam from rfl, hsmul,
            show (fun y : E ↦ (-c₀) • w y ^ lam) = (-c₀) • fun s : E ↦ w s ^ lam from rfl,
            iteratedFDeriv_const_smul_apply hca_p]; rfl
        have hg_Δ_hol : HolderOnWith K_f β (Δ g) (ball z R_mid) :=
          HolderOnWith.of_dist_le fun x hx y hy ↦ by
            rw [hΔg_eq x hx, hΔg_eq y hy, Real.dist_eq, ← mul_sub, abs_mul, abs_neg,
              abs_of_nonneg hc₀]
            have h1 : |iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) x m_vs -
                iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) y m_vs| ≤
                dist (iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) x)
                  (iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) y) := by
              rw [← Real.norm_eq_abs, dist_eq_norm]
              change ‖(iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) x -
                iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) y) m_vs‖ ≤ _
              exact (ContinuousMultilinearMap.le_opNorm _ m_vs).trans (by rw [hprod, mul_one])
            calc c₀ * |iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) x m_vs -
                  iteratedFDeriv ℝ (m - 1) (fun s ↦ w s ^ lam) y m_vs|
                ≤ M₀ ^ (lam - 1) * ((L_f : ℝ) * dist x y ^ (β : ℝ)) :=
                  mul_le_mul hc₀M (h1.trans (hpow_hol.dist_le hx hy)) (abs_nonneg _)
                    (Real.rpow_nonneg hM₀ _)
              _ = (K_f : ℝ) * dist x y ^ (β : ℝ) := by
                  change _ = ((M₀ ^ (lam - 1) : ℝ) * (L_f : ℝ)) * _; ring
        exact ⟨(hsch (Mu := Mu) (K := K_f) hg_cd hg_bd hg_Δ_hol).2.1,
          (hsch (Mu := Mu) (K := K_f) hg_cd hg_bd hg_Δ_hol).2.2⟩
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have hb_norm : ∀ i : Fin (n + 1), ‖b i‖ = 1 := fun i ↦ by simp [b]
    have hsplit_eq : ∀ (f : Fin (m + 1) → Fin (n + 1)) (x : E), x ∈ closedBall z R_lo →
        iteratedFDeriv ℝ (m + 1) w x (fun k ↦ b (f k)) =
          iteratedFDeriv ℝ 2 (TauCeti.iteratedFDerivAlong ℝ
            (List.ofFn fun j : Fin (m - 1) ↦ b (f ⟨j.1 + 2, by omega⟩)) w) x
            ![b (f ⟨0, Nat.succ_pos m⟩), b (f ⟨1, by omega⟩)] := fun f x hx ↦ by
      set vs_f := List.ofFn fun j : Fin (m - 1) ↦ b (f ⟨j.1 + 2, by omega⟩)
      have hlen_vs : vs_f.length = m - 1 := List.length_ofFn
      have hca := hw_cd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hlohi hx))
      have hca_g : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs_f w) x :=
        ((hw_cd.mono hbm_sub).iteratedFDerivAlong isOpen_ball vs_f (by
          rw [hlen_vs]; exact_mod_cast (by omega : 2 + (m - 1) ≤ m + 1))).contDiffAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball hlo_mid hx))
      have hlist : [b (f ⟨0, Nat.succ_pos m⟩), b (f ⟨1, by omega⟩)] ++ vs_f =
          List.ofFn (fun k : Fin (m + 1) ↦ b (f k)) := by
        refine List.ext_getElem? fun i ↦ ?_
        rcases i with _ | _ | i
        · simp
        · simp [show (1 : ℕ) < m + 1 by omega]
        · simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append,
            List.getElem?_ofFn, vs_f]
          by_cases h1 : i < m - 1
          · rw [dite_eq_left h1, dite_eq_left (by omega)]
          · rw [dite_eq_right h1, dite_eq_right (by omega)]
      rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt hca, ← hlist,
        TauCeti.iteratedFDerivAlong_append, iteratedFDerivAlong_pair_eq_iteratedFDeriv_two hca_g]
    refine ⟨fun j hj x hx ↦ ?_, ?_⟩
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (hB_prev j (Nat.lt_succ_iff.mp hlt) x
          (closedBall_subset_closedBall hlo_mid.le hx)).trans (le_max_left _ _)
      · refine (opNorm_le_card_pow_mul_of_norm_apply_le (iteratedFDeriv ℝ (m + 1) w x)
          fun f ↦ ?_).trans (le_max_right _ _)
        let vs_f := List.ofFn fun j : Fin (m - 1) ↦ b (f ⟨j.1 + 2, by omega⟩)
        have hd := (h_dir vs_f (by simp [vs_f]) fun v hv ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hv; exact hb_norm _).1 x hx
        rw [hsplit_eq f x hx]
        refine ((iteratedFDeriv ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs_f w) x).le_opNorm _).trans ?_
        have hprod2 : ∏ i : Fin 2,
            ‖(![b (f ⟨0, Nat.succ_pos m⟩), b (f ⟨1, by omega⟩)] : Fin 2 → E) i‖ = 1 := by
          simp [Fin.prod_univ_two, hb_norm]
        rw [hprod2, mul_one]; exact hd
    · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_; rw [dist_eq_norm]
      refine (opNorm_le_card_pow_mul_of_norm_apply_le
        (iteratedFDeriv ℝ (m + 1) w x - iteratedFDeriv ℝ (m + 1) w y)
        (B := ((C_Hm * (Mu + K_f) : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ)) fun f ↦ ?_).trans
        (by push_cast; exact le_of_eq (by ring))
      let vs_f := List.ofFn fun j : Fin (m - 1) ↦ b (f ⟨j.1 + 2, by omega⟩)
      have hd := (h_dir vs_f (by simp [vs_f]) fun v hv ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hv; exact hb_norm _).2.dist_le hx hy
      rw [sub_apply, hsplit_eq f x hx, hsplit_eq f y hy, ← sub_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hprod2 : ∏ i : Fin 2,
          ‖(![b (f ⟨0, Nat.succ_pos m⟩), b (f ⟨1, by omega⟩)] : Fin 2 → E) i‖ = 1 := by
        simp [Fin.prod_univ_two, hb_norm]
      rw [hprod2, mul_one, ← dist_eq_norm]; exact hd

private def jetMapOnBall (n S_top : ℕ) {r_k : ℕ → ℝ}
    {u_k : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cd_top : ∀ k, ContDiffOn ℝ (S_top : ℕ) (u_k k) (ball 0 (r_k k)))
    (k₀ : ℕ → ℕ) (hr_big : ∀ M k, k₀ M ≤ k → (M : ℝ) + 3 < r_k k) (M k : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1),
      Π j : Fin (S_top + 1), ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦
        EuclideanSpace ℝ (Fin (n + 1))) ℝ) :=
  if hk : k₀ M ≤ k then
    ⟨fun x j ↦ iteratedFDeriv ℝ j.1 (u_k k) x.1, continuous_pi fun j ↦
      ((hu_cd_top k).continuousOn_iteratedFDerivWithin (by exact_mod_cast
        (Nat.lt_succ_iff.mp j.isLt : j.1 ≤ S_top)) isOpen_ball.uniqueDiffOn |>.congr
        fun y hy ↦ (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
          (((hu_cd_top k).contDiffAt (isOpen_ball.mem_nhds hy)).of_le
            (m := (j.1 : ℕ∞ω)) (by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt : j.1 ≤ S_top)))
          hy).symm).comp_continuous
        continuous_subtype_val fun x ↦ mem_ball.mpr
          (by linarith [mem_closedBall.mp x.2, hr_big M k hk])⟩
  else 0

private lemma jetMapOnBall_of_le (n S_top : ℕ) {r_k : ℕ → ℝ}
    {u_k : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cd_top : ∀ k, ContDiffOn ℝ (S_top : ℕ) (u_k k) (ball 0 (r_k k)))
    (k₀ : ℕ → ℕ) (hr_big : ∀ M k, k₀ M ≤ k → (M : ℝ) + 3 < r_k k) {M k : ℕ} (hk : k₀ M ≤ k)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))
    (j : Fin (S_top + 1)) :
    jetMapOnBall n S_top hu_cd_top k₀ hr_big M k x j = iteratedFDeriv ℝ j.1 (u_k k) x.1 := by
  rw [jetMapOnBall, dite_eq_left hk]; rfl

private lemma exists_subseq_tendsto_jetMapOnBall (n S_top : ℕ) {r_k : ℕ → ℝ}
    {u_k : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cd_top : ∀ k, ContDiffOn ℝ (S_top : ℕ) (u_k k) (ball 0 (r_k k)))
    (k₀ : ℕ → ℕ) (α_M : ℕ → ℝ≥0) (B_M : ℕ → ℝ) (H_M : ℕ → ℝ≥0)
    (hα_M : ∀ M, 0 < α_M M) (hB_M : ∀ M, 0 ≤ B_M M)
    (hr_big : ∀ M k, k₀ M ≤ k → (M : ℝ) + 3 < r_k k)
    (hB_prop : ∀ M k, k₀ M ≤ k → ∀ j ≤ S_top,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1),
        ‖iteratedFDeriv ℝ j (u_k k) x‖ ≤ B_M M)
    (hH_prop : ∀ M k, k₀ M ≤ k → HolderOnWith (H_M M) (α_M M) (iteratedFDeriv ℝ S_top (u_k k))
      (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))) :
    ∃ (j_lim : ∀ M : ℕ, BoundedContinuousFunction
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))
        (Π j : Fin (S_top + 1), ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦
          EuclideanSpace ℝ (Fin (n + 1))) ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ M : ℕ,
        Tendsto (fun m ↦ BoundedContinuousFunction.mkOfCompact
          (jetMapOnBall n S_top hu_cd_top k₀ hr_big M (φ m))) atTop (𝓝 (j_lim M)) := by
  have hKN_cpt : ∀ M : ℕ,
      IsCompact (closure (range (jetMapOnBall n S_top hu_cd_top k₀ hr_big M))) := fun M ↦ by
    have hB_nn : 0 ≤ B_M M := hB_M M
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (Metric.equicontinuous_of_continuity_modulus
        (fun t ↦ B_M M * t + (H_M M : ℝ) * t ^ (α_M M : ℝ))
        (by
          have hα_pos : (0 : ℝ) < (α_M M : ℝ) := NNReal.coe_pos.mpr (hα_M M)
          simpa [Real.zero_rpow hα_pos.ne'] using
            ((tendsto_const_nhds (x := B_M M)).mul continuous_id.continuousAt.tendsto).add
              ((tendsto_const_nhds (x := (H_M M : ℝ))).mul
                (Real.continuousAt_rpow_const 0 (α_M M : ℝ) (Or.inr hα_pos.le)).tendsto))
        _ fun x y k ↦ by
        by_cases hk : k₀ M ≤ k
        · rw [dist_pi_le_iff (by positivity)]; intro j
          rw [jetMapOnBall_of_le n S_top hu_cd_top k₀ hr_big hk,
            jetMapOnBall_of_le n S_top hu_cd_top k₀ hr_big hk]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hj_lt | hj_eq
          · have hsub_ball : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1) ⊆
                ball 0 (r_k k) := fun z hz ↦
              mem_ball.mpr (by linarith [mem_closedBall.mp hz, hr_big M k hk])
            have hlip : LipschitzOnWith (B_M M).toNNReal (iteratedFDeriv ℝ j.1 (u_k k))
                (closedBall 0 ((M : ℝ) + 1)) :=
              Convex.lipschitzOnWith_of_nnNorm_fderiv_le
                (fun z hz ↦ (((hu_cd_top k).contDiffAt (isOpen_ball.mem_nhds (hsub_ball hz))).of_le
                  (m := (j.1 + 1 : ℕ)) (by exact_mod_cast hj_lt)).differentiableAt_iteratedFDeriv
                  (by exact_mod_cast Nat.lt_succ_self j.1))
                (fun z hz ↦ by
                  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB_nn,
                    norm_fderiv_iteratedFDeriv]
                  exact hB_prop M k hk (j.1 + 1) (by omega) z hz) (convex_closedBall 0 _)
            have hd := hlip.dist_le_mul x.1 x.2 y.1 y.2; rw [Real.coe_toNNReal _ hB_nn] at hd
            exact hd.trans (le_add_of_nonneg_right
              (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)))
          · exact ((hj_eq ▸ hH_prop M k hk).dist_le x.2 y.2).trans
              (le_add_of_nonneg_left (mul_nonneg hB_nn dist_nonneg))
        · simp only [jetMapOnBall, dite_eq_right hk, ContinuousMap.coe_zero, Pi.zero_apply,
            dist_self]
          positivity)
      fun x ↦ ⟨Set.univ.pi fun j ↦ closedBall (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦
          EuclideanSpace ℝ (Fin (n + 1))) ℝ) (B_M M),
        isCompact_univ_pi fun j ↦ @isCompact_closedBall _ _
          (@FiniteDimensional.proper ℝ _ _ _ _ _
            (finiteDimensional_continuousMultilinearMap (n + 1) j.1)) 0
          (B_M M), fun k j _ ↦ by
        rw [mem_closedBall_zero_iff]
        by_cases hk : k₀ M ≤ k
        · rw [jetMapOnBall_of_le n S_top hu_cd_top k₀ hr_big hk]
          exact hB_prop M k hk j.1 (Nat.lt_succ_iff.mp j.isLt) x.1 x.2
        · simp only [jetMapOnBall, dite_eq_right hk, ContinuousMap.coe_zero, Pi.zero_apply,
            norm_zero, hB_nn]⟩
  have hKN_bcf : ∀ M : ℕ, IsCompact (BoundedContinuousFunction.mkOfCompact ''
      closure (range (jetMapOnBall n S_top hu_cd_top k₀ hr_big M))) := fun M ↦
    (hKN_cpt M).image
      (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact _ _).isEmbedding.continuous
  obtain ⟨j_lim, -, φ, hφ, hlim_pi⟩ := (isCompact_univ_pi hKN_bcf).tendsto_subseq
    fun k M _ ↦ ⟨jetMapOnBall n S_top hu_cd_top k₀ hr_big M k, subset_closure ⟨k, rfl⟩, rfl⟩
  exact ⟨j_lim, φ, hφ, tendsto_pi_nhds.mp hlim_pi⟩

private lemma exists_contDiff_of_tendstoUniformlyOn_jets (n S_top : ℕ) {r_k : ℕ → ℝ}
    {u_k : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cd_top : ∀ k, ContDiffOn ℝ (S_top : ℕ) (u_k k) (ball 0 (r_k k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {k₀ : ℕ → ℕ} (hr_big : ∀ M k, k₀ M ≤ k → (M : ℝ) + 3 < r_k k)
    {g_j : ∀ j : Fin (S_top + 1), EuclideanSpace ℝ (Fin (n + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hg_cont : ∀ (M : ℕ) (j : Fin (S_top + 1)),
      ContinuousOn (g_j j) (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1)))
    (hunif_BM : ∀ (M : ℕ) (j : Fin (S_top + 1)),
      TendstoUniformlyOn (fun m ↦ iteratedFDeriv ℝ j.1 (u_k (φ m))) (g_j j) atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ S_top v ∧
      ∀ (M : ℕ) (j : ℕ), j ≤ S_top →
        TendstoUniformlyOn (fun m ↦ iteratedFDeriv ℝ j (u_k (φ m)))
          (iteratedFDeriv ℝ j v) atTop (closedBall 0 ((M : ℝ) + 1)) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ g_j ⟨0, Nat.zero_lt_succ S_top⟩ x Fin.elim0
  have hhas_deriv : ∀ (k : ℕ) (hk : k < S_top) (x : EuclideanSpace ℝ (Fin (n + 1))),
      HasFDerivAt (g_j ⟨k, Nat.lt_succ_of_lt hk⟩)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦
          EuclideanSpace ℝ (Fin (n + 1))) ℝ (g_j ⟨k + 1, Nat.succ_lt_succ hk⟩ x)) x :=
    fun k hk x ↦ by
      have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ((⌊‖x‖⌋₊ : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hφ.tendsto_atTop (k₀ ⌊‖x‖⌋₊))
      refine hasFDerivAt_of_tendstoUniformlyOn (s := ball 0 ((⌊‖x‖⌋₊ : ℝ) + 1)) isOpen_ball
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦
          EuclideanSpace ℝ (Fin (n + 1))) ℝ).isometry.uniformContinuous.comp_tendstoUniformlyOn
          (((hunif_BM ⌊‖x‖⌋₊ ⟨k + 1, Nat.succ_lt_succ hk⟩).mono
            ball_subset_closedBall).seq_tendstoUniformlyOn
            (fun m ↦ m + m₀) (tendsto_add_atTop_nat m₀)))
        (fun m y hy ↦ ?_)
        (fun y hy ↦ ((hunif_BM ⌊‖x‖⌋₊ ⟨k, Nat.lt_succ_of_lt hk⟩).tendsto_at
          (ball_subset_closedBall hy)).comp (tendsto_add_atTop_nat m₀))
        hx_ball
      have hy_r : y ∈ ball 0 (r_k (φ (m + m₀))) := mem_ball.mpr
        (by
          linarith [mem_ball.mp hy,
            hr_big ⌊‖x‖⌋₊ (φ (m + m₀)) (hm₀ (m + m₀) (Nat.le_add_left m₀ m))])
      have hdiff := (((hu_cd_top (φ (m + m₀))).contDiffAt (isOpen_ball.mem_nhds hy_r)).of_le
        (m := (k + 1 : ℕ)) (by exact_mod_cast Nat.succ_le_of_lt hk)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
      dsimp only [Function.comp_def]
      have hf_eq : (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦
            EuclideanSpace ℝ (Fin (n + 1))) ℝ) (iteratedFDeriv ℝ (k + 1) (u_k (φ (m + m₀))) y) =
          fderiv ℝ (iteratedFDeriv ℝ k (u_k (φ (m + m₀)))) y := by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦
          EuclideanSpace ℝ (Fin (n + 1))) ℝ).apply_symm_apply _
      rw [hf_eq]; exact hdiff.hasFDerivAt
  have hderiv_id : ∀ (k : ℕ) (hk : k ≤ S_top) (x : EuclideanSpace ℝ (Fin (n + 1))),
      iteratedFDeriv ℝ k v x = g_j ⟨k, Nat.lt_succ_of_le hk⟩ x := fun k hk ↦ by
    induction k with
    | zero => intro x; ext m; rw [Subsingleton.elim m Fin.elim0, iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro x
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        show iteratedFDeriv ℝ k v = g_j ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ from
          funext (ih (Nat.le_of_succ_le hk)), (hhas_deriv k hk x).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦
        EuclideanSpace ℝ (Fin (n + 1))) ℝ).symm_apply_apply _
  have hv_cd_top : ContDiff ℝ S_top v := by
    rw [contDiff_nat_iff_continuous_differentiable]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [show (fun x ↦ iteratedFDeriv ℝ k v x) = g_j ⟨k, Nat.lt_succ_of_le hk⟩ from
          funext (hderiv_id k hk), continuous_iff_continuousAt]; intro x
      have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ((⌊‖x‖⌋₊ : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
      exact (hg_cont ⌊‖x‖⌋₊ ⟨k, Nat.lt_succ_of_le hk⟩).continuousAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hx_ball) ball_subset_closedBall)
    · intro x; rw [show (fun y ↦ iteratedFDeriv ℝ k v y) = g_j ⟨k, Nat.lt_succ_of_lt hk⟩ from
        funext (hderiv_id k hk.le)]
      exact (hhas_deriv k hk x).differentiableAt
  exact ⟨v, hv_cd_top, fun M j hj ↦ by
    simpa only [funext (hderiv_id j hj)] using hunif_BM M ⟨j, Nat.lt_succ_of_le hj⟩⟩

private lemma exists_subseq_tendsto_contDiff_of_jet_bounds (n S_top : ℕ) {r_k : ℕ → ℝ}
    {u_k : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cd_top : ∀ k, ContDiffOn ℝ (S_top : ℕ) (u_k k) (ball 0 (r_k k)))
    (hball_bds : ∀ M : ℕ, ∃ (k₀ : ℕ) (α : ℝ≥0) (B_M : ℝ) (H_M : ℝ≥0),
      0 < α ∧ 0 ≤ B_M ∧ ∀ k ≥ k₀, ((M : ℝ) + 3 < r_k k) ∧
        (∀ j ≤ S_top, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1),
          ‖iteratedFDeriv ℝ j (u_k k) x‖ ≤ B_M) ∧
        HolderOnWith H_M α (iteratedFDeriv ℝ S_top (u_k k))
          (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      StrictMono φ ∧ ContDiff ℝ S_top v ∧
      ∀ (M : ℕ) (j : ℕ), j ≤ S_top →
        TendstoUniformlyOn (fun m ↦ iteratedFDeriv ℝ j (u_k (φ m)))
          (iteratedFDeriv ℝ j v) atTop (closedBall 0 ((M : ℝ) + 1)) := by
  obtain ⟨k₀, h1⟩ := Classical.axiomOfChoice hball_bds
  obtain ⟨α_M, h2⟩ := Classical.axiomOfChoice h1
  obtain ⟨B_M, h3⟩ := Classical.axiomOfChoice h2
  obtain ⟨H_M, hM⟩ := Classical.axiomOfChoice h3
  have hr_big : ∀ M k, k₀ M ≤ k → (M : ℝ) + 3 < r_k k := fun M k hk ↦ ((hM M).2.2 k hk).1
  obtain ⟨j_lim, φ, hφ, hlim_M⟩ := exists_subseq_tendsto_jetMapOnBall n S_top hu_cd_top k₀ α_M B_M
    H_M (fun M ↦ (hM M).1) (fun M ↦ (hM M).2.1) hr_big
    (fun M k hk ↦ ((hM M).2.2 k hk).2.1) (fun M k hk ↦ ((hM M).2.2 k hk).2.2)
  have hpt_lim : ∀ (M : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))}
      (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))
      (j : Fin (S_top + 1)),
      Tendsto (fun m ↦ iteratedFDeriv ℝ j.1 (u_k (φ m)) x) atTop (𝓝 (j_lim M ⟨x, hx⟩ j)) :=
    fun M {x} hx j ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [tendsto_atTop.mp hφ.tendsto_atTop (k₀ M),
        Metric.tendsto_nhds.mp (hlim_M M) ε hε] with m hm hd
      have hpt := (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt hd
      have hj := (dist_pi_lt_iff hε).mp hpt j
      change dist (jetMapOnBall n S_top hu_cd_top k₀ hr_big M (φ m) ⟨x, hx⟩ j)
        (j_lim M ⟨x, hx⟩ j) < ε at hj
      rwa [jetMapOnBall_of_le n S_top hu_cd_top k₀ hr_big hm] at hj
  have hx_mem : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((⌊‖x‖⌋₊ : ℝ) + 1) := fun x ↦ by
    rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖x‖).le
  let g_j : ∀ j : Fin (S_top + 1), EuclideanSpace ℝ (Fin (n + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ EuclideanSpace ℝ (Fin (n + 1))) ℝ :=
    fun j x ↦ j_lim ⌊‖x‖⌋₊ ⟨x, hx_mem x⟩ j
  have hj_eq : ∀ (M : ℕ) (x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1))
      (j : Fin (S_top + 1)), j_lim M x j = g_j j x.1 := fun M x j ↦
    tendsto_nhds_unique (hpt_lim M x.2 j) (hpt_lim ⌊‖x.1‖⌋₊ (hx_mem x.1) j)
  have hg_cont : ∀ (M : ℕ) (j : Fin (S_top + 1)),
      ContinuousOn (g_j j) (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1)) :=
    fun M j ↦ continuousOn_iff_continuous_domRestrict.mpr
      (((continuous_apply j).comp (j_lim M).continuous).congr fun y ↦ hj_eq M y j)
  have hunif_BM : ∀ (M : ℕ) (j : Fin (S_top + 1)),
      TendstoUniformlyOn (fun m ↦ iteratedFDeriv ℝ j.1 (u_k (φ m))) (g_j j) atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((M : ℝ) + 1)) :=
    fun M j ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [tendsto_atTop.mp hφ.tendsto_atTop (k₀ M),
        Metric.tendsto_nhds.mp (hlim_M M) ε hε] with m hm hd x hx
      have hpt := (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt hd
      have hj_lt := (dist_pi_lt_iff hε).mp hpt j
      change dist (jetMapOnBall n S_top hu_cd_top k₀ hr_big M (φ m) ⟨x, hx⟩ j)
        (j_lim M ⟨x, hx⟩ j) < ε at hj_lt
      rw [jetMapOnBall_of_le n S_top hu_cd_top k₀ hr_big hm, hj_eq M ⟨x, hx⟩ j,
        dist_comm] at hj_lt
      exact hj_lt
  obtain ⟨v, hv_cd, hv_unif⟩ := exists_contDiff_of_tendstoUniformlyOn_jets n S_top hu_cd_top hφ
    hr_big hg_cont hunif_BM
  exact ⟨φ, v, hφ, hv_cd, hv_unif⟩

/-- **Higher-order interior Schauder `C^{s,\beta}` bootstrap and `C^s_{\mathrm{loc}}` compactness**:
locally uniformly bounded nonnegative classical solutions `u_k` of `-Δ u_k = u_k ^ lam` (`1 < lam`)
on exhausting balls `ball 0 (r_k k)` (`r_k k → ∞`) admit a subsequence converging in
`C^s_{\mathrm{loc}}` (and `C^{\max(2, s)}`) to a global nonnegative solution `v`. -/
theorem exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 1 < lam) (s : ℕ)
    {r_k : ℕ → ℝ} (hr_k : Tendsto r_k atTop atTop)
    {u_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ∀ k, ContDiffOn ℝ (max 2 s) (u_k k) (ball 0 (r_k k)))
    (hu_pde : ∀ k, ∀ x ∈ ball 0 (r_k k), 0 ≤ u_k k x ∧ -Δ (u_k k) x = u_k k x ^ lam)
    (hu_bdd : ∀ R : ℝ, 0 < R → ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ᶠ k in atTop,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, u_k k x ≤ M₀) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin N) → ℝ),
      StrictMono φ ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ (max 2 s) v ∧
      (∀ x, 0 ≤ v x ∧ -Δ v x = v x ^ lam) ∧
      ∀ R : ℝ, 0 < R → ∀ r ≤ s,
        TendstoUniformlyOn (fun m ↦ iteratedFDeriv ℝ r (u_k (φ m)))
          (iteratedFDeriv ℝ r v) atTop (closedBall 0 R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set S_top : ℕ := max 2 s; have hS_ge2 : 2 ≤ S_top := le_max_left 2 s
  have hmax : (↑(max 2 s) : ℕ∞ω) = max 2 (s : ℕ∞ω) := by
    rcases le_total 2 s with h | h <;> simp [h]
  have hu_cd_top : ∀ k, ContDiffOn ℝ (S_top : ℕ) (u_k k) (ball 0 (r_k k)) := fun k ↦ by
    simpa [S_top, hmax] using hu_cd k
  obtain ⟨C_H, hC_H, hHarnack⟩ := exists_le_mul_center_of_neg_laplacian_eq_rpow (n + 1) (by omega)
  have hball_bds : ∀ M : ℕ, ∃ (k₀ : ℕ) (α : ℝ≥0) (B_M : ℝ) (H_M : ℝ≥0),
      0 < α ∧ 0 ≤ B_M ∧ ∀ k ≥ k₀, ((M : ℝ) + 3 < r_k k) ∧
        (∀ j ≤ S_top, ∀ x ∈ closedBall (0 : E) ((M : ℝ) + 1),
          ‖iteratedFDeriv ℝ j (u_k k) x‖ ≤ B_M) ∧
        HolderOnWith H_M α (iteratedFDeriv ℝ S_top (u_k k)) (closedBall (0 : E) ((M : ℝ) + 1)) := by
    intro M; set R : ℝ := (M : ℝ) + 1
    obtain ⟨M₀, hM₀, hk_bdd⟩ := hu_bdd (R + 2) (by positivity)
    rw [Filter.eventually_atTop] at hk_bdd; obtain ⟨k₁, hk₁⟩ := hk_bdd
    obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (hr_k.eventually_gt_atTop (R + 2))
    set r₁ : ℝ := min 1 ((M₀ ^ (lam - 1) + 1) ^ (-(1 / 2 : ℝ)))
    have hr₁ : 0 < r₁ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
    have hscale : M₀ ^ (lam - 1) * r₁ ^ 2 ≤ 1 := by
      have h1 : r₁ ^ 2 ≤ (M₀ ^ (lam - 1) + 1)⁻¹ :=
        (pow_le_pow_left₀ hr₁.le (min_le_right 1 _) 2).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num; exact Real.rpow_neg_one _)
      calc M₀ ^ (lam - 1) * r₁ ^ 2 ≤ M₀ ^ (lam - 1) * (M₀ ^ (lam - 1) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM₀ _)
        _ ≤ (M₀ ^ (lam - 1) + 1) * (M₀ ^ (lam - 1) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    obtain ⟨β, δ₀, _, hβ, hβ1, hδ₀, hδ₀_le, hDG⟩ :=
      exists_holderOnWith_and_lower_bound_normalized (n + 1) (by omega) hlam hM₀ hr₁ hC_H
    obtain ⟨B_top, H_top, _, hBoot⟩ := exists_uniform_c_m_beta_normalized n hlam hM₀ hC_H hβ hβ1
      S_top hS_ge2 (half_pos hδ₀) (half_lt_self hδ₀)
    set B_M : ℝ := max 0 (M₀ * B_top)
    set H_M : ℝ≥0 :=
      M₀.toNNReal * H_top + ⟨2 * B_M, by positivity⟩ * ⟨δ₀ / 2, (half_pos hδ₀).le⟩ ^ (-(β : ℝ))
    refine ⟨max k₁ k₂, β, B_M, H_M, hβ, le_max_left _ _, fun k hk ↦ ?_⟩
    have hr_big : (M : ℝ) + 3 < r_k k := by
      have hk2 := hk₂ k ((le_max_right k₁ k₂).trans hk)
      dsimp [R] at hk2; linarith
    have hu_le_M₀ := hk₁ k ((le_max_left k₁ k₂).trans hk)
    refine ⟨hr_big, ?_⟩
    by_cases hzero : ∃ x₀ ∈ ball (0 : E) (r_k k), u_k k x₀ = 0
    · obtain ⟨x₀, hx₀, hx₀_eq⟩ := hzero
      have hconst := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn isOpen_ball hx₀
        (convex_ball 0 _).isPreconnected
        (fun y hy ↦ ((hu_cd_top k).contDiffAt (isOpen_ball.mem_nhds hy)).of_le
          (by exact_mod_cast hS_ge2))
        (fun y hy ↦ by linarith [(hu_pde k y hy).2, Real.rpow_nonneg (hu_pde k y hy).1 lam])
        (isMinOn_iff.mpr fun y hy ↦ by rw [hx₀_eq]; exact (hu_pde k y hy).1)
      have hder0 : ∀ j, ∀ x ∈ closedBall (0 : E) R, iteratedFDeriv ℝ j (u_k k) x = 0 :=
        fun j x hx ↦ by
          have hev0 : u_k k =ᶠ[𝓝 x] (fun _ : E ↦ (0 : ℝ)) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr (by linarith [mem_closedBall.mp hx] :
              dist x 0 < r_k k))] with y hy
            simpa [hx₀_eq] using hconst hy
          rw [(hev0.iteratedFDeriv ℝ j).eq_of_nhds]
          by_cases hj0 : j = 0
          · subst hj0; ext m; simp
          · rw [iteratedFDeriv_const_of_ne hj0]; rfl
      exact ⟨fun j _ x hx ↦ by rw [hder0 j x hx, norm_zero]; exact le_max_left _ _,
        HolderOnWith.of_dist_le fun x hx y hy ↦ by
          rw [hder0 S_top x hx, hder0 S_top y hy, dist_self]; positivity⟩
    · have hu_pos : ∀ y ∈ ball (0 : E) (r_k k), 0 < u_k k y := fun y hy ↦
        lt_of_le_of_ne (hu_pde k y hy).1 fun h0 ↦ hzero ⟨y, hy, h0.symm⟩
      have hloc : ∀ z ∈ closedBall (0 : E) R,
          (∀ j ≤ S_top, ∀ x ∈ closedBall z (δ₀ / 2), ‖iteratedFDeriv ℝ j (u_k k) x‖ ≤ B_M) ∧
          HolderOnWith (M₀.toNNReal * H_top) β (iteratedFDeriv ℝ S_top (u_k k))
            (closedBall z (δ₀ / 2)) := by
        intro z hz
        have hsub2r₁ : ball z (2 * r₁) ⊆ ball 0 (r_k k) := fun y hy ↦ mem_ball.mpr
          (by linarith [dist_triangle y z 0, mem_ball.mp hy, mem_closedBall.mp hz])
        have hsub2r₁_cb : ball z (2 * r₁) ⊆ closedBall 0 (R + 2) := fun y hy ↦ mem_closedBall.mpr
          (by linarith [dist_triangle y z 0, mem_ball.mp hy, mem_closedBall.mp hz])
        have hhar := hHarnack hlam hM₀ hr₁ hscale
          (((hu_cd_top k).mono hsub2r₁).of_le (m := 2) (by exact_mod_cast hS_ge2))
          (fun y hy ↦
            ⟨(hu_pde k y (hsub2r₁ hy)).1, hu_le_M₀ y (hsub2r₁_cb hy), (hu_pde k y (hsub2r₁ hy)).2⟩)
        have hdg := hDG (((hu_cd_top k).mono hsub2r₁).of_le (m := 2) (by exact_mod_cast hS_ge2))
          (fun y hy ↦
            ⟨hu_pos y (hsub2r₁ hy), hu_le_M₀ y (hsub2r₁_cb hy), (hu_pde k y (hsub2r₁ hy)).2⟩) hhar
        have huz : 0 < u_k k z := hu_pos z (hsub2r₁ (mem_ball_self (by positivity)))
        have huz_le : u_k k z ≤ M₀ := hu_le_M₀ z (hsub2r₁_cb (mem_ball_self (by positivity)))
        have hsub_δ : ball z δ₀ ⊆ ball z (2 * r₁) := ball_subset_ball (by linarith)
        have hw_cd : ContDiffOn ℝ S_top ((u_k k z)⁻¹ • u_k k) (ball z δ₀) :=
          ((hu_cd_top k).mono (hsub_δ.trans hsub2r₁)).const_smul (u_k k z)⁻¹
        have hw_pde : ∀ y ∈ ball z δ₀, -Δ ((u_k k z)⁻¹ • u_k k) y =
            u_k k z ^ (lam - 1) * (((u_k k z)⁻¹ • u_k k) y) ^ lam := fun y hy ↦ by
          have hca := ((hu_cd_top k).contDiffAt (isOpen_ball.mem_nhds (hsub2r₁ (hsub_δ hy)))).of_le
            (m := 2) (by exact_mod_cast hS_ge2)
          rw [laplacian_smul (u_k k z)⁻¹ hca, smul_eq_mul, ← mul_neg,
            (hu_pde k y (hsub2r₁ (hsub_δ hy))).2]
          have huy : u_k k y = u_k k z * ((u_k k z)⁻¹ • u_k k) y := by simp [huz.ne']
          rw [huy, Real.mul_rpow huz.le (by linarith [(hdg.1 y hy).1]), ← mul_assoc,
            show (u_k k z)⁻¹ * u_k k z ^ lam = u_k k z ^ (lam - 1) by
              rw [← Real.rpow_neg_one (u_k k z), ← Real.rpow_add huz, neg_add_eq_sub]]
        obtain ⟨hB_w, hH_w⟩ := hBoot (Real.rpow_nonneg huz.le _)
          (Real.rpow_le_rpow huz.le huz_le (by linarith)) hw_cd hdg.1 hdg.2 hw_pde
        have hu_eq : u_k k = u_k k z • ((u_k k z)⁻¹ • u_k k) := by ext y; simp [huz.ne']
        have hcb_δ : closedBall z (δ₀ / 2) ⊆ ball z δ₀ := closedBall_subset_ball (half_lt_self hδ₀)
        refine ⟨fun j hj x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        · have hca_w := (hw_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_δ hx))).of_le
            (m := (j : ℕ∞ω)) (by exact_mod_cast hj)
          rw [hu_eq, iteratedFDeriv_const_smul_apply hca_w, norm_smul, Real.norm_of_nonneg huz.le]
          exact (mul_le_mul huz_le (hB_w j hj x hx) (norm_nonneg _) hM₀).trans (le_max_right _ _)
        · have hca_x := hw_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_δ hx))
          have hca_y := hw_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_δ hy))
          rw [hu_eq, iteratedFDeriv_const_smul_apply hca_x, iteratedFDeriv_const_smul_apply hca_y,
            dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg huz.le]
          calc u_k k z * ‖iteratedFDeriv ℝ S_top _ x - iteratedFDeriv ℝ S_top _ y‖
              ≤ M₀ * ((H_top : ℝ) * dist x y ^ (β : ℝ)) :=
                mul_le_mul huz_le (by rw [← dist_eq_norm]; exact hH_w.dist_le hx hy)
                  (norm_nonneg _) hM₀
            _ = ((M₀.toNNReal * H_top : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ) := by
                push_cast; rw [Real.coe_toNNReal _ hM₀]; ring
      refine ⟨fun j hj x hx ↦ (hloc x hx).1 j hj x (mem_closedBall_self (half_pos hδ₀).le), ?_⟩
      exact HolderOnWith.of_dist_lt_of_dist_le (K := M₀.toNNReal * H_top)
        (D := ⟨2 * B_M, by positivity⟩) (δ := ⟨δ₀ / 2, (half_pos hδ₀).le⟩)
        (by exact_mod_cast half_pos hδ₀)
        (fun x hx y hy hxy ↦ (hloc x hx).2.dist_le (mem_closedBall_self (half_pos hδ₀).le)
          (mem_closedBall.mpr (by rw [dist_comm]; exact hxy.le)))
        (fun x hx y hy ↦ by
          rw [dist_eq_norm]; change _ ≤ 2 * B_M
          exact (norm_sub_le _ _).trans (by
            linarith [(hloc x hx).1 S_top le_rfl x (mem_closedBall_self (half_pos hδ₀).le),
              (hloc y hy).1 S_top le_rfl y (mem_closedBall_self (half_pos hδ₀).le)]))
  obtain ⟨φ, v, hφ, hv_cd_top, hunif⟩ :=
    exists_subseq_tendsto_contDiff_of_jet_bounds n S_top hu_cd_top hball_bds
  refine ⟨φ, v, hφ, hv_cd_top.of_le (by exact_mod_cast hS_ge2),
      by simpa [S_top, hmax] using hv_cd_top, fun x ↦ ?_, fun R _ r hr ↦ ?_⟩
  · set M := ⌊‖x‖⌋₊
    have hx_mem : x ∈ closedBall (0 : E) ((M : ℝ) + 1) := by
      rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖x‖).le
    have hv_pt : Tendsto (fun m ↦ u_k (φ m) x) atTop (𝓝 (v x)) := by
      have h0 := (hunif M 0 (Nat.zero_le _)).tendsto_at hx_mem
      have h_eval :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) ℝ Fin.elim0).continuous.tendsto
          _).comp h0
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using h_eval
    obtain ⟨k₀, _, _, _, _, _, hk₀_prop⟩ := hball_bds M
    have hev_mem : ∀ᶠ m in atTop, x ∈ ball (0 : E) (r_k (φ m)) := by
      filter_upwards [tendsto_atTop.mp hφ.tendsto_atTop k₀] with m hm
      exact mem_ball.mpr (by linarith [mem_closedBall.mp hx_mem, (hk₀_prop (φ m) hm).1])
    refine ⟨ge_of_tendsto hv_pt (hev_mem.mono fun m hm ↦ (hu_pde (φ m) x hm).1), ?_⟩
    let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
    have hΔ_lim : Tendsto (fun m ↦ -Δ (u_k (φ m)) x) atTop (𝓝 (-Δ v x)) := by
      have h_eq : ∀ f : E → ℝ, -Δ f x = -(L (iteratedFDeriv ℝ 2 f x)) := fun f ↦ by
        rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
      simp_rw [h_eq]
      exact ((L.continuous.tendsto _).comp ((hunif M 2 hS_ge2).tendsto_at hx_mem)).neg
    have hpow_lim : Tendsto (fun m ↦ u_k (φ m) x ^ lam) atTop (𝓝 (v x ^ lam)) :=
      ((Real.continuous_rpow_const (zero_le_one.trans hlam.le)).continuousAt.tendsto).comp hv_pt
    exact tendsto_nhds_unique hΔ_lim
      (hpow_lim.congr' (hev_mem.mono fun m hm ↦ (hu_pde (φ m) x hm).2.symm))
  · have hsub : closedBall (0 : E) R ⊆ closedBall (0 : E) ((⌈R⌉₊ : ℝ) + 1) :=
      closedBall_subset_closedBall ((Nat.le_ceil R).trans (by linarith))
    exact (hunif ⌈R⌉₊ r (hr.trans (le_max_right 2 s))).mono hsub

end SchauderCompactness

end TauCeti.PDE

end
