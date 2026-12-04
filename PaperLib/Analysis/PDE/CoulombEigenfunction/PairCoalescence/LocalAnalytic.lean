/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.AnalyticDescent
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSBootstrap

import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.JointSobolev
import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Pair-Coalescence Analyticity and Real-Analytic Representation

This module completes the local Kustaanheimo–Stiefel real-analyticity and descent argument on
$\mathbb{R}^3 \times \mathbb{R}^d$:

1. **Joint $(z, y)$ Morrey–Nirenberg regularity (`analyticAt_ksLift_g0`)**: starting from the smooth
   $S^1$-invariant KS-lifted tangential family `g l` of `exists_ksLift_smooth_family`, a weighted
   inductive $L^2$ estimate on nested $(z, y)$-cylinders `boxSet y₀ (2 * r_z - a * ρ) r_y` turns
   the tangential Gevrey-1 bounds and the regularized $z$-Laplacian PDE into joint $(z, y)$ Gevrey-1
   bounds and hence `AnalyticAt ℝ (g []) (pair4d 0 y₀)`.
2. **$S^1$-invariant descent and local representation
   (`exists_local_pairRepresentation_euc3d_real`)**:
   applying `exists_analyticAt_ksMap_descent` and transferring almost-everywhere equality back down
   through `ksLift` via `lintegral_comp_ksLift` yields real-analytic functions `ξ, η` near
   `(0, y₀) ∈ ℝ³ × ℝᵈ` such that `u =ᵐ ξ + ‖proj3 ·‖ * η`.

## Main declarations

* `exists_local_pairRepresentation_euc3d_real`: local real-analytic representation
  `W1p.value u =ᵐ ξ + ‖proj3 ·‖ * η` near `pair3d 0 y₀` for weak $H^1$ solutions of
  `-\Delta u + (c / ‖proj3 x‖ + W(x)) u = 0`.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

section LocalAnalytic

private lemma ksLift_h2_box_step {d : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ r_z r_y R_a R_k ρ C_h2 : ℝ}
    (hRa_pos : 0 < R_a) (hRa_le : R_a ≤ 2 * r_z) (hRk_le : R_k ≤ 2 * r_z)
    (hρ : 0 < ρ) (hRk_eq : R_a + 2 * ρ = R_k) (hCh2 : 0 ≤ C_h2)
    {U_box : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU_box : IsOpen U_box)
    (hbox_pt_in : ∀ {R : ℝ}, R ≤ 2 * r_z →
      ∀ {q : EuclideanSpace ℝ (Fin (4 + d))}, ‖proj4 q‖ ≤ R → dist (projY4 q) y₀ ≤ r_y →
        q ∈ U_box)
    (hbox_sub_U : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U_box)
    (hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball (pair4d 0 y₀) (δ / 2))
    (hU_sub_delta : U_box ⊆ ball (pair4d 0 y₀) (δ / 2))
    (hH2 : ∀ (x₀ : EuclideanSpace ℝ (Fin 4)) {R ρ : ℝ}, 0 < R → 0 < ρ →
      ∀ {U : Set (EuclideanSpace ℝ (Fin 4))}, IsOpen U → closedBall x₀ (R + ρ) ⊆ U →
      ∀ {v : EuclideanSpace ℝ (Fin 4) → ℝ}, ContDiffOn ℝ ∞ v U →
      ∫ x in ball x₀ R, ∑ i : Fin 4, ∑ j : Fin 4,
        (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin 4) ℝ j)) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) ^ 2 ≤
      C_h2 * ((∫ x in ball x₀ (R + ρ), Δ v x ^ 2) +
        ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), v x ^ 2))
    {gβ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hgβ_ball : ContDiffOn ℝ ∞ gβ (ball (pair4d 0 y₀) (δ / 2)))
    (a₀ b₀ : Fin 4) (α' : List (Fin 4)) :
    lpNorm (zListDeriv gβ (a₀ :: b₀ :: α')) 2 (volume.restrict (boxSet y₀ R_a r_y)) ≤
      Real.sqrt C_h2 * (lpNorm (zListDeriv (fun q ↦
          Δ (fun z ↦ gβ (pair4d z (projY4 q))) (proj4 q)) α') 2
          (volume.restrict (boxSet y₀ R_k r_y)) +
        (2 * ρ)⁻¹ ^ 2 * lpNorm (zListDeriv gβ α') 2
          (volume.restrict (boxSet y₀ R_k r_y))) := by
  let p₀ : EuclideanSpace ℝ (Fin (4 + d)) := pair4d 0 y₀
  let f1 : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ (zListDeriv gβ (a₀ :: b₀ :: α') p) ^ 2
  let fΔ := fun q ↦ Δ (fun z ↦ gβ (pair4d z (projY4 q))) (proj4 q)
  let f2 : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ (zListDeriv fΔ α' p) ^ 2
  let f3 : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ (zListDeriv gβ α' p) ^ 2
  have hgβ_cd : ContDiffOn ℝ ∞ gβ U_box := hgβ_ball.mono hU_sub_delta
  have hfΔ_cd : ContDiffOn ℝ ∞ fΔ U_box := laplacian_pair4d_contDiffOn hU_box hgβ_cd
  have hmem1 : MemLp (zListDeriv gβ (a₀ :: b₀ :: α')) 2 (volume.restrict (boxSet y₀ R_a r_y)) :=
    memLp_two_boxSet y₀ (hbox_sub_U hRa_le) (hbox_ball hRa_le)
      (zListDeriv_contDiffOn hU_box hgβ_cd (a₀ :: b₀ :: α')).continuousOn
  have hmem2 : MemLp (zListDeriv fΔ α') 2 (volume.restrict (boxSet y₀ R_k r_y)) :=
    memLp_two_boxSet y₀ (hbox_sub_U hRk_le) (hbox_ball hRk_le)
      (zListDeriv_contDiffOn hU_box hfΔ_cd α').continuousOn
  have hmem3 : MemLp (zListDeriv gβ α') 2 (volume.restrict (boxSet y₀ R_k r_y)) :=
    memLp_two_boxSet y₀ (hbox_sub_U hRk_le) (hbox_ball hRk_le)
      (zListDeriv_contDiffOn hU_box hgβ_cd α').continuousOn
  have h1_int : IntegrableOn f1 (boxSet y₀ R_a r_y) volume := hmem1.integrable_sq
  have h2_int : IntegrableOn f2 (boxSet y₀ R_k r_y) volume := hmem2.integrable_sq
  have h3_int : IntegrableOn f3 (boxSet y₀ R_k r_y) volume := hmem3.integrable_sq
  have hprod_int : ∀ {R : ℝ} {F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}, R ≤ 2 * r_z →
      ContinuousOn F U_box →
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) R, F (pair4d z y))
        (ball y₀ r_y) volume := fun {R} {F} hR hF ↦ by
    let e : EuclideanSpace ℝ (Fin (4 + d)) ≃ᵐ
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) :=
      (split4dEquiv d).toHomeomorph.toMeasurableEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume :=
      (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin d))).comp (split4dEquiv d).measurePreserving
    have hpre : boxSet y₀ R r_y =
        e ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y) := by
      ext p; rw [mem_preimage, mem_prod, mem_ball, mem_ball, dist_zero_right]; rfl
    have hpre_symm : e.symm ⁻¹' boxSet y₀ R r_y =
        ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y := by
      rw [hpre, Set.preimage_preimage]; ext q; simp
    have hsymm : ∀ q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d),
        e.symm q = pair4d q.1 q.2 := fun ⟨_, _⟩ ↦ rfl
    have hF_box : IntegrableOn F (boxSet y₀ R r_y) volume := by
      have hcp : IsCompact (closure (boxSet y₀ R r_y)) :=
        (isCompact_closedBall p₀ (δ / 2)).of_isClosed_subset isClosed_closure
          (closure_minimal ((hbox_ball hR).trans ball_subset_closedBall)
            isClosed_closedBall)
      exact ((hF.mono (hbox_sub_U hR)).integrableOn_compact hcp).mono_set subset_closure
    have hF_on : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
        F (e.symm q)) (ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y)
        (volume.prod volume) := by
      rw [← hpre_symm]
      exact (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF_box
    have hF_prod :
        Integrable (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
          F (pair4d q.1 q.2))
        ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) R)).prod
          (volume.restrict (ball y₀ r_y))) := by
      have hF_prod0 : Integrable (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
          F (e.symm q))
          ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) R)).prod
            (volume.restrict (ball y₀ r_y))) := by
        rwa [Measure.prod_restrict]
      simpa only [hsymm] using hF_prod0
    exact Integrable.integral_prod_right hF_prod
  have hI1_y := hprod_int hRa_le
    (show ContinuousOn f1 U_box from
      (zListDeriv_contDiffOn hU_box hgβ_cd (a₀ :: b₀ :: α')).continuousOn.pow 2)
  have hI2_y := hprod_int hRk_le
    (show ContinuousOn f2 U_box from
      (zListDeriv_contDiffOn hU_box hfΔ_cd α').continuousOn.pow 2)
  have hI3_y := hprod_int hRk_le
    (show ContinuousOn f3 U_box from
      (zListDeriv_contDiffOn hU_box hgβ_cd α').continuousOn.pow 2)
  have hH2_box : ∫ p in boxSet y₀ R_a r_y, f1 p ≤
      C_h2 * ((∫ p in boxSet y₀ R_k r_y, f2 p) +
        (2 * ρ)⁻¹ ^ 4 * ∫ p in boxSet y₀ R_k r_y, f3 p) := by
    rw [setIntegral_boxSet_eq_prod y₀ R_a r_y h1_int,
      setIntegral_boxSet_eq_prod y₀ R_k r_y h2_int,
      setIntegral_boxSet_eq_prod y₀ R_k r_y h3_int, ← integral_const_mul,
      ← integral_add hI2_y (hI3_y.const_mul _), ← integral_const_mul]
    refine setIntegral_mono_on hI1_y ((hI2_y.add (hI3_y.const_mul _)).const_mul C_h2)
      measurableSet_ball fun y hy ↦ ?_
    let V_y : Set (EuclideanSpace ℝ (Fin 4)) := {z | pair4d z y ∈ U_box}
    have hVy_open : IsOpen V_y :=
      hU_box.preimage ((pair4dCLM d).continuous.comp (continuous_id.prodMk continuous_const))
    have hVy_sub : closedBall (0 : EuclideanSpace ℝ (Fin 4)) (R_a + 2 * ρ) ⊆ V_y :=
      fun z hz ↦ by
        rw [mem_closedBall, dist_zero_right] at hz
        exact hbox_pt_in hRk_le (by simpa [hRk_eq] using hz) (by simpa using hy.le)
    have hv_cd : ContDiffOn ℝ ∞ (fun z ↦ zListDeriv gβ α' (pair4d z y)) V_y :=
      (zListDeriv_contDiffOn hU_box hgβ_cd α').comp
        ((pair4dCLM d).contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun _ hz ↦ hz
    have hH2_y := hH2 0 hRa_pos (by positivity) hVy_open hVy_sub hv_cd
    have hsingle : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) R_a, f1 (pair4d z y) ≤
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) R_a,
          ∑ i : Fin 4, ∑ j : Fin 4,
            (fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) w
              (EuclideanSpace.basisFun (Fin 4) ℝ j)) z
              (EuclideanSpace.basisFun (Fin 4) ℝ i)) ^ 2 := by
      have hpt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R_a,
          f1 (pair4d z y) ≤ ∑ i : Fin 4, ∑ j : Fin 4,
            (fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) w
              (EuclideanSpace.basisFun (Fin 4) ℝ j)) z
              (EuclideanSpace.basisFun (Fin 4) ℝ i)) ^ 2 := fun z hz ↦ by
        have hzV : pair4d z y ∈ U_box :=
          hVy_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
        have hrew := zListDeriv_cons_cons_pair4d hU_box hgβ_cd a₀ b₀ α' hzV
        dsimp only [f1]
        rw [hrew]
        exact (Finset.single_le_sum (f := fun j : Fin 4 ↦
          (fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) w
            (EuclideanSpace.basisFun (Fin 4) ℝ j)) z
            (EuclideanSpace.basisFun (Fin 4) ℝ a₀)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₀)).trans
          (Finset.single_le_sum (f := fun i : Fin 4 ↦ ∑ j : Fin 4,
            (fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) w
              (EuclideanSpace.basisFun (Fin 4) ℝ j)) z
              (EuclideanSpace.basisFun (Fin 4) ℝ i)) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a₀))
      have hInt_lhs : IntegrableOn (fun z ↦ f1 (pair4d z y))
          (ball (0 : EuclideanSpace ℝ (Fin 4)) R_a) volume :=
        ((zListDeriv_contDiffOn hU_box hgβ_cd (a₀ :: b₀ :: α')).continuousOn.pow 2 |>.comp
          ((pair4dCLM d).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun _ hz ↦ hVy_sub (closedBall_subset_closedBall (by linarith)
            hz))).integrableOn_compact (isCompact_closedBall 0 R_a) |>.mono_set
          ball_subset_closedBall
      have hInt_rhs : IntegrableOn (fun z ↦ ∑ i : Fin 4, ∑ j : Fin 4,
            (fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) w
              (EuclideanSpace.basisFun (Fin 4) ℝ j)) z
              (EuclideanSpace.basisFun (Fin 4) ℝ i)) ^ 2)
          (ball (0 : EuclideanSpace ℝ (Fin 4)) R_a) volume :=
        ((continuousOn_finsetSum Finset.univ fun i _ ↦
          continuousOn_finsetSum Finset.univ fun j _ ↦ by
            have hv1 : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ
                (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) w
                (EuclideanSpace.basisFun (Fin 4) ℝ j)) V_y :=
              (hv_cd.fderiv_of_isOpen hVy_open (m := ∞) (by simp)).clm_apply contDiffOn_const
            exact ((hv1.continuousOn_fderiv_of_isOpen hVy_open (by norm_num)).clm_apply
              continuousOn_const).pow 2).mono
          ((closedBall_subset_closedBall (by linarith)).trans hVy_sub)).integrableOn_compact
          (isCompact_closedBall 0 R_a) |>.mono_set ball_subset_closedBall
      exact setIntegral_mono_on hInt_lhs hInt_rhs measurableSet_ball hpt
    have hΔ_eq : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) (R_a + 2 * ρ),
          (Δ (fun z' ↦ zListDeriv gβ α' (pair4d z' y)) z) ^ 2 =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) R_k, f2 (pair4d z y) := by
      rw [hRk_eq]
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      have hzV : pair4d z y ∈ U_box := hVy_sub (ball_subset_closedBall (hRk_eq.symm ▸ hz))
      dsimp only [f2, fΔ]
      rw [laplacian_zListDeriv_pair4d hU_box hgβ_cd α' hzV]
    change _ ≤ C_h2 * ((∫ z in ball 0 R_k, f2 (pair4d z y)) +
      (2 * ρ)⁻¹ ^ 4 * ∫ z in ball 0 R_k, f3 (pair4d z y))
    rw [← hΔ_eq, ← hRk_eq]
    exact hsingle.trans hH2_y
  rw [lpNorm_two_boxSet_eq_sqrt y₀ hmem1, lpNorm_two_boxSet_eq_sqrt y₀ hmem2,
    lpNorm_two_boxSet_eq_sqrt y₀ hmem3]
  have hsq_rhs : (∫ p in boxSet y₀ R_k r_y, f2 p) +
      (2 * ρ)⁻¹ ^ 4 * ∫ p in boxSet y₀ R_k r_y, f3 p ≤
      (Real.sqrt (∫ p in boxSet y₀ R_k r_y, f2 p) +
        (2 * ρ)⁻¹ ^ 2 * Real.sqrt (∫ p in boxSet y₀ R_k r_y, f3 p)) ^ 2 := by
    have hI2_nn : 0 ≤ ∫ p in boxSet y₀ R_k r_y, f2 p :=
      setIntegral_nonneg (isOpen_boxSet y₀ R_k r_y).measurableSet fun _ _ ↦ sq_nonneg _
    have hI3_nn : 0 ≤ ∫ p in boxSet y₀ R_k r_y, f3 p :=
      setIntegral_nonneg (isOpen_boxSet y₀ R_k r_y).measurableSet fun _ _ ↦ sq_nonneg _
    rw [add_sq, Real.sq_sqrt hI2_nn, mul_pow, Real.sq_sqrt hI3_nn,
      show ((2 * ρ)⁻¹ ^ 2) ^ 2 = (2 * ρ)⁻¹ ^ 4 by ring]
    have hcross : 0 ≤ 2 * Real.sqrt (∫ p in boxSet y₀ R_k r_y, f2 p) *
        ((2 * ρ)⁻¹ ^ 2 * Real.sqrt (∫ p in boxSet y₀ R_k r_y, f3 p)) := by positivity
    linarith
  calc Real.sqrt (∫ p in boxSet y₀ R_a r_y, f1 p)
      ≤ Real.sqrt (C_h2 * ((∫ p in boxSet y₀ R_k r_y, f2 p) +
          (2 * ρ)⁻¹ ^ 4 * ∫ p in boxSet y₀ R_k r_y, f3 p)) :=
        Real.sqrt_le_sqrt hH2_box
    _ ≤ Real.sqrt (C_h2 * (Real.sqrt (∫ p in boxSet y₀ R_k r_y, f2 p) +
          (2 * ρ)⁻¹ ^ 2 * Real.sqrt (∫ p in boxSet y₀ R_k r_y, f3 p)) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_rhs hCh2)
    _ = Real.sqrt C_h2 * (Real.sqrt (∫ p in boxSet y₀ R_k r_y, f2 p) +
          (2 * ρ)⁻¹ ^ 2 * Real.sqrt (∫ p in boxSet y₀ R_k r_y, f3 p)) := by
        rw [Real.sqrt_mul hCh2, Real.sqrt_sq (by positivity)]

private lemma ksLift_term1_bnd {d : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ r_z r_y ρ : ℝ} (hρ : 0 < ρ)
    {U_box : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU_box : IsOpen U_box)
    (hbox_sub_U : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U_box)
    (hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball (pair4d 0 y₀) (δ / 2))
    (hU_sub_delta : U_box ⊆ ball (pair4d 0 y₀) (δ / 2))
    {Φ₁ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hΦ₁_cd : ContDiffOn ℝ ∞ Φ₁ U_box)
    {C_1 B_1 M₀ K_y K_z : ℝ} (hC1 : 0 ≤ C_1) (hB1 : 0 ≤ B_1) (hM₀ : 0 ≤ M₀)
    (hKy : 0 ≤ K_y) (hKz_ge4B1 : 4 * B_1 ≤ K_z)
    {k N : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N)
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball (pair4d 0 y₀) (δ / 2)))
    (hΦ1_bnd : ∀ γ : List (Fin 4), ∀ q ∈ boxSet y₀ (2 * r_z - (k : ℝ) * ρ) r_y,
      |zListDeriv Φ₁ γ q| ≤ C_1 * B_1 ^ (γ.length + 0) * ((γ.length + 0).factorial : ℝ))
    {β : List (Fin d)} {α' : List (Fin 4)} (hα' : α'.length = k)
    (h_ih : ∀ {γ : List (Fin 4)} {δl : List (Fin d)},
      γ.length ≤ k → γ.length + δl.length ≤ N →
      lpNorm (zListDeriv (g δl) γ) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (γ.length : ℝ) * ρ) r_y)) ≤
        M₀ * (K_z * (N : ℝ)) ^ γ.length * (K_y * (N : ℝ)) ^ δl.length)
    (hsum_k : k + β.length + 2 ≤ N) :
    lpNorm (zListDeriv (fun q ↦ Φ₁ q * ∑ m : Fin d, g (m :: m :: β) q) α') 2
        (volume.restrict (boxSet y₀ (2 * r_z - (k : ℝ) * ρ) r_y)) ≤
      (d : ℝ) * (2 * C_1) * K_y ^ 2 * M₀ * (K_y * (N : ℝ)) ^ β.length *
        (K_z * (N : ℝ)) ^ k * (N : ℝ) ^ 2 := by
  let Gsum : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun q ↦ ∑ m : Fin d, g (m :: m :: β) q
  have hGsum_cd : ContDiffOn ℝ ∞ Gsum U_box :=
    ContDiffOn.sum fun m _ ↦ (hg_cd (m :: m :: β)).mono hU_sub_delta
  have hGsum_bnd : ∀ γ : List (Fin 4), γ.length ≤ k →
      lpNorm (zListDeriv Gsum γ) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (γ.length : ℝ) * ρ) r_y)) ≤
        ((d : ℝ) * M₀ * (K_y * (N : ℝ)) ^ (β.length + 2)) * (K_z * (N : ℝ)) ^ γ.length := by
    intro γ hγ
    let Rγ : ℝ := 2 * r_z - (γ.length : ℝ) * ρ
    have hRγ_le : Rγ ≤ 2 * r_z := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hρ.le)
    have hcongr : lpNorm (zListDeriv Gsum γ) 2 (volume.restrict (boxSet y₀ Rγ r_y)) =
        lpNorm (fun q ↦ ∑ m : Fin d, zListDeriv (g (m :: m :: β)) γ q) 2
          (volume.restrict (boxSet y₀ Rγ r_y)) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [ae_restrict_mem (isOpen_boxSet y₀ Rγ r_y).measurableSet] with q hq
      exact listDeriv_finset_sum hU_box Finset.univ (fun m ↦ g (m :: m :: β))
        (fun m _ ↦ (hg_cd (m :: m :: β)).mono hU_sub_delta) (γ.map (Fin.castAdd d))
        (hbox_sub_U hRγ_le (subset_closure hq))
    rw [hcongr]
    have hsum := lpNorm_sum_le (s := (Finset.univ : Finset (Fin d)))
      (f := fun m ↦ zListDeriv (g (m :: m :: β)) γ) (p := 2)
      (μ := volume.restrict (boxSet y₀ Rγ r_y))
      (fun m _ ↦ memLp_two_boxSet y₀ (hbox_sub_U hRγ_le) (hbox_ball hRγ_le)
        ((zListDeriv_contDiffOn isOpen_ball (hg_cd (m :: m :: β)) γ).continuousOn.mono
          hU_sub_delta))
      (by norm_num)
    have hsum' : lpNorm (fun q ↦ ∑ m : Fin d, zListDeriv (g (m :: m :: β)) γ q) 2
          (volume.restrict (boxSet y₀ Rγ r_y)) ≤
        ∑ m : Fin d, lpNorm (zListDeriv (g (m :: m :: β)) γ) 2
          (volume.restrict (boxSet y₀ Rγ r_y)) := by
      have heq : (fun q ↦ ∑ m : Fin d, zListDeriv (g (m :: m :: β)) γ q) =
          ∑ m : Fin d, zListDeriv (g (m :: m :: β)) γ := by ext q; simp
      rwa [heq]
    refine hsum'.trans ?_
    have hle : ∑ _m : Fin d,
          M₀ * (K_z * (N : ℝ)) ^ γ.length * (K_y * (N : ℝ)) ^ (β.length + 2) =
        (d : ℝ) * M₀ * (K_y * (N : ℝ)) ^ (β.length + 2) * (K_z * (N : ℝ)) ^ γ.length := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [← hle]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simpa only [List.length_cons] using
      h_ih (γ := γ) (δl := m :: m :: β) hγ (by simp only [List.length_cons]; omega)
  have h := lpNorm_zListDeriv_mul_boxSet hρ hU_box (fun hR ↦ hbox_sub_U hR)
    (fun hR ↦ hbox_ball hR) hΦ₁_cd hGsum_cd
    (A_G := (d : ℝ) * M₀ * (K_y * (N : ℝ)) ^ (β.length + 2)) (K_z := K_z)
    (s₀ := 0) (k := k) (N := N) hC1 hB1 (by positivity) hKz_ge4B1 hN hkN hΦ1_bnd
    hGsum_bnd hα'
  refine h.trans_eq ?_
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, pow_add, mul_pow]
  ring

private lemma ksLift_term2_bnd {d : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ r_z r_y ρ : ℝ} (hρ : 0 < ρ)
    {U_box : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU_box : IsOpen U_box)
    (hbox_sub_U : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U_box)
    (hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball (pair4d 0 y₀) (δ / 2))
    (hU_sub_delta : U_box ⊆ ball (pair4d 0 y₀) (δ / 2))
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {r_W3 : ℝ}
    (hW_cd3 : ContDiffOn ℝ ∞ W (ball (pair3d 0 y₀) r_W3))
    (hU_sub_W3 : U_box ⊆ ksLift ⁻¹' ball (pair3d 0 y₀) r_W3)
    {W_ks Φ₁ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hW_ks_eq : ∀ q, W_ks q = W (ksLift q))
    (hW_ks_cd : ContDiffOn ℝ ∞ W_ks U_box) (hΦ₁_cd : ContDiffOn ℝ ∞ Φ₁ U_box)
    (htW_cd : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (fun q ↦ tangDeriv W s (ksLift q)) U_box)
    {C_W B_W C_1 B_1 M₀ K_y K_z : ℝ} (hCW : 0 ≤ C_W) (hBW : 0 ≤ B_W)
    (hC1 : 0 ≤ C_1) (hB1 : 0 ≤ B_1) (hM₀ : 0 ≤ M₀) (hKy : 0 ≤ K_y)
    (hKy_ge4BW : 4 * B_W ≤ K_y) (hKz_ge4BW : 4 * B_W ≤ K_z) (hKz_ge4B1 : 4 * B_1 ≤ K_z)
    (hW_bnd_U : ∀ k : ℕ, ∀ q ∈ U_box,
      ‖iteratedFDeriv ℝ k W_ks q‖ ≤ C_W * B_W ^ k * (k.factorial : ℝ))
    {k N : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N)
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball (pair4d 0 y₀) (δ / 2)))
    (hΦ1_bnd : ∀ γ : List (Fin 4), ∀ q ∈ boxSet y₀ (2 * r_z - (k : ℝ) * ρ) r_y,
      |zListDeriv Φ₁ γ q| ≤ C_1 * B_1 ^ (γ.length + 0) * ((γ.length + 0).factorial : ℝ))
    {β : List (Fin d)} {α' : List (Fin 4)} (hα' : α'.length = k)
    (h_ih : ∀ {γ : List (Fin 4)} {δl : List (Fin d)},
      γ.length ≤ k → γ.length + δl.length ≤ N →
      lpNorm (zListDeriv (g δl) γ) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (γ.length : ℝ) * ρ) r_y)) ≤
        M₀ * (K_z * (N : ℝ)) ^ γ.length * (K_y * (N : ℝ)) ^ δl.length)
    (hsum_k : k + β.length ≤ N) :
    lpNorm (zListDeriv (fun q ↦ Φ₁ q * ((tangProperSplits β).map fun s ↦
        tangDeriv W s.1 (ksLift q) * g s.2 q).sum) α') 2
        (volume.restrict (boxSet y₀ (2 * r_z - (k : ℝ) * ρ) r_y)) ≤
      4 * C_1 * C_W * M₀ * (K_y * (N : ℝ)) ^ β.length * (K_z * (N : ℝ)) ^ k := by
  let b : ℕ := β.length
  have hbN : b ≤ N := by dsimp only [b]; omega
  let Htang : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun q ↦
    ((tangProperSplits β).map fun s ↦ tangDeriv W s.1 (ksLift q) * g s.2 q).sum
  have hHtang_cd : ContDiffOn ℝ ∞ Htang U_box :=
    contDiffOn_list_sum (tangProperSplits β) fun s _ ↦
      (htW_cd s.1).mul ((hg_cd s.2).mono hU_sub_delta)
  have hHtang_bnd : ∀ γ : List (Fin 4), γ.length ≤ k →
      lpNorm (zListDeriv Htang γ) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (γ.length : ℝ) * ρ) r_y)) ≤
        (2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b) * (K_z * (N : ℝ)) ^ γ.length := by
    intro γ hγ
    let Rγ : ℝ := 2 * r_z - (γ.length : ℝ) * ρ
    have hRγ_le : Rγ ≤ 2 * r_z := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hρ.le)
    have hcongr : lpNorm (zListDeriv Htang γ) 2 (volume.restrict (boxSet y₀ Rγ r_y)) =
        lpNorm (fun q ↦ ((tangProperSplits β).map fun s ↦
          zListDeriv (fun p ↦ tangDeriv W s.1 (ksLift p) * g s.2 p) γ q).sum) 2
          (volume.restrict (boxSet y₀ Rγ r_y)) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [ae_restrict_mem (isOpen_boxSet y₀ Rγ r_y).measurableSet] with q hq
      have heq := listDeriv_sum_list hU_box (tangProperSplits β)
        (fun s p ↦ tangDeriv W s.1 (ksLift p) * g s.2 p)
        (fun s _ ↦ (htW_cd s.1).mul ((hg_cd s.2).mono hU_sub_delta))
        (γ.map (Fin.castAdd d)) (hbox_sub_U hRγ_le (subset_closure hq))
      simp only [zListDeriv_def]
      simpa only [Htang] using heq
    rw [hcongr]
    have hsum := lpNorm_list_sum_boxSet_le y₀ Rγ r_y
      ((tangProperSplits β).map fun s q ↦
        zListDeriv (fun p ↦ tangDeriv W s.1 (ksLift p) * g s.2 p) γ q)
      (fun f hf ↦ by
        simp only [List.mem_map] at hf
        rcases hf with ⟨s, _, rfl⟩
        exact memLp_two_boxSet y₀ (hbox_sub_U hRγ_le) (hbox_ball hRγ_le)
          ((zListDeriv_contDiffOn hU_box ((htW_cd s.1).mul
            ((hg_cd s.2).mono hU_sub_delta)) γ).continuousOn))
    simp_rw [List.map_map, Function.comp_def] at hsum
    refine hsum.trans ?_
    have hsterm : ∀ s ∈ tangProperSplits β,
        lpNorm (zListDeriv (fun p ↦ tangDeriv W s.1 (ksLift p) * g s.2 p) γ) 2
            (volume.restrict (boxSet y₀ Rγ r_y)) ≤
          2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ γ.length *
            (1 / 2 : ℝ) ^ s.1.length * ((b.choose s.1.length : ℝ))⁻¹ := by
      intro s hs
      have hlen := tangProperSplits_length_add β s hs
      have hs_eq : EqOn (fun p ↦ tangDeriv W s.1 (ksLift p))
          (listDeriv W_ks (s.1.map (Fin.natAdd 4))) U_box := fun q hq ↦ by
        have h1 := tangDeriv_ksLift_eq_listDeriv isOpen_ball hW_cd3 s.1 (hU_sub_W3 hq)
        have h2 : (fun p ↦ W (ksLift p)) = W_ks := funext fun p ↦ (hW_ks_eq p).symm
        simpa only [h2] using h1
      have hFtW_bnd : ∀ δz : List (Fin 4), ∀ q ∈ boxSet y₀ Rγ r_y,
          |zListDeriv (fun p ↦ tangDeriv W s.1 (ksLift p)) δz q| ≤
            C_W * B_W ^ (δz.length + s.1.length) *
              ((δz.length + s.1.length).factorial : ℝ) := fun δz q hq ↦ by
        have hqU : q ∈ U_box := hbox_sub_U hRγ_le (subset_closure hq)
        have heq1 : zListDeriv (fun p ↦ tangDeriv W s.1 (ksLift p)) δz q =
            listDeriv W_ks (δz.map (Fin.castAdd d) ++ s.1.map (Fin.natAdd 4)) q := by
          have h1 := listDeriv_congr_open hU_box hs_eq (δz.map (Fin.castAdd d)) hqU
          rw [zListDeriv_def]
          simpa [listDeriv_append] using h1
        rw [heq1]
        have h1 := norm_listDeriv_le hU_box hW_ks_cd
          (δz.map (Fin.castAdd d) ++ s.1.map (Fin.natAdd 4)) hqU
        rw [List.length_append, List.length_map, List.length_map] at h1
        exact h1.trans (hW_bnd_U (δz.length + s.1.length) q hqU)
      have hKz : 0 ≤ K_z := by linarith
      have h_prod := lpNorm_zListDeriv_mul_boxSet (k := γ.length) (N := N) hρ hU_box
        (fun hR ↦ hbox_sub_U hR) (fun hR ↦ hbox_ball hR)
        (htW_cd s.1) ((hg_cd s.2).mono hU_sub_delta)
        (A_G := M₀ * (K_y * (N : ℝ)) ^ s.2.length) (K_z := K_z)
        (s₀ := s.1.length) hCW hBW (by positivity)
        hKz_ge4BW hN (hγ.trans hkN) hFtW_bnd
        (fun η hη ↦ (h_ih (γ := η) (δl := s.2) (hη.trans hγ) (by
          have := hlen.2; dsimp only [b] at *; omega)).trans_eq (by ring)) rfl
      have hch_pos : (0 : ℝ) < (b.choose s.1.length : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : s.1.length ≤ b)
      have hch_fac : (b.choose s.1.length : ℝ) * (s.1.length.factorial : ℝ) ≤
          (N : ℝ) ^ s.1.length := by
        have hdesc : b.choose s.1.length * s.1.length.factorial =
            b.descFactorial s.1.length := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        have hpow : b.choose s.1.length * s.1.length.factorial ≤ N ^ s.1.length :=
          hdesc ▸ (Nat.descFactorial_le_pow b s.1.length).trans
            (Nat.pow_le_pow_left hbN s.1.length)
        exact_mod_cast hpow
      have h12 :
          (2 * B_W) ^ s.1.length ≤ (1 / 2 : ℝ) ^ s.1.length * K_y ^ s.1.length := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [hKy_ge4BW]) s.1.length
      have hpow_b : (N : ℝ) ^ s.1.length * (K_y * (N : ℝ)) ^ s.2.length *
            K_y ^ s.1.length = (K_y * (N : ℝ)) ^ b := by
        have hb_eq : s.1.length + s.2.length = b := hlen.2
        rw [← hb_eq, mul_pow, mul_pow, pow_add, pow_add]
        ring
      refine h_prod.trans ?_
      rw [le_mul_inv_iff₀ hch_pos]
      calc (2 * C_W * (2 * B_W) ^ s.1.length * (s.1.length.factorial : ℝ) *
              (M₀ * (K_y * (N : ℝ)) ^ s.2.length) * (K_z * (N : ℝ)) ^ γ.length) *
              (b.choose s.1.length : ℝ)
          = 2 * C_W * M₀ * (K_z * (N : ℝ)) ^ γ.length *
              (((b.choose s.1.length : ℝ) * (s.1.length.factorial : ℝ)) *
                (2 * B_W) ^ s.1.length * (K_y * (N : ℝ)) ^ s.2.length) := by ring
        _ ≤ 2 * C_W * M₀ * (K_z * (N : ℝ)) ^ γ.length *
              ((N : ℝ) ^ s.1.length * ((1 / 2 : ℝ) ^ s.1.length * K_y ^ s.1.length) *
                (K_y * (N : ℝ)) ^ s.2.length) := by
              have hnn : 0 ≤ 2 * C_W * M₀ * (K_z * (N : ℝ)) ^ γ.length := by positivity
              gcongr
        _ = 2 * C_W * M₀ * (K_z * (N : ℝ)) ^ γ.length *
              ((N : ℝ) ^ s.1.length * (K_y * (N : ℝ)) ^ s.2.length * K_y ^ s.1.length) *
              (1 / 2 : ℝ) ^ s.1.length := by ring
        _ = 2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ γ.length *
              (1 / 2 : ℝ) ^ s.1.length := by rw [hpow_b]; ring
    have hsum_map : ((tangProperSplits β).map fun s ↦
          lpNorm (zListDeriv (fun p ↦ tangDeriv W s.1 (ksLift p) * g s.2 p) γ) 2
            (volume.restrict (boxSet y₀ Rγ r_y))).sum ≤
        ((tangProperSplits β).map fun s ↦ 2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b *
          (K_z * (N : ℝ)) ^ γ.length *
            (if 1 ≤ s.1.length then (1 / 2 : ℝ) ^ s.1.length else 0) *
            ((b.choose s.1.length : ℝ))⁻¹).sum := by
      refine List.sum_le_sum fun s hs ↦ ?_
      have hlen := tangProperSplits_length_add β s hs
      simpa [hlen.1] using hsterm s hs
    refine hsum_map.trans ?_
    let F_s : ℕ → ℕ → ℝ := fun i _ ↦ 2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b *
      (K_z * (N : ℝ)) ^ γ.length * (if 1 ≤ i then (1 / 2 : ℝ) ^ i else 0) *
      ((b.choose i : ℝ))⁻¹
    have hsum_F := sum_tangProperSplits_length F_s β
    have hF0 : F_s 0 β.length = 0 := by simp [F_s]
    rw [hF0, add_zero] at hsum_F
    change ((tangProperSplits β).map fun s ↦ F_s s.1.length s.2.length).sum ≤ _
    rw [hsum_F]
    have hterm_j : ∀ j ∈ Finset.range (b + 1),
        (b.choose j : ℝ) * F_s j (b - j) =
          2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ γ.length *
            (if 1 ≤ j then (1 / 2 : ℝ) ^ j else 0) := fun j hj ↦ by
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch_ne : (b.choose j : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hjb).ne'
      dsimp only [F_s]
      field_simp [hch_ne]
    rw [Finset.sum_congr rfl hterm_j, ← Finset.mul_sum]
    have hKz : 0 ≤ K_z := by linarith
    calc 2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ γ.length *
            ∑ j ∈ Finset.range (b + 1), (if 1 ≤ j then (1 / 2 : ℝ) ^ j else 0)
        ≤ 2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ γ.length * 1 := by
          exact mul_le_mul_of_nonneg_left (sum_half_pow_Ico_le b) (by positivity)
      _ = (2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b) * (K_z * (N : ℝ)) ^ γ.length := by ring
  have h := lpNorm_zListDeriv_mul_boxSet hρ hU_box (fun hR ↦ hbox_sub_U hR)
    (fun hR ↦ hbox_ball hR) hΦ₁_cd hHtang_cd
    (A_G := 2 * C_W * M₀ * (K_y * (N : ℝ)) ^ b) (K_z := K_z)
    (s₀ := 0) (k := k) (N := N) hC1 hB1 (by positivity) hKz_ge4B1 hN hkN hΦ1_bnd
    hHtang_bnd hα'
  refine h.trans_eq ?_
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
  ring

private lemma ksLift_weighted_lpNorm_le {d : ℕ} {c : ℝ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ r_z r_y : ℝ}
    (hr_z : 0 < r_z)
    {U_box : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU_box : IsOpen U_box)
    (hbox_pt_in : ∀ {R : ℝ}, R ≤ 2 * r_z →
      ∀ {q : EuclideanSpace ℝ (Fin (4 + d))}, ‖proj4 q‖ ≤ R → dist (projY4 q) y₀ ≤ r_y →
        q ∈ U_box)
    (hbox_sub_U : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U_box)
    (hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball (pair4d 0 y₀) (δ / 2))
    (hU_sub_delta : U_box ⊆ ball (pair4d 0 y₀) (δ / 2))
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {r_W3 : ℝ}
    (hW_cd3 : ContDiffOn ℝ ∞ W (ball (pair3d 0 y₀) r_W3))
    (hU_sub_W3 : U_box ⊆ ksLift ⁻¹' ball (pair3d 0 y₀) r_W3)
    {W_ks Φ₀ Φ₁ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hW_ks_eq : ∀ q, W_ks q = W (ksLift q))
    (hΦ₀_eq : ∀ q, Φ₀ q = 4 * c + 4 * ‖proj4 q‖ ^ 2 * W_ks q)
    (hΦ₁_eq : ∀ q, Φ₁ q = 4 * ‖proj4 q‖ ^ 2)
    (hW_ks_cd : ContDiffOn ℝ ∞ W_ks U_box)
    (hΦ₀_cd : ContDiffOn ℝ ∞ Φ₀ U_box) (hΦ₁_cd : ContDiffOn ℝ ∞ Φ₁ U_box)
    (htW_cd : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (fun q ↦ tangDeriv W s (ksLift q)) U_box)
    {C_W B_W C_0 B_0 C_1 B_1 : ℝ} (hCW : 0 ≤ C_W) (hBW : 0 ≤ B_W)
    (hC0 : 0 ≤ C_0) (hB0 : 0 ≤ B_0) (hC1 : 0 ≤ C_1) (hB1 : 0 ≤ B_1)
    (hW_bnd_U : ∀ k : ℕ, ∀ q ∈ U_box,
      ‖iteratedFDeriv ℝ k W_ks q‖ ≤ C_W * B_W ^ k * (k.factorial : ℝ))
    (h0_bnd_U : ∀ k : ℕ, ∀ q ∈ U_box, ‖iteratedFDeriv ℝ k Φ₀ q‖ ≤ C_0 * B_0 ^ k * (k.factorial : ℝ))
    (h1_bnd_U : ∀ k : ℕ, ∀ q ∈ U_box, ‖iteratedFDeriv ℝ k Φ₁ q‖ ≤ C_1 * B_1 ^ k * (k.factorial : ℝ))
    {C_h2 : ℝ} (hCh2 : 0 ≤ C_h2)
    (hH2 : ∀ (x₀ : EuclideanSpace ℝ (Fin 4)) {R ρ : ℝ}, 0 < R → 0 < ρ →
      ∀ {U : Set (EuclideanSpace ℝ (Fin 4))}, IsOpen U → closedBall x₀ (R + ρ) ⊆ U →
      ∀ {v : EuclideanSpace ℝ (Fin 4) → ℝ}, ContDiffOn ℝ ∞ v U →
      ∫ x in ball x₀ R, ∑ i : Fin 4, ∑ j : Fin 4,
        (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin 4) ℝ j)) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) ^ 2 ≤
      C_h2 * ((∫ x in ball x₀ (R + ρ), Δ v x ^ 2) +
        ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), v x ^ 2))
    {M_loc M₀ A K_y K_z : ℝ} (hM_loc : 0 ≤ M_loc) (hM_le : M_loc ≤ M₀) (hM₀_pos : 0 < M₀)
    (hA_nn : 0 ≤ A) (hKy_geA : A ≤ K_y) (hKy_ge1 : 1 ≤ K_y) (hKz_ge1 : 1 ≤ K_z)
    (hKy_ge4BW : 4 * B_W ≤ K_y)
    (hKz_ge4B0 : 4 * B_0 ≤ K_z) (hKz_ge4B1 : 4 * B_1 ≤ K_z) (hKz_ge4BW : 4 * B_W ≤ K_z)
    (hKz_sq : Real.sqrt C_h2 * (2 * C_0 + (d : ℝ) * (2 * C_1) * K_y ^ 2 +
      4 * C_1 * C_W + 1 / (4 * r_z ^ 2)) ≤ K_z ^ 2)
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball (pair4d 0 y₀) (δ / 2)))
    (hg_pde : ∀ l, ∀ p ∈ ball (pair4d 0 y₀) (δ / 2),
      -Δ (fun z ↦ g l (pair4d z (projY4 p))) (proj4 p) +
        (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * g l p =
      4 * ‖proj4 p‖ ^ 2 * (∑ m : Fin d, g (m :: m :: l) p -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * g s.2 p).sum))
    (hg_L2 : ∀ l, MemLp (g l) 2 (volume.restrict (ball (pair4d 0 y₀) (δ / 2))) ∧
      ∫ p in ball (pair4d 0 y₀) (δ / 2), (g l p) ^ 2 ≤
        (M_loc * A ^ l.length * (l.length.factorial : ℝ)) ^ 2)
    (hg_grad : ∀ l, MemLp (fun p ↦ proj4 (∇ (g l) p)) 2
        (volume.restrict (ball (pair4d 0 y₀) (δ / 2))) ∧
      ∫ p in ball (pair4d 0 y₀) (δ / 2), ‖proj4 (∇ (g l) p)‖ ^ 2 ≤
        (M_loc * A ^ l.length * (l.length.factorial : ℝ)) ^ 2)
    (N : ℕ) (hN : 1 ≤ N) :
    ∀ (a : ℕ), a ≤ N → ∀ (α : List (Fin 4)) (β : List (Fin d)),
      α.length = a → a + β.length ≤ N →
      lpNorm (zListDeriv (g β) α) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (a : ℝ) * (r_z / (N : ℝ))) r_y)) ≤
        M₀ * (K_z * (N : ℝ)) ^ a * (K_y * (N : ℝ)) ^ β.length := by
  let p₀ : EuclideanSpace ℝ (Fin (4 + d)) := pair4d 0 y₀
  let C_s : ℝ := Real.sqrt C_h2
  let C_req : ℝ := C_s * (2 * C_0 + (d : ℝ) * (2 * C_1) * K_y ^ 2 +
    4 * C_1 * C_W + 1 / (4 * r_z ^ 2))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let ρ : ℝ := r_z / (N : ℝ)
  have hρ : 0 < ρ := div_pos hr_z hN_pos
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      intro haN α β hα hsumN
      let b : ℕ := β.length
      have hbN : b ≤ N := by omega
      have hbfac : (b.factorial : ℝ) ≤ (N : ℝ) ^ b := by
        exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left hbN b)
      let R_a : ℝ := 2 * r_z - (a : ℝ) * ρ
      have hRa_le : R_a ≤ 2 * r_z := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hρ.le)
      have hRa_pos : 0 < R_a := by
        have ha_le' : (a : ℝ) * ρ ≤ r_z := by
          dsimp [ρ]; rw [mul_div_assoc', div_le_iff₀ hN_pos]
          nlinarith [(show (a : ℝ) ≤ (N : ℝ) by exact_mod_cast haN), hr_z]
        dsimp [R_a]; linarith
      have hbox_mem : ∀ {γ : List (Fin 4)} {δl : List (Fin d)} {R : ℝ}, R ≤ 2 * r_z →
          MemLp (zListDeriv (g δl) γ) 2 (volume.restrict (boxSet y₀ R r_y)) :=
        fun {γ} {δl} {R} hR ↦ memLp_two_boxSet y₀ (hbox_sub_U hR) (hbox_ball hR)
          ((zListDeriv_contDiffOn isOpen_ball (hg_cd δl) γ).continuousOn.mono hU_sub_delta)
      rcases a with _ | _ | k
      · obtain rfl : α = [] := List.eq_nil_of_length_eq_zero hα
        simp only [zListDeriv_nil, Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one]
        rw [lpNorm_two_boxSet_eq_sqrt y₀
          (by simpa only [zListDeriv_nil] using hbox_mem (γ := []) (δl := β) le_rfl)]
        have hsub_sq : ∫ p in boxSet y₀ (2 * r_z) r_y, (g β p) ^ 2 ≤
            ∫ p in ball p₀ (δ / 2), (g β p) ^ 2 :=
          setIntegral_mono_set (hg_L2 β).1.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (hbox_ball le_rfl))
        calc Real.sqrt (∫ p in boxSet y₀ (2 * r_z) r_y, (g β p) ^ 2)
            ≤ Real.sqrt (∫ p in ball p₀ (δ / 2), (g β p) ^ 2) := Real.sqrt_le_sqrt hsub_sq
          _ ≤ Real.sqrt ((M_loc * A ^ b * (b.factorial : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt (hg_L2 β).2
          _ = M_loc * A ^ b * (b.factorial : ℝ) := Real.sqrt_sq (by positivity)
          _ ≤ M₀ * K_y ^ b * (N : ℝ) ^ b := by gcongr
          _ = M₀ * (K_y * (N : ℝ)) ^ b := by rw [mul_pow]; ring
      · rcases List.length_eq_one_iff.mp hα with ⟨a₀, rfl⟩
        rw [lpNorm_two_boxSet_eq_sqrt y₀ (hbox_mem (γ := [a₀]) (δl := β) hRa_le)]
        have hpt : ∀ p ∈ boxSet y₀ R_a r_y, (zListDeriv (g β) [a₀] p) ^ 2 ≤
            ‖proj4 (∇ (g β) p)‖ ^ 2 := fun p _ ↦ by
          have heq : zListDeriv (g β) [a₀] p =
              ⟪proj4 (∇ (g β) p), EuclideanSpace.basisFun (Fin 4) ℝ a₀⟫_ℝ := by
            rw [zListDeriv_cons, zListDeriv_nil, ← inner_gradient_left,
              ← (split4dEquiv d).inner_map_map]
            change ⟪WithLp.toLp 2 (proj4 (∇ (g β) p), projY4 (∇ (g β) p)),
              WithLp.toLp 2 (proj4 (zBasis4 a₀), projY4 (zBasis4 a₀))⟫_ℝ = _
            simp [WithLp.prod_inner_apply]
          rw [heq, ← sq_abs]
          have hcs := abs_real_inner_le_norm (proj4 (∇ (g β) p))
            (EuclideanSpace.basisFun (Fin 4) ℝ a₀)
          rw [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one a₀, mul_one] at hcs
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        have hgrad_int : Integrable (fun p ↦ ‖proj4 (∇ (g β) p)‖ ^ 2)
            (volume.restrict (ball p₀ (δ / 2))) := (hg_grad β).1.norm.integrable_sq
        have hsub_sq : ∫ p in boxSet y₀ R_a r_y, (zListDeriv (g β) [a₀] p) ^ 2 ≤
            ∫ p in ball p₀ (δ / 2), ‖proj4 (∇ (g β) p)‖ ^ 2 :=
          (setIntegral_mono_on (hbox_mem (γ := [a₀]) (δl := β) hRa_le).integrable_sq
            (IntegrableOn.mono_set hgrad_int (hbox_ball hRa_le))
            (isOpen_boxSet y₀ R_a r_y).measurableSet hpt).trans
            (setIntegral_mono_set hgrad_int
              (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall (hbox_ball hRa_le)))
        calc Real.sqrt (∫ p in boxSet y₀ R_a r_y, (zListDeriv (g β) [a₀] p) ^ 2)
            ≤ Real.sqrt (∫ p in ball p₀ (δ / 2), ‖proj4 (∇ (g β) p)‖ ^ 2) :=
              Real.sqrt_le_sqrt hsub_sq
          _ ≤ Real.sqrt ((M_loc * A ^ b * (b.factorial : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt (hg_grad β).2
          _ = M_loc * A ^ b * (b.factorial : ℝ) := Real.sqrt_sq (by positivity)
          _ ≤ M₀ * (K_z * (N : ℝ)) ^ 1 * (K_y * (N : ℝ)) ^ b := by
              have h1 : (1 : ℝ) ≤ K_z * (N : ℝ) := by nlinarith
              have h2 : M_loc * A ^ b * (b.factorial : ℝ) ≤ M₀ * (K_y * (N : ℝ)) ^ b := by
                rw [mul_pow]; calc
                  M_loc * A ^ b * (b.factorial : ℝ) ≤ M₀ * K_y ^ b * (N : ℝ) ^ b := by gcongr
                  _ = M₀ * (K_y ^ b * (N : ℝ) ^ b) := by ring
              nlinarith [mul_nonneg hM₀_pos.le (pow_nonneg (by positivity : 0 ≤ K_y * (N : ℝ)) b)]
      · rcases α with _ | ⟨a₀, _ | ⟨b₀, α'⟩⟩
        · simp only [List.length_nil] at hα; omega
        · simp only [List.length_cons, List.length_nil] at hα; omega
        have hα' : α'.length = k := by simp only [List.length_cons] at hα; omega
        have hkN : k ≤ N := by omega
        have hsum_k : k + b ≤ N := by omega
        let R_k : ℝ := 2 * r_z - (k : ℝ) * ρ
        have hRk_le : R_k ≤ 2 * r_z := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hρ.le)
        have hRk_eq : R_a + 2 * ρ = R_k := by dsimp [R_a, R_k]; push_cast; ring
        have hsqrt_le : lpNorm (zListDeriv (g β) (a₀ :: b₀ :: α')) 2
              (volume.restrict (boxSet y₀ R_a r_y)) ≤
            C_s * (lpNorm (zListDeriv (fun q ↦
                Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q)) α') 2
                (volume.restrict (boxSet y₀ R_k r_y)) +
              (2 * ρ)⁻¹ ^ 2 * lpNorm (zListDeriv (g β) α') 2
                (volume.restrict (boxSet y₀ R_k r_y))) :=
          ksLift_h2_box_step hRa_pos hRa_le hRk_le hρ hRk_eq hCh2 hU_box hbox_pt_in hbox_sub_U
            hbox_ball hU_sub_delta hH2 (hg_cd β) a₀ b₀ α'
        have h_ih : ∀ {γ : List (Fin 4)} {δl : List (Fin d)},
            γ.length ≤ k → γ.length + δl.length ≤ N →
            lpNorm (zListDeriv (g δl) γ) 2
                (volume.restrict (boxSet y₀ (2 * r_z - (γ.length : ℝ) * ρ) r_y)) ≤
              M₀ * (K_z * (N : ℝ)) ^ γ.length * (K_y * (N : ℝ)) ^ δl.length :=
          fun {γ} {δl} hγ hsum ↦ ih γ.length (by omega) (by omega) γ δl rfl hsum
        have hΦ0_bnd : ∀ γ : List (Fin 4), ∀ q ∈ boxSet y₀ R_k r_y,
            |zListDeriv Φ₀ γ q| ≤ C_0 * B_0 ^ (γ.length + 0) * ((γ.length + 0).factorial : ℝ) :=
          fun γ q hq ↦ by
            have hqU : q ∈ U_box := hbox_sub_U hRk_le (subset_closure hq)
            have h1 := norm_listDeriv_le hU_box hΦ₀_cd (γ.map (Fin.castAdd d)) hqU
            rw [List.length_map] at h1
            rw [zListDeriv_def]
            simpa only [add_zero] using h1.trans (h0_bnd_U γ.length q hqU)
        have hΦ1_bnd : ∀ γ : List (Fin 4), ∀ q ∈ boxSet y₀ R_k r_y,
            |zListDeriv Φ₁ γ q| ≤ C_1 * B_1 ^ (γ.length + 0) * ((γ.length + 0).factorial : ℝ) :=
          fun γ q hq ↦ by
            have hqU : q ∈ U_box := hbox_sub_U hRk_le (subset_closure hq)
            have h1 := norm_listDeriv_le hU_box hΦ₁_cd (γ.map (Fin.castAdd d)) hqU
            rw [List.length_map] at h1
            rw [zListDeriv_def]
            simpa only [add_zero] using h1.trans (h1_bnd_U γ.length q hqU)
        have hterm0 : lpNorm (zListDeriv (fun q ↦ Φ₀ q * g β q) α') 2
              (volume.restrict (boxSet y₀ R_k r_y)) ≤
            2 * C_0 * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k := by
          have h := lpNorm_zListDeriv_mul_boxSet hρ hU_box (fun hR ↦ hbox_sub_U hR)
            (fun hR ↦ hbox_ball hR) hΦ₀_cd ((hg_cd β).mono hU_sub_delta)
            (A_G := M₀ * (K_y * (N : ℝ)) ^ b) (K_z := K_z)
            (s₀ := 0) (k := k) (N := N) hC0 hB0 (by positivity) hKz_ge4B0
            hN hkN hΦ0_bnd
            (fun γ hγ ↦ (h_ih (γ := γ) (δl := β) hγ
              (by dsimp only [b] at hsum_k; omega)).trans_eq (by dsimp only [b]; ring))
            hα'
          dsimp only [R_k]
          refine h.trans_eq ?_
          simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
          ring
        have hterm1 : lpNorm (zListDeriv (fun q ↦
              Φ₁ q * ∑ m : Fin d, g (m :: m :: β) q) α') 2
              (volume.restrict (boxSet y₀ R_k r_y)) ≤
            (d : ℝ) * (2 * C_1) * K_y ^ 2 * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k *
              (N : ℝ) ^ 2 :=
          ksLift_term1_bnd hρ hU_box hbox_sub_U hbox_ball hU_sub_delta hΦ₁_cd hC1 hB1
            hM₀_pos.le (by positivity) hKz_ge4B1 hN hkN hg_cd hΦ1_bnd hα' h_ih (by omega)
        have hterm2 : lpNorm (zListDeriv (fun q ↦ Φ₁ q * ((tangProperSplits β).map fun s ↦
              tangDeriv W s.1 (ksLift q) * g s.2 q).sum) α') 2
              (volume.restrict (boxSet y₀ R_k r_y)) ≤
            4 * C_1 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k :=
          ksLift_term2_bnd hρ hU_box hbox_sub_U hbox_ball hU_sub_delta hW_cd3 hU_sub_W3
            hW_ks_eq hW_ks_cd hΦ₁_cd htW_cd hCW hBW hC1 hB1 hM₀_pos.le (by positivity)
            hKy_ge4BW hKz_ge4BW hKz_ge4B1 hW_bnd_U hN hkN hg_cd hΦ1_bnd hα' h_ih hsum_k
        have hfΔ_eq : EqOn (fun q ↦ Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q))
            (fun q ↦ Φ₀ q * g β q - Φ₁ q * (∑ m : Fin d, g (m :: m :: β) q) +
              Φ₁ q * ((tangProperSplits β).map fun s ↦
                tangDeriv W s.1 (ksLift q) * g s.2 q).sum) U_box := fun q hq ↦ by
          have hpde := hg_pde β q (hU_sub_delta hq)
          dsimp only
          rw [hΦ₀_eq q, hΦ₁_eq q, hW_ks_eq q]
          linarith
        have hfΔ_cd : ContDiffOn ℝ ∞
            (fun q ↦ Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q)) U_box :=
          laplacian_pair4d_contDiffOn hU_box ((hg_cd β).mono hU_sub_delta)
        have h0_cd : ContDiffOn ℝ ∞ (fun q ↦ Φ₀ q * g β q) U_box :=
          hΦ₀_cd.mul ((hg_cd β).mono hU_sub_delta)
        have h1_cd : ContDiffOn ℝ ∞ (fun q ↦ Φ₁ q * ∑ m : Fin d, g (m :: m :: β) q) U_box :=
          hΦ₁_cd.mul (ContDiffOn.sum fun m _ ↦ (hg_cd (m :: m :: β)).mono hU_sub_delta)
        have h2_cd : ContDiffOn ℝ ∞ (fun q ↦ Φ₁ q * ((tangProperSplits β).map fun s ↦
              tangDeriv W s.1 (ksLift q) * g s.2 q).sum) U_box :=
          hΦ₁_cd.mul (contDiffOn_list_sum (tangProperSplits β) fun s _ ↦
            (htW_cd s.1).mul ((hg_cd s.2).mono hU_sub_delta))
        have h_zΔ_ae : zListDeriv (fun q ↦ Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q)) α' =ᵐ[
              volume.restrict (boxSet y₀ R_k r_y)]
            fun q ↦ (zListDeriv (fun p ↦ Φ₀ p * g β p) α' q -
              zListDeriv (fun p ↦ Φ₁ p * ∑ m : Fin d, g (m :: m :: β) p) α' q) +
              zListDeriv (fun p ↦ Φ₁ p * ((tangProperSplits β).map fun s ↦
                tangDeriv W s.1 (ksLift p) * g s.2 p).sum) α' q := by
          filter_upwards [ae_restrict_mem (isOpen_boxSet y₀ R_k r_y).measurableSet] with q hq
          have hqU : q ∈ U_box := hbox_sub_U hRk_le (subset_closure hq)
          have hc1 := listDeriv_congr_open hU_box hfΔ_eq (α'.map (Fin.castAdd d)) hqU
          have hc2 := listDeriv_add hU_box (h0_cd.sub h1_cd) h2_cd (α'.map (Fin.castAdd d)) hqU
          have hc3 := listDeriv_sub hU_box h0_cd h1_cd (α'.map (Fin.castAdd d)) hqU
          change listDeriv _ (α'.map (Fin.castAdd d)) q = _
          rw [hc1, hc2, hc3]
          rfl
        have hm0 := memLp_two_boxSet y₀ (hbox_sub_U hRk_le) (hbox_ball hRk_le)
          (zListDeriv_contDiffOn hU_box h0_cd α').continuousOn
        have hm1 := memLp_two_boxSet y₀ (hbox_sub_U hRk_le) (hbox_ball hRk_le)
          (zListDeriv_contDiffOn hU_box h1_cd α').continuousOn
        have hm2 := memLp_two_boxSet y₀ (hbox_sub_U hRk_le) (hbox_ball hRk_le)
          (zListDeriv_contDiffOn hU_box h2_cd α').continuousOn
        have hΔ_lp : lpNorm (zListDeriv (fun q ↦
              Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q)) α') 2
                (volume.restrict (boxSet y₀ R_k r_y)) ≤
            (2 * C_0 + (d : ℝ) * (2 * C_1) * K_y ^ 2 + 4 * C_1 * C_W) *
              M₀ * (K_z * (N : ℝ)) ^ k * (K_y * (N : ℝ)) ^ b * (N : ℝ) ^ 2 := by
          have h_eq : lpNorm (zListDeriv (fun q ↦
                Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q)) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y)) =
              lpNorm ((zListDeriv (fun p ↦ Φ₀ p * g β p) α' -
                zListDeriv (fun p ↦ Φ₁ p * ∑ m : Fin d, g (m :: m :: β) p) α') +
                zListDeriv (fun p ↦ Φ₁ p * ((tangProperSplits β).map fun s ↦
                  tangDeriv W s.1 (ksLift p) * g s.2 p).sum) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y)) := by
            rw [← toReal_eLpNorm, ← toReal_eLpNorm]
            exact congrArg ENNReal.toReal (eLpNorm_congr_ae h_zΔ_ae)
          rw [h_eq]
          have htri1 := lpNorm_add_le (hm0.sub hm1) (p := 2)
            (g := zListDeriv (fun p ↦ Φ₁ p * ((tangProperSplits β).map fun s ↦
              tangDeriv W s.1 (ksLift p) * g s.2 p).sum) α') (by norm_num)
          have htri2 := lpNorm_sub_le hm0 (p := 2)
            (g := zListDeriv (fun p ↦ Φ₁ p * ∑ m : Fin d, g (m :: m :: β) p) α') (by norm_num)
          have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have h0_le : 2 * C_0 * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k ≤
              2 * C_0 * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k * (N : ℝ) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hN2
          have h2_le : 4 * C_1 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k ≤
              4 * C_1 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k * (N : ℝ) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hN2
          calc lpNorm ((zListDeriv (fun p ↦ Φ₀ p * g β p) α' -
                  zListDeriv (fun p ↦ Φ₁ p * ∑ m : Fin d, g (m :: m :: β) p) α') +
                  zListDeriv (fun p ↦ Φ₁ p * ((tangProperSplits β).map fun s ↦
                    tangDeriv W s.1 (ksLift p) * g s.2 p).sum) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y))
              ≤ lpNorm (zListDeriv (fun p ↦ Φ₀ p * g β p) α' -
                  zListDeriv (fun p ↦ Φ₁ p * ∑ m : Fin d, g (m :: m :: β) p) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y)) +
                lpNorm (zListDeriv (fun p ↦ Φ₁ p * ((tangProperSplits β).map fun s ↦
                  tangDeriv W s.1 (ksLift p) * g s.2 p).sum) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y)) := htri1
            _ ≤ (lpNorm (zListDeriv (fun p ↦ Φ₀ p * g β p) α') 2
                    (volume.restrict (boxSet y₀ R_k r_y)) +
                  lpNorm (zListDeriv (fun p ↦ Φ₁ p * ∑ m : Fin d, g (m :: m :: β) p) α') 2
                    (volume.restrict (boxSet y₀ R_k r_y))) +
                  lpNorm (zListDeriv (fun p ↦ Φ₁ p * ((tangProperSplits β).map fun s ↦
                    tangDeriv W s.1 (ksLift p) * g s.2 p).sum) α') 2
                    (volume.restrict (boxSet y₀ R_k r_y)) :=
                add_le_add htri2 le_rfl
            _ ≤ (2 * C_0 * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k * (N : ℝ) ^ 2 +
                  (d : ℝ) * (2 * C_1) * K_y ^ 2 * M₀ * (K_y * (N : ℝ)) ^ b *
                    (K_z * (N : ℝ)) ^ k * (N : ℝ) ^ 2) +
                  4 * C_1 * C_W * M₀ * (K_y * (N : ℝ)) ^ b * (K_z * (N : ℝ)) ^ k *
                    (N : ℝ) ^ 2 :=
                add_le_add (add_le_add (hterm0.trans h0_le) hterm1) (hterm2.trans h2_le)
            _ = (2 * C_0 + (d : ℝ) * (2 * C_1) * K_y ^ 2 + 4 * C_1 * C_W) *
                  M₀ * (K_z * (N : ℝ)) ^ k * (K_y * (N : ℝ)) ^ b * (N : ℝ) ^ 2 := by ring
        have hlower_lp : (2 * ρ)⁻¹ ^ 2 * lpNorm (zListDeriv (g β) α') 2
              (volume.restrict (boxSet y₀ R_k r_y)) ≤
            (1 / (4 * r_z ^ 2)) * M₀ * (K_z * (N : ℝ)) ^ k * (K_y * (N : ℝ)) ^ b *
              (N : ℝ) ^ 2 := by
          have hρ_sq : (2 * ρ)⁻¹ ^ 2 = (1 / (4 * r_z ^ 2)) * (N : ℝ) ^ 2 := by
            dsimp only [ρ]; field_simp [hr_z.ne', hN_pos.ne']; ring
          rw [hρ_sq]
          have h_k := h_ih (γ := α') (δl := β) (by omega)
            (by dsimp only [b] at hsum_k; omega)
          rw [hα'] at h_k
          calc (1 / (4 * r_z ^ 2)) * (N : ℝ) ^ 2 *
                  lpNorm (zListDeriv (g β) α') 2 (volume.restrict (boxSet y₀ R_k r_y))
              ≤ (1 / (4 * r_z ^ 2)) * (N : ℝ) ^ 2 *
                  (M₀ * (K_z * (N : ℝ)) ^ k * (K_y * (N : ℝ)) ^ b) := by gcongr
            _ = (1 / (4 * r_z ^ 2)) * M₀ * (K_z * (N : ℝ)) ^ k * (K_y * (N : ℝ)) ^ b *
                  (N : ℝ) ^ 2 := by ring
        calc lpNorm (zListDeriv (g β) (a₀ :: b₀ :: α')) 2
                (volume.restrict (boxSet y₀ R_a r_y))
            ≤ C_s * (lpNorm (zListDeriv (fun q ↦
                  Δ (fun z ↦ g β (pair4d z (projY4 q))) (proj4 q)) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y)) +
                (2 * ρ)⁻¹ ^ 2 * lpNorm (zListDeriv (g β) α') 2
                  (volume.restrict (boxSet y₀ R_k r_y))) := hsqrt_le
          _ ≤ C_s * ((2 * C_0 + (d : ℝ) * (2 * C_1) * K_y ^ 2 + 4 * C_1 * C_W +
                  1 / (4 * r_z ^ 2)) *
                  M₀ * (K_z * (N : ℝ)) ^ k * (K_y * (N : ℝ)) ^ b * (N : ℝ) ^ 2) := by
                gcongr; linarith
          _ = C_req * (M₀ * K_z ^ k * (N : ℝ) ^ (k + 2) * (K_y * (N : ℝ)) ^ b) := by
                dsimp only [C_req]
                rw [mul_pow K_z (N : ℝ) k, pow_add (N : ℝ) k 2]; ring
          _ ≤ K_z ^ 2 * (M₀ * K_z ^ k * (N : ℝ) ^ (k + 2) * (K_y * (N : ℝ)) ^ b) :=
                mul_le_mul_of_nonneg_right hKz_sq (by positivity)
          _ = M₀ * (K_z * (N : ℝ)) ^ (k + 2) * (K_y * (N : ℝ)) ^ b := by
                rw [mul_pow K_z (N : ℝ) (k + 2), pow_add K_z k 2]; ring

private lemma analyticAt_ksLift_g0 {d : ℕ} {c : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : pair3d 0 y₀ ∈ (Omega : Set _)) (hW_an : AnalyticAt ℝ W (pair3d 0 y₀))
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0) :
    ∃ r₀ > 0, ∃ δ > 0, δ ≤ 1 ∧ δ ≤ r₀ / 8 ∧
      ∃ g0 : EuclideanSpace ℝ (Fin (4 + d)) → ℝ,
        ContDiffOn ℝ ∞ g0 (ball (pair4d 0 y₀) (δ / 2)) ∧
        (g0 =ᵐ[volume.restrict (ball (pair4d 0 y₀) (δ / 2))] fun p ↦ W1p.value u (ksLift p)) ∧
        (∀ p ∈ ball (pair4d 0 y₀) (δ / 2), ∀ θ : ℝ, g0 (ksLiftRot θ p) = g0 p) ∧
        AnalyticAt ℝ g0 (pair4d 0 y₀) := by
  let p₀ : EuclideanSpace ℝ (Fin (4 + d)) := pair4d 0 y₀
  let x₀ : EuclideanSpace ℝ (Fin (3 + d)) := pair3d 0 y₀
  obtain ⟨r₀, hr₀, -, δ, hδ, hδ_le1, hδ_r0, M_loc, hM_loc, A, hA_ge1, g,
    hg_cd, hg_ae, hg_rot, hg_ld, hg_pde, hg_L2, hg_grad⟩ :=
    exists_ksLift_smooth_family hy₀ hW_an hu
  refine ⟨r₀, hr₀, δ, hδ, hδ_le1, hδ_r0, g [], hg_cd [], hg_ae, hg_rot, ?_⟩
  let W_ks : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ W (ksLift p)
  have hW_ks_an : AnalyticAt ℝ W_ks p₀ := by
    have h1 : ksLift p₀ = x₀ := by simp [p₀, x₀]
    exact hW_an.comp_of_eq (analyticOnNhd_ksLift d p₀ (mem_univ p₀)) h1
  let Φ₀ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ 4 * c + 4 * ‖proj4 p‖ ^ 2 * W_ks p
  let Φ₁ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ 4 * ‖proj4 p‖ ^ 2
  have hproj4_sq_an : AnalyticAt ℝ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 p‖ ^ 2) p₀ := by
    have heq : (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 p‖ ^ 2) =
        fun p ↦ ∑ a : Fin 4, (proj4 p a) ^ 2 := funext fun p ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (proj4 p)
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun a _ ↦
      (((EuclideanSpace.proj a).analyticAt (proj4 p₀)).comp ((proj4CLM d).analyticAt p₀)).pow 2
  have hΦ₁_an : AnalyticAt ℝ Φ₁ p₀ := analyticAt_const.mul hproj4_sq_an
  have hΦ₀_an : AnalyticAt ℝ Φ₀ p₀ := analyticAt_const.add (hΦ₁_an.mul hW_ks_an)
  obtain ⟨r_W, hr_W, C_W, hCW, B_W, hBW, hW_bnd⟩ :=
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hW_ks_an
  obtain ⟨r_0, hr_0, C_0, hC0, B_0, hB0, h0_bnd⟩ :=
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hΦ₀_an
  obtain ⟨r_1, hr_1, C_1, hC1, B_1, hB1, h1_bnd⟩ :=
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hΦ₁_an
  obtain ⟨r_W3, hr_W3, hW_an3⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℝ W) x₀ hW_an
  have hW_cd3 : ContDiffOn ℝ ∞ W (ball x₀ r_W3) :=
    AnalyticOnNhd.contDiffOn_of_completeSpace fun _ hx ↦ hW_an3 hx
  let r_all : ℝ := min (δ / 2) (min r_W (min r_0 r_1))
  have hr_all : 0 < r_all := lt_min (by positivity) (lt_min hr_W (lt_min hr_0 hr_1))
  let r_z : ℝ := min (r_all / 8) (min (1 / 2) (Real.sqrt r_W3 / 4))
  let r_y : ℝ := min (r_all / 4) (r_W3 / 4)
  have hr_z : 0 < r_z := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hr_y : 0 < r_y := lt_min (by positivity) (by positivity)
  let U_box : Set (EuclideanSpace ℝ (Fin (4 + d))) :=
    ball p₀ (δ / 2) ∩ (ball p₀ r_all ∩ ksLift ⁻¹' ball x₀ r_W3)
  have hU_box : IsOpen U_box :=
    isOpen_ball.inter (isOpen_ball.inter (isOpen_ball.preimage (contDiff_ksLift d).continuous))
  have hbox_pt_in : ∀ {R : ℝ}, R ≤ 2 * r_z →
      ∀ {q : EuclideanSpace ℝ (Fin (4 + d))}, ‖proj4 q‖ ≤ R → dist (projY4 q) y₀ ≤ r_y →
        q ∈ U_box := fun {R} hR {q} hq1 hq2 ↦ by
    have hq_dist : dist q p₀ ≤ 2 * r_z + r_y := by
      rw [dist_eq_norm, ← (split4dEquiv d).norm_map]
      have hsq : ‖split4dEquiv d (q - p₀)‖ ^ 2 = ‖proj4 q‖ ^ 2 + dist (projY4 q) y₀ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have ha : (split4dEquiv d (q - p₀)).fst = proj4 q := by
          change proj4 (q - p₀) = proj4 q
          rw [← proj4CLM_apply, map_sub, proj4CLM_apply, proj4CLM_apply, proj4_pair4d, sub_zero]
        have hb : (split4dEquiv d (q - p₀)).snd = projY4 q - y₀ := by
          change projY4 (q - p₀) = projY4 q - y₀
          rw [← projY4CLM_apply, map_sub, projY4CLM_apply, projY4CLM_apply, projY4_pair4d]
        rw [ha, hb, ← dist_eq_norm]
      have hq1' : ‖proj4 q‖ ≤ 2 * r_z := hq1.trans hR
      have hsq_le : ‖split4dEquiv d (q - p₀)‖ ^ 2 ≤ (2 * r_z + r_y) ^ 2 := by
        calc ‖split4dEquiv d (q - p₀)‖ ^ 2 = ‖proj4 q‖ ^ 2 + dist (projY4 q) y₀ ^ 2 := hsq
          _ ≤ (2 * r_z) ^ 2 + r_y ^ 2 :=
              add_le_add (pow_le_pow_left₀ (norm_nonneg _) hq1' 2)
                (pow_le_pow_left₀ dist_nonneg hq2 2)
          _ ≤ (2 * r_z + r_y) ^ 2 := by nlinarith [hr_z, hr_y]
      nlinarith [norm_nonneg (split4dEquiv d (q - p₀)), hr_z, hr_y]
    have h2rz_ry : 2 * r_z + r_y < min (δ / 2) r_all := by
      have h1 : r_z ≤ r_all / 8 := min_le_left _ _
      have h2 : r_y ≤ r_all / 4 := min_le_left _ _
      have h3 : r_all ≤ δ / 2 := min_le_left _ _
      exact lt_min (by linarith) (by linarith)
    have hlift_mem : ksLift q ∈ ball x₀ r_W3 := by
      rw [mem_ball, dist_eq_norm]
      have hsub_x : ksLift q - x₀ = pair3d (ksMap (proj4 q)) (projY4 q - y₀) := by
        rw [← pair3d_proj (ksLift q - x₀)]
        congr 1
        · rw [← proj3CLM_apply, map_sub, proj3CLM_apply, proj3CLM_apply, proj3_ksLift,
            proj3_pair3d, sub_zero]
        · rw [← projYCLM_apply, map_sub, projYCLM_apply, projYCLM_apply, projY_ksLift,
            projY_pair3d]
      rw [hsub_x]
      have hr_z_w : r_z ≤ Real.sqrt r_W3 / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hp4 : ‖proj4 q‖ ≤ Real.sqrt r_W3 / 2 := by linarith [hq1, hR, hr_z_w]
      have hp4_sq : ‖proj4 q‖ ^ 4 ≤ r_W3 ^ 2 / 16 := by
        have h1 : ‖proj4 q‖ ^ 2 ≤ r_W3 / 4 := by
          calc ‖proj4 q‖ ^ 2 ≤ (Real.sqrt r_W3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp4 2
            _ = r_W3 / 4 := by rw [div_pow, Real.sq_sqrt hr_W3.le]; norm_num
        calc ‖proj4 q‖ ^ 4 = (‖proj4 q‖ ^ 2) ^ 2 := by ring
          _ ≤ (r_W3 / 4) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = r_W3 ^ 2 / 16 := by ring
      have hpy_sq : ‖projY4 q - y₀‖ ^ 2 ≤ r_W3 ^ 2 / 16 := by
        have h1 : ‖projY4 q - y₀‖ ≤ r_W3 / 4 :=
          (dist_eq_norm (projY4 q) y₀ ▸ hq2).trans (min_le_right _ _)
        calc ‖projY4 q - y₀‖ ^ 2 ≤ (r_W3 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = r_W3 ^ 2 / 16 := by ring
      have hnorm_sq : ‖pair3d (ksMap (proj4 q)) (projY4 q - y₀)‖ ^ 2 < r_W3 ^ 2 := by
        rw [norm_pair3d_sq, norm_ksMap]; linarith [sq_pos_of_pos hr_W3]
      nlinarith [norm_nonneg (pair3d (ksMap (proj4 q)) (projY4 q - y₀)), hr_W3]
    exact ⟨mem_ball.mpr (hq_dist.trans_lt (h2rz_ry.trans_le (min_le_left _ _))),
      mem_ball.mpr (hq_dist.trans_lt (h2rz_ry.trans_le (min_le_right _ _))), hlift_mem⟩
  have hbox_sub_U : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U_box := fun {R} hR ↦ by
    have hcl : closure (boxSet y₀ R r_y) ⊆ {p | ‖proj4 p‖ ≤ R ∧ dist (projY4 p) y₀ ≤ r_y} :=
      closure_minimal (fun q ⟨hq1, hq2⟩ ↦ ⟨hq1.le, hq2.le⟩)
        ((isClosed_le (proj4CLM d).continuous.norm continuous_const).inter
          (isClosed_le ((projY4CLM d).continuous.dist continuous_const) continuous_const))
    intro q hq
    rcases hcl hq with ⟨hq1, hq2⟩
    exact hbox_pt_in hR hq1 hq2
  have hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball p₀ (δ / 2) :=
    fun hR _ hq ↦ (hbox_sub_U hR (subset_closure hq)).1
  have hU_sub_delta : U_box ⊆ ball p₀ (δ / 2) := inter_subset_left
  have hU_sub_W : U_box ⊆ ball p₀ r_W := fun _ hq ↦
    mem_ball.mpr ((mem_ball.mp hq.2.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hU_sub_0 : U_box ⊆ ball p₀ r_0 := fun _ hq ↦
    mem_ball.mpr ((mem_ball.mp hq.2.1).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hU_sub_1 : U_box ⊆ ball p₀ r_1 := fun _ hq ↦
    mem_ball.mpr ((mem_ball.mp hq.2.1).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hU_sub_W3 : U_box ⊆ ksLift ⁻¹' ball x₀ r_W3 := fun _ hq ↦ hq.2.2
  have hW_ks_cd : ContDiffOn ℝ ∞ W_ks U_box :=
    hW_cd3.comp (contDiff_ksLift d).contDiffOn fun _ hq ↦ hU_sub_W3 hq
  have hproj4_sq_cd : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 p‖ ^ 2)
      U_box := by
    have heq : (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 p‖ ^ 2) =
        fun p ↦ ⟪proj4CLM d p, proj4CLM d p⟫_ℝ := funext fun p ↦ by
      rw [real_inner_self_eq_norm_sq]; rfl
    rw [heq]
    exact ((proj4CLM d).contDiff.inner ℝ (proj4CLM d).contDiff).contDiffOn
  have hΦ₁_cd : ContDiffOn ℝ ∞ Φ₁ U_box := contDiffOn_const.mul hproj4_sq_cd
  have hΦ₀_cd : ContDiffOn ℝ ∞ Φ₀ U_box := contDiffOn_const.add (hΦ₁_cd.mul hW_ks_cd)
  have htW_cd : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (fun q ↦ tangDeriv W s (ksLift q)) U_box :=
    fun s ↦ (tangDeriv_contDiffOn isOpen_ball hW_cd3 s).comp (contDiff_ksLift d).contDiffOn
      fun _ hq ↦ hU_sub_W3 hq
  obtain ⟨C_h2, hCh2, hH2⟩ := exists_setIntegral_hessian_sq_le_laplacian 4
  let C_s : ℝ := Real.sqrt C_h2
  let M₀ : ℝ := max M_loc 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B_max : ℝ := max B_W (max B_0 B_1)
  have hBW_max : B_W ≤ B_max := le_max_left _ _
  have hB0_max : B_0 ≤ B_max := (le_max_left _ _).trans (le_max_right _ _)
  have hB1_max : B_1 ≤ B_max := (le_max_right _ _).trans (le_max_right _ _)
  let K_y : ℝ := max A (4 * B_max)
  have hKy_geA : A ≤ K_y := le_max_left _ _
  have hKy_ge4B : 4 * B_max ≤ K_y := le_max_right _ _
  have hKy_ge1 : 1 ≤ K_y := hA_ge1.trans hKy_geA
  let C_req : ℝ := C_s * (2 * C_0 + (d : ℝ) * (2 * C_1) * K_y ^ 2 +
    4 * C_1 * C_W + 1 / (4 * r_z ^ 2))
  let K_z : ℝ := max (4 * B_max) (1 + C_req)
  have hKz_ge4B : 4 * B_max ≤ K_z := le_max_left _ _
  have hCreq_nn : 0 ≤ C_req := by positivity
  have hKz_ge1 : 1 ≤ K_z := le_trans (by linarith [hCreq_nn]) (le_max_right _ _)
  have hKz_sq : C_req ≤ K_z ^ 2 := by
    have h1 : C_req ≤ K_z := le_trans (by linarith [hCreq_nn]) (le_max_right _ _)
    exact h1.trans (le_self_pow₀ hKz_ge1 (by norm_num))
  exact analyticAt_of_weighted_lpNorm_boxSet hr_z hr_y hU_box hbox_sub_U hbox_ball hU_sub_delta
    hM₀_pos hKy_ge1 hKz_ge1 hg_cd hg_ld fun N hN ↦
      ksLift_weighted_lpNorm_le hr_z hU_box hbox_pt_in hbox_sub_U hbox_ball
        hU_sub_delta hW_cd3 hU_sub_W3 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        hW_ks_cd hΦ₀_cd hΦ₁_cd htW_cd hCW.le (by linarith [hBW]) hC0.le (by linarith [hB0])
        hC1.le (by linarith [hB1])
        (fun k q hq ↦ hW_bnd k q (hU_sub_W hq)) (fun k q hq ↦ h0_bnd k q (hU_sub_0 hq))
        (fun k q hq ↦ h1_bnd k q (hU_sub_1 hq)) hCh2 hH2 hM_loc (le_max_left _ _) hM₀_pos
        (by linarith [hA_ge1]) hKy_geA hKy_ge1 hKz_ge1 (by linarith [hBW_max, hKy_ge4B])
        (by linarith [hB0_max, hKz_ge4B]) (by linarith [hB1_max, hKz_ge4B])
        (by linarith [hBW_max, hKz_ge4B]) hKz_sq hg_cd hg_pde hg_L2 hg_grad N hN

/-- **Local pair-coalescence real-analytic representation on $\mathbb{R}^3 \times \mathbb{R}^d$**:
if $u \in W^{1,2}(\Omega)$ weakly solves $-\Delta u + (c / \|x_{\text{pair}}\| + W(x)) u = 0$ on an
open neighborhood $\Omega$ of $(0, y_0) \in \mathbb{R}^3 \times \mathbb{R}^d$ with $W$ real-analytic
at $(0, y_0)$, then there exist $r > 0$ and real-analytic functions $\xi, \eta$ on
$B((0, y_0), r)$ such that $u = \xi + \|x_{\text{pair}}\| \eta$ almost everywhere on
$B((0, y_0), r)$. -/
theorem exists_local_pairRepresentation_euc3d_real {d : ℕ} {c : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : pair3d 0 y₀ ∈ (Omega : Set _)) (hW_an : AnalyticAt ℝ W (pair3d 0 y₀))
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0) :
    ∃ r > 0, ball (pair3d 0 y₀) r ⊆ (Omega : Set _) ∧
      ∃ ξ η : EuclideanSpace ℝ (Fin (3 + d)) → ℝ,
        AnalyticOnNhd ℝ ξ (ball (pair3d 0 y₀) r) ∧
        AnalyticOnNhd ℝ η (ball (pair3d 0 y₀) r) ∧
        (W1p.value u =ᵐ[volume.restrict (ball (pair3d 0 y₀) r)]
          fun x ↦ ξ x + ‖proj3 x‖ * η x) := by
  let p₀ : EuclideanSpace ℝ (Fin (4 + d)) := pair4d 0 y₀
  let x₀ : EuclideanSpace ℝ (Fin (3 + d)) := pair3d 0 y₀
  obtain ⟨r₀, hr₀, hsub_Om⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hy₀
  obtain ⟨r₁, hr₁, δ, hδ, hδ_le1, -, g0, hg0_cd, hg0_ae, hg0_rot, hg0_an⟩ :=
    analyticAt_ksLift_g0 hy₀ hW_an hu
  let e_prod : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin (4 + d)) :=
    (split4dEquiv d).symm.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have he_prod_apply : ∀ q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d),
      e_prod q = pair4d q.1 q.2 := fun ⟨_, _⟩ ↦ rfl
  let g0C : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) → ℂ := fun q ↦ (g0 (e_prod q) : ℂ)
  have hg0C_an : AnalyticAt ℝ g0C (0, y₀) :=
    (Complex.ofRealCLM.analyticAt _).comp (hg0_an.comp_of_eq (e_prod.analyticAt (0, y₀)) rfl)
  have hg0C_rot : ∀ᶠ q in 𝓝 (0, y₀), ∀ θ : ℝ, g0C (ksRot θ q.1, q.2) = g0C q := by
    have hball_nhds : e_prod ⁻¹' ball p₀ (δ / 2) ∈ 𝓝 (0, y₀) :=
      (isOpen_ball.preimage e_prod.continuous).mem_nhds
        (by simpa [he_prod_apply, p₀] using half_pos hδ)
    filter_upwards [hball_nhds] with q hq θ
    simp only [g0C, he_prod_apply, ← ksLiftRot_pair4d]
    exact congrArg ((↑) : ℝ → ℂ) (hg0_rot _ (by simpa [he_prod_apply] using hq) θ)
  obtain ⟨ξC, ηC, hξC_an, hηC_an, hdesc⟩ := exists_analyticAt_ksMap_descent hg0C_an hg0C_rot
  let proj3Y : EuclideanSpace ℝ (Fin (3 + d)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) :=
    (proj3CLM d).prod (projYCLM d)
  let ξ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := fun x ↦ (ξC (proj3Y x)).re
  let η : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := fun x ↦ (ηC (proj3Y x)).re
  have hξ_an : AnalyticAt ℝ ξ x₀ :=
    (Complex.reCLM.analyticAt _).comp
      (hξC_an.comp_of_eq (proj3Y.analyticAt x₀)
        (by rw [Prod.ext_iff]; exact ⟨by simp [proj3Y, x₀], by simp [proj3Y, x₀]⟩))
  have hη_an : AnalyticAt ℝ η x₀ :=
    (Complex.reCLM.analyticAt _).comp
      (hηC_an.comp_of_eq (proj3Y.analyticAt x₀)
        (by rw [Prod.ext_iff]; exact ⟨by simp [proj3Y, x₀], by simp [proj3Y, x₀]⟩))
  obtain ⟨r_ξ, hr_ξ, hξ_ball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℝ ξ) x₀ hξ_an
  obtain ⟨r_η, hr_η, hη_ball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℝ η) x₀ hη_an
  obtain ⟨r_desc, hr_desc, hdesc_ball⟩ := Metric.eventually_nhds_iff.mp hdesc
  let r_up : ℝ := min (δ / 2) (r_desc / 2)
  have hr_up : 0 < r_up := lt_min (half_pos hδ) (half_pos hr_desc)
  let r : ℝ := min r₀ (min r_ξ (min r_η (min (r_up ^ 2 / 4) (r_up / 2))))
  have hr : 0 < r :=
    lt_min hr₀ (lt_min hr_ξ (lt_min hr_η (lt_min (by positivity) (half_pos hr_up))))
  refine ⟨r, hr, (ball_subset_ball (min_le_left _ _)).trans hsub_Om, ξ, η,
    fun x hx ↦ hξ_ball (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx),
    fun x hx ↦ hη_ball (ball_subset_ball ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))) hx), ?_⟩
  have hpre_sub : ksLift ⁻¹' ball x₀ r ⊆ ball p₀ r_up := fun p hp ↦ by
    rw [mem_preimage, mem_ball, dist_eq_norm] at hp
    have hr1 : r ≤ r_up ^ 2 / 4 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr2 : r ≤ r_up / 2 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsub_x : ksLift p - x₀ = pair3d (ksMap (proj4 p)) (projY4 p - y₀) := by
      rw [← pair3d_proj (ksLift p - x₀)]
      congr 1
      · rw [← proj3CLM_apply, map_sub, proj3CLM_apply, proj3CLM_apply, proj3_ksLift,
          proj3_pair3d, sub_zero]
      · rw [← projYCLM_apply, map_sub, projYCLM_apply, projYCLM_apply, projY_ksLift,
          projY_pair3d]
    have hp_norm_sq : ‖ksLift p - x₀‖ ^ 2 = ‖proj4 p‖ ^ 4 + ‖projY4 p - y₀‖ ^ 2 := by
      rw [hsub_x, norm_pair3d_sq, norm_ksMap]; ring
    have hp4_sq : ‖proj4 p‖ ^ 2 ≤ r := by
      have h1 : ‖proj4 p‖ ^ 2 = ‖ksMap (proj4 p)‖ := (norm_ksMap _).symm
      rw [h1, ← proj3_ksLift p]
      have h2 : proj3 (ksLift p) = proj3 (ksLift p - x₀) := by
        rw [← proj3CLM_apply (d := d) (ksLift p - x₀), map_sub, proj3CLM_apply, proj3CLM_apply,
          proj3_pair3d, sub_zero]
      rw [h2]
      exact (norm_proj3_le _).trans hp.le
    have hpy_sq : ‖projY4 p - y₀‖ ≤ r := by
      have h2 : projY4 p - y₀ = projY (ksLift p - x₀) := by
        rw [← projYCLM_apply, map_sub, projYCLM_apply, projYCLM_apply, projY_ksLift,
          projY_pair3d]
      rw [h2]
      exact (norm_projY_le _).trans hp.le
    have hp_dist_sq : dist p p₀ ^ 2 = ‖proj4 p‖ ^ 2 + ‖projY4 p - y₀‖ ^ 2 := by
      rw [dist_eq_norm, ← (split4dEquiv d).norm_map, WithLp.prod_norm_sq_eq_of_L2]
      have ha : (split4dEquiv d (p - p₀)).fst = proj4 p := by
        change proj4 (p - p₀) = proj4 p
        rw [← proj4CLM_apply, map_sub, proj4CLM_apply, proj4CLM_apply, proj4_pair4d, sub_zero]
      have hb : (split4dEquiv d (p - p₀)).snd = projY4 p - y₀ := by
        change projY4 (p - p₀) = projY4 p - y₀
        rw [← projY4CLM_apply, map_sub, projY4CLM_apply, projY4CLM_apply, projY4_pair4d]
      rw [ha, hb]
    have hdist_lt : dist p p₀ ^ 2 < r_up ^ 2 := by
      calc dist p p₀ ^ 2 = ‖proj4 p‖ ^ 2 + ‖projY4 p - y₀‖ ^ 2 := hp_dist_sq
        _ ≤ r + r ^ 2 := add_le_add hp4_sq (pow_le_pow_left₀ (norm_nonneg _) hpy_sq 2)
        _ ≤ r_up ^ 2 / 4 + (r_up / 2) ^ 2 :=
            add_le_add hr1 (pow_le_pow_left₀ hr.le hr2 2)
        _ = r_up ^ 2 / 2 := by ring
        _ < r_up ^ 2 := by linarith [sq_pos_of_pos hr_up]
    rw [mem_ball]
    nlinarith [dist_nonneg (x := p) (y := p₀), hr_up]
  have hdesc_up : ∀ p ∈ ball p₀ r_up, g0 p = ξ (ksLift p) + ‖proj3 (ksLift p)‖ * η (ksLift p) := by
    intro p hp
    have hp_prod : dist (proj4 p, projY4 p) (0, y₀) < r_desc := by
      have hp_dist : dist p p₀ < r_desc / 2 := (mem_ball.mp hp).trans_le (min_le_right _ _)
      have h1 : dist (proj4 p) 0 ≤ dist p p₀ := by
        rw [dist_zero_right, dist_eq_norm]
        have heq : proj4 (p - p₀) = proj4 p := by
          rw [← proj4CLM_apply, map_sub, proj4CLM_apply, proj4CLM_apply, proj4_pair4d, sub_zero]
        exact heq ▸ norm_proj4_le _
      have h2 : dist (projY4 p) y₀ ≤ dist p p₀ := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : projY4 (p - p₀) = projY4 p - y₀ := by
          rw [← projY4CLM_apply, map_sub, projY4CLM_apply, projY4CLM_apply, projY4_pair4d]
        exact heq ▸ norm_projY4_le _
      rw [Prod.dist_eq]
      exact max_lt (h1.trans_lt (by linarith)) (h2.trans_lt (by linarith))
    have hd := congrArg Complex.re (hdesc_ball hp_prod)
    dsimp only [g0C] at hd
    rw [he_prod_apply, pair4d_proj4_projY4, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hd
    simpa [ξ, η, proj3Y, norm_ksMap] using hd
  let φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ :=
    (ball x₀ r).indicator fun x ↦ ξ x + ‖proj3 x‖ * η x
  have hξ_cont : ContinuousOn ξ (ball x₀ r) :=
    fun x hx ↦ (hξ_ball (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
      hx)).continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn η (ball x₀ r) :=
    fun x hx ↦ (hη_ball (ball_subset_ball ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))) hx)).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn (fun x ↦ ξ x + ‖proj3 x‖ * η x) (ball x₀ r) := by
    have hnorm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖) (ball x₀ r) := by
      simpa only [proj3CLM_apply] using (proj3CLM d).continuous.norm.continuousOn
    exact hξ_cont.add (hnorm.mul hη_cont)
  have hφ_aem : AEMeasurable φ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hφ_cont.aestronglyMeasurable measurableSet_ball) |>.aemeasurable
  let φ_mk : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := hφ_aem.mk φ
  have hφ_mk : φ =ᵐ[volume] φ_mk := hφ_aem.ae_eq_mk
  let S_fn : EuclideanSpace ℝ (Fin (3 + d)) → ℝ≥0∞ :=
    (ball x₀ r).indicator fun x ↦ if W1p.value u x = φ_mk x then 0 else 1
  have hS_meas : Measurable S_fn := by
    refine Measurable.indicator ?_ measurableSet_ball
    have hm1 : Measurable (W1p.value u : EuclideanSpace ℝ (Fin (3 + d)) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    have heq_set : {x | W1p.value u x = φ_mk x} = (fun x ↦ W1p.value u x - φ_mk x) ⁻¹' {0} := by
      ext x; simp [sub_eq_zero]
    exact measurable_const.ite
      (heq_set ▸ (hm1.sub hφ_aem.measurable_mk) (measurableSet_singleton 0))
      measurable_const
  have hS_lift_ae : (fun p ↦ S_fn (ksLift p)) =ᵐ[volume] 0 := by
    have h_ae_up : g0 =ᵐ[volume.restrict (ball p₀ r_up)] fun p ↦ W1p.value u (ksLift p) :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _)) hg0_ae
    have h_ae_up' : ∀ᵐ p ∂volume, p ∈ ball p₀ r_up → g0 p = W1p.value u (ksLift p) :=
      (ae_restrict_iff' measurableSet_ball).mp h_ae_up
    have hφ_lift : (fun p ↦ φ (ksLift p)) =ᵐ[volume] fun p ↦ φ_mk (ksLift p) :=
      (quasiMeasurePreserving_ksLift d).ae hφ_mk
    filter_upwards [h_ae_up', hφ_lift] with p hp_g0 hp_φ
    dsimp only [Pi.zero_apply]
    by_cases hkx : ksLift p ∈ ball x₀ r
    · have hp_up : p ∈ ball p₀ r_up := hpre_sub hkx
      have h1 : W1p.value u (ksLift p) = φ_mk (ksLift p) := by
        rw [← hp_g0 hp_up, hdesc_up p hp_up, ← hp_φ]
        simp [φ, hkx]
      simp [S_fn, hkx, h1]
    · simp [S_fn, hkx]
  have h_lint : ∫⁻ x : EuclideanSpace ℝ (Fin (3 + d)), S_fn x / ENNReal.ofReal ‖proj3 x‖ = 0 := by
    have hl := lintegral_comp_ksLift hS_meas
    rw [lintegral_congr_ae hS_lift_ae] at hl
    simp only [Pi.zero_apply, lintegral_zero] at hl
    have hpi : ENNReal.ofReal (Real.pi / 4) ≠ 0 := by
      simp [Real.pi_pos]
    exact (mul_eq_zero.mp hl.symm).resolve_left hpi
  have h_ae_div : (fun x ↦ S_fn x / ENNReal.ofReal ‖proj3 x‖) =ᵐ[volume] 0 := by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦
        ENNReal.ofReal ‖proj3 x‖) := by
      simpa only [proj3CLM_apply] using
        (proj3CLM d).continuous.norm.measurable.ennreal_ofReal
    exact (lintegral_eq_zero_iff (hS_meas.div hmeas)).mp h_lint
  have hS_zero : S_fn =ᵐ[volume] 0 := by
    filter_upwards [h_ae_div] with x hx
    exact (ENNReal.div_eq_zero_iff.mp hx).resolve_right ENNReal.ofReal_ne_top
  have h_res_ae : ∀ᵐ x ∂volume.restrict (ball x₀ r),
      W1p.value u x = φ_mk x := by
    filter_upwards [ae_restrict_of_ae hS_zero, ae_restrict_mem measurableSet_ball] with x hx hxb
    dsimp only [S_fn, Pi.zero_apply] at hx
    rw [indicator_of_mem hxb] at hx
    by_contra hne
    simp [hne] at hx
  filter_upwards [h_res_ae, ae_restrict_of_ae hφ_mk, ae_restrict_mem measurableSet_ball]
    with x hx1 hx2 hxb
  have hxb' : x ∈ ball x₀ r := hxb
  rw [hx1, ← hx2]
  simp [φ, hxb']

end LocalAnalytic

end CoulombEigenfunction

