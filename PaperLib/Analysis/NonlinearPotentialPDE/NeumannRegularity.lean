/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryMetric
import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryPointwise
import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryPullback
import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryStraighten
import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldHolder
import PaperLib.Analysis.NonlinearPotentialPDE.NeumannC1Alpha
import PaperLib.Analysis.NonlinearPotentialPDE.NeumannChart
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCubic
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceSchauder

/-!
# Tolksdorf--Lieberman Higher Regularity and Neumann Boundary Condition

This module completes the pure-proof under standard Lean axioms of the Tolksdorf--Lieberman
regularity theorem for weak
Neumann `p`-Laplace eigenfunctions (`1 < p`) on compact connected smooth Riemannian manifolds with
(possibly empty) smooth boundary, building on the global `C^{1,α}` eigenpair from
`NeumannC1Alpha`:

1. Homogeneous Neumann boundary condition via even straightened reflection (`BoundaryPointwise`).
2. Interior `C^2` regularity, pointwise `pLaplaceBeltrami` equation, and `C^3` regularity away from
   critical points (`PLaplaceSchauder`, `NeumannChart`, `PLaplaceCubic`).
3. Boundary `C^2` regularity and classical boundary PDE (`PLaplaceSchauder`, `BoundaryPointwise`).

## Main declarations

* `TauCeti.Manifold.tolksdorfLieberman_neumannPLaplaceRegularity_aux`: complete proof in Lean with
  standard axioms of
  the Tolksdorf--Lieberman regularity theorem.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

private lemma exists_holderOnWith_mono_ball {m : ℕ}
    {F : Type*} [PseudoMetricSpace F]
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ}
    {α β K : ℝ≥0} (hβ0 : 0 < β) (hβα : β ≤ α) {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hf : HolderOnWith K α f (ball x₀ R)) :
    ∃ K' : ℝ≥0, HolderOnWith K' β f (ball x₀ R) :=
  holderOnWith_mono_exponent (D := 2 * R) hf hβ0 hβα fun x hx y hy ↦ by
    have h1 : dist x x₀ < R := mem_ball.mp hx
    have h2 : dist y x₀ < R := mem_ball.mp hy
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ R + R := add_le_add h1.le h2.le
      _ = 2 * R := by ring

private lemma exists_holderOnWith_smul_add_of_bdd {m : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} {β : ℝ≥0}
    {a b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u v : EuclideanSpace ℝ (Fin (m + 1)) → F}
    {Ma Mb Mu Mv : ℝ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    {Ka Kb Ku Kv : ℝ≥0}
    (ha_b : ∀ x ∈ ball x₀ R, |a x| ≤ Ma) (hb_b : ∀ x ∈ ball x₀ R, |b x| ≤ Mb)
    (hu_b : ∀ x ∈ ball x₀ R, ‖u x‖ ≤ Mu) (hv_b : ∀ x ∈ ball x₀ R, ‖v x‖ ≤ Mv)
    (ha_h : HolderOnWith Ka β a (ball x₀ R)) (hb_h : HolderOnWith Kb β b (ball x₀ R))
    (hu_h : HolderOnWith Ku β u (ball x₀ R)) (hv_h : HolderOnWith Kv β v (ball x₀ R)) :
    ∃ K : ℝ≥0, HolderOnWith K β (fun x ↦ a x • u x + b x • v x) (ball x₀ R) := by
  let C : ℝ := (Ka : ℝ) * Mu + Ma * (Ku : ℝ) + ((Kb : ℝ) * Mv + Mb * (Kv : ℝ))
  have hC : 0 ≤ C := by positivity
  refine ⟨Real.toNNReal C, fun x hx y hy ↦ ?_⟩
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal C hC, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
    ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  have hstep : ∀ {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {w : EuclideanSpace ℝ (Fin (m + 1)) → F} {Mc Mw : ℝ} {Kc Kw : ℝ≥0},
      0 ≤ Mc → 0 ≤ Mw →
      (∀ z ∈ ball x₀ R, |c z| ≤ Mc) → (∀ z ∈ ball x₀ R, ‖w z‖ ≤ Mw) →
      HolderOnWith Kc β c (ball x₀ R) → HolderOnWith Kw β w (ball x₀ R) →
      ‖c x • w x - c y • w y‖ ≤ ((Kc : ℝ) * Mw + Mc * (Kw : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
    intro c w Mc Mw Kc Kw hMc hMw hcb hwb hch hwh
    have h1 : ‖c x • w x - c y • w y‖ ≤ |c x - c y| * ‖w x‖ + |c y| * ‖w x - w y‖ := by
      have hsp : c x • w x - c y • w y = (c x - c y) • w x + c y • (w x - w y) := by
        rw [sub_smul, smul_sub]; abel
      rw [hsp]
      exact (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
    have hch_r : |c x - c y| ≤ (Kc : ℝ) * ‖x - y‖ ^ (β : ℝ) := by
      have h := hch x hx y hy
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
        ← ENNReal.ofReal_mul Kc.coe_nonneg] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    have hwh_r : ‖w x - w y‖ ≤ (Kw : ℝ) * ‖x - y‖ ^ (β : ℝ) := by
      have h := hwh x hx y hy
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
        ← ENNReal.ofReal_mul Kw.coe_nonneg] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    calc ‖c x • w x - c y • w y‖
        ≤ |c x - c y| * ‖w x‖ + |c y| * ‖w x - w y‖ := h1
      _ ≤ ((Kc : ℝ) * ‖x - y‖ ^ (β : ℝ)) * Mw + Mc * ((Kw : ℝ) * ‖x - y‖ ^ (β : ℝ)) :=
          add_le_add (mul_le_mul hch_r (hwb x hx) (norm_nonneg _) (by positivity))
            (mul_le_mul (hcb y hy) hwh_r (norm_nonneg _) hMc)
      _ = ((Kc : ℝ) * Mw + Mc * (Kw : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by ring
  have htri : ‖(a x • u x + b x • v x) - (a y • u y + b y • v y)‖ ≤
      ‖a x • u x - a y • u y‖ + ‖b x • v x - b y • v y‖ := by
    have hsp : (a x • u x + b x • v x) - (a y • u y + b y • v y) =
        (a x • u x - a y • u y) + (b x • v x - b y • v y) := by abel
    rw [hsp]; exact norm_add_le _ _
  calc ‖(a x • u x + b x • v x) - (a y • u y + b y • v y)‖
      ≤ ‖a x • u x - a y • u y‖ + ‖b x • v x - b y • v y‖ := htri
    _ ≤ ((Ka : ℝ) * Mu + Ma * (Ku : ℝ)) * ‖x - y‖ ^ (β : ℝ) +
          ((Kb : ℝ) * Mv + Mb * (Kv : ℝ)) * ‖x - y‖ ^ (β : ℝ) :=
        add_le_add (hstep hMa hMu ha_b hu_b ha_h hu_h) (hstep hMb hMv hb_b hv_b hb_h hv_h)
    _ = C * ‖x - y‖ ^ (β : ℝ) := by dsimp only [C]; ring

section HigherRegularity

open PaperLib.Analysis.NonlinearPotentialPDE

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instContRiem_NeumannRegularity :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

private lemma neumann_bc_of_global_c1 [T2Space M]
    {p lam : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {v : M → ℝ} (hv_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v))
    {p₀ : M} (hp₀ : p₀ ∈ (𝓡∂ (n + 1)).boundary M) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) v p₀) (unitOutwardNormal hp₀) = 0 := by
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨H, R, hR, hH_src, hH_0, hH_zero, hH_tgt, hH_cd, hHsymm_cd, hdet, hcomp_l, hcomp_r,
    hadj, heig_orth⟩ := exists_boundary_straightening hp₀
  obtain ⟨m_ρ, M_ρ, L_ρ, m_G, M_G, L_G, _, _, _, _, _, _, _, _,
    hmρ, hMρ, hLρ, hmG, hMG, hLG, hρ_b, hρ_l, hG_s, hG_e, hG_l, -⟩ :=
    exists_reflected_straightened_data p₀ hR hH_src hH_tgt hH_cd hHsymm_cd hdet
      hcomp_l hadj heig_orth
  obtain ⟨uRef, huRef_val, -, huRef_sol⟩ :=
    exists_boundary_chart_weakMetricPLaplace hp p₀ hR hH_src hH_zero hH_tgt hH_cd hHsymm_cd
      hdet hcomp_l hcomp_r hadj heig_orth heig
  have hρ_m : AEStronglyMeasurable (reflectedDensity (n := n) (M := M) p₀ H)
      (volume.restrict (ball (0 : E) R)) :=
    aesm_of_lip_ball hLρ fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [Real.norm_eq_abs] using hρ_l z₁ hz₁ z₂ hz₂
  have hG_m := aesm_of_lip_ball hLG hG_l
  obtain ⟨-, vRef, -, -, -, hvRef_cd, hvRef_ae, -, -⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen hp hR hmρ hMρ hLρ hmG hMG hLG hρ_m hG_m
      hρ_b hρ_l hG_s hG_e hG_l huRef_sol
  have hball4_sub : ball (0 : E) (R / 4) ⊆ ball (0 : E) (2 * R) := ball_subset_ball (by linarith)
  have hfold_cont : ContinuousOn (fun z : E ↦ v (φ.symm (H (foldHalfSpace z))))
      (ball (0 : E) (R / 4)) := by
    have h1 : ContinuousOn (H ∘ foldHalfSpace) (ball (0 : E) (R / 4)) :=
      (hH_cd.continuousOn.mono hball4_sub).comp
        lipschitzWith_foldHalfSpace.continuous.continuousOn
        fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_foldHalfSpace]; exact mem_ball_zero_iff.mp hz
    have h2 : MapsTo (H ∘ foldHalfSpace) (ball (0 : E) (R / 4)) φ.target := fun z hz ↦ by
      refine hH_tgt ⟨foldHalfSpace z, ⟨?_, ?_⟩, rfl⟩
      · change 0 ≤ foldHalfSpace z 0; rw [foldHalfSpace_apply_zero]; exact abs_nonneg _
      · rw [mem_closedBall_zero_iff, norm_foldHalfSpace]
        exact (mem_ball_zero_iff.mp hz).le.trans (by linarith)
    exact hv_c1.continuous.comp_continuousOn ((continuousOn_extChartAt_symm p₀).comp h1 h2)
  have hv_ae_eq : vRef =ᵐ[volume.restrict (ball (0 : E) (R / 4))]
      fun z ↦ v (φ.symm (H (foldHalfSpace z))) :=
    hvRef_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
      huRef_val)
  have hv_eq_all : EqOn vRef (fun z ↦ v (φ.symm (H (foldHalfSpace z)))) (ball (0 : E) (R / 4)) :=
    Measure.eqOn_open_of_ae_eq hv_ae_eq isOpen_ball hvRef_cd.continuousOn hfold_cont
  exact inner_mgradient_unitOutwardNormal_eq_zero_of_even hp₀ (by positivity : 0 < R / 4)
    (hball4_sub.trans (ball_subset_closedBall.trans hH_src)) hH_0
    (fun z hz ↦ hH_zero z (ball_subset_closedBall (hball4_sub hz)))
    ((hHsymm_cd.mono (image_mono hball4_sub)).of_le (by norm_num))
    (heig_orth 0 (mem_ball_self (by positivity)) (by simp))
    ((hvRef_cd.differentiableOn one_ne_zero 0 (mem_ball_self (by positivity))).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity))))
    (fun z hz ↦ by
      rw [hv_eq_all (reflectHalfSpaceCLM_mem_ball_iff.mpr hz), hv_eq_all hz]
      dsimp only
      rw [foldHalfSpace_reflectHalfSpaceCLM])
    (fun z ⟨hz0, hzB⟩ ↦ by rw [hv_eq_all hzB]; dsimp only; rw [foldHalfSpace_of_nonneg hz0])

private lemma interior_c2_c3_of_global_c1 [T2Space M]
    {p lam : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {v : M → ℝ} (hv_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v))
    {x : M} (hint : x ∉ (𝓡∂ (n + 1)).boundary M) (hgrad : mgradient (𝓡∂ (n + 1)) v x ≠ 0) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x ∧
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x) ∧
      ((v x ≠ 0 ∨ 2 ≤ p) → ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 3 v x) := by
  let φ := extChartAt (𝓡∂ (n + 1)) x
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let y₀ : E := φ x
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := exists_closedBall_subset_extChartAt_target_of_notMem_boundary hint
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hR_lt : R < R₀ := half_lt_self hR₀
  have hcb_R : closedBall y₀ R ⊆ φ.target := (closedBall_subset_closedBall hR_lt.le).trans hR₀_sub
  have hball_R₀ : ball y₀ R₀ ⊆ φ.target := ball_subset_closedBall.trans hR₀_sub
  let ρ : E → ℝ := fun y ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x (φ.symm y)
  let G : E → (E →L[ℝ] E) := chartMetricOp (n := n) (M := M) x
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩ :=
    exists_uniformBounds_chartMetric (n := n) (M := M) x (isCompact_closedBall y₀ R) hcb_R
  have hρ_cd3 : ContDiffOn ℝ 3 ρ (ball y₀ R₀) :=
    ((contDiffOn_chartVolumeDensity_comp_symm (n := n) (M := M) x).mono hball_R₀).of_le (by simp)
  have hG_cd3 : ContDiffOn ℝ 3 G (ball y₀ R₀) :=
    ((contDiffOn_chartMetricOp (n := n) (M := M) x).mono hball_R₀).of_le (by simp)
  obtain ⟨L_ρ, hLρ, hρ_db, hρ_l⟩ := exists_lip_of_contDiffOn_one_closedBall hR hR_lt
    (hρ_cd3.of_le (by norm_num))
  obtain ⟨L_G, hLG, hG_db, hG_l⟩ := exists_lip_of_contDiffOn_one_closedBall hR hR_lt
    (hG_cd3.of_le (by norm_num))
  obtain ⟨L_dρ, hLdρ, -, hdρ_l⟩ := exists_lip_of_contDiffOn_one_closedBall hR hR_lt
    (hρ_cd3.fderiv_of_isOpen (m := 1) isOpen_ball
      (by change ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ); exact_mod_cast (by decide : 1 + 1 ≤ 3)))
  obtain ⟨L_dG, hLdG, -, hdG_l⟩ := exists_lip_of_contDiffOn_one_closedBall hR hR_lt
    (hG_cd3.fderiv_of_isOpen (m := 1) isOpen_ball
      (by change ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ); exact_mod_cast (by decide : 1 + 1 ≤ 3)))
  obtain ⟨uW, huW_val, -, huW_sol⟩ := exists_interior_chart_weakMetricPLaplace hp x hcb_R heig
  obtain ⟨α, vE, Kg, hα0, hα1, hvE_cd, hvE_ae, hgvE_ae, hgvE_h⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen hp hR hmρ hMρ hLρ hmG hMG hLG
      (aesm_of_lip_ball hLρ hρ_l) (aesm_of_lip_ball hLG hG_l)
      (fun y hy ↦ hρ_b y (ball_subset_closedBall hy))
      (fun y₁ hy₁ y₂ hy₂ ↦ by simpa only [Real.norm_eq_abs] using hρ_l y₁ hy₁ y₂ hy₂)
      (fun y _ ↦ chartMetricOp_isSymmetric (n := n) (M := M) x y)
      (fun y hy ↦ hG_e y (ball_subset_closedBall hy)) hG_l huW_sol
  have hv_cont_b4 : ContinuousOn (fun y ↦ v (φ.symm y)) (ball y₀ (R / 4)) :=
    hv_c1.continuous.comp_continuousOn ((continuousOn_extChartAt_symm x).mono
      ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_R)))
  have hvE_eq : EqOn vE (fun y ↦ v (φ.symm y)) (ball y₀ (R / 4)) :=
    Measure.eqOn_open_of_ae_eq
      (hvE_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
        huW_val)) isOpen_ball hvE_cd.continuousOn hv_cont_b4
  have hv_ev_x : v =ᶠ[𝓝 x] vE ∘ φ := by
    have hU : φ.source ∩ φ ⁻¹' ball y₀ (R / 4) ∈ 𝓝 x :=
      (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source x, mem_ball_self (by positivity)⟩
    filter_upwards [hU] with z hz
    change v z = vE (φ z)
    rw [hvE_eq hz.2]; dsimp only; rw [φ.left_inv hz.1]
  have hgvE_y₀_ne : ∇ vE y₀ ≠ 0 := by
    intro h0
    have hcov := chartCovec_mgradient_eq_gradient x (mem_extChartAt_source x)
      ((hvE_cd.differentiableOn one_ne_zero y₀ (mem_ball_self (by positivity))).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))) hv_ev_x
    rw [h0] at hcov
    exact hgrad (chartCovec_injective x (mem_extChartAt_source x)
      (hcov.trans (chartCovec_zero x x).symm))
  have hc₀_pos : 0 < ‖∇ vE y₀‖ / 2 := half_pos (norm_pos_iff.mpr hgvE_y₀_ne)
  have hgvE_cont4 : ContinuousOn (∇ vE) (ball y₀ (R / 4)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hnhds_g : {y : E | ‖∇ vE y₀‖ / 2 < ‖∇ vE y‖} ∈ 𝓝 y₀ :=
    (continuous_norm.continuousAt.comp (hgvE_cont4.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity))))).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (half_lt_self (norm_pos_iff.mpr hgvE_y₀_ne)))
  obtain ⟨r_nz, hr_nz, hr_nz_sub⟩ := Metric.mem_nhds_iff.mp hnhds_g
  let r₀ : ℝ := min (R / 8) r_nz
  have hr₀ : 0 < r₀ := lt_min (by positivity) hr_nz
  have hr₀_lt4 : r₀ < R / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_leR : r₀ ≤ R := hr₀_lt4.le.trans (by linarith)
  obtain ⟨M_g0, hMg0⟩ := (isCompact_closedBall y₀ r₀).exists_bound_of_continuousOn
    (hgvE_cont4.mono (closedBall_subset_ball hr₀_lt4))
  let c₀ : ℝ := ‖∇ vE y₀‖ / 2
  let M_v : ℝ := max M_g0 c₀
  have hgv_b : ∀ y ∈ ball y₀ r₀, c₀ ≤ ‖∇ vE y‖ ∧ ‖∇ vE y‖ ≤ M_v := fun y hy ↦
    ⟨(hr_nz_sub (ball_subset_ball (min_le_right _ _) hy)).le,
      (hMg0 y (ball_subset_closedBall hy)).trans (le_max_left _ _)⟩
  let βr : ℝ := min α ((p - 1) / 2)
  have hβr0 : 0 < βr := lt_min hα0 (half_pos (sub_pos.mpr hp))
  have hβr1 : βr < 1 := (min_le_left _ _).trans_lt hα1
  let β : ℝ≥0 := Real.toNNReal βr
  have hβ0 : 0 < β := Real.toNNReal_pos.mpr hβr0
  have hβ1 : β < 1 := by exact_mod_cast (by rwa [Real.coe_toNNReal βr hβr0.le] : (β : ℝ) < 1)
  have hβ_le_α : β ≤ Real.toNNReal α := Real.toNNReal_le_toNNReal (min_le_left _ _)
  have hβ_le_p1 : (β : ℝ) ≤ p - 1 := by
    rw [Real.coe_toNNReal βr hβr0.le]
    exact (min_le_right _ _).trans (by linarith)
  obtain ⟨K_dρ, hK_dρ⟩ := exists_holderOnWith_of_lip_ball hr₀ hLdρ
    (fun y₁ hy₁ y₂ hy₂ ↦ hdρ_l y₁ (ball_subset_ball hr₀_leR hy₁) y₂ (ball_subset_ball hr₀_leR hy₂))
    hβ1.le
  obtain ⟨K_dG, hK_dG⟩ := exists_holderOnWith_of_lip_ball hr₀ hLdG
    (fun y₁ hy₁ y₂ hy₂ ↦ hdG_l y₁ (ball_subset_ball hr₀_leR hy₁) y₂ (ball_subset_ball hr₀_leR hy₂))
    hβ1.le
  let f : E → ℝ := fun y ↦ lam * ρ y * signedPower p (vE y)
  obtain ⟨L_vE, hLvE, -, hvE_lip⟩ := exists_lip_of_contDiffOn_one_closedBall hr₀ hr₀_lt4 hvE_cd
  obtain ⟨M_v0, hMv0⟩ := (isCompact_closedBall y₀ r₀).exists_bound_of_continuousOn
    (hvE_cd.continuousOn.mono (closedBall_subset_ball hr₀_lt4))
  let M_val : ℝ := max M_v0 0
  have hMval : 0 ≤ M_val := le_max_right M_v0 0
  have hMρ_nn : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hvE_bd : ∀ y ∈ ball y₀ r₀, |vE y| ≤ M_val := fun y hy ↦ by
    simpa only [Real.norm_eq_abs] using (hMv0 y (ball_subset_closedBall hy)).trans (le_max_left _ _)
  obtain ⟨K_sp, hK_sp⟩ := holderOnWith_signedPower_comp_ball hp hMval hLvE hβ0
    (by exact_mod_cast hβ1.le) hβ_le_p1 hvE_bd
    (fun y₁ hy₁ y₂ hy₂ ↦ by simpa only [Real.norm_eq_abs] using hvE_lip y₁ hy₁ y₂ hy₂)
  obtain ⟨K_lρ, hK_lρ⟩ := exists_holderOnWith_of_lip_ball hr₀ (mul_nonneg (abs_nonneg lam) hLρ)
    (f := fun y ↦ lam * ρ y) (fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using hρ_l y₁ (ball_subset_ball hr₀_leR hy₁)
          y₂ (ball_subset_ball hr₀_leR hy₂)) (abs_nonneg lam)).trans_eq (mul_assoc _ _ _).symm)
    hβ1.le
  have hM_lρ : ∀ y ∈ ball y₀ r₀, |lam * ρ y| ≤ |lam| * M_ρ := fun y hy ↦ by
    have hycb : y ∈ closedBall y₀ R := ball_subset_closedBall (ball_subset_ball hr₀_leR hy)
    rw [abs_mul, abs_of_pos (hmρ.trans_le (hρ_b y hycb).1)]
    exact mul_le_mul_of_nonneg_left (hρ_b y hycb).2 (abs_nonneg lam)
  have hM_sp : ∀ y ∈ ball y₀ r₀, |signedPower p (vE y)| ≤ M_val ^ (p - 1) := fun y hy ↦ by
    rw [abs_signedPower hp]
    exact Real.rpow_le_rpow (abs_nonneg _) (hvE_bd y hy) (sub_pos.mpr hp).le
  obtain ⟨K_f, hK_f⟩ := holderOnWith_mul_of_bdd (by positivity : 0 ≤ |lam| * M_ρ)
    (by positivity : 0 ≤ M_val ^ (p - 1)) hM_lρ hM_sp hK_lρ hK_sp
  have hf_bd : ∀ y ∈ ball y₀ r₀, |f y| ≤ |lam| * M_ρ * M_val ^ (p - 1) := fun y hy ↦ by
    dsimp only [f]; rw [abs_mul]
    exact mul_le_mul (hM_lρ y hy) (hM_sp y hy) (abs_nonneg _) (by positivity)
  obtain ⟨K_gvβ, hgv_hβ⟩ := exists_holderOnWith_mono_ball hβ0 hβ_le_α
    (hgvE_h.mono (ball_subset_ball hr₀_lt4.le))
  have hvE_sol : ∀ ψ : 𝓓(⟨ball y₀ r₀, isOpen_ball⟩, ℝ),
      ∫ y in ball y₀ r₀, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ vE y),
        ∇ (ψ : E → ℝ) y⟫_ℝ = ∫ y in ball y₀ r₀, f y * ψ y :=
    weakMetricPLaplace_of_W1p_ae_eq hr₀_leR huW_sol
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₀_lt4.le) hvE_ae)
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₀_lt4.le) hgvE_ae)
  have hsch := TauCeti.PDE.contDiffOn_two_and_div_eq_of_weakMetricPLaplace hp
    (half_pos hr₀) (half_lt_self hr₀) hβ0 hβ1 hmρ hMρ hLρ hmG hMG hLG hc₀_pos (le_max_right _ _)
    (by positivity : 0 ≤ |lam| * M_ρ * M_val ^ (p - 1))
    ((hρ_cd3.mono (ball_subset_ball (hr₀_leR.trans hR_lt.le))).of_le (by norm_num))
    ((hG_cd3.mono (ball_subset_ball (hr₀_leR.trans hR_lt.le))).of_le (by norm_num))
    (fun y hy ↦ hρ_b y (ball_subset_closedBall (ball_subset_ball hr₀_leR hy)))
    (fun y _ ↦ chartMetricOp_isSymmetric (n := n) (M := M) x y)
    (fun y hy ↦ hG_e y (ball_subset_closedBall (ball_subset_ball hr₀_leR hy)))
    (fun y hy ↦ hρ_db y (ball_subset_ball hr₀_leR hy))
    (fun y hy ↦ hG_db y (ball_subset_ball hr₀_leR hy))
    hK_dρ hK_dG hf_bd hK_f (hvE_cd.mono (ball_subset_ball hr₀_lt4.le)) hgv_b hgv_hβ hvE_sol
  obtain ⟨hvE_cd2, ⟨K_Hv, hHv_h⟩, hdiv_eq⟩ := hsch
  have hv_cd2 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x := by
    have h1 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 (vE ∘ φ) x :=
      (hvE_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀)))).contMDiffAt.comp x
        (contMDiffAt_extChartAt (I := 𝓡∂ (n + 1)) (n := 2) (x := x))
    exact h1.congr_of_eventuallyEq hv_ev_x
  have hpde : pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x) := by
    refine pLaplaceBeltrami_eq_of_chart_div_eq x (mem_extChartAt_source x) hint hv_cd2 hgrad
      hv_ev_x (hvE_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀)))) ?_
    have h1 := hdiv_eq y₀ (mem_ball_self (half_pos hr₀))
    dsimp only [f, ρ, G] at h1
    rw [hvE_eq (mem_ball_self (by positivity))] at h1
    dsimp only [y₀] at h1
    rw [φ.left_inv (mem_extChartAt_source x)] at h1
    dsimp only [φ] at h1
    linarith
  refine ⟨hv_cd2, hpde, fun hreg ↦ ?_⟩
  have hreg_E : vE y₀ ≠ 0 ∨ 2 ≤ p := by
    rw [hvE_eq (mem_ball_self (by positivity))]
    dsimp only [y₀]
    rwa [φ.left_inv (mem_extChartAt_source x)]
  obtain ⟨r₂, γ, K_dsp, hr₂, hr₂_le, hγ0, hγ1, hsp_cd1, hsp_fdh⟩ :=
    TauCeti.PDE.exists_contDiffOn_one_holder_fderiv_signedPower_comp hp (half_pos hr₀) hβ0 hβ1
      (hvE_cd2.of_le (by norm_num)) (hgv_hβ.mono (ball_subset_ball (half_le_self hr₀.le))) hreg_E
  let r₃ : ℝ := r₂ / 2
  have hr₃ : 0 < r₃ := half_pos hr₂
  have hr₃_lt2 : r₃ < r₂ := half_lt_self hr₂
  have hr₃_le1 : r₃ ≤ r₀ / 2 := hr₃_lt2.le.trans hr₂_le
  have hr₃_leR : r₃ ≤ R := (hr₃_le1.trans (half_le_self hr₀.le)).trans hr₀_leR
  let δ : ℝ≥0 := min β γ
  have hδ0 : 0 < δ := lt_min hβ0 hγ0
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hβ1
  have hf_cd1 : ContDiffOn ℝ 1 f (ball y₀ r₃) :=
    ((contDiffOn_const.mul ((hρ_cd3.mono (ball_subset_ball
      (hr₃_leR.trans hR_lt.le))).of_le (by norm_num))).mul
      (hsp_cd1.mono (ball_subset_ball hr₃_lt2.le)))
  have hfd_f_eq : EqOn (fderiv ℝ f) (fun y ↦
      signedPower p (vE y) • fderiv ℝ (fun z ↦ lam * ρ z) y +
      (lam * ρ y) • fderiv ℝ (fun z ↦ signedPower p (vE z)) y) (ball y₀ r₃) := fun y hy ↦ by
    have hd1 : DifferentiableAt ℝ (fun z ↦ lam * ρ z) y :=
      (((hρ_cd3.mono (ball_subset_ball (hr₃_leR.trans hR_lt.le))).differentiableOn
        (by norm_num) y hy).differentiableAt (isOpen_ball.mem_nhds hy)).const_mul lam
    have hd2 : DifferentiableAt ℝ (fun z ↦ signedPower p (vE z)) y :=
      (hsp_cd1.differentiableOn one_ne_zero y (ball_subset_ball hr₃_lt2.le hy)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hr₃_lt2.le hy))
    exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv.trans (add_comm _ _)
  obtain ⟨M_dsp, hMdsp⟩ := (isCompact_closedBall y₀ r₃).exists_bound_of_continuousOn
    ((hsp_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
      (closedBall_subset_ball hr₃_lt2))
  obtain ⟨K_dlρ, hK_dlρ⟩ := exists_holderOnWith_of_lip_ball hr₃ (mul_nonneg (abs_nonneg lam) hLdρ)
    (f := fderiv ℝ (fun z ↦ lam * ρ z)) (fun y₁ hy₁ y₂ hy₂ ↦ by
      have hd : ∀ y ∈ ball y₀ r₃, fderiv ℝ (fun z ↦ lam * ρ z) y = lam • fderiv ℝ ρ y := fun y hy ↦
        (((hρ_cd3.mono (ball_subset_ball (hr₃_leR.trans hR_lt.le))).differentiableOn
          (by norm_num) y hy).differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt.const_mul
          lam |>.fderiv
      rw [hd y₁ hy₁, hd y₂ hy₂, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left
        (hdρ_l y₁ (ball_subset_ball hr₃_leR hy₁) y₂ (ball_subset_ball hr₃_leR hy₂))
        (abs_nonneg lam)).trans_eq (mul_assoc _ _ _).symm) hδ1.le
  obtain ⟨K_sp_δ, hK_sp_δ⟩ := exists_holderOnWith_mono_ball hδ0 (min_le_left β γ)
    (hK_sp.mono (ball_subset_ball (hr₃_le1.trans (half_le_self hr₀.le))))
  obtain ⟨K_lρ_δ, hK_lρ_δ⟩ := exists_holderOnWith_mono_ball hδ0 (min_le_left β γ)
    (hK_lρ.mono (ball_subset_ball (hr₃_le1.trans (half_le_self hr₀.le))))
  obtain ⟨K_dsp_δ, hK_dsp_δ⟩ := exists_holderOnWith_mono_ball hδ0 (min_le_right β γ)
    (hsp_fdh.mono (ball_subset_ball hr₃_lt2.le))
  obtain ⟨K_df0, hK_df0⟩ := exists_holderOnWith_smul_add_of_bdd (x₀ := y₀) (R := r₃) (β := δ)
    (by positivity : 0 ≤ M_val ^ (p - 1)) (by positivity : 0 ≤ |lam| * M_ρ)
    (mul_nonneg (abs_nonneg lam) hLρ) (le_max_right M_dsp 0)
    (fun y hy ↦ hM_sp y (ball_subset_ball (hr₃_le1.trans (half_le_self hr₀.le)) hy))
    (fun y hy ↦ hM_lρ y (ball_subset_ball (hr₃_le1.trans (half_le_self hr₀.le)) hy))
    (fun y hy ↦ by
      have hd : fderiv ℝ (fun z ↦ lam * ρ z) y = lam • fderiv ℝ ρ y :=
        (((hρ_cd3.mono (ball_subset_ball (hr₃_leR.trans hR_lt.le))).differentiableOn
          (by norm_num) y hy).differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt.const_mul
          lam |>.fderiv
      rw [hd, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hρ_db y (ball_subset_ball hr₃_leR hy)) (abs_nonneg lam))
    (fun y hy ↦ (hMdsp y (ball_subset_closedBall hy)).trans (le_max_left _ _))
    hK_sp_δ hK_lρ_δ hK_dlρ hK_dsp_δ
  have hK_df : HolderOnWith K_df0 δ (fderiv ℝ f) (ball y₀ r₃) := fun y₁ hy₁ y₂ hy₂ ↦ by
    rw [hfd_f_eq hy₁, hfd_f_eq hy₂]; exact hK_df0 y₁ hy₁ y₂ hy₂
  obtain ⟨K_Hv_δ, hHv_δ⟩ := exists_holderOnWith_mono_ball hδ0 (min_le_left β γ)
    (hHv_h.mono (ball_subset_ball hr₃_le1))
  have hvE_sol3 : ∀ ψ : 𝓓(⟨ball y₀ r₃, isOpen_ball⟩, ℝ),
      ∫ y in ball y₀ r₃, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ vE y),
        ∇ (ψ : E → ℝ) y⟫_ℝ = ∫ y in ball y₀ r₃, f y * ψ y :=
    weakMetricPLaplace_of_W1p_ae_eq hr₃_leR huW_sol
      (ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (hr₃_le1.trans ((half_le_self hr₀.le).trans hr₀_lt4.le))) hvE_ae)
      (ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (hr₃_le1.trans ((half_le_self hr₀.le).trans hr₀_lt4.le))) hgvE_ae)
  have hvE_cd3 : ContDiffAt ℝ 3 vE y₀ :=
    TauCeti.PDE.contDiffAt_three_of_weakMetricPLaplace hp hr₃ hδ0 hδ1 hmρ hMρ hmG hMG
      hc₀_pos (le_max_right _ _)
      (hρ_cd3.mono (ball_subset_ball (hr₃_leR.trans hR_lt.le)))
      (hG_cd3.mono (ball_subset_ball (hr₃_leR.trans hR_lt.le)))
      (fun y hy ↦ hρ_b y (ball_subset_closedBall (ball_subset_ball hr₃_leR hy)))
      (fun y _ ↦ chartMetricOp_isSymmetric (n := n) (M := M) x y)
      (fun y hy ↦ hG_e y (ball_subset_closedBall (ball_subset_ball hr₃_leR hy)))
      hf_cd1 hK_df (hvE_cd2.mono (ball_subset_ball hr₃_le1))
      (fun y hy ↦ hgv_b y (ball_subset_ball (hr₃_le1.trans (half_le_self hr₀.le)) hy))
      hHv_δ hvE_sol3
  exact (hvE_cd3.contMDiffAt.comp x (contMDiffAt_extChartAt (I := 𝓡∂ (n + 1)) (n := 3) (x := x))
    ).congr_of_eventuallyEq hv_ev_x

private lemma boundary_c2_of_global_c1 [T2Space M]
    {p lam : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {v : M → ℝ} (hv_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v)
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v))
    (hint_pde : ∀ x : M, x ∉ (𝓡∂ (n + 1)).boundary M → mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x))
    {p₀ : M} (hp₀ : p₀ ∈ (𝓡∂ (n + 1)).boundary M) (hgrad : mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v p₀ ∧
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v p₀ = -lam * signedPower p (v p₀) := by
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨H, R, hR, hH_src, hH_0, hH_zero, hH_tgt, hH_cd, hHsymm_cd, hdet, hcomp_l, hcomp_r,
    hadj, heig_orth⟩ := exists_boundary_straightening hp₀
  obtain ⟨m_ρ, M_ρ, L_ρ, m_G, M_G, L_G, dρ, dG, ρExt, GExt, K_dρ, K_dG, K_ρExt, K_GExt,
    hmρ, hMρ, hLρ, hmG, hMG, hLG, hρ_b, hρ_l, hG_s, hG_e, hG_l, htang_raw,
    hρExt_cd, hGExt_cd, hρExt_db, hGExt_db, hρExt_dl, hGExt_dl, hρExt_eq, hGExt_eq⟩ :=
    exists_reflected_straightened_data p₀ hR hH_src hH_tgt hH_cd hHsymm_cd hdet
      hcomp_l hadj heig_orth
  obtain ⟨uRef, huRef_val, -, huRef_sol⟩ :=
    exists_boundary_chart_weakMetricPLaplace hp p₀ hR hH_src hH_zero hH_tgt hH_cd hHsymm_cd
      hdet hcomp_l hcomp_r hadj heig_orth heig
  let ρRef := reflectedDensity (n := n) (M := M) p₀ H
  let GRef := reflectedMetricOp (n := n) (M := M) p₀ H
  have hρ_m : AEStronglyMeasurable ρRef (volume.restrict (ball 0 R)) :=
    aesm_of_lip_ball hLρ fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [Real.norm_eq_abs] using hρ_l z₁ hz₁ z₂ hz₂
  have hG_m : AEStronglyMeasurable GRef (volume.restrict (ball 0 R)) := aesm_of_lip_ball hLG hG_l
  obtain ⟨α, vRef, Kg, hα0, hα1, hvRef_cd, hvRef_ae, hgvRef_ae, hgvRef_h⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen hp hR hmρ hMρ hLρ hmG hMG hLG hρ_m hG_m
      hρ_b hρ_l hG_s hG_e hG_l huRef_sol
  have hball4_sub : ball (0 : E) (R / 4) ⊆ ball (0 : E) (2 * R) := ball_subset_ball (by linarith)
  have hball4_src : ball (0 : E) (R / 4) ⊆ H.source :=
    hball4_sub.trans (ball_subset_closedBall.trans hH_src)
  have hfold_cont : ContinuousOn (fun z : E ↦ v (φ.symm (H (foldHalfSpace z))))
      (ball (0 : E) (R / 4)) := by
    have h1 : ContinuousOn (H ∘ foldHalfSpace) (ball (0 : E) (R / 4)) :=
      (hH_cd.continuousOn.mono hball4_sub).comp
        lipschitzWith_foldHalfSpace.continuous.continuousOn
        fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_foldHalfSpace]; exact mem_ball_zero_iff.mp hz
    have h2 : MapsTo (H ∘ foldHalfSpace) (ball (0 : E) (R / 4)) φ.target := fun z hz ↦ by
      refine hH_tgt ⟨foldHalfSpace z, ⟨?_, ?_⟩, rfl⟩
      · change 0 ≤ foldHalfSpace z 0; rw [foldHalfSpace_apply_zero]; exact abs_nonneg _
      · rw [mem_closedBall_zero_iff, norm_foldHalfSpace]
        exact (mem_ball_zero_iff.mp hz).le.trans (by linarith)
    exact hv_c1.continuous.comp_continuousOn ((continuousOn_extChartAt_symm p₀).comp h1 h2)
  have hv_eq_all : EqOn vRef (fun z ↦ v (φ.symm (H (foldHalfSpace z)))) (ball (0 : E) (R / 4)) :=
    Measure.eqOn_open_of_ae_eq
      (hvRef_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
        huRef_val)) isOpen_ball hvRef_cd.continuousOn hfold_cont
  have hv_ev_p₀ : v =ᶠ[𝓝 p₀] (vRef ∘ H.symm) ∘ φ := by
    have hH_open4 : IsOpen (H '' ball (0 : E) (R / 4)) :=
      H.isOpen_image_of_subset_source isOpen_ball hball4_src
    filter_upwards [(isOpen_extChartAt_preimage' p₀ hH_open4).mem_nhds
      ⟨mem_extChartAt_source p₀, ⟨0, mem_ball_self (by positivity), hH_0⟩⟩] with x hx
    obtain ⟨z, hzB, hzEq⟩ := hx.2
    have hx0 : 0 ≤ (φ x) 0 := by
      have hm := extChartAt_target_subset_range p₀ (φ.map_source hx.1)
      rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hm
    have hz0 : 0 ≤ z 0 := by
      rw [← hH_zero z (ball_subset_closedBall (hball4_sub hzB)), hzEq]; exact hx0
    change v x = vRef (H.symm (φ x))
    rw [← hzEq, H.left_inv (hball4_src hzB), hv_eq_all hzB]
    dsimp only
    rw [foldHalfSpace_of_nonneg hz0, hzEq, φ.left_inv hx.1]
  have hgvRef_0_ne : ∇ vRef 0 ≠ 0 := by
    intro h0
    have hHsymm_d0 : DifferentiableAt ℝ H.symm (H 0) :=
      (hHsymm_cd.differentiableOn (by norm_num) (H 0) ⟨0, mem_ball_self (by positivity), rfl⟩
        ).differentiableAt ((H.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans hH_src)).mem_nhds ⟨0, mem_ball_self (by positivity), rfl⟩)
    have hvRef_d0 : DifferentiableAt ℝ vRef 0 :=
      (hvRef_cd.differentiableOn one_ne_zero 0 (mem_ball_self (by positivity))).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hcomp_d : HasFDerivAt (vRef ∘ H.symm)
        ((fderiv ℝ vRef 0).comp (fderiv ℝ H.symm (H 0))) (φ p₀) := by
      rw [← hH_0]
      have h1 : HasFDerivAt vRef (fderiv ℝ vRef 0) (H.symm (H 0)) := by
        rw [H.left_inv (hball4_src (mem_ball_self (by positivity)))]; exact hvRef_d0.hasFDerivAt
      exact h1.comp (H 0) hHsymm_d0.hasFDerivAt
    have hcov := chartCovec_mgradient_eq_gradient p₀ (mem_extChartAt_source p₀)
      hcomp_d.differentiableAt hv_ev_p₀
    have hgrad0 : ∇ (vRef ∘ H.symm) (φ p₀) = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hcomp_d.fderiv, ContinuousLinearMap.comp_apply,
        ← inner_gradient_left, h0, inner_zero_left, inner_zero_left]
    rw [hgrad0] at hcov
    exact hgrad (chartCovec_injective p₀ (mem_extChartAt_source p₀)
      (hcov.trans (chartCovec_zero p₀ p₀).symm))
  have hc₀_pos : 0 < ‖∇ vRef 0‖ / 2 := half_pos (norm_pos_iff.mpr hgvRef_0_ne)
  have hgvRef_cont4 : ContinuousOn (∇ vRef) (ball (0 : E) (R / 4)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hvRef_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hnhds_g : {z : E | ‖∇ vRef 0‖ / 2 < ‖∇ vRef z‖} ∈ 𝓝 (0 : E) :=
    (continuous_norm.continuousAt.comp (hgvRef_cont4.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity))))).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (half_lt_self (norm_pos_iff.mpr hgvRef_0_ne)))
  obtain ⟨r_nz, hr_nz, hr_nz_sub⟩ := Metric.mem_nhds_iff.mp hnhds_g
  let r₀ : ℝ := min (R / 8) r_nz
  have hr₀ : 0 < r₀ := lt_min (by positivity) hr_nz
  have hr₀_lt4 : r₀ < R / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_le2 : r₀ ≤ R / 2 := hr₀_lt4.le.trans (by linarith)
  have hr₀_leR : r₀ ≤ R := hr₀_le2.trans (half_le_self hR.le)
  obtain ⟨M_g0, hMg0⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn
    (hgvRef_cont4.mono (closedBall_subset_ball hr₀_lt4))
  let c₀ : ℝ := ‖∇ vRef 0‖ / 2
  let M_v : ℝ := max M_g0 c₀
  have hgv_b : ∀ z ∈ ball (0 : E) r₀, c₀ ≤ ‖∇ vRef z‖ ∧ ‖∇ vRef z‖ ≤ M_v := fun z hz ↦
    ⟨(hr_nz_sub (ball_subset_ball (min_le_right _ _) hz)).le,
      (hMg0 z (ball_subset_closedBall hz)).trans (le_max_left _ _)⟩
  let βr : ℝ := min α ((p - 1) / 2)
  have hβr0 : 0 < βr := lt_min hα0 (half_pos (sub_pos.mpr hp))
  have hβr1 : βr < 1 := (min_le_left _ _).trans_lt hα1
  let β : ℝ≥0 := Real.toNNReal βr
  have hβ0 : 0 < β := Real.toNNReal_pos.mpr hβr0
  have hβ1 : β < 1 := by exact_mod_cast (by rwa [Real.coe_toNNReal βr hβr0.le] : (β : ℝ) < 1)
  have hβ_le_α : β ≤ Real.toNNReal α := Real.toNNReal_le_toNNReal (min_le_left _ _)
  have hβ_le_p1 : (β : ℝ) ≤ p - 1 := by
    rw [Real.coe_toNNReal βr hβr0.le]; exact (min_le_right _ _).trans (by linarith)
  obtain ⟨K_ρ, hK_ρ⟩ := exists_holderOnWith_of_lip_ball hr₀ hLρ (f := ρRef)
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [Real.norm_eq_abs] using hρ_l z₁ (ball_subset_ball hr₀_leR hz₁)
        z₂ (ball_subset_ball hr₀_leR hz₂)) hβ1.le
  obtain ⟨K_G, hK_G⟩ := exists_holderOnWith_of_lip_ball hr₀ hLG (f := GRef)
    (fun z₁ hz₁ z₂ hz₂ ↦ hG_l z₁ (ball_subset_ball hr₀_leR hz₁) z₂ (ball_subset_ball hr₀_leR hz₂))
    hβ1.le
  let f : E → ℝ := fun z ↦ lam * ρRef z * signedPower p (vRef z)
  obtain ⟨L_vR, hLvR, -, hvR_lip⟩ := exists_lip_of_contDiffOn_one_closedBall hr₀ hr₀_lt4 hvRef_cd
  obtain ⟨M_v0, hMv0⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn
    (hvRef_cd.continuousOn.mono (closedBall_subset_ball hr₀_lt4))
  let M_val : ℝ := max M_v0 0
  have hMval : 0 ≤ M_val := le_max_right M_v0 0
  have hMρ_nn : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hvR_bd : ∀ z ∈ ball (0 : E) r₀, |vRef z| ≤ M_val := fun z hz ↦ by
    simpa only [Real.norm_eq_abs] using (hMv0 z (ball_subset_closedBall hz)).trans (le_max_left _ _)
  obtain ⟨K_sp, hK_sp⟩ := holderOnWith_signedPower_comp_ball hp hMval hLvR hβ0
    (by exact_mod_cast hβ1.le) hβ_le_p1 hvR_bd
    (fun z₁ hz₁ z₂ hz₂ ↦ by simpa only [Real.norm_eq_abs] using hvR_lip z₁ hz₁ z₂ hz₂)
  obtain ⟨K_lρ, hK_lρ⟩ := exists_holderOnWith_of_lip_ball hr₀ (mul_nonneg (abs_nonneg lam) hLρ)
    (f := fun z ↦ lam * ρRef z) (fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (hρ_l z₁ (ball_subset_ball hr₀_leR hz₁) z₂ (ball_subset_ball hr₀_leR hz₂))
        (abs_nonneg lam)).trans_eq (mul_assoc _ _ _).symm)
    hβ1.le
  have hM_lρ : ∀ z ∈ ball (0 : E) r₀, |lam * ρRef z| ≤ |lam| * M_ρ := fun z hz ↦ by
    rw [abs_mul, abs_of_pos (hmρ.trans_le (hρ_b z (ball_subset_ball hr₀_leR hz)).1)]
    exact mul_le_mul_of_nonneg_left (hρ_b z (ball_subset_ball hr₀_leR hz)).2 (abs_nonneg lam)
  have hM_sp : ∀ z ∈ ball (0 : E) r₀, |signedPower p (vRef z)| ≤ M_val ^ (p - 1) := fun z hz ↦ by
    rw [abs_signedPower hp]
    exact Real.rpow_le_rpow (abs_nonneg _) (hvR_bd z hz) (sub_pos.mpr hp).le
  obtain ⟨K_f, hK_f⟩ := holderOnWith_mul_of_bdd (by positivity : 0 ≤ |lam| * M_ρ)
    (by positivity : 0 ≤ M_val ^ (p - 1)) hM_lρ hM_sp hK_lρ hK_sp
  have hf_bd : ∀ z ∈ ball (0 : E) r₀, |f z| ≤ |lam| * M_ρ * M_val ^ (p - 1) := fun z hz ↦ by
    dsimp only [f]; rw [abs_mul]
    exact mul_le_mul (hM_lρ z hz) (hM_sp z hz) (abs_nonneg _) (by positivity)
  obtain ⟨K_gvβ, hgv_hβ⟩ := exists_holderOnWith_mono_ball hβ0 hβ_le_α
    (hgvRef_h.mono (ball_subset_ball hr₀_lt4.le))
  have hvRef_sol : ∀ ψ : 𝓓(⟨ball (0 : E) r₀, isOpen_ball⟩, ℝ),
      ∫ z in ball (0 : E) r₀, ⟪ρRef z • TauCeti.PDE.metricPLaplaceVec p (GRef z) (∇ vRef z),
        ∇ (ψ : E → ℝ) z⟫_ℝ = ∫ z in ball (0 : E) r₀, f z * ψ z :=
    weakMetricPLaplace_of_W1p_ae_eq hr₀_leR huRef_sol
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₀_lt4.le) hvRef_ae)
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₀_lt4.le) hgvRef_ae)
  obtain ⟨K_dρE, hρExt_dh⟩ := exists_holderOnWith_mono_ball hβ0 hβ1.le
    ((hρExt_dl.mono (ball_subset_ball hr₀_le2)).holderOnWith)
  obtain ⟨K_dGE, hGExt_dh⟩ := exists_holderOnWith_mono_ball hβ0 hβ1.le
    ((hGExt_dl.mono (ball_subset_ball hr₀_le2)).holderOnWith)
  have htang : ∀ k : Fin (n + 1), k ≠ 0 →
      (∀ z ∈ ball (0 : E) r₀, ∀ h : ℝ, z + h • EuclideanSpace.single k 1 ∈ ball (0 : E) r₀ →
        |ρRef (z + h • EuclideanSpace.single k 1) - ρRef z| ≤ L_ρ * |h|) ∧
      (∀ z ∈ ball (0 : E) r₀, ∀ h : ℝ, z + h • EuclideanSpace.single k 1 ∈ ball (0 : E) r₀ →
        ‖GRef (z + h • EuclideanSpace.single k 1) - GRef z‖ ≤ L_G * |h|) ∧
      (∀ z ∈ ball (0 : E) r₀,
        HasDerivAt (fun t : ℝ ↦ ρRef (z + t • EuclideanSpace.single k 1)) (dρ k z) 0) ∧
      (∀ z ∈ ball (0 : E) r₀,
        HasDerivAt (fun t : ℝ ↦ GRef (z + t • EuclideanSpace.single k 1)) (dG k z) 0) ∧
      (∃ K : ℝ≥0, HolderOnWith K β (dρ k) (ball (0 : E) r₀)) ∧
      (∃ K : ℝ≥0, HolderOnWith K β (dG k) (ball (0 : E) r₀)) := fun k hk ↦ by
    obtain ⟨hdρk, hdGk, hldρ, hldG⟩ := htang_raw k hk
    have hek : ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
    refine ⟨fun z hz h hh ↦ ?_, fun z hz h hh ↦ ?_,
      fun z hz ↦ hdρk z (ball_subset_ball hr₀_leR hz),
      fun z hz ↦ hdGk z (ball_subset_ball hr₀_leR hz),
      exists_holderOnWith_mono_ball hβ0 hβ1.le
        ((hldρ.mono (ball_subset_ball hr₀_leR)).holderOnWith),
      exists_holderOnWith_mono_ball hβ0 hβ1.le
        ((hldG.mono (ball_subset_ball hr₀_leR)).holderOnWith)⟩
    · simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hek, mul_one] using
        hρ_l _ (ball_subset_ball hr₀_leR hh) _ (ball_subset_ball hr₀_leR hz)
    · simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hek, mul_one] using
        hG_l _ (ball_subset_ball hr₀_leR hh) _ (ball_subset_ball hr₀_leR hz)
  have hsch := TauCeti.PDE.contDiffOn_two_halfSpace_and_div_eq_of_weakMetricPLaplace hp
    (by simp : (0 : E) 0 = 0) (half_pos hr₀) (half_lt_self hr₀) hβ0 hβ1 hmρ hMρ hLρ hmG hMG hLG
    hc₀_pos (le_max_right _ _) (by positivity : 0 ≤ |lam| * M_ρ * M_val ^ (p - 1))
    (fun z hz ↦ hρ_b z (ball_subset_ball hr₀_leR hz))
    (fun z hz ↦ hG_s z (ball_subset_ball hr₀_leR hz))
    (fun z hz ↦ hG_e z (ball_subset_ball hr₀_leR hz))
    hf_bd hK_ρ hK_G hK_f (hvRef_cd.mono (ball_subset_ball hr₀_lt4.le)) hgv_b hgv_hβ hvRef_sol
    htang (hρExt_cd.mono (ball_subset_ball hr₀_le2)) (hGExt_cd.mono (ball_subset_ball hr₀_le2))
    (fun z hz ↦ hρExt_db z (ball_subset_ball hr₀_le2 hz))
    (fun z hz ↦ hGExt_db z (ball_subset_ball hr₀_le2 hz))
    hρExt_dh hGExt_dh
    (hρExt_eq.mono (inter_subset_inter_left _ (ball_subset_ball hr₀_le2)))
    (hGExt_eq.mono (inter_subset_inter_left _ (ball_subset_ball hr₀_le2)))
  have hvRef_cd2 : ContDiffOn ℝ 2 vRef ({z : E | 0 ≤ z 0} ∩ ball (0 : E) (r₀ / 2)) := hsch.1
  have hr1_lt4 : r₀ / 2 < R / 4 := (half_lt_self hr₀).trans hr₀_lt4
  have hball1_src : ball (0 : E) (r₀ / 2) ⊆ H.source :=
    (ball_subset_ball hr1_lt4.le).trans hball4_src
  have hH_open1 : IsOpen (H '' ball (0 : E) (r₀ / 2)) :=
    H.isOpen_image_of_subset_source isOpen_ball hball1_src
  let U_b : Set M := φ.source ∩ φ ⁻¹' (H '' ball (0 : E) (r₀ / 2))
  have hUb_open : IsOpen U_b := isOpen_extChartAt_preimage' p₀ hH_open1
  have hp₀_Ub : p₀ ∈ U_b := ⟨mem_extChartAt_source p₀, ⟨0, mem_ball_self (half_pos hr₀), hH_0⟩⟩
  have hH_zero1 : ∀ z ∈ ball (0 : E) (r₀ / 2), (H z) 0 = z 0 := fun z hz ↦
    hH_zero z (ball_subset_closedBall ((ball_subset_ball hr1_lt4.le).trans hball4_sub hz))
  have hv_Ub_cd2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v U_b := by
    have hcomp_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 (vRef ∘ (H.symm ∘ φ)) U_b := by
      have hHφ_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, E) 2 (H.symm ∘ φ) U_b :=
        ((hHsymm_cd.mono (image_mono ((ball_subset_ball hr1_lt4.le).trans hball4_sub))).of_le
          (by norm_num)).contMDiffOn.comp
          ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := 2) (x := p₀)).mono
            (inter_subset_left.trans (extChartAt_source (I := 𝓡∂ (n + 1)) p₀).subset))
          (fun _ hx ↦ hx.2)
      refine hvRef_cd2.contMDiffOn.comp hHφ_cd fun x hx ↦ ?_
      obtain ⟨z, hzB, hzEq⟩ := hx.2
      have hx0 : 0 ≤ (φ x) 0 := by
        have hm := extChartAt_target_subset_range p₀ (φ.map_source hx.1)
        rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hm
      have hz0 : 0 ≤ z 0 := by rw [← hH_zero1 z hzB, hzEq]; exact hx0
      change H.symm (φ x) ∈ {z : E | 0 ≤ z 0} ∩ ball (0 : E) (r₀ / 2)
      rw [← hzEq, H.left_inv (hball1_src hzB)]
      exact ⟨hz0, hzB⟩
    refine hcomp_cd.congr fun x hx ↦ ?_
    obtain ⟨z, hzB, hzEq⟩ := hx.2
    have hx0 : 0 ≤ (φ x) 0 := by
      have hm := extChartAt_target_subset_range p₀ (φ.map_source hx.1)
      rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hm
    have hz0 : 0 ≤ z 0 := by rw [← hH_zero1 z hzB, hzEq]; exact hx0
    change v x = vRef (H.symm (φ x))
    rw [← hzEq, H.left_inv (hball1_src hzB), hv_eq_all (ball_subset_ball hr1_lt4.le hzB)]
    dsimp only
    rw [foldHalfSpace_of_nonneg hz0, hzEq, φ.left_inv hx.1]
  exact ⟨hv_Ub_cd2.contMDiffAt (hUb_open.mem_nhds hp₀_Ub),
    pLaplaceBeltrami_eq_of_boundary_contMDiffOn_two hUb_open hp₀_Ub hv_Ub_cd2 hgrad
      (continuousAt_const.mul ((continuous_signedPower hp).continuousAt.comp
        (hv_Ub_cd2.continuousOn.continuousAt (hUb_open.mem_nhds hp₀_Ub))))
      fun x _ hint hgx ↦ hint_pde x hint hgx⟩

private lemma tolksdorfLieberman_neumannPLaplaceRegularity_fact [T2Space M] [ConnectedSpace M]
    {p lam : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) :
    ∃ v : M → ℝ,
      v =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v) ∧
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ x y : M,
          |v x - v y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α ∧
          |‖mgradient (𝓡∂ (n + 1)) v x‖ - ‖mgradient (𝓡∂ (n + 1)) v y‖| ≤
            C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (unitOutwardNormal hx) = 0) ∧
      (∀ x : M, mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
        ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x ∧
        pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x)) ∧
      (∀ x : M, x ∉ (𝓡∂ (n + 1)).boundary M → mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
        (v x ≠ 0 ∨ 2 ≤ p) → ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 3 v x) := by
  obtain ⟨v, α, C, hv_ae, hv_c1, heig_v, hα0, hα1, hC0, hhold⟩ :=
    exists_global_c1alpha_eigenpair hp hu
  have hint_all : ∀ x : M, x ∉ (𝓡∂ (n + 1)).boundary M → mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
      ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x ∧
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x) ∧
      ((v x ≠ 0 ∨ 2 ≤ p) → ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 3 v x) :=
    fun x hint hgrad ↦ interior_c2_c3_of_global_c1 hp hv_c1 heig_v hint hgrad
  refine ⟨v, hv_ae, hv_c1, heig_v, ⟨α, hα0, hα1, C, hC0, hhold⟩,
    fun x hx ↦ neumann_bc_of_global_c1 hp hv_c1 heig_v hx, fun x hgrad ↦ ?_,
    fun x hint hgrad hreg ↦ (hint_all x hint hgrad).2.2 hreg⟩
  by_cases hx : x ∈ (𝓡∂ (n + 1)).boundary M
  · exact boundary_c2_of_global_c1 hp hv_c1 heig_v
      (fun y hy hgy ↦ (hint_all y hy hgy).2.1) hx hgrad
  · exact ⟨(hint_all x hx hgrad).1, (hint_all x hx hgrad).2.1⟩

/-- Complete proof under standard Lean axioms of the Tolksdorf--Lieberman `C^{1,α}` / `C^2` /
`C^3` regularity
theorem for weak Neumann `p`-Laplace eigenfunctions (`1 < p`) on compact connected smooth
Riemannian manifolds with (possibly empty) smooth boundary. -/
theorem tolksdorfLieberman_neumannPLaplaceRegularity_aux [T2Space M] [ConnectedSpace M]
    {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) :
    ∃ v : M → ℝ,
      v =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v) ∧
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ x y : M,
          |v x - v y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α ∧
          |‖mgradient (𝓡∂ (n + 1)) v x‖ - ‖mgradient (𝓡∂ (n + 1)) v y‖| ≤
            C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (unitOutwardNormal hx) = 0) ∧
      (∀ x : M, mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
        ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x ∧
        pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x)) ∧
      (∀ x : M, x ∉ (𝓡∂ (n + 1)).boundary M → mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
        (v x ≠ 0 ∨ 2 ≤ p) → ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 3 v x) :=
  @tolksdorfLieberman_neumannPLaplaceRegularity_fact n M _ _ _ _ _ _ _ _ _ _ p lam hp
    ⟨ENNReal.one_le_ofReal.mpr hp.le⟩ u hu

end HigherRegularity

end TauCeti.Manifold

end
