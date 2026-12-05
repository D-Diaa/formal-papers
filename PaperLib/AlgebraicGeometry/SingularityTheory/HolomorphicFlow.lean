/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Holomorphic Contact Flows and Thom–Mather Local Trivialization

This module develops the complex-analytic Thom–Mather unfolding trivialization engine for
1-parameter holomorphic families of hypersurface germs in $(\mathbb{C}^n, 0)$, together with
finite-complement connectedness in $\mathbb{C}$ for propagating local equivalence relations:

1. **Local origin-fixing holomorphic ODE flow**
   (`SingularityTheory.exists_holomorphic_flow_fixing_zero`): integrates
   $\frac{d}{dt}\Phi_t(x) = -(s - s_0)\, V(\Phi_t(x), s_0 + t(s - s_0))$ on $t \in [0, 1]$ via a
   Banach contraction on bounded holomorphic displacements over $[-1/2, 3/2]$.
2. **Thom–Mather local contact trivialization**
   (`SingularityTheory.exists_contact_trivialization_nhds`,
   `SingularityTheory.exists_contact_trivialization_nhds_of_deriv`): integrates
   $\partial_s F = a F + D_x F(V)$ along $\Phi_t$ to construct an origin-fixing local
   biholomorphism $\Theta$ and nonvanishing analytic unit $u$ with
   $F(\Theta(x), s) = u(x)\, F(x, s_0)$ near $0$.
3. **Finite-complement connectedness in $\mathbb{C}$**
   (`SingularityTheory.isPathConnected_compl_finite_complex`,
   `SingularityTheory.isConnected_compl_finite_complex`,
   `SingularityTheory.isPreconnected_compl_finite_complex`,
   `SingularityTheory.rel_of_locally_rel_on_compl_finite`,
   `SingularityTheory.rel_of_locally_rel_on_compl_finite_of_equivalence`).
4. **Sharpness and non-vacuity witnesses**
   (`SingularityTheory.not_isPreconnected_compl_singleton_real`,
   `SingularityTheory.exists_locally_rel_not_rel_compl_singleton_real`,
   `SingularityTheory.not_exists_origin_fixing_flow_of_drift`,
   `SingularityTheory.exists_contact_trivialization_quadric_family`).

## Main declarations
- `SingularityTheory.exists_holomorphic_flow_fixing_zero`.
- `SingularityTheory.exists_contact_trivialization_nhds`,
  `SingularityTheory.exists_contact_trivialization_nhds_of_deriv`.
- `SingularityTheory.isPathConnected_compl_finite_complex`,
  `SingularityTheory.isConnected_compl_finite_complex`,
  `SingularityTheory.isPreconnected_compl_finite_complex`,
  `SingularityTheory.rel_of_locally_rel_on_compl_finite`,
  `SingularityTheory.rel_of_locally_rel_on_compl_finite_of_equivalence`.
- `SingularityTheory.not_isPreconnected_compl_singleton_real`,
  `SingularityTheory.exists_locally_rel_not_rel_compl_singleton_real`,
  `SingularityTheory.not_exists_origin_fixing_flow_of_drift`,
  `SingularityTheory.exists_contact_trivialization_quadric_family`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology

namespace SingularityTheory

/-! ### 1. Private Analytic and Parametric-Integral Helpers -/

section PrivateHelpers

private abbrev BallC (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) := ball (0 : Fin n → ℂ) r

private abbrev flowInterval : Set ℝ := Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)

private lemma le_flowInterval : (-1 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num

private def clampFlow (τ : ℝ) : flowInterval := projIcc (-1 / 2 : ℝ) (3 / 2 : ℝ) le_flowInterval τ

private lemma continuous_clampFlow : Continuous clampFlow :=
  continuous_projIcc (h := le_flowInterval)

private lemma clampFlow_coe_of_mem {τ : ℝ} (hτ : τ ∈ flowInterval) : (clampFlow τ : ℝ) = τ :=
  congrArg Subtype.val (projIcc_of_mem le_flowInterval hτ)

private lemma abs_coe_flowInterval_le (t : flowInterval) : |(t : ℝ)| ≤ 2 :=
  abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private lemma Icc_zero_one_subset_flowInterval : Icc (0 : ℝ) 1 ⊆ flowInterval :=
  fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

private def clampCurve (s₀ s : ℂ) (τ : ℝ) : ℂ := s₀ + ((clampFlow τ : ℝ) : ℂ) * (s - s₀)

private lemma continuous_clampCurve (s₀ s : ℂ) : Continuous (clampCurve s₀ s) :=
  continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_subtype_val.comp continuous_clampFlow)).mul continuous_const)

private lemma clampCurve_mem_ball {s₀ s : ℂ} {δ : ℝ} (hδ : 2 * ‖s - s₀‖ < δ) (τ : ℝ) :
    clampCurve s₀ s τ ∈ ball s₀ δ := by
  rw [mem_ball, dist_eq_norm]
  calc ‖s₀ + ((clampFlow τ : ℝ) : ℂ) * (s - s₀) - s₀‖
      = |(clampFlow τ : ℝ)| * ‖s - s₀‖ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * ‖s - s₀‖ :=
        mul_le_mul_of_nonneg_right (abs_coe_flowInterval_le (clampFlow τ)) (norm_nonneg _)
    _ < δ := hδ

private lemma continuous_apply_bcf {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    (x : α) : Continuous (fun g : α →ᵇ β ↦ g x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul] using
      BoundedContinuousFunction.dist_coe_le_dist x).continuous

private def extendOnBall {V E : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup E]
    {R : ℝ} (g : ball (0 : V) R →ᵇ E) (x : V) : E := by
  classical exact if hx : x ∈ ball (0 : V) R then g ⟨x, hx⟩ else 0

private lemma extendOnBall_of_mem {V E : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup E] {R : ℝ} (g : ball (0 : V) R →ᵇ E) {x : V} (hx : x ∈ ball (0 : V) R) :
    extendOnBall g x = g ⟨x, hx⟩ := by
  unfold extendOnBall; exact dite_eq_left_of_eq_true (eq_true hx)

private lemma add_disp_mem_ball {E : Type*} [SeminormedAddCommGroup E] {r R : ℝ}
    (hr : 0 < r) (h4r : 4 * r ≤ R) {g : ball (0 : E) (2 * r) →ᵇ E} (hg : ‖g‖ ≤ r / 2)
    (x : ball (0 : E) (2 * r)) : (x : E) + g x ∈ ball (0 : E) R := by
  rw [mem_ball_zero_iff]
  have hx_lt : ‖(x : E)‖ < 2 * r := mem_ball_zero_iff.mp x.2
  have hg_x : ‖g x‖ ≤ r / 2 := (BoundedContinuousFunction.norm_coe_le_norm g x).trans hg
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma exists_ball_prod_nhds {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {x₀ : E₁} {y₀ : E₂} {P : E₁ × E₂ → Prop} (hP : ∀ᶠ p in 𝓝 (x₀, y₀), P p) :
    ∃ R > 0, ∃ δ > 0, ∀ p ∈ ball x₀ R ×ˢ ball y₀ δ, P p := by
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hP
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hP
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU₂
  exact ⟨R, hR, δ, hδ, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hU (hRU hx) (hδU hy)⟩

private lemma exists_cle_of_norm_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    ∃ L : E ≃L[ℂ] E, ContinuousLinearMap.id ℂ E + A = (L : E →L[ℂ] E) := by
  let u : (E →L[ℂ] E)ˣ := Units.oneSub (-A) (by rwa [norm_neg])
  refine ⟨ContinuousLinearEquiv.equivOfInverse' (u : E →L[ℂ] E) (↑u⁻¹ : E →L[ℂ] E)
    u.val_inv u.inv_val, ?_⟩
  change ContinuousLinearMap.id ℂ E + A = (u : E →L[ℂ] E)
  rw [Units.val_oneSub, sub_neg_eq_add]; rfl

private lemma hasComplexFDerivAt_intervalIntegral {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : H → ℝ → E} {F' : H → ℝ → H →L[ℂ] E} {s : Set H} {x₀ : H} {a b C : ℝ}
    (hs : s ∈ 𝓝 x₀) (hx₀ : x₀ ∈ s) (hF_cont : ∀ x ∈ s, Continuous (F x))
    (hF'_cont : Continuous (F' x₀)) (h_bound : ∀ τ : ℝ, ∀ x ∈ s, ‖F' x τ‖ ≤ C)
    (h_diff : ∀ τ : ℝ, ∀ x ∈ s, HasFDerivAt (F · τ) (F' x τ) x) :
    HasFDerivAt (fun x ↦ ∫ τ in a..b, F x τ) (∫ τ in a..b, F' x₀ τ) x₀ := by
  have half : ∀ c d : ℝ,
      HasFDerivAt (fun x ↦ ∫ τ in Ioc c d, F x τ) (∫ τ in Ioc c d, F' x₀ τ) x₀ := fun c d ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
      (μ := volume.restrict (Ioc c d)) (bound := fun _ ↦ C) hs
      (eventually_of_mem hs fun x hx ↦ (hF_cont x hx).aestronglyMeasurable)
      (hF_cont x₀ hx₀).integrableOn_Ioc hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun τ x hx ↦ h_bound τ x hx) (integrableOn_const measure_Ioc_lt_top.ne)
      (ae_of_all _ fun τ x hx ↦ h_diff τ x hx)
  exact ((half a b).sub (half b a)).congr_of_eventuallyEq .rfl

private lemma continuous_intervalIntegral_of_bounded {α E : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : α → ℝ → E} {a b C : ℝ}
    (hF_tau : ∀ x : α, Continuous (F x)) (hF_x : ∀ τ : ℝ, Continuous (fun x ↦ F x τ))
    (h_bound : ∀ x τ, ‖F x τ‖ ≤ C) : Continuous (fun x ↦ ∫ τ in a..b, F x τ) := by
  have half : ∀ c d : ℝ, Continuous (fun x ↦ ∫ τ in Ioc c d, F x τ) := fun c d ↦
    MeasureTheory.continuous_of_dominated (bound := fun _ ↦ C)
      (fun x ↦ (hF_tau x).aestronglyMeasurable) (fun x ↦ ae_of_all _ fun τ ↦ h_bound x τ)
      (integrableOn_const measure_Ioc_lt_top.ne) (ae_of_all _ fun τ ↦ hF_x τ)
  exact continuous_sub.comp ((half a b).prodMk (half b a))

private abbrev DispSpace (n : ℕ) (r : ℝ) : Type := flowInterval →ᵇ (BallC n (2 * r) →ᵇ (Fin n → ℂ))

private lemma differentiableOn_intervalIntegral_comp_disp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {G : (Fin n → ℂ) × ℂ → F} {γ : ℝ → ℂ} {U_s : Set ℂ} {r R_dom M_G a b : ℝ}
    {Ψ : DispSpace n r} (hr : 0 < r) (h4r : 4 * r ≤ R_dom) (hMG : 0 < M_G)
    (hG : ∀ p ∈ BallC n R_dom ×ˢ U_s, AnalyticAt ℂ G p ∧ ‖fderiv ℂ G p‖ ≤ M_G)
    (hγ_cont : Continuous γ) (hγ_mem : ∀ τ : ℝ, γ τ ∈ U_s)
    (hΨ_bd : ∀ t : flowInterval, ‖Ψ t‖ ≤ r / 2)
    (hΨ_holo : ∀ t : flowInterval, DifferentiableOn ℂ (extendOnBall (Ψ t)) (BallC n (2 * r))) :
    DifferentiableOn ℂ (fun x ↦ ∫ τ in a..b, G (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ))
      (BallC n (2 * r)) := by
  intro x₀ hx₀
  obtain ⟨ε_raw, hε_raw, hball_raw⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ hx₀
  let ε : ℝ := ε_raw / 2
  have hε : 0 < ε := half_pos hε_raw
  have h2ε_sub : ball x₀ (2 * ε) ⊆ BallC n (2 * r) := by convert hball_raw using 2; ring
  have hε_sub : ball x₀ ε ⊆ BallC n (2 * r) := (ball_subset_ball (by linarith)).trans h2ε_sub
  have hstate_mem : ∀ (τ : ℝ) {x : Fin n → ℂ} (hx : x ∈ BallC n (2 * r)),
      (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ) ∈ BallC n R_dom ×ˢ U_s := by
    intro τ x hx; rw [extendOnBall_of_mem _ hx]
    exact ⟨add_disp_mem_ball hr h4r (hΨ_bd (clampFlow τ)) ⟨x, hx⟩, hγ_mem τ⟩
  have harg_cont : ∀ {x : Fin n → ℂ} (hx : x ∈ BallC n (2 * r)),
      Continuous (fun σ : ℝ ↦ (x + extendOnBall (Ψ (clampFlow σ)) x, γ σ)) := by
    intro x hx; simp_rw [extendOnBall_of_mem _ hx]
    exact (continuous_const.add ((continuous_apply_bcf ⟨x, hx⟩).comp
      (Ψ.continuous.comp continuous_clampFlow))).prodMk hγ_cont
  have hfderiv_bd : ∀ τ : ℝ, ∀ x ∈ ball x₀ ε,
      ‖fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x‖ ≤ r / ε := by
    intro τ x hx
    have hsub_x : ball x ε ⊆ BallC n (2 * r) := fun y hy ↦ h2ε_sub (by
      rw [mem_ball] at hx hy ⊢; exact (dist_triangle _ _ _).trans_lt (by linarith))
    calc ‖fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x‖
        ≤ 2 * (r / 2) / ε := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
            ((hΨ_holo (clampFlow τ)).mono hsub_x) hε fun y hy ↦ by
              have hyB := hsub_x hy; rw [extendOnBall_of_mem _ hyB]
              exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨y, hyB⟩).trans
                (hΨ_bd (clampFlow τ))
      _ = r / ε := by ring
  have hfderiv_cont : Continuous (fun τ : ℝ ↦ fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x₀) := by
    rw [Metric.continuous_iff]; intro τ₀ η hη
    obtain ⟨δ_t, hδ_t, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      ((Ψ.continuous.comp continuous_clampFlow).continuousAt
        (ball_mem_nhds _ (show 0 < η * ε / 4 by positivity)))
    refine ⟨δ_t, hδ_t, fun τ hτ ↦ ?_⟩
    have hdist_Ψ : dist (Ψ (clampFlow τ)) (Ψ (clampFlow τ₀)) < η * ε / 4 := mem_ball.mp (hδ_sub hτ)
    have hd₁ := (hΨ_holo (clampFlow τ)).differentiableAt (isOpen_ball.mem_nhds hx₀)
    have hd₂ := (hΨ_holo (clampFlow τ₀)).differentiableAt (isOpen_ball.mem_nhds hx₀)
    have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (((hΨ_holo (clampFlow τ)).sub (hΨ_holo (clampFlow τ₀))).mono hε_sub) hε fun y hy ↦ by
        have hyB := hε_sub hy; let yB : BallC n (2 * r) := ⟨y, hyB⟩
        change ‖extendOnBall (Ψ (clampFlow τ)) y - extendOnBall (Ψ (clampFlow τ₀)) y‖ ≤ η * ε / 4
        rw [extendOnBall_of_mem _ hyB, extendOnBall_of_mem _ hyB, ← dist_eq_norm]
        exact (BoundedContinuousFunction.dist_coe_le_dist yB).trans hdist_Ψ.le
    rw [fderiv_sub hd₁ hd₂] at hest; rw [dist_eq_norm]
    calc ‖fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x₀ -
            fderiv ℂ (extendOnBall (Ψ (clampFlow τ₀))) x₀‖
        ≤ 2 * (η * ε / 4) / ε := hest
      _ = η / 2 := by field_simp; ring
      _ < η := half_lt_self hη
  let K'_fn (x : Fin n → ℂ) (τ : ℝ) : (Fin n → ℂ) →L[ℂ] F :=
    (fderiv ℂ G (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ)).comp
      ((ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ).comp
        (ContinuousLinearMap.id ℂ (Fin n → ℂ) + fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x))
  have hhas := hasComplexFDerivAt_intervalIntegral
    (F := fun x τ ↦ G (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ)) (F' := K'_fn)
    (s := ball x₀ ε) (x₀ := x₀) (a := a) (b := b) (C := M_G * (1 + r / ε))
    (ball_mem_nhds x₀ hε) (mem_ball_self hε)
    (fun x hx ↦ continuous_iff_continuousAt.mpr fun τ ↦
      (hG (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ)
        (hstate_mem τ (hε_sub hx))).1.continuousAt.comp_of_eq
          (harg_cont (hε_sub hx)).continuousAt rfl)
    (Continuous.clm_comp
      (continuous_iff_continuousAt.mpr fun τ ↦
        (hG (x₀ + extendOnBall (Ψ (clampFlow τ)) x₀, γ τ)
          (hstate_mem τ hx₀)).1.fderiv.continuousAt.comp_of_eq (harg_cont hx₀).continuousAt rfl)
      (continuous_const.clm_comp (continuous_const.add hfderiv_cont)))
    (fun τ x hx ↦ by
      calc ‖K'_fn x τ‖
          ≤ ‖fderiv ℂ G (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ)‖ *
              (‖ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ‖ *
                (‖ContinuousLinearMap.id ℂ (Fin n → ℂ)‖ +
                  ‖fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x‖)) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ M_G * (1 * (1 + r / ε)) :=
            mul_le_mul (hG (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ) (hstate_mem τ (hε_sub hx))).2
              (mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℂ _ _)
                (add_le_add ContinuousLinearMap.norm_id_le (hfderiv_bd τ x hx))
                (by positivity) zero_le_one) (by positivity) hMG.le
        _ = M_G * (1 + r / ε) := by ring)
    (fun τ x hx ↦ by
      have hxB := hε_sub hx
      have hd_Ψ := ((hΨ_holo (clampFlow τ)).differentiableAt (isOpen_ball.mem_nhds hxB)).hasFDerivAt
      have hd_sum : HasFDerivAt (fun y ↦ y + extendOnBall (Ψ (clampFlow τ)) y)
          (ContinuousLinearMap.id ℂ (Fin n → ℂ) + fderiv ℂ (extendOnBall (Ψ (clampFlow τ))) x) x :=
        (hasFDerivAt_id x).fun_add hd_Ψ
      exact (hG (x + extendOnBall (Ψ (clampFlow τ)) x, γ τ)
        (hstate_mem τ hxB)).1.differentiableAt.hasFDerivAt.comp x
          ((hasFDerivAt_prodMk_left (𝕜 := ℂ) _ _).comp x hd_sum))
  exact hhas.differentiableAt.differentiableWithinAt

private lemma exists_local_lipschitz_zero_bounds {n : ℕ}
    {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)} {s₀ : ℂ} {R_max δ_max : ℝ}
    (hV : AnalyticAt ℂ V (0, s₀)) (hV0 : ∀ᶠ s in 𝓝 s₀, V (0, s) = 0)
    (hR_max : 0 < R_max) (hδ_max : 0 < δ_max) :
    ∃ R₁ > 0, ∃ δ₁ > 0, ∃ M > 0, R₁ ≤ R_max ∧ δ₁ ≤ δ_max ∧
      (∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁, AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M) ∧
      (∀ z ∈ ball s₀ δ₁, V (0, z) = 0) ∧
      (∀ x₁ ∈ BallC n R₁, ∀ x₂ ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁,
        ‖V (x₁, z) - V (x₂, z)‖ ≤ M * ‖x₁ - x₂‖) ∧
      (∀ x ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁, ‖V (x, z)‖ ≤ M * ‖x‖) := by
  let M : ℝ := ‖fderiv ℂ V (0, s₀)‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨r₁, hr₁, d₁, hd₁, h_sub⟩ := exists_ball_prod_nhds (x₀ := (0 : Fin n → ℂ)) (y₀ := s₀)
    (P := fun p ↦ AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M ∧ V (0, p.2) = 0) (by
      filter_upwards [hV.eventually_analyticAt,
        (continuous_norm.continuousAt.comp hV.fderiv.continuousAt).eventually
          (gt_mem_nhds (lt_add_one _)),
        continuous_snd.continuousAt.eventually hV0] with p hp₁ hp₂ hp₃ using ⟨hp₁, hp₂.le, hp₃⟩)
  let R₁ : ℝ := min R_max r₁; let δ₁ : ℝ := min δ_max d₁
  have hR₁_pos : 0 < R₁ := lt_min hR_max hr₁
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_max hd₁
  have h_mem : ∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁,
      AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M ∧ V (0, p.2) = 0 := fun ⟨x, z⟩ ⟨hx, hz⟩ ↦
    h_sub (x, z) ⟨ball_subset_ball (min_le_right _ _) hx, ball_subset_ball (min_le_right _ _) hz⟩
  have h_zero : ∀ z ∈ ball s₀ δ₁, V (0, z) = 0 := fun z hz ↦
    (h_mem (0, z) ⟨mem_ball_self hR₁_pos, hz⟩).2.2
  have h_lip : ∀ x₁ ∈ BallC n R₁, ∀ x₂ ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁,
      ‖V (x₁, z) - V (x₂, z)‖ ≤ M * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ z hz ↦ by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun x ↦ V (x, z))
      (f' := fun x ↦ ((fderiv ℂ V (x, z)).comp
        (ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ)).restrictScalars ℝ)
      (s := BallC n R₁) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (convex_ball 0 R₁) hx₂ hx₁
    · exact (((h_mem (x, z) ⟨hx, hz⟩).1.differentiableAt.hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) x z)).restrictScalars ℝ).hasFDerivWithinAt
    · rw [ContinuousLinearMap.norm_restrictScalars]
      calc ‖(fderiv ℂ V (x, z)).comp (ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ)‖
          ≤ ‖fderiv ℂ V (x, z)‖ * ‖ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * 1 := mul_le_mul (h_mem (x, z) ⟨hx, hz⟩).2.1
            (ContinuousLinearMap.norm_inl_le_one ℂ _ _) (norm_nonneg _) hM_pos.le
        _ = M := mul_one M
  exact ⟨R₁, hR₁_pos, δ₁, hδ₁_pos, M, hM_pos, min_le_left _ _, min_le_left _ _,
    fun p hp ↦ ⟨(h_mem p hp).1, (h_mem p hp).2.1⟩, h_zero, h_lip, fun x hx z hz ↦ by
      simpa [h_zero z hz] using h_lip x hx 0 (mem_ball_self hR₁_pos) z hz⟩

end PrivateHelpers

/-! ### 2. Local Origin-Fixing Holomorphic ODE Flow Along a Segment in `ℂ` -/

section HolomorphicFlow

private def zeroInTwoBall {n : ℕ} {r : ℝ} (hr : 0 < r) : BallC n (2 * r) :=
  ⟨0, mem_ball_self (by positivity)⟩

private def picardSet {n : ℕ} {r : ℝ} (hr : 0 < r) : Set (DispSpace n r) :=
  closedBall 0 (r / 2) ∩ (⋂ t : flowInterval, {Ψ : DispSpace n r | Ψ t (zeroInTwoBall hr) = 0})

private lemma isClosed_picardSet {n : ℕ} {r : ℝ} (hr : 0 < r) : IsClosed (picardSet (n := n) hr) :=
  isClosed_closedBall.inter (isClosed_iInter fun t ↦
    isClosed_eq ((continuous_apply_bcf (zeroInTwoBall hr)).comp (continuous_apply_bcf t))
      continuous_const)

private lemma zero_mem_picardSet {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (0 : DispSpace n r) ∈ picardSet hr :=
  ⟨mem_closedBall_self (by positivity), mem_iInter.mpr fun _ ↦ rfl⟩

private lemma norm_slice_le_of_mem_picardSet {n : ℕ} {r : ℝ} {hr : 0 < r}
    (Ψ : ↥(picardSet (n := n) hr)) (t : flowInterval) : ‖Ψ.1 t‖ ≤ r / 2 :=
  (BoundedContinuousFunction.norm_coe_le_norm Ψ.1 t).trans (mem_closedBall_zero_iff.mp Ψ.2.1)

private def picardRhs {n : ℕ} (V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)) (s₀ s : ℂ) {r : ℝ}
    (Ψ : DispSpace n r) (x : BallC n (2 * r)) (τ : ℝ) : Fin n → ℂ :=
  (s₀ - s) • V ((x : Fin n → ℂ) + Ψ (clampFlow τ) x, clampCurve s₀ s τ)

private lemma continuous_picardRhs_tau {n : ℕ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)}
    {s₀ s : ℂ} {R₁ δ₁ M r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ R₁) (hs_δ₁ : 2 * ‖s - s₀‖ < δ₁)
    (h_an_bd : ∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁, AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M)
    (Ψ : ↥(picardSet (n := n) hr)) (x : BallC n (2 * r)) :
    Continuous (picardRhs V s₀ s Ψ.1 x) := by
  have harg : Continuous (fun τ : ℝ ↦ ((x : Fin n → ℂ) + Ψ.1 (clampFlow τ) x, clampCurve s₀ s τ)) :=
    (continuous_const.add ((continuous_apply_bcf x).comp
      (Ψ.1.continuous.comp continuous_clampFlow))).prodMk (continuous_clampCurve s₀ s)
  exact Continuous.const_smul (continuous_iff_continuousAt.mpr fun τ ↦
    (h_an_bd ((x : Fin n → ℂ) + Ψ.1 (clampFlow τ) x, clampCurve s₀ s τ)
      ⟨add_disp_mem_ball hr h4r (norm_slice_le_of_mem_picardSet Ψ (clampFlow τ)) x,
        clampCurve_mem_ball hs_δ₁ τ⟩).1.continuousAt.comp_of_eq harg.continuousAt rfl) (s₀ - s)

private lemma norm_picardRhs_le {n : ℕ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)}
    {s₀ s : ℂ} {R₁ δ₁ M r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ R₁) (hM : 0 < M)
    (hs_δ₁ : 2 * ‖s - s₀‖ < δ₁)
    (h_norm : ∀ x ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁, ‖V (x, z)‖ ≤ M * ‖x‖)
    (Ψ : ↥(picardSet (n := n) hr)) (x : BallC n (2 * r)) (τ : ℝ) :
    ‖picardRhs V s₀ s Ψ.1 x τ‖ ≤ 3 * M * r * ‖s - s₀‖ := by
  have hx_lt : ‖(x : Fin n → ℂ)‖ < 2 * r := mem_ball_zero_iff.mp x.2
  have hΨ_le : ‖Ψ.1 (clampFlow τ) x‖ ≤ r / 2 :=
    (BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      (norm_slice_le_of_mem_picardSet Ψ (clampFlow τ))
  have hsum_le : ‖(x : Fin n → ℂ) + Ψ.1 (clampFlow τ) x‖ ≤ 3 * r :=
    (norm_add_le _ _).trans (by linarith)
  rw [picardRhs, norm_smul, norm_sub_rev]
  calc ‖s - s₀‖ * ‖V ((x : Fin n → ℂ) + Ψ.1 (clampFlow τ) x, clampCurve s₀ s τ)‖
      ≤ ‖s - s₀‖ * (M * (3 * r)) := mul_le_mul_of_nonneg_left
          ((h_norm _ (add_disp_mem_ball hr h4r (norm_slice_le_of_mem_picardSet Ψ (clampFlow τ)) x)
            _ (clampCurve_mem_ball hs_δ₁ τ)).trans
            (mul_le_mul_of_nonneg_left hsum_le hM.le)) (norm_nonneg _)
    _ = 3 * M * r * ‖s - s₀‖ := by ring

private def picardStep {n : ℕ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)}
    {s₀ s : ℂ} {R₁ δ₁ M r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ R₁) (hM : 0 < M)
    (hs_δ₁ : 2 * ‖s - s₀‖ < δ₁) (hs_M : 12 * M * ‖s - s₀‖ ≤ 1)
    (h_an_bd : ∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁, AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M)
    (h_zero : ∀ z ∈ ball s₀ δ₁, V (0, z) = 0)
    (h_norm : ∀ x ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁, ‖V (x, z)‖ ≤ M * ‖x‖)
    (Ψ : ↥(picardSet (n := n) hr)) : ↥(picardSet (n := n) hr) := by
  have hcont_tau := continuous_picardRhs_tau hr h4r hs_δ₁ h_an_bd Ψ
  have hbd_rhs := norm_picardRhs_le hr h4r hM hs_δ₁ h_norm Ψ
  have hcont_x : ∀ τ : ℝ, Continuous (fun x : BallC n (2 * r) ↦ picardRhs V s₀ s Ψ.1 x τ) :=
    fun τ ↦ by
      have harg : Continuous (fun x : BallC n (2 * r) ↦
          ((x : Fin n → ℂ) + Ψ.1 (clampFlow τ) x, clampCurve s₀ s τ)) :=
        (continuous_subtype_val.add (Ψ.1 (clampFlow τ)).continuous).prodMk continuous_const
      exact Continuous.const_smul (continuous_iff_continuousAt.mpr fun (x : BallC n (2 * r)) ↦
        (h_an_bd ((x : Fin n → ℂ) + Ψ.1 (clampFlow τ) x, clampCurve s₀ s τ)
          ⟨add_disp_mem_ball hr h4r (norm_slice_le_of_mem_picardSet Ψ (clampFlow τ)) x,
            clampCurve_mem_ball hs_δ₁ τ⟩).1.continuousAt.comp_of_eq harg.continuousAt rfl) (s₀ - s)
  have hint_bd : ∀ (t : flowInterval) (x : BallC n (2 * r)),
      ‖∫ τ in (0 : ℝ)..(t : ℝ), picardRhs V s₀ s Ψ.1 x τ‖ ≤ r / 2 := fun t x ↦ by
    have ht : |(t : ℝ) - 0| ≤ 2 := by simpa using abs_coe_flowInterval_le t
    calc ‖∫ τ in (0 : ℝ)..(t : ℝ), picardRhs V s₀ s Ψ.1 x τ‖
        ≤ (3 * M * r * ‖s - s₀‖) * |(t : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hbd_rhs x τ
      _ ≤ (3 * M * r * ‖s - s₀‖) * 2 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ r / 2 := by nlinarith [hs_M, hr]
  let slice (t : flowInterval) : BallC n (2 * r) →ᵇ (Fin n → ℂ) :=
    ofNormedAddCommGroup (fun x ↦ ∫ τ in (0 : ℝ)..(t : ℝ), picardRhs V s₀ s Ψ.1 x τ)
      (continuous_intervalIntegral_of_bounded hcont_tau hcont_x hbd_rhs) (r / 2) (hint_bd t)
  have hslice_cont : Continuous slice := by
    have hC_nn : 0 ≤ 3 * M * r * ‖s - s₀‖ := by positivity
    refine (LipschitzWith.of_dist_le_mul
      (K := Real.toNNReal (3 * M * r * ‖s - s₀‖)) fun t₁ t₂ ↦ ?_).continuous
    rw [Real.coe_toNNReal _ hC_nn]
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hC_nn dist_nonneg)).mpr fun x ↦ ?_
    rw [dist_eq_norm]
    change ‖(∫ τ in (0 : ℝ)..(t₁ : ℝ), picardRhs V s₀ s Ψ.1 x τ) -
      (∫ τ in (0 : ℝ)..(t₂ : ℝ), picardRhs V s₀ s Ψ.1 x τ)‖ ≤ (3 * M * r * ‖s - s₀‖) * dist t₁ t₂
    rw [show (∫ τ in (0 : ℝ)..(t₁ : ℝ), picardRhs V s₀ s Ψ.1 x τ) -
        (∫ τ in (0 : ℝ)..(t₂ : ℝ), picardRhs V s₀ s Ψ.1 x τ) =
        ∫ τ in (t₂ : ℝ)..(t₁ : ℝ), picardRhs V s₀ s Ψ.1 x τ by
      rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
        ((hcont_tau x).intervalIntegrable _ _) ((hcont_tau x).intervalIntegrable _ _)]]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hbd_rhs x τ
  refine ⟨ofNormedAddCommGroup slice hslice_cont (r / 2) fun _ ↦
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _,
    ⟨mem_closedBall_zero_iff.mpr
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _),
    mem_iInter.mpr fun t ↦ ?_⟩⟩
  change ∫ τ in (0 : ℝ)..(t : ℝ), picardRhs V s₀ s Ψ.1 (zeroInTwoBall hr) τ = 0
  have hrhs0 : ∀ τ : ℝ, picardRhs V s₀ s Ψ.1 (zeroInTwoBall hr) τ = 0 := fun τ ↦ by
    rw [picardRhs]
    have hΨ0 : Ψ.1 (clampFlow τ) (zeroInTwoBall hr) = 0 := mem_iInter.mp Ψ.2.2 (clampFlow τ)
    change (s₀ - s) • V (0 + Ψ.1 (clampFlow τ) (zeroInTwoBall hr), clampCurve s₀ s τ) = 0
    rw [hΨ0, add_zero, h_zero _ (clampCurve_mem_ball hs_δ₁ τ), smul_zero]
  simp [hrhs0]

private lemma picardStep_apply {n : ℕ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)}
    {s₀ s : ℂ} {R₁ δ₁ M r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ R₁) (hM : 0 < M)
    (hs_δ₁ : 2 * ‖s - s₀‖ < δ₁) (hs_M : 12 * M * ‖s - s₀‖ ≤ 1)
    (h_an_bd : ∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁, AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M)
    (h_zero : ∀ z ∈ ball s₀ δ₁, V (0, z) = 0)
    (h_norm : ∀ x ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁, ‖V (x, z)‖ ≤ M * ‖x‖)
    (Ψ : ↥(picardSet (n := n) hr)) (t : flowInterval) (x : BallC n (2 * r)) :
    (picardStep hr h4r hM hs_δ₁ hs_M h_an_bd h_zero h_norm Ψ).1 t x =
      ∫ τ in (0 : ℝ)..(t : ℝ), picardRhs V s₀ s Ψ.1 x τ := rfl

private lemma exists_picard_fixedPoint {n : ℕ}
    {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)} {s₀ s : ℂ} {R₁ δ₁ M r : ℝ}
    (hr : 0 < r) (h4r : 4 * r ≤ R₁) (hM : 0 < M) (hs_δ₁ : 2 * ‖s - s₀‖ < δ₁)
    (hs_M : 12 * M * ‖s - s₀‖ ≤ 1)
    (h_an_bd : ∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁, AnalyticAt ℂ V p ∧ ‖fderiv ℂ V p‖ ≤ M)
    (h_zero : ∀ z ∈ ball s₀ δ₁, V (0, z) = 0)
    (h_lip : ∀ x₁ ∈ BallC n R₁, ∀ x₂ ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁,
      ‖V (x₁, z) - V (x₂, z)‖ ≤ M * ‖x₁ - x₂‖)
    (h_norm : ∀ x ∈ BallC n R₁, ∀ z ∈ ball s₀ δ₁, ‖V (x, z)‖ ≤ M * ‖x‖) :
    ∃ Ψ : DispSpace n r, (∀ t : flowInterval, ‖Ψ t‖ ≤ r / 2) ∧
      (∀ (t : flowInterval) (h0 : (0 : Fin n → ℂ) ∈ BallC n (2 * r)), Ψ t ⟨0, h0⟩ = 0) ∧
      (∀ t : flowInterval, DifferentiableOn ℂ (extendOnBall (Ψ t)) (BallC n (2 * r))) ∧
      (∀ x : BallC n (2 * r), Continuous (picardRhs V s₀ s Ψ x)) ∧
      (∀ (t : flowInterval) (x : BallC n (2 * r)),
        Ψ t x = ∫ τ in (0 : ℝ)..(t : ℝ), picardRhs V s₀ s Ψ x τ) := by
  have : CompleteSpace ↥(picardSet (n := n) hr) := (isClosed_picardSet hr).completeSpace_coe
  have hstep_contract :
      ContractingWith (1 / 2) (picardStep hr h4r hM hs_δ₁ hs_M h_an_bd h_zero h_norm) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Ψ₁ Ψ₂ ↦ ?_⟩
    have hnonneg : 0 ≤ ((1 / 2 : NNReal) : ℝ) * dist Ψ₁ Ψ₂ := by positivity
    refine (BoundedContinuousFunction.dist_le hnonneg).mpr fun t ↦
      (BoundedContinuousFunction.dist_le hnonneg).mpr fun x ↦ ?_
    rw [dist_eq_norm, picardStep_apply, picardStep_apply, ← intervalIntegral.integral_sub
      ((continuous_picardRhs_tau hr h4r hs_δ₁ h_an_bd Ψ₁ x).intervalIntegrable _ _)
      ((continuous_picardRhs_tau hr h4r hs_δ₁ h_an_bd Ψ₂ x).intervalIntegrable _ _)]
    have hpt : ∀ τ : ℝ, ‖picardRhs V s₀ s Ψ₁.1 x τ - picardRhs V s₀ s Ψ₂.1 x τ‖ ≤
        (‖s - s₀‖ * M) * dist Ψ₁.1 Ψ₂.1 := fun τ ↦ by
      rw [picardRhs, picardRhs, ← smul_sub, norm_smul, norm_sub_rev s₀ s]
      have hΨ_dist : ‖Ψ₁.1 (clampFlow τ) x - Ψ₂.1 (clampFlow τ) x‖ ≤ dist Ψ₁.1 Ψ₂.1 := by
        rw [← dist_eq_norm]
        exact (BoundedContinuousFunction.dist_coe_le_dist x).trans
          (BoundedContinuousFunction.dist_coe_le_dist (clampFlow τ))
      have hV_lip := h_lip _
        (add_disp_mem_ball hr h4r (norm_slice_le_of_mem_picardSet Ψ₁ (clampFlow τ)) x) _
        (add_disp_mem_ball hr h4r (norm_slice_le_of_mem_picardSet Ψ₂ (clampFlow τ)) x) _
        (clampCurve_mem_ball hs_δ₁ τ)
      calc ‖s - s₀‖ * ‖V ((x : Fin n → ℂ) + Ψ₁.1 (clampFlow τ) x, clampCurve s₀ s τ) -
              V ((x : Fin n → ℂ) + Ψ₂.1 (clampFlow τ) x, clampCurve s₀ s τ)‖
          ≤ ‖s - s₀‖ * (M * ‖((x : Fin n → ℂ) + Ψ₁.1 (clampFlow τ) x) -
              ((x : Fin n → ℂ) + Ψ₂.1 (clampFlow τ) x)‖) :=
            mul_le_mul_of_nonneg_left hV_lip (norm_nonneg _)
        _ = (‖s - s₀‖ * M) * ‖Ψ₁.1 (clampFlow τ) x - Ψ₂.1 (clampFlow τ) x‖ := by
            rw [add_sub_add_left_eq_sub]; ring
        _ ≤ (‖s - s₀‖ * M) * dist Ψ₁.1 Ψ₂.1 := mul_le_mul_of_nonneg_left hΨ_dist (by positivity)
    have ht : |(t : ℝ) - 0| ≤ 2 := by simpa using abs_coe_flowInterval_le t
    calc ‖∫ τ in (0 : ℝ)..(t : ℝ), (picardRhs V s₀ s Ψ₁.1 x τ - picardRhs V s₀ s Ψ₂.1 x τ)‖
        ≤ ((‖s - s₀‖ * M) * dist Ψ₁.1 Ψ₂.1) * |(t : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hpt τ
      _ ≤ ((‖s - s₀‖ * M) * dist Ψ₁.1 Ψ₂.1) * 2 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (2 * M * ‖s - s₀‖) * dist Ψ₁.1 Ψ₂.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist Ψ₁.1 Ψ₂.1 :=
          mul_le_mul_of_nonneg_right (by linarith [hs_M]) dist_nonneg
  let Ψ₀ : ↥(picardSet (n := n) hr) := ⟨0, zero_mem_picardSet hr⟩
  obtain ⟨Ψ_fix, hfix, htendsto, -⟩ := hstep_contract.exists_fixedPoint Ψ₀ (edist_ne_top _ _)
  have hG_an : ∀ p ∈ BallC n R₁ ×ˢ ball s₀ δ₁,
      AnalyticAt ℂ (fun q ↦ (s₀ - s) • V q) p ∧
        ‖fderiv ℂ (fun q ↦ (s₀ - s) • V q) p‖ ≤ (‖s - s₀‖ + 1) * M := fun p hp ↦ by
    obtain ⟨hp₁, hp₂⟩ := h_an_bd p hp
    refine ⟨analyticAt_const.fun_smul hp₁, ?_⟩
    rw [fderiv_fun_const_smul hp₁.differentiableAt (s₀ - s), norm_smul, norm_sub_rev]
    exact mul_le_mul (by linarith) hp₂ (norm_nonneg _) (by positivity)
  have hiter_holo : ∀ k : ℕ, ∀ t : flowInterval,
      DifferentiableOn ℂ
        (extendOnBall (((picardStep hr h4r hM hs_δ₁ hs_M h_an_bd h_zero h_norm)^[k] Ψ₀).1 t))
        (BallC n (2 * r)) := by
    intro k; induction k with
    | zero =>
      exact fun t ↦ (differentiableOn_const (0 : Fin n → ℂ)).congr fun x hx ↦ by
        rw [Function.iterate_zero_apply, extendOnBall_of_mem _ hx]; rfl
    | succ k ih =>
      intro t; rw [Function.iterate_succ_apply']
      refine (differentiableOn_intervalIntegral_comp_disp hr h4r (by positivity)
        hG_an (continuous_clampCurve s₀ s) (clampCurve_mem_ball hs_δ₁)
        (norm_slice_le_of_mem_picardSet _) ih (a := 0) (b := (t : ℝ))).congr fun x hx ↦ ?_
      rw [extendOnBall_of_mem _ hx, picardStep_apply]
      congr 1; ext τ; rw [picardRhs, extendOnBall_of_mem _ hx]
  have hfix_holo : ∀ t : flowInterval,
      DifferentiableOn ℂ (extendOnBall (Ψ_fix.1 t)) (BallC n (2 * r)) := fun t ↦ by
    have htend_B : Tendsto (fun k : ℕ ↦ ((picardStep hr h4r hM hs_δ₁ hs_M
        h_an_bd h_zero h_norm)^[k] Ψ₀).1 t) atTop (𝓝 (Ψ_fix.1 t)) :=
      ((continuous_apply_bcf t).tendsto Ψ_fix.1).comp
        ((continuous_subtype_val.tendsto Ψ_fix).comp htendsto)
    have hunif : TendstoUniformlyOn
        (fun k : ℕ ↦ extendOnBall (((picardStep hr h4r hM hs_δ₁ hs_M
          h_an_bd h_zero h_norm)^[k] Ψ₀).1 t))
        (extendOnBall (Ψ_fix.1 t)) atTop (BallC n (2 * r)) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
        filter_upwards [htend_B (ball_mem_nhds _ hε)] with k hk x hx
        let xB : BallC n (2 * r) := ⟨x, hx⟩
        rw [extendOnBall_of_mem _ hx, extendOnBall_of_mem _ hx]
        exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist xB) (mem_ball'.mp hk)
    exact hunif.differentiableOn (Eventually.of_forall fun k ↦ hiter_holo k t) isOpen_ball
  refine ⟨Ψ_fix.1, norm_slice_le_of_mem_picardSet Ψ_fix, fun t _ ↦ mem_iInter.mp Ψ_fix.2.2 t,
    hfix_holo, continuous_picardRhs_tau hr h4r hs_δ₁ h_an_bd Ψ_fix, fun t x ↦ ?_⟩
  have h1 : (picardStep hr h4r hM hs_δ₁ hs_M h_an_bd h_zero h_norm Ψ_fix).1 t x = Ψ_fix.1 t x :=
    DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val hfix.eq) t) x
  rw [← h1, picardStep_apply]

private lemma exists_holomorphic_flow_aux {n : ℕ}
    {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)} {s₀ : ℂ} {R_max δ_max : ℝ}
    (hV : AnalyticAt ℂ V (0, s₀)) (hV0 : ∀ᶠ s in 𝓝 s₀, V (0, s) = 0)
    (hR_max : 0 < R_max) (hδ_max : 0 < δ_max) :
    ∃ r > 0, ∃ δ₀ > 0, 4 * r ≤ R_max ∧ 2 * δ₀ ≤ δ_max ∧
      ∀ s ∈ ball s₀ δ₀, ∃ (Φ : ℝ → (Fin n → ℂ) → (Fin n → ℂ)) (Ψ : DispSpace n r),
        (∀ t : flowInterval, ∀ x : BallC n (2 * r), Φ t x = (x : Fin n → ℂ) + Ψ t x) ∧
        (∀ t : flowInterval, ‖Ψ t‖ ≤ r / 2) ∧
        (∀ t : flowInterval, DifferentiableOn ℂ (extendOnBall (Ψ t)) (BallC n (2 * r))) ∧
        (∀ x ∈ BallC n (2 * r), Φ 0 x = x) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (Φ t) (BallC n r) ∧ Φ t 0 = 0 ∧
          (∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
            fderiv ℂ (Φ t) 0 = (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
          ∀ x ∈ BallC n (2 * r),
            HasDerivAt (fun τ : ℝ ↦ Φ τ x)
              (-((s - s₀) • V (Φ t x, s₀ + (t : ℂ) * (s - s₀)))) t) := by
  obtain ⟨R₁, hR₁_pos, δ₁, hδ₁_pos, M, hM_pos, hR₁_le, hδ₁_le,
    h_an_bd, h_zero, h_lip, h_norm⟩ := exists_local_lipschitz_zero_bounds hV hV0 hR_max hδ_max
  let r : ℝ := R₁ / 4; let δ₀ : ℝ := min (δ₁ / 2) (1 / (12 * M))
  have hr_pos : 0 < r := by positivity
  have h2r_pos : 0 < 2 * r := by positivity
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have h4r_R₁ : 4 * r ≤ R₁ := by dsimp [r]; linarith
  refine ⟨r, hr_pos, δ₀, hδ₀_pos, h4r_R₁.trans hR₁_le,
    by linarith [min_le_left (δ₁ / 2) (1 / (12 * M))], fun s hs ↦ ?_⟩
  have hs_lt : ‖s - s₀‖ < δ₀ := by simpa [dist_eq_norm] using mem_ball.mp hs
  have hs_δ₁ : 2 * ‖s - s₀‖ < δ₁ := by linarith [min_le_left (δ₁ / 2) (1 / (12 * M))]
  have hs_M : 12 * M * ‖s - s₀‖ ≤ 1 := by
    have hmul : 12 * M * ‖s - s₀‖ ≤ 12 * M * (1 / (12 * M)) :=
      mul_le_mul_of_nonneg_left (hs_lt.le.trans (min_le_right _ _)) (by positivity)
    field_simp at hmul; exact hmul
  obtain ⟨Ψ, hΨ_bd, hΨ_zero, hΨ_holo, hrhs_cont, hΨ_int⟩ :=
    exists_picard_fixedPoint hr_pos h4r_R₁ hM_pos hs_δ₁ hs_M h_an_bd h_zero h_lip h_norm
  classical
  let Φ (t : ℝ) (x : Fin n → ℂ) : Fin n → ℂ :=
    if hx : x ∈ BallC n (2 * r) then x + ∫ τ in (0 : ℝ)..t, picardRhs V s₀ s Ψ ⟨x, hx⟩ τ else x
  have hΦ_eq : ∀ (t : flowInterval) (x : BallC n (2 * r)), Φ t x = (x : Fin n → ℂ) + Ψ t x :=
    fun t x ↦ by dsimp only [Φ]; rw [dite_eq_left_of_eq_true (eq_true x.2), ← hΨ_int t x]
  have hΦ_ext : ∀ (t : flowInterval) {x : Fin n → ℂ}, x ∈ BallC n (2 * r) →
      Φ t x = x + extendOnBall (Ψ t) x := fun t x hx ↦ by
    rw [hΦ_eq t ⟨x, hx⟩, extendOnBall_of_mem _ hx]
  have h0B : (0 : Fin n → ℂ) ∈ BallC n (2 * r) := mem_ball_self h2r_pos
  refine ⟨Φ, Ψ, hΦ_eq, hΨ_bd, hΨ_holo, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [Φ]
    rw [dite_eq_left_of_eq_true (eq_true hx), intervalIntegral.integral_same, add_zero]
  · let tI : flowInterval := ⟨t, Icc_zero_one_subset_flowInterval ht⟩
    have hΦ_diff_B : DifferentiableOn ℂ (Φ t) (BallC n (2 * r)) :=
      (differentiableOn_id.fun_add (hΨ_holo tI)).congr fun x hx ↦ hΦ_ext tI hx
    have han_t : AnalyticOnNhd ℂ (Φ t) (BallC n r) :=
      (hΦ_diff_B.mono (ball_subset_ball (by linarith))).analyticOnNhd_of_finiteDimensional
        isOpen_ball
    have hΦ_zero : Φ t 0 = 0 := by
      have h := hΦ_eq tI ⟨0, h0B⟩
      change Φ t 0 = 0 + Ψ tI ⟨0, h0B⟩ at h; rw [h, zero_add, hΨ_zero tI h0B]
    have hcle : ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
        fderiv ℂ (Φ t) 0 = (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
      have hΨ_fderiv_le : ‖fderiv ℂ (extendOnBall (Ψ tI)) 0‖ ≤ 1 / 2 := by
        calc ‖fderiv ℂ (extendOnBall (Ψ tI)) 0‖
            ≤ 2 * (r / 2) / (2 * r) :=
              TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hΨ_holo tI) h2r_pos fun y hy ↦ by
                rw [extendOnBall_of_mem _ hy]
                exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨y, hy⟩).trans (hΨ_bd tI)
          _ = 1 / 2 := by field_simp
      obtain ⟨L, hL⟩ := exists_cle_of_norm_lt_one
        (A := fderiv ℂ (extendOnBall (Ψ tI)) 0) (by linarith)
      refine ⟨L, ?_⟩
      have hev : Φ t =ᶠ[𝓝 (0 : Fin n → ℂ)] fun x ↦ x + extendOnBall (Ψ tI) x :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0B) fun x hx ↦ hΦ_ext tI hx
      have hdΨ0 := (hΨ_holo tI).differentiableAt (isOpen_ball.mem_nhds h0B)
      have hd_sum : HasFDerivAt (fun x ↦ x + extendOnBall (Ψ tI) x)
          (ContinuousLinearMap.id ℂ (Fin n → ℂ) + fderiv ℂ (extendOnBall (Ψ tI)) 0) 0 :=
        (hasFDerivAt_id 0).fun_add hdΨ0.hasFDerivAt
      rw [hev.fderiv_eq, hd_sum.fderiv, hL]
    refine ⟨han_t, hΦ_zero, hcle, fun x hx ↦ ?_⟩
    have hint_deriv := (intervalIntegral.integral_hasStrictDerivAt_right
      ((hrhs_cont ⟨x, hx⟩).intervalIntegrable 0 t)
      ((hrhs_cont ⟨x, hx⟩).stronglyMeasurableAtFilter volume (𝓝 t))
      (hrhs_cont ⟨x, hx⟩).continuousAt).hasDerivAt
    have hΦ_tau_eq : (fun τ : ℝ ↦ Φ τ x) =
        fun τ : ℝ ↦ x + ∫ σ in (0 : ℝ)..τ, picardRhs V s₀ s Ψ ⟨x, hx⟩ σ :=
      funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hx)
    rw [hΦ_tau_eq]
    have hadd := hint_deriv.const_add x
    have hclamp_t : clampFlow t = tI := projIcc_of_mem le_flowInterval tI.2
    have hrhs_t : picardRhs V s₀ s Ψ ⟨x, hx⟩ t =
        -((s - s₀) • V (Φ t x, s₀ + (t : ℂ) * (s - s₀))) := by
      rw [picardRhs, clampCurve, hclamp_t, ← hΦ_eq tI ⟨x, hx⟩, ← neg_smul, neg_sub]
    rwa [hrhs_t] at hadd

/-- **Local origin-fixing holomorphic ODE flow along a segment in `ℂ`.**
Given a vector field `V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)` complex-analytic at `(0, s₀)` such that
`V (0, s) = 0` for `s` near `s₀`, there exist radii `r > 0` and `δ₀ > 0` such that for every
`s ∈ Metric.ball s₀ δ₀`, the ODE `d/dt (Φ t x) = -((s - s₀) • V (Φ t x, s₀ + t * (s - s₀)))`
admits a flow `Φ : ℝ → (Fin n → ℂ) → (Fin n → ℂ)` over `t ∈ [0, 1]` starting at the identity on
`Metric.ball 0 r`, complex-analytic on `Metric.ball 0 r`, fixing `0`, and having invertible
complex Fréchet derivative at `0` for every `t ∈ [0, 1]`. -/
theorem exists_holomorphic_flow_fixing_zero {n : ℕ}
    {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)} {s₀ : ℂ}
    (hV : AnalyticAt ℂ V (0, s₀)) (hV0 : ∀ᶠ s in 𝓝 s₀, V (0, s) = 0) :
    ∃ r > 0, ∃ δ₀ > 0, ∀ s ∈ ball s₀ δ₀,
      ∃ Φ : ℝ → (Fin n → ℂ) → (Fin n → ℂ),
        (∀ x ∈ ball 0 r, Φ 0 x = x) ∧
        (∀ x ∈ ball 0 r, ContinuousOn (fun τ : ℝ ↦ Φ τ x) (Icc (0 : ℝ) 1)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          AnalyticOnNhd ℂ (Φ t) (ball 0 r) ∧ Φ t 0 = 0 ∧
          (∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
            fderiv ℂ (Φ t) 0 = (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
          ∀ x ∈ ball 0 r,
            HasDerivAt (fun τ : ℝ ↦ Φ τ x)
              (-((s - s₀) • V (Φ t x, s₀ + (t : ℂ) * (s - s₀)))) t := by
  obtain ⟨r, hr, δ₀, hδ₀, -, -, hflow⟩ := exists_holomorphic_flow_aux hV hV0 zero_lt_one zero_lt_one
  refine ⟨r, hr, δ₀, hδ₀, fun s hs ↦ ?_⟩
  obtain ⟨Φ, -, -, -, -, hΦ0, hΦt⟩ := hflow s hs
  have hsub : ball (0 : Fin n → ℂ) r ⊆ BallC n (2 * r) := ball_subset_ball (by linarith)
  exact ⟨Φ, fun x hx ↦ hΦ0 x (hsub hx),
    fun x hx t ht ↦ ((hΦt t ht).2.2.2 x (hsub hx)).continuousAt.continuousWithinAt,
    fun t ht ↦ ⟨(hΦt t ht).1, (hΦt t ht).2.1, (hΦt t ht).2.2.1,
      fun x hx ↦ (hΦt t ht).2.2.2 x (hsub hx)⟩⟩

end HolomorphicFlow

/-! ### 3. Thom–Mather Local Contact Trivialization of a 1-Parameter Family -/

section ContactTrivialization

private lemma contact_ode_eval_one {n : ℕ}
    {F a : (Fin n → ℂ) × ℂ → ℂ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)}
    {Φ : ℝ → (Fin n → ℂ) → (Fin n → ℂ)} {s₀ s : ℂ} {x : Fin n → ℂ} {K_sigma : ℝ → ℂ}
    (hΦ0 : Φ 0 x = x) (hK_cont : Continuous K_sigma)
    (hK_eq : ∀ τ ∈ Icc (0 : ℝ) 1, K_sigma τ = (s - s₀) * a (Φ τ x, s₀ + (τ : ℂ) * (s - s₀)))
    (hΦ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun σ : ℝ ↦ Φ σ x) (-((s - s₀) • V (Φ τ x, s₀ + (τ : ℂ) * (s - s₀)))) τ)
    (hF_an : ∀ τ ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ F (Φ τ x, s₀ + (τ : ℂ) * (s - s₀)))
    (hpde_on : ∀ τ ∈ Icc (0 : ℝ) 1,
      let p := (Φ τ x, s₀ + (τ : ℂ) * (s - s₀))
      fderiv ℂ (fun z : ℂ ↦ F (p.1, z)) p.2 1 =
        a p * F p + fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 (V p)) :
    F (Φ 1 x, s) = Complex.exp (∫ σ in (0 : ℝ)..1, K_sigma σ) * F (x, s₀) := by
  let A_int (τ : ℝ) : ℂ := ∫ σ in (0 : ℝ)..τ, K_sigma σ
  let g (τ : ℝ) : ℂ := Complex.exp (-A_int τ) * F (Φ τ x, s₀ + (τ : ℂ) * (s - s₀))
  have hg_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 τ := by
    intro τ hτ
    let traj (σ : ℝ) : (Fin n → ℂ) × ℂ := (Φ σ x, s₀ + (σ : ℂ) * (s - s₀))
    have hA_deriv : HasDerivAt A_int ((s - s₀) * a (traj τ)) τ := by
      rw [← hK_eq τ hτ]
      exact (intervalIntegral.integral_hasStrictDerivAt_right (hK_cont.intervalIntegrable 0 τ)
        (hK_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hK_cont.continuousAt).hasDerivAt
    have hline_deriv : HasDerivAt (fun σ : ℝ ↦ s₀ + (σ : ℂ) * (s - s₀)) (s - s₀) τ := by
      have h1 := ((hasDerivAt_id' τ).smul_const (s - s₀)).const_add s₀
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by
        dsimp only; rw [Complex.real_smul])
    have hF_τ : AnalyticAt ℂ F (traj τ) := hF_an τ hτ
    let L := fderiv ℂ F (traj τ)
    have hF_comp : HasDerivAt (fun σ : ℝ ↦ F (traj σ))
        (L (-((s - s₀) • V (traj τ)), s - s₀)) τ :=
      (hF_τ.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ
        ((hΦ_deriv τ hτ).prodMk hline_deriv)
    have hL_x : fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, (traj τ).2)) (traj τ).1 (V (traj τ)) =
        L (V (traj τ), 0) := by
      have hd : HasFDerivAt (fun y : Fin n → ℂ ↦ F (y, (traj τ).2))
          (L.comp (ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ)) (traj τ).1 :=
        hF_τ.differentiableAt.hasFDerivAt.comp (traj τ).1
          (hasFDerivAt_prodMk_left (𝕜 := ℂ) (traj τ).1 (traj τ).2)
      rw [hd.fderiv]; rfl
    have hL_s : fderiv ℂ (fun z : ℂ ↦ F ((traj τ).1, z)) (traj τ).2 1 = L (0, 1) := by
      have hd : HasFDerivAt (fun z : ℂ ↦ F ((traj τ).1, z))
          (L.comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ)) (traj τ).2 :=
        hF_τ.differentiableAt.hasFDerivAt.comp (traj τ).2
          (hasFDerivAt_prodMk_right (𝕜 := ℂ) (traj τ).1 (traj τ).2)
      rw [hd.fderiv]; rfl
    have hvec : (-((s - s₀) • V (traj τ)), s - s₀) =
        -((s - s₀) • (V (traj τ), (0 : ℂ))) + (s - s₀) • ((0 : Fin n → ℂ), (1 : ℂ)) := by
      ext <;> simp
    have hL_eval : L (-((s - s₀) • V (traj τ)), s - s₀) = (s - s₀) * a (traj τ) * F (traj τ) := by
      rw [hvec, map_add, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← hL_x, ← hL_s, hpde_on τ hτ]; ring
    rw [hL_eval] at hF_comp; convert hA_deriv.neg.cexp.mul hF_comp using 1; ring
  have hg_eq : g 1 = g 0 := by
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ ↦ 0) (s := Icc 0 1) (C := 0)
      (fun τ hτ ↦ (hg_deriv τ hτ).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hg0 : g 0 = F (x, s₀) := by
    dsimp only [g, A_int]; rw [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul,
      hΦ0, Complex.ofReal_zero, zero_mul, add_zero]
  have hg1 : g 1 = Complex.exp (-A_int 1) * F (Φ 1 x, s) := by
    dsimp only [g]; rw [Complex.ofReal_one, one_mul, add_sub_cancel]
  have hexp_cancel : Complex.exp (A_int 1) * Complex.exp (-A_int 1) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc F (Φ 1 x, s) = (Complex.exp (A_int 1) * Complex.exp (-A_int 1)) * F (Φ 1 x, s) := by
        rw [hexp_cancel, one_mul]
    _ = Complex.exp (A_int 1) * g 1 := by rw [hg1, mul_assoc]
    _ = Complex.exp (A_int 1) * F (x, s₀) := by rw [hg_eq, hg0]

/-- **Thom–Mather local contact trivialization of a 1-parameter holomorphic family.**
Suppose `F a : (Fin n → ℂ) × ℂ → ℂ` and `V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)` are complex-analytic
at `(0, s₀)`, `V (0, s) = 0` for `s` near `s₀`, and `∂_s F = a * F + D_x F (V)` holds on a
neighborhood of `(0, s₀)`. Then for all `s` in a neighborhood of `s₀`, there exist an
origin-fixing local biholomorphism `Θ` and a nonvanishing analytic function `u` at `0` such that
`F (Θ x, s) = u x * F (x, s₀)` for all `x` near `0`. -/
theorem exists_contact_trivialization_nhds {n : ℕ}
    {F a : (Fin n → ℂ) × ℂ → ℂ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)} {s₀ : ℂ}
    (hF : AnalyticAt ℂ F (0, s₀)) (ha : AnalyticAt ℂ a (0, s₀))
    (hV : AnalyticAt ℂ V (0, s₀)) (hV0 : ∀ᶠ s in 𝓝 s₀, V (0, s) = 0)
    (hpde : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 (0, s₀),
      fderiv ℂ (fun z : ℂ ↦ F (p.1, z)) p.2 1 =
        a p * F p + fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 (V p)) :
    ∀ᶠ s in 𝓝 s₀,
      ∃ (Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)) (u : (Fin n → ℂ) → ℂ),
        0 ∈ Θ.source ∧ Θ 0 = 0 ∧ AnalyticOnNhd ℂ Θ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target ∧
        AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 0, F (Θ x, s) = u x * F (x, s₀) := by
  let M_a : ℝ := ‖fderiv ℂ a (0, s₀)‖ + 1
  obtain ⟨R_dom, hR_dom, δ_dom, hδ_dom, hdom⟩ :=
    exists_ball_prod_nhds (x₀ := (0 : Fin n → ℂ)) (y₀ := s₀)
      (P := fun p ↦ AnalyticAt ℂ F p ∧ AnalyticAt ℂ a p ∧ ‖fderiv ℂ a p‖ ≤ M_a ∧
        fderiv ℂ (fun z : ℂ ↦ F (p.1, z)) p.2 1 =
          a p * F p + fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 (V p)) (by
      filter_upwards [hF.eventually_analyticAt, ha.eventually_analyticAt,
        (continuous_norm.continuousAt.comp ha.fderiv.continuousAt).eventually
          (gt_mem_nhds (lt_add_one _)), hpde] with p hFp hap habd hpdep
      exact ⟨hFp, hap, habd.le, hpdep⟩)
  obtain ⟨r, hr, δ₀, hδ₀, h4r_le, h2δ₀_le, hflow⟩ :=
    exists_holomorphic_flow_aux hV hV0 hR_dom hδ_dom
  refine Filter.eventually_of_mem (ball_mem_nhds s₀ hδ₀) fun s hs ↦ ?_
  obtain ⟨Φ, Ψ, hΦΨ, hΨ_bd, hΨ_holo, hΦ0, hΦt⟩ := hflow s hs
  have hs_lt : ‖s - s₀‖ < δ₀ := by simpa [dist_eq_norm] using mem_ball.mp hs
  let γ_s := clampCurve s₀ s
  have hγs_mem : ∀ τ : ℝ, γ_s τ ∈ ball s₀ δ_dom := clampCurve_mem_ball (by linarith)
  have hΦ_mem : ∀ (τ : flowInterval) (x : BallC n (2 * r)), Φ τ x ∈ BallC n R_dom := fun τ x ↦ by
    rw [hΦΨ τ x]; exact add_disp_mem_ball hr h4r_le (hΨ_bd τ) x
  let H (x : Fin n → ℂ) : ℂ :=
    ∫ σ in (0 : ℝ)..1, (s - s₀) • a (x + extendOnBall (Ψ (clampFlow σ)) x, γ_s σ)
  let u (x : Fin n → ℂ) : ℂ := Complex.exp (H x)
  have hGa_an : ∀ p ∈ BallC n R_dom ×ˢ ball s₀ δ_dom,
      AnalyticAt ℂ (fun q ↦ (s - s₀) • a q) p ∧
        ‖fderiv ℂ (fun q ↦ (s - s₀) • a q) p‖ ≤ (‖s - s₀‖ + 1) * M_a := fun p hp ↦ by
    obtain ⟨-, hap, habd, -⟩ := hdom p hp
    refine ⟨analyticAt_const.fun_smul hap, ?_⟩
    rw [fderiv_fun_const_smul hap.differentiableAt (s - s₀), norm_smul]
    exact mul_le_mul (by linarith) habd (norm_nonneg _) (by positivity)
  have hH_diff : DifferentiableOn ℂ H (BallC n (2 * r)) :=
    differentiableOn_intervalIntegral_comp_disp hr h4r_le (by positivity)
      hGa_an (continuous_clampCurve s₀ s) hγs_mem hΨ_bd hΨ_holo
  have hu_an : AnalyticAt ℂ u 0 :=
    (Complex.differentiable_exp.comp_differentiableOn hH_diff).analyticAt_of_finiteDimensional
      (ball_mem_nhds 0 (by positivity))
  obtain ⟨han_1, hz_1, ⟨L, hL⟩, -⟩ := hΦt 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨Θ, hcoe, h0src, hsub_src, _, han_symm⟩ :=
    (han_1 0 (mem_ball_self hr)).exists_openPartialHomeomorph hL (ball_mem_nhds 0 hr)
  refine ⟨Θ, u, h0src, by rw [hcoe, hz_1], by rw [hcoe]; exact han_1.mono hsub_src,
    han_symm, hu_an, Complex.exp_ne_zero (H 0), ?_⟩
  filter_upwards [ball_mem_nhds 0 hr] with x hx
  rw [hcoe]
  have hxB : x ∈ BallC n (2 * r) := ball_subset_ball (by linarith) hx
  let xB : BallC n (2 * r) := ⟨x, hxB⟩
  have hK_cont : Continuous
      (fun σ : ℝ ↦ (s - s₀) • a (x + extendOnBall (Ψ (clampFlow σ)) x, γ_s σ)) := by
    have harg_cont : Continuous (fun τ : ℝ ↦ (x + extendOnBall (Ψ (clampFlow τ)) x, γ_s τ)) := by
      simp_rw [extendOnBall_of_mem _ hxB]
      exact (continuous_const.add ((continuous_apply_bcf xB).comp
        (Ψ.continuous.comp continuous_clampFlow))).prodMk (continuous_clampCurve s₀ s)
    refine Continuous.const_smul (continuous_iff_continuousAt.mpr fun σ ↦ ?_) (s - s₀)
    have hmem_σ : (x + extendOnBall (Ψ (clampFlow σ)) x, γ_s σ) ∈ BallC n R_dom ×ˢ ball s₀ δ_dom :=
      by rw [extendOnBall_of_mem _ hxB, ← hΦΨ (clampFlow σ) xB]; exact ⟨hΦ_mem _ xB, hγs_mem σ⟩
    exact (hdom (x + extendOnBall (Ψ (clampFlow σ)) x, γ_s σ)
      hmem_σ).2.1.continuousAt.comp_of_eq harg_cont.continuousAt rfl
  have hdom_τ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Φ τ x, s₀ + (τ : ℂ) * (s - s₀)) ∈ BallC n R_dom ×ˢ ball s₀ δ_dom := fun τ hτ ↦ by
    let τI : flowInterval := ⟨τ, Icc_zero_one_subset_flowInterval hτ⟩
    have hγ_τ : s₀ + (τ : ℂ) * (s - s₀) = γ_s τ := by
      dsimp only [γ_s, clampCurve]; rw [clampFlow_coe_of_mem τI.2]
    rw [hγ_τ]; exact ⟨hΦ_mem τI xB, hγs_mem τ⟩
  refine contact_ode_eval_one (a := a) (hΦ0 x hxB) hK_cont (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ (hΦt τ hτ).2.2.2 x hxB)
    (fun τ hτ ↦ (hdom (Φ τ x, s₀ + (τ : ℂ) * (s - s₀)) (hdom_τ τ hτ)).1)
    (fun τ hτ ↦ (hdom (Φ τ x, s₀ + (τ : ℂ) * (s - s₀)) (hdom_τ τ hτ)).2.2.2)
  let τI : flowInterval := ⟨τ, Icc_zero_one_subset_flowInterval hτ⟩
  have hclamp_τ : clampFlow τ = τI := projIcc_of_mem le_flowInterval τI.2
  rw [smul_eq_mul, extendOnBall_of_mem _ hxB, hclamp_τ, ← hΦΨ τI xB]
  dsimp only [γ_s, clampCurve]; rw [clampFlow_coe_of_mem τI.2]

/-- Variant of `exists_contact_trivialization_nhds` phrased with the scalar complex derivative
`deriv (fun z : ℂ ↦ F (p.1, z)) p.2` on the left-hand side of the infinitesimal contact equation. -/
theorem exists_contact_trivialization_nhds_of_deriv {n : ℕ}
    {F a : (Fin n → ℂ) × ℂ → ℂ} {V : (Fin n → ℂ) × ℂ → (Fin n → ℂ)} {s₀ : ℂ}
    (hF : AnalyticAt ℂ F (0, s₀)) (ha : AnalyticAt ℂ a (0, s₀))
    (hV : AnalyticAt ℂ V (0, s₀)) (hV0 : ∀ᶠ s in 𝓝 s₀, V (0, s) = 0)
    (hpde : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 (0, s₀),
      deriv (fun z : ℂ ↦ F (p.1, z)) p.2 =
        a p * F p + fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 (V p)) :
    ∀ᶠ s in 𝓝 s₀,
      ∃ (Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)) (u : (Fin n → ℂ) → ℂ),
        0 ∈ Θ.source ∧ Θ 0 = 0 ∧ AnalyticOnNhd ℂ Θ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target ∧
        AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 0, F (Θ x, s) = u x * F (x, s₀) :=
  exists_contact_trivialization_nhds hF ha hV hV0 hpde

end ContactTrivialization

/-! ### 4. Connectedness of `ℂ \ S` for Finite `S` and Locally Constant Equivalence Relations -/

section ComplFiniteConnected

/-- For any finite subset `S ⊆ ℂ`, the complement `Sᶜ = ℂ \ S` is path-connected. -/
theorem isPathConnected_compl_finite_complex {S : Set ℂ} (hS : S.Finite) : IsPathConnected Sᶜ :=
  hS.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)

/-- For any finite subset `S ⊆ ℂ`, the complement `Sᶜ = ℂ \ S` is connected. -/
theorem isConnected_compl_finite_complex {S : Set ℂ} (hS : S.Finite) : IsConnected Sᶜ :=
  (isPathConnected_compl_finite_complex hS).isConnected

/-- For any finite subset `S ⊆ ℂ`, the complement `Sᶜ = ℂ \ S` is preconnected. -/
theorem isPreconnected_compl_finite_complex {S : Set ℂ} (hS : S.Finite) : IsPreconnected Sᶜ :=
  (isConnected_compl_finite_complex hS).isPreconnected

/-- **Propagation of a locally holding symmetric transitive relation on `ℂ \ S` (`S` finite).**
If `S ⊆ ℂ` is finite and `R : ℂ → ℂ → Prop` is reflexive outside `S`, symmetric, transitive, and
holds locally around every point `z₀ ∉ S`, then `R z₁ z₂` holds for all `z₁, z₂ ∉ S`. -/
theorem rel_of_locally_rel_on_compl_finite {S : Set ℂ} (hS : S.Finite)
    {R : ℂ → ℂ → Prop} (hrefl : ∀ z ∉ S, R z z) (hsymm : ∀ ⦃w₁ w₂⦄, R w₁ w₂ → R w₂ w₁)
    (htrans : ∀ ⦃w₁ w₂ w₃⦄, R w₁ w₂ → R w₂ w₃ → R w₁ w₃)
    (hloc : ∀ z₀ ∉ S, ∀ᶠ z in 𝓝 z₀, R z₀ z) {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ S) (hz₂ : z₂ ∉ S) :
    R z₁ z₂ := by
  have hSc_open : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  let U : Set ℂ := {z ∈ Sᶜ | R z₁ z}; let W : Set ℂ := {z ∈ Sᶜ | ¬ R z₁ z}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun w ⟨hwS, hwR⟩ ↦ by
    filter_upwards [hSc_open.mem_nhds hwS, hloc w hwS] with z hzS hwz using ⟨hzS, htrans hwR hwz⟩
  have hW_open : IsOpen W := isOpen_iff_mem_nhds.mpr fun w ⟨hwS, hnwR⟩ ↦ by
    filter_upwards [hSc_open.mem_nhds hwS, hloc w hwS] with z hzS hwz
      using ⟨hzS, fun hzR ↦ hnwR (htrans hzR (hsymm hwz))⟩
  by_contra hnot
  have hcover : Sᶜ ⊆ U ∪ W := fun z hz ↦
    (Classical.em (R z₁ z)).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩)
  obtain ⟨z, -, hzU, hzW⟩ := isPreconnected_compl_finite_complex hS U W hU_open hW_open hcover
    ⟨z₁, hz₁, hz₁, hrefl z₁ hz₁⟩ ⟨z₂, hz₂, hz₂, hnot⟩
  exact hzW.2 hzU.2

/-- Specialization of `rel_of_locally_rel_on_compl_finite` to a bundled `Equivalence R`. -/
theorem rel_of_locally_rel_on_compl_finite_of_equivalence {S : Set ℂ} (hS : S.Finite)
    {R : ℂ → ℂ → Prop} (hR : Equivalence R) (hloc : ∀ z₀ ∉ S, ∀ᶠ z in 𝓝 z₀, R z₀ z)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ S) (hz₂ : z₂ ∉ S) : R z₁ z₂ :=
  rel_of_locally_rel_on_compl_finite hS (fun z _ ↦ hR.refl z)
    (fun _ _ h ↦ hR.symm h) (fun _ _ _ h₁ h₂ ↦ hR.trans h₁ h₂) hloc hz₁ hz₂

end ComplFiniteConnected

/-! ### 5. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Real-rank sharpness of `isPreconnected_compl_finite_complex`**: over `ℝ` (`dim_ℝ = 1`),
removing even the singleton `{0}` disconnects the line into `(-∞, 0)` and `(0, ∞)`. -/
theorem not_isPreconnected_compl_singleton_real : ¬ IsPreconnected ({(0 : ℝ)}ᶜ : Set ℝ) := by
  intro hconn
  have hcover : ({(0 : ℝ)}ᶜ : Set ℝ) ⊆ Iio 0 ∪ Ioi 0 := fun x hx ↦
    lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx)
  obtain ⟨x, -, hx_lt, hx_gt⟩ := hconn (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi hcover
    ⟨-1, mem_compl_singleton_iff.mpr (by norm_num), by norm_num⟩
    ⟨1, mem_compl_singleton_iff.mpr (by norm_num), by norm_num⟩
  exact lt_asymm hx_lt hx_gt

/-- **Real-rank sharpness of `rel_of_locally_rel_on_compl_finite`**: on `ℝ \ {0}`, the same-sign
relation is reflexive on `ℝ \ {0}`, symmetric, transitive, and locally holds on a neighborhood of
every `x₀ ≠ 0`, yet `-1` and `1` are not related. -/
theorem exists_locally_rel_not_rel_compl_singleton_real :
    ∃ R : ℝ → ℝ → Prop, (∀ x ∉ ({(0 : ℝ)} : Set ℝ), R x x) ∧
      (∀ ⦃x y⦄, R x y → R y x) ∧ (∀ ⦃x y z⦄, R x y → R y z → R x z) ∧
      (∀ x₀ ∉ ({(0 : ℝ)} : Set ℝ), ∀ᶠ x in 𝓝 x₀, R x₀ x) ∧
      (-1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ) ∧ (1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ) ∧ ¬ R (-1) 1 := by
  refine ⟨fun x y ↦ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0), ?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · intro x hx
    exact (lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx)).elim
      (fun h ↦ Or.inr ⟨h, h⟩) (fun h ↦ Or.inl ⟨h, h⟩)
  · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩); exacts [Or.inl ⟨hy, hx⟩, Or.inr ⟨hy, hx⟩]
  · rintro x y z (⟨hx, hy⟩ | ⟨hx, hy⟩) (⟨hy', hz⟩ | ⟨hy', hz⟩)
    exacts [Or.inl ⟨hx, hz⟩, absurd hy (not_lt.mpr hy'.le),
      absurd hy' (not_lt.mpr hy.le), Or.inr ⟨hx, hz⟩]
  · intro x₀ hx₀
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx₀) with hlt | hgt
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx using Or.inr ⟨hlt, hx⟩
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx using Or.inl ⟨hgt, hx⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith

/-- **Sharpness of `V (0, s) = 0` in `exists_holomorphic_flow_fixing_zero`**: for the constant
nonzero analytic vector field `V _ = fun _ ↦ 1` on `(Fin 1 → ℂ) × ℂ`, at any `s ≠ s₀` no map
`Φ : ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ)` fixing `0` on `[0, 1]` can satisfy the ODE at `x = 0, t = 0`. -/
theorem not_exists_origin_fixing_flow_of_drift {s₀ s : ℂ} (hs : s ≠ s₀) :
    let V : (Fin 1 → ℂ) × ℂ → (Fin 1 → ℂ) := fun _ _ ↦ 1
    AnalyticAt ℂ V (0, s₀) ∧
    ¬ ∃ Φ : ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ), (∀ t ∈ Icc (0 : ℝ) 1, Φ t 0 = 0) ∧
        HasDerivAt (fun τ : ℝ ↦ Φ τ 0) (-((s - s₀) • V (Φ 0 0, s₀ + (0 : ℂ) * (s - s₀)))) 0 := by
  refine ⟨analyticAt_const, fun ⟨Φ, hΦ0, hderiv⟩ ↦ ?_⟩
  have hwithin_zero : HasDerivWithinAt (fun τ : ℝ ↦ Φ τ 0) 0 (Icc 0 1) 0 :=
    (hasDerivWithinAt_const 0 (Icc 0 1) (0 : Fin 1 → ℂ)).congr
      (fun τ hτ ↦ hΦ0 τ hτ) (hΦ0 0 (left_mem_Icc.mpr zero_le_one))
  have huniq := uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
  have heq := congrFun (huniq.eq_deriv (Icc 0 1) hderiv.hasDerivWithinAt hwithin_zero) 0
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply,
    neg_eq_zero, sub_eq_zero] at heq
  exact hs heq

/-- **Concrete non-vacuity witness for `exists_contact_trivialization_nhds`**: the 1-parameter
singular hypersurface family `F (x, s) = (1 + s) * (x 0) ^ 2` on `(Fin 1 → ℂ) × ℂ` near `s₀ = 0`,
driven by the nonzero origin-fixing analytic vector field `V (x, s) = fun _ ↦ (2 * (1 + s))⁻¹ * x 0`
with `a = 0`, satisfies every hypothesis of `exists_contact_trivialization_nhds` and yields local
origin-fixing biholomorphic contact trivializations for all `s` near `0`. -/
theorem exists_contact_trivialization_quadric_family :
    let F : (Fin 1 → ℂ) × ℂ → ℂ := fun p ↦ (1 + p.2) * (p.1 0) ^ 2
    let V : (Fin 1 → ℂ) × ℂ → (Fin 1 → ℂ) := fun p _ ↦ (2 * (1 + p.2))⁻¹ * p.1 0
    F (fun _ ↦ 1, 0) ≠ F (fun _ ↦ 1, 1) ∧ fderiv ℂ (fun x : Fin 1 → ℂ ↦ F (x, 0)) 0 = 0 ∧
    V (fun _ ↦ 1, 0) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ∃ (Θ : OpenPartialHomeomorph (Fin 1 → ℂ) (Fin 1 → ℂ)) (u : (Fin 1 → ℂ) → ℂ),
        0 ∈ Θ.source ∧ Θ 0 = 0 ∧ AnalyticOnNhd ℂ Θ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target ∧
        AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 0, F (Θ x, s) = u x * F (x, 0) := by
  intro F V
  let proj0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0
  have heval_an : ∀ p : (Fin 1 → ℂ) × ℂ, AnalyticAt ℂ (fun q : (Fin 1 → ℂ) × ℂ ↦ q.1 0) p :=
    fun p ↦ (proj0.comp (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).analyticAt p
  have hF_an : AnalyticAt ℂ F (0, 0) :=
    (analyticAt_const.add analyticAt_snd).mul ((heval_an (0, 0)).pow 2)
  have hV_an : AnalyticAt ℂ V (0, 0) :=
    analyticAt_pi_iff.mpr fun _ ↦ ((analyticAt_const.mul (analyticAt_const.add
      analyticAt_snd)).inv (by norm_num : (2 : ℂ) * (1 + (0 : ℂ)) ≠ 0)).mul (heval_an (0, 0))
  have hV0 : ∀ᶠ s in 𝓝 (0 : ℂ), V (0, s) = 0 := Eventually.of_forall fun s ↦ by ext _; simp [V]
  have hsq_deriv : ∀ x : Fin 1 → ℂ, HasFDerivAt (fun y : Fin 1 → ℂ ↦ (y 0) ^ 2)
      ((2 * x 0) • proj0) x := fun x ↦ by
    have hmul' : HasFDerivAt (fun y : Fin 1 → ℂ ↦ (y 0) ^ 2)
        (proj0 x • proj0 + proj0 x • proj0) x :=
      ((proj0.hasFDerivAt (x := x)).fun_mul (proj0.hasFDerivAt (x := x))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp [proj0]; ring)
    convert hmul' using 1; ext y; simp [smul_apply, proj0]; ring
  have hpde : ∀ᶠ p : (Fin 1 → ℂ) × ℂ in 𝓝 (0, 0),
      fderiv ℂ (fun z : ℂ ↦ F (p.1, z)) p.2 1 = (0 : (Fin 1 → ℂ) × ℂ → ℂ) p * F p +
        fderiv ℂ (fun y : Fin 1 → ℂ ↦ F (y, p.2)) p.1 (V p) := by
    filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_snd)).mem_nhds
      (by simp : 1 + ((0 : Fin 1 → ℂ), (0 : ℂ)).2 ≠ 0)] with p (hp : 1 + p.2 ≠ 0)
    have hd_s : HasDerivAt (fun z : ℂ ↦ (1 + z) * (p.1 0) ^ 2) ((p.1 0) ^ 2) p.2 := by
      simpa using ((hasDerivAt_const p.2 (1 : ℂ)).add (hasDerivAt_id p.2)).mul_const ((p.1 0) ^ 2)
    have hd_x := (hasFDerivAt_const (1 + p.2) p.1).fun_mul (hsq_deriv p.1)
    change deriv (fun z : ℂ ↦ (1 + z) * (p.1 0) ^ 2) p.2 =
      0 * F p + fderiv ℂ (fun y : Fin 1 → ℂ ↦ (1 + p.2) * (y 0) ^ 2) p.1 (V p)
    rw [hd_s.deriv, hd_x.fderiv, zero_mul, zero_add]
    simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      mul_zero, add_zero, proj0, V]
    field_simp [hp, (by norm_num : (2 : ℂ) ≠ 0)]
  refine ⟨by norm_num [F], ?_, ?_,
    exists_contact_trivialization_nhds hF_an analyticAt_const hV_an hV0 hpde⟩
  · have hd0 := (hasFDerivAt_const (1 + (0 : ℂ)) (0 : Fin 1 → ℂ)).fun_mul (hsq_deriv 0)
    have h0_eq : (1 + (0 : ℂ)) • ((2 * (0 : Fin 1 → ℂ) 0) • proj0) +
        (0 : Fin 1 → ℂ) 0 ^ 2 • (0 : (Fin 1 → ℂ) →L[ℂ] ℂ) = 0 := by ext y; simp
    rw [h0_eq] at hd0; exact hd0.fderiv
  · intro h0; have := congrFun h0 0; norm_num [V] at this

end Witnesses

end SingularityTheory
