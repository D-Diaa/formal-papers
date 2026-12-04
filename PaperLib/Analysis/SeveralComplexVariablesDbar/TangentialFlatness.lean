/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.HoloFrobenius
import PaperLib.Analysis.SeveralComplexVariablesDbar.HadamardFactor
import PaperLib.Analysis.SeveralComplexVariablesDbar.TomassiniExtension
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.LeviForm

/-!
# Tangential Flatness and Holomorphic Curve Extraction (Diederich–Fornæss Prop. 1)

This module proves that if a real-analytic pseudoconvex graph hypersurface `M = {graphDefFn φ = 0}`
in `ℂ³` contains an embedded real-analytic `3`-manifold `M_S` everywhere tangent to the complex
tangent bundle `H_ℝ(M) = ker(cdiff (graphDefFn φ))`, then `M` contains a nonconstant holomorphic
curve near the base point (`exists_holoCurve_of_cr3_in_complexTangent`).
-/

@[expose] public section

open Complex Filter Function Metric Real Set Topology
open scoped ComplexConjugate

namespace Complex

private noncomputable def tailProjCLM :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin 2))).comp
    (normalSplitCLE 2).toContinuousLinearMap

private lemma tailProjCLM_apply (w : EuclideanSpace ℂ (Fin 3)) :
    tailProjCLM w = euclideanTail w := rfl

/-! ### Section 4: Holomorphic Curve Extraction from Tangential Real-Analytic `3`-Manifold -/

section MainTheorem

private lemma uniform_psc_ineq_of_holo_graph {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    {p₀ : EuclideanSpace ℂ (Fin 3)}
    (hp₀_U : p₀ ∈ (imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2))
    {A : (ℂ × ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)} {G₀ : ℂ × ℂ → ℂ}
    (hG₀_an : AnalyticAt ℂ G₀ (0, 0)) (hG₀0 : G₀ (0, 0) = 0) :
    let Ψ : ℂ × (ℂ × ℂ) → EuclideanSpace ℂ (Fin 3) := fun q ↦
      p₀ + (q.1 + G₀ q.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) + tailEmb 1 (A q.2)
    let f : (ℂ × ℂ) → ℝ := fun z ↦ graphDefFn φ (Ψ (0, z))
    ∃ C ≥ (0 : ℝ), ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ v' : ℂ × ℂ,
      0 ≤ (TauCeti.leviForm f z v' v').re + C * ‖cdiff f z v'‖ * ‖v'‖ +
        C * ‖cdiff f z v'‖ ^ 2 := by
  intro Ψ f
  let r_ch : ℂ × (ℂ × ℂ) → ℝ := fun q ↦ graphDefFn φ (Ψ q)
  have hΨ_an : AnalyticAt ℂ Ψ (0, (0, 0)) :=
    (analyticAt_const.add
      ((((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).analyticAt _).add
        (hG₀_an.comp_of_eq ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).analyticAt _) rfl)).smul
        analyticAt_const)).add
      ((((tailEmb 1).comp A.toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).analyticAt _)
  have hΨ0 : Ψ (0, (0, 0)) = p₀ := by
    change p₀ + ((0 : ℂ) + G₀ (0, 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
      tailEmb 1 (A (0, 0)) = p₀
    rw [hG₀0, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, map_zero, map_zero]
    simp
  have hr_an : ∀ w ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2), AnalyticAt ℝ (graphDefFn φ) w :=
    fun w hw ↦ ((Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ)).analyticAt w).add
      ((hφ _ (ball_subset_ball (by linarith) hw)).comp ((imTailCLM 1).analyticAt w))
  have hU_open : IsOpen ((imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) :=
    isOpen_ball.preimage (imTailCLM 1).continuous
  have hr_ch_an : AnalyticAt ℝ r_ch (0, (0, 0)) :=
    (hr_an p₀ hp₀_U).comp_of_eq hΨ_an.restrictScalars hΨ0
  have hd2_cont : ContinuousAt (fun z : ℂ × ℂ ↦ fderiv ℝ (fderiv ℝ r_ch) (0, z)) (0, 0) :=
    hr_ch_an.fderiv.fderiv.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hpair_cont : ContinuousAt (fun z : ℂ × ℂ ↦ ((0 : ℂ), z)) (0, 0) :=
    continuousAt_const.prodMk continuousAt_id
  have hU_ev : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ)),
      Ψ (0, z) ∈ (imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2) :=
    hpair_cont.eventually
      (hΨ_an.continuousAt.eventually
        (by rw [hΨ0]; exact hU_open.mem_nhds hp₀_U))
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hd2_cont.eventually (ball_mem_nhds _ zero_lt_one)).and
      ((hpair_cont.eventually (hr_ch_an.eventually_analyticAt.and hΨ_an.eventually_analyticAt)).and
        hU_ev))
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ r_ch) (0, (0, 0))‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨2 * M, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds ((0 : ℂ), (0 : ℂ)) hδ₁] with z hz v'
  obtain ⟨hnorm, ⟨hr_chz, hΨz⟩, hUz⟩ := hδ₁_prop z hz
  have hM_bound : ‖fderiv ℝ (fderiv ℝ r_ch) (0, z)‖ ≤ M := by
    have hdist : ‖fderiv ℝ (fderiv ℝ r_ch) (0, z) - fderiv ℝ (fderiv ℝ r_ch) (0, (0, 0))‖ < 1 := by
      simpa [dist_eq_norm] using mem_ball_iff_norm.mp hnorm
    have := norm_sub_norm_le (fderiv ℝ (fderiv ℝ r_ch) (0, z))
      (fderiv ℝ (fderiv ℝ r_ch) (0, (0, 0)))
    linarith
  have hDΨ_1 : fderiv ℂ Ψ (0, z) (1, (0, 0)) = EuclideanSpace.single (0 : Fin 3) (1 : ℂ) := by
    let l : ℂ × (ℂ × ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
    have hd1 : HasFDerivAt (fun q : ℂ × (ℂ × ℂ) ↦ q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
        l (0, z) := l.hasFDerivAt
    have hG0d : DifferentiableAt ℂ G₀ z := by
      have hcomp : DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ Ψ (0, x)) z :=
        hΨz.differentiableAt.comp z ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
      have h0 : DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ (Ψ (0, x)).ofLp 0) z :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).differentiableAt.comp z hcomp
      have heq : (fun x ↦ (Ψ (0, x)).ofLp 0) = fun x ↦ p₀.ofLp 0 + G₀ x := funext fun x ↦ by
        simp [Ψ, tailEmb_apply_zero]
      rw [heq] at h0
      simpa using h0.sub (differentiableAt_const (p₀.ofLp 0))
    have hd2 : HasFDerivAt (fun q : ℂ × (ℂ × ℂ) ↦
        p₀ + G₀ q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) + tailEmb 1 (A q.2))
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).comp
          ((fderiv ℂ G₀ z).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) +
          ((tailEmb 1).comp A.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))
        (0, z) := by
      have ha : HasFDerivAt (fun q : ℂ × (ℂ × ℂ) ↦
          G₀ q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
          (((ContinuousLinearMap.id ℂ ℂ).smulRight
            (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).comp
            ((fderiv ℂ G₀ z).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))) (0, z) :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).hasFDerivAt.comp (0, z)
          (hG0d.hasFDerivAt.comp (0, z) hasFDerivAt_snd)
      have hb : HasFDerivAt (fun q : ℂ × (ℂ × ℂ) ↦ tailEmb 1 (A q.2))
          (((tailEmb 1).comp A.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))
          (0, z) := ((tailEmb 1).comp A.toContinuousLinearMap).hasFDerivAt.comp (0, z)
            hasFDerivAt_snd
      have hadd := ((hasFDerivAt_const p₀ (0, z)).add ha).add hb
      rw [zero_add] at hadd
      exact hadd
    have hsplit : Ψ = (fun q : ℂ × (ℂ × ℂ) ↦ q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) +
        fun q ↦ p₀ + G₀ q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) + tailEmb 1 (A q.2) :=
      funext fun q ↦ by simp only [Ψ, Pi.add_apply, add_smul]; abel
    have h00 : ((0 : ℂ), (0 : ℂ)) = 0 := rfl
    rw [hsplit, (hd1.add hd2).fderiv]
    simp [l, h00]
  have hcd_chain : ∀ v : ℂ × (ℂ × ℂ),
      cdiff r_ch (0, z) v = cdiff (graphDefFn φ) (Ψ (0, z)) (fderiv ℂ Ψ (0, z) v) := fun v ↦ by
    have hrd : DifferentiableAt ℝ (graphDefFn φ) (Ψ (0, z)) :=
      (hr_an (Ψ (0, z)) hUz).differentiableAt
    have hcomp : HasFDerivAt r_ch
        ((fderiv ℝ (graphDefFn φ) (Ψ (0, z))).comp
          ((fderiv ℂ Ψ (0, z)).restrictScalars ℝ)) (0, z) :=
      hrd.hasFDerivAt.comp (0, z) (hΨz.differentiableAt.hasFDerivAt.restrictScalars ℝ)
    rw [cdiff_apply, cdiff_apply, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]
  set a : ℂ := cdiff r_ch (0, z) (1, (0, 0))
  have ha_norm : 1 ≤ ‖a‖ := by
    have ha_eq : a = normalCoeff φ (imTailCLM 1 (Ψ (0, z))) := by
      dsimp only [a]
      rw [hcd_chain, hDΨ_1]
      have hcd_shift : cdiff (graphDefFn φ) (Ψ (0, z)) =
          cdiff (graphDefFn φ) (liftZeroCLM 1 (imTailCLM 1 (Ψ (0, z)))) := by
        ext v
        conv_lhs => rw [eq_liftZero_add_re_single_zero (Ψ (0, z))]
        simp only [cdiff_apply, fderiv_graphDefFn_add_real_single_zero]
      rw [hcd_shift]; rfl
    rw [ha_eq]; exact one_le_norm_normalCoeff hφ hUz
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha_norm; linarith
  have hcd_0 : cdiff r_ch (0, z) (0, v') = cdiff f z v' := by
    have hcomp : HasFDerivAt f
        ((fderiv ℝ r_ch (0, z)).comp (ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ))) z :=
      hr_chz.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (0 : ℂ) z)
    rw [cdiff_apply, cdiff_apply, hcomp.fderiv]
    simp [ContinuousLinearMap.inr_apply]
  set v₀ : ℂ := -a⁻¹ * cdiff f z v'
  have hv₀_norm : ‖v₀‖ ≤ ‖cdiff f z v'‖ := by
    dsimp only [v₀]
    rw [norm_mul, norm_neg, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha_norm)
  have hcd_zero : cdiff r_ch (0, z) (v₀, v') = 0 := by
    have hsplit : (v₀, v') = v₀ • ((1, (0, 0)) : ℂ × (ℂ × ℂ)) + (0, v') := by
      apply Prod.ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hcd_0]
    change v₀ * a + cdiff f z v' = 0
    dsimp only [v₀]
    field_simp [ha_ne]; ring
  have hL_nonneg : 0 ≤ (TauCeti.leviForm r_ch (0, z) (v₀, v') (v₀, v')).re := by
    have hLcomp := TauCeti.leviForm_comp_apply (f := graphDefFn φ) (g := Ψ)
      ((hr_an (Ψ (0, z)) hUz).contDiffAt (n := 2)) (hΨz.contDiffAt (n := 2)) (v₀, v') (v₀, v')
    have hcd_im : cdiff (graphDefFn φ) (Ψ (0, z)) (fderiv ℂ Ψ (0, z) (v₀, v')) = 0 :=
      (hcd_chain (v₀, v')).symm.trans hcd_zero
    change 0 ≤ (TauCeti.leviForm (graphDefFn φ ∘ Ψ) (0, z) (v₀, v') (v₀, v')).re
    rw [hLcomp, leviForm_graphDefFn_eq_redLevi hφ hUz hcd_im]
    exact hφ_levi _ hUz _
  have hLf_match : (TauCeti.leviForm r_ch (0, z) (0, v') (0, v')).re =
      (TauCeti.leviForm f z v' v').re := by
    have hcomp := TauCeti.leviForm_comp_apply (f := r_ch) (g := fun x : ℂ × ℂ ↦ ((0 : ℂ), x))
      (hr_chz.contDiffAt (n := 2)) (by fun_prop) v' v'
    have hder : fderiv ℂ (fun x : ℂ × ℂ ↦ ((0 : ℂ), x)) z v' = (0, v') := by
      rw [(hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) z).fderiv]; rfl
    rw [hder] at hcomp
    exact congrArg Complex.re hcomp.symm
  have hbilin_le : ∀ w₁ w₂ : ℂ × (ℂ × ℂ),
      |(TauCeti.leviForm r_ch (0, z) w₁ w₂).re| ≤ (M / 2) * ‖w₁‖ * ‖w₂‖ := fun w₁ w₂ ↦ by
    rw [TauCeti.re_leviForm_apply]
    have h1 : |fderiv ℝ (fderiv ℝ r_ch) (0, z) w₁ w₂| ≤ M * ‖w₁‖ * ‖w₂‖ := by
      calc |fderiv ℝ (fderiv ℝ r_ch) (0, z) w₁ w₂|
          = ‖fderiv ℝ (fderiv ℝ r_ch) (0, z) w₁ w₂‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ r_ch) (0, z) w₁‖ * ‖w₂‖ :=
            (fderiv ℝ (fderiv ℝ r_ch) (0, z) w₁).le_opNorm w₂
        _ ≤ (‖fderiv ℝ (fderiv ℝ r_ch) (0, z)‖ * ‖w₁‖) * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right
              ((fderiv ℝ (fderiv ℝ r_ch) (0, z)).le_opNorm w₁) (norm_nonneg w₂)
        _ ≤ (M * ‖w₁‖) * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM_bound (norm_nonneg w₁)) (norm_nonneg w₂)
    have h2 : |fderiv ℝ (fderiv ℝ r_ch) (0, z) (I • w₁) (I • w₂)| ≤ M * ‖w₁‖ * ‖w₂‖ := by
      have hn1 : ‖I • w₁‖ = ‖w₁‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      have hn2 : ‖I • w₂‖ = ‖w₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      calc |fderiv ℝ (fderiv ℝ r_ch) (0, z) (I • w₁) (I • w₂)|
          = ‖fderiv ℝ (fderiv ℝ r_ch) (0, z) (I • w₁) (I • w₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ r_ch) (0, z) (I • w₁)‖ * ‖I • w₂‖ :=
            (fderiv ℝ (fderiv ℝ r_ch) (0, z) (I • w₁)).le_opNorm _
        _ ≤ (‖fderiv ℝ (fderiv ℝ r_ch) (0, z)‖ * ‖I • w₁‖) * ‖I • w₂‖ :=
            mul_le_mul_of_nonneg_right
              ((fderiv ℝ (fderiv ℝ r_ch) (0, z)).le_opNorm _) (norm_nonneg _)
        _ ≤ (M * ‖w₁‖) * ‖w₂‖ := by
            rw [hn1, hn2]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM_bound (norm_nonneg w₁)) (norm_nonneg w₂)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_add_le (fderiv ℝ (fderiv ℝ r_ch) (0, z) w₁ w₂)
      (fderiv ℝ (fderiv ℝ r_ch) (0, z) (I • w₁) (I • w₂))]
  have hexpand : (TauCeti.leviForm r_ch (0, z) (v₀, v') (v₀, v')).re =
      (TauCeti.leviForm r_ch (0, z) (0, v') (0, v')).re +
      (TauCeti.leviForm r_ch (0, z) (v₀, 0) (0, v')).re +
      (TauCeti.leviForm r_ch (0, z) (0, v') (v₀, 0)).re +
      (TauCeti.leviForm r_ch (0, z) (v₀, 0) (v₀, 0)).re := by
    have hsp : (v₀, v') = ((v₀, (0 : ℂ × ℂ)) : ℂ × (ℂ × ℂ)) + (0, v') := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hsp]
    simp only [map_add, LinearMap.add_apply, Complex.add_re]
    ring
  have hn_v0 : ‖((v₀, (0 : ℂ × ℂ)) : ℂ × (ℂ × ℂ))‖ = ‖v₀‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v₀)]
  have hn_v' : ‖(((0 : ℂ), v') : ℂ × (ℂ × ℂ))‖ = ‖v'‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v')]
  have hb1 := hbilin_le (v₀, 0) (0, v')
  have hb2 := hbilin_le (0, v') (v₀, 0)
  have hb3 := hbilin_le (v₀, 0) (v₀, 0)
  rw [hn_v0, hn_v'] at hb1 hb2
  rw [hn_v0] at hb3
  have h12_bound : (M / 2) * ‖v₀‖ * ‖v'‖ ≤ (M / 2) * ‖cdiff f z v'‖ * ‖v'‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv₀_norm (by positivity)) (norm_nonneg v')
  have h3_bound : (M / 2) * ‖v₀‖ * ‖v₀‖ ≤ (M / 2) * ‖cdiff f z v'‖ ^ 2 := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hv₀_norm hv₀_norm (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have h1_le : (TauCeti.leviForm r_ch (0, z) (v₀, 0) (0, v')).re ≤
      (M / 2) * ‖cdiff f z v'‖ * ‖v'‖ := (le_abs_self _).trans (hb1.trans h12_bound)
  have h2_le : (TauCeti.leviForm r_ch (0, z) (0, v') (v₀, 0)).re ≤
      (M / 2) * ‖cdiff f z v'‖ * ‖v'‖ := by
    rw [mul_right_comm] at hb2
    exact (le_abs_self _).trans (hb2.trans h12_bound)
  have h3_le : (TauCeti.leviForm r_ch (0, z) (v₀, 0) (v₀, 0)).re ≤
      (M / 2) * ‖cdiff f z v'‖ ^ 2 := (le_abs_self _).trans (hb3.trans h3_bound)
  have hnn1 : 0 ≤ M * ‖cdiff f z v'‖ * ‖v'‖ := by positivity
  have hnn2 : 0 ≤ M * ‖cdiff f z v'‖ ^ 2 := by positivity
  rw [hexpand, hLf_match] at hL_nonneg
  linarith

/-- **Diederich–Fornæss Proposition 1 (Tangential `3`-Manifold Theorem)**: if a real-analytic
pseudoconvex graph hypersurface `M = {graphDefFn φ = 0}` in `ℂ³` contains an embedded real-analytic
`3`-manifold `M_S = graphLift φ (γ (ball 0 η))` everywhere tangent to `H_ℝ(M)`, then `M` contains a
nonconstant holomorphic curve inside `ball 0 R` for any `R` with `graphLift φ (γ 0) ∈ ball 0 R`. -/
theorem exists_holoCurve_of_cr3_in_complexTangent {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    {γ : (Fin 3 → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2)}
    (hγ : AnalyticOnNhd ℝ γ (ball 0 η))
    (hγ_ball : ∀ u ∈ ball (0 : Fin 3 → ℝ) η, γ u ∈ ball 0 (ρ / 2))
    (hinj : Function.Injective (fderiv ℝ γ 0))
    (hT : ∀ u ∈ ball (0 : Fin 3 → ℝ) η, ∀ w : Fin 3 → ℝ,
      cdiff (graphDefFn φ) (graphLift φ (γ u))
        (fderiv ℝ (fun v ↦ graphLift φ (γ v)) u w) = 0)
    {R : ℝ} (hR : graphLift φ (γ 0) ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) R) :
    ∃ (ε : ℝ) (σ : ℂ → EuclideanSpace ℂ (Fin 3)),
      0 < ε ∧ AnalyticOnNhd ℂ σ (ball 0 ε) ∧
      (∀ ζ ∈ ball (0 : ℂ) ε, σ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) R ∧
        graphDefFn φ (σ ζ) = 0) ∧
      ∃ ζ ∈ ball (0 : ℂ) ε, σ ζ ≠ σ 0 := by
  obtain ⟨A, P_inv, g₂, G₀, hPinv_an, hPinv0, hg₂_an, hg₂0, hDg₂0, hG₀_an, hG₀0, hgraph⟩ :=
    exists_holo_graph_of_cr3 hρ hη hφ hγ hγ_ball hinj hT
  let γ_M : (Fin 3 → ℝ) → EuclideanSpace ℂ (Fin 3) := fun u ↦ graphLift φ (γ u)
  let Ψ : ℂ × (ℂ × ℂ) → EuclideanSpace ℂ (Fin 3) := fun q ↦
    γ_M 0 + (q.1 + G₀ q.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) + tailEmb 1 (A q.2)
  have hΨ_an : AnalyticAt ℂ Ψ (0, (0, 0)) :=
    (analyticAt_const.add
      ((((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).analyticAt _).add
        (hG₀_an.comp_of_eq ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).analyticAt _) rfl)).smul
        analyticAt_const)).add
      ((((tailEmb 1).comp A.toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).analyticAt _)
  have hΨ0 : Ψ (0, (0, 0)) = γ_M 0 := by
    change γ_M 0 + ((0 : ℂ) + G₀ (0, 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
      tailEmb 1 (A (0, 0)) = γ_M 0
    rw [hG₀0, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, map_zero, map_zero]
    simp
  let r_ch : ℂ × (ℂ × ℂ) → ℝ := fun q ↦ graphDefFn φ (Ψ q)
  let f : (ℂ × ℂ) → ℝ := fun z ↦ r_ch (0, z)
  have hr_an : ∀ w ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2), AnalyticAt ℝ (graphDefFn φ) w :=
    fun w hw ↦ ((Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ)).analyticAt w).add
      ((hφ _ (ball_subset_ball (by linarith) hw)).comp ((imTailCLM 1).analyticAt w))
  have hU_open : IsOpen ((imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) :=
    isOpen_ball.preimage (imTailCLM 1).continuous
  have hγM0_U : γ_M 0 ∈ (imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2) := by
    change imTailCLM 1 (graphLift φ (γ 0)) ∈ ball 0 (ρ / 2)
    rw [imTailCLM_graphLift]; exact hγ_ball 0 (mem_ball_self hη)
  have hr_ch_an : AnalyticAt ℝ r_ch (0, (0, 0)) :=
    (hr_an (γ_M 0) hγM0_U).comp_of_eq hΨ_an.restrictScalars hΨ0
  have hf_an : AnalyticAt ℝ f (0, 0) :=
    hr_ch_an.comp (analyticAt_const.prod analyticAt_id)
  -- Case 1: `f =ᶠ[𝓝 (0, 0)] 0` ⇒ `ζ ↦ Ψ (0, (ζ, 0))` is a nonconstant holomorphic curve in `M`.
  by_cases hf_zero : f =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] fun _ ↦ (0 : ℝ)
  · let σ : ℂ → EuclideanSpace ℂ (Fin 3) := fun ζ ↦ Ψ (0, (ζ, 0))
    have hσ_an0 : AnalyticAt ℂ σ 0 :=
      hΨ_an.comp_of_eq (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
    have hσ0 : σ 0 = γ_M 0 := hΨ0
    have hσ_R : ∀ᶠ ζ in 𝓝 (0 : ℂ), σ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) R :=
      hσ_an0.continuousAt.eventually (by rw [hσ0]; exact isOpen_ball.mem_nhds hR)
    have hσ_r : ∀ᶠ ζ in 𝓝 (0 : ℂ), graphDefFn φ (σ ζ) = 0 :=
      (continuousAt_id.prodMk continuousAt_const).eventually (p := fun z : ℂ × ℂ ↦ f z = 0)
        hf_zero
    obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (hσ_an0.eventually_analyticAt.and (hσ_R.and hσ_r))
    refine ⟨ε, σ, hε, fun ζ hζ ↦ (hε_prop ζ hζ).1, fun ζ hζ ↦ (hε_prop ζ hζ).2,
      ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · intro heq
      have ht := congrArg euclideanTail heq
      simp only [σ, Ψ, hG₀0, zero_add, zero_smul, add_zero, euclideanTail_add, euclideanTail_smul,
        euclideanTail_single_zero, smul_zero, euclideanTail_tailEmb] at ht
      have hA0 : A (((ε / 2 : ℝ) : ℂ), 0) = 0 := by simpa using ht
      have hp0 := A.injective (hA0.trans (map_zero A).symm)
      have h1 : (((ε / 2 : ℝ) : ℂ)) = 0 := congrArg Prod.fst hp0
      have h2 : ε / 2 = 0 := Complex.ofReal_eq_zero.mp h1
      linarith
  -- Case 2: `f ≢ 0` near `(0, 0)`. Introduce `u(z₁, z₂) = z₂.re - g₂(z₁.re, z₁.im, z₂.im)`.
  let π₃ : (ℂ × ℂ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ ![z.1.re, z.1.im, z.2.im]
        map_add' := fun z w ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp }
  let u : (ℂ × ℂ) → ℝ := fun z ↦ z.2.re - g₂ (π₃ z)
  have hu_an : AnalyticAt ℝ u (0, 0) :=
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).analyticAt _).sub
      (hg₂_an.comp_of_eq (π₃.analyticAt _) (map_zero π₃))
  let Φ : (Fin 3 → ℝ) → ℂ × ℂ := fun p ↦ ((p 0 : ℂ) + I * (p 1 : ℂ), (g₂ p : ℂ) + I * (p 2 : ℂ))
  have hΦ_an : AnalyticAt ℝ Φ 0 := by
    let pr : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have h1 : AnalyticAt ℝ (fun p : Fin 3 → ℝ ↦ (p 0 : ℂ) + I * (p 1 : ℂ)) 0 :=
      ((Complex.ofRealCLM.comp (pr 0)).analyticAt 0).add
        (analyticAt_const.mul ((Complex.ofRealCLM.comp (pr 1)).analyticAt 0))
    have h2 : AnalyticAt ℝ (fun p : Fin 3 → ℝ ↦ (g₂ p : ℂ) + I * (p 2 : ℂ)) 0 :=
      ((Complex.ofRealCLM.analyticAt _).comp hg₂_an).add
        (analyticAt_const.mul ((Complex.ofRealCLM.comp (pr 2)).analyticAt 0))
    exact h1.prod h2
  have hΦ0 : Φ 0 = (0, 0) := by simp [Φ, hg₂0]
  have hπ₃_Φ : ∀ p : Fin 3 → ℝ, π₃ (Φ p) = p := fun p ↦ by
    ext i; fin_cases i <;> simp [π₃, Φ]
  have hu_Φ : ∀ p : Fin 3 → ℝ, u (Φ p) = 0 := fun p ↦ by
    dsimp only [u]; rw [hπ₃_Φ p]; simp [Φ]
  have hu_x2 : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ)), (cdiff u z (0, 1)).re = 1 := by
    have hπ00 : π₃ ((0 : ℂ), (0 : ℂ)) = 0 := map_zero π₃
    filter_upwards [hu_an.eventually_analyticAt,
      π₃.continuous.continuousAt.eventually (p := fun y ↦ AnalyticAt ℝ g₂ y)
        (by rw [hπ00]; exact hg₂_an.eventually_analyticAt)] with z _ hg2z
    have hd : HasFDerivAt u (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
        (fderiv ℝ g₂ (π₃ z)).comp π₃) z :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.sub
        (hg2z.differentiableAt.hasFDerivAt.comp z π₃.hasFDerivAt)
    have hπ0 : π₃ (0, (1 : ℂ)) = 0 := by ext i; fin_cases i <;> simp [π₃]
    rw [cdiff_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, hd.fderiv, sub_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, ContinuousLinearMap.coe_snd', hπ0, map_zero]
    simp
  -- Tangent CR frame `v₁(p), v₂(p)` on `N = Φ(ball)`.
  let gx : (Fin 3 → ℝ) → ℝ := fun p ↦ fderiv ℝ g₂ p ![1, 0, 0]
  let gy : (Fin 3 → ℝ) → ℝ := fun p ↦ fderiv ℝ g₂ p ![0, 1, 0]
  let gt : (Fin 3 → ℝ) → ℝ := fun p ↦ fderiv ℝ g₂ p ![0, 0, 1]
  let c₁ : (Fin 3 → ℝ) → ℝ := fun p ↦ -(gy p + gt p * gx p) / (1 + (gt p) ^ 2)
  let c₂ : (Fin 3 → ℝ) → ℝ := fun p ↦ (gx p - gt p * gy p) / (1 + (gt p) ^ 2)
  let v₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ ![1, 0, c₁ p]
  let v₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ ![0, 1, c₂ p]
  have hgx_an : AnalyticAt ℝ gx 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (![1, 0, 0] : Fin 3 → ℝ)).analyticAt _).comp hg₂_an.fderiv
  have hgy_an : AnalyticAt ℝ gy 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (![0, 1, 0] : Fin 3 → ℝ)).analyticAt _).comp hg₂_an.fderiv
  have hgt_an : AnalyticAt ℝ gt 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (![0, 0, 1] : Fin 3 → ℝ)).analyticAt _).comp hg₂_an.fderiv
  have hv₁_an : AnalyticAt ℝ v₁ 0 := by
    have hd : 1 + (gt 0) ^ 2 ≠ 0 := by positivity
    have hc1 : AnalyticAt ℝ c₁ 0 :=
      (hgy_an.add (hgt_an.mul hgx_an)).neg.div (analyticAt_const.add (hgt_an.pow 2)) hd
    exact analyticAt_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_const
      · exact hc1
  have hv₂_an : AnalyticAt ℝ v₂ 0 := by
    have hd : 1 + (gt 0) ^ 2 ≠ 0 := by positivity
    have hc2 : AnalyticAt ℝ c₂ 0 :=
      (hgx_an.sub (hgt_an.mul hgy_an)).div (analyticAt_const.add (hgt_an.pow 2)) hd
    exact analyticAt_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_const
      · exact hc2
  let v_N : (Fin 3 → ℝ) → ℂ × ℂ := fun p ↦ fderiv ℝ Φ p (v₁ p)
  have hv_N_an : AnalyticAt ℝ v_N 0 :=
    ((ContinuousLinearMap.id ℝ ((Fin 3 → ℝ) →L[ℝ] ℂ × ℂ)).analyticAt_bilinear _).comp
      (hΦ_an.fderiv.prod hv₁_an)
  -- Properties of `v₁, v₂` and `v_N` near `0`.
  have hv_props : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
      fderiv ℝ Φ p (v₂ p) = I • v_N p ∧ (v_N p).1 = 1 ∧ cdiff u (Φ p) (v_N p) = 0 ∧
      fderiv ℝ (fun x ↦ γ_M (P_inv x)) p (v₂ p) =
        I • fderiv ℝ (fun x ↦ γ_M (P_inv x)) p (v₁ p) := by
    have hΨ_p : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), AnalyticAt ℂ Ψ (0, Φ p) :=
      (continuousAt_const.prodMk hΦ_an.continuousAt).eventually
        (p := fun q ↦ AnalyticAt ℂ Ψ q) (by dsimp only; rw [hΦ0]; exact hΨ_an.eventually_analyticAt)
    have hu_p : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), AnalyticAt ℝ u (Φ p) :=
      hΦ_an.continuousAt.eventually (by rw [hΦ0]; exact hu_an.eventually_analyticAt)
    filter_upwards [hgraph.eventually_nhds, hg₂_an.eventually_analyticAt,
      hΦ_an.eventually_analyticAt, hΨ_p, hu_p] with p hgr_p hg₂p hΦp hΨp hup
    have hdenom : 1 + (gt p) ^ 2 ≠ 0 := by positivity
    have hΦ_d : ∀ w : Fin 3 → ℝ, fderiv ℝ Φ p w =
        ((w 0 : ℂ) + I * (w 1 : ℂ), (fderiv ℝ g₂ p w : ℂ) + I * (w 2 : ℂ)) :=
      fderiv_graphPhi_apply hg₂p.differentiableAt
    have hDg₂_v1 : fderiv ℝ g₂ p (v₁ p) = gx p + c₁ p * gt p := by
      have hv : v₁ p = ![1, 0, 0] + c₁ p • ![0, 0, 1] := by ext i; fin_cases i <;> simp [v₁]
      rw [hv, map_add, map_smul, smul_eq_mul]
    have hDg₂_v2 : fderiv ℝ g₂ p (v₂ p) = gy p + c₂ p * gt p := by
      have hv : v₂ p = ![0, 1, 0] + c₂ p • ![0, 0, 1] := by ext i; fin_cases i <;> simp [v₂]
      rw [hv, map_add, map_smul, smul_eq_mul]
    have hJ : fderiv ℝ Φ p (v₂ p) = I • v_N p := by
      dsimp only [v_N]; rw [hΦ_d (v₂ p), hΦ_d (v₁ p), hDg₂_v1, hDg₂_v2]
      apply Prod.ext
      · simp [v₁, v₂]
      · change ((gy p + c₂ p * gt p : ℝ) : ℂ) + I * (c₂ p : ℂ) =
          I * (((gx p + c₁ p * gt p : ℝ) : ℂ) + I * (c₁ p : ℂ))
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero,
            one_mul, zero_add]
          dsimp only [c₁, c₂]; field_simp [hdenom]; ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.add_re, Complex.mul_re, zero_mul, one_mul, zero_add,
            sub_zero, add_zero]
          dsimp only [c₁, c₂]; field_simp [hdenom]; ring
    have hv1_eq : (v_N p).1 = 1 := by dsimp only [v_N]; rw [hΦ_d (v₁ p)]; simp [v₁]
    have hcd_u : cdiff u (Φ p) (v_N p) = 0 := by
      have hDu : ∀ w : Fin 3 → ℝ, fderiv ℝ u (Φ p) (fderiv ℝ Φ p w) = 0 := fun w ↦ by
        have hd := (hup.differentiableAt.hasFDerivAt.comp p hΦp.differentiableAt.hasFDerivAt).fderiv
        have hcomp : u ∘ Φ = fun _ ↦ (0 : ℝ) := funext hu_Φ
        rw [hcomp, fderiv_const_apply] at hd
        have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L w) hd
        simpa using this.symm
      rw [cdiff_apply, ← hJ, hDu (v₁ p), hDu (v₂ p)]; simp
    have hJ_M : fderiv ℝ (fun x ↦ γ_M (P_inv x)) p (v₂ p) =
        I • fderiv ℝ (fun x ↦ γ_M (P_inv x)) p (v₁ p) := by
      have hev : (fun x ↦ γ_M (P_inv x)) =ᶠ[𝓝 p] fun x ↦ Ψ (0, Φ x) :=
        hgr_p.mono fun x hx ↦ by simp only [Ψ, zero_add]; exact hx.2
      rw [hev.fderiv_eq]
      have hΨ0p : DifferentiableAt ℂ (fun z ↦ Ψ (0, z)) (Φ p) :=
        hΨp.differentiableAt.comp (Φ p)
          ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
      have hcomp : HasFDerivAt (fun x ↦ Ψ (0, Φ x))
          (((fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ p)).restrictScalars ℝ).comp (fderiv ℝ Φ p)) p :=
        (hΨ0p.hasFDerivAt.restrictScalars ℝ).comp p hΦp.differentiableAt.hasFDerivAt
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        hJ, map_smul, v_N]
    exact ⟨hJ, hv1_eq, hcd_u, hJ_M⟩
  -- Analytic Levi scalar `Lu(p) = (leviForm u (Φ p) (v_N p) (v_N p)).re` along `N`.
  let Lu : (Fin 3 → ℝ) → ℝ := fun p ↦ (TauCeti.leviForm u (Φ p) (v_N p) (v_N p)).re
  have hLu_an : AnalyticAt ℝ Lu 0 := by
    have h2 : AnalyticAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) (Φ p)) 0 :=
      hu_an.fderiv.fderiv.comp_of_eq hΦ_an hΦ0
    have hJ : AnalyticAt ℝ (fun p ↦ I • v_N p) 0 :=
      (((I : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ).analyticAt _ |>.comp hv_N_an
    have h_eq : Lu = fun p ↦ (fderiv ℝ (fderiv ℝ u) (Φ p) (v_N p) (v_N p) +
        fderiv ℝ (fderiv ℝ u) (Φ p) (I • v_N p) (I • v_N p)) / 4 :=
      funext fun p ↦ TauCeti.re_leviForm_apply u (Φ p) (v_N p) (v_N p)
    rw [h_eq]
    have hbil1 : AnalyticAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) (Φ p) (v_N p)) 0 :=
      ((ContinuousLinearMap.id ℝ ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ)).analyticAt_bilinear _).comp
        (h2.prod hv_N_an)
    have hterm1 : AnalyticAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) (Φ p) (v_N p) (v_N p)) 0 :=
      ((ContinuousLinearMap.id ℝ ((ℂ × ℂ) →L[ℝ] ℝ)).analyticAt_bilinear _).comp
        (hbil1.prod hv_N_an)
    have hbil2 : AnalyticAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) (Φ p) (I • v_N p)) 0 :=
      ((ContinuousLinearMap.id ℝ ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ)).analyticAt_bilinear _).comp
        (h2.prod hJ)
    have hterm2 : AnalyticAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) (Φ p) (I • v_N p) (I • v_N p)) 0 :=
      ((ContinuousLinearMap.id ℝ ((ℂ × ℂ) →L[ℝ] ℝ)).analyticAt_bilinear _).comp
        (hbil2.prod hJ)
    exact (hterm1.add hterm2).div analyticAt_const (by norm_num)
  -- Subcase 2a: `Lu ≡ 0` near `0` ⇒ `v₁, v₂` is involutive ⇒ `exists_holoCurve_of_involutive_2d`!
  by_cases hLu_zero : Lu =ᶠ[𝓝 (0 : Fin 3 → ℝ)] fun _ ↦ (0 : ℝ)
  · let γ_P : (Fin 3 → ℝ) → EuclideanSpace ℂ (Fin 3) := fun p ↦ γ_M (P_inv p)
    have hγP_an : AnalyticAt ℝ γ_P 0 := by
      have hgl : AnalyticAt ℝ (graphLift φ) (γ 0) :=
        ((liftZeroCLM 1).analyticAt (γ 0)).sub
          (((Complex.ofRealCLM.analyticAt _).comp
            (hφ (γ 0) (ball_subset_ball (by linarith) (hγ_ball 0 (mem_ball_self hη))))).smul
              analyticAt_const)
      exact (hgl.comp (hγ 0 (mem_ball_self hη))).comp_of_eq hPinv_an hPinv0
    have hγP_R : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), γ_P p ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) R :=
      hγP_an.continuousAt.eventually (p := fun w ↦ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) R)
        (by rw [show γ_P 0 = γ_M 0 by simp [γ_P, hPinv0]]; exact isOpen_ball.mem_nhds hR)
    have hu_p_ev : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), AnalyticAt ℝ u (Φ p) :=
      hΦ_an.continuousAt.eventually (by rw [hΦ0]; exact hu_an.eventually_analyticAt)
    have hall := hγP_an.eventually_analyticAt.and (hv₁_an.eventually_analyticAt.and
      (hv₂_an.eventually_analyticAt.and (hv_props.and (hLu_zero.and (hγP_R.and
        (hΦ_an.eventually_analyticAt.and (hu_p_ev.and
          (hgraph.and hg₂_an.eventually_analyticAt))))))))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff_ball.mp hall
    have hγP_cd : ContDiffOn ℝ 2 γ_P (ball 0 δ) := fun p hp ↦
      ((hδ_prop p hp).1.contDiffAt (n := 2)).contDiffWithinAt
    have hv₁_cd : ContDiffOn ℝ 1 v₁ (ball 0 δ) := fun p hp ↦
      ((hδ_prop p hp).2.1.contDiffAt (n := 1)).contDiffWithinAt
    have hv₂_cd : ContDiffOn ℝ 1 v₂ (ball 0 δ) := fun p hp ↦
      ((hδ_prop p hp).2.2.1.contDiffAt (n := 1)).contDiffWithinAt
    have hJ_ball : ∀ p ∈ ball (0 : Fin 3 → ℝ) δ,
        fderiv ℝ γ_P p (v₂ p) = I • fderiv ℝ γ_P p (v₁ p) :=
      fun p hp ↦ (hδ_prop p hp).2.2.2.1.2.2.2
    have hX0_ne : fderiv ℝ γ_P 0 (v₁ 0) ≠ 0 := by
      intro h0
      have ht := congrArg euclideanTail h0
      have hgr_nhds : γ_P =ᶠ[𝓝 (0 : Fin 3 → ℝ)] (fun z ↦ Ψ (0, z)) ∘ Φ :=
        hgraph.mono fun x hx ↦ by simp only [γ_P, Function.comp_def, Ψ, zero_add]; exact hx.2
      have hΨ0d : DifferentiableAt ℂ (fun z ↦ Ψ (0, z)) (Φ 0) := by
        rw [hΦ0]
        exact hΨ_an.differentiableAt.comp (0, 0)
          ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
      have hcomp := ((hΨ0d.hasFDerivAt.restrictScalars ℝ).comp 0
        hΦ_an.differentiableAt.hasFDerivAt).fderiv
      rw [hgr_nhds.fderiv_eq, hcomp] at ht
      have htail_Ψ : euclideanTail (fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ 0) (v_N 0)) = A (v_N 0) := by
        have hcomp_t : euclideanTail ∘ (fun z ↦ Ψ (0, z)) =
            fun z ↦ euclideanTail (γ_M 0) + A z := funext fun z ↦ by
          simp [Ψ, euclideanTail_add, euclideanTail_smul, euclideanTail_single_zero,
            euclideanTail_tailEmb]
        have hd1 : HasFDerivAt (fun z ↦ euclideanTail (Ψ (0, z)))
            (tailProjCLM.comp (fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ 0))) (Φ 0) := by
          have htp : (fun z ↦ euclideanTail (Ψ (0, z))) = fun z ↦ tailProjCLM (Ψ (0, z)) :=
            funext fun z ↦ (tailProjCLM_apply _).symm
          rw [htp]
          exact tailProjCLM.hasFDerivAt.comp (Φ 0) hΨ0d.hasFDerivAt
        have hd2 : HasFDerivAt (fun z ↦ euclideanTail (γ_M 0) + A z) A.toContinuousLinearMap
            (Φ 0) := by
          have hadd := (hasFDerivAt_const (euclideanTail (γ_M 0)) (Φ 0)).add A.hasFDerivAt
          rw [zero_add] at hadd
          exact hadd
        have heq := hd1.unique (by rwa [← hcomp_t] at hd2)
        have hval := congrArg (fun L : (ℂ × ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ L (v_N 0)) heq
        simpa [tailProjCLM_apply] using hval
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at ht
      change euclideanTail (fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ 0) (v_N 0)) = 0 at ht
      rw [htail_Ψ] at ht
      have hv0 := A.injective (ht.trans (map_zero A).symm)
      have h1 : (v_N 0).1 = 1 := (hδ_prop 0 (mem_ball_self hδ)).2.2.2.1.2.1
      rw [hv0] at h1; exact one_ne_zero h1.symm
    -- Show `[v₁, v₂] p ∈ span_ℝ(v₁ p, v₂ p)` on `ball 0 δ` via `cartan_cdiff_submanifold_bracket`.
    have hinv_ball : ∀ p ∈ ball (0 : Fin 3 → ℝ) δ,
        ∃ α β : ℝ, lieBracket v₁ v₂ p = α • v₁ p + β • v₂ p := by
      intro p hp
      have hbr_I : fderiv ℝ u (Φ p) (I • fderiv ℝ Φ p (lieBracket v₁ v₂ p)) = 0 := by
        have hXr : ∀ᶠ x in 𝓝 p, fderiv ℝ u (Φ x) (I • fderiv ℝ Φ x (v₁ x)) = 0 := by
          filter_upwards [isOpen_ball.mem_nhds hp] with x hx
          have hcd := (hδ_prop x hx).2.2.2.1.2.2.1
          have := congrArg Complex.im hcd
          simp only [cdiff_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im]
            at this
          exact this
        have hYr : ∀ᶠ x in 𝓝 p, fderiv ℝ u (Φ x) (I • fderiv ℝ Φ x (v₂ x)) = 0 := by
          filter_upwards [isOpen_ball.mem_nhds hp] with x hx
          have hJ := (hδ_prop x hx).2.2.2.1.1
          have hcd := (hδ_prop x hx).2.2.2.1.2.2.1
          have hre : fderiv ℝ u (Φ x) (v_N x) = 0 := by
            simpa [cdiff_apply] using congrArg Complex.re hcd
          rw [hJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hre, neg_zero]
        have hcart := cartan_cdiff_submanifold_bracket
          ((hδ_prop p hp).2.2.2.2.2.2.1.contDiffAt (n := 2))
          ((hδ_prop p hp).2.2.2.2.2.2.2.1.contDiffAt (n := 2))
          ((hδ_prop p hp).2.1.differentiableAt)
          ((hδ_prop p hp).2.2.1.differentiableAt) hXr hYr
        rw [hcart, (hδ_prop p hp).2.2.2.1.1]
        change 4 * (TauCeti.leviForm u (Φ p) (v_N p) (I • v_N p)).im = 0
        rw [map_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
        have hL0 : Lu p = 0 := (hδ_prop p hp).2.2.2.2.1
        dsimp only [Lu] at hL0
        linarith
      set w := lieBracket v₁ v₂ p
      refine ⟨w 0, w 1, ?_⟩
      set d : ℝ := w 2 - w 0 * c₁ p - w 1 * c₂ p
      have hw_split : w - (w 0 • v₁ p + w 1 • v₂ p) = ![0, 0, d] := by
        ext i; fin_cases i <;> simp [v₁, v₂, d]; ring
      have hDu_I0 : fderiv ℝ u (Φ p) (I • fderiv ℝ Φ p ![0, 0, d]) = 0 := by
        have h1 : fderiv ℝ u (Φ p) (I • fderiv ℝ Φ p (v₁ p)) = 0 := by
          have := congrArg Complex.im (hδ_prop p hp).2.2.2.1.2.2.1
          simp only [cdiff_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im]
            at this
          exact this
        have h2 : fderiv ℝ u (Φ p) (I • fderiv ℝ Φ p (v₂ p)) = 0 := by
          have hre : fderiv ℝ u (Φ p) (v_N p) = 0 := by
            simpa [cdiff_apply] using congrArg Complex.re (hδ_prop p hp).2.2.2.1.2.2.1
          rw [(hδ_prop p hp).2.2.2.1.1, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hre,
            neg_zero]
        have hI_comm : ∀ (r : ℝ) (z : ℂ × ℂ), I • (r • z) = r • (I • z) := fun r z ↦ by
          apply Prod.ext <;> simp [Complex.real_smul, mul_left_comm]
        have hlin : I • fderiv ℝ Φ p ![0, 0, d] =
            I • fderiv ℝ Φ p w -
              (w 0 • (I • fderiv ℝ Φ p (v₁ p)) + w 1 • (I • fderiv ℝ Φ p (v₂ p))) := by
          rw [← hw_split, map_sub, map_add, map_smul, map_smul, smul_sub, smul_add,
            hI_comm, hI_comm]
        rw [hlin, map_sub, map_add, hbr_I, map_smul, h1, map_smul, h2]
        simp
      have hg₂p : AnalyticAt ℝ g₂ p := (hδ_prop p hp).2.2.2.2.2.2.2.2.2
      have hΦ_d0 : fderiv ℝ Φ p ![0, 0, d] = (0, ((d * gt p : ℝ) : ℂ) + I * (d : ℂ)) := by
        rw [fderiv_graphPhi_apply hg₂p.differentiableAt ![0, 0, d]]
        have hsm : (![0, 0, d] : Fin 3 → ℝ) = d • ![0, 0, 1] := by ext i; fin_cases i <;> simp
        apply Prod.ext
        · simp
        · rw [hsm, map_smul, smul_eq_mul]; simp [gt]
      have hDu_val : fderiv ℝ u (Φ p) (I • fderiv ℝ Φ p ![0, 0, d]) = -d * (1 + (gt p) ^ 2) := by
        have hdu : HasFDerivAt u (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
            (fderiv ℝ g₂ (π₃ (Φ p))).comp π₃) (Φ p) :=
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.sub
            (((by rw [hπ₃_Φ]; exact hg₂p.differentiableAt) :
                DifferentiableAt ℝ g₂ (π₃ (Φ p))).hasFDerivAt.comp (Φ p) π₃.hasFDerivAt)
        rw [hdu.fderiv, hΦ_d0, hπ₃_Φ]
        have hI : I • ((0 : ℂ), ((d * gt p : ℝ) : ℂ) + I * (d : ℂ)) =
            (0, ((-d : ℝ) : ℂ) + I * ((d * gt p : ℝ) : ℂ)) := by
          apply Prod.ext
          · simp
          · change I * (((d * gt p : ℝ) : ℂ) + I * (d : ℂ)) = _
            push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hI]
        have hπ_vec : π₃ (0, ((-d : ℝ) : ℂ) + I * ((d * gt p : ℝ) : ℂ)) =
            (d * gt p) • ![0, 0, 1] := by
          ext i; fin_cases i
          · simp [π₃]
          · simp [π₃]
          · simp [π₃]
        simp only [sub_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
          ContinuousLinearMap.coe_snd', hπ_vec, map_smul, smul_eq_mul]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, gt]
        ring
      rw [hDu_val] at hDu_I0
      have hpos : 1 + (gt p) ^ 2 ≠ 0 := by positivity
      have hd0 : d = 0 := by
        have := (mul_eq_zero.mp hDu_I0).resolve_right hpos
        linarith
      rw [hd0] at hw_split
      have hzero : w - (w 0 • v₁ p + w 1 • v₂ p) = 0 := by
        rw [hw_split]; ext i; fin_cases i <;> simp
      exact sub_eq_zero.mp hzero
    obtain ⟨ε, σ, hε, hσ_an, _, hσ_img, hσ_nc⟩ :=
      exists_holoCurve_of_involutive_2d hδ hγP_cd hv₁_cd hv₂_cd hJ_ball hX0_ne hinv_ball
    refine ⟨ε, σ, hε, hσ_an, fun ζ hζ ↦ ?_, hσ_nc⟩
    obtain ⟨p, hp, hσp⟩ := hσ_img ζ hζ
    rw [hσp]
    exact ⟨(hδ_prop p hp).2.2.2.2.2.1, graphDefFn_graphLift φ (γ (P_inv p))⟩
  -- Subcase 2b: `f ≢ 0` AND `Lu ≢ 0` near `0` ⇒ Hadamard factorization + Prop. 1 contradiction!
  exfalso
  -- Chart `Ξ(p, t) = (p 0 + I p 1, (t + g₂ p) + I p 2)` with `u(Ξ(p, t)) = t`, `Ξ(p, 0) = Φ p`.
  let Ξ : (Fin 3 → ℝ) × ℝ → ℂ × ℂ :=
    fun q ↦ ((q.1 0 : ℂ) + I * (q.1 1 : ℂ), ((q.2 + g₂ q.1 : ℝ) : ℂ) + I * (q.1 2 : ℂ))
  have hΞ_an : AnalyticAt ℝ Ξ ((0 : Fin 3 → ℝ), (0 : ℝ)) := by
    let pr : Fin 3 → (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
    have h1 : AnalyticAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 0 : ℂ) + I * (q.1 1 : ℂ)) (0, 0) :=
      ((Complex.ofRealCLM.comp (pr 0)).analyticAt _).add
        (analyticAt_const.mul ((Complex.ofRealCLM.comp (pr 1)).analyticAt _))
    have h2 : AnalyticAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
        ((q.2 + g₂ q.1 : ℝ) : ℂ) + I * (q.1 2 : ℂ)) (0, 0) :=
      ((Complex.ofRealCLM.analyticAt _).comp
        (((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).analyticAt _).add
          (hg₂_an.comp_of_eq ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).analyticAt _) rfl))).add
      (analyticAt_const.mul ((Complex.ofRealCLM.comp (pr 2)).analyticAt _))
    exact h1.prod h2
  have hΞ0 : Ξ (0, 0) = (0, 0) := by simp [Ξ, hg₂0]
  have hΞ_inv : ∀ z : ℂ × ℂ, Ξ (π₃ z, u z) = z := fun z ↦ by
    apply Prod.ext
    · apply Complex.ext <;> simp [Ξ, π₃]
    · apply Complex.ext <;> simp [Ξ, π₃, u]
  have hΞ_Φ : ∀ p : Fin 3 → ℝ, Ξ (p, 0) = Φ p := fun p ↦ by simp [Ξ, Φ]
  let F_ch : (Fin 3 → ℝ) × ℝ → ℝ := fun q ↦ f (Ξ q)
  have hFch_an : AnalyticAt ℝ F_ch (0, 0) := hf_an.comp_of_eq hΞ_an hΞ0
  -- On `{t = 0}`, `f(Φ p) = 0` and `Df(Φ p) = 0` (since `cdiff r_ch (0, Φ p) (0, ·)` kills `T N`).
  have hFch0 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), F_ch (p, 0) = 0 := by
    filter_upwards [hgraph] with p hp
    dsimp only [F_ch, f, r_ch]
    rw [hΞ_Φ]
    have hEq : Ψ (0, Φ p) = γ_M (P_inv p) := by simp only [Ψ, zero_add]; exact hp.2.symm
    rw [hEq]; exact graphDefFn_graphLift φ (γ (P_inv p))
  have hFch1 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), fderiv ℝ F_ch (p, 0) (0, 1) = 0 := by
    have hΨ_p : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), AnalyticAt ℂ Ψ (0, Φ p) :=
      (continuousAt_const.prodMk hΦ_an.continuousAt).eventually
        (p := fun q ↦ AnalyticAt ℂ Ψ q) (by dsimp only; rw [hΦ0]; exact hΨ_an.eventually_analyticAt)
    have hf_p : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), AnalyticAt ℝ f (Φ p) :=
      hΦ_an.continuousAt.eventually (by rw [hΦ0]; exact hf_an.eventually_analyticAt)
    have hU_p : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
        Ψ (0, Φ p) ∈ (imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2) := by
      have hpair_p : ContinuousAt (fun p ↦ ((0 : ℂ), Φ p)) (0 : Fin 3 → ℝ) :=
        continuousAt_const.prodMk hΦ_an.continuousAt
      exact hpair_p.eventually
        (p := fun q ↦ Ψ q ∈ (imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2))
        (by dsimp only; rw [hΦ0]
            exact hΨ_an.continuousAt.eventually
              (by rw [hΨ0]; exact hU_open.mem_nhds hγM0_U))
    filter_upwards [hgraph.eventually_nhds, hΦ_an.eventually_analyticAt, hΨ_p, hf_p, hU_p,
      hPinv_an.eventually_analyticAt, hg₂_an.eventually_analyticAt]
      with p hgr_p hΦp hΨp hfp hUp hPinvp hg₂p
    have hgr := hgr_p.self_of_nhds
    -- `cdiff f (Φ p)` is a `ℂ`-linear functional on `ℂ × ℂ` vanishing on `D Φ p (w)` for all `w`.
    have hcd_f_van : ∀ w : Fin 3 → ℝ, cdiff f (Φ p) (fderiv ℝ Φ p w) = 0 := fun w ↦ by
      have hΨ0d : DifferentiableAt ℂ (fun z ↦ Ψ (0, z)) (Φ p) :=
        hΨp.differentiableAt.comp (Φ p)
          ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
      have hrd : DifferentiableAt ℝ (graphDefFn φ) (Ψ (0, Φ p)) :=
        (hr_an (Ψ (0, Φ p)) hUp).differentiableAt
      have hcd_chain : ∀ v' : ℂ × ℂ,
          cdiff f (Φ p) v' = cdiff (graphDefFn φ) (Ψ (0, Φ p))
            (fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ p) v') := fun v' ↦ by
        have hcomp : HasFDerivAt (graphDefFn φ ∘ fun z ↦ Ψ (0, z))
            ((fderiv ℝ (graphDefFn φ) (Ψ (0, Φ p))).comp
              ((fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ p)).restrictScalars ℝ)) (Φ p) :=
          hrd.hasFDerivAt.comp (Φ p) (hΨ0d.hasFDerivAt.restrictScalars ℝ)
        rw [cdiff_apply, cdiff_apply, show f = graphDefFn φ ∘ fun z ↦ Ψ (0, z) from rfl,
          hcomp.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          map_smul]
      rw [hcd_chain]
      have hev : (fun x ↦ γ_M (P_inv x)) =ᶠ[𝓝 p] fun x ↦ Ψ (0, Φ x) :=
        hgr_p.mono fun x hx ↦ by simp only [Ψ, zero_add]; exact hx.2
      have hcomp1 : HasFDerivAt (fun x ↦ Ψ (0, Φ x))
          (((fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ p)).restrictScalars ℝ).comp (fderiv ℝ Φ p)) p :=
        (hΨ0d.hasFDerivAt.restrictScalars ℝ).comp p hΦp.differentiableAt.hasFDerivAt
      have hcomp2 : HasFDerivAt (fun x ↦ γ_M (P_inv x))
          ((fderiv ℝ γ_M (P_inv p)).comp (fderiv ℝ P_inv p)) p := by
        have hgl : DifferentiableAt ℝ (graphLift φ) (γ (P_inv p)) :=
          (((liftZeroCLM 1).analyticAt _).sub
            (((Complex.ofRealCLM.analyticAt _).comp
              (hφ _ (ball_subset_ball (by linarith) (hγ_ball (P_inv p) hgr.1)))).smul
                analyticAt_const)).differentiableAt
        have hγMd : DifferentiableAt ℝ γ_M (P_inv p) :=
          hgl.comp (P_inv p) (hγ (P_inv p) hgr.1).differentiableAt
        exact hγMd.hasFDerivAt.comp p hPinvp.differentiableAt.hasFDerivAt
      have hveq : fderiv ℂ (fun z ↦ Ψ (0, z)) (Φ p) (fderiv ℝ Φ p w) =
          fderiv ℝ γ_M (P_inv p) (fderiv ℝ P_inv p w) := by
        have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 3) ↦ L w)
          ((hcomp1.fderiv.symm.trans hev.fderiv_eq.symm).trans hcomp2.fderiv)
        exact this
      have hΨ_eq : Ψ (0, Φ p) = γ_M (P_inv p) := by simp only [Ψ, zero_add]; exact hgr.2.symm
      rw [hveq, hΨ_eq]
      exact hT (P_inv p) hgr.1 (fderiv ℝ P_inv p w)
    -- Evaluating `cdiff f (Φ p)` on `DΦ(e_0), DΦ(e_1), DΦ(e_2)` forces `cdiff f (Φ p) = 0`.
    have hΦ_d : ∀ w : Fin 3 → ℝ, fderiv ℝ Φ p w =
        ((w 0 : ℂ) + I * (w 1 : ℂ), (fderiv ℝ g₂ p w : ℂ) + I * (w 2 : ℂ)) :=
      fderiv_graphPhi_apply hg₂p.differentiableAt
    have hc2 : cdiff f (Φ p) (0, 1) = 0 := by
      have h2 := hcd_f_van ![0, 0, 1]
      rw [hΦ_d ![0, 0, 1]] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.ofReal_zero, Complex.ofReal_one] at h2
      have hv : ((0 : ℂ) + I * (0 : ℂ), (fderiv ℝ g₂ p ![0, 0, 1] : ℂ) + I * (1 : ℂ)) =
          ((gt p : ℂ) + I) • ((0, 1) : ℂ × ℂ) := by
        apply Prod.ext <;> simp [gt]
      rw [hv, map_smul, smul_eq_mul] at h2
      have hne : ((gt p : ℂ) + I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      exact (mul_eq_zero.mp h2).resolve_left hne
    have hre2 : fderiv ℝ f (Φ p) (0, 1) = 0 := by
      simpa [cdiff_apply] using congrArg Complex.re hc2
    -- Now `fderiv ℝ F_ch (p, 0) (0, 1) = fderiv ℝ f (Φ p) (0, 1) = 0`.
    have hline : HasDerivAt (fun t : ℝ ↦ Ξ (p, t)) (0, (1 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ (p 0 : ℂ) + I * (p 1 : ℂ)) 0 0 := hasDerivAt_const _ _
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t + g₂ p : ℝ) : ℂ) + I * (p 2 : ℂ)) 1 0 := by
        have ha : HasDerivAt (fun t : ℝ ↦ ((t + g₂ p : ℝ) : ℂ)) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).add_const (g₂ p)).ofReal_comp
        exact ha.add_const (I * (p 2 : ℂ))
      exact h1.prodMk h2
    have hfp' : HasFDerivAt f (fderiv ℝ f (Φ p)) (Ξ (p, 0)) := by
      rw [hΞ_Φ]; exact hfp.differentiableAt.hasFDerivAt
    have hline_F : HasDerivAt (fun t : ℝ ↦ F_ch (p, t)) (fderiv ℝ f (Φ p) (0, 1)) 0 := by
      change HasDerivAt (f ∘ fun t ↦ Ξ (p, t)) _ 0
      exact hfp'.comp_hasDerivAt 0 hline
    have hFch_d : DifferentiableAt ℝ F_ch (p, 0) := by
      have hΞp : DifferentiableAt ℝ Ξ (p, 0) := by
        have h1 : DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 0 : ℂ) + I * (q.1 1 : ℂ))
            (p, 0) := by fun_prop
        have h2 : DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
            ((q.2 + g₂ q.1 : ℝ) : ℂ) + I * (q.1 2 : ℂ)) (p, 0) :=
          (Complex.ofRealCLM.differentiableAt.comp (p, 0)
            (differentiableAt_snd.add (hg₂p.differentiableAt.comp (p, 0) differentiableAt_fst))).add
              (by fun_prop)
        exact h1.prodMk h2
      exact hfp'.differentiableAt.comp (p, 0) hΞp
    have hline_F2 : HasDerivAt (fun t : ℝ ↦ F_ch (p, t)) (fderiv ℝ F_ch (p, 0) (0, 1)) 0 :=
      hFch_d.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 p).prodMk (hasDerivAt_id 0))
    rw [hline_F2.unique hline_F, hre2]
  have hπu0 : (π₃ ((0 : ℂ), (0 : ℂ)), u ((0 : ℂ), (0 : ℂ))) = ((0 : Fin 3 → ℝ), (0 : ℝ)) := by
    have hπ00 : π₃ ((0 : ℂ), (0 : ℂ)) = 0 := map_zero π₃
    have hu00 : u ((0 : ℂ), (0 : ℂ)) = 0 := by dsimp only [u]; rw [hπ00, hg₂0]; simp
    exact Prod.ext hπ00 hu00
  have hFch_nz : ¬ (F_ch =ᶠ[𝓝 ((0 : Fin 3 → ℝ), (0 : ℝ))] fun _ ↦ (0 : ℝ)) := by
    intro h0
    apply hf_zero
    have hcont : ContinuousAt (fun z : ℂ × ℂ ↦ (π₃ z, u z)) (0, 0) :=
      π₃.continuous.continuousAt.prodMk hu_an.continuousAt
    have hpre : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ)), F_ch (π₃ z, u z) = 0 :=
      hcont.eventually (p := fun q ↦ F_ch q = 0) (by dsimp only; rw [hπu0]; exact h0)
    filter_upwards [hpre] with z hz
    dsimp only [F_ch] at hz
    rwa [hΞ_inv z] at hz
  obtain ⟨k, H_ch, hk2, hHch_an, hFch_eq, hHch0_nz⟩ :=
    hadamard_factor_pow hFch_an hFch0 hFch1 hFch_nz
  let H : ℂ × ℂ → ℝ := fun z ↦ H_ch (π₃ z, u z)
  have hH_an : AnalyticAt ℝ H (0, 0) :=
    hHch_an.comp_of_eq (π₃.analyticAt _ |>.prod hu_an) hπu0
  have hf_fact : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ)), f z = (u z) ^ k * H z := by
    have hcont : ContinuousAt (fun z : ℂ × ℂ ↦ (π₃ z, u z)) (0, 0) :=
      π₃.continuous.continuousAt.prodMk hu_an.continuousAt
    have hpre : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℂ)),
        F_ch (π₃ z, u z) = (u z) ^ k * H_ch (π₃ z, u z) :=
      hcont.eventually (p := fun q ↦ F_ch q = q.2 ^ k * H_ch q)
        (by dsimp only; rw [hπu0]; exact hFch_eq)
    filter_upwards [hpre] with z hz
    dsimp only [F_ch, H] at hz ⊢
    rwa [hΞ_inv z] at hz
  -- Establish the uniform pseudoconvexity inequality `0 ≤ Re L_f + C ‖∂f‖ ‖v'‖ + C ‖∂f‖²` near `0`.
  obtain ⟨C, hC, hpsc⟩ :=
    uniform_psc_ineq_of_holo_graph hρ hφ hφ_levi hγM0_U hG₀_an hG₀0
  -- Pick `p₁` near `0` with BOTH `H (Φ p₁) ≠ 0` and `Lu p₁ ≠ 0` (nonempty open + dense open!).
  let H_N : (Fin 3 → ℝ) → ℝ := fun p ↦ H (Φ p)
  have hHN_an : AnalyticAt ℝ H_N 0 := hH_an.comp_of_eq hΦ_an hΦ0
  have hHN_nz : ¬ (H_N =ᶠ[𝓝 (0 : Fin 3 → ℝ)] fun _ ↦ (0 : ℝ)) := by
    intro h0
    apply hHch0_nz
    filter_upwards [h0] with p hp
    dsimp only [H_N, H] at hp
    rwa [hπ₃_Φ p, hu_Φ p] at hp
  have hU_all := (hLu_an.eventually_analyticAt.and hHN_an.eventually_analyticAt).and
    (hv_props.and (hΦ_an.continuousAt.eventually
      (by rw [hΦ0]
          exact ((hu_an.eventually_analyticAt.and hH_an.eventually_analyticAt).and
            (hu_x2.eventually_nhds.and (hf_fact.eventually_nhds.and hpsc.eventually_nhds))))))
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.eventually_nhds_iff_ball.mp hU_all
  have hex_pLu : ∃ p₀ ∈ ball (0 : Fin 3 → ℝ) δ₂, Lu p₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hLu_zero (Filter.eventually_of_mem (ball_mem_nhds (0 : Fin 3 → ℝ) hδ₂) h)
  obtain ⟨p₀, hp₀, hLu_p₀⟩ := hex_pLu
  -- Find `p₁` near `p₀` with `Lu p₁ ≠ 0` and `H_N p₁ ≠ 0` via identity theorem on `ball 0 δ₂`.
  have hex_p1 : ∃ p₁ ∈ ball (0 : Fin 3 → ℝ) δ₂, Lu p₁ ≠ 0 ∧ H_N p₁ ≠ 0 := by
    by_contra h
    push Not at h
    have hLu_cont : ContinuousAt Lu p₀ := (hδ₂_prop p₀ hp₀).1.1.continuousAt
    have hHN_ev0 : H_N =ᶠ[𝓝 p₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hp₀,
        hLu_cont.eventually (isOpen_ne.mem_nhds hLu_p₀)] with p hp hLne
      exact h p hp hLne
    have hHN_ball : AnalyticOnNhd ℝ H_N (ball 0 δ₂) := fun p hp ↦ (hδ₂_prop p hp).1.2
    have hHN_all0 : ∀ p ∈ ball (0 : Fin 3 → ℝ) δ₂, H_N p = 0 :=
      hHN_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : Fin 3 → ℝ) δ₂).isPreconnected hp₀ hHN_ev0
    exact hHN_nz (Filter.eventually_of_mem (ball_mem_nhds (0 : Fin 3 → ℝ) hδ₂) hHN_all0)
  obtain ⟨p₁, hp₁, hLu_p1, hHN_p1⟩ := hex_p1
  have hprop1 := hδ₂_prop p₁ hp₁
  have hu_dir1 : ∀ᶠ t : ℝ in 𝓝 0, u (Φ p₁ + ((t : ℂ) • (0, (1 : ℂ)))) = t := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hπ : π₃ (Φ p₁ + ((t : ℂ) • (0, (1 : ℂ)))) = p₁ := by
      ext i; fin_cases i <;> simp [π₃, Φ]
    dsimp only [u]
    rw [hπ]
    simp [Φ]
  exact contradiction_of_pseudoconvex_power_factor hk2
    hprop1.2.2.1.1 hprop1.2.2.1.2 hu_dir1 hprop1.2.2.2.1 hHN_p1
    hprop1.2.1.2.2.1 hprop1.2.1.2.1 hLu_p1 hprop1.2.2.2.2.1 hC hprop1.2.2.2.2.2

end MainTheorem

end Complex
