/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanContourSplit

import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Green.Jordan
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Global Stability, Olech's Theorem, and Pullback Line-Flow Foundations

This module completes the planar global asymptotic stability architecture for $C^1$ Hurwitz vector
fields on $\mathbb{R}^2$ under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`):

* `orthogonalFlow_flux_ineq_on_exit_arc` — exit-arc orthogonal-trajectory flux bound via Green's
  divergence theorem
* `olech_global_stability_of_coercive` — Olech's global asymptotic stability theorem (1963),
  coercive form
* `olech_global_stability_of_injective` — Olech's global asymptotic stability theorem (1963),
  injective form
* `markus_yamabe_two_of_nonpos_diag` — planar Markus–Yamabe global stability under nonpositive
  diagonal Jacobian entries
* `markus_yamabe_two_of_nonvanishing_jac` — planar Markus–Yamabe global stability under
  nonvanishing diagonal or off-diagonal Jacobian products (Olech–Meisters)
* `hurwitz_angle_lift` — global continuous $(0, 2\pi)$ angular lift of $DF(p) v_\theta$
* `no_positive_chord_of_hurwitz` — pullback line-flow angle-trapping and no-positive-tangent
  obstruction
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold NNReal unitInterval

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.GlobalStabilityCapstone

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow
open PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity
open PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape
open PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanExitDomain
open PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanContourSplit

/-! ### Section 1: Orthogonal-Trajectory Flux Inequality on Exit Arc -/

private lemma planarJac_translate {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) (p₀ q : ℝ × ℝ) :
    planarJac (fun x ↦ F (x + p₀)) q = planarJac F (q + p₀) := by
  have hF_at : HasFDerivAt F (fderiv ℝ F (q + p₀)) (q + p₀) :=
    (hF.differentiable one_ne_zero (q + p₀)).hasFDerivAt
  have hcomp : HasFDerivAt (fun x ↦ F (x + p₀)) (fderiv ℝ F (q + p₀)) q :=
    hF_at.comp q ((hasFDerivAt_id q).add_const p₀)
  have hG_diff : DifferentiableAt ℝ (fun x ↦ F (x + p₀)) q :=
    (hF.comp (contDiff_id.add contDiff_const)).differentiable one_ne_zero q
  have h_eval : ∀ v : ℝ × ℝ,
      (planarJac (fun x ↦ F (x + p₀)) q 0 0 * v.1 +
       planarJac (fun x ↦ F (x + p₀)) q 0 1 * v.2,
       planarJac (fun x ↦ F (x + p₀)) q 1 0 * v.1 +
       planarJac (fun x ↦ F (x + p₀)) q 1 1 * v.2) =
      (planarJac F (q + p₀) 0 0 * v.1 + planarJac F (q + p₀) 0 1 * v.2,
       planarJac F (q + p₀) 1 0 * v.1 + planarJac F (q + p₀) 1 1 * v.2) := fun v ↦ by
    rw [planarJac_mulVec_eq_fderiv _ q hG_diff v,
      planarJac_mulVec_eq_fderiv F (q + p₀) hF_at.differentiableAt v,
      hcomp.fderiv, hF_at.fderiv]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using congrArg Prod.fst (h_eval (1, 0))
  · simpa using congrArg Prod.fst (h_eval (0, 1))
  · simpa using congrArg Prod.snd (h_eval (1, 0))
  · simpa using congrArg Prod.snd (h_eval (0, 1))

private lemma regionOfAttraction_translate_ne_univ {F : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hne : _root_.ODE.regionOfAttraction F p₀ ≠ Set.univ) :
    _root_.ODE.regionOfAttraction (fun x ↦ F (x + p₀)) 0 ≠ Set.univ := by
  intro hG
  apply hne
  ext x₀
  refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
  have hx₀ : x₀ - p₀ ∈ _root_.ODE.regionOfAttraction (fun x ↦ F (x + p₀)) 0 := by
    rw [hG]; exact mem_univ _
  rw [_root_.ODE.mem_regionOfAttraction_iff] at hx₀ ⊢
  obtain ⟨⟨y, hy0, _, hy_d⟩, huniq⟩ := hx₀
  refine ⟨⟨fun t ↦ y t + p₀, by simpa [sub_add_cancel] using congrArg (· + p₀) hy0,
    fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩, fun x hx ↦ ?_⟩
  · simpa [sub_add_cancel] using (hy_d t ht).add_const p₀
  · have hx_sub : _root_.ODE.IsGlobalForwardODESol (fun x ↦ F (x + p₀)) univ (x₀ - p₀)
        (fun t ↦ x t - p₀) := by
      refine ⟨by simp [hx.1], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      simpa [sub_add_cancel] using (hx.2.2 t ht).sub_const p₀
    have hlim := huniq _ hx_sub
    simpa [zero_add] using hlim.add_const p₀

private lemma orth_rescaled_complex_smul (v : ℝ × ℝ) {dt : ℝ} (hdt : dt ≠ 0) (j : ℤ) :
    let dG := 1 + v.1 ^ 2 + v.2 ^ 2
    let dO := 1 + (-v.2) ^ 2 + v.1 ^ 2
    (j : ℝ) • _root_.ODE.prodComplexEquiv (rescaledField (fun x ↦ (-x.2, x.1)) v) =
      (dG / (dt * dO)) • ((j : ℝ) • (Complex.I *
        (dt • _root_.ODE.prodComplexEquiv (rescaledField id v)))) := by
  intro dG dO
  have hdG : dG ≠ 0 := by positivity
  have hdO : dO ≠ 0 := by positivity
  simp only [Complex.ext_iff, _root_.ODE.prodComplexEquiv_apply, rescaledField_def, id_eq,
    Complex.real_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · dsimp only [dG, dO]; field_simp [hdG, hdO, hdt]; ring
  · dsimp only [dG, dO]; field_simp [hdG, hdO, hdt]; ring

private lemma orth_circ_flux_bound
    {G : ℝ × ℝ → ℝ × ℝ} {R₀ M₀ θ₁ θ₂ θ_start θ_end u_exit : ℝ}
    (hR₀ : 0 < R₀) (hM₀ : 0 ≤ M₀)
    (hM₀_bd : ∀ p, euclidNorm p = R₀ → euclidNorm (G p) ≤ M₀)
    (hθ_end_eq : θ_end = θ₂) (hθ₁₂ : θ₁ < θ₂) (hθ₂_lt : θ₂ < θ₁ + 2 * Real.pi)
    (hθ_start_or : θ_start = θ₁ ∨ θ_start = θ₁ + 2 * Real.pi)
    (hu_exit_mem : u_exit ∈ Icc (1 : ℝ) 2)
    {j_C : ℤ} (hj_pm : j_C = 1 ∨ j_C = -1)
    {Γ₂ circ_z : ℝ → ℂ}
    (hcirc_def : circ_z = fun u ↦
      (R₀ : ℂ) * Complex.exp ((((2 - u) * θ_end + (u - 1) * θ_start : ℝ) : ℂ) * Complex.I))
    (hnorm_circ : ∀ u, ‖circ_z u‖ = R₀)
    (hΓ₂_circ : ∀ u ∈ Ioo u_exit 2, Γ₂ =ᶠ[𝓝 u] circ_z) :
    |(j_C : ℝ) * ∫ u in u_exit..2,
      ((G (0 + _root_.ODE.prodComplexEquiv.symm (Γ₂ u))).1 * (deriv Γ₂ u).im -
       (G (0 + _root_.ODE.prodComplexEquiv.symm (Γ₂ u))).2 * (deriv Γ₂ u).re)| ≤
      2 * Real.pi * R₀ * M₀ := by
  let e := _root_.ODE.prodComplexEquiv
  let g_fl : (ℝ → ℂ) → ℝ → ℝ := fun f u ↦
    (G (0 + e.symm (f u))).1 * (deriv f u).im - (G (0 + e.symm (f u))).2 * (deriv f u).re
  have heq_ae : ∫ u in u_exit..2, g_fl Γ₂ u = ∫ u in u_exit..2, g_fl circ_z u := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ({u_exit, 2} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
    filter_upwards [hne] with u hu hu_uoc
    rw [uIoc_of_le hu_exit_mem.2] at hu_uoc
    have h_ioo : u ∈ Ioo u_exit 2 :=
      ⟨hu_uoc.1, lt_of_le_of_ne hu_uoc.2 (fun h ↦ hu (Or.inr h))⟩
    have hev := hΓ₂_circ u h_ioo
    simp [g_fl, hev.eq_of_nhds, hev.deriv_eq]
  change |(j_C : ℝ) * ∫ u in u_exit..2, g_fl Γ₂ u| ≤ 2 * Real.pi * R₀ * M₀
  rw [heq_ae, abs_mul, show |(j_C : ℝ)| = 1 by rcases hj_pm with h | h <;> simp [h], one_mul]
  have hpt_bd : ∀ u ∈ Ioc u_exit 2, ‖g_fl circ_z u‖ ≤ 2 * Real.pi * R₀ * M₀ := fun u _ ↦ by
    have hnorm_c : euclidNorm (e.symm (circ_z u)) = R₀ := by
      rw [euclidNorm_eq_complex, e.apply_symm_apply]; exact hnorm_circ u
    have hG_bd : euclidNorm (G (e.symm (circ_z u))) ≤ M₀ := hM₀_bd _ hnorm_c
    have hd_circ : HasDerivAt circ_z
        (circ_z u * (((θ_start - θ_end : ℝ) : ℂ) * Complex.I)) u := by
      let arg : ℝ → ℂ := fun w ↦
        ((((2 - w) * θ_end + (w - 1) * θ_start : ℝ) : ℂ) * Complex.I)
      have harg : HasDerivAt arg (((θ_start - θ_end : ℝ) : ℂ) * Complex.I) u := by
        have h1 : HasDerivAt (fun w : ℝ ↦ (2 - w) * θ_end + (w - 1) * θ_start)
            (θ_start - θ_end) u := by
          have hd1 := ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).mul_const θ_end
          have hd2 := ((hasDerivAt_id u).sub_const (1 : ℝ)).mul_const θ_start
          exact (hd1.add hd2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun w : ℝ ↦ (((2 - w) * θ_end + (w - 1) * θ_start : ℝ) : ℂ))
            ((θ_start - θ_end : ℝ) : ℂ) u := by
          simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h1
        exact (h2.mul_const Complex.I).congr_deriv (by simp)
      simpa [hcirc_def, arg, mul_assoc] using (harg.cexp).const_mul (R₀ : ℂ)
    have hderiv_norm : ‖deriv circ_z u‖ = R₀ * |θ_start - θ_end| := by
      rw [hd_circ.deriv, norm_mul, hnorm_circ u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    have hθ_bd : |θ_start - θ_end| ≤ 2 * Real.pi := by
      rw [hθ_end_eq]
      rcases hθ_start_or with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [hθ₁₂, hθ₂_lt]
    have hcs : |g_fl circ_z u| ≤ euclidNorm (G (e.symm (circ_z u))) * ‖deriv circ_z u‖ := by
      have hsq : (g_fl circ_z u) ^ 2 ≤
          (euclidNorm (G (e.symm (circ_z u)))) ^ 2 * ‖deriv circ_z u‖ ^ 2 := by
        rw [euclidNorm_def, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
        dsimp only [g_fl]; rw [zero_add]
        nlinarith [sq_nonneg ((G (e.symm (circ_z u))).1 * (deriv circ_z u).re +
          (G (e.symm (circ_z u))).2 * (deriv circ_z u).im)]
      have hrhs_nn : 0 ≤ euclidNorm (G (e.symm (circ_z u))) * ‖deriv circ_z u‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [abs_nonneg (g_fl circ_z u), sq_abs (g_fl circ_z u)]
    rw [Real.norm_eq_abs]
    calc |g_fl circ_z u|
        ≤ euclidNorm (G (e.symm (circ_z u))) * ‖deriv circ_z u‖ := hcs
      _ ≤ M₀ * (R₀ * |θ_start - θ_end|) := by
          rw [hderiv_norm]
          exact mul_le_mul hG_bd le_rfl (mul_nonneg hR₀.le (abs_nonneg _)) hM₀
      _ ≤ M₀ * (R₀ * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_bd hR₀.le) hM₀
      _ = 2 * Real.pi * R₀ * M₀ := by ring
  calc |∫ u in u_exit..2, g_fl circ_z u|
      = ‖∫ u in u_exit..2, g_fl circ_z u‖ := (Real.norm_eq_abs _).symm
    _ ≤ (2 * Real.pi * R₀ * M₀) * |2 - u_exit| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (by simpa [uIoc_of_le hu_exit_mem.2] using hpt_bd)
    _ ≤ (2 * Real.pi * R₀ * M₀) * 1 :=
        mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [hu_exit_mem.1, hu_exit_mem.2],
            by linarith [hu_exit_mem.1, hu_exit_mem.2]⟩)
          (by positivity)
    _ = 2 * Real.pi * R₀ * M₀ := mul_one _

/-- Exit-arc orthogonal-trajectory flux inequality via Green's divergence theorem: for a planar
$C^1$ everywhere-Hurwitz vector field `F` with equilibrium `F p₀ = 0` whose region of attraction
is not all of `ℝ²`, there exist `R₀ > 0` and `M₀ ≥ 0` such that for every `R_max > R₀`, an
orthogonal trajectory starting at distance `≥ R_max` hits the sphere `euclidNorm (q - p₀) = R₀` at
some finite `s_exit > 0` with flux integral strictly bounded above by `2 * π * R₀ * M₀`. -/
theorem orthogonalFlow_flux_ineq_on_exit_arc
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hne : _root_.ODE.regionOfAttraction F p₀ ≠ Set.univ) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 ≤ M₀ ∧
      ∀ R_max : ℝ, R₀ < R_max →
        ∃ σ₀ : ℝ → ℝ × ℝ, ∃ s_exit : ℝ,
          0 < s_exit ∧ ContDiff ℝ 1 σ₀ ∧
          R_max ≤ euclidNorm (σ₀ 0 - p₀) ∧
          euclidNorm (σ₀ s_exit - p₀) = R₀ ∧
          (∀ s ∈ Icc 0 s_exit, R₀ ≤ euclidNorm (σ₀ s - p₀)) ∧
          (∀ s ∈ Icc 0 s_exit, F (σ₀ s) ≠ 0) ∧
          (∀ s ∈ Icc 0 s_exit, deriv σ₀ s ≠ 0) ∧
          ∫ s in (0 : ℝ)..s_exit, euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s)) <
            2 * Real.pi * R₀ * M₀ := by
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ F (q + p₀)
  have hG : ContDiff ℝ 1 G := hF.comp (contDiff_id.add contDiff_const)
  have hG0 : G 0 = 0 := by simpa [G] using h0
  have hGH : ∀ q, IsHurwitz2 (planarJac G q) := fun q ↦ by
    rw [planarJac_translate hF p₀ q]; exact hH (q + p₀)
  have hGne : _root_.ODE.regionOfAttraction G 0 ≠ Set.univ :=
    regionOfAttraction_translate_ne_univ hne
  obtain ⟨R₀, M₀, hR₀, hM₀, -, hM₀_bd, hExit⟩ :=
    exists_exit_arc_jordanDomain_zero hG hG0 hGH hGne
  refine ⟨R₀, M₀, hR₀, hM₀, fun R_max hR_max ↦ ?_⟩
  obtain ⟨α, t₁, tStar, t₂, θ₁, θ₂, θ_start, θ_end, C, ht₁Star, htStar₂, hR_max_le,
    -, -, -, -, hα_deriv, -, hC_arc, hC_circ, -, hθ_end_eq,
    hθ₁₂, hθ₂_lt, hθ_start_or, hC_pc1, hC_cl, hC_inj, hj_pm, -, hdisj_cball,
    -, h_cl_ne0⟩ := hExit R_max hR_max
  let e := _root_.ODE.prodComplexEquiv
  let U : Set ℂ := TauCeti.jordanInside (C '' Icc 0 2)
  have hJC : TauCeti.IsJordanCurve (C '' Icc 0 2) :=
    TauCeti.isJordanCurve_image_Icc (by norm_num)
      (hC_pc1.continuousOn.mono (by rw [uIcc_of_le (by norm_num)])) hC_cl hC_inj
  let F_orth : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-(G q).2, (G q).1)
  have hF_orth : ContDiff ℝ 1 F_orth := (contDiff_snd.comp hG).neg.prodMk (contDiff_fst.comp hG)
  let V : ℝ × ℝ → ℝ × ℝ := rescaledField F_orth
  have hV : ContDiff ℝ 1 V := rescaledField_contDiff hF_orth
  have hV_bd : ∀ q, ‖V q‖ ≤ 1 / 2 := fun q ↦
    (prod_norm_le_euclidNorm _).trans (norm_rescaledField_le F_orth q)
  obtain ⟨Φ, hΦ_sol, hΦ_add, hΦ_c1⟩ := exists_complete_flow_of_bounded hV (by norm_num) hV_bd
  let j_C : ℤ := TauCeti.Contour.jordanSign C 0 2
  have hj_sq : (j_C : ℝ) * (j_C : ℝ) = 1 := by rcases hj_pm with h | h <;> simp [j_C, h]
  let γ : ℝ → ℝ × ℝ := fun s ↦ Φ ((j_C : ℝ) * s) (α tStar)
  let eγ : ℝ → ℂ := fun s ↦ e (γ s)
  have hγ_c1 : ContDiff ℝ 1 γ :=
    hΦ_c1.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ ((j_C : ℝ) • V (γ s)) s := fun s ↦ by
    have hsol := (hΦ_sol (α tStar)).hasDerivAt ((j_C : ℝ) * s)
    have hlin : HasDerivAt (fun r : ℝ ↦ (j_C : ℝ) * r) (j_C : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (j_C : ℝ)
    simpa [γ, Function.comp_def, smul_eq_mul] using hsol.scomp s hlin
  have heγ_c1 : ContDiff ℝ 1 eγ := e.contDiff.comp hγ_c1
  let arc_z : ℝ → ℂ := fun u ↦ e (α (t₁ + u * (t₂ - t₁)))
  let circ_z : ℝ → ℂ := fun u ↦ (R₀ : ℂ) * Complex.exp
    ((((2 - u) * θ_end + (u - 1) * θ_start : ℝ) : ℂ) * Complex.I)
  have ht₁₂ : t₁ < t₂ := ht₁Star.trans htStar₂
  have hα_c1 : ContDiff ℝ 1 α := contDiff_one_of_hasDerivAt_cont
    (rescaledField_contDiff hG).continuous hα_deriv
  have harc_c1 : ContDiff ℝ 1 arc_z :=
    e.contDiff.comp (hα_c1.comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
  have hcirc_c1 : ContDiff ℝ 1 circ_z :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        ((contDiff_id.sub contDiff_const).mul contDiff_const))).mul contDiff_const))
  have hnorm_circ : ∀ u : ℝ, ‖circ_z u‖ = R₀ := fun u ↦ by
    dsimp only [circ_z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let Ψ_fun : ℝ × ℝ → ℂ := fun q ↦ e (Φ ((j_C : ℝ) * q.2) (α (t₁ + q.1 * (t₂ - t₁))))
  have hΨ_c1 : ContDiff ℝ 1 Ψ_fun := by
    change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
      e ((fun r : ℝ × (ℝ × ℝ) ↦ Φ r.1 r.2) ((j_C : ℝ) * q.2, α (t₁ + q.1 * (t₂ - t₁)))))
    exact e.contDiff.comp (hΦ_c1.comp ((contDiff_const.mul contDiff_snd).prodMk
      (hα_c1.comp (contDiff_const.add (contDiff_fst.mul contDiff_const)))))
  have hΨ_loc : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ᶠ w in 𝓝 u, Ψ_fun (w, 0) = C w := fun u hu ↦ by
    filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds hu] with w hw
    dsimp only [Ψ_fun]
    rw [mul_zero, show Φ 0 (α (t₁ + w * (t₂ - t₁))) = α (t₁ + w * (t₂ - t₁)) from
      (hΦ_sol _).1, hC_arc w ⟨hw.1.le, hw.2.le⟩]
  have h_arc_deriv : ∀ u : ℝ, HasDerivAt arc_z
      ((t₂ - t₁) • e (rescaledField G (α (t₁ + u * (t₂ - t₁))))) u := fun u ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ t₁ + w * (t₂ - t₁)) (t₂ - t₁) u :=
      ((hasDerivAt_const u t₁).add ((hasDerivAt_id u).mul_const (t₂ - t₁))).congr_deriv (by ring)
    have h2 := (hα_deriv (t₁ + u * (t₂ - t₁))).scomp u h1
    have h3 := e.hasFDerivAt.comp_hasDerivAt u h2
    simpa [arc_z, Function.comp_def, smul_comm] using h3
  have h_C_deriv_ioo : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt C
      ((t₂ - t₁) • e (rescaledField G (α (t₁ + u * (t₂ - t₁))))) u := fun u hu ↦ by
    refine (h_arc_deriv u).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds hu] with w hw
    exact hC_arc w ⟨hw.1.le, hw.2.le⟩
  have h_side_at : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∃ δ > 0,
        (∀ s ∈ Ioo 0 δ, Ψ_fun (u, s) ∈ U) ∧
        (∀ s ∈ Ioo (-δ) 0, Ψ_fun (u, s) ∈ TauCeti.jordanOutside (C '' Icc 0 2)) := by
    intro u hu
    let q_u := α (t₁ + u * (t₂ - t₁))
    have hq_cl : e q_u ∈ closure U := by
      have hmem : C u ∈ C '' Icc 0 2 := ⟨u, ⟨hu.1.le, hu.2.le.trans (by norm_num)⟩, rfl⟩
      rw [← hJC.frontier_jordanInside] at hmem
      have hCu : C u = e q_u := hC_arc u ⟨hu.1.le, hu.2.le⟩
      exact hCu ▸ frontier_subset_closure hmem
    have hGq_ne : G q_u ≠ 0 := (h_cl_ne0 q_u hq_cl).2
    have hv₀_ne : (t₂ - t₁) • e (rescaledField G q_u) ≠ 0 := by
      intro h0
      apply hGq_ne
      have hd_pos : (0 : ℝ) < 1 + (G q_u).1 ^ 2 + (G q_u).2 ^ 2 := by positivity
      have hres0 : rescaledField G q_u = 0 := e.injective (by
        simpa using (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht₁₂.ne'))
      have := congrArg ((1 + (G q_u).1 ^ 2 + (G q_u).2 ^ 2) • ·) hres0
      simpa [rescaledField_def, smul_smul, mul_inv_cancel₀ hd_pos.ne'] using this
    let d_G := 1 + (G q_u).1 ^ 2 + (G q_u).2 ^ 2
    let d_O := 1 + (F_orth q_u).1 ^ 2 + (F_orth q_u).2 ^ 2
    let lam₀ := d_G / ((t₂ - t₁) * d_O)
    have hd_G_pos : 0 < d_G := by positivity
    have hd_O_pos : 0 < d_O := by positivity
    have hlam₀_pos : 0 < lam₀ := div_pos hd_G_pos (mul_pos (sub_pos.mpr ht₁₂) hd_O_pos)
    have hds_raw : HasDerivAt (fun s : ℝ ↦ Ψ_fun (u, s)) ((j_C : ℝ) • e (V q_u)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (j_C : ℝ) * s) (j_C : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (j_C : ℝ)
      have h1 := ((hΦ_sol q_u).hasDerivAt ((j_C : ℝ) * 0)).scomp 0 hlin
      rw [mul_zero, show Φ 0 q_u = q_u from (hΦ_sol q_u).1] at h1
      simpa [Ψ_fun, Function.comp_def, smul_eq_mul] using e.hasFDerivAt.comp_hasDerivAt 0 h1
    have hvec : (j_C : ℝ) • e (V q_u) =
        lam₀ • ((j_C : ℝ) • (Complex.I * ((t₂ - t₁) • e (rescaledField G q_u)))) :=
      orth_rescaled_complex_smul (G q_u) (sub_pos.mpr ht₁₂).ne' j_C
    rw [hvec] at hds_raw
    have hres := localInverse_side_of_hasDerivAt hΨ_c1 (by norm_num : (0 : ℝ) < 2) hC_pc1 hC_cl
      hC_inj ⟨by linarith [hu.1], by linarith [hu.2]⟩ (hΨ_loc u hu)
      (h_C_deriv_ioo u hu) hv₀_ne hlam₀_pos hds_raw
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), U] using hres
  let u₀ : ℝ := (tStar - t₁) / (t₂ - t₁)
  have hu₀_mem : u₀ ∈ Ioo (0 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ (sub_pos.mpr ht₁₂), div_lt_one (sub_pos.mpr ht₁₂)]
    exact ⟨by linarith, by linarith⟩
  have hΨ_u₀ : ∀ s : ℝ, Ψ_fun (u₀, s) = eγ s := fun s ↦ by
    dsimp only [Ψ_fun, eγ, γ]
    have htu : t₁ + u₀ * (t₂ - t₁) = tStar := by
      dsimp only [u₀]; field_simp [(sub_pos.mpr ht₁₂).ne']; ring
    rw [htu]
  obtain ⟨δ₀, hδ₀, hδ₀_in, -⟩ := h_side_at u₀ hu₀_mem
  have heγ_in_small : ∀ s ∈ Ioo 0 δ₀, eγ s ∈ U := fun s hs ↦ by
    simpa [hΨ_u₀ s] using hδ₀_in s hs
  let S_r : Set (ℝ × ℝ) := e.symm '' closure U
  have hS_comp : IsCompact S_r :=
    (isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, hJC.isBounded_jordanInside.closure⟩).image e.symm.continuous
  have hV_ne_S : ∀ q ∈ S_r, V q ≠ 0 := by
    rintro q ⟨w, hw, rfl⟩ h0
    apply (h_cl_ne0 (e.symm w) (by
      have he_id : e (e.symm w) = w := e.apply_symm_apply w
      rwa [he_id])).2
    have hd_pos : (0 : ℝ) < 1 + (F_orth (e.symm w)).1 ^ 2 + (F_orth (e.symm w)).2 ^ 2 := by
      positivity
    have hF0 : F_orth (e.symm w) = 0 := by
      have := congrArg ((1 + (F_orth (e.symm w)).1 ^ 2 + (F_orth (e.symm w)).2 ^ 2) • ·) h0
      simpa [V, rescaledField_def, smul_smul, mul_inv_cancel₀ hd_pos.ne'] using this
    ext
    · simpa [F_orth] using congrArg Prod.snd hF0
    · have := congrArg Prod.fst hF0; simp only [F_orth, Prod.fst_zero, neg_eq_zero] at this
      exact this
  have hγ_sol_dir : PaperLib.ODE.IsTwoSidedODESol (fun q ↦ (j_C : ℝ) • V q) Set.univ (γ 0) γ :=
    ⟨rfl, fun _ ↦ mem_univ _, hγ_deriv⟩
  have hV_dir_c1 : ContDiff ℝ 1 (fun q ↦ (j_C : ℝ) • V q) :=
    (contDiff_const (c := (j_C : ℝ))).smul hV
  have hV_dir_ne : ∀ q ∈ S_r, (j_C : ℝ) • V q ≠ 0 := fun q hq h0 ↦ by
    apply hV_ne_S q hq
    have hj_ne : (j_C : ℝ) ≠ 0 := fun hj0 ↦ by simp [hj0] at hj_sq
    exact (smul_eq_zero.mp h0).resolve_left hj_ne
  have hno_per_dir : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ S_r) ∧
      ∀ t, HasDerivAt η ((j_C : ℝ) • V (η t)) t := by
    rintro ⟨η, T, hT, hper, hnc, hηS, hηd⟩
    let μ : ℝ → ℝ × ℝ := fun t ↦ η ((j_C : ℝ) * t)
    have hμ_per : Function.Periodic μ T := fun t ↦ by
      dsimp only [μ]
      rcases hj_pm with h | h <;> simp only [j_C, h, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      · exact hper t
      · simpa [sub_eq_add_neg, add_comm] using (hper (-t - T)).symm
    have hμ_nc : ¬ ∃ c, ∀ t, μ t = c := by
      rintro ⟨c, hc⟩; apply hnc; refine ⟨c, fun t ↦ ?_⟩
      simpa [μ, ← mul_assoc, hj_sq] using hc ((j_C : ℝ) * t)
    have hμ_S : ∀ t, μ t ∈ S_r := fun t ↦ hηS _
    have hμ_d : ∀ t, HasDerivAt μ (V (μ t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (j_C : ℝ) * s) (j_C : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (j_C : ℝ)
      have h1 := (hηd ((j_C : ℝ) * t)).scomp t hlin
      simpa [μ, Function.comp_def, smul_smul, hj_sq] using h1
    exact orthField_no_periodicOrbit_in hG hGH hJC (fun q hq ↦ (h_cl_ne0 q hq).2)
      ⟨μ, T, hT, hμ_per, hμ_nc, hμ_S, hμ_d⟩
  have hC_arc0 : C u₀ = eγ 0 := by
    rw [hC_arc u₀ ⟨hu₀_mem.1.le, hu₀_mem.2.le⟩]; simp only [eγ, γ]
    have : t₁ + u₀ * (t₂ - t₁) = tStar := by
      dsimp only [u₀]; field_simp [(sub_pos.mpr ht₁₂).ne']; ring
    rw [this, mul_zero, show Φ 0 (α tStar) = α tStar from (hΦ_sol _).1]
  have hex_not : ∃ s > 0, eγ s ∉ U := by
    by_contra hall
    push Not at hall
    have hγ_S_nonneg : ∀ s ≥ 0, γ s ∈ S_r := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · refine ⟨e (γ 0), ?_, by simp⟩
        have hmem : C u₀ ∈ C '' Icc 0 2 :=
          ⟨u₀, ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩, rfl⟩
        rw [← hJC.frontier_jordanInside] at hmem
        rw [hC_arc0] at hmem
        exact frontier_subset_closure hmem
      · exact ⟨eγ s, subset_closure (hall s hs_pos), by simp [eγ]⟩
    exact not_bdd_forward_nonneg_of_invariant_no_periodic hV_dir_c1 hS_comp.isClosed hS_comp
      Subset.rfl hV_dir_ne hno_per_dir hγ_sol_dir hγ_S_nonneg
  let E_exit : Set ℝ := {s : ℝ | 0 < s ∧ eγ s ∉ U}
  let s_exit : ℝ := sInf E_exit
  have hs_exit_bdd : BddBelow E_exit := ⟨0, fun _ h ↦ h.1.le⟩
  have hs_exit_pos : 0 < s_exit := lt_of_lt_of_le hδ₀ (le_csInf hex_not fun s hs ↦ by
    by_contra hlt; exact hs.2 (heγ_in_small s ⟨hs.1, not_le.mp hlt⟩))
  have hs_exit_not : eγ s_exit ∉ U := by
    intro hin
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp
      (hJC.isOpen_jordanInside.preimage heγ_c1.continuous) s_exit hin
    have hE_ne : E_exit.Nonempty := let ⟨s, hs, hns⟩ := hex_not; ⟨s, hs, hns⟩
    obtain ⟨s, hs_mem, _⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right s_exit hδ)
    have hs_ge : s_exit ≤ s := csInf_le hs_exit_bdd hs_mem
    have hs_ball : s ∈ Metric.ball s_exit δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact hs_mem.2 (hδ_sub hs_ball)
  have h_in_U : ∀ s ∈ Ioo 0 s_exit, eγ s ∈ U := fun s hs ↦ by
    by_contra hs_not; exact (not_le_of_gt hs.2) (csInf_le hs_exit_bdd ⟨hs.1, hs_not⟩)
  have hs_exit_cl : eγ s_exit ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp heγ_c1.continuous.continuousAt ε hε
    let s := max (s_exit / 2) (s_exit - δ / 2)
    have hs_in : s ∈ Ioo 0 s_exit := ⟨lt_max_of_lt_left (half_pos hs_exit_pos),
      max_lt (half_lt_self hs_exit_pos) (by linarith)⟩
    have hs_dist : dist s s_exit < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (s_exit / 2) (s_exit - δ / 2)], by linarith [hs_in.2]⟩
    exact ⟨eγ s, h_in_U s hs_in, by simpa [dist_comm] using hδ_ball hs_dist⟩
  have h_in_cl : ∀ s ∈ Icc 0 s_exit, eγ s ∈ closure U := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hmem : C u₀ ∈ C '' Icc 0 2 :=
        ⟨u₀, ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩, rfl⟩
      rw [← hJC.frontier_jordanInside] at hmem
      exact hC_arc0 ▸ frontier_subset_closure hmem
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hs_exit_cl
      · exact subset_closure (h_in_U s ⟨hs_pos, hs_lt⟩)
  have hs_exit_fr : eγ s_exit ∈ C '' Icc 0 2 := by
    rw [← hJC.frontier_jordanInside]
    exact ⟨hs_exit_cl, by rwa [hJC.isOpen_jordanInside.interior_eq]⟩
  have h_not_arc : ∀ u ∈ Ioo (0 : ℝ) 1, eγ s_exit ≠ C u := by
    intro u hu heq
    have hαu : α (t₁ + u * (t₂ - t₁)) = γ s_exit := by
      apply e.injective
      rw [← hC_arc u ⟨hu.1.le, hu.2.le⟩, ← heq]
    obtain ⟨δ_h, hδ_h, -, h_out⟩ := h_side_at u hu
    let s_neg := -(min δ_h s_exit / 2)
    have hm : 0 < min δ_h s_exit := lt_min hδ_h hs_exit_pos
    have hs_neg_mem : s_neg ∈ Ioo (-δ_h) 0 := by
      dsimp only [s_neg]; exact ⟨by linarith [min_le_left δ_h s_exit], by linarith⟩
    have h_ts_mem : s_exit + s_neg ∈ Ioo 0 s_exit := by
      dsimp only [s_neg]; exact ⟨by linarith [min_le_right δ_h s_exit], by linarith⟩
    have hΨ_eq : Ψ_fun (u, s_neg) = eγ (s_exit + s_neg) := by
      dsimp only [Ψ_fun, eγ, γ]
      rw [hαu, show (j_C : ℝ) * (s_exit + s_neg) = (j_C : ℝ) * s_neg + (j_C : ℝ) * s_exit by ring,
        hΦ_add ((j_C : ℝ) * s_neg) ((j_C : ℝ) * s_exit) (α tStar)]
    have h_in := h_in_U (s_exit + s_neg) h_ts_mem
    have h_out' := h_out s_neg hs_neg_mem
    rw [hΨ_eq] at h_out'
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside (C '' Icc 0 2))
      h_in h_out'
  obtain ⟨u_exit, hu_exit_mem, hCu_exit⟩ : ∃ u ∈ Icc (1 : ℝ) 2, C u = eγ s_exit := by
    obtain ⟨u, hu, hCu⟩ := hs_exit_fr
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, hC_cl.symm.trans hCu⟩
    · by_cases hu1 : u < 1
      · exact False.elim (h_not_arc u ⟨hu0, hu1⟩ hCu.symm)
      · exact ⟨u, ⟨not_lt.mp hu1, hu.2⟩, hCu⟩
  have heγ_exit_eq : eγ s_exit = circ_z u_exit := by
    rw [← hCu_exit, hC_circ u_exit hu_exit_mem]
  have hnorm_exit : euclidNorm (γ s_exit) = R₀ := by
    rw [euclidNorm_eq_complex, show e (γ s_exit) = eγ s_exit from rfl, heγ_exit_eq]
    exact hnorm_circ u_exit
  have hnorm_ge : ∀ s ∈ Icc 0 s_exit, R₀ ≤ euclidNorm (γ s) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hR_max.le.trans (by
        simpa [γ, show Φ ((j_C : ℝ) * 0) (α tStar) = α tStar by
          rw [mul_zero]; exact (hΦ_sol _).1] using hR_max_le)
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hnorm_exit.ge
      · rw [euclidNorm_eq_complex, show e (γ s) = eγ s from rfl]
        by_contra hlt
        exact Set.disjoint_left.mp hdisj_cball (h_in_U s ⟨hs_pos, hs_lt⟩)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hlt).le)
  have heγ_inj : InjOn eγ (Icc 0 s_exit) := by
    intro a ha b hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      have hγ_eq : γ a = γ b := e.injective hab
      have hdiff : γ (b - a) = γ 0 := by
        dsimp only [γ]
        calc Φ ((j_C : ℝ) * (b - a)) (α tStar)
            = Φ ((j_C : ℝ) * (-a) + (j_C : ℝ) * b) (α tStar) := by ring_nf
          _ = Φ ((j_C : ℝ) * (-a)) (Φ ((j_C : ℝ) * b) (α tStar)) := hΦ_add _ _ _
          _ = Φ ((j_C : ℝ) * (-a)) (Φ ((j_C : ℝ) * a) (α tStar)) :=
              congrArg (Φ ((j_C : ℝ) * (-a))) hγ_eq.symm
          _ = Φ ((j_C : ℝ) * (-a) + (j_C : ℝ) * a) (α tStar) := (hΦ_add _ _ _).symm
          _ = Φ 0 (α tStar) := by ring_nf
          _ = Φ ((j_C : ℝ) * 0) (α tStar) := by simp
      have h0_mem : eγ 0 ∈ C '' Icc 0 2 :=
        ⟨u₀, ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩, hC_arc0⟩
      rcases eq_or_lt_of_le ha.1 with rfl | _
      · rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
        · have hnorm0 : R_max ≤ euclidNorm (γ 0) := by
            simpa [γ, show Φ ((j_C : ℝ) * 0) (α tStar) = α tStar by
              rw [mul_zero]; exact (hΦ_sol _).1] using hR_max_le
          have hnorm_eq : euclidNorm (γ 0) = euclidNorm (γ s_exit) := by
            rw [euclidNorm_eq_complex, euclidNorm_eq_complex, show e (γ 0) = eγ 0 from rfl,
              show e (γ s_exit) = eγ s_exit from rfl, hab]
          linarith
        · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2))
            (h_in_U b ⟨hlt, hb_lt⟩) (hab ▸ h0_mem)
      · have hba_mem : b - a ∈ Ioo 0 s_exit := ⟨sub_pos.mpr hlt, by linarith [hb.2]⟩
        have h_in_ba := h_in_U (b - a) hba_mem
        have h_eq_0 : eγ (b - a) = eγ 0 := congrArg e hdiff
        rw [h_eq_0] at h_in_ba
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2))
          h_in_ba h0_mem
  have hv_half_ne : deriv eγ (s_exit / 2) ≠ 0 := by
    have hd_half : HasDerivAt eγ (e ((j_C : ℝ) • V (γ (s_exit / 2)))) (s_exit / 2) :=
      e.hasFDerivAt.comp_hasDerivAt (s_exit / 2) (hγ_deriv (s_exit / 2))
    rw [hd_half.deriv]
    intro h0
    apply hV_dir_ne (γ (s_exit / 2))
      ⟨eγ (s_exit / 2), h_in_cl _ ⟨by linarith, by linarith⟩, by simp [eγ]⟩
    exact e.injective (by simpa using h0)
  have h_split := jordanSign_chord_split hu₀_mem hu_exit_mem hs_exit_pos hC_pc1 hC_cl hC_inj
    harc_c1 hcirc_c1 heγ_c1 (fun u hu ↦ (hC_arc u hu).symm) (fun u hu ↦ (hC_circ u hu).symm)
    hC_arc0.symm hCu_exit.symm heγ_inj h_in_U hv_half_ne hj_pm
  dsimp only at h_split
  let Γ₂ : ℝ → ℂ := fun u ↦
    if u ≤ u_exit then eγ ((u - (u_exit - 1)) * s_exit)
    else if u ≤ 2 then circ_z u else arc_z (u - 2)
  obtain ⟨hΓ₂_pc1, hΓ₂_cl, hΓ₂_inj, hj₂_eq⟩ := h_split
  have hΓ₂_lt : u_exit - 1 < u₀ + 2 := by linarith [hu₀_mem.1, hu_exit_mem.2]
  have hj₂_pm : TauCeti.Contour.jordanSign Γ₂ (u_exit - 1) (u₀ + 2) = 1 ∨
      TauCeti.Contour.jordanSign Γ₂ (u_exit - 1) (u₀ + 2) = -1 := by
    rw [hj₂_eq]; exact hj_pm
  have hflux_Γ₂ := flux_green_div_lt_zero hG hGH 0 hΓ₂_lt hΓ₂_pc1 hΓ₂_cl hΓ₂_inj hj₂_pm
  rw [hj₂_eq] at hflux_Γ₂
  let g_fl : (ℝ → ℂ) → ℝ → ℝ := fun f u ↦
    (G (0 + e.symm (f u))).1 * (deriv f u).im - (G (0 + e.symm (f u))).2 * (deriv f u).re
  let seg_eγ : ℝ → ℂ := fun u ↦ eγ ((u - (u_exit - 1)) * s_exit)
  have hseg_c1 : ContDiff ℝ 1 seg_eγ :=
    heγ_c1.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  let seg_arc : ℝ → ℂ := fun u ↦ arc_z (u - 2)
  have hseg_arc_c1 : ContDiff ℝ 1 seg_arc := harc_c1.comp (contDiff_id.sub contDiff_const)
  have hint_p1 : IntervalIntegrable (g_fl Γ₂) volume (u_exit - 1) u_exit := by
    have hcont : IntervalIntegrable (g_fl seg_eγ) volume (u_exit - 1) u_exit :=
      (Continuous.intervalIntegrable (by
        have : Continuous (deriv seg_eγ) := hseg_c1.continuous_deriv le_rfl
        fun_prop) _ _)
    refine hcont.congr_ae ?_
    have hne : ({u_exit - 1, u_exit} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with u hu hu_uoc
    rw [uIoc_of_le (by linarith)] at hu_uoc
    have h_ioo : u ∈ Ioo (u_exit - 1) u_exit :=
      ⟨hu_uoc.1, lt_of_le_of_ne hu_uoc.2 (fun h ↦ hu (Or.inr h))⟩
    have hev : seg_eγ =ᶠ[𝓝 u] Γ₂ := by
      filter_upwards [Iio_mem_nhds h_ioo.2] with w hw
      simp [Γ₂, hw.le, seg_eγ]
    simp [g_fl, hev.eq_of_nhds, hev.deriv_eq]
  have hint_p2 : IntervalIntegrable (g_fl Γ₂) volume u_exit 2 := by
    have hcont : IntervalIntegrable (g_fl circ_z) volume u_exit 2 :=
      (Continuous.intervalIntegrable (by
        have : Continuous (deriv circ_z) := hcirc_c1.continuous_deriv le_rfl
        fun_prop) _ _)
    refine hcont.congr_ae ?_
    have hne : ({u_exit, 2} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with u hu hu_uoc
    rw [uIoc_of_le hu_exit_mem.2] at hu_uoc
    have h_ioo : u ∈ Ioo u_exit 2 :=
      ⟨hu_uoc.1, lt_of_le_of_ne hu_uoc.2 (fun h ↦ hu (Or.inr h))⟩
    have hev : circ_z =ᶠ[𝓝 u] Γ₂ := by
      filter_upwards [(isOpen_Ioo (a := u_exit) (b := 2)).mem_nhds h_ioo] with w hw
      simp [Γ₂, not_le.mpr hw.1, hw.2.le]
    simp [g_fl, hev.eq_of_nhds, hev.deriv_eq]
  have hint_p3 : IntervalIntegrable (g_fl Γ₂) volume 2 (u₀ + 2) := by
    have hcont : IntervalIntegrable (g_fl seg_arc) volume 2 (u₀ + 2) :=
      (Continuous.intervalIntegrable (by
        have : Continuous (deriv seg_arc) := hseg_arc_c1.continuous_deriv le_rfl
        fun_prop) _ _)
    refine hcont.congr_ae ?_
    have hne : ({2, u₀ + 2} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with u hu hu_uoc
    rw [uIoc_of_le (by linarith [hu₀_mem.1])] at hu_uoc
    have h_ioo : u ∈ Ioo 2 (u₀ + 2) :=
      ⟨hu_uoc.1, lt_of_le_of_ne hu_uoc.2 (fun h ↦ hu (Or.inr h))⟩
    have hev : seg_arc =ᶠ[𝓝 u] Γ₂ := by
      filter_upwards [Ioi_mem_nhds h_ioo.1] with w hw
      have hw_gt : 2 < w := hw
      simp [Γ₂, show ¬ w ≤ u_exit by linarith [hu_exit_mem.2, hw_gt],
        not_le.mpr hw_gt, seg_arc]
    simp [g_fl, hev.eq_of_nhds, hev.deriv_eq]
  have hint_split : ∫ u in (u_exit - 1)..(u₀ + 2), g_fl Γ₂ u =
      (∫ u in (u_exit - 1)..u_exit, g_fl Γ₂ u) +
      (∫ u in u_exit..2, g_fl Γ₂ u) +
      (∫ u in (2 : ℝ)..(u₀ + 2), g_fl Γ₂ u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_p1.trans hint_p2) hint_p3,
      ← intervalIntegral.integral_add_adjacent_intervals hint_p1 hint_p2]
  have hI1 : (j_C : ℝ) * ∫ u in (u_exit - 1)..u_exit, g_fl Γ₂ u =
      ∫ s in (0 : ℝ)..s_exit, euclidNorm (deriv γ s) * euclidNorm (G (γ s)) := by
    have heq_ae : ∫ u in (u_exit - 1)..u_exit, g_fl Γ₂ u =
        ∫ u in (u_exit - 1)..u_exit, g_fl seg_eγ u := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({u_exit - 1, u_exit} : Set ℝ)ᶜ ∈ ae volume := by
        rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
      filter_upwards [hne] with u hu hu_uoc
      rw [uIoc_of_le (by linarith)] at hu_uoc
      have h_ioo : u ∈ Ioo (u_exit - 1) u_exit :=
        ⟨hu_uoc.1, lt_of_le_of_ne hu_uoc.2 (fun h ↦ hu (Or.inr h))⟩
      have hev : Γ₂ =ᶠ[𝓝 u] seg_eγ := by
        filter_upwards [Iio_mem_nhds h_ioo.2] with w hw
        simp [Γ₂, hw.le, seg_eγ]
      simp [g_fl, hev.eq_of_nhds, hev.deriv_eq]
    rw [heq_ae, ← intervalIntegral.integral_const_mul]
    have hcomp_s : ∀ u : ℝ, (j_C : ℝ) * g_fl seg_eγ u =
        s_exit * (euclidNorm (deriv γ ((u - (u_exit - 1)) * s_exit)) *
          euclidNorm (G (γ ((u - (u_exit - 1)) * s_exit)))) := fun u ↦ by
      let s := (u - (u_exit - 1)) * s_exit
      have hlin : HasDerivAt (fun w : ℝ ↦ (w - (u_exit - 1)) * s_exit) s_exit u := by
        simpa using ((hasDerivAt_id u).sub_const (u_exit - 1)).mul_const s_exit
      have hd_seg : HasDerivAt seg_eγ (s_exit • e ((j_C : ℝ) • V (γ s))) u := by
        have h1 := (e.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).scomp u hlin
        simpa [seg_eγ, s, Function.comp_def] using h1
      have hd_γ : deriv γ s = (j_C : ℝ) • V (γ s) := (hγ_deriv s).deriv
      have he_id : e.symm (seg_eγ u) = γ s := e.symm_apply_apply (γ s)
      dsimp only [g_fl]
      rw [hd_seg.deriv, hd_γ, zero_add, he_id]
      have hd_pos : (0 : ℝ) < 1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2 := by positivity
      have heu_V : euclidNorm ((j_C : ℝ) • V (γ s)) =
          (1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2)⁻¹ * euclidNorm (G (γ s)) := by
        have hsq : ((j_C : ℝ) * (1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2)⁻¹ *
            (-(G (γ s)).2)) ^ 2 +
            ((j_C : ℝ) * (1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2)⁻¹ *
            (G (γ s)).1) ^ 2 =
            ((1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2)⁻¹) ^ 2 *
              ((G (γ s)).1 ^ 2 + (G (γ s)).2 ^ 2) := by
          have hj2 : (j_C : ℝ) ^ 2 = 1 := by rw [sq, hj_sq]
          ring_nf; rw [hj2]; ring
        simp only [euclidNorm_def, V, rescaledField_def, F_orth, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        rw [show ((j_C : ℝ) * ((1 + (-(G (γ s)).2) ^ 2 + (G (γ s)).1 ^ 2)⁻¹ * -(G (γ s)).2)) ^ 2 +
          ((j_C : ℝ) * ((1 + (-(G (γ s)).2) ^ 2 + (G (γ s)).1 ^ 2)⁻¹ * (G (γ s)).1)) ^ 2 =
          ((1 + (-(G (γ s)).2) ^ 2 + (G (γ s)).1 ^ 2)⁻¹) ^ 2 * ((G (γ s)).1 ^ 2 + (G (γ s)).2 ^ 2)
          from by simpa only [F_orth, mul_assoc] using hsq]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (by positivity))]
      have hLHS : (j_C : ℝ) * ((G (γ s)).1 * (s_exit • e ((j_C : ℝ) • V (γ s))).im -
          (G (γ s)).2 * (s_exit • e ((j_C : ℝ) • V (γ s))).re) =
          s_exit * (1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2)⁻¹ *
            ((G (γ s)).1 ^ 2 + (G (γ s)).2 ^ 2) := by
        simp only [e, _root_.ODE.prodComplexEquiv_apply, rescaledField_def, V, F_orth,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, Complex.mul_im,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        linear_combination (s_exit * (1 + (-(G (γ s)).2) ^ 2 + (G (γ s)).1 ^ 2)⁻¹ *
          ((G (γ s)).1 ^ 2 + (G (γ s)).2 ^ 2)) * hj_sq
      have hsq_G : euclidNorm (G (γ s)) * euclidNorm (G (γ s)) =
          (G (γ s)).1 ^ 2 + (G (γ s)).2 ^ 2 := by
        rw [euclidNorm_def, Real.mul_self_sqrt (by positivity)]
      rw [hLHS, heu_V, show euclidNorm (G (γ ((u - (u_exit - 1)) * s_exit))) =
        euclidNorm (G (γ s)) from rfl, mul_assoc _ (euclidNorm (G (γ s))), hsq_G]
      ring
    simp_rw [hcomp_s,
      show ∀ u : ℝ, (u - (u_exit - 1)) * s_exit = s_exit * u + (1 - u_exit) * s_exit
      from fun u ↦ by ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add
      (fun s ↦ euclidNorm (deriv γ s) * euclidNorm (G (γ s))) hs_exit_pos.ne'
      ((1 - u_exit) * s_exit), smul_eq_mul,
      show s_exit * (u_exit - 1) + (1 - u_exit) * s_exit = 0 by ring,
      show s_exit * u_exit + (1 - u_exit) * s_exit = s_exit by ring,
      mul_inv_cancel_left₀ hs_exit_pos.ne']
  have hI3 : ∫ u in (2 : ℝ)..(u₀ + 2), g_fl Γ₂ u = 0 := by
    have heq0 : ∀ u ∈ uIcc (2 : ℝ) (u₀ + 2), g_fl seg_arc u = (fun _ ↦ (0 : ℝ)) u :=
      fun u _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ w - 2) 1 u := (hasDerivAt_id u).sub_const 2
      have hd_arc : HasDerivAt seg_arc
          ((t₂ - t₁) • e (rescaledField G (α (t₁ + (u - 2) * (t₂ - t₁))))) u := by
        simpa [seg_arc, Function.comp_def] using (h_arc_deriv (u - 2)).scomp u h1
      have he_id : e.symm (seg_arc u) = α (t₁ + (u - 2) * (t₂ - t₁)) :=
        e.symm_apply_apply _
      dsimp only [g_fl]
      rw [hd_arc.deriv, zero_add, he_id]
      simp only [e, rescaledField_def, _root_.ODE.prodComplexEquiv_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Complex.real_smul, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have heq_ae : ∫ u in (2 : ℝ)..(u₀ + 2), g_fl Γ₂ u =
        ∫ u in (2 : ℝ)..(u₀ + 2), g_fl seg_arc u := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({2, u₀ + 2} : Set ℝ)ᶜ ∈ ae volume := by
        rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
      filter_upwards [hne] with u hu hu_uoc
      rw [uIoc_of_le (by linarith [hu₀_mem.1])] at hu_uoc
      have h_ioo : u ∈ Ioo 2 (u₀ + 2) :=
        ⟨hu_uoc.1, lt_of_le_of_ne hu_uoc.2 (fun h ↦ hu (Or.inr h))⟩
      have hev : Γ₂ =ᶠ[𝓝 u] seg_arc := by
        filter_upwards [Ioi_mem_nhds h_ioo.1] with w hw
        have hw_gt : 2 < w := hw
        simp [Γ₂, show ¬ w ≤ u_exit by linarith [hu_exit_mem.2, hw_gt],
          not_le.mpr hw_gt, seg_arc]
      simp [g_fl, hev.eq_of_nhds, hev.deriv_eq]
    rw [heq_ae, intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
  have hI2_bd : |(j_C : ℝ) * ∫ u in u_exit..2, g_fl Γ₂ u| ≤ 2 * Real.pi * R₀ * M₀ :=
    orth_circ_flux_bound hR₀ hM₀ hM₀_bd hθ_end_eq hθ₁₂ hθ₂_lt hθ_start_or hu_exit_mem hj_pm rfl
      hnorm_circ fun u h_ioo ↦ by
        filter_upwards [(isOpen_Ioo (a := u_exit) (b := 2)).mem_nhds h_ioo] with w hw
        dsimp only [Γ₂]
        rw [ite_eq_right (not_le.mpr hw.1), ite_eq_left hw.2.le]
  have hflux_sum :
      (∫ s in (0 : ℝ)..s_exit, euclidNorm (deriv γ s) * euclidNorm (G (γ s))) +
      (j_C : ℝ) * ∫ u in u_exit..2, g_fl Γ₂ u < 0 := by
    change (j_C : ℝ) * ∫ u in (u_exit - 1)..(u₀ + 2), g_fl Γ₂ u < 0 at hflux_Γ₂
    rw [hint_split, hI3, add_zero, mul_add, hI1] at hflux_Γ₂
    exact hflux_Γ₂
  have h_flux_lt : ∫ s in (0 : ℝ)..s_exit, euclidNorm (deriv γ s) * euclidNorm (G (γ s)) <
      2 * Real.pi * R₀ * M₀ := by
    have hneg_lt : -((j_C : ℝ) * ∫ u in u_exit..2, g_fl Γ₂ u) ≤
        |(j_C : ℝ) * ∫ u in u_exit..2, g_fl Γ₂ u| := neg_le_abs _
    linarith [hI2_bd]
  let σ₀ : ℝ → ℝ × ℝ := fun s ↦ γ s + p₀
  refine ⟨σ₀, s_exit, hs_exit_pos, hγ_c1.add contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [σ₀, γ, show Φ 0 (α tStar) = α tStar from (hΦ_sol _).1] using hR_max_le
  · simpa [σ₀] using hnorm_exit
  · intro s hs; simpa [σ₀] using hnorm_ge s hs
  · intro s hs
    simpa [σ₀, G] using (h_cl_ne0 (γ s) (h_in_cl s hs)).2
  · intro s hs hds0
    apply (h_cl_ne0 (γ s) (h_in_cl s hs)).2
    have hd_σ₀ : deriv σ₀ s = (j_C : ℝ) • V (γ s) := ((hγ_deriv s).add_const p₀).deriv
    rw [hd_σ₀] at hds0
    have hV0 : V (γ s) = 0 := (smul_eq_zero.mp hds0).resolve_left fun h ↦ by simp [h] at hj_sq
    have hd_pos : (0 : ℝ) < 1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2 := by positivity
    have hF0 : F_orth (γ s) = 0 := by
      have := congrArg ((1 + (F_orth (γ s)).1 ^ 2 + (F_orth (γ s)).2 ^ 2) • ·) hV0
      simpa [V, rescaledField_def, smul_smul, mul_inv_cancel₀ hd_pos.ne'] using this
    ext
    · simpa [F_orth] using congrArg Prod.snd hF0
    · have := congrArg Prod.fst hF0; simp only [F_orth, Prod.fst_zero, neg_eq_zero] at this
      exact this
  · have h_int_eq : ∀ s : ℝ, euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s)) =
        euclidNorm (deriv γ s) * euclidNorm (G (γ s)) := fun s ↦ by
      have h1 : HasDerivAt σ₀ (deriv γ s) s := by
        have h' := (hγ_deriv s).add_const p₀
        rwa [← (hγ_deriv s).deriv] at h'
      rw [h1.deriv]
    simpa [h_int_eq] using h_flux_lt

/-! ### Section 2: Olech's Theorem and Planar Markus–Yamabe Global Stability -/

/-- **Olech's Global Asymptotic Stability Theorem (coercive form, 1963)**: if `F : ℝ × ℝ → ℝ × ℝ`
is $C^1$, has an equilibrium `F p₀ = 0`, has everywhere Hurwitz Jacobian, and satisfies a uniform
lower bound `c ≤ euclidNorm (F p)` outside some ball `euclidNorm (p - p₀) ≥ R₁`, then `p₀` is
globally asymptotically stable in `Set.univ`. -/
theorem olech_global_stability_of_coercive
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hcoerc : ∃ R₁ > 0, ∃ c > 0, ∀ p, R₁ ≤ euclidNorm (p - p₀) → c ≤ euclidNorm (F p)) :
    _root_.ODE.IsGloballyAsymptoticallyStableIn F Set.univ p₀ := by
  have hF_diff : DifferentiableAt ℝ F p₀ := hF.differentiable one_ne_zero p₀
  have hjac_eq : _root_.ODE.prodMatrixCLM (planarJac F p₀) = fderiv ℝ F p₀ := by
    apply ContinuousLinearMap.ext; intro p
    ext
    · simpa [_root_.ODE.prodMatrixCLM_apply] using congrArg Prod.fst
        (planarJac_mulVec_eq_fderiv F p₀ hF_diff p)
    · simpa [_root_.ODE.prodMatrixCLM_apply] using congrArg Prod.snd
        (planarJac_mulVec_eq_fderiv F p₀ hF_diff p)
  have hF_deriv : HasFDerivAt F (_root_.ODE.prodMatrixCLM (planarJac F p₀)) p₀ := by
    rw [hjac_eq]; exact hF_diff.hasFDerivAt
  have hloc : _root_.ODE.IsLocallyAsymptoticallyStable F p₀ :=
    _root_.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0 hF_deriv
      (hH p₀).1 (hH p₀).2
  have hroa_univ : _root_.ODE.regionOfAttraction F p₀ = Set.univ := by
    by_contra hne
    obtain ⟨R₀, M₀, hR₀, hM₀, hflux⟩ := orthogonalFlow_flux_ineq_on_exit_arc hF h0 hH hne
    obtain ⟨R₁, hR₁, c, hc, hF_coerc⟩ := hcoerc
    let R_star := max R₀ R₁
    let R_max := R_star + (2 * Real.pi * R₀ * M₀) / c + 1
    have hR₀_lt : R₀ < R_max := by
      have h1 : 0 ≤ (2 * Real.pi * R₀ * M₀) / c := div_nonneg (by positivity) hc.le
      linarith [le_max_left R₀ R₁]
    obtain ⟨σ₀, s_exit, hs_exit, hσ₀_c1, hR_max_le, h_exit_eq, h_ge_R₀, -, -, h_int_lt⟩ :=
      hflux R_max hR₀_lt
    let H_set : Set ℝ := {s ∈ Icc 0 s_exit | euclidNorm (σ₀ s - p₀) ≤ R_star}
    have hH_ne : H_set.Nonempty := ⟨s_exit, ⟨hs_exit.le, le_rfl⟩,
      by rw [h_exit_eq]; exact le_max_left _ _⟩
    let s_hit := sInf H_set
    have hs_hit_mem : s_hit ∈ Icc 0 s_exit := by
      have hle_s : s_hit ≤ s_exit := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs_exit.le, le_rfl⟩,
        by rw [h_exit_eq]; exact le_max_left _ _⟩
      exact ⟨le_csInf hH_ne fun _ h ↦ h.1.1, hle_s⟩
    have hcont_r : Continuous (fun s ↦ euclidNorm (σ₀ s - p₀)) := by
      simp only [euclidNorm_def]; fun_prop
    have hr_hit_le : euclidNorm (σ₀ s_hit - p₀) ≤ R_star := by
      by_contra hgt
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp
        ((isOpen_Ioi (a := R_star)).preimage hcont_r) s_hit (not_le.mp hgt)
      obtain ⟨s, hs_mem, _⟩ := exists_lt_of_csInf_lt hH_ne (lt_add_of_pos_right s_hit hδ)
      have hs_ge : s_hit ≤ s := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hs_mem
      have hs_ball : s ∈ Metric.ball s_hit δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      exact (not_le_of_gt (hδ_ball hs_ball)) hs_mem.2
    have h_ge_Rstar : ∀ s ∈ Icc 0 s_hit, R_star ≤ euclidNorm (σ₀ s - p₀) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · by_cases hs0 : s_hit = 0
        · rw [hs0]
          have h1 : R_star ≤ R_max := by
            dsimp only [R_max]
            linarith [div_nonneg (by positivity : 0 ≤ 2 * Real.pi * R₀ * M₀) hc.le]
          exact h1.trans hR_max_le
        · by_contra hlt
          obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp
            ((isOpen_Iio (a := R_star)).preimage hcont_r) s_hit (not_le.mp hlt)
          let s' := max 0 (s_hit - δ / 2)
          have hlt' : s' < s_hit := max_lt (lt_of_le_of_ne hs_hit_mem.1 (Ne.symm hs0)) (by linarith)
          have hs'_mem : s' ∈ H_set := ⟨⟨le_max_left _ _, by linarith [hs_hit_mem.2]⟩,
            (hδ_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by
              linarith [le_max_right (0 : ℝ) (s_hit - δ / 2)], by linarith⟩)).le⟩
          exact (not_le_of_gt hlt') (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hs'_mem)
      · by_contra hlt
        exact (not_le_of_gt hs_lt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1, hs_lt.le.trans hs_hit_mem.2⟩, (not_le.mp hlt).le⟩)
    have hr_hit_eq : euclidNorm (σ₀ s_hit - p₀) = R_star :=
      le_antisymm hr_hit_le (h_ge_Rstar s_hit ⟨hs_hit_mem.1, le_rfl⟩)
    let r : ℝ → ℝ := fun s ↦ euclidNorm (σ₀ s - p₀)
    have hr_pos : ∀ s ∈ Icc 0 s_hit, 0 < r s := fun s hs ↦
      lt_of_lt_of_le (lt_of_lt_of_le hR₀ (le_max_left R₀ R₁)) (h_ge_Rstar s hs)
    let ddot : ℝ → ℝ := fun s ↦
      (σ₀ s - p₀).1 * (deriv σ₀ s).1 + (σ₀ s - p₀).2 * (deriv σ₀ s).2
    have hr_deriv : ∀ s ∈ Icc 0 s_hit, HasDerivAt r (ddot s / r s) s := fun s hs ↦ by
      have hσ₀_d : HasDerivAt (fun t ↦ σ₀ t - p₀) (deriv σ₀ s) s := by
        simpa using (hσ₀_c1.differentiable one_ne_zero s).hasDerivAt.sub_const p₀
      have hσ₁ : HasDerivAt (fun t ↦ (σ₀ t - p₀).1) (deriv σ₀ s).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hσ₀_d
      have hσ₂ : HasDerivAt (fun t ↦ (σ₀ t - p₀).2) (deriv σ₀ s).2 s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hσ₀_d
      have hsq_d : HasDerivAt (fun t ↦ (σ₀ t - p₀).1 ^ 2 + (σ₀ t - p₀).2 ^ 2)
          (2 * ddot s) s := by
        have h1 := (hσ₁.pow 2).add (hσ₂.pow 2)
        refine h1.congr_deriv ?_; dsimp only [ddot]; ring
      have hr_pos_s : 0 < r s := hr_pos s hs
      have hr_slope_eq : slope r s = fun t ↦
          slope (fun u ↦ (σ₀ u - p₀).1 ^ 2 + (σ₀ u - p₀).2 ^ 2) s t * (r t + r s)⁻¹ := by
        ext t
        have hr_nn : 0 ≤ r t := Real.sqrt_nonneg _
        have hsum_ne : r t + r s ≠ 0 := by linarith
        have hsq_eq : r t ^ 2 - r s ^ 2 =
            ((σ₀ t - p₀).1 ^ 2 + (σ₀ t - p₀).2 ^ 2) -
            ((σ₀ s - p₀).1 ^ 2 + (σ₀ s - p₀).2 ^ 2) := by
          dsimp only [r, euclidNorm_def]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        simp only [slope_def_field]
        field_simp [hsum_ne]
        exact congr_arg (· / (t - s)) (by linarith [hsq_eq])
      rw [hasDerivAt_iff_tendsto_slope, hr_slope_eq,
        show ddot s / r s = (2 * ddot s) * (r s + r s)⁻¹ by
          field_simp [hr_pos_s.ne']; ring]
      have h_lim_f := hasDerivAt_iff_tendsto_slope.mp hsq_d
      have h_lim_inv : Filter.Tendsto (fun t ↦ (r t + r s)⁻¹) (𝓝[≠] s) (𝓝 (r s + r s)⁻¹) :=
        ((hcont_r.continuousAt.add continuousAt_const).inv₀ (by dsimp; linarith)).mono_left
          nhdsWithin_le_nhds
      exact h_lim_f.mul h_lim_inv
    have hcs_r' : ∀ s ∈ Icc 0 s_hit, -(ddot s / r s) ≤ euclidNorm (deriv σ₀ s) := fun s hs ↦ by
      have hrp := hr_pos s hs
      rw [← neg_div, div_le_iff₀ hrp]
      have hsq : (-ddot s) ^ 2 ≤ (euclidNorm (deriv σ₀ s) * r s) ^ 2 := by
        dsimp only [r, ddot, euclidNorm_def]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        rw [neg_sq]
        nlinarith [sq_nonneg ((σ₀ s - p₀).1 * (deriv σ₀ s).2 - (σ₀ s - p₀).2 * (deriv σ₀ s).1)]
      have hrhs_nn : 0 ≤ euclidNorm (deriv σ₀ s) * r s := mul_nonneg (Real.sqrt_nonneg _) hrp.le
      nlinarith [sq_nonneg (euclidNorm (deriv σ₀ s) * r s + ddot s)]
    have hr_cont_d : ContinuousOn (fun s ↦ -(ddot s / r s)) (Icc 0 s_hit) := by
      refine ContinuousOn.neg
        (ContinuousOn.div ?_ hcont_r.continuousOn fun s hs ↦ (hr_pos s hs).ne')
      have hd_cont : Continuous (deriv σ₀) := hσ₀_c1.continuous_deriv le_rfl
      exact Continuous.continuousOn (by dsimp only [ddot]; fun_prop)
    have h_ftc : r 0 - r s_hit = ∫ s in (0 : ℝ)..s_hit, -(ddot s / r s) := by
      have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ (hr_deriv s (uIcc_of_le hs_hit_mem.1 ▸ hs)).neg)
        (hr_cont_d.intervalIntegrable_of_Icc hs_hit_mem.1)
      simpa [sub_eq_add_neg, add_comm] using h_eq.symm
    have h_len_le : R_max - R_star ≤ ∫ s in (0 : ℝ)..s_hit, euclidNorm (deriv σ₀ s) := by
      have h1 : R_max - R_star ≤ r 0 - r s_hit := by
        dsimp only [r]; rw [hr_hit_eq]; linarith
      refine h1.trans ?_
      rw [h_ftc]
      have hcont_len : Continuous (fun s ↦ euclidNorm (deriv σ₀ s)) := by
        have hd_cont : Continuous (deriv σ₀) := hσ₀_c1.continuous_deriv le_rfl
        simp only [euclidNorm_def]; fun_prop
      refine intervalIntegral.integral_mono_on hs_hit_mem.1
        (hr_cont_d.intervalIntegrable_of_Icc hs_hit_mem.1)
        (hcont_len.intervalIntegrable 0 s_hit) hcs_r'
    have h_c_mul : c * (R_max - R_star) ≤
        ∫ s in (0 : ℝ)..s_hit, euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s)) := by
      have hcont_len : Continuous (fun s ↦ euclidNorm (deriv σ₀ s)) := by
        have hd_cont : Continuous (deriv σ₀) := hσ₀_c1.continuous_deriv le_rfl
        simp only [euclidNorm_def]; fun_prop
      have hcont_int : Continuous (fun s ↦ euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s))) := by
        have hd_cont : Continuous (deriv σ₀) := hσ₀_c1.continuous_deriv le_rfl
        simp only [euclidNorm_def]; fun_prop
      have hmul : c * (R_max - R_star) ≤ ∫ s in (0 : ℝ)..s_hit, c * euclidNorm (deriv σ₀ s) := by
        rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left h_len_le hc.le
      refine hmul.trans (intervalIntegral.integral_mono_on hs_hit_mem.1
        (Continuous.intervalIntegrable (continuous_const.mul hcont_len) _ _)
        (hcont_int.intervalIntegrable 0 s_hit) fun s hs ↦ ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hF_coerc (σ₀ s)
        ((le_max_right R₀ R₁).trans (h_ge_Rstar s hs))) (Real.sqrt_nonneg _)
    have h_mono_exit : ∫ s in (0 : ℝ)..s_hit, euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s)) ≤
        ∫ s in (0 : ℝ)..s_exit, euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s)) := by
      have hcont_int : Continuous (fun s ↦ euclidNorm (deriv σ₀ s) * euclidNorm (F (σ₀ s))) := by
        have hd_cont : Continuous (deriv σ₀) := hσ₀_c1.continuous_deriv le_rfl
        simp only [euclidNorm_def]; fun_prop
      exact intervalIntegral.integral_mono_interval le_rfl hs_hit_mem.1 hs_hit_mem.2
        (Filter.Eventually.of_forall fun s ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (hcont_int.intervalIntegrable 0 s_exit)
    have h_c_eq : c * (R_max - R_star) = 2 * Real.pi * R₀ * M₀ + c := by
      dsimp only [R_max]; field_simp [hc.ne']; ring
    linarith [h_c_mul, h_mono_exit, h_int_lt, h_c_eq]
  refine ⟨mem_univ _, hloc.isLyapunovStable, fun x hx _ ↦ ?_⟩
  have hx0_mem : x 0 ∈ _root_.ODE.regionOfAttraction F p₀ := by rw [hroa_univ]; exact mem_univ _
  rw [_root_.ODE.mem_regionOfAttraction_iff] at hx0_mem
  exact hx0_mem.2 x hx

/-- **Olech's Global Asymptotic Stability Theorem (injective form, 1963)**: if `F : ℝ × ℝ → ℝ × ℝ`
is $C^1$, injective, has equilibrium `F p₀ = 0`, and has everywhere Hurwitz Jacobian, then `p₀` is
globally asymptotically stable in `Set.univ`. -/
theorem olech_global_stability_of_injective
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hinj : Function.Injective F) :
    _root_.ODE.IsGloballyAsymptoticallyStableIn F Set.univ p₀ := by
  have hF_diff : DifferentiableAt ℝ F p₀ := hF.differentiable one_ne_zero p₀
  obtain ⟨eF, heF⟩ := fderiv_continuousLinearEquiv_of_det_ne_zero F p₀ hF_diff (hH p₀).2.ne'
  have hstrict : HasStrictFDerivAt F (eF : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ :=
    hF.contDiffAt.hasStrictFDerivAt (by rw [heF]; exact hF_diff.hasFDerivAt) one_ne_zero
  have hinv := hstrict.to_localInverse
  have hnhds : F '' Metric.ball p₀ (1 / 2) ∈ 𝓝 (F p₀) := by
    have hball_mem : Metric.ball p₀ (1 / 2 : ℝ) ∈
        𝓝 (hstrict.localInverse F eF p₀ (F p₀)) := by
      rw [hstrict.localInverse_apply_image]
      exact Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 2)
    have hev := (hinv.continuousAt.eventually hball_mem).and hstrict.eventually_right_inverse
    exact mem_of_superset hev fun y ⟨hy1, hy2⟩ ↦ ⟨_, hy1, hy2⟩
  rw [h0] at hnhds
  obtain ⟨c, hc, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine olech_global_stability_of_coercive hF h0 hH ⟨1, zero_lt_one, c, hc, fun p hp ↦ ?_⟩
  have hp_not_ball : p ∉ Metric.ball p₀ (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt]
    have h2 : euclidNorm (p - p₀) ≤ 2 * ‖p - p₀‖ := euclidNorm_le_two_mul_prod_norm _
    linarith
  have hFp_not_img : F p ∉ F '' Metric.ball p₀ (1 / 2) := fun ⟨q, hq, hqp⟩ ↦
    hp_not_ball (hinj hqp ▸ hq)
  have hFp_not_ball : F p ∉ Metric.ball 0 c := fun h ↦ hFp_not_img (hball_sub h)
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hFp_not_ball
  exact hFp_not_ball.trans (prod_norm_le_euclidNorm _)

/-- **Planar Markus–Yamabe Global Stability under nonpositive diagonal Jacobian entries**:
if `F : ℝ × ℝ → ℝ × ℝ` is $C^1$, has equilibrium `F p₀ = 0`, has everywhere Hurwitz Jacobian, and
satisfies `∂₁ F₁ ≤ 0` and `∂₂ F₂ ≤ 0` everywhere, then `p₀` is globally asymptotically stable in
`Set.univ`. -/
theorem markus_yamabe_two_of_nonpos_diag
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (h00 : ∀ p, planarJac F p 0 0 ≤ 0) (h11 : ∀ p, planarJac F p 1 1 ≤ 0) :
    _root_.ODE.IsGloballyAsymptoticallyStableIn F Set.univ p₀ :=
  olech_global_stability_of_injective hF h0 hH (injective_of_hurwitz_nonpos_diag F hF hH h00 h11)

/-- **Planar Markus–Yamabe Global Stability under nonvanishing Jacobian product (Olech–Meisters)**:
if `F : ℝ × ℝ → ℝ × ℝ` is $C^1$, has equilibrium `F p₀ = 0`, has everywhere Hurwitz Jacobian, and
either `∂₁ F₁ · ∂₂ F₂` or `∂₂ F₁ · ∂₁ F₂` is everywhere nonvanishing, then `p₀` is globally
asymptotically stable in `Set.univ`. -/
theorem markus_yamabe_two_of_nonvanishing_jac
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hprod : (∀ p, planarJac F p 0 0 * planarJac F p 1 1 ≠ 0) ∨
      (∀ p, planarJac F p 0 1 * planarJac F p 1 0 ≠ 0)) :
    _root_.ODE.IsGloballyAsymptoticallyStableIn F Set.univ p₀ :=
  olech_global_stability_of_injective hF h0 hH (olech_meisters_injective_of_hurwitz F hF hH hprod)

/-! ### Section 3: Global Hurwitz Angle Lift and Pullback Line-Flow Obstruction -/

/-- Global continuous `(0, 2π)` angular lift for a $C^1$ everywhere-Hurwitz planar vector field
`F : ℝ × ℝ → ℝ × ℝ`: there exists a continuous map `θ_lift : (ℝ × ℝ) × ℝ → ℝ` satisfying
`θ_lift (p, θ) - θ ∈ (0, 2π)` everywhere and aligning `(cos (θ_lift (p, θ)), sin (θ_lift (p, θ)))`
with `DF(p) (cos θ, sin θ)`. -/
theorem hurwitz_angle_lift {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p)) :
    ∃ θ_lift : (ℝ × ℝ) × ℝ → ℝ,
      Continuous θ_lift ∧
      (∀ p θ, θ_lift (p, θ) - θ ∈ Ioo 0 (2 * Real.pi)) ∧
      ∀ p θ,
        let w := fderiv ℝ F p (Real.cos θ, Real.sin θ)
        w.1 = euclidNorm w * Real.cos (θ_lift (p, θ)) ∧
        w.2 = euclidNorm w * Real.sin (θ_lift (p, θ)) := by
  let e := _root_.ODE.prodComplexEquiv
  let v : ℝ → ℝ × ℝ := fun θ ↦ (Real.cos θ, Real.sin θ)
  have hv_ne : ∀ θ, v θ ≠ 0 := fun θ h ↦ by
    have hsq := Real.cos_sq_add_sin_sq θ
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [v, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rw [h1, h2] at hsq; norm_num at hsq
  let w : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ F q.1 (v q.2)
  have hw_cont : Continuous w := by
    have hf_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
    have hv_cont : Continuous v := Real.continuous_cos.prodMk Real.continuous_sin
    exact isBoundedBilinearMap_apply.continuous.comp
      ((hf_cont.comp continuous_fst).prodMk (hv_cont.comp continuous_snd))
  have hw_ne : ∀ q, w q ≠ 0 := fun q hq ↦ by
    obtain ⟨eF, heF⟩ := fderiv_continuousLinearEquiv_of_det_ne_zero F q.1
      (hF.differentiable one_ne_zero q.1) (hH q.1).2.ne'
    have h1 : eF (v q.2) = 0 := by simpa [w, ← heF] using hq
    exact hv_ne q.2 (eF.injective (h1.trans (map_zero eF).symm))
  let z : (ℝ × ℝ) × ℝ → ℂ := fun q ↦ e (w q)
  have hz_ne : ∀ q, z q ≠ 0 := fun q h ↦ hw_ne q (e.injective (by simpa [z] using h))
  let u : (ℝ × ℝ) × ℝ → Circle := fun q ↦ ⟨z q / ‖z q‖, by
    change z q / ‖z q‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr (hz_ne q))]⟩
  have hu_cont : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    exact (e.continuous.comp hw_cont).div
      (Complex.continuous_ofReal.comp (e.continuous.comp hw_cont).norm)
      (fun q ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne q)))
  let H : C(↑I × ((ℝ × ℝ) × ℝ), Circle) :=
    ⟨fun q ↦ u ((q.1 : ℝ) • q.2.1, (q.1 : ℝ) * q.2.2), hu_cont.comp
      (((continuous_subtype_val.comp continuous_fst).smul
          (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))⟩
  let α₀ : ℝ := Complex.arg ((u (0, 0) : Circle) : ℂ)
  have hH0 : ∀ q : (ℝ × ℝ) × ℝ, H (0, q) = Circle.exp α₀ := fun q ↦ by
    apply Subtype.ext
    rw [Circle.coe_exp]
    have hn : ‖((u (0, 0) : Circle) : ℂ)‖ = 1 := Circle.norm_coe (u (0, 0))
    have harg := Complex.norm_mul_exp_arg_mul_I ((u (0, 0) : Circle) : ℂ)
    simp only [hn, Complex.ofReal_one, one_mul] at harg
    simpa [H, α₀] using harg.symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const _ α₀) hH0
  let φ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ L (1, q)
  have hφ_cont : Continuous φ := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hφ_exp : ∀ q, Complex.exp ((φ q : ℂ) * Complex.I) = z q / ‖z q‖ := fun q ↦ by
    have hl := congrArg (fun f : ↑I × ((ℝ × ℝ) × ℝ) → Circle ↦ ((f (1, q) : Circle) : ℂ))
      (Circle.isCoveringMap_exp.liftHomotopy_lifts H (ContinuousMap.const _ α₀) hH0)
    rw [Function.comp_apply, Circle.coe_exp] at hl
    refine hl.trans ?_
    change ((u (((1 : ↑I) : ℝ) • q.1, ((1 : ↑I) : ℝ) * q.2) : Circle) : ℂ) = z q / ‖z q‖
    simp [u]
  have hφ_coords : ∀ q, (w q).1 = euclidNorm (w q) * Real.cos (φ q) ∧
      (w q).2 = euclidNorm (w q) * Real.sin (φ q) := fun q ↦ by
    have h1 := congrArg (· * (‖z q‖ : ℂ)) (hφ_exp q)
    have hnorm_ne : (‖z q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne q))
    rw [div_mul_cancel₀ _ hnorm_ne] at h1
    have heu : ‖z q‖ = euclidNorm (w q) := (euclidNorm_eq_complex (w q)).symm
    rw [heu, Complex.exp_mul_I] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    dsimp only [z, e] at hre him
    simp only [_root_.ODE.prodComplexEquiv_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, mul_one] at hre him
    exact ⟨by linarith, by linarith⟩
  have h_no_int : ∀ q (m : ℤ), φ q - q.2 ≠ 2 * Real.pi * m := fun q m hm ↦ by
    have hφ_eq : φ q = q.2 + m * (2 * Real.pi) := by linarith
    have hcos : Real.cos (φ q) = Real.cos q.2 := by
      rw [hφ_eq, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (φ q) = Real.sin q.2 := by
      rw [hφ_eq, Real.sin_add_int_mul_two_pi]
    have hw_eq : w q = euclidNorm (w q) • v q.2 := by
      ext <;> simp [(hφ_coords q).1, (hφ_coords q).2, hcos, hsin, v]
    have hjac := planarJac_mulVec_eq_fderiv F q.1 (hF.differentiable one_ne_zero q.1) (v q.2)
    change (planarJac F q.1 0 0 * (v q.2).1 + planarJac F q.1 0 1 * (v q.2).2,
      planarJac F q.1 1 0 * (v q.2).1 + planarJac F q.1 1 1 * (v q.2).2) = w q at hjac
    have hcross : planarCross (v q.2)
        (planarJac F q.1 0 0 * (v q.2).1 + planarJac F q.1 0 1 * (v q.2).2,
         planarJac F q.1 1 0 * (v q.2).1 + planarJac F q.1 1 1 * (v q.2).2) = 0 := by
      rw [hjac, hw_eq]
      change (v q.2).1 * (euclidNorm (w q) • v q.2).2 -
        (v q.2).2 * (euclidNorm (w q) • v q.2).1 = 0
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hdot_neg := isHurwitz2_dot_neg_of_cross_eq_zero (planarJac F q.1) (hH q.1) (v q.2)
      (hv_ne q.2) hcross
    rw [hjac, hw_eq] at hdot_neg
    have hdot_pos : 0 < planarDot (v q.2) (euclidNorm (w q) • v q.2) := by
      change 0 < (v q.2).1 * (euclidNorm (w q) • v q.2).1 +
        (v q.2).2 * (euclidNorm (w q) • v q.2).2
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, v]
      nlinarith [(euclidNorm_pos_iff (w q)).mpr (hw_ne q), Real.cos_sq_add_sin_sq q.2]
    linarith
  let k : ℤ := ⌊φ (0, 0) / (2 * Real.pi)⌋
  have hk_lt : 2 * Real.pi * k < φ (0, 0) ∧ φ (0, 0) < 2 * Real.pi * (k + 1) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 := Int.floor_le (φ (0, 0) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (φ (0, 0) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi, mul_comm] at h1
    rw [div_lt_iff₀ h2pi] at h2
    have hne_k : φ (0, 0) - 0 ≠ 2 * Real.pi * k := h_no_int (0, 0) k
    have hne_k1 : φ (0, 0) - 0 ≠ 2 * Real.pi * ((k + 1 : ℤ) : ℝ) := h_no_int (0, 0) (k + 1)
    push_cast at hne_k1
    exact ⟨lt_of_le_of_ne h1 (by simpa using hne_k.symm), by linarith⟩
  let θ_lift : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ φ q - 2 * Real.pi * k
  refine ⟨θ_lift, hφ_cont.sub continuous_const, fun p θ ↦ ?_, fun p θ ↦ ?_⟩
  · let g : ℝ → ℝ := fun t ↦ φ (t • p, t * θ) - t * θ
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      ((hφ_cont.comp ((continuous_id.smul continuous_const).prodMk
        (continuous_id.mul continuous_const))).sub
        (continuous_id.mul continuous_const)).continuousOn
    have hg0 : g 0 = φ (0, 0) := by simp [g]
    have hg1 : g 1 = φ (p, θ) - θ := by simp [g]
    have h_gt : 2 * Real.pi * k < g 1 := by
      by_contra hle
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont
        ⟨not_lt.mp hle, (hg0 ▸ hk_lt.1).le⟩
      exact h_no_int (t • p, t * θ) k ht
    have h_lt : g 1 < 2 * Real.pi * (k + 1) := by
      by_contra hge
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont
        ⟨(hg0 ▸ hk_lt.2).le, not_lt.mp hge⟩
      have := h_no_int (t • p, t * θ) (k + 1)
      push_cast at this; exact this ht
    rw [hg1] at h_gt h_lt
    exact ⟨by dsimp only [θ_lift]; linarith, by dsimp only [θ_lift]; linarith⟩
  · have hcos : Real.cos (θ_lift (p, θ)) = Real.cos (φ (p, θ)) := by
      have : φ (p, θ) = θ_lift (p, θ) + k * (2 * Real.pi) := by dsimp only [θ_lift]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (θ_lift (p, θ)) = Real.sin (φ (p, θ)) := by
      have : φ (p, θ) = θ_lift (p, θ) + k * (2 * Real.pi) := by dsimp only [θ_lift]; ring
      rw [this, Real.sin_add_int_mul_two_pi]
    rw [hcos, hsin]
    exact hφ_coords (p, θ)

/-- **Pullback line-flow angle-trapping and no-positive-tangent obstruction**: along any $C^1$
curve `γ : ℝ → ℝ × ℝ` on `[a, b]` whose image under an everywhere-Hurwitz $C^1$ map `F`
advances at positive speed along a fixed direction `v_θ = (cos θ, sin θ)` (`(F ∘ γ)'(s) =
c(s) • v_θ` with `c(s) > 0`), the tangent vector `deriv γ s` admits a continuous angle lift
`ψ` on `[a, b]` trapped strictly inside a single open `2π`-interval `(θ₀ - 2π, θ₀)` (with
`(cos θ₀, sin θ₀) = v_θ`), and in particular `deriv γ s` is never a nonnegative scalar multiple of
`v_θ`. -/
theorem no_positive_chord_of_hurwitz {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p))
    {γ : ℝ → ℝ × ℝ} {c : ℝ → ℝ} {a b θ : ℝ} (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hc : ∀ s ∈ Icc a b, 0 < c s)
    (hFγ : ∀ s ∈ Icc a b, HasDerivAt (F ∘ γ) (c s • (Real.cos θ, Real.sin θ)) s) :
    ∃ (ψ : ℝ → ℝ) (θ₀ : ℝ),
      ContinuousOn ψ (Icc a b) ∧
      Real.cos θ₀ = Real.cos θ ∧ Real.sin θ₀ = Real.sin θ ∧
      (∀ s ∈ Icc a b, ψ s ∈ Ioo (θ₀ - 2 * Real.pi) θ₀) ∧
      (∀ s ∈ Icc a b,
        (deriv γ s).1 = euclidNorm (deriv γ s) * Real.cos (ψ s) ∧
        (deriv γ s).2 = euclidNorm (deriv γ s) * Real.sin (ψ s)) ∧
      (∀ s ∈ Icc a b, ∀ lam : ℝ, 0 ≤ lam → deriv γ s ≠ lam • (Real.cos θ, Real.sin θ)) := by
  let e := _root_.ODE.prodComplexEquiv
  obtain ⟨θ_lift, hθ_cont, hθ_ioo, hθ_coords⟩ := hurwitz_angle_lift hF hH
  have h_chain : ∀ s ∈ Icc a b,
      fderiv ℝ F (γ s) (deriv γ s) = c s • (Real.cos θ, Real.sin θ) := fun s hs ↦ by
    have h1 := ((hF.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s
      (hγ.differentiable one_ne_zero s).hasDerivAt)
    have heq := h1.unique (hFγ s hs)
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using heq
  have hv_ne : (Real.cos θ, Real.sin θ) ≠ 0 := fun h ↦ by
    have hsq := Real.cos_sq_add_sin_sq θ
    have h1 : Real.cos θ = 0 := congrArg Prod.fst h
    have h2 : Real.sin θ = 0 := congrArg Prod.snd h
    rw [h1, h2] at hsq; norm_num at hsq
  have hd_ne : ∀ s ∈ Icc a b, deriv γ s ≠ 0 := fun s hs h0 ↦ by
    have h1 := h_chain s hs
    rw [h0, map_zero] at h1
    exact hv_ne ((smul_eq_zero.mp h1.symm).resolve_left (hc s hs).ne')
  let d_cl : ℝ → ℝ × ℝ := fun s ↦ deriv γ (Set.projIcc a b hab s)
  have hd_cl_cont : Continuous d_cl :=
    (hγ.continuous_deriv le_rfl).comp (continuous_subtype_val.comp continuous_projIcc)
  have hd_cl_ne : ∀ s, d_cl s ≠ 0 := fun s ↦ hd_ne _ (Set.projIcc a b hab s).2
  let z_d : ℝ → ℂ := fun s ↦ e (d_cl s)
  have hz_d_ne : ∀ s, z_d s ≠ 0 := fun s h ↦ hd_cl_ne s (e.injective (by simpa [z_d] using h))
  let u_d : ℝ → Circle := fun s ↦ ⟨z_d s / ‖z_d s‖, by
    change z_d s / ‖z_d s‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr (hz_d_ne s))]⟩
  have hu_d_cont : Continuous u_d := by
    refine Continuous.subtype_mk ?_ _
    exact (e.continuous.comp hd_cl_cont).div
      (Complex.continuous_ofReal.comp (e.continuous.comp hd_cl_cont).norm)
      (fun s ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_d_ne s)))
  let H_d : C(↑I × ℝ, Circle) :=
    ⟨fun p ↦ u_d ((1 - (p.1 : ℝ)) * a + (p.1 : ℝ) * p.2), hu_d_cont.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))⟩
  let α₀ : ℝ := Complex.arg ((u_d a : Circle) : ℂ)
  have hH_d0 : ∀ s : ℝ, H_d (0, s) = Circle.exp α₀ := fun s ↦ by
    apply Subtype.ext
    rw [Circle.coe_exp]
    have hn : ‖((u_d a : Circle) : ℂ)‖ = 1 := Circle.norm_coe (u_d a)
    have harg := Complex.norm_mul_exp_arg_mul_I ((u_d a : Circle) : ℂ)
    simp only [hn, Complex.ofReal_one, one_mul] at harg
    simpa [H_d, α₀] using harg.symm
  let L_d := Circle.isCoveringMap_exp.liftHomotopy H_d (ContinuousMap.const _ α₀) hH_d0
  let ψ : ℝ → ℝ := fun s ↦ L_d (1, s)
  have hψ_cont : Continuous ψ := L_d.continuous.comp (continuous_const.prodMk continuous_id)
  have hψ_coords : ∀ s ∈ Icc a b,
      (deriv γ s).1 = euclidNorm (deriv γ s) * Real.cos (ψ s) ∧
      (deriv γ s).2 = euclidNorm (deriv γ s) * Real.sin (ψ s) := fun s hs ↦ by
    have hl := congrArg (fun f : ↑I × ℝ → Circle ↦ ((f (1, s) : Circle) : ℂ))
      (Circle.isCoveringMap_exp.liftHomotopy_lifts H_d (ContinuousMap.const _ α₀) hH_d0)
    rw [Function.comp_apply, Circle.coe_exp] at hl
    have heq_proj : d_cl s = deriv γ s := by simp [d_cl, Set.projIcc_of_mem hab hs]
    have hl' : z_d s / (‖z_d s‖ : ℂ) = Complex.exp ((ψ s : ℂ) * Complex.I) := by
      refine Eq.trans ?_ hl.symm
      change z_d s / (‖z_d s‖ : ℂ) =
        ((u_d ((1 - ((1 : ↑I) : ℝ)) * a + ((1 : ↑I) : ℝ) * s) : Circle) : ℂ)
      simp [u_d]
    have h1 := congrArg (· * (‖z_d s‖ : ℂ)) hl'
    have hnorm_ne : (‖z_d s‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_d_ne s))
    rw [div_mul_cancel₀ _ hnorm_ne] at h1
    have heu : ‖z_d s‖ = euclidNorm (d_cl s) := (euclidNorm_eq_complex (d_cl s)).symm
    rw [heu, Complex.exp_mul_I] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    dsimp only [z_d, e] at hre him
    simp only [_root_.ODE.prodComplexEquiv_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, mul_one] at hre him
    rw [heq_proj] at hre him
    exact ⟨by linarith, by linarith⟩
  have h_align : ∀ s ∈ Icc a b,
      Real.cos (θ_lift (γ s, ψ s)) = Real.cos θ ∧
      Real.sin (θ_lift (γ s, ψ s)) = Real.sin θ := fun s hs ↦ by
    let r_s := euclidNorm (deriv γ s)
    have hr_pos : 0 < r_s := (euclidNorm_pos_iff (deriv γ s)).mpr (hd_ne s hs)
    have hd_eq : deriv γ s = r_s • (Real.cos (ψ s), Real.sin (ψ s)) := by
      ext <;> simp [(hψ_coords s hs).1, (hψ_coords s hs).2, r_s]
    have h_fderiv := h_chain s hs
    rw [hd_eq, map_smul] at h_fderiv
    let w := fderiv ℝ F (γ s) (Real.cos (ψ s), Real.sin (ψ s))
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h1 : (0 : ℝ × ℝ) = c s • (Real.cos θ, Real.sin θ) := by simpa [w, hw0] using h_fderiv
      exact hv_ne ((smul_eq_zero.mp h1.symm).resolve_left (hc s hs).ne')
    have hwu_pos : 0 < euclidNorm w := (euclidNorm_pos_iff w).mpr hw_ne
    have hnorms : r_s * euclidNorm w = c s := by
      have h1 := congrArg euclidNorm h_fderiv
      have h_mul : ∀ t ≥ 0, ∀ v : ℝ × ℝ, euclidNorm (t • v) = t * euclidNorm v := fun t ht v ↦ by
        simp only [euclidNorm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
      rw [h_mul r_s hr_pos.le, h_mul (c s) (hc s hs).le] at h1
      have hu1 : euclidNorm (Real.cos θ, Real.sin θ) = 1 := by
        simp [euclidNorm_def, Real.cos_sq_add_sin_sq]
      rwa [hu1, mul_one] at h1
    have hc1 := hθ_coords (γ s) (ψ s)
    have h_c1 : r_s * w.1 = c s * Real.cos θ := congrArg Prod.fst h_fderiv
    have h_c2 : r_s * w.2 = c s * Real.sin θ := congrArg Prod.snd h_fderiv
    rw [hc1.1, ← hnorms] at h_c1
    rw [hc1.2, ← hnorms] at h_c2
    have h_nz : r_s * euclidNorm w ≠ 0 := (mul_pos hr_pos hwu_pos).ne'
    exact ⟨mul_left_cancel₀ h_nz (by linear_combination h_c1),
      mul_left_cancel₀ h_nz (by linear_combination h_c2)⟩
  have h_mod : ∀ s ∈ Icc a b, ∃ m : ℤ, θ_lift (γ s, ψ s) = θ + m * (2 * Real.pi) := fun s hs ↦ by
    have hcos := (h_align s hs).1
    have hsin := (h_align s hs).2
    have h_exp : Complex.exp ((θ_lift (γ s, ψ s) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h_exp
    refine ⟨m, ?_⟩
    have hm' : (θ_lift (γ s, ψ s) : ℂ) = θ + m * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [add_mul, mul_assoc] using hm
    exact_mod_cast hm'
  obtain ⟨m₀, hm₀⟩ := h_mod a (left_mem_Icc.mpr hab)
  let θ₀ : ℝ := θ + m₀ * (2 * Real.pi)
  have h_const : ∀ s ∈ Icc a b, θ_lift (γ s, ψ s) = θ₀ := fun s hs ↦ by
    let g : ℝ → ℝ := fun t ↦ (θ_lift (γ t, ψ t) - θ) / (2 * Real.pi)
    have hg_cont : ContinuousOn g (Icc a s) :=
      (((hθ_cont.comp (hγ.continuous.prodMk hψ_cont)).sub continuous_const).div_const
        _).continuousOn
    have hg_int : ∀ t ∈ Icc a s, ∃ m : ℤ, g t = (m : ℝ) := fun t ht ↦ by
      obtain ⟨m, hm⟩ := h_mod t ⟨ht.1, ht.2.trans hs.2⟩
      exact ⟨m, by dsimp only [g]; rw [hm]; field_simp [Real.two_pi_pos.ne']; ring⟩
    have hg_const : g s = g a := by
      by_contra hne
      obtain ⟨ms, hms⟩ := hg_int s (right_mem_Icc.mpr hs.1)
      have hga : g a = (m₀ : ℝ) := by
        dsimp only [g]; rw [hm₀]; field_simp [Real.two_pi_pos.ne']; ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h_int_lt : ms < m₀ := by
          have : (ms : ℝ) < (m₀ : ℝ) := by linarith [hms, hga, hlt]
          exact_mod_cast this
        have h_le1 : (ms : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h_int_lt
        obtain ⟨t, ht, hmid⟩ := intermediate_value_Icc' hs.1 hg_cont
          (show g a - 1 / 2 ∈ Icc (g s) (g a) from
            ⟨by linarith [hms, hga, h_le1], by linarith⟩)
        have : ∃ m : ℤ, g a - 1 / 2 = (m : ℝ) := hmid ▸ hg_int t ht
        rcases this with ⟨m, hm⟩
        rw [hga] at hm
        have h2 : (2 * m₀ - 1 : ℤ) = (2 * m : ℤ) := by
          have : ((2 * m₀ - 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_injective this
        omega
      · have h_int_lt : m₀ < ms := by
          have : (m₀ : ℝ) < (ms : ℝ) := by linarith [hms, hga, hgt]
          exact_mod_cast this
        have h_le1 : (m₀ : ℝ) + 1 ≤ (ms : ℝ) := by exact_mod_cast h_int_lt
        obtain ⟨t, ht, hmid⟩ := intermediate_value_Icc hs.1 hg_cont
          (show g a + 1 / 2 ∈ Icc (g a) (g s) from
            ⟨by linarith, by linarith [hms, hga, h_le1]⟩)
        have : ∃ m : ℤ, g a + 1 / 2 = (m : ℝ) := hmid ▸ hg_int t ht
        rcases this with ⟨m, hm⟩
        rw [hga] at hm
        have h2 : (2 * m₀ + 1 : ℤ) = (2 * m : ℤ) := by
          have : ((2 * m₀ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_injective this
        omega
    have h_eq : (θ_lift (γ s, ψ s) - θ) / (2 * Real.pi) =
        (θ_lift (γ a, ψ a) - θ) / (2 * Real.pi) := hg_const
    have h_sub := mul_right_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') h_eq
    linarith [hm₀]
  refine ⟨ψ, θ₀, hψ_cont.continuousOn, ?_, ?_, fun s hs ↦ ?_, hψ_coords,
    fun s hs lam hlam hcol ↦ ?_⟩
  · dsimp only [θ₀]; rw [Real.cos_add_int_mul_two_pi]
  · dsimp only [θ₀]; rw [Real.sin_add_int_mul_two_pi]
  · have h1 := hθ_ioo (γ s) (ψ s)
    rw [h_const s hs] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · have hlam_pos : 0 < lam :=
      lt_of_le_of_ne hlam fun h0 ↦ hd_ne s hs (by rw [← h0, zero_smul] at hcol; exact hcol)
    have hnorm : euclidNorm (deriv γ s) = lam := by
      rw [hcol, euclidNorm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add,
        Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hlam_pos.le]
    have hcos_eq : Real.cos (ψ s) = Real.cos θ₀ := by
      have hc1 : (deriv γ s).1 = lam * Real.cos θ := congrArg Prod.fst hcol
      rw [(hψ_coords s hs).1, hnorm] at hc1
      have h_cos := mul_left_cancel₀ hlam_pos.ne' hc1
      rwa [show Real.cos θ₀ = Real.cos θ from by dsimp only [θ₀]; rw [Real.cos_add_int_mul_two_pi]]
    have hsin_eq : Real.sin (ψ s) = Real.sin θ₀ := by
      have hs1 : (deriv γ s).2 = lam * Real.sin θ := congrArg Prod.snd hcol
      rw [(hψ_coords s hs).2, hnorm] at hs1
      have h_sin := mul_left_cancel₀ hlam_pos.ne' hs1
      rwa [show Real.sin θ₀ = Real.sin θ from by dsimp only [θ₀]; rw [Real.sin_add_int_mul_two_pi]]
    have h_exp : Complex.exp ((ψ s : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h_exp
    have hm' : ψ s = θ₀ + m * (2 * Real.pi) := by
      have h_c : (ψ s : ℂ) = θ₀ + m * (2 * Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        simpa [add_mul, mul_assoc] using hm
      exact_mod_cast h_c
    have hioo := hθ_ioo (γ s) (ψ s)
    rw [h_const s hs, hm'] at hioo
    have hlt_0 : (-(m : ℝ)) < 1 := by nlinarith [hioo.2, Real.pi_pos]
    have hgt_neg1 : (0 : ℝ) < -(m : ℝ) := by nlinarith [hioo.1, Real.pi_pos]
    have hm0 : (-m : ℤ) < 1 ∧ 0 < (-m : ℤ) :=
      ⟨by exact_mod_cast hlt_0, by exact_mod_cast hgt_neg1⟩
    omega

end PaperLib.Analysis.ODE.MarkusYamabeFdn.GlobalStabilityCapstone
