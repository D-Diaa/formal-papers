/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.CalderonVaillancourt
public import PaperLib.Analysis.WeylPhaseSpace.FormOperator
public import PaperLib.Analysis.WeylPhaseSpace.ToeplitzOperator

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Phase-Space Oscillation and Essential Self-Adjointness of Weyl Operators

Phase-space oscillation criterion for essential self-adjointness of operator-valued continuous
sesquilinear forms on Schwartz space and deduced criteria for Weyl pseudodifferential operators:
1. **Husimi–Toeplitz decomposition and Gaussian heat remainder**: for `A : ContSesqForm ℝ^d ℂ
   (K →L[ℂ] K)`, the Toeplitz operator of `A.husimiSymbol` defines a continuous sesquilinear form on
   `𝓢(ℝ^d, K)` equal to `(2π)^{-d} ∫_{ℝ^{2d}} e^{-‖w‖²/2} (α_w A) dw`, with `L²(ℝ^d; K)`-bounded
   self-adjoint remainder when the first coordinate phase-space derivatives have linearly bounded
   `L²(ℝ^d; K)` oscillation.
2. **Essential self-adjointness criteria for Weyl operators**: applying the form criterion and the
   operator-valued Calderón–Vaillancourt theorem for `M_{∞,1}(ℝ^{2d}; B(K))` yields essential
   self-adjointness of `op^w(f)` on `L²(ℝ^d; K)` with domain `𝓢(ℝ^d; K)`.

## Main declarations

- `PhaseSpace.ContSesqForm.hasSchwartzOperator_of_phaseCoordDeriv_osc`,
  `isEssentiallySelfAdjoint_schwartzPMap_of_osc`,
  `isEssentiallySelfAdjoint_schwartzPMap_of_secondDeriv`,
  `isEssentiallySelfAdjoint_schwartzPMap_of_osc_finiteDimensional`
- `TemperedDistribution.isEssentiallySelfAdjoint_weylForm_of_osc`,
  `isEssentiallySelfAdjoint_weylForm_of_secondDeriv`,
  `isEssentiallySelfAdjoint_weylForm_of_inModulationSpaceInfOne`,
  `isEssentiallySelfAdjoint_weylForm_of_contDiff_bounded`, `exists_weylForm_esa_l2_witness`
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Module Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
  LineDeriv LinearPMap NNReal RealInnerProductSpace SchwartzMap

namespace PhaseSpace.ContSesqForm

/-! ### 1. Essential self-adjointness criterion via Husimi–Toeplitz operators and heat remainder -/

section OscillationESA

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private lemma integral_exp_neg_norm_sq_eucl2d :
    ∫ w : Eucl2d, Real.exp (-‖w‖ ^ 2) = Real.pi ^ d := by
  have hin := congrArg Complex.re (SchwartzMap.inner_toLp_gaussianGroundState (2 * d))
  rw [Complex.one_re, L2.inner_def] at hin
  let Ω2d := SchwartzMap.gaussianGroundState (2 * d)
  have hint_c : Integrable (fun w : Eucl2d ↦ star (Ω2d w) * Ω2d w) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
      (SchwartzMap.conjCLE Eucl2d Ω2d) Ω2d).integrable
  have hae : (∫ w : Eucl2d, ⟪(Ω2d.toLp 2 (volume : Measure Eucl2d)) w,
        (Ω2d.toLp 2 (volume : Measure Eucl2d)) w⟫_ℂ) = ∫ w : Eucl2d, star (Ω2d w) * Ω2d w := by
    refine integral_congr_ae ?_
    filter_upwards [Ω2d.coeFn_toLp 2 volume] with w hw
    rw [hw, RCLike.inner_apply', Complex.star_def]
  rw [hae, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c] at hin
  have hsqrt4 : (Real.sqrt (Real.sqrt Real.pi)) ^ (2 * d) *
      (Real.sqrt (Real.sqrt Real.pi)) ^ (2 * d) = Real.pi ^ d := by
    rw [← pow_add, ← two_mul (2 * d), show 2 * (2 * d) = 4 * d by ring, pow_mul]
    congr 1
    calc Real.sqrt (Real.sqrt Real.pi) ^ 4
        = (Real.sqrt (Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
      _ = Real.sqrt Real.pi ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpt (w : Eucl2d) : Complex.reCLM (star (Ω2d w) * Ω2d w) =
      (Real.pi ^ d)⁻¹ * Real.exp (-‖w‖ ^ 2) := by
    dsimp only [Ω2d]
    rw [← SchwartzMap.conjCLE_apply, SchwartzMap.conjCLE_gaussianGroundState,
      SchwartzMap.gaussianGroundState_apply_exp]
    have h1 : Complex.exp (-((‖w‖ ^ 2 / 2 : ℝ) : ℂ)) /
          ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) ^ (2 * d) *
          (Complex.exp (-((‖w‖ ^ 2 / 2 : ℝ) : ℂ)) /
            ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) ^ (2 * d)) =
        ((((Real.pi ^ d)⁻¹ * Real.exp (-‖w‖ ^ 2) : ℝ)) : ℂ) := by
      rw [div_mul_div_comm, ← Complex.exp_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hsqrt4]
      have hexp : -((‖w‖ ^ 2 / 2 : ℝ) : ℂ) + -((‖w‖ ^ 2 / 2 : ℝ) : ℂ) =
          ((-‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [h1, Complex.reCLM_apply, Complex.ofReal_re]
  simp_rw [hpt] at hin
  rw [integral_const_mul] at hin
  have hpi : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_pos.ne'
  field_simp [hpi] at hin; linarith

private lemma integral_exp_neg_two_norm_sq_eucl2d :
    ∫ z : Eucl2d, Real.exp (-2 * ‖z‖ ^ 2) = (Real.pi / 2) ^ d := by
  have hcov := Measure.integral_comp_smul (E := Eucl2d) (μ := volume)
    (fun w : Eucl2d ↦ Real.exp (-‖w‖ ^ 2)) (Real.sqrt 2)
  have hdim : Module.finrank ℝ Eucl2d = 2 * d := finrank_euclideanSpace_fin
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [hdim, abs_inv, abs_of_pos (pow_pos hpos (2 * d)), pow_mul, Real.sq_sqrt two_pos.le,
    smul_eq_mul, integral_exp_neg_norm_sq_eucl2d] at hcov
  have hfn : (fun z : Eucl2d ↦ Real.exp (-‖Real.sqrt 2 • z‖ ^ 2)) =
      fun z ↦ Real.exp (-2 * ‖z‖ ^ 2) := funext fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_pow, Real.sq_sqrt two_pos.le]; ring_nf
  rw [hfn] at hcov; rw [hcov, div_pow, div_eq_inv_mul]

private lemma integral_heatGaussian_eucl2d :
    ∫ w : Eucl2d, ((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2)) = 1 := by
  rw [integral_const_mul]
  have hcov := Measure.integral_comp_smul (E := Eucl2d) (μ := volume)
    (fun u : Eucl2d ↦ Real.exp (-‖u‖ ^ 2)) (Real.sqrt 2)⁻¹
  have hdim : Module.finrank ℝ Eucl2d = 2 * d := finrank_euclideanSpace_fin
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  rw [hdim, abs_inv, abs_of_pos (pow_pos hpos (2 * d)), inv_pow, inv_inv, pow_mul,
    Real.sq_sqrt two_pos.le, smul_eq_mul, integral_exp_neg_norm_sq_eucl2d] at hcov
  have hfn : (fun w : Eucl2d ↦ Real.exp (-‖(Real.sqrt 2)⁻¹ • w‖ ^ 2)) =
      fun w ↦ Real.exp (-(‖w‖ ^ 2 / 2)) := funext fun w ↦ by
    rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_pow, inv_pow, Real.sq_sqrt two_pos.le]; ring_nf
  rw [hfn] at hcov; rw [hcov, mul_pow]
  exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero d two_ne_zero) (pow_ne_zero d Real.pi_pos.ne'))

private lemma gaussian_wigner_self_conv (u v : Eucl2d) :
    ∫ z : Eucl2d, (Real.pi ^ d)⁻¹ * Real.exp (-‖v + z‖ ^ 2) *
        ((Real.pi ^ d)⁻¹ * Real.exp (-‖u + z‖ ^ 2)) =
      ((2 * π) ^ d)⁻¹ * Real.exp (-(‖u - v‖ ^ 2 / 2)) := by
  have hrew (z : Eucl2d) :
      (Real.pi ^ d)⁻¹ * Real.exp (-‖v + z‖ ^ 2) *
        ((Real.pi ^ d)⁻¹ * Real.exp (-‖u + z‖ ^ 2)) =
        ((Real.pi ^ d)⁻¹ * (Real.pi ^ d)⁻¹ * Real.exp (-(‖u - v‖ ^ 2 / 2))) *
          Real.exp (-2 * ‖z + (2 : ℝ)⁻¹ • (u + v)‖ ^ 2) := by
    have hpar := parallelogram_law_with_norm ℝ (z + (2 : ℝ)⁻¹ • (u + v)) ((2 : ℝ)⁻¹ • (u - v))
    have hp1 : z + (2 : ℝ)⁻¹ • (u + v) + (2 : ℝ)⁻¹ • (u - v) = u + z := by module
    have hp2 : z + (2 : ℝ)⁻¹ • (u + v) - (2 : ℝ)⁻¹ • (u - v) = v + z := by module
    rw [hp1, hp2, norm_smul, Real.norm_of_nonneg (by positivity)] at hpar
    have hsq : -‖v + z‖ ^ 2 + -‖u + z‖ ^ 2 =
        -(‖u - v‖ ^ 2 / 2) + (-2 * ‖z + (2 : ℝ)⁻¹ • (u + v)‖ ^ 2) := by linarith
    calc (Real.pi ^ d)⁻¹ * Real.exp (-‖v + z‖ ^ 2) *
            ((Real.pi ^ d)⁻¹ * Real.exp (-‖u + z‖ ^ 2))
        = (Real.pi ^ d)⁻¹ * (Real.pi ^ d)⁻¹ *
            (Real.exp (-‖v + z‖ ^ 2) * Real.exp (-‖u + z‖ ^ 2)) := by ring
      _ = ((Real.pi ^ d)⁻¹ * (Real.pi ^ d)⁻¹ * Real.exp (-(‖u - v‖ ^ 2 / 2))) *
            Real.exp (-2 * ‖z + (2 : ℝ)⁻¹ • (u + v)‖ ^ 2) := by
          rw [← Real.exp_add, hsq, Real.exp_add]; ring
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun z : Eucl2d ↦ Real.exp (-2 * ‖z‖ ^ 2)) ((2 : ℝ)⁻¹ • (u + v)),
    integral_exp_neg_two_norm_sq_eucl2d]
  have hpi : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_pos.ne'
  have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  rw [div_pow, mul_pow]; field_simp [hpi, h2]

private def convShearCLE : (Eucl2d × Eucl2d) ≃L[ℝ] (Eucl2d × Eucl2d) where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  map_add' p q := Prod.ext rfl (add_sub_add_comm p.1 q.1 p.2 q.2)
  map_smul' r p := Prod.ext rfl (smul_sub r p.1 p.2).symm
  left_inv p := Prod.ext (add_sub_cancel p.2 p.1) rfl
  right_inv q := Prod.ext rfl (add_sub_cancel_left q.1 q.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def addShearRightCLE : (Eucl2d × Eucl2d) ≃L[ℝ] (Eucl2d × Eucl2d) where
  toFun q := (q.1, q.2 + q.1)
  invFun p := (p.1, p.2 - p.1)
  map_add' p q := Prod.ext rfl (add_add_add_comm p.2 q.2 p.1 q.1)
  map_smul' r p := by dsimp only [RingHom.id_apply]; exact Prod.ext rfl (smul_add r p.2 p.1).symm
  left_inv q := Prod.ext rfl (add_sub_cancel_right q.2 q.1)
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 p.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma exists_bound_seminorm_compSubConst_eucl2d (W : 𝓢(Eucl2d, ℂ)) (k m : ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ w : Eucl2d,
      SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ w W) ≤
        C * (1 + ‖w‖) ^ M := by
  let S : ℝ := ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ Eucl2d ℂ)) W
  refine ⟨2 ^ k * S, k, by positivity, fun w ↦ ?_⟩
  refine (SchwartzMap.compSubConstCLM ℂ w W).seminorm_le_bound ℂ k m (by positivity) fun u ↦ ?_
  have hu : ‖u‖ ^ k ≤ (1 + ‖u - w‖) ^ k * (1 + ‖w‖) ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) ((sub_add_cancel u w ▸ norm_add_le (u - w) w).trans
      (by nlinarith [norm_nonneg (u - w), norm_nonneg w])) k).trans_eq (mul_pow _ _ _)
  have hW_bd : (1 + ‖u - w‖) ^ k *
      ‖iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ w W)) u‖ ≤ 2 ^ k * S := by
    have hfn : ⇑(SchwartzMap.compSubConstCLM ℂ w W) = fun y ↦ W (y - w) := by ext y; rfl
    rw [hfn, iteratedFDeriv_comp_sub m w u]
    exact W.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m)) le_rfl le_rfl (u - w)
  calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ w W)) u‖
      ≤ ((1 + ‖u - w‖) ^ k * (1 + ‖w‖) ^ k) *
          ‖iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ w W)) u‖ :=
        mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = ((1 + ‖u - w‖) ^ k * ‖iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ w W)) u‖) *
          (1 + ‖w‖) ^ k := by ring
    _ ≤ (2 ^ k * S) * (1 + ‖w‖) ^ k := mul_le_mul_of_nonneg_right hW_bd (by positivity)

private lemma inner_toeplitzOpLp_husimi_smulVec (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    (ψ φ : 𝓢(Eucl, ℂ)) (v η : K) :
    ⟪(SchwartzMap.smulVec φ η).toLp 2 (volume : Measure Eucl),
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 (SchwartzMap.smulVec ψ v)⟫_ℂ =
      ∫ w : Eucl2d, (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) •
        ⟪η, (A.translatePhaseForm w) ψ φ v⟫_ℂ := by
  rw [PhaseSpace.inner_toeplitzPMap]
  let L : 𝓢(Eucl2d, ℂ) →L[ℂ] ℂ :=
    { toFun := fun Φ ↦ ⟪η, A.weylSymbol Φ v⟫_ℂ
      map_add' := fun Φ₁ Φ₂ ↦ by rw [map_add, _root_.add_apply, inner_add_right]
      map_smul' := fun c Φ ↦ by
        rw [map_smul, _root_.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
      cont := continuous_const.inner
        (((ContinuousLinearMap.apply ℂ K v).continuous).comp A.weylSymbol.continuous) }
  let Ω (z : Eucl2d) := SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z)
  let W₀ : 𝓢(Eucl2d, ℂ) := SchwartzMap.wignerSchwartz (SchwartzMap.hermitePiSchwartz d 0)
    (SchwartzMap.hermitePiSchwartz d 0)
  have hW_Ω (z : Eucl2d) :
      SchwartzMap.wignerSchwartz (Ω z) (Ω z) = SchwartzMap.compSubConstCLM ℂ (-z) W₀ := by
    ext u
    rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
      SchwartzMap.wignerSchwartz_hermitePiSchwartz_zero]
    have hΩ : Ω z = SchwartzMap.weylOpCLE (SchwartzMap.phaseCoordCLE d z)
        (SchwartzMap.hermitePiSchwartz d 0) := rfl
    rw [hΩ, SchwartzMap.wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero]
    have hadd : u + (2 : ℝ)⁻¹ •
        ((SchwartzMap.phaseCoordCLE d).symm
          (SchwartzMap.phaseCoordCLE d z + SchwartzMap.phaseCoordCLE d z)) = u + z := by
      rw [← map_add (SchwartzMap.phaseCoordCLE d) z z, ContinuousLinearEquiv.symm_apply_apply]
      module
    rw [hadd, PhaseSpace.sympForm_self, sub_self, PhaseSpace.sympForm_zero_left]
    simp
  let G_heat : 𝓢(Eucl2d, ℂ) :=
    ((2 * π) ^ d : ℂ)⁻¹ • SchwartzMap.gaussian (V := Eucl2d) (b := (1 / 2 : ℂ)) (by norm_num)
  have hG_heat_apply (w : Eucl2d) :
      G_heat w = ((((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    dsimp only [G_heat]
    rw [_root_.smul_apply, SchwartzMap.gaussian_apply, smul_eq_mul]
    have hexp : -(1 / 2 : ℂ) * (‖w‖ : ℂ) ^ 2 = ((-(‖w‖ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_exp]
    push_cast; rfl
  let W_pair : 𝓢(Eucl2d, ℂ) := SchwartzMap.wignerSchwartz ψ φ
  let H_conv : 𝓢(Eucl2d × Eucl2d, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ convShearCLE (SchwartzMap.prodMul G_heat W_pair)
  let K₀ : 𝓢(Eucl2d, ℂ) :=
    SchwartzMap.sliceRightCLM ℂ (0 : Eucl2d)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.prodComm ℝ Eucl2d Eucl2d)
        (SchwartzMap.partialFourierSndCLM Eucl2d Eucl2d ℂ H_conv))
  have hK₀_apply (u : Eucl2d) :
      K₀ u = ∫ w : Eucl2d, G_heat w * W_pair (u - w) := by
    dsimp only [K₀]
    rw [SchwartzMap.sliceRightCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
      SchwartzMap.partialFourierSndCLM_apply, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp [H_conv, convShearCLE, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      SchwartzMap.prodMul_apply]
  let c_pair : 𝓢(Eucl2d, ℂ) :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
      (SchwartzMap.conjCLE Eucl2d (SchwartzMap.coherentTransform d ℂ φ))
      (SchwartzMap.coherentTransform d ℂ ψ)
  have hc_pair_apply (z : Eucl2d) :
      c_pair z = star (SchwartzMap.coherentTransform d ℂ φ z) *
        SchwartzMap.coherentTransform d ℂ ψ z := by
    simp [c_pair, SchwartzMap.conjCLE_apply]
  let g₁ : Eucl2d → 𝓢(Eucl2d, ℂ) := fun z ↦
    (((2 * π) ^ d : ℂ)⁻¹ * c_pair z) • SchwartzMap.compSubConstCLM ℂ (-z) W₀
  let g₂ : Eucl2d → 𝓢(Eucl2d, ℂ) := fun w ↦
    G_heat w • SchwartzMap.compSubConstCLM ℂ w W_pair
  have hcont_compSub (W : 𝓢(Eucl2d, ℂ)) :
      Continuous fun w : Eucl2d ↦ SchwartzMap.compSubConstCLM ℂ w W := by
    let Wc := SchwartzMap.conjCLE Eucl2d W
    have heq : (fun w : Eucl2d ↦ SchwartzMap.compSubConstCLM ℂ w W) =
        (fun p : Eucl2d × Eucl2d ↦ SchwartzMap.stftWindow Wc p.1 p.2) ∘
          (fun w : Eucl2d ↦ (w, (0 : Eucl2d))) := by
      ext w u; simp [Wc, SchwartzMap.stftWindow_apply]
    rw [heq]
    exact (SchwartzMap.continuous_stftWindow Wc).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : Eucl2d ↦ (0 : Eucl2d)))
  have hg₁_cont : Continuous g₁ :=
    (continuous_const.mul c_pair.continuous).smul ((hcont_compSub W₀).comp continuous_neg)
  have hg₂_cont : Continuous g₂ := G_heat.continuous.smul (hcont_compSub W_pair)
  have hpow_int_schwartz (S : 𝓢(Eucl2d, ℂ)) (M : ℕ) :
      Integrable (fun z : Eucl2d ↦ (1 + ‖z‖) ^ M * ‖S z‖) volume := by
    let P : ℕ := 2 * d + 1
    have hdim : (finrank ℝ Eucl2d : ℝ) < (P : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self (2 * d)
    let U := (Finset.Iic (M + P, 0)).sup (schwartzSeminormFamily ℂ Eucl2d ℂ) S
    refine ((integrable_one_add_norm hdim).const_mul (2 ^ (M + P) * U)).mono'
      (((continuous_const.add continuous_norm).pow M).mul S.continuous.norm).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsup := S.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M + P, 0)) le_rfl le_rfl z
    rw [norm_iteratedFDeriv_zero] at hsup
    have hpow : (1 + ‖z‖) ^ M = (1 + ‖z‖) ^ (-(P : ℝ)) * (1 + ‖z‖) ^ (M + P) := by
      dsimp only [P]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]
      field_simp; ring
    rw [hpow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)
  have hg₁_sem (k m : ℕ) :
      Integrable (fun z : Eucl2d ↦ SchwartzMap.seminorm ℂ k m (g₁ z)) volume := by
    obtain ⟨C, M, _, hbd⟩ := exists_bound_seminorm_compSubConst_eucl2d W₀ k m
    refine ((hpow_int_schwartz c_pair M).const_mul (‖((2 * π) ^ d : ℂ)⁻¹‖ * C)).mono'
      (((schwartz_withSeminorms ℂ Eucl2d ℂ).continuous_seminorm (k, m)).comp
        hg₁_cont).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _)]
    dsimp only [g₁]
    rw [map_smul_eq_mul, norm_mul]
    have hbd' := hbd (-z); rw [norm_neg] at hbd'
    exact (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by ring)
  have hg₂_sem (k m : ℕ) :
      Integrable (fun w : Eucl2d ↦ SchwartzMap.seminorm ℂ k m (g₂ w)) volume := by
    obtain ⟨C, M, _, hbd⟩ := exists_bound_seminorm_compSubConst_eucl2d W_pair k m
    refine ((hpow_int_schwartz G_heat M).const_mul C).mono'
      (((schwartz_withSeminorms ℂ Eucl2d ℂ).continuous_seminorm (k, m)).comp
        hg₂_cont).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _)]
    dsimp only [g₂]
    rw [map_smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hbd w) (norm_nonneg _)).trans_eq (by ring)
  have hprod_schwartz_int (Q : 𝓢(Eucl2d × Eucl2d, ℂ)) :
      Integrable Q (volume.prod volume) := by
    let e : (Eucl2d × Eucl2d) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * (2 * d))) :=
      (SchwartzMap.phaseCoordCLE (2 * d)).symm
    have h1 : Integrable (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm Q)
        (volume : Measure (EuclideanSpace ℝ (Fin (2 * (2 * d))))) :=
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm Q).integrable
    exact (((SchwartzMap.measurePreserving_phaseCoordCLE_symm (2 * d)).integrable_comp_emb
      e.toHomeomorph.measurableEmbedding).mpr h1).congr (.of_forall fun p ↦ by
        rw [Function.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
          Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply])
  have hg₂_coeff (α : Fin (2 * d) → ℕ) :
      ∫ w : Eucl2d, SchwartzMap.hermiteCoeffCLM (2 * d) α (g₂ w) =
        SchwartzMap.hermiteCoeffCLM (2 * d) α K₀ := by
    let hα := SchwartzMap.hermitePiSchwartz (2 * d) α
    let Q₂ : 𝓢(Eucl2d × Eucl2d, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ convShearCLE
        (SchwartzMap.prodMul G_heat W_pair)
    let Q₂' : 𝓢(Eucl2d × Eucl2d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun p : Eucl2d × Eucl2d ↦ hα p.1) Q₂
    have htg_fst : (fun p : Eucl2d × Eucl2d ↦ hα p.1).HasTemperateGrowth :=
      hα.hasTemperateGrowth.comp (ContinuousLinearMap.fst ℝ Eucl2d Eucl2d).hasTemperateGrowth
    have hQ₂'_int := hprod_schwartz_int Q₂'
    have hQ₂'_apply (u w : Eucl2d) : Q₂' (u, w) = hα u * (G_heat w * W_pair (u - w)) := by
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_fst]
      simp [Q₂, convShearCLE, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        SchwartzMap.prodMul_apply]
    have hint_K₀ (u : Eucl2d) : (SchwartzMap.hermitePiSchwartz (2 * d) α u) * K₀ u =
        ∫ w : Eucl2d, Q₂' (u, w) := by
      rw [hK₀_apply, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun w ↦ (hQ₂'_apply u w).symm)
    rw [SchwartzMap.hermiteCoeffCLM_apply, integral_congr_ae (.of_forall hint_K₀),
      ← integral_prod _ hQ₂'_int, integral_prod_symm _ hQ₂'_int]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [SchwartzMap.hermiteCoeffCLM_apply]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hQ₂'_apply u w]; dsimp only [g₂, hα]
    rw [_root_.smul_apply, SchwartzMap.compSubConstCLM_apply, smul_eq_mul]
  have hg₁_pt (u : Eucl2d) : ∫ z : Eucl2d, g₁ z u = K₀ u := by
    have hmoyal (z : Eucl2d) :
        ((2 * π) ^ d : ℂ)⁻¹ * c_pair z =
          ∫ v : Eucl2d, star (W₀ (v + z)) * W_pair v := by
      rw [hc_pair_apply]
      have h1 : SchwartzMap.coherentTransform d ℂ ψ z =
          ⟪(Ω z).toLp 2 (volume : Measure Eucl), ψ.toLp 2 (volume : Measure Eucl)⟫_ℂ := by
        rw [SchwartzMap.coherentTransform_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Ω z).coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with y hy1 hy2
        rw [hy1, hy2, RCLike.inner_apply', Complex.star_def, smul_eq_mul]
      have h2 : star (SchwartzMap.coherentTransform d ℂ φ z) =
          ⟪φ.toLp 2 (volume : Measure Eucl), (Ω z).toLp 2 (volume : Measure Eucl)⟫_ℂ := by
        rw [SchwartzMap.coherentTransform_apply, L2.inner_def, Complex.star_def, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp 2 volume, (Ω z).coeFn_toLp 2 volume] with y hy1 hy2
        rw [hy1, hy2, RCLike.inner_apply', smul_eq_mul, map_mul, starRingEnd_self_apply, mul_comm]
      have hm := SchwartzMap.integral_conj_mul_wignerSchwartz (Ω z) (Ω z) ψ φ
      simp_rw [hW_Ω z, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add] at hm
      rw [h1, h2]
      exact (hm.trans (by ring)).symm
    let addShear : (Eucl2d × Eucl2d) ≃L[ℝ] (Eucl2d × Eucl2d) :=
      { toFun := fun p ↦ (p.2 + p.1, p.2)
        invFun := fun q ↦ (q.1 - q.2, q.2)
        map_add' := fun p q ↦ Prod.ext (add_add_add_comm p.2 q.2 p.1 q.1) rfl
        map_smul' := fun r p ↦ by
          dsimp only [RingHom.id_apply]; exact Prod.ext (smul_add r p.2 p.1).symm rfl
        left_inv := fun p ↦ Prod.ext (add_sub_cancel_left p.2 p.1) rfl
        right_inv := fun q ↦ Prod.ext (add_sub_cancel q.2 q.1) rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let R_u : 𝓢(Eucl2d × Eucl2d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun p : Eucl2d × Eucl2d ↦ W₀ (u + p.1))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ addShear
          (SchwartzMap.prodMul (SchwartzMap.conjCLE Eucl2d W₀) W_pair))
    have htg_W₀ : (fun p : Eucl2d × Eucl2d ↦ W₀ (u + p.1)).HasTemperateGrowth :=
      W₀.hasTemperateGrowth.comp
        ((Function.HasTemperateGrowth.const u).add
          (ContinuousLinearMap.fst ℝ Eucl2d Eucl2d).hasTemperateGrowth)
    have hR_u_int := hprod_schwartz_int R_u
    have hR_u_apply (z v : Eucl2d) :
        R_u (z, v) = (star (W₀ (v + z)) * W_pair v) * W₀ (u + z) := by
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_W₀]
      simp [addShear, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.prodMul_apply,
        SchwartzMap.conjCLE_apply]
      ring
    have hg₁_eq (z : Eucl2d) : g₁ z u = ∫ v : Eucl2d, R_u (z, v) := by
      dsimp only [g₁]
      rw [_root_.smul_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_eq_mul,
        hmoyal z, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun v ↦ (hR_u_apply z v).symm)
    simp_rw [hg₁_eq]
    rw [← integral_prod _ hR_u_int, integral_prod_symm _ hR_u_int]
    have hv_eval (v : Eucl2d) :
        (∫ z : Eucl2d, R_u (z, v)) = G_heat (u - v) * W_pair v := by
      have hW₀_real (y : Eucl2d) :
          W₀ y = ((((Real.pi ^ d)⁻¹ * Real.exp (-‖y‖ ^ 2) : ℝ)) : ℂ) := by
        dsimp only [W₀]
        rw [SchwartzMap.wignerSchwartz_hermitePiSchwartz_zero, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      have hpt_z (z : Eucl2d) :
          R_u (z, v) =
            W_pair v *
              ((((Real.pi ^ d)⁻¹ * Real.exp (-‖v + z‖ ^ 2) *
                ((Real.pi ^ d)⁻¹ * Real.exp (-‖u + z‖ ^ 2)) : ℝ)) : ℂ) := by
        rw [hR_u_apply, hW₀_real (v + z), hW₀_real (u + z), Complex.star_def,
          Complex.conj_ofReal]
        push_cast; ring
      simp_rw [hpt_z, integral_const_mul, integral_complex_ofReal, gaussian_wigner_self_conv u v,
        ← hG_heat_apply (u - v), mul_comm (W_pair v)]
    simp_rw [hv_eval]
    rw [hK₀_apply, ← integral_sub_left_eq_self (fun w : Eucl2d ↦ G_heat w * W_pair (u - w))
      volume u]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only; rw [sub_sub_cancel]
  have hg₁_coeff (α : Fin (2 * d) → ℕ) :
      ∫ z : Eucl2d, SchwartzMap.hermiteCoeffCLM (2 * d) α (g₁ z) =
        SchwartzMap.hermiteCoeffCLM (2 * d) α K₀ := by
    let hα := SchwartzMap.hermitePiSchwartz (2 * d) α
    let Q₁ : 𝓢(Eucl2d × Eucl2d, ℂ) :=
      ((2 * π) ^ d : ℂ)⁻¹ •
        SchwartzMap.smulLeftCLM ℂ (fun p : Eucl2d × Eucl2d ↦ hα p.2)
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ addShearRightCLE
            (SchwartzMap.prodMul c_pair W₀))
    have htg_snd : (fun p : Eucl2d × Eucl2d ↦ hα p.2).HasTemperateGrowth :=
      hα.hasTemperateGrowth.comp (ContinuousLinearMap.snd ℝ Eucl2d Eucl2d).hasTemperateGrowth
    have hQ₁_int := hprod_schwartz_int Q₁
    have hQ₁_eq (z u : Eucl2d) : Q₁ (z, u) = hα u * g₁ z u := by
      dsimp only [Q₁, g₁]
      rw [_root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg_snd,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        SchwartzMap.prodMul_apply, _root_.smul_apply, SchwartzMap.compSubConstCLM_apply,
        sub_neg_eq_add, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      simp only [addShearRightCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hmul_int (u : Eucl2d) :
        (SchwartzMap.hermitePiSchwartz (2 * d) α u) * K₀ u = ∫ z : Eucl2d, Q₁ (z, u) := by
      rw [← hg₁_pt u, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z ↦ (hQ₁_eq z u).symm)
    rw [SchwartzMap.hermiteCoeffCLM_apply, integral_congr_ae (.of_forall hmul_int),
      ← integral_prod_symm _ hQ₁_int, integral_prod _ hQ₁_int]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only; rw [SchwartzMap.hermiteCoeffCLM_apply]
    exact integral_congr_ae (.of_forall fun u ↦ (hQ₁_eq z u).symm)
  have hid₁ := SchwartzMap.integral_clm_eq_of_seminorm_integrable L g₁ K₀ hg₁_sem
    (L.continuous.comp hg₁_cont).aestronglyMeasurable
    (fun α ↦ ((SchwartzMap.hermiteCoeffCLM (2 * d) α).continuous.comp
      hg₁_cont).aestronglyMeasurable) hg₁_coeff
  have hid₂ := SchwartzMap.integral_clm_eq_of_seminorm_integrable L g₂ K₀ hg₂_sem
    (L.continuous.comp hg₂_cont).aestronglyMeasurable
    (fun α ↦ ((SchwartzMap.hermiteCoeffCLM (2 * d) α).continuous.comp
      hg₂_cont).aestronglyMeasurable) hg₂_coeff
  have h12 : (∫ z : Eucl2d, L (g₁ z)) = ∫ w : Eucl2d, L (g₂ w) := hid₁.trans hid₂.symm
  have hlhs : ((2 * π) ^ d : ℂ)⁻¹ *
      (∫ z : Eucl2d,
        ⟪SchwartzMap.coherentTransform d K (SchwartzMap.smulVec φ η) z,
          A.husimiSymbol z
            (SchwartzMap.coherentTransform d K (SchwartzMap.smulVec ψ v) z)⟫_ℂ) =
      ∫ z : Eucl2d, L (g₁ z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [g₁]
    rw [map_smul, smul_eq_mul, SchwartzMap.coherentTransform_smulVec,
      SchwartzMap.coherentTransform_smulVec, SchwartzMap.smulVec_apply,
      SchwartzMap.smulVec_apply, map_smul, inner_smul_left, inner_smul_right,
      ← Complex.star_def, hc_pair_apply, ← hW_Ω z]
    have haL : L (SchwartzMap.wignerSchwartz (Ω z) (Ω z)) = ⟪η, A.husimiSymbol z v⟫_ℂ := by
      change ⟪η, A.weylSymbol (SchwartzMap.wignerSchwartz (Ω z) (Ω z)) v⟫_ℂ = _
      rw [← TemperedDistribution.weylForm_apply, weylForm_weylSymbol, husimiSymbol_apply]
    rw [haL]; ring
  have hrhs : (∫ w : Eucl2d, L (g₂ w)) =
      ∫ w : Eucl2d, (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) •
        ⟪η, (A.translatePhaseForm w) ψ φ v⟫_ℂ := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [g₂]
    rw [map_smul, hG_heat_apply, Complex.coe_smul]
    congr 1
    have hcov : SchwartzMap.compSubConstCLM ℂ w W_pair =
        SchwartzMap.wignerSchwartz
          (SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d w)) ψ)
          (SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d w)) φ) := by
      rw [SchwartzMap.wignerSchwartz_weylOpCLE_neg, ContinuousLinearEquiv.symm_apply_apply]
    rw [hcov]
    change ⟪η, A.weylSymbol _ v⟫_ℂ = _
    rw [← TemperedDistribution.weylForm_apply, weylForm_weylSymbol]
    rfl
  exact hlhs.trans (h12.trans hrhs)

private def toeplitzSesqLinear (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    𝓢(Eucl, K) →ₗ[ℂ] 𝓢(Eucl, K) →ₗ⋆[ℂ] ℂ where
  toFun Ψ :=
    { toFun := fun Φ ↦
        ⟪Φ.toLp 2 (volume : Measure Eucl),
          PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ
      map_add' := fun Φ₁ Φ₂ ↦ by
        have hadd : (Φ₁ + Φ₂).toLp 2 (volume : Measure Eucl) =
            Φ₁.toLp 2 volume + Φ₂.toLp 2 volume := by
          simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add]
        rw [hadd, inner_add_left]
      map_smul' := fun c Φ ↦ by
        have hsmul : (c • Φ).toLp 2 (volume : Measure Eucl) = c • Φ.toLp 2 volume := by
          simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul]
        rw [hsmul, inner_smul_left]; rfl }
  map_add' Ψ₁ Ψ₂ := LinearMap.ext fun Φ ↦ by
    change ⟪Φ.toLp 2 (volume : Measure Eucl),
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 (Ψ₁ + Ψ₂)⟫_ℂ =
      ⟪Φ.toLp 2 volume, PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ₁⟫_ℂ +
        ⟪Φ.toLp 2 volume, PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ₂⟫_ℂ
    rw [PhaseSpace.toeplitzOpLp_add, inner_add_right]
  map_smul' c Ψ := LinearMap.ext fun Φ ↦ by
    change ⟪Φ.toLp 2 (volume : Measure Eucl),
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 (c • Ψ)⟫_ℂ =
      c * ⟪Φ.toLp 2 volume, PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ
    rw [PhaseSpace.toeplitzOpLp_smul, inner_smul_right]

private lemma exists_toeplitzOpLp_seminorm_bound (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    ∃ (t₁ t₂ : Finset (ℕ × ℕ)) (M : ℝ), 0 ≤ M ∧
      ∀ Ψ Φ : 𝓢(Eucl, K),
        ‖toeplitzSesqLinear A hcont hb0 Ψ Φ‖ ≤
          M * (t₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ *
            (t₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ := by
  let toL2 := SchwartzMap.toLpCLM ℂ K 2 (volume : Measure Eucl)
  obtain ⟨C_T, hC_T⟩ := PhaseSpace.norm_toeplitzPMap_le A.husimiSymbol hcont hb0
  let H := SchwartzMap.harmonicOscillatorSchwartzCLM d K
  obtain ⟨t₁, D₁, -, ht₁⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Eucl K)
    ((normSeminorm ℂ _).comp (toL2.comp H).toLinearMap)
    (continuous_norm.comp (toL2.comp H).continuous)
  obtain ⟨t₂, D₂, -, ht₂⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Eucl K)
    ((normSeminorm ℂ _).comp toL2.toLinearMap)
    (continuous_norm.comp toL2.continuous)
  let M₀ : ℝ := max 0 C_T * (D₁ : ℝ) * (D₂ : ℝ)
  refine ⟨t₁, t₂, M₀, by positivity, fun Ψ Φ ↦ ?_⟩
  have h1 : ‖PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ‖ ≤
      max 0 C_T * ‖(H Ψ).toLp 2 (volume : Measure Eucl)‖ :=
    (hC_T Ψ).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_T) (norm_nonneg _))
  have h2 : ‖(H Ψ).toLp 2 (volume : Measure Eucl)‖ ≤
      (D₁ : ℝ) * (t₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ := ht₁ Ψ
  have h3 : ‖Φ.toLp 2 (volume : Measure Eucl)‖ ≤
      (D₂ : ℝ) * (t₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ := ht₂ Φ
  change ‖⟪Φ.toLp 2 (volume : Measure Eucl),
      PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ‖ ≤ _
  calc ‖⟪Φ.toLp 2 (volume : Measure Eucl),
          PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ‖
      ≤ ‖Φ.toLp 2 volume‖ * ‖PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ‖ :=
        norm_inner_le_norm _ _
    _ ≤ ((D₂ : ℝ) * (t₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ) *
          (max 0 C_T * ((D₁ : ℝ) * (t₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ)) :=
        mul_le_mul h3 (h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_left 0 C_T)))
          (norm_nonneg _) (by positivity)
    _ = M₀ * (t₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ *
          (t₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ := by dsimp only [M₀]; ring

private def toeplitzSesqForm (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    ContSesqForm Eucl K ℂ :=
  ofBound (toeplitzSesqLinear A hcont hb0) (exists_toeplitzOpLp_seminorm_bound A hcont hb0)

private lemma toeplitzSesqForm_apply (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Ψ Φ : 𝓢(Eucl, K)) :
    toeplitzSesqForm A hcont hb0 Ψ Φ =
      ⟪Φ.toLp 2 (volume : Measure Eucl),
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ := rfl

omit [CompleteSpace K] in
private lemma exists_bound_seminorm_weylOpCLE_vec (k m : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ (w : Eucl2d) (Ψ : 𝓢(Eucl, K)),
        SchwartzMap.seminorm ℂ k m
          (SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d w)) Ψ) ≤
          C * (1 + ‖w‖) ^ M * (s.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ := by
  let S_ind := Finset.Iic (k, m)
  let C : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * 2 ^ k
  refine ⟨S_ind, C, k + m, Finset.sum_nonneg fun _ _ ↦ by positivity, fun w Ψ ↦ ?_⟩
  set z := -(SchwartzMap.phaseCoordCLE d w)
  let pΨ := (S_ind.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ
  refine (SchwartzMap.weylOpCLE z Ψ).seminorm_le_bound ℂ k m (by positivity) fun y ↦ ?_
  let E : Eucl → ℂ := fun u ↦
    Complex.exp (-Complex.I * ((⟪u, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))
  let F : Eucl → K := fun u ↦ Ψ (u + z.1)
  have hfn : ⇑(SchwartzMap.weylOpCLE z Ψ) = fun u ↦ E u • F u := by
    funext u; rw [SchwartzMap.weylOpCLE_apply, SchwartzMap.weylOpFun_apply]
  have hE_eq : E = fun u ↦
      Complex.exp (-Complex.I * (((2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp ((-Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ z.2))) u) := by
    funext u; dsimp only [E]; rw [← Complex.exp_add]; congr 1
    simp [smul_eq_mul, real_inner_comm u z.2]; ring
  let c₀ : ℂ := Complex.exp (-Complex.I * (((2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))
  let ℓ : Eucl →L[ℝ] ℂ := -Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ z.2))
  have hc₀ : ‖c₀‖ = 1 := by
    dsimp only [c₀]
    rw [show -Complex.I * (((2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ) =
      (((-(2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hℓ_norm : ‖ℓ‖ ≤ 1 + ‖w‖ := by
    have hz2 : ‖z.2‖ ≤ ‖w‖ := by
      dsimp only [z]; rw [Prod.snd_neg, norm_neg]
      refine le_of_sq_le_sq ?_ (norm_nonneg w)
      rw [SchwartzMap.norm_sq_phaseCoordCLE]
      linarith [sq_nonneg ‖(SchwartzMap.phaseCoordCLE d w).1‖]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    calc ‖ℓ u‖ = |⟪z.2, u⟫_ℝ| := by simp [ℓ]
      _ ≤ ‖z.2‖ * ‖u‖ := abs_real_inner_le_norm z.2 u
      _ ≤ (1 + ‖w‖) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
  have hE_cd : ContDiff ℝ ∞ E := by
    rw [hE_eq]
    exact contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp ℓ.contDiff)
  have hF_cd : ContDiff ℝ ∞ F := (Ψ.smooth ⊤).comp (contDiff_id.add contDiff_const)
  have hE_bd (i : ℕ) : ‖iteratedFDeriv ℝ i E y‖ ≤ (1 + ‖w‖) ^ i := by
    let Lc : ℂ →L[ℝ] ℂ := c₀ • ContinuousLinearMap.id ℝ ℂ
    have hLc : ‖Lc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
      simp [Lc, hc₀]
    have hcomp : E = Lc ∘ (Complex.exp ∘ ℓ) := by funext u; rw [hE_eq]; rfl
    have hexp_norm : ‖Complex.exp (ℓ y)‖ = 1 := by
      dsimp only [ℓ]
      rw [show (-Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ z.2))) y =
        (((-⟪z.2, y⟫_ℝ : ℝ) : ℂ) * Complex.I) by simp [smul_eq_mul]; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hcomp, Lc.iteratedFDeriv_comp_left
      (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp ℓ.contDiff).contDiffAt
      (mod_cast le_top)]
    calc ‖Lc.compContinuousMultilinearMap (iteratedFDeriv ℝ i (Complex.exp ∘ ℓ) y)‖
        ≤ ‖Lc‖ * ‖iteratedFDeriv ℝ i (Complex.exp ∘ ℓ) y‖ :=
          Lc.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * (1 * ‖ℓ‖ ^ i) := mul_le_mul hLc
          ((ℓ.norm_iteratedFDeriv_cexp_comp_le i y).trans_eq (by rw [hexp_norm]))
          (norm_nonneg _) zero_le_one
      _ ≤ (1 + ‖w‖) ^ i := by
          rw [one_mul, one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) hℓ_norm i
  have hz1 : ‖z.1‖ ≤ ‖w‖ := by
    dsimp only [z]; rw [Prod.fst_neg, norm_neg]
    refine le_of_sq_le_sq ?_ (norm_nonneg w)
    rw [SchwartzMap.norm_sq_phaseCoordCLE]
    linarith [sq_nonneg ‖(SchwartzMap.phaseCoordCLE d w).2‖]
  have hy_le : ‖y‖ ^ k ≤ (1 + ‖y + z.1‖) ^ k * (1 + ‖w‖) ^ k := by
    have h1 : ‖y‖ ≤ (1 + ‖y + z.1‖) * (1 + ‖w‖) := by
      have htri : ‖y‖ ≤ ‖y + z.1‖ + ‖z.1‖ := by
        calc ‖y‖ = ‖(y + z.1) - z.1‖ := by abel_nf
          _ ≤ ‖y + z.1‖ + ‖z.1‖ := norm_sub_le _ _
      linarith [mul_nonneg (norm_nonneg (y + z.1)) (norm_nonneg w), hz1, htri]
    exact (pow_le_pow_left₀ (norm_nonneg y) h1 k).trans_eq (mul_pow _ _ _)
  have hF_bd (r : ℕ) (hr : r ≤ m) :
      (1 + ‖y + z.1‖) ^ k * ‖iteratedFDeriv ℝ r F y‖ ≤ 2 ^ k * pΨ := by
    rw [show F = fun u ↦ Ψ (u + z.1) from rfl, iteratedFDeriv_comp_add_right r z.1 y]
    exact Ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m)) le_rfl hr (y + z.1)
  rw [hfn]
  have hleib := norm_iteratedFDeriv_smul_le hE_cd hF_cd y (n := m) (mod_cast le_top)
  let R : ℝ := 1 + ‖w‖
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ m (fun u ↦ E u • F u) y‖
      ≤ ((1 + ‖y + z.1‖) ^ k * R ^ k) * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i E y‖ * ‖iteratedFDeriv ℝ (m - i) F y‖ :=
        mul_le_mul hy_le hleib (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ((‖iteratedFDeriv ℝ i E y‖ * R ^ k) *
            ((1 + ‖y + z.1‖) ^ k * ‖iteratedFDeriv ℝ (m - i) F y‖)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * 2 ^ k) * (R ^ (k + m) * pΨ) := by
        have hpΨ_nn : 0 ≤ pΨ := apply_nonneg _ _
        have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hpow : R ^ i * R ^ k ≤ R ^ (k + m) := (pow_add R i k).symm.trans_le
          (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg w))
            (by have := Finset.mem_range.1 hi; omega))
        have hEi : ‖iteratedFDeriv ℝ i E y‖ * R ^ k ≤ R ^ i * R ^ k :=
          mul_le_mul_of_nonneg_right (hE_bd i) (pow_nonneg hR_nn k)
        have h1 : (‖iteratedFDeriv ℝ i E y‖ * R ^ k) *
            ((1 + ‖y + z.1‖) ^ k * ‖iteratedFDeriv ℝ (m - i) F y‖) ≤
            (R ^ i * R ^ k) * (2 ^ k * pΨ) :=
          mul_le_mul hEi (hF_bd (m - i) (Nat.sub_le m i)) (by positivity) (by positivity)
        have h2 := (h1.trans (mul_le_mul_of_nonneg_right hpow (by positivity))).trans_eq
          (by ring : R ^ (k + m) * (2 ^ k * pΨ) = 2 ^ k * (R ^ (k + m) * pΨ))
        exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = C * R ^ (k + m) * pΨ := by rw [← Finset.sum_mul]; dsimp only [C]; ring

omit [CompleteSpace K] in
private lemma exists_heat_translatePhaseForm_bound (B : ContSesqForm Eucl K ℂ) :
    ∃ (r₁ r₂ : Finset (ℕ × ℕ)) (M : ℝ), 0 ≤ M ∧ ∀ X Y : 𝓢(Eucl, K),
      Integrable (fun w : Eucl2d ↦
        (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) • ((B.translatePhaseForm w) X Y)) volume ∧
      (∫ w : Eucl2d,
        ‖(((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) • ((B.translatePhaseForm w) X Y)‖) ≤
        M * (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) X *
          (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Y := by
  obtain ⟨s₁, s₂, CB, hCB, hB_bd⟩ := B.exists_seminorm_bound
  choose t₁ C₁ M₁ hC₁ hbd₁ using
    fun p : ℕ × ℕ ↦ exists_bound_seminorm_weylOpCLE_vec (d := d) (K := K) p.1 p.2
  choose t₂ C₂ M₂ hC₂ hbd₂ using
    fun p : ℕ × ℕ ↦ exists_bound_seminorm_weylOpCLE_vec (d := d) (K := K) p.1 p.2
  let N₁ := s₁.sup M₁; let N₂ := s₂.sup M₂
  let r₁ := s₁.biUnion t₁; let r₂ := s₂.biUnion t₂
  let K₁ : ℝ := ∑ p ∈ s₁, C₁ p; let K₂ : ℝ := ∑ p ∈ s₂, C₂ p
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun p _ ↦ hC₁ p
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun p _ ↦ hC₂ p
  have htr_bd (w : Eucl2d) (X Y : 𝓢(Eucl, K)) :
      ‖(B.translatePhaseForm w) X Y‖ ≤
        (CB * K₁ * K₂ * (1 + ‖w‖) ^ (N₁ + N₂)) *
          (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) X *
          (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Y := by
    let WX := SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d w)) X
    let WY := SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d w)) Y
    have hs₁ : (s₁.sup (schwartzSeminormFamily ℂ Eucl K)) WX ≤
        K₁ * (1 + ‖w‖) ^ N₁ * (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) X := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
      have hsub : (t₁ p).sup (schwartzSeminormFamily ℂ Eucl K) X ≤
          r₁.sup (schwartzSeminormFamily ℂ Eucl K) X :=
        Seminorm.le_def.1 (Finset.sup_mono (Finset.subset_biUnion_of_mem t₁ hp)) X
      have hpow : (1 + ‖w‖) ^ M₁ p ≤ (1 + ‖w‖) ^ N₁ :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg w)) (Finset.le_sup (f := M₁) hp)
      have hcoef : C₁ p ≤ K₁ := Finset.single_le_sum (fun q _ ↦ hC₁ q) hp
      exact (hbd₁ p w X).trans (mul_le_mul (mul_le_mul hcoef hpow (by positivity) hK₁) hsub
        (apply_nonneg _ _) (by positivity))
    have hs₂ : (s₂.sup (schwartzSeminormFamily ℂ Eucl K)) WY ≤
        K₂ * (1 + ‖w‖) ^ N₂ * (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Y := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
      have hsub : (t₂ p).sup (schwartzSeminormFamily ℂ Eucl K) Y ≤
          r₂.sup (schwartzSeminormFamily ℂ Eucl K) Y :=
        Seminorm.le_def.1 (Finset.sup_mono (Finset.subset_biUnion_of_mem t₂ hp)) Y
      have hpow : (1 + ‖w‖) ^ M₂ p ≤ (1 + ‖w‖) ^ N₂ :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg w)) (Finset.le_sup (f := M₂) hp)
      have hcoef : C₂ p ≤ K₂ := Finset.single_le_sum (fun q _ ↦ hC₂ q) hp
      exact (hbd₂ p w Y).trans (mul_le_mul (mul_le_mul hcoef hpow (by positivity) hK₂) hsub
        (apply_nonneg _ _) (by positivity))
    rw [translatePhaseForm_apply]
    exact ((hB_bd WX WY).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs₁ hCB) hs₂
      (apply_nonneg _ _) (by positivity))).trans_eq (by rw [pow_add]; ring)
  let G_heat : 𝓢(Eucl2d, ℂ) :=
    ((2 * π) ^ d : ℂ)⁻¹ • SchwartzMap.gaussian (V := Eucl2d) (b := (1 / 2 : ℂ)) (by norm_num)
  have hwt_int : Integrable (fun w : Eucl2d ↦
      (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) * (1 + ‖w‖) ^ (N₁ + N₂)) volume := by
    let P : ℕ := 2 * d + 1
    have hdim : (finrank ℝ Eucl2d : ℝ) < (P : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self (2 * d)
    let U := (Finset.Iic (N₁ + N₂ + P, 0)).sup (schwartzSeminormFamily ℂ Eucl2d ℂ) G_heat
    refine ((integrable_one_add_norm hdim).const_mul (2 ^ (N₁ + N₂ + P) * U)).mono'
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp
        ((continuous_norm.pow 2).div_const 2)))).mul
        ((continuous_const.add continuous_norm).pow (N₁ + N₂))).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hG_norm : ‖G_heat w‖ = ((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2)) := by
      dsimp only [G_heat]
      rw [_root_.smul_apply, SchwartzMap.gaussian_apply, norm_smul, norm_inv, norm_pow,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]
      have hre : (-(1 / 2 : ℂ) * (‖w‖ : ℂ) ^ 2).re = -(‖w‖ ^ 2 / 2) := by
        rw [show -(1 / 2 : ℂ) * (‖w‖ : ℂ) ^ 2 = ((-(‖w‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre]
    have hsup := G_heat.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N₁ + N₂ + P, 0))
      le_rfl le_rfl w
    rw [norm_iteratedFDeriv_zero, hG_norm] at hsup
    have hpow : (1 + ‖w‖) ^ (N₁ + N₂) =
        (1 + ‖w‖) ^ (-(P : ℝ)) * (1 + ‖w‖) ^ (N₁ + N₂ + P) := by
      dsimp only [P]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]
      field_simp; ring
    rw [mul_comm _ ((1 + ‖w‖) ^ (N₁ + N₂)), hpow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)
  let M : ℝ := CB * K₁ * K₂ * ∫ w : Eucl2d,
    (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) * (1 + ‖w‖) ^ (N₁ + N₂)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  refine ⟨r₁, r₂, M, hM, fun X Y ↦ ?_⟩
  let SXY := (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) X *
    (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Y
  let F_int (w : Eucl2d) : ℂ :=
    (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) • ((B.translatePhaseForm w) X Y)
  have hpt (w : Eucl2d) : ‖F_int w‖ ≤ (CB * K₁ * K₂ * SXY) *
      ((((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) * (1 + ‖w‖) ^ (N₁ + N₂)) := by
    dsimp only [F_int]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (htr_bd w X Y) (by positivity)).trans_eq
      (by dsimp only [SXY]; ring)
  have hcont_F : Continuous F_int :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp
      ((continuous_norm.pow 2).div_const 2)))).smul
      (continuous_translatePhaseForm_apply B X Y)
  have hint : Integrable F_int volume :=
    (hwt_int.const_mul (CB * K₁ * K₂ * SXY)).mono' hcont_F.aestronglyMeasurable (.of_forall hpt)
  refine ⟨hint, (integral_mono hint.norm (hwt_int.const_mul _) hpt).trans_eq ?_⟩
  rw [integral_const_mul]; dsimp only [M, SXY]; ring

private lemma toeplitzSesqForm_eq_heat_extendVec (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    (Ψ Φ : 𝓢(Eucl, K)) :
    toeplitzSesqForm A hcont hb0 Ψ Φ =
      ∫ w : Eucl2d, (((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))) •
        ((A.extendVec.translatePhaseForm w) Ψ Φ) := by
  let B := A.extendVec
  obtain ⟨r₁, r₂, M, hM, hF_int⟩ := exists_heat_translatePhaseForm_bound B
  let ρ (w : Eucl2d) : ℝ := ((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))
  let F_int (X Y : 𝓢(Eucl, K)) (w : Eucl2d) : ℂ := ρ w • ((B.translatePhaseForm w) X Y)
  let H_form : ContSesqForm Eucl K ℂ :=
    ofBound
      { toFun := fun X ↦
          { toFun := fun Y ↦ ∫ w : Eucl2d, F_int X Y w
            map_add' := fun Y₁ Y₂ ↦ by
              have heq : F_int X (Y₁ + Y₂) = fun w ↦ F_int X Y₁ w + F_int X Y₂ w := by
                funext w
                change ρ w • ((B.translatePhaseForm w) X (Y₁ + Y₂)) =
                  ρ w • ((B.translatePhaseForm w) X Y₁) + ρ w • ((B.translatePhaseForm w) X Y₂)
                rw [(B.translatePhaseForm w).map_add_right, smul_add]
              rw [heq, integral_add (hF_int X Y₁).1 (hF_int X Y₂).1]
            map_smul' := fun c Y ↦ by
              have heq : F_int X (c • Y) = fun w ↦ starRingEnd ℂ c * F_int X Y w := by
                funext w
                change ρ w • ((B.translatePhaseForm w) X (c • Y)) =
                  starRingEnd ℂ c * (ρ w • ((B.translatePhaseForm w) X Y))
                rw [(B.translatePhaseForm w).map_smul_right, RCLike.real_smul_eq_coe_smul (K := ℂ),
                  RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, smul_eq_mul,
                  Complex.star_def]; ring
              rw [heq, integral_const_mul, smul_eq_mul] }
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
          change ∫ w, F_int (X₁ + X₂) Y w = (∫ w, F_int X₁ Y w) + ∫ w, F_int X₂ Y w
          have heq : F_int (X₁ + X₂) Y = fun w ↦ F_int X₁ Y w + F_int X₂ Y w := by
            funext w
            change ρ w • ((B.translatePhaseForm w) (X₁ + X₂) Y) =
              ρ w • ((B.translatePhaseForm w) X₁ Y) + ρ w • ((B.translatePhaseForm w) X₂ Y)
            rw [(B.translatePhaseForm w).map_add_left, smul_add]
          rw [heq, integral_add (hF_int X₁ Y).1 (hF_int X₂ Y).1]
        map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
          change ∫ w, F_int (c • X) Y w = c * ∫ w, F_int X Y w
          have heq : F_int (c • X) Y = fun w ↦ c * F_int X Y w := by
            funext w
            change ρ w • ((B.translatePhaseForm w) (c • X) Y) =
              c * (ρ w • ((B.translatePhaseForm w) X Y))
            rw [(B.translatePhaseForm w).map_smul_left, RCLike.real_smul_eq_coe_smul (K := ℂ),
              RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, smul_eq_mul]; ring
          rw [heq, integral_const_mul] }
      ⟨r₁, r₂, M, hM, fun X Y ↦ (norm_integral_le_integral_norm _).trans (hF_int X Y).2⟩
  have hEq : toeplitzSesqForm A hcont hb0 = H_form := by
    refine eq_of_smulVec fun ψ φ v η ↦ ?_
    change ⟪(SchwartzMap.smulVec φ η).toLp 2 (volume : Measure Eucl),
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 (SchwartzMap.smulVec ψ v)⟫_ℂ =
      ∫ w : Eucl2d, F_int (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ η) w
    rw [inner_toeplitzOpLp_husimi_smulVec]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    change ρ w • ⟪η, (A.translatePhaseForm w) ψ φ v⟫_ℂ =
      ρ w • ((A.extendVec.translatePhaseForm w)
        (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ η))
    rw [← extendVec_translatePhaseForm, extendVec_smulVec]
  exact congr_fun (congr_arg (fun Q : ContSesqForm Eucl K ℂ ↦ Q Ψ) hEq) Φ

private lemma lpNorm_sub_toeplitzSesqForm_lt_top (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    {c : ℝ} (hc : 0 < c)
    (hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖)))
    (hcont : Continuous A.husimiSymbol)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    (A.extendVec - toeplitzSesqForm A hcont hb0).lpNorm < ⊤ := by
  let B := A.extendVec
  let Q := toeplitzSesqForm A hcont hb0
  let ρ : Eucl2d → ℝ := fun w ↦ ((2 * π) ^ d)⁻¹ * Real.exp (-(‖w‖ ^ 2 / 2))
  have hρ_nn (w : Eucl2d) : 0 ≤ ρ w := by dsimp only [ρ]; positivity
  let G_heat : 𝓢(Eucl2d, ℂ) :=
    ((2 * π) ^ d : ℂ)⁻¹ • SchwartzMap.gaussian (V := Eucl2d) (b := (1 / 2 : ℂ)) (by norm_num)
  have hG_norm (w : Eucl2d) : ‖G_heat w‖ = ρ w := by
    dsimp only [G_heat, ρ]
    rw [_root_.smul_apply, SchwartzMap.gaussian_apply, norm_smul, norm_inv, norm_pow,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) * (‖w‖ : ℂ) ^ 2).re = -(‖w‖ ^ 2 / 2) := by
      rw [show -(1 / 2 : ℂ) * (‖w‖ : ℂ) ^ 2 = ((-(‖w‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [hre]
  have hρ_int : Integrable ρ volume := by
    simpa only [hG_norm] using G_heat.integrable.norm
  have hρ_mom_int : Integrable (fun w : Eucl2d ↦ ρ w * (‖w‖ * (1 + ‖w‖))) volume := by
    let P : ℕ := 2 * d + 1
    have hdim : (finrank ℝ Eucl2d : ℝ) < (P : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self (2 * d)
    let U := (Finset.Iic (2 + P, 0)).sup (schwartzSeminormFamily ℂ Eucl2d ℂ) G_heat
    refine ((integrable_one_add_norm hdim).const_mul (2 ^ (2 + P) * U)).mono'
      ((G_heat.continuous.norm.congr fun w ↦ hG_norm w).mul
        (continuous_norm.mul (continuous_const.add continuous_norm))).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn w) (by positivity))]
    have hsup := G_heat.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2 + P, 0)) le_rfl le_rfl w
    rw [norm_iteratedFDeriv_zero, hG_norm] at hsup
    have hw2 : ‖w‖ * (1 + ‖w‖) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have hpow : (1 + ‖w‖) ^ 2 = (1 + ‖w‖) ^ (-(P : ℝ)) * (1 + ‖w‖) ^ (2 + P) := by
      dsimp only [P]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]
      field_simp; ring
    calc ρ w * (‖w‖ * (1 + ‖w‖))
        ≤ ρ w * (1 + ‖w‖) ^ 2 := mul_le_mul_of_nonneg_left hw2 (hρ_nn w)
      _ = (1 + ‖w‖) ^ (-(P : ℝ)) * ((1 + ‖w‖) ^ (2 + P) * ρ w) := by rw [hpow]; ring
      _ ≤ (2 ^ (2 + P) * U) * (1 + ‖w‖) ^ (-(P : ℝ)) :=
          (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)
  obtain ⟨_, _, _, _, hheat_int⟩ := exists_heat_translatePhaseForm_bound B
  let M_rem : ℝ := (2 * d : ℝ) * c * ∫ w : Eucl2d, ρ w * (‖w‖ * (1 + ‖w‖))
  have hM_nn : 0 ≤ M_rem :=
    mul_nonneg (by positivity) (integral_nonneg fun w ↦ mul_nonneg (hρ_nn w) (by positivity))
  refine (lpNorm_lt_top_iff (B - Q)).mpr ⟨M_rem, hM_nn, fun Ψ Φ ↦ ?_⟩
  let nΨ := ‖Ψ.toLp 2 (volume : Measure Eucl)‖
  let nΦ := ‖Φ.toLp 2 (volume : Measure Eucl)‖
  have hosc_B (j : Fin (2 * d)) (z : Eucl2d) :
      ‖(B.phaseCoordDeriv j - (B.phaseCoordDeriv j).translatePhaseForm z) Ψ Φ‖ ≤
        (c * (1 + ‖z‖)) * nΨ * nΦ := by
    have hext : B.phaseCoordDeriv j - (B.phaseCoordDeriv j).translatePhaseForm z =
        (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec := by
      dsimp only [B]
      rw [map_sub, extendVec_phaseCoordDeriv, extendVec_translatePhaseForm,
        extendVec_phaseCoordDeriv]
    rw [hext]
    have henorm := ((A.phaseCoordDeriv j -
      (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.enorm_apply_le_lpNorm Ψ Φ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hosc j z) (by positivity))
        (by positivity))
    have hc1z : 0 ≤ c * (1 + ‖z‖) := mul_nonneg hc.le (by positivity)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_mul (mul_nonneg hc1z (norm_nonneg _)),
      ENNReal.ofReal_mul hc1z]
    simpa only [ofReal_norm, nΨ, nΦ] using henorm
  have hsym_diff (w : Eucl2d) :
      ‖((B.translatePhaseForm w - B) Ψ Φ) + ((B.translatePhaseForm (-w) - B) Ψ Φ)‖ ≤
        (2 * (2 * d : ℝ) * c * (‖w‖ * (1 + ‖w‖))) * nΨ * nΦ := by
    rw [translatePhaseForm_sub_apply B w Ψ Φ, translatePhaseForm_sub_apply B (-w) Ψ Φ]
    have hcont_int (z : Eucl2d) : IntervalIntegrable
        (fun t : ℝ ↦ ∑ j : Fin (2 * d),
          (z j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • z)) Ψ Φ))
        volume 0 1 := by
      have hc_sum : Continuous (fun t : ℝ ↦ ∑ j : Fin (2 * d),
          (z j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • z)) Ψ Φ)) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_translatePhaseForm_apply (B.phaseCoordDeriv j) Ψ Φ).comp
            (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ z))).const_smul
            (z j : ℂ)
      exact hc_sum.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add (hcont_int w) (hcont_int (-w))]
    have hpt_t (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖(∑ j : Fin (2 * d),
            (w j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • w)) Ψ Φ)) +
          (∑ j : Fin (2 * d),
            ((-w) j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • (-w))) Ψ Φ))‖ ≤
          (2 * (2 * d : ℝ) * c * (‖w‖ * (1 + ‖w‖))) * nΨ * nΦ := by
      rw [uIoc_of_le zero_le_one] at ht
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have htw_le : ‖t • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg w) ht_abs
      rw [← Finset.sum_add_distrib]
      have hterm_j (j : Fin (2 * d)) :
          ‖(w j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • w)) Ψ Φ) +
            ((-w) j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • (-w))) Ψ Φ)‖ ≤
            (2 * c * (‖w‖ * (1 + ‖w‖))) * nΨ * nΦ := by
        have hwj : ‖(w j : ℂ)‖ ≤ ‖w‖ := by
          simpa only [Complex.norm_real] using PiLp.norm_apply_le w j
        have hrew_j :
            (w j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • w)) Ψ Φ) +
              ((-w) j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • (-w))) Ψ Φ) =
            (w j : ℂ) •
              (((B.phaseCoordDeriv j -
                  (B.phaseCoordDeriv j).translatePhaseForm (-(t • w))) Ψ Φ) -
                ((B.phaseCoordDeriv j -
                  (B.phaseCoordDeriv j).translatePhaseForm (t • w)) Ψ Φ)) := by
          rw [PiLp.neg_apply, Complex.ofReal_neg, smul_neg, sub_apply, sub_apply]
          simp only [smul_eq_mul, neg_mul]
          ring
        rw [hrew_j, norm_smul]
        have h1_w : 1 + ‖-(t • w)‖ ≤ 1 + ‖w‖ := by rw [norm_neg]; linarith
        have h2_w : 1 + ‖t • w‖ ≤ 1 + ‖w‖ := by linarith
        have hb1 := (hosc_B j (-(t • w))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_w hc.le) (norm_nonneg _)) (norm_nonneg _))
        have hb2 := (hosc_B j (t • w)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2_w hc.le) (norm_nonneg _)) (norm_nonneg _))
        have hsub_le := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
        exact (mul_le_mul hwj hsub_le (norm_nonneg _) (norm_nonneg w)).trans_eq (by ring)
      calc ‖∑ j : Fin (2 * d),
              ((w j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • w)) Ψ Φ) +
                ((-w) j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • (-w))) Ψ Φ))‖
          ≤ ∑ j : Fin (2 * d),
              ‖(w j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • w)) Ψ Φ) +
                ((-w) j : ℂ) • (((B.phaseCoordDeriv j).translatePhaseForm (t • (-w))) Ψ Φ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin (2 * d), (2 * c * (‖w‖ * (1 + ‖w‖))) * nΨ * nΦ :=
            Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = (2 * (2 * d : ℝ) * c * (‖w‖ * (1 + ‖w‖))) * nΨ * nΦ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]; ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt_t
  have hQ_eq := toeplitzSesqForm_eq_heat_extendVec A hcont hb0 Ψ Φ
  have hB_eq : B Ψ Φ = ∫ w : Eucl2d, ρ w • B Ψ Φ := by
    rw [integral_smul_const, integral_heatGaussian_eucl2d, one_smul]
  have htr_int : Integrable (fun w : Eucl2d ↦ ρ w • ((B.translatePhaseForm w) Ψ Φ)) volume :=
    (hheat_int Ψ Φ).1
  have hdiff_int1 : Integrable (fun w : Eucl2d ↦ ρ w • ((B.translatePhaseForm w - B) Ψ Φ)) volume :=
    (htr_int.sub (hρ_int.smul_const (B Ψ Φ))).congr
      (.of_forall fun w ↦ by
        change ρ w • ((B.translatePhaseForm w) Ψ Φ) - ρ w • B Ψ Φ =
          ρ w • ((B.translatePhaseForm w - B) Ψ Φ)
        rw [sub_apply, smul_sub])
  have hρ_neg (w : Eucl2d) : ρ (-w) = ρ w := by dsimp only [ρ]; rw [norm_neg]
  have hdiff_int2 :
      Integrable (fun w : Eucl2d ↦ ρ w • ((B.translatePhaseForm (-w) - B) Ψ Φ)) volume :=
    (hdiff_int1.comp_neg).congr
      (.of_forall fun w ↦ congrArg (· • ((B.translatePhaseForm (-w) - B) Ψ Φ)) (hρ_neg w))
  have hQ_neg : Q Ψ Φ = ∫ w : Eucl2d, ρ w • ((B.translatePhaseForm (-w)) Ψ Φ) := by
    rw [hQ_eq, ← integral_neg_eq_self (fun w : Eucl2d ↦ ρ w • ((B.translatePhaseForm w) Ψ Φ))
      volume]
    exact integral_congr_ae
      (.of_forall fun w ↦ congrArg (· • ((B.translatePhaseForm (-w)) Ψ Φ)) (hρ_neg w))
  have hsub1 : Q Ψ Φ - B Ψ Φ = ∫ w : Eucl2d, ρ w • ((B.translatePhaseForm w - B) Ψ Φ) := by
    rw [hQ_eq, hB_eq, ← integral_sub htr_int (hρ_int.smul_const (B Ψ Φ))]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    change ρ w • ((B.translatePhaseForm w) Ψ Φ) - ρ w • B Ψ Φ =
      ρ w • ((B.translatePhaseForm w - B) Ψ Φ)
    rw [sub_apply, smul_sub]
  have hsub2 : Q Ψ Φ - B Ψ Φ = ∫ w : Eucl2d, ρ w • ((B.translatePhaseForm (-w) - B) Ψ Φ) := by
    have htr_neg_int :
        Integrable (fun w : Eucl2d ↦ ρ w • ((B.translatePhaseForm (-w)) Ψ Φ)) volume :=
      (htr_int.comp_neg).congr
        (.of_forall fun w ↦ congrArg (· • ((B.translatePhaseForm (-w)) Ψ Φ)) (hρ_neg w))
    rw [hQ_neg, hB_eq, ← integral_sub htr_neg_int (hρ_int.smul_const (B Ψ Φ))]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    change ρ w • ((B.translatePhaseForm (-w)) Ψ Φ) - ρ w • B Ψ Φ =
      ρ w • ((B.translatePhaseForm (-w) - B) Ψ Φ)
    rw [sub_apply, smul_sub]
  have havg : (B - Q) Ψ Φ =
      (-(2 : ℝ)⁻¹ : ℝ) •
        ∫ w : Eucl2d, ρ w •
          (((B.translatePhaseForm w - B) Ψ Φ) + ((B.translatePhaseForm (-w) - B) Ψ Φ)) := by
    have hsum := congrArg₂ (· + ·) hsub1 hsub2
    rw [← integral_add hdiff_int1 hdiff_int2] at hsum
    have hsum' : ((2 : ℝ) : ℂ) * (Q Ψ Φ - B Ψ Φ) =
        ∫ w : Eucl2d, ρ w •
          (((B.translatePhaseForm w - B) Ψ Φ) + ((B.translatePhaseForm (-w) - B) Ψ Φ)) := by
      calc ((2 : ℝ) : ℂ) * (Q Ψ Φ - B Ψ Φ)
          = (Q Ψ Φ - B Ψ Φ) + (Q Ψ Φ - B Ψ Φ) := by push_cast; ring
        _ = _ := hsum.trans (integral_congr_ae (.of_forall fun w ↦ (smul_add _ _ _).symm))
    rw [sub_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, ← hsum']
    push_cast; ring
  have hint_sum := (hdiff_int1.add hdiff_int2).congr
    (.of_forall fun w ↦ (smul_add (ρ w) _ _).symm)
  calc ‖(B - Q) Ψ Φ‖
      = ‖(-(2 : ℝ)⁻¹ : ℝ) • ∫ w : Eucl2d, ρ w •
          (((B.translatePhaseForm w - B) Ψ Φ) + ((B.translatePhaseForm (-w) - B) Ψ Φ))‖ :=
        congrArg norm havg
    _ = (2 : ℝ)⁻¹ * ‖∫ w : Eucl2d, ρ w •
          (((B.translatePhaseForm w - B) Ψ Φ) + ((B.translatePhaseForm (-w) - B) Ψ Φ))‖ := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 : ℝ)⁻¹ * ∫ w : Eucl2d,
          ‖ρ w • (((B.translatePhaseForm w - B) Ψ Φ) + ((B.translatePhaseForm (-w) - B) Ψ Φ))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * ∫ w : Eucl2d,
          (2 * (2 * d : ℝ) * c * nΨ * nΦ) * (ρ w * (‖w‖ * (1 + ‖w‖))) := by
        refine mul_le_mul_of_nonneg_left (integral_mono hint_sum.norm
          (hρ_mom_int.const_mul _) fun w ↦ ?_) (by positivity)
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn w)]
        exact (mul_le_mul_of_nonneg_left (hsym_diff w) (hρ_nn w)).trans_eq (by ring)
    _ = M_rem * nΨ * nΦ := by
        rw [integral_const_mul]; dsimp only [M_rem]; ring

/-- If `A : ContSesqForm ℝ^d ℂ (K →L[ℂ] K)` satisfies the linear first-derivative oscillation bound
in the `L²(ℝ^d; K)` form norm, then `A.extendVec` defines an operator on the Schwartz domain
`schwartzSubmodule d K`. -/
theorem hasSchwartzOperator_of_phaseCoordDeriv_osc
    {A : ContSesqForm Eucl ℂ (K →L[ℂ] K)} {c : ℝ} (hc : 0 < c)
    (hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖))) :
    A.extendVec.HasSchwartzOperator := by
  have hcont : Continuous A.husimiSymbol := (contDiff_husimiSymbol A).continuous
  obtain ⟨hb0, _⟩ := husimiSymbol_bounds A hc hosc
  have hrem_lt := lpNorm_sub_toeplitzSesqForm_lt_top A hc hosc hcont hb0
  let R := A.extendVec - toeplitzSesqForm A hcont hb0
  let B_rem := R.lpBoundedCLM hrem_lt
  rw [hasSchwartzOperator_def]
  intro Ψ
  refine ⟨‖PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ‖ +
      ‖B_rem (Ψ.toLp 2 (volume : Measure Eucl))‖, fun Φ ↦ ?_⟩
  have hdecomp : A.extendVec Ψ Φ =
      ⟪Φ.toLp 2 (volume : Measure Eucl),
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ +
      ⟪Φ.toLp 2 (volume : Measure Eucl),
        B_rem (Ψ.toLp 2 (volume : Measure Eucl))⟫_ℂ := by
    rw [R.inner_lpBoundedCLM hrem_lt Ψ Φ,
      show R = A.extendVec - toeplitzSesqForm A hcont hb0 from rfl,
      sub_apply, toeplitzSesqForm_apply]
    ring
  rw [hdecomp]
  calc ‖⟪Φ.toLp 2 volume, PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ +
          ⟪Φ.toLp 2 volume, B_rem (Ψ.toLp 2 volume)⟫_ℂ‖
      ≤ ‖⟪Φ.toLp 2 volume, PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ⟫_ℂ‖ +
          ‖⟪Φ.toLp 2 volume, B_rem (Ψ.toLp 2 volume)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖Φ.toLp 2 volume‖ * ‖PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ‖ +
          ‖Φ.toLp 2 volume‖ * ‖B_rem (Ψ.toLp 2 volume)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = (‖PhaseSpace.toeplitzOpLp A.husimiSymbol hcont hb0 Ψ‖ +
          ‖B_rem (Ψ.toLp 2 volume)‖) * ‖Φ.toLp 2 volume‖ := by ring

/-- **Essential self-adjointness criterion for operator-valued sesquilinear forms**: let
`A : ContSesqForm ℝ^d ℂ (K →L[ℂ] K)` be Hermitian and satisfy
`∀ j z, (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
ENNReal.ofReal (c * (1 + ‖z‖))` for some `c > 0`. Then the canonical Schwartz-domain operator
`A.extendVec.schwartzPMap` is essentially self-adjoint on `L²(ℝ^d; K)`. -/
theorem isEssentiallySelfAdjoint_schwartzPMap_of_osc
    {A : ContSesqForm Eucl ℂ (K →L[ℂ] K)} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖))) :
    (A.extendVec.schwartzPMap
      (hasSchwartzOperator_of_phaseCoordDeriv_osc hc hosc)).IsEssentiallySelfAdjoint := by
  have hcd1 : ContDiff ℝ 1 A.husimiSymbol := (contDiff_husimiSymbol A).of_le (by decide)
  obtain ⟨hb0, hb1⟩ := husimiSymbol_bounds A hc hosc
  have hsa : ∀ z : Eucl2d, IsSelfAdjoint (A.husimiSymbol z) :=
    fun z ↦ isSelfAdjoint_husimiSymbol hA z
  have hT_esa :
      (PhaseSpace.toeplitzPMap A.husimiSymbol hcd1.continuous hb0).IsEssentiallySelfAdjoint :=
    PhaseSpace.isEssentiallySelfAdjoint_toeplitzPMap A.husimiSymbol hsa hcd1 hb0 hb1
  have hrem_lt := lpNorm_sub_toeplitzSesqForm_lt_top A hc hosc hcd1.continuous hb0
  let Q := toeplitzSesqForm A hcd1.continuous hb0
  let R := A.extendVec - Q
  have hQ_herm : Q.IsHermitian := (isHermitian_iff Q).mpr fun Ψ Φ ↦ by
    rw [show Q = toeplitzSesqForm A hcd1.continuous hb0 from rfl, toeplitzSesqForm_apply,
      toeplitzSesqForm_apply, Complex.star_def, inner_conj_symm]
    have hfa := PhaseSpace.isFormalAdjoint_toeplitzPMap A.husimiSymbol hcd1.continuous hb0 hsa
      ⟨Ψ.toLp 2 volume, PhaseSpace.toLp_mem_toeplitzPMap_domain _ _ _ Ψ⟩
      ⟨Φ.toLp 2 volume, PhaseSpace.toLp_mem_toeplitzPMap_domain _ _ _ Φ⟩
    simpa only [PhaseSpace.toeplitzPMap_apply] using hfa
  have hR_herm : R.IsHermitian := (isHermitian_extendVec hA).sub hQ_herm
  let B_rem := R.lpBoundedCLM hrem_lt
  have hB_sa : IsSelfAdjoint B_rem := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    exact isSelfAdjoint_lpBoundedCLM hrem_lt hR_herm
  let T := PhaseSpace.toeplitzPMap A.husimiSymbol hcd1.continuous hb0 +
    B_rem.toLinearMap.toPMap ⊤
  have hT_dom : T.domain = SchwartzMap.schwartzSubmodule d K := by
    change (PhaseSpace.toeplitzPMap A.husimiSymbol hcd1.continuous hb0).domain ⊓ ⊤ = _
    rw [inf_top_eq, PhaseSpace.toeplitzPMap_domain]
  have hOp := hasSchwartzOperator_of_phaseCoordDeriv_osc hc hosc
  have hT_eq : T = A.extendVec.schwartzPMap hOp := by
    refine schwartzPMap_eq_of_inner A.extendVec hOp hT_dom fun Ψ Φ hΨ ↦ ?_
    have hΨ_toep : Ψ.toLp 2 (volume : Measure Eucl) ∈
        (PhaseSpace.toeplitzPMap A.husimiSymbol hcd1.continuous hb0).domain :=
      PhaseSpace.toLp_mem_toeplitzPMap_domain _ _ _ Ψ
    have hT_apply : T ⟨Ψ.toLp 2 volume, hΨ⟩ =
        PhaseSpace.toeplitzOpLp A.husimiSymbol hcd1.continuous hb0 Ψ +
          B_rem (Ψ.toLp 2 volume) := by
      change PhaseSpace.toeplitzPMap A.husimiSymbol hcd1.continuous hb0
          ⟨Ψ.toLp 2 volume, hΨ_toep⟩ + B_rem (Ψ.toLp 2 volume) = _
      rw [PhaseSpace.toeplitzPMap_apply]
    rw [hT_apply, inner_add_right, R.inner_lpBoundedCLM hrem_lt Ψ Φ,
      show R = A.extendVec - Q from rfl, sub_apply,
      show Q = toeplitzSesqForm A hcd1.continuous hb0 from rfl, toeplitzSesqForm_apply]
    ring
  rw [← hT_eq]
  exact hT_esa.add_bounded hB_sa

/-- Second-derivative form criterion: if `A` is Hermitian and all second coordinate phase-space
derivatives have finite `extendVec` `L²`-norm, then `A.extendVec` defines an essentially
self-adjoint operator on `schwartzSubmodule d K`. -/
theorem isEssentiallySelfAdjoint_schwartzPMap_of_secondDeriv
    {A : ContSesqForm Eucl ℂ (K →L[ℂ] K)} (hA : A.IsHermitian)
    (hA2 : ∀ i j : Fin (2 * d), ((A.phaseCoordDeriv i).phaseCoordDeriv j).extendVec.lpNorm < ⊤) :
    ∃ hOp : A.extendVec.HasSchwartzOperator,
      (A.extendVec.schwartzPMap hOp).IsEssentiallySelfAdjoint := by
  have hB2 : ∀ i j : Fin (2 * d),
      ((A.extendVec.phaseCoordDeriv i).phaseCoordDeriv j).lpNorm < ⊤ := fun i j ↦ by
    rw [← extendVec_phaseCoordDeriv, ← extendVec_phaseCoordDeriv]
    exact hA2 i j
  obtain ⟨c, hc, hosc_B⟩ := lpNorm_translatePhaseForm_sub_le_of_secondDeriv A.extendVec hB2
  have hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖)) := fun j z ↦ by
    rw [map_sub, extendVec_phaseCoordDeriv, extendVec_translatePhaseForm,
      extendVec_phaseCoordDeriv]
    exact hosc_B j z
  exact ⟨hasSchwartzOperator_of_phaseCoordDeriv_osc hc hosc,
    isEssentiallySelfAdjoint_schwartzPMap_of_osc hA hc hosc⟩

/-- Finite-dimensional specialization: when `K` is finite-dimensional over `ℂ`, the scalar-pair
`lpNorm` oscillation bound suffices for essential self-adjointness on `L²(ℝ^d; K)`. -/
theorem isEssentiallySelfAdjoint_schwartzPMap_of_osc_finiteDimensional [FiniteDimensional ℂ K]
    {A : ContSesqForm Eucl ℂ (K →L[ℂ] K)} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖))) :
    ∃ hOp : A.extendVec.HasSchwartzOperator,
      (A.extendVec.schwartzPMap hOp).IsEssentiallySelfAdjoint := by
  let c' : ℝ := ((Module.finrank ℂ K : ℝ) + 1) * c
  have hc' : 0 < c' := mul_pos (by positivity) hc
  have hosc' : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c' * (1 + ‖z‖)) := fun j z ↦ by
    calc (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm
        ≤ (Module.finrank ℂ K : ℝ≥0∞) *
            (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).lpNorm :=
          lpNorm_extendVec_le_of_finiteDimensional _
      _ ≤ (Module.finrank ℂ K : ℝ≥0∞) * ENNReal.ofReal (c * (1 + ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hosc j z) (by positivity)
      _ = ENNReal.ofReal ((Module.finrank ℂ K : ℝ) * (c * (1 + ‖z‖))) := by
          rw [← ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg (Module.finrank ℂ K))]
      _ ≤ ENNReal.ofReal (c' * (1 + ‖z‖)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [c']
          nlinarith [hc.le, norm_nonneg z]
  exact ⟨hasSchwartzOperator_of_phaseCoordDeriv_osc hc' hosc',
    isEssentiallySelfAdjoint_schwartzPMap_of_osc hA hc' hosc'⟩

end OscillationESA

end PhaseSpace.ContSesqForm

/-! ### 2. Essential self-adjointness of Weyl pseudodifferential operators -/

namespace TemperedDistribution

section WeylESA

open PhaseSpace SchwartzMap

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

/-- **Oscillation criterion for Weyl pseudodifferential operators**: if `f ∈ 𝓢'(ℝ^{2d}; B(K))`
is Hermitian (`(weylForm f).IsHermitian`) and its first-order distributional coordinate derivatives
satisfy
`(weylForm (∂_{e_j} f - compSubConstCLM (-z) (∂_{e_j} f))).extendVec.lpNorm ≤ c * (1 + ‖z‖)`,
then `weylForm f` defines an essentially self-adjoint operator on `L²(ℝ^d; K)` with domain
`schwartzSubmodule d K`. -/
theorem isEssentiallySelfAdjoint_weylForm_of_osc
    {f : 𝓢'(Eucl2d, K →L[ℂ] K)} (hf_herm : (weylForm f).IsHermitian) {c : ℝ} (hc : 0 < c)
    (hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (weylForm (∂_{EuclideanSpace.single j (1 : ℝ)} f -
        compSubConstCLM (-z) (∂_{EuclideanSpace.single j (1 : ℝ)} f))).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖))) :
    ∃ hOp : (weylForm f).extendVec.HasSchwartzOperator,
      ((weylForm f).extendVec.schwartzPMap hOp).IsEssentiallySelfAdjoint := by
  have hosc_form : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      ((weylForm f).phaseCoordDeriv j -
        ((weylForm f).phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖)) := fun j z ↦ by
    rw [phaseCoordDeriv_weylForm, translatePhaseForm_weylForm, ← weylForm_sub]
    exact hosc j z
  exact ⟨ContSesqForm.hasSchwartzOperator_of_phaseCoordDeriv_osc hc hosc_form,
    ContSesqForm.isEssentiallySelfAdjoint_schwartzPMap_of_osc hf_herm hc hosc_form⟩

/-- **Second-derivative `L²`-bound criterion for Weyl pseudodifferential operators**: if
`f ∈ 𝓢'(ℝ^{2d}; B(K))` is Hermitian and all second-order distributional coordinate derivatives
have finite `L²(ℝ^d; K)` Weyl form norm, then `weylForm f` defines an essentially self-adjoint
operator on `L²(ℝ^d; K)` with domain `schwartzSubmodule d K`. -/
theorem isEssentiallySelfAdjoint_weylForm_of_secondDeriv
    {f : 𝓢'(Eucl2d, K →L[ℂ] K)} (hf_herm : (weylForm f).IsHermitian)
    (hf2 : ∀ i j : Fin (2 * d),
      (weylForm (∂_{EuclideanSpace.single i (1 : ℝ)}
        (∂_{EuclideanSpace.single j (1 : ℝ)} f))).extendVec.lpNorm < ⊤) :
    ∃ hOp : (weylForm f).extendVec.HasSchwartzOperator,
      ((weylForm f).extendVec.schwartzPMap hOp).IsEssentiallySelfAdjoint := by
  refine ContSesqForm.isEssentiallySelfAdjoint_schwartzPMap_of_secondDeriv hf_herm fun i j ↦ ?_
  rw [phaseCoordDeriv_weylForm, phaseCoordDeriv_weylForm]
  exact hf2 j i

/-- **Modulation-space essential self-adjointness theorem**: if `f ∈ 𝓢'(ℝ^{2d}; B(K))` is
Hermitian and every second-order distributional coordinate derivative `∂_{e_i} ∂_{e_j} f` belongs
to Sjöstrand's modulation space `M_{∞,1}(ℝ^{2d}; B(K))` (for any nonzero window `Φ₀`), then
`weylForm f` defines an essentially self-adjoint operator on `L²(ℝ^d; K)` with domain
`schwartzSubmodule d K`. -/
theorem isEssentiallySelfAdjoint_weylForm_of_inModulationSpaceInfOne
    {Φ₀ : 𝓢(Eucl2d, ℂ)} (hΦ₀ : Φ₀ ≠ 0)
    {f : 𝓢'(Eucl2d, K →L[ℂ] K)} (hf_herm : (weylForm f).IsHermitian)
    (hf_mod : ∀ i j : Fin (2 * d),
      InModulationSpaceInfOne Φ₀
        (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f))) :
    ∃ hOp : (weylForm f).extendVec.HasSchwartzOperator,
      ((weylForm f).extendVec.schwartzPMap hOp).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_weylForm_of_secondDeriv hf_herm fun i j ↦
    lpNorm_extendVec_weylForm_lt_top hΦ₀ (hf_mod i j)

/-- **Smooth second-derivative criterion for Weyl pseudodifferential operators**: if
`g : ℝ^{2d} → B(K)` is of class `C^{2d+3}`, pointwise self-adjoint, and has uniformly bounded
derivatives of orders `2` through `2d + 3`, then its Weyl quantization defines an essentially
self-adjoint operator on `L²(ℝ^d; K)` with domain `schwartzSubmodule d K`. -/
theorem isEssentiallySelfAdjoint_weylForm_of_contDiff_bounded
    {g : Eucl2d → (K →L[ℂ] K)} (hg_cd : ContDiff ℝ (2 * d + 3) g)
    (hg_sa : ∀ z : Eucl2d, IsSelfAdjoint (g z))
    (hg_bd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * d + 3 →
      ∃ B : ℝ, ∀ z : Eucl2d, ‖iteratedFDeriv ℝ k g z‖ ≤ B) :
    ∃ (hg_poly : HasPolyBound g)
      (hOp : (weylForm (ofPolyBound g hg_cd.continuous hg_poly)).extendVec.HasSchwartzOperator),
      ((weylForm (ofPolyBound g hg_cd.continuous hg_poly)).extendVec.schwartzPMap
        hOp).IsEssentiallySelfAdjoint := by
  obtain ⟨B₂, hB₂⟩ := hg_bd 2 le_rfl (by omega)
  have hg_cd2 : ContDiff ℝ 2 g := hg_cd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * d + 3))
  have hg_poly : HasPolyBound g := HasPolyBound.of_contDiff_two_bound hg_cd2 hB₂
  let f := ofPolyBound g hg_cd.continuous hg_poly
  have hf_herm : (weylForm f).IsHermitian :=
    weylForm_ofPolyBound_isHermitian hg_cd.continuous hg_poly hg_sa
  let Φ₀ : 𝓢(Eucl2d, ℂ) := wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0)
  have hΦ₀ : Φ₀ ≠ 0 := wignerSchwartz_hermitePiSchwartz_zero_ne_zero
  refine ⟨hg_poly, isEssentiallySelfAdjoint_weylForm_of_inModulationSpaceInfOne hΦ₀ hf_herm
    fun i j ↦ ?_⟩
  let ei : Eucl2d := EuclideanSpace.single i (1 : ℝ)
  let ej : Eucl2d := EuclideanSpace.single j (1 : ℝ)
  let g₁ : Eucl2d → (K →L[ℂ] K) := fun z ↦ fderiv ℝ g z ej
  let g₂ : Eucl2d → (K →L[ℂ] K) := fun z ↦ fderiv ℝ g₁ z ei
  have hg₁_cd : ContDiff ℝ (2 * d + 2) g₁ := by
    have h1 : ContDiff ℝ (2 * d + 2) (fderiv ℝ g) :=
      hg_cd.fderiv_right (m := (2 * d + 2 : ℕ)) (by norm_cast)
    exact h1.clm_apply contDiff_const
  have hg₂_cd : ContDiff ℝ (2 * d + 1) g₂ := by
    have h2 : ContDiff ℝ (2 * d + 1) (fderiv ℝ g₁) :=
      hg₁_cd.fderiv_right (m := (2 * d + 1 : ℕ)) (by norm_cast)
    exact h2.clm_apply contDiff_const
  have hg₁_bd1 (z : Eucl2d) : ‖fderiv ℝ g₁ z‖ ≤ B₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hB₂ z)) fun v ↦ ?_
    have heval : fderiv ℝ g₁ z v = fderiv ℝ (fderiv ℝ g) z v ej := by
      let ev : (Eucl2d →L[ℝ] (K →L[ℂ] K)) →L[ℝ] (K →L[ℂ] K) := ContinuousLinearMap.apply ℝ _ ej
      have hcomp : g₁ = ev ∘ fderiv ℝ g := rfl
      rw [hcomp, (ev.hasFDerivAt.comp z
        ((hg_cd.fderiv_right (m := (1 : ℕ)) (by exact_mod_cast (by omega : 2 ≤ 2 * d + 3))
          ).differentiable one_ne_zero z).hasFDerivAt).fderiv]
      rfl
    rw [heval]
    have hfg2 : ‖fderiv ℝ (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ 2 g z‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    calc ‖fderiv ℝ (fderiv ℝ g) z v ej‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) z v‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖) * 1 := by
          have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
          rw [hej]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ ≤ B₂ * ‖v‖ := by
          rw [mul_one, hfg2]
          exact mul_le_mul_of_nonneg_right (hB₂ z) (norm_nonneg v)
  have hg₁_poly : HasPolyBound g₁ :=
    HasPolyBound.of_fderiv_bound (hg₁_cd.differentiable (by simp)) hg₁_bd1
  have hg₂_bd (k : ℕ) (hk : k ≤ 2 * d + 1) :
      ∃ B : ℝ, ∀ z : Eucl2d, ‖iteratedFDeriv ℝ k g₂ z‖ ≤ B := by
    obtain ⟨B, hB⟩ := hg_bd (k + 2) (by omega) (by omega)
    refine ⟨B, fun z ↦ ?_⟩
    let ev_j : (Eucl2d →L[ℝ] (K →L[ℂ] K)) →L[ℝ] (K →L[ℂ] K) := ContinuousLinearMap.apply ℝ _ ej
    let ev_i : (Eucl2d →L[ℝ] (K →L[ℂ] K)) →L[ℝ] (K →L[ℂ] K) := ContinuousLinearMap.apply ℝ _ ei
    have h1 : iteratedFDeriv ℝ k g₂ z =
        ev_i.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g₁) z) :=
      ev_i.iteratedFDeriv_comp_left
        ((hg₁_cd.fderiv_right (m := (2 * d + 1 : ℕ)) (by norm_cast)).contDiffAt)
        (by exact_mod_cast hk)
    have h2 : ‖iteratedFDeriv ℝ k (fderiv ℝ g₁) z‖ = ‖iteratedFDeriv ℝ (k + 1) g₁ z‖ :=
      norm_iteratedFDeriv_fderiv
    have h3 : iteratedFDeriv ℝ (k + 1) g₁ z =
        ev_j.compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 1) (fderiv ℝ g) z) :=
      ev_j.iteratedFDeriv_comp_left
        ((hg_cd.fderiv_right (m := (2 * d + 2 : ℕ)) (by norm_cast)).contDiffAt)
        (by exact_mod_cast Nat.add_le_add_right hk 1)
    have h4 : ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ (k + 2) g z‖ :=
      norm_iteratedFDeriv_fderiv
    have hevi : ‖ev_i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      rw [one_mul]; exact (L.le_opNorm ei).trans_eq (by simp [ei, PiLp.norm_single])
    have hevj : ‖ev_j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      rw [one_mul]; exact (L.le_opNorm ej).trans_eq (by simp [ej, PiLp.norm_single])
    calc ‖iteratedFDeriv ℝ k g₂ z‖
        ≤ ‖ev_i‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g₁) z‖ := by
          rw [h1]; exact ev_i.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) g₁ z‖ := by
          rw [h2]; exact mul_le_mul_of_nonneg_right hevi (norm_nonneg _)
      _ ≤ ‖ev_j‖ * ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ g) z‖ := by
          rw [one_mul, h3]; exact ev_j.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 2) g z‖ := by
          rw [h4]; exact mul_le_mul_of_nonneg_right hevj (norm_nonneg _)
      _ ≤ B := by rw [one_mul]; exact hB z
  obtain ⟨B₀, hB₀⟩ := hg₂_bd 0 (Nat.zero_le _)
  have hg₂_poly : HasPolyBound g₂ := HasPolyBound.of_bound (C := B₀) fun z ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hB₀ z
  have hderiv1 : ∂_{ej} f = ofPolyBound g₁ hg₁_cd.continuous hg₁_poly :=
    lineDerivOp_ofPolyBound (hg_cd.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * d + 3)))
      hg_poly ej hg₁_poly
  have hderiv2 : ∂_{ei} (∂_{ej} f) = ofPolyBound g₂ hg₂_cd.continuous hg₂_poly := by
    rw [hderiv1]
    exact lineDerivOp_ofPolyBound (hg₁_cd.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * d + 2)))
      hg₁_poly ei hg₂_poly
  rw [hderiv2]
  exact inModulationSpaceInfOne_of_contDiff_bounded Φ₀ hg₂_cd hg₂_bd

/-- Non-vacuity witness on `ℓ²(ℕ)`: the quadratic operator symbol `z ↦ ‖z‖² • id_{ℓ²(ℕ)}`
satisfies `isEssentiallySelfAdjoint_weylForm_of_contDiff_bounded` for every dimension `d`. -/
theorem exists_weylForm_esa_l2_witness :
    let K := lp (fun _ : ℕ ↦ ℂ) 2
    let g : Eucl2d → (K →L[ℂ] K) := fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K
    ∃ (hg_cont : Continuous g) (hg_poly : HasPolyBound g)
      (hOp : (weylForm (ofPolyBound g hg_cont hg_poly)).extendVec.HasSchwartzOperator),
      ((weylForm (ofPolyBound g hg_cont hg_poly)).extendVec.schwartzPMap
        hOp).IsEssentiallySelfAdjoint := by
  intro K g
  let L_id : ℝ →L[ℝ] (K →L[ℂ] K) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℂ K)
  let q : Eucl2d → ℝ := fun z ↦ ‖z‖ ^ 2
  have hg_comp : g = L_id ∘ q := funext fun z ↦ by
    ext u; simp [g, L_id, q, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hq_cd : ContDiff ℝ (2 * d + 3) q := contDiff_norm_sq ℝ
  have hg_cd : ContDiff ℝ (2 * d + 3) g := hg_comp ▸ L_id.contDiff.comp hq_cd
  have hg_sa : ∀ z : Eucl2d, IsSelfAdjoint (g z) := fun z ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ by
      simp [g, inner_smul_left, inner_smul_right]
  have hq_eq : q = fun z : Eucl2d ↦ (innerSL ℝ) (id z) (id z) := by funext z; simp [q]
  have hq_fd1 (z : Eucl2d) : fderiv ℝ q z = (2 : ℝ) • (innerSL ℝ) z := by
    rw [hq_eq, ((innerSL ℝ).hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)).fderiv]
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply ℝ, id_eq]
    rw [real_inner_comm v z]; ring
  have hq_fd2 (z : Eucl2d) : fderiv ℝ (fderiv ℝ q) z = (2 : ℝ) • innerSL ℝ := by
    rw [funext hq_fd1]
    exact (((2 : ℝ) • innerSL ℝ).hasFDerivAt).fderiv
  have hifd0 : ∀ (n : ℕ) {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (u : Eucl2d),
      ‖iteratedFDeriv ℝ n (0 : Eucl2d → F') u‖ = 0 := by
    intro n; induction n with
    | zero => intro _ _ _ u; simp
    | succ n ih =>
      intro F' _ _ u
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (0 : Eucl2d → F') = 0 from
        funext fun _ ↦ fderiv_const_apply 0]
      exact ih u
  have hq_bd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * d + 3 →
      ∃ B : ℝ, ∀ z : Eucl2d, ‖iteratedFDeriv ℝ k q z‖ ≤ B := fun k hk2 _ ↦ by
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · refine ⟨‖(2 : ℝ) • (innerSL ℝ : Eucl2d →L[ℝ] Eucl2d →L[ℝ] ℝ)‖, fun z ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hq_fd2 z]
    · refine ⟨0, fun z ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have hzero : fderiv ℝ (fderiv ℝ (fderiv ℝ q)) = 0 := by
        funext u; rw [funext hq_fd2, fderiv_const_apply]; rfl
      rw [← norm_iteratedFDeriv_fderiv (n := m + 2), ← norm_iteratedFDeriv_fderiv (n := m + 1),
        ← norm_iteratedFDeriv_fderiv (n := m), hzero, hifd0 m z]
  have hg_bd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * d + 3 →
      ∃ B : ℝ, ∀ z : Eucl2d, ‖iteratedFDeriv ℝ k g z‖ ≤ B := fun k hk2 hk_hi ↦ by
    obtain ⟨B, hB⟩ := hq_bd k hk2 hk_hi
    refine ⟨‖L_id‖ * B, fun z ↦ ?_⟩
    rw [hg_comp, L_id.iteratedFDeriv_comp_left
      (hq_cd.of_le (by exact_mod_cast hk_hi)).contDiffAt le_rfl]
    exact (L_id.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg L_id))
  obtain ⟨hg_poly, hOp, hesa⟩ :=
    isEssentiallySelfAdjoint_weylForm_of_contDiff_bounded hg_cd hg_sa hg_bd
  exact ⟨hg_cd.continuous, hg_poly, hOp, hesa⟩

end WeylESA

end TemperedDistribution
