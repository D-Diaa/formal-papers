/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.CoherentTransform
public import PaperLib.Analysis.WeylPhaseSpace.ModulationInversion

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Coherent-State Form Integral and Operator-Valued Calderón–Vaillancourt Theorem

This module establishes the coherent-state double phase-space integral representation for
continuous sesquilinear forms and proves the operator-valued Calderón–Vaillancourt theorem for
Weyl pseudodifferential operators with symbols in the Sjöstrand modulation space
`M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)`:

1. **Coherent-state reconstruction**: `SchwartzMap.coherent_reconstruction_clm` and
   `PhaseSpace.ContSesqForm.extendVec_apply_coherent_integral`, expressing any continuous linear
   functional on `𝓢(ℝ^d, ℂ)` and the vector extension `A.extendVec` of any operator-valued
   continuous sesquilinear form as phase-space integrals over coherent states.
2. **Operator-valued `M_{∞,1}` Calderón–Vaillancourt bound**:
   `TemperedDistribution.exists_lpNorm_extendVec_weylForm_le_modulationInfOneNorm` and
   `TemperedDistribution.lpNorm_extendVec_weylForm_lt_top`, proving that every symbol
   `g ∈ M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)` defines an `L²(ℝ^d; K)`-bounded Weyl form with operator norm
   controlled by `modulationInfOneNorm Φ₀ g`, without finite-dimensionality or separability
   restrictions on `K`.
3. **Smooth bounded-derivative Calderón–Vaillancourt corollary**:
   `TemperedDistribution.lpNorm_extendVec_weylForm_lt_top_of_contDiff_bounded`, specializing to
   `C^{2d+1}_b(ℝ^{2d}, K →L[ℂ] K)`, plus an infinite-dimensional non-vacuity witness on `ℓ²(ℕ)`.

## Main declarations

- `SchwartzMap.coherent_reconstruction_clm`
- `PhaseSpace.ContSesqForm.extendVec_apply_coherent_integral`
- `TemperedDistribution.exists_lpNorm_extendVec_weylForm_le_modulationInfOneNorm`,
  `TemperedDistribution.lpNorm_extendVec_weylForm_lt_top`,
  `TemperedDistribution.lpNorm_weylForm_lt_top_of_inModulationSpaceInfOne`,
  `TemperedDistribution.lpNorm_extendVec_weylForm_lt_top_of_contDiff_bounded`,
  `TemperedDistribution.lpNorm_extendVec_weylForm_gaussian_l2_witness`
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Module Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
  LineDeriv NNReal RealInnerProductSpace SchwartzMap

/-! ### 1. Coherent-state reconstruction of CLMs and vector-extended sesquilinear forms -/

namespace SchwartzMap

section CoherentReconstruction

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private lemma coherentState_eq_smul_stftWindow (z : Eucl2d) :
    coherentState d (phaseCoordCLE d z) =
      Complex.exp (-(Complex.I / 2) *
        ((⟪(phaseCoordCLE d z).1, (phaseCoordCLE d z).2⟫_ℝ : ℝ) : ℂ)) •
        stftWindow (gaussianGroundState d) (-(phaseCoordCLE d z).1)
          ((2 * π)⁻¹ • (phaseCoordCLE d z).2) := by
  set x := (phaseCoordCLE d z).1
  set ξ := (phaseCoordCLE d z).2
  have hstft := stftWindow_eq_weylOpCLE (gaussianGroundState d) (-x) ((2 * π)⁻¹ • ξ)
  rw [neg_neg, smul_inv_smul₀ two_pi_pos.ne' ξ, conjCLE_gaussianGroundState] at hstft
  have hpair : (x, ξ) = phaseCoordCLE d z := Prod.mk.eta
  rw [hstft, smul_smul, ← Complex.exp_add, hpair]
  have h0 : -(Complex.I / 2) * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) +
      (-π * Complex.I * (⟪(2 * π)⁻¹ • ξ, -x⟫_ℝ : ℂ)) = 0 := by
    have h2pi : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
    simp only [real_inner_smul_left, inner_neg_right, real_inner_comm ξ x]
    push_cast; field_simp [h2pi]; ring
  rw [h0, Complex.exp_zero, one_smul]; rfl

private lemma norm_iteratedFDeriv_stftMod_le_cv (ζ : Eucl) (r : ℕ) (w : Eucl) :
    ‖iteratedFDeriv ℝ r
      (fun u : Eucl ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))) w‖ ≤
      (2 * π) ^ r * (1 + ‖ζ‖) ^ r := by
  let ℓ : Eucl →L[ℝ] ℂ := (-2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
  have hexp : ‖Complex.exp (ℓ w)‖ = 1 := by
    rw [show ℓ w = (((-2 * π * ⟪ζ, w⟫_ℝ : ℝ) : ℂ) * Complex.I) by
      simp [ℓ, smul_eq_mul]; ring, Complex.norm_exp_ofReal_mul_I]
  have hℓ : ‖ℓ‖ ≤ 2 * π * (1 + ‖ζ‖) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      calc ‖ℓ u‖ = (2 * π) * |⟪ζ, u⟫_ℝ| := by simp [ℓ, smul_eq_mul, Real.norm_of_nonneg pi_pos.le]
        _ ≤ (2 * π) * (‖ζ‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ζ u) (by positivity)
        _ ≤ (2 * π * (1 + ‖ζ‖)) * ‖u‖ := by nlinarith [norm_nonneg u, two_pi_pos]
  rw [show (fun u : Eucl ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))) =
    fun u ↦ Complex.exp (ℓ u) by funext u; simp [ℓ, smul_eq_mul]]
  exact (ℓ.norm_iteratedFDeriv_cexp_comp_le r w).trans <| by
    rw [hexp, one_mul, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hℓ r

private lemma exists_bound_seminorm_coherentState (k m : ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ z : Eucl2d,
      SchwartzMap.seminorm ℂ k m (coherentState d (phaseCoordCLE d z)) ≤
        C * (1 + ‖z‖) ^ M := by
  let Φ := gaussianGroundState d
  let S : ℕ → ℝ := fun r ↦ ((Finset.Iic (k, r)).sup (schwartzSeminormFamily ℂ Eucl ℂ)) Φ
  let C : ℝ :=
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((2 * π) ^ i * (2 ^ k * S (m - i)))
  have hS_nn (r : ℕ) : 0 ≤ S r := apply_nonneg _ _
  refine ⟨C, k + m, Finset.sum_nonneg fun _ _ ↦ by positivity, fun z ↦ ?_⟩
  set x := -(phaseCoordCLE d z).1
  set ζ := (2 * π)⁻¹ • (phaseCoordCLE d z).2
  have hphase_norm : ‖Complex.exp (-(Complex.I / 2) *
      ((⟪(phaseCoordCLE d z).1, (phaseCoordCLE d z).2⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
    rw [show -(Complex.I / 2) * ((⟪(phaseCoordCLE d z).1, (phaseCoordCLE d z).2⟫_ℝ : ℝ) : ℂ) =
      (((-(2 : ℝ)⁻¹ * ⟪(phaseCoordCLE d z).1, (phaseCoordCLE d z).2⟫_ℝ : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [coherentState_eq_smul_stftWindow z, map_smul_eq_mul, hphase_norm, one_mul]
  refine (stftWindow Φ x ζ).seminorm_le_bound ℂ k m (by positivity) fun w ↦ ?_
  let E : Eucl → ℂ := fun u ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))
  let F : Eucl → ℂ := fun u ↦ Φ (u - x)
  have hE_cd : ContDiff ℝ ∞ E := by
    let ℓ : Eucl →L[ℝ] ℂ := (-2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
    rw [show E = Complex.exp ∘ ℓ by funext u; simp [E, ℓ, smul_eq_mul]]
    exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp ℓ.contDiff
  have hF_cd : ContDiff ℝ ∞ F := (Φ.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hmul : ‖iteratedFDeriv ℝ m (fun u ↦ E u * F u) w‖ ≤ ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i E w‖ * ‖iteratedFDeriv ℝ (m - i) F w‖) := by
    simpa only [mul_assoc] using
      norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hE_cd hF_cd w (mod_cast le_top)
  have hw_le : ‖w‖ ^ k ≤ (1 + ‖w - x‖) ^ k * (1 + ‖x‖) ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) ((sub_add_cancel w x ▸ norm_add_le (w - x) x).trans
      (by nlinarith [norm_nonneg (w - x), norm_nonneg x])) k).trans_eq (mul_pow _ _ _)
  have hF_bd (r : ℕ) : (1 + ‖w - x‖) ^ k * ‖iteratedFDeriv ℝ r F w‖ ≤ 2 ^ k * S r := by
    rw [iteratedFDeriv_comp_sub r x w]
    exact Φ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, r)) le_rfl le_rfl (w - x)
  have hwin : ⇑(stftWindow Φ x ζ) = fun u ↦ E u * F u := by
    funext u; rw [stftWindow_apply, ← conjCLE_apply, conjCLE_gaussianGroundState]
  rw [hwin]
  let R : ℝ := 1 + ‖z‖
  have hx_le : ‖x‖ ≤ ‖z‖ := by
    dsimp only [x]; rw [norm_neg]
    exact le_of_sq_le_sq
      (by rw [norm_sq_phaseCoordCLE]; linarith [sq_nonneg ‖(phaseCoordCLE d z).2‖])
      (norm_nonneg z)
  have hζ_le : ‖ζ‖ ≤ ‖z‖ := by
    dsimp only [ζ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 two_pi_pos.le)]
    have hinv1 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have h2 : ‖(phaseCoordCLE d z).2‖ ≤ ‖z‖ :=
      le_of_sq_le_sq
        (by rw [norm_sq_phaseCoordCLE]; linarith [sq_nonneg ‖(phaseCoordCLE d z).1‖])
        (norm_nonneg z)
    nlinarith [norm_nonneg (phaseCoordCLE d z).2]
  calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ m (fun u ↦ E u * F u) w‖
      ≤ ((1 + ‖w - x‖) ^ k * (1 + ‖x‖) ^ k) * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i E w‖ * ‖iteratedFDeriv ℝ (m - i) F w‖) :=
        mul_le_mul hw_le hmul (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((‖iteratedFDeriv ℝ i E w‖ *
          (1 + ‖x‖) ^ k) * ((1 + ‖w - x‖) ^ k * ‖iteratedFDeriv ℝ (m - i) F w‖)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * ((2 * π) ^ i * (2 ^ k * S (m - i)))) * R ^ (k + m) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hE_i : ‖iteratedFDeriv ℝ i E w‖ ≤ (2 * π) ^ i * R ^ i :=
          (norm_iteratedFDeriv_stftMod_le_cv ζ i w).trans <| mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (add_le_add_right hζ_le 1) i) (by positivity)
        have hxk : (1 + ‖x‖) ^ k ≤ R ^ k :=
          pow_le_pow_left₀ (by positivity) (add_le_add_right hx_le 1) k
        have hpow : R ^ i * R ^ k ≤ R ^ (k + m) := (pow_add R i k).symm.trans_le
          (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
            (by have := Finset.mem_range.1 hi; omega))
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hE_i hxk (by positivity)
          (by positivity)) (hF_bd (m - i)) (by positivity) (by positivity))
          (Nat.cast_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq' (by ring))
    _ = C * R ^ (k + m) := by rw [← Finset.sum_mul]

private lemma integrable_one_add_norm_pow_mul_schwartz {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] (G : 𝓢(Eucl2d, K)) (M : ℕ) :
    Integrable (fun z : Eucl2d ↦ (1 + ‖z‖) ^ M * ‖G z‖) volume := by
  let P : ℕ := 2 * d + 1
  let wt : Eucl2d → ℝ := fun z ↦ (1 + ‖z‖) ^ (-(P : ℝ))
  have hdim : (finrank ℝ Eucl2d : ℝ) < (P : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self (2 * d)
  have hwt_int : Integrable wt volume := integrable_one_add_norm hdim
  let S := (Finset.Iic (M + P, 0)).sup (schwartzSeminormFamily ℂ Eucl2d K) G
  refine (hwt_int.const_mul (2 ^ (M + P) * S)).mono'
    (((continuous_const.add continuous_norm).pow M).mul G.continuous.norm).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsup := G.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M + P, 0)) le_rfl le_rfl z
  rw [norm_iteratedFDeriv_zero] at hsup
  have hpow : (1 + ‖z‖) ^ M = wt z * (1 + ‖z‖) ^ (M + P) := by
    dsimp only [wt, P]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]; field_simp; ring
  rw [hpow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)

private lemma hermiteCoeffCLM_eq_inner_toLp (α : Fin d → ℕ) (ψ : 𝓢(Eucl, ℂ)) :
    hermiteCoeffCLM d α ψ =
      ⟪(hermitePiSchwartz d α).toLp 2 (volume : Measure Eucl),
        ψ.toLp 2 (volume : Measure Eucl)⟫_ℂ := by
  rw [hermiteCoeffCLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hermitePiSchwartz d α).coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2
  rw [h1, h2, RCLike.inner_apply', ← Complex.star_def, ← conjCLE_apply, conjCLE_hermitePiSchwartz]

/-- **Coherent-state reconstruction for continuous linear maps**: for any continuous `ℂ`-linear
map `L : 𝓢(ℝ^d, ℂ) →L[ℂ] X` into a complex Banach space `X` and `φ : 𝓢(ℝ^d, ℂ)`,
`L φ = (2π)^{-d} ∫ z, V_Ω φ(z) • L (Ω_z) dz`. -/
theorem coherent_reconstruction_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (L : 𝓢(Eucl, ℂ) →L[ℂ] X) (φ : 𝓢(Eucl, ℂ)) :
    L φ = ((2 * π) ^ d : ℂ)⁻¹ • ∫ z : Eucl2d,
      (coherentTransform d ℂ φ z) • L (coherentState d (phaseCoordCLE d z)) := by
  let g : Eucl2d → 𝓢(Eucl, ℂ) := fun z ↦
    (((2 * π) ^ d : ℂ)⁻¹ * coherentTransform d ℂ φ z) • coherentState d (phaseCoordCLE d z)
  have hg_cont : Continuous g := by
    have hcoh : Continuous fun z : Eucl2d ↦ coherentState d (phaseCoordCLE d z) :=
      (continuous_weylOpCLE_apply (gaussianGroundState d)).comp (phaseCoordCLE d).continuous
    exact (continuous_const.mul (coherentTransform d ℂ φ).continuous).smul hcoh
  have hsem (k m : ℕ) :
      Integrable (fun z : Eucl2d ↦ SchwartzMap.seminorm ℂ k m (g z)) volume := by
    obtain ⟨C, M, _, hbd⟩ := exists_bound_seminorm_coherentState (d := d) k m
    have hint := integrable_one_add_norm_pow_mul_schwartz (coherentTransform d ℂ φ) M
    refine (hint.const_mul (‖((2 * π) ^ d : ℂ)⁻¹‖ * C)).mono'
      (((schwartz_withSeminorms ℂ Eucl ℂ).continuous_seminorm (k, m)).comp
        hg_cont).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _)]
    dsimp only [g]
    rw [map_smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbd z) (by positivity)).trans_eq (by ring)
  have hcoeff (α : Fin d → ℕ) :
      ∫ z : Eucl2d, hermiteCoeffCLM d α (g z) = hermiteCoeffCLM d α φ := by
    have hpt (z : Eucl2d) : hermiteCoeffCLM d α (g z) =
        ((2 * π) ^ d : ℂ)⁻¹ *
          ⟪coherentTransform d ℂ (hermitePiSchwartz d α) z,
            coherentTransform d ℂ φ z⟫_ℂ := by
      dsimp only [g]
      rw [map_smul, smul_eq_mul, mul_assoc]
      congr 1
      have hV : coherentTransform d ℂ (hermitePiSchwartz d α) z =
          ⟪(coherentState d (phaseCoordCLE d z)).toLp 2 (volume : Measure Eucl),
            (hermitePiSchwartz d α).toLp 2 (volume : Measure Eucl)⟫_ℂ := by
        rw [coherentTransform_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(coherentState d (phaseCoordCLE d z)).coeFn_toLp 2 volume,
          (hermitePiSchwartz d α).coeFn_toLp 2 volume] with y h1 h2
        rw [h1, h2, RCLike.inner_apply', Complex.star_def, smul_eq_mul]
      rw [RCLike.inner_apply', hV, ← inner_conj_symm, starRingEnd_self_apply,
        hermiteCoeffCLM_eq_inner_toLp, mul_comm]
    simp_rw [hpt, integral_const_mul, integral_inner_coherentTransform,
      hermiteCoeffCLM_eq_inner_toLp]
  have hid := integral_clm_eq_of_seminorm_integrable L g φ hsem
    (L.continuous.comp hg_cont).aestronglyMeasurable
    (fun α ↦ ((hermiteCoeffCLM d α).continuous.comp hg_cont).aestronglyMeasurable) hcoeff
  rw [← hid, ← integral_smul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [g]; rw [map_smul, mul_smul]

end CoherentReconstruction

end SchwartzMap

namespace PhaseSpace.ContSesqForm

section CoherentDoubleIntegral

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private lemma exists_coherent_opNorm_bound (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    ∃ (C : ℝ) (M₁ M₂ : ℕ), 0 ≤ C ∧ ∀ z₁ z₂ : Eucl2d,
      ‖A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z₁))
          (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z₂))‖ ≤
        C * (1 + ‖z₁‖) ^ M₁ * (1 + ‖z₂‖) ^ M₂ := by
  obtain ⟨s₁, s₂, CA, hCA, hA⟩ := A.exists_seminorm_bound
  choose C₁ M₁ hC₁ hbd₁ using
    fun p : ℕ × ℕ ↦ SchwartzMap.exists_bound_seminorm_coherentState (d := d) p.1 p.2
  choose C₂ M₂ hC₂ hbd₂ using
    fun p : ℕ × ℕ ↦ SchwartzMap.exists_bound_seminorm_coherentState (d := d) p.1 p.2
  let N₁ := s₁.sup M₁; let N₂ := s₂.sup M₂
  let K₁ : ℝ := ∑ p ∈ s₁, C₁ p; let K₂ : ℝ := ∑ p ∈ s₂, C₂ p
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun p _ ↦ hC₁ p
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun p _ ↦ hC₂ p
  refine ⟨CA * K₁ * K₂, N₁, N₂, by positivity, fun z₁ z₂ ↦ ?_⟩
  let Ω₁ := SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z₁)
  let Ω₂ := SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z₂)
  have hs₁ : (s₁.sup (schwartzSeminormFamily ℂ Eucl ℂ)) Ω₁ ≤ K₁ * (1 + ‖z₁‖) ^ N₁ := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
    exact (hbd₁ p z₁).trans <| (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.le_sup (f := M₁) hp))
      (hC₁ p)).trans <| mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun q _ ↦ hC₁ q) hp) (by positivity)
  have hs₂ : (s₂.sup (schwartzSeminormFamily ℂ Eucl ℂ)) Ω₂ ≤ K₂ * (1 + ‖z₂‖) ^ N₂ := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
    exact (hbd₂ p z₂).trans <| (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.le_sup (f := M₂) hp))
      (hC₂ p)).trans <| mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun q _ ↦ hC₂ q) hp) (by positivity)
  exact ((hA Ω₁ Ω₂).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs₁ hCA) hs₂
    (apply_nonneg _ _) (by positivity))).trans_eq (by ring)

private lemma coherent_integrand_integrable_and_bound (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    ∃ (t₁ t₂ : Finset (ℕ × ℕ)) (B : ℝ), 0 ≤ B ∧
      ∀ Ψ Φ : 𝓢(Eucl, K),
        Integrable (fun p : Eucl2d × Eucl2d ↦
          ⟪SchwartzMap.coherentTransform d K Φ p.2,
            A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
              (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2))
              (SchwartzMap.coherentTransform d K Ψ p.1)⟫_ℂ) (volume.prod volume) ∧
        (∫ p : Eucl2d × Eucl2d,
          ‖⟪SchwartzMap.coherentTransform d K Φ p.2,
            A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
              (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2))
              (SchwartzMap.coherentTransform d K Ψ p.1)⟫_ℂ‖ ∂(volume.prod volume)) ≤
          B * (t₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ *
            (t₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ := by
  obtain ⟨CA, M₁, M₂, hCA, hA_bd⟩ := exists_coherent_opNorm_bound A
  let V := SchwartzMap.coherentTransform d K
  let P : ℕ := 2 * d + 1
  let wt : Eucl2d → ℝ := fun z ↦ (1 + ‖z‖) ^ (-(P : ℝ))
  have hdim : (finrank ℝ Eucl2d : ℝ) < (P : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self (2 * d)
  have hwt_int : Integrable wt volume := integrable_one_add_norm hdim
  let Iwt : ℝ := ∫ z, wt z
  have hIwt : 0 ≤ Iwt := integral_nonneg fun _ ↦ by positivity
  let u₁ := Finset.Iic (M₁ + P, 0); let u₂ := Finset.Iic (M₂ + P, 0)
  obtain ⟨r₁, L₁, -, hr₁⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Eucl K)
    ((u₁.sup (schwartzSeminormFamily ℂ Eucl2d K)).comp V.toLinearMap)
    (((schwartz_withSeminorms ℂ Eucl2d K).continuous_finsetSup_seminorm u₁).comp V.continuous)
  obtain ⟨r₂, L₂, -, hr₂⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Eucl K)
    ((u₂.sup (schwartzSeminormFamily ℂ Eucl2d K)).comp V.toLinearMap)
    (((schwartz_withSeminorms ℂ Eucl2d K).continuous_finsetSup_seminorm u₂).comp V.continuous)
  let B : ℝ := CA * (2 ^ (M₁ + P) * Iwt * (L₁ : ℝ)) * (2 ^ (M₂ + P) * Iwt * (L₂ : ℝ))
  refine ⟨r₁, r₂, B, by positivity, fun Ψ Φ ↦ ?_⟩
  let g₁ : Eucl2d → ℝ := fun z₁ ↦ (1 + ‖z₁‖) ^ M₁ * ‖V Ψ z₁‖
  let g₂ : Eucl2d → ℝ := fun z₂ ↦ (1 + ‖z₂‖) ^ M₂ * ‖V Φ z₂‖
  have hg₁_le (z₁ : Eucl2d) :
      g₁ z₁ ≤ (2 ^ (M₁ + P) * (u₁.sup (schwartzSeminormFamily ℂ Eucl2d K)) (V Ψ)) * wt z₁ := by
    have hsup := (V Ψ).one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M₁ + P, 0)) le_rfl le_rfl z₁
    rw [norm_iteratedFDeriv_zero] at hsup
    have hpow : (1 + ‖z₁‖) ^ M₁ = wt z₁ * (1 + ‖z₁‖) ^ (M₁ + P) := by
      dsimp only [wt, P]
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]; field_simp; ring
    dsimp only [g₁]
    rw [hpow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)
  have hg₂_le (z₂ : Eucl2d) :
      g₂ z₂ ≤ (2 ^ (M₂ + P) * (u₂.sup (schwartzSeminormFamily ℂ Eucl2d K)) (V Φ)) * wt z₂ := by
    have hsup := (V Φ).one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M₂ + P, 0)) le_rfl le_rfl z₂
    rw [norm_iteratedFDeriv_zero] at hsup
    have hpow : (1 + ‖z₂‖) ^ M₂ = wt z₂ * (1 + ‖z₂‖) ^ (M₂ + P) := by
      dsimp only [wt, P]
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]; field_simp; ring
    dsimp only [g₂]
    rw [hpow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)
  have hg₁_int : Integrable g₁ volume :=
    (hwt_int.const_mul _).mono'
      (((continuous_const.add continuous_norm).pow M₁).mul
        (V Ψ).continuous.norm).aestronglyMeasurable
      (.of_forall fun z₁ ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hg₁_le z₁)
  have hg₂_int : Integrable g₂ volume :=
    (hwt_int.const_mul _).mono'
      (((continuous_const.add continuous_norm).pow M₂).mul
        (V Φ).continuous.norm).aestronglyMeasurable
      (.of_forall fun z₂ ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hg₂_le z₂)
  have hdom_int : Integrable (fun p : Eucl2d × Eucl2d ↦ (CA * g₁ p.1) * g₂ p.2)
      (volume.prod volume) := (hg₁_int.const_mul CA).mul_prod hg₂_int
  have hcoh_cont : Continuous fun z : Eucl2d ↦
      SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z) :=
    (SchwartzMap.continuous_weylOpCLE_apply (SchwartzMap.gaussianGroundState d)).comp
      (SchwartzMap.phaseCoordCLE d).continuous
  have hf_cont : Continuous fun p : Eucl2d × Eucl2d ↦
      ⟪V Φ p.2,
        A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
          (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2)) (V Ψ p.1)⟫_ℂ :=
    ((V Φ).continuous.comp continuous_snd).inner
      ((A.continuous_apply.comp ((hcoh_cont.comp continuous_fst).prodMk
        (hcoh_cont.comp continuous_snd))).clm_apply ((V Ψ).continuous.comp continuous_fst))
  have hpt_bd (p : Eucl2d × Eucl2d) :
      ‖⟪V Φ p.2,
        A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
          (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2)) (V Ψ p.1)⟫_ℂ‖ ≤
        (CA * g₁ p.1) * g₂ p.2 := by
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) (V Φ p.2)
      (A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
        (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2)) (V Ψ p.1))).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hA_bd p.1 p.2) (norm_nonneg _))) (norm_nonneg _))
    exact h1.trans_eq (by dsimp only [g₁, g₂]; ring)
  have hf_int : Integrable (fun p : Eucl2d × Eucl2d ↦
      ⟪V Φ p.2,
        A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
          (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2)) (V Ψ p.1)⟫_ℂ)
      (volume.prod volume) :=
    hdom_int.mono' hf_cont.aestronglyMeasurable (.of_forall hpt_bd)
  refine ⟨hf_int, (integral_mono hf_int.norm hdom_int hpt_bd).trans ?_⟩
  rw [MeasureTheory.integral_prod_mul (fun z₁ ↦ CA * g₁ z₁) g₂, integral_const_mul]
  have hi₁ : ∫ z₁, g₁ z₁ ≤
      (2 ^ (M₁ + P) * Iwt * (L₁ : ℝ)) * (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ := by
    calc ∫ z₁, g₁ z₁
        ≤ (2 ^ (M₁ + P) * (u₁.sup (schwartzSeminormFamily ℂ Eucl2d K)) (V Ψ)) * Iwt :=
          (integral_mono hg₁_int (hwt_int.const_mul _) hg₁_le).trans_eq (integral_const_mul _ _)
      _ ≤ (2 ^ (M₁ + P) * ((L₁ : ℝ) * (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ)) * Iwt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr₁ Ψ) (by positivity)) hIwt
      _ = (2 ^ (M₁ + P) * Iwt * (L₁ : ℝ)) * (r₁.sup (schwartzSeminormFamily ℂ Eucl K)) Ψ := by ring
  have hi₂ : ∫ z₂, g₂ z₂ ≤
      (2 ^ (M₂ + P) * Iwt * (L₂ : ℝ)) * (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ := by
    calc ∫ z₂, g₂ z₂
        ≤ (2 ^ (M₂ + P) * (u₂.sup (schwartzSeminormFamily ℂ Eucl2d K)) (V Φ)) * Iwt :=
          (integral_mono hg₂_int (hwt_int.const_mul _) hg₂_le).trans_eq (integral_const_mul _ _)
      _ ≤ (2 ^ (M₂ + P) * ((L₂ : ℝ) * (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ)) * Iwt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr₂ Φ) (by positivity)) hIwt
      _ = (2 ^ (M₂ + P) * Iwt * (L₂ : ℝ)) * (r₂.sup (schwartzSeminormFamily ℂ Eucl K)) Φ := by ring
  have hnn₁ : 0 ≤ ∫ z₁, g₁ z₁ := integral_nonneg fun _ ↦ by positivity
  have hnn₂ : 0 ≤ ∫ z₂, g₂ z₂ := integral_nonneg fun _ ↦ by positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hi₁ hCA) hi₂ hnn₂ (by positivity)).trans_eq
    (by dsimp only [B]; ring)

variable [CompleteSpace K]

/-- **Coherent-state double phase-space integral for `ContSesqForm.extendVec`**: for any
`A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)` and `Ψ, Φ ∈ 𝓢(ℝ^d, K)`,
`A.extendVec Ψ Φ = (2π)^{-2d} ∫ (z₁, z₂), ⟪V_Ω Φ(z₂), A(Ω_{z₁}, Ω_{z₂}) (V_Ω Ψ(z₁))⟫_K`. -/
theorem extendVec_apply_coherent_integral (A : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    (Ψ Φ : 𝓢(Eucl, K)) :
    A.extendVec Ψ Φ =
      ((2 * π) ^ (2 * d) : ℂ)⁻¹ *
        ∫ p : Eucl2d × Eucl2d,
          ⟪SchwartzMap.coherentTransform d K Φ p.2,
            A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.1))
              (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d p.2))
              (SchwartzMap.coherentTransform d K Ψ p.1)⟫_ℂ ∂(volume.prod volume) := by
  obtain ⟨t₁, t₂, B, hB, hIntBd⟩ := coherent_integrand_integrable_and_bound A
  let Ω (z : Eucl2d) := SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z)
  let F_raw (X Y : 𝓢(Eucl, K)) : Eucl2d × Eucl2d → ℂ := fun p ↦
    ⟪SchwartzMap.coherentTransform d K Y p.2,
      A (Ω p.1) (Ω p.2) (SchwartzMap.coherentTransform d K X p.1)⟫_ℂ
  let c2d : ℂ := ((2 * π) ^ (2 * d) : ℂ)⁻¹
  let C_form : ContSesqForm Eucl K ℂ :=
    ofBound
      { toFun := fun X ↦
          { toFun := fun Y ↦ c2d * ∫ p : Eucl2d × Eucl2d, F_raw X Y p ∂(volume.prod volume)
            map_add' := fun Y₁ Y₂ ↦ by
              have h1 := (hIntBd X Y₁).1; have h2 := (hIntBd X Y₂).1
              have heq : F_raw X (Y₁ + Y₂) = fun p ↦ F_raw X Y₁ p + F_raw X Y₂ p := by
                funext p; simp [F_raw, inner_add_left]
              rw [heq, integral_add h1 h2, mul_add]
            map_smul' := fun c Y ↦ by
              have heq : F_raw X (c • Y) = fun p ↦ starRingEnd ℂ c * F_raw X Y p := by
                funext p; simp [F_raw, inner_smul_left]
              rw [heq, integral_const_mul]; simp only [smul_eq_mul]; ring }
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
          have h1 := (hIntBd X₁ Y).1; have h2 := (hIntBd X₂ Y).1
          change c2d * ∫ p, F_raw (X₁ + X₂) Y p ∂(volume.prod volume) =
            c2d * (∫ p, F_raw X₁ Y p ∂(volume.prod volume)) +
              c2d * ∫ p, F_raw X₂ Y p ∂(volume.prod volume)
          have heq : F_raw (X₁ + X₂) Y = fun p ↦ F_raw X₁ Y p + F_raw X₂ Y p := by
            funext p; simp [F_raw, inner_add_right]
          rw [heq, integral_add h1 h2, mul_add]
        map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
          change c2d * ∫ p, F_raw (c • X) Y p ∂(volume.prod volume) =
            c * (c2d * ∫ p, F_raw X Y p ∂(volume.prod volume))
          have heq : F_raw (c • X) Y = fun p ↦ c * F_raw X Y p := by
            funext p; simp [F_raw, inner_smul_right]
          rw [heq, integral_const_mul]; ring }
      ⟨t₁, t₂, ‖c2d‖ * B, mul_nonneg (norm_nonneg _) hB, fun X Y ↦ by
        change ‖c2d * ∫ p, F_raw X Y p ∂(volume.prod volume)‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (hIntBd X Y).2)
          (norm_nonneg c2d)).trans_eq (by ring)⟩
  have hEq : C_form = A.extendVec := by
    refine A.extendVec_eq_of_smulVec fun ψ φ v w ↦ ?_
    change c2d * ∫ p : Eucl2d × Eucl2d,
        F_raw (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w) p ∂(volume.prod volume) =
      ⟪w, A ψ φ v⟫_ℂ
    rw [integral_prod _ (hIntBd (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w)).1]
    have hstep1 : ∀ z₁ : Eucl2d,
        (∫ z₂ : Eucl2d, F_raw (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w) (z₁, z₂)) =
          ((2 * π) ^ d : ℂ) * (SchwartzMap.coherentTransform d ℂ ψ z₁ * ⟪w, A (Ω z₁) φ v⟫_ℂ) := by
      intro z₁
      let L₂ : 𝓢(Eucl, ℂ) →L[ℂ] ℂ :=
        { toFun := fun χ ↦ star ⟪w, A (Ω z₁) χ v⟫_ℂ
          map_add' := fun χ₁ χ₂ ↦ by
            rw [A.map_add_right, _root_.add_apply, inner_add_right, star_add]
          map_smul' := fun c χ ↦ by
            rw [A.map_smul_right, _root_.smul_apply, inner_smul_right, star_mul', star_star,
              RingHom.id_apply, smul_eq_mul]
          cont := continuous_star.comp (continuous_const.inner
            (((ContinuousLinearMap.apply ℂ K v).continuous).comp (A.continuous_right (Ω z₁)))) }
      have hrec₂ := congrArg star (SchwartzMap.coherent_reconstruction_clm L₂ φ)
      have hL₂_φ : L₂ φ = star ⟪w, A (Ω z₁) φ v⟫_ℂ := rfl
      have hL₂_int : (∫ z₂ : Eucl2d,
          (SchwartzMap.coherentTransform d ℂ φ z₂) • L₂ (Ω z₂)) =
          ∫ z₂ : Eucl2d,
            (SchwartzMap.coherentTransform d ℂ φ z₂) • star ⟪w, A (Ω z₁) (Ω z₂) v⟫_ℂ := rfl
      rw [hL₂_φ, hL₂_int, star_star, smul_eq_mul, star_mul'] at hrec₂
      have hstar_int : star (∫ z₂ : Eucl2d,
          (SchwartzMap.coherentTransform d ℂ φ z₂) • star ⟪w, A (Ω z₁) (Ω z₂) v⟫_ℂ) =
          ∫ z₂ : Eucl2d,
            star (SchwartzMap.coherentTransform d ℂ φ z₂) * ⟪w, A (Ω z₁) (Ω z₂) v⟫_ℂ := by
        rw [Complex.star_def, ← integral_conj]
        refine integral_congr_ae (.of_forall fun z₂ ↦ ?_)
        change (starRingEnd ℂ)
            ((SchwartzMap.coherentTransform d ℂ φ z₂) • star ⟪w, A (Ω z₁) (Ω z₂) v⟫_ℂ) =
          star (SchwartzMap.coherentTransform d ℂ φ z₂) * ⟪w, A (Ω z₁) (Ω z₂) v⟫_ℂ
        rw [smul_eq_mul, map_mul, ← Complex.star_def, star_star]
      have h2pi_star : star (((2 * π) ^ d : ℂ)⁻¹) = ((2 * π) ^ d : ℂ)⁻¹ := by
        rw [star_inv₀, star_pow, star_mul', Complex.star_def, map_ofNat, Complex.conj_ofReal]
      rw [h2pi_star, hstar_int] at hrec₂
      have h2pi_ne : ((2 * π) ^ d : ℂ) ≠ 0 :=
        pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      have hpt (z₂ : Eucl2d) :
          F_raw (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w) (z₁, z₂) =
            SchwartzMap.coherentTransform d ℂ ψ z₁ *
              (star (SchwartzMap.coherentTransform d ℂ φ z₂) * ⟪w, A (Ω z₁) (Ω z₂) v⟫_ℂ) := by
        dsimp only [F_raw]
        rw [SchwartzMap.coherentTransform_smulVec, SchwartzMap.coherentTransform_smulVec,
          SchwartzMap.smulVec_apply, SchwartzMap.smulVec_apply, map_smul, inner_smul_left,
          inner_smul_right, ← Complex.star_def]
        ring
      rw [integral_congr_ae (.of_forall hpt), integral_const_mul, hrec₂]
      field_simp [h2pi_ne]
    rw [integral_congr_ae (.of_forall hstep1)]
    let L₁ : 𝓢(Eucl, ℂ) →L[ℂ] ℂ :=
      { toFun := fun χ ↦ ⟪w, A χ φ v⟫_ℂ
        map_add' := fun χ₁ χ₂ ↦ by
          rw [A.map_add_left, _root_.add_apply, inner_add_right]
        map_smul' := fun c χ ↦ by
          rw [A.map_smul_left, _root_.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        cont := continuous_const.inner
          (((ContinuousLinearMap.apply ℂ K v).continuous).comp (A.continuous_left φ)) }
    have hrec₁ := SchwartzMap.coherent_reconstruction_clm L₁ ψ
    have hL₁_ψ : L₁ ψ = ⟪w, A ψ φ v⟫_ℂ := rfl
    have hL₁_int : (∫ z₁ : Eucl2d,
        (SchwartzMap.coherentTransform d ℂ ψ z₁) • L₁ (Ω z₁)) =
        ∫ z₁ : Eucl2d,
          (SchwartzMap.coherentTransform d ℂ ψ z₁) * ⟪w, A (Ω z₁) φ v⟫_ℂ := rfl
    rw [hL₁_ψ, smul_eq_mul, hL₁_int] at hrec₁
    have h2pi_ne : ((2 * π) ^ d : ℂ) ≠ 0 :=
      pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
    have hc2d : c2d * ((2 * π) ^ d : ℂ) = ((2 * π) ^ d : ℂ)⁻¹ := by
      dsimp only [c2d]
      rw [two_mul d, pow_add, mul_inv_rev, inv_mul_cancel_right₀ h2pi_ne]
    rw [integral_const_mul, ← mul_assoc, hc2d, hrec₁]
  rw [← hEq]; rfl

end CoherentDoubleIntegral

end PhaseSpace.ContSesqForm

/-! ### 2. Operator-valued Calderón–Vaillancourt theorem for `M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)` -/

namespace TemperedDistribution

section CalderonVaillancourt

open PhaseSpace SchwartzMap

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private def sympPairRotLIE :
    WithLp 2 (Eucl × Eucl) ≃ₗᵢ[ℝ] WithLp 2 (Eucl × Eucl) where
  toFun p := WithLp.toLp 2 ((WithLp.ofLp p).2, -(WithLp.ofLp p).1)
  invFun q := WithLp.toLp 2 (-(WithLp.ofLp q).2, (WithLp.ofLp q).1)
  map_add' p q := by
    refine WithLp.ofLp_injective 2 ?_
    ext <;> simp [add_comm]
  map_smul' r p := by
    refine WithLp.ofLp_injective 2 ?_
    ext <;> simp
  left_inv p := by
    refine WithLp.ofLp_injective 2 ?_
    ext <;> simp
  right_inv q := by
    refine WithLp.ofLp_injective 2 ?_
    ext <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

private def sympRotLIE : Eucl2d ≃ₗᵢ[ℝ] Eucl2d :=
  (phaseCoordLIE d).trans (sympPairRotLIE.trans (phaseCoordLIE d).symm)

private lemma phaseCoordCLE_sympRotLIE (u : Eucl2d) :
    phaseCoordCLE d (sympRotLIE u) = ((phaseCoordCLE d u).2, -(phaseCoordCLE d u).1) := by
  change (WithLp.prodContinuousLinearEquiv 2 ℝ Eucl Eucl)
      ((phaseCoordLIE d) ((phaseCoordLIE d).symm (sympPairRotLIE (phaseCoordLIE d u)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma inner_sympRotLIE (u z : Eucl2d) :
    ⟪sympRotLIE u, z⟫_ℝ = -PhaseSpace.sympForm (phaseCoordCLE d u) (phaseCoordCLE d z) := by
  have hiso := (phaseCoordLIE d).inner_map_map (sympRotLIE u) z
  rw [← hiso, WithLp.prod_inner_apply]
  change ⟪(phaseCoordCLE d (sympRotLIE u)).1, (phaseCoordCLE d z).1⟫_ℝ +
      ⟪(phaseCoordCLE d (sympRotLIE u)).2, (phaseCoordCLE d z).2⟫_ℝ = _
  rw [phaseCoordCLE_sympRotLIE]
  dsimp only
  rw [inner_neg_left, PhaseSpace.sympForm_apply,
    real_inner_comm ((phaseCoordCLE d u).2) ((phaseCoordCLE d z).1)]
  ring

private lemma wignerSchwartz_coherentState_eq_stftWindow (z₁ z₂ : Eucl2d) :
    wignerSchwartz (coherentState d (phaseCoordCLE d z₁))
        (coherentState d (phaseCoordCLE d z₂)) =
      Complex.exp (Complex.I *
          (((2 : ℝ)⁻¹ * PhaseSpace.sympForm (phaseCoordCLE d z₁) (phaseCoordCLE d z₂) : ℝ) : ℂ)) •
        stftWindow (wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0))
          (-(2 : ℝ)⁻¹ • (z₁ + z₂)) ((2 * π)⁻¹ • sympRotLIE (z₁ - z₂)) := by
  have hcoh (z : Eucl2d) : coherentState d (phaseCoordCLE d z) =
      weylOpCLE (phaseCoordCLE d z) (hermitePiSchwartz d 0) := rfl
  ext w
  rw [hcoh z₁, hcoh z₂,
    wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero, smul_apply, stftWindow_apply,
    wignerSchwartz_hermitePiSchwartz_zero]
  have hshift : w - -(2 : ℝ)⁻¹ • (z₁ + z₂) =
      w + (2 : ℝ)⁻¹ • ((phaseCoordCLE d).symm (phaseCoordCLE d z₁ + phaseCoordCLE d z₂)) := by
    rw [← map_add (phaseCoordCLE d) z₁ z₂, ContinuousLinearEquiv.symm_apply_apply]; module
  have hstar_gau (y : Eucl2d) :
      star (((Real.pi ^ d : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ((Real.pi ^ d : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_neg, Complex.conj_ofReal]
  have hfreq : -2 * π * Complex.I * (⟪(2 * π)⁻¹ • sympRotLIE (z₁ - z₂), w⟫_ℝ : ℂ) =
      Complex.I * ((PhaseSpace.sympForm (phaseCoordCLE d z₁ - phaseCoordCLE d z₂)
        (phaseCoordCLE d w) : ℝ) : ℂ) := by
    have h2pi : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
    rw [real_inner_smul_left, inner_sympRotLIE, map_sub (phaseCoordCLE d) z₁ z₂]
    push_cast; field_simp [h2pi]
  rw [hshift, hstar_gau, hfreq, smul_eq_mul]
  set E₁ := Complex.exp (Complex.I *
    (((2 : ℝ)⁻¹ * PhaseSpace.sympForm (phaseCoordCLE d z₁) (phaseCoordCLE d z₂) : ℝ) : ℂ))
  set E₂ := Complex.exp (Complex.I *
    ((PhaseSpace.sympForm (phaseCoordCLE d z₁ - phaseCoordCLE d z₂) (phaseCoordCLE d w) : ℝ) : ℂ))
  set G := Complex.exp (-((‖w + (2 : ℝ)⁻¹ •
    ((phaseCoordCLE d).symm (phaseCoordCLE d z₁ + phaseCoordCLE d z₂))‖ ^ 2 : ℝ) : ℂ))
  calc ((Real.pi ^ d : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (((2 : ℝ)⁻¹ *
            PhaseSpace.sympForm (phaseCoordCLE d z₁) (phaseCoordCLE d z₂) +
            PhaseSpace.sympForm (phaseCoordCLE d z₁ - phaseCoordCLE d z₂)
              (phaseCoordCLE d w) : ℝ) : ℂ)) * G
      = ((Real.pi ^ d : ℝ) : ℂ)⁻¹ * (E₁ * E₂) * G := by
          dsimp only [E₁, E₂]; rw [← Complex.exp_add]; congr 3; push_cast; ring
    _ = E₁ * (E₂ * (((Real.pi ^ d : ℝ) : ℂ)⁻¹ * G)) := by ring

private lemma norm_weylForm_coherentState_eq_stft {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (g : 𝓢'(Eucl2d, G)) (z₁ z₂ : Eucl2d) :
    ‖weylForm g (coherentState d (phaseCoordCLE d z₁))
        (coherentState d (phaseCoordCLE d z₂))‖ =
      ‖stft (wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0)) g
        (-(2 : ℝ)⁻¹ • (z₁ + z₂)) ((2 * π)⁻¹ • sympRotLIE (z₁ - z₂))‖ := by
  rw [weylForm_apply, wignerSchwartz_coherentState_eq_stftWindow, map_smul, norm_smul,
    Complex.norm_exp_I_mul_ofReal, one_mul, stft_apply]

private lemma weighted_am_gm {a b t : ℝ} (ht : 0 < t) :
    a * b ≤ (2 : ℝ)⁻¹ * (t * a ^ 2 + t⁻¹ * b ^ 2) := by
  have hsq : 0 ≤ (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 := sq_nonneg _
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have htinv : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
  have hexp : (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 =
      t * a ^ 2 - 2 * (a * b) + t⁻¹ * b ^ 2 := by
    calc (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2
        = Real.sqrt t ^ 2 * a ^ 2 - 2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (a * b)) +
            (Real.sqrt t ^ 2)⁻¹ * b ^ 2 := by ring
      _ = t * a ^ 2 - 2 * (a * b) + t⁻¹ * b ^ 2 := by rw [htsq, htinv, one_mul]
  linarith

private lemma integral_norm_coherentTransform_mul_shift_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Ψ Φ : 𝓢(Eucl, K)) (u : Eucl2d) :
    (∫ z : Eucl2d, ‖coherentTransform d K Φ (z - u)‖ * ‖coherentTransform d K Ψ z‖) ≤
      (2 * π) ^ d * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ *
        ‖Φ.toLp 2 (volume : Measure Eucl)‖ := by
  let VΨ := coherentTransform d K Ψ; let VΦ := coherentTransform d K Φ
  have hsq_int (F : 𝓢(Eucl2d, K)) : Integrable (fun z : Eucl2d ↦ ‖F z‖ ^ 2) volume := by
    refine ((F.integrable_pow_mul volume 0).const_mul (SchwartzMap.seminorm ℂ 0 0 F)).mono'
      (F.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul, sq]
    exact mul_le_mul_of_nonneg_right (by simpa using F.le_seminorm ℂ 0 0 z) (norm_nonneg _)
  have hnorm_moyal (X : 𝓢(Eucl, K)) :
      ∫ z : Eucl2d, ‖coherentTransform d K X z‖ ^ 2 =
        (2 * π) ^ d * ‖X.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
    have h := congrArg Complex.re (integral_inner_coherentTransform X X)
    have hint : Integrable (fun z : Eucl2d ↦
        ⟪coherentTransform d K X z, coherentTransform d K X z⟫_ℂ) volume :=
      (hsq_int (coherentTransform d K X)).mono'
        ((coherentTransform d K X).continuous.inner
          (coherentTransform d K X).continuous).aestronglyMeasurable
        (.of_forall fun z ↦ by
          simpa only [← sq] using
            norm_inner_le_norm (coherentTransform d K X z) (coherentTransform d K X z))
    rw [show ((2 * π) ^ d : ℂ)⁻¹ = ((((2 * π) ^ d)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h
    have hre : (∫ z : Eucl2d, Complex.reCLM
        ⟪coherentTransform d K X z, coherentTransform d K X z⟫_ℂ) =
        ∫ z : Eucl2d, ‖coherentTransform d K X z‖ ^ 2 :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        rw [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)])
    have hLp : (⟪X.toLp 2 (volume : Measure Eucl), X.toLp 2 (volume : Measure Eucl)⟫_ℂ).re =
        ‖X.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [hre, hLp] at h
    have h2pi : (2 * π) ^ d ≠ 0 := pow_ne_zero d two_pi_pos.ne'
    field_simp [h2pi] at h ⊢; linarith
  let nΨ := ‖Ψ.toLp 2 (volume : Measure Eucl)‖
  let nΦ := ‖Φ.toLp 2 (volume : Measure Eucl)‖
  by_cases h0 : nΨ = 0 ∨ nΦ = 0
  · rcases h0 with hΨ0 | hΦ0
    · have hΨ_zero : Ψ = 0 := by
        have hLp : Ψ.toLp 2 (volume : Measure Eucl) = 0 := norm_eq_zero.mp hΨ0
        have hae : (⇑Ψ : Eucl → K) =ᵐ[volume] 0 := by
          filter_upwards [Ψ.coeFn_toLp 2 volume,
            MeasureTheory.Lp.coeFn_zero K 2 (volume : Measure Eucl)] with x hx hz
          rw [← hx, hLp, hz]
        exact DFunLike.coe_injective ((Ψ.continuous.ae_eq_iff_eq volume continuous_zero).mp hae)
      rw [hΨ_zero]
      simp only [map_zero, zero_apply, norm_zero, mul_zero, integral_zero]
      positivity
    · have hΦ_zero : Φ = 0 := by
        have hLp : Φ.toLp 2 (volume : Measure Eucl) = 0 := norm_eq_zero.mp hΦ0
        have hae : (⇑Φ : Eucl → K) =ᵐ[volume] 0 := by
          filter_upwards [Φ.coeFn_toLp 2 volume,
            MeasureTheory.Lp.coeFn_zero K 2 (volume : Measure Eucl)] with x hx hz
          rw [← hx, hLp, hz]
        exact DFunLike.coe_injective ((Φ.continuous.ae_eq_iff_eq volume continuous_zero).mp hae)
      rw [hΦ_zero]
      simp only [map_zero, zero_apply, norm_zero, zero_mul, integral_zero]
      positivity
  · push Not at h0
    have hnΨ : 0 < nΨ := lt_of_le_of_ne (norm_nonneg _) h0.1.symm
    have hnΦ : 0 < nΦ := lt_of_le_of_ne (norm_nonneg _) h0.2.symm
    let t : ℝ := nΨ / nΦ
    have ht : 0 < t := div_pos hnΨ hnΦ
    have h1 : Integrable (fun z : Eucl2d ↦ t * ‖VΦ (z - u)‖ ^ 2) volume :=
      ((hsq_int VΦ).comp_sub_right u).const_mul t
    have h2 : Integrable (fun z : Eucl2d ↦ t⁻¹ * ‖VΨ z‖ ^ 2) volume :=
      (hsq_int VΨ).const_mul t⁻¹
    have hprod_int : Integrable (fun z : Eucl2d ↦ ‖VΦ (z - u)‖ * ‖VΨ z‖) volume := by
      refine ((h1.add h2).const_mul (2 : ℝ)⁻¹).mono'
        (((VΦ.continuous.comp (continuous_id.sub continuous_const)).norm).mul
          VΨ.continuous.norm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact weighted_am_gm ht
    calc ∫ z : Eucl2d, ‖VΦ (z - u)‖ * ‖VΨ z‖
        ≤ ∫ z : Eucl2d, (2 : ℝ)⁻¹ * (t * ‖VΦ (z - u)‖ ^ 2 + t⁻¹ * ‖VΨ z‖ ^ 2) :=
          integral_mono hprod_int ((h1.add h2).const_mul (2 : ℝ)⁻¹) fun _ ↦ weighted_am_gm ht
      _ = (2 : ℝ)⁻¹ * (t * (∫ z, ‖VΦ (z - u)‖ ^ 2) + t⁻¹ * ∫ z, ‖VΨ z‖ ^ 2) := by
          rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul]
      _ = (2 * π) ^ d * nΨ * nΦ := by
          rw [integral_sub_right_eq_self (fun y : Eucl2d ↦ ‖VΦ y‖ ^ 2) u, hnorm_moyal Φ,
            hnorm_moyal Ψ]
          dsimp only [t, VΨ, VΦ]
          field_simp [hnΨ.ne', hnΦ.ne']; ring

private lemma measurable_sSup_norm_stft_cv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Φ : 𝓢(Eucl2d, ℂ)) (g : 𝓢'(Eucl2d, X))
    (hbdd : ∀ ζ : Eucl2d, BddAbove (Set.range fun z : Eucl2d ↦ ‖stft Φ g z ζ‖)) :
    Measurable (fun ζ : Eucl2d ↦ sSup (Set.range fun z : Eucl2d ↦ ‖stft Φ g z ζ‖)) := by
  let D := TopologicalSpace.denseSeq Eucl2d
  rw [show (fun ζ : Eucl2d ↦ sSup (Set.range fun z : Eucl2d ↦ ‖stft Φ g z ζ‖)) =
      fun ζ ↦ ⨆ n : ℕ, ‖stft Φ g (D n) ζ‖ by
    funext ζ
    have hbdd_n : BddAbove (Set.range fun n : ℕ ↦ ‖stft Φ g (D n) ζ‖) :=
      let ⟨M, hM⟩ := hbdd ζ; ⟨M, forall_mem_range.2 fun n ↦ hM ⟨D n, rfl⟩⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_))
      (ciSup_le fun n ↦ le_csSup (hbdd ζ) ⟨D n, rfl⟩)
    have hcl : IsClosed {w : Eucl2d | ‖stft Φ g w ζ‖ ≤ ⨆ n : ℕ, ‖stft Φ g (D n) ζ‖} :=
      isClosed_le ((continuous_stft Φ g).comp (continuous_id.prodMk continuous_const)).norm
        continuous_const
    exact Set.eq_univ_iff_forall.mp (Set.eq_univ_of_forall fun w ↦ hcl.closure_subset_iff.mpr
      (by rintro _ ⟨n, rfl⟩; exact le_ciSup hbdd_n n)
      ((TopologicalSpace.denseRange_denseSeq Eucl2d) w)) z]
  exact Measurable.iSup fun n ↦
    ((continuous_stft Φ g).comp (continuous_const.prodMk continuous_id)).norm.measurable

private lemma integral_comp_sympFreq (F : Eucl2d → ℝ) :
    ∫ u : Eucl2d, F ((2 * π)⁻¹ • sympRotLIE u) = (2 * π) ^ (2 * d) * ∫ ζ : Eucl2d, F ζ := by
  have hmp : (∫ u : Eucl2d, F ((2 * π)⁻¹ • sympRotLIE u)) =
      ∫ v : Eucl2d, F ((2 * π)⁻¹ • v) :=
    sympRotLIE.measurePreserving.integral_comp sympRotLIE.toHomeomorph.measurableEmbedding
      (fun v : Eucl2d ↦ F ((2 * π)⁻¹ • v))
  have hcov := Measure.integral_comp_smul (E := Eucl2d) (μ := volume) F (2 * π)⁻¹
  have hdim : Module.finrank ℝ Eucl2d = 2 * d := finrank_euclideanSpace_fin
  have hpos : 0 < (2 * π)⁻¹ := inv_pos.mpr two_pi_pos
  rw [hdim, abs_inv, abs_of_pos (pow_pos hpos (2 * d)), inv_pow, inv_inv, smul_eq_mul] at hcov
  exact hmp.trans hcov

/-- **Operator-valued Calderón–Vaillancourt bound for `M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)`**: for any
complex Hilbert space `K` and any nonzero Schwartz window `Φ₀ : 𝓢(ℝ^{2d}, ℂ)`, there exists a
constant `C > 0` (independent of `g`) such that for every symbol
`g ∈ M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)`,
`(weylForm g).extendVec.lpNorm ≤ ENNReal.ofReal (C * modulationInfOneNorm Φ₀ g)`. -/
theorem exists_lpNorm_extendVec_weylForm_le_modulationInfOneNorm
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Φ₀ : 𝓢(Eucl2d, ℂ)} (hΦ₀ : Φ₀ ≠ 0) :
    ∃ C > 0, ∀ g : 𝓢'(Eucl2d, K →L[ℂ] K), InModulationSpaceInfOne Φ₀ g →
      (weylForm g).extendVec.lpNorm ≤ ENNReal.ofReal (C * modulationInfOneNorm Φ₀ g) := by
  let Φg : 𝓢(Eucl2d, ℂ) := wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0)
  obtain ⟨Cw, hCw, hwin⟩ := modulationInfOneNorm_le_of_ne_zero (X := K →L[ℂ] K) hΦ₀ Φg
  refine ⟨(2 * π) ^ d * Cw, by positivity, fun g hg₀ ↦ ?_⟩
  have hg : InModulationSpaceInfOne Φg g := inModulationSpaceInfOne_of_ne_zero hΦ₀ hg₀ Φg
  have hmod_le : modulationInfOneNorm Φg g ≤ Cw * modulationInfOneNorm Φ₀ g := hwin g hg₀
  let S : Eucl2d → ℝ := fun ζ ↦ sSup (Set.range fun z : Eucl2d ↦ ‖stft Φg g z ζ‖)
  have hS_meas : Measurable S := measurable_sSup_norm_stft_cv Φg g hg.1
  have hS_nn (ζ : Eucl2d) : 0 ≤ S ζ := (norm_nonneg _).trans (norm_stft_le_sSup hg 0 ζ)
  have hS_freq_meas : Measurable (fun u : Eucl2d ↦ S ((2 * π)⁻¹ • sympRotLIE u)) :=
    hS_meas.comp
      ((continuous_const_smul (2 * π)⁻¹).measurable.comp sympRotLIE.continuous.measurable)
  have hS_freq_int : Integrable (fun u : Eucl2d ↦ S ((2 * π)⁻¹ • sympRotLIE u)) volume := by
    have hsmul : Integrable (fun v : Eucl2d ↦ S ((2 * π)⁻¹ • v)) volume :=
      hg.2.comp_smul (inv_ne_zero two_pi_pos.ne')
    exact (sympRotLIE.measurePreserving.integrable_comp_emb
      sympRotLIE.toHomeomorph.measurableEmbedding).mpr hsmul
  have hC_nn : 0 ≤ ((2 * π) ^ d * Cw) * modulationInfOneNorm Φ₀ g :=
    mul_nonneg (by positivity) (modulationInfOneNorm_nonneg Φ₀ g)
  refine (ContSesqForm.lpNorm_le_iff ((weylForm g).extendVec)).mpr fun Ψ Φ ↦ ?_
  let nΨ := ‖Ψ.toLp 2 (volume : Measure Eucl)‖
  let nΦ := ‖Φ.toLp 2 (volume : Measure Eucl)‖
  have hbound_real : ‖(weylForm g).extendVec Ψ Φ‖ ≤
      (((2 * π) ^ d * Cw) * modulationInfOneNorm Φ₀ g) * nΨ * nΦ := by
    let Ω (z : Eucl2d) := coherentState d (phaseCoordCLE d z)
    let VΨ := coherentTransform d K Ψ; let VΦ := coherentTransform d K Φ
    let F : Eucl2d × Eucl2d → ℂ := fun p ↦
      ⟪VΦ p.2, weylForm g (Ω p.1) (Ω p.2) (VΨ p.1)⟫_ℂ
    obtain ⟨_, _, _, _, hIntF⟩ := ContSesqForm.coherent_integrand_integrable_and_bound (weylForm g)
    have hF_int : Integrable F (volume.prod volume) := (hIntF Ψ Φ).1
    have hsq_int (G : 𝓢(Eucl2d, K)) : Integrable (fun z : Eucl2d ↦ ‖G z‖ ^ 2) volume := by
      refine ((G.integrable_pow_mul volume 0).const_mul (SchwartzMap.seminorm ℂ 0 0 G)).mono'
        (G.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul, sq]
      exact mul_le_mul_of_nonneg_right (by simpa using G.le_seminorm ℂ 0 0 z) (norm_nonneg _)
    have hslice_prod_int (u : Eucl2d) :
        Integrable (fun z : Eucl2d ↦ ‖VΦ (z - u)‖ * ‖VΨ z‖) volume := by
      refine ((((hsq_int VΦ).comp_sub_right u).add (hsq_int VΨ)).const_mul (2 : ℝ)⁻¹).mono'
        (((VΦ.continuous.comp (continuous_id.sub continuous_const)).norm).mul
          VΨ.continuous.norm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖VΦ (z - u)‖ - ‖VΨ z‖)]
    let Dom : Eucl2d × Eucl2d → ℝ := fun q ↦
      S ((2 * π)⁻¹ • sympRotLIE q.2) * (‖VΦ (q.1 - q.2)‖ * ‖VΨ q.1‖)
    have hDom_meas : Measurable Dom :=
      (hS_freq_meas.comp measurable_snd).mul
        (((VΦ.continuous.norm.measurable.comp (measurable_fst.sub measurable_snd))).mul
          (VΨ.continuous.norm.measurable.comp measurable_fst))
    have hDom_int : Integrable Dom (volume.prod volume) := by
      refine (integrable_prod_iff' hDom_meas.aestronglyMeasurable).2 ⟨.of_forall fun u ↦
        (hslice_prod_int u).const_mul (S ((2 * π)⁻¹ • sympRotLIE u)), ?_⟩
      have hcorr_meas : Measurable (fun u : Eucl2d ↦ ∫ z₁ : Eucl2d, ‖VΦ (z₁ - u)‖ * ‖VΨ z₁‖) :=
        (StronglyMeasurable.integral_prod_right (f := fun u z₁ : Eucl2d ↦ ‖VΦ (z₁ - u)‖ * ‖VΨ z₁‖)
          (((VΦ.continuous.norm.comp (continuous_snd.sub continuous_fst)).mul
            (VΨ.continuous.norm.comp continuous_snd)).stronglyMeasurable)).measurable
      have hslice_eq (u : Eucl2d) :
          (∫ z₁ : Eucl2d, ‖Dom (z₁, u)‖) =
            S ((2 * π)⁻¹ • sympRotLIE u) * ∫ z₁ : Eucl2d, ‖VΦ (z₁ - u)‖ * ‖VΨ z₁‖ := by
        simp_rw [show ∀ z₁ : Eucl2d,
            ‖Dom (z₁, u)‖ = S ((2 * π)⁻¹ • sympRotLIE u) * (‖VΦ (z₁ - u)‖ * ‖VΨ z₁‖) from
          fun z₁ ↦ Real.norm_of_nonneg (mul_nonneg (hS_nn _) (by positivity))]
        exact integral_const_mul _ _
      simp_rw [hslice_eq]
      refine (hS_freq_int.const_mul ((2 * π) ^ d * nΨ * nΦ)).mono'
        (hS_freq_meas.mul hcorr_meas).aestronglyMeasurable (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hS_nn _) (integral_nonneg fun _ ↦ by positivity)),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (integral_norm_coherentTransform_mul_shift_le Ψ Φ u)
        (hS_nn _)
    have hpt_F (z₁ u : Eucl2d) : ‖F (z₁, z₁ - u)‖ ≤ Dom (z₁, u) := by
      dsimp only [F, Dom]
      have h1 : ‖⟪VΦ (z₁ - u), weylForm g (Ω z₁) (Ω (z₁ - u)) (VΨ z₁)⟫_ℂ‖ ≤
          ‖weylForm g (Ω z₁) (Ω (z₁ - u))‖ * (‖VΦ (z₁ - u)‖ * ‖VΨ z₁‖) := by
        calc ‖⟪VΦ (z₁ - u), weylForm g (Ω z₁) (Ω (z₁ - u)) (VΨ z₁)⟫_ℂ‖
            ≤ ‖VΦ (z₁ - u)‖ * (‖weylForm g (Ω z₁) (Ω (z₁ - u))‖ * ‖VΨ z₁‖) :=
              (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ = ‖weylForm g (Ω z₁) (Ω (z₁ - u))‖ * (‖VΦ (z₁ - u)‖ * ‖VΨ z₁‖) := by ring
      have h2 : ‖weylForm g (Ω z₁) (Ω (z₁ - u))‖ ≤ S ((2 * π)⁻¹ • sympRotLIE u) := by
        rw [norm_weylForm_coherentState_eq_stft, sub_sub_cancel]
        exact norm_stft_le_sSup hg _ _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hdouble_le : (∫ p : Eucl2d × Eucl2d, ‖F p‖ ∂(volume.prod volume)) ≤
        ∫ p : Eucl2d × Eucl2d, Dom p ∂(volume.prod volume) := by
      rw [integral_prod _ hF_int.norm, integral_prod _ hDom_int]
      have hslice_F_ae := ((integrable_prod_iff hF_int.norm.aestronglyMeasurable).mp hF_int.norm).1
      have hslice_D_ae := ((integrable_prod_iff hDom_int.aestronglyMeasurable).mp hDom_int).1
      refine integral_mono_ae hF_int.norm.integral_prod_left hDom_int.integral_prod_left ?_
      filter_upwards [hslice_F_ae, hslice_D_ae] with z₁ hFz₁ hDz₁
      rw [← integral_sub_left_eq_self (fun z₂ : Eucl2d ↦ ‖F (z₁, z₂)‖) volume z₁]
      exact integral_mono (hFz₁.comp_sub_left z₁) hDz₁ (hpt_F z₁)
    have hDom_eval : (∫ p : Eucl2d × Eucl2d, Dom p ∂(volume.prod volume)) ≤
        ((2 * π) ^ (2 * d) * modulationInfOneNorm Φg g) * ((2 * π) ^ d * nΨ * nΦ) := by
      rw [integral_prod_symm _ hDom_int]
      have hinner_le (u : Eucl2d) :
          (∫ z₁ : Eucl2d, Dom (z₁, u)) ≤
            S ((2 * π)⁻¹ • sympRotLIE u) * ((2 * π) ^ d * nΨ * nΦ) := by
        dsimp only [Dom]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_norm_coherentTransform_mul_shift_le Ψ Φ u)
          (hS_nn _)
      calc (∫ u : Eucl2d, ∫ z₁ : Eucl2d, Dom (z₁, u))
          ≤ ∫ u : Eucl2d, S ((2 * π)⁻¹ • sympRotLIE u) * ((2 * π) ^ d * nΨ * nΦ) :=
            integral_mono hDom_int.integral_prod_right
              (hS_freq_int.mul_const _) hinner_le
        _ = (∫ u : Eucl2d, S ((2 * π)⁻¹ • sympRotLIE u)) * ((2 * π) ^ d * nΨ * nΦ) :=
            integral_mul_const _ _
        _ = ((2 * π) ^ (2 * d) * modulationInfOneNorm Φg g) * ((2 * π) ^ d * nΨ * nΦ) := by
            rw [integral_comp_sympFreq]; rfl
    rw [ContSesqForm.extendVec_apply_coherent_integral]
    change ‖((2 * π) ^ (2 * d) : ℂ)⁻¹ * ∫ p : Eucl2d × Eucl2d, F p ∂(volume.prod volume)‖ ≤ _
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h2pi_2d : (2 * π) ^ (2 * d) ≠ 0 := pow_ne_zero (2 * d) two_pi_pos.ne'
    calc ((2 * π) ^ (2 * d))⁻¹ * ‖∫ p : Eucl2d × Eucl2d, F p ∂(volume.prod volume)‖
        ≤ ((2 * π) ^ (2 * d))⁻¹ * ∫ p : Eucl2d × Eucl2d, ‖F p‖ ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ ((2 * π) ^ (2 * d))⁻¹ * ∫ p : Eucl2d × Eucl2d, Dom p ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_left hdouble_le (by positivity)
      _ ≤ ((2 * π) ^ (2 * d))⁻¹ *
            (((2 * π) ^ (2 * d) * modulationInfOneNorm Φg g) * ((2 * π) ^ d * nΨ * nΦ)) :=
          mul_le_mul_of_nonneg_left hDom_eval (by positivity)
      _ = ((2 * π) ^ d * modulationInfOneNorm Φg g) * nΨ * nΦ := by
          field_simp [h2pi_2d]
      _ ≤ (((2 * π) ^ d * Cw) * modulationInfOneNorm Φ₀ g) * nΨ * nΦ := by
          have h1 : (2 * π) ^ d * modulationInfOneNorm Φg g ≤
              ((2 * π) ^ d * Cw) * modulationInfOneNorm Φ₀ g := by
            nlinarith [pow_pos two_pi_pos d, hmod_le]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_nn,
    ← ENNReal.ofReal_mul (mul_nonneg hC_nn (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hbound_real

/-- Every operator-valued symbol `g ∈ M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)` (with respect to any nonzero
Schwartz window `Φ₀`) has finite `L²(ℝ^d; K)` Weyl form norm `(weylForm g).extendVec.lpNorm < ⊤`. -/
theorem lpNorm_extendVec_weylForm_lt_top
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Φ₀ : 𝓢(Eucl2d, ℂ)} (hΦ₀ : Φ₀ ≠ 0) {g : 𝓢'(Eucl2d, K →L[ℂ] K)}
    (hg : InModulationSpaceInfOne Φ₀ g) :
    (weylForm g).extendVec.lpNorm < ⊤ := by
  obtain ⟨C, _, hbd⟩ := exists_lpNorm_extendVec_weylForm_le_modulationInfOneNorm (K := K) hΦ₀
  exact (hbd g hg).trans_lt ENNReal.ofReal_lt_top

/-- Every operator-valued symbol `g ∈ M_{∞,1}(ℝ^{2d}; K →L[ℂ] K)` also has finite scalar-pair
`L²(ℝ^d)` Weyl form norm `(weylForm g).lpNorm < ⊤`. -/
theorem lpNorm_weylForm_lt_top_of_inModulationSpaceInfOne
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Φ₀ : 𝓢(Eucl2d, ℂ)} (hΦ₀ : Φ₀ ≠ 0) {g : 𝓢'(Eucl2d, K →L[ℂ] K)}
    (hg : InModulationSpaceInfOne Φ₀ g) :
    (weylForm g).lpNorm < ⊤ :=
  (ContSesqForm.lpNorm_le_lpNorm_extendVec (weylForm g)).trans_lt
    (lpNorm_extendVec_weylForm_lt_top hΦ₀ hg)

/-- **Smooth operator-valued Calderón–Vaillancourt theorem**: if `g : ℝ^{2d} → (K →L[ℂ] K)` is of
class `C^{2d+1}` with uniformly bounded derivatives up to order `2d + 1`, then its Weyl
quantization has finite `L²(ℝ^d; K)` form norm
`(weylForm (ofPolyBound g ...)).extendVec.lpNorm < ⊤`. -/
theorem lpNorm_extendVec_weylForm_lt_top_of_contDiff_bounded
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {g : Eucl2d → (K →L[ℂ] K)} (hg_cd : ContDiff ℝ (2 * d + 1) g)
    (hg_bd : ∀ k ≤ 2 * d + 1, ∃ B : ℝ, ∀ w : Eucl2d, ‖iteratedFDeriv ℝ k g w‖ ≤ B) :
    (weylForm (ofPolyBound g hg_cd.continuous
      (let ⟨B, hB⟩ := hg_bd 0 (Nat.zero_le _)
       HasPolyBound.of_bound (C := B) fun w ↦ by
         simpa only [norm_iteratedFDeriv_zero] using hB w))).extendVec.lpNorm < ⊤ := by
  let Φ₀ : 𝓢(Eucl2d, ℂ) := wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0)
  have hΦ₀ : Φ₀ ≠ 0 := wignerSchwartz_hermitePiSchwartz_zero_ne_zero
  exact lpNorm_extendVec_weylForm_lt_top hΦ₀
    (inModulationSpaceInfOne_of_contDiff_bounded Φ₀ hg_cd hg_bd)

/-! ### 3. Infinite-dimensional non-vacuity witness -/

/-- Non-vacuity witness on `ℓ²(ℕ)`: the Gaussian operator symbol
`z ↦ exp(-‖z‖²) • id_{ℓ²(ℕ)}` belongs to `M_{∞,1}(ℝ^{2d}; ℓ²(ℕ) →L[ℂ] ℓ²(ℕ))` and yields a
nonzero `L²(ℝ^d; ℓ²(ℕ))`-bounded Weyl form. -/
theorem lpNorm_extendVec_weylForm_gaussian_l2_witness :
    let K := lp (fun _ : ℕ ↦ ℂ) 2
    let g₀ : 𝓢(Eucl2d, ℂ) := gaussian (V := Eucl2d) (b := (1 : ℂ)) (by norm_num)
    let g : Eucl2d → (K →L[ℂ] K) := fun z ↦ g₀ z • ContinuousLinearMap.id ℂ K
    ∃ (hg_cont : Continuous g) (hg_poly : HasPolyBound g),
      (weylForm (ofPolyBound g hg_cont hg_poly)).extendVec.lpNorm < ⊤ ∧
        (weylForm (ofPolyBound g hg_cont hg_poly)).extendVec.lpNorm ≠ 0 := by
  intro K g₀ g
  let Φ₀ : 𝓢(Eucl2d, ℂ) := wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0)
  have hΦ₀ : Φ₀ ≠ 0 := wignerSchwartz_hermitePiSchwartz_zero_ne_zero
  have hg_cont : Continuous g := g₀.continuous.smul continuous_const
  obtain ⟨B₀, _, hB₀⟩ := g₀.decay 0 0
  have hg_poly : HasPolyBound g := HasPolyBound.of_bound (C := B₀) fun z ↦ by
    dsimp only [g]
    rw [norm_smul]
    have hid : ‖ContinuousLinearMap.id ℂ K‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hg0z : ‖g₀ z‖ ≤ B₀ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hB₀ z
    nlinarith [norm_nonneg (g₀ z), norm_nonneg (ContinuousLinearMap.id ℂ K)]
  refine ⟨hg_cont, hg_poly, ?_, ?_⟩
  · have hmem := inModulationSpaceInfOne_gaussian_op (N := 2 * d) (K := K) Φ₀
    refine lpNorm_extendVec_weylForm_lt_top hΦ₀ ?_
    convert hmem using 1
  · intro hzero
    have hlp0 : (weylForm (ofPolyBound g hg_cont hg_poly)).lpNorm = 0 :=
      le_antisymm (hzero ▸ ContSesqForm.lpNorm_le_lpNorm_extendVec _) (by positivity)
    let ψ₀ := hermitePiSchwartz d 0
    have henorm := (weylForm (ofPolyBound g hg_cont hg_poly)).enorm_apply_le_lpNorm ψ₀ ψ₀
    rw [hlp0, zero_mul, zero_mul, nonpos_iff_eq_zero, eNorm_eq_zero] at henorm
    let e₀ : K := lp.single 2 0 (1 : ℂ)
    have heval := DFunLike.congr_fun henorm e₀
    rw [weylForm_apply, ofPolyBound_apply, zero_apply] at heval
    have hfn : (fun z : Eucl2d ↦ wignerSchwartz ψ₀ ψ₀ z • g z) =
        fun z ↦ (wignerSchwartz ψ₀ ψ₀ z * g₀ z) • ContinuousLinearMap.id ℂ K := by
      funext z; dsimp only [g]; rw [smul_smul]
    rw [hfn, integral_smul_const, smul_apply, ContinuousLinearMap.id_apply] at heval
    have he₀ : e₀ ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg Subtype.val h0) 0
      simp [e₀] at h1
    have hint_zero : ∫ z : Eucl2d, wignerSchwartz ψ₀ ψ₀ z * g₀ z = 0 :=
      (smul_eq_zero.mp heval).resolve_right he₀
    have hreal_fn : (fun z : Eucl2d ↦ wignerSchwartz ψ₀ ψ₀ z * g₀ z) =
        fun z ↦ ((((Real.pi ^ d)⁻¹ * Real.exp (-2 * ‖z‖ ^ 2) : ℝ)) : ℂ) := by
      funext z
      rw [wignerSchwartz_hermitePiSchwartz_zero, gaussian_apply]
      have hexp : Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (-(1 : ℂ) * (‖z‖ : ℂ) ^ 2) =
          ((Real.exp (-2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
      calc ((Real.pi ^ d : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (-(1 : ℂ) * (‖z‖ : ℂ) ^ 2)
          = ((Real.pi ^ d : ℝ) : ℂ)⁻¹ *
              (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (-(1 : ℂ) * (‖z‖ : ℂ) ^ 2)) :=
            mul_assoc _ _ _
        _ = ((((Real.pi ^ d)⁻¹ * Real.exp (-2 * ‖z‖ ^ 2) : ℝ)) : ℂ) := by
            rw [hexp, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [hreal_fn, integral_complex_ofReal, Complex.ofReal_eq_zero] at hint_zero
    let hr : Eucl2d → ℝ := fun z ↦ (Real.pi ^ d)⁻¹ * Real.exp (-2 * ‖z‖ ^ 2)
    have hhr_int : Integrable hr volume := by
      have hp : Integrable (fun z : Eucl2d ↦ wignerSchwartz ψ₀ ψ₀ z * g₀ z) volume :=
        (pairing (ContinuousLinearMap.mul ℝ ℂ) (wignerSchwartz ψ₀ ψ₀) g₀).integrable
      rw [hreal_fn] at hp
      exact (Complex.reCLM.integrable_comp hp).congr
        (.of_forall fun z ↦ by dsimp only [Function.comp_apply, hr]; exact Complex.ofReal_re _)
    have hhr_nn : ∀ z, 0 ≤ hr z := fun _ ↦ by dsimp only [hr]; positivity
    have hhr_cont : Continuous hr :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
    have h0 := congrFun ((hhr_cont.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hhr_nn hhr_int).mp hint_zero)) 0
    dsimp only [hr] at h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, Pi.zero_apply, inv_eq_zero, pow_eq_zero_iff'] at h0
    exact Real.pi_ne_zero h0.1

end CalderonVaillancourt

end TemperedDistribution
