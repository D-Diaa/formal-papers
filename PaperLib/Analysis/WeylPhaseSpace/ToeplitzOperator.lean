/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.HarmonicOscillator
public import PaperLib.Analysis.UnboundedOperator.NelsonCommutator

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Phase-Space Toeplitz Operators and Essential Self-Adjointness

Defines `PhaseSpace.toeplitzPMap a` on `L²(ℝ^d; K)` with Schwartz domain `schwartzSubmodule d K`
for continuous symbols `a : ℝ^{2d} → (K →L[ℂ] K)` of at most quadratic growth, proves formal
self-adjointness and a second-order harmonic-oscillator bound, and proves essential
self-adjointness via Nelson's commutator theorem for `C^1` self-adjoint symbols satisfying
`‖a z‖ ≤ C₀ (1 + ‖z‖²)` and `‖Df(z)‖ ≤ C₁ (1 + ‖z‖)`.

## Main declarations

`PhaseSpace.memLp_symbol_coherentTransform`, `PhaseSpace.toeplitzOpLp`,
`PhaseSpace.toeplitzOpLp_def`, `PhaseSpace.toeplitzOpLp_add`, `PhaseSpace.toeplitzOpLp_smul`,
`PhaseSpace.toeplitzPMap`, `PhaseSpace.toeplitzPMap_domain`,
`PhaseSpace.toLp_mem_toeplitzPMap_domain`, `PhaseSpace.toeplitzPMap_apply`,
`PhaseSpace.dense_toeplitzPMap_domain`, `PhaseSpace.inner_toeplitzPMap`,
`PhaseSpace.isFormalAdjoint_toeplitzPMap`, `PhaseSpace.norm_toeplitzPMap_le`,
`PhaseSpace.isEssentiallySelfAdjoint_toeplitzPMap`,
`PhaseSpace.isSelfAdjoint_toeplitzPMap_closure`,
`PhaseSpace.isEssentiallySelfAdjoint_toeplitzPMap_one_add_norm_sq`,
`PhaseSpace.exists_toeplitzPMap_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace LineDeriv LinearPMap
  NNReal SchwartzMap

namespace PhaseSpace

open SchwartzMap

/-! ### 1. Toeplitz operator on Schwartz functions, symmetry, and harmonic-oscillator bound -/

section ToeplitzBasic

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private lemma two_pi_inv_coe (d : ℕ) : ((2 * π) ^ d : ℂ)⁻¹ = ((((2 * π) ^ d)⁻¹ : ℝ) : ℂ) := by
  push_cast; rfl

private lemma conj_two_pi_pow_inv (d : ℕ) :
    (starRingEnd ℂ) (((2 * π) ^ d : ℂ)⁻¹) = ((2 * π) ^ d : ℂ)⁻¹ := by
  rw [two_pi_inv_coe, Complex.conj_ofReal]

private lemma integrable_pow_mul_norm_mul_norm [NormedSpace ℂ K] (Φ Ψ : 𝓢(Eucl2d, K)) (k : ℕ) :
    Integrable (fun z : Eucl2d ↦ ‖z‖ ^ k * ‖Φ z‖ * ‖Ψ z‖) volume := by
  refine ((Φ.integrable_pow_mul volume k).const_mul (SchwartzMap.seminorm ℂ 0 0 Ψ)).mono'
    (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : ‖Ψ z‖ ≤ SchwartzMap.seminorm ℂ 0 0 Ψ := by simpa using Ψ.le_seminorm ℂ 0 0 z
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

private lemma integrable_sq_norm_schwartz [NormedSpace ℂ K] (G : 𝓢(Eucl2d, K)) :
    Integrable (fun z : Eucl2d ↦ ‖G z‖ ^ 2) volume :=
  (integrable_pow_mul_norm_mul_norm G G 0).congr (.of_forall fun z ↦ by simp [← sq])

private lemma integrable_pow_mul_sq_norm [NormedSpace ℂ K] (F : 𝓢(Eucl2d, K)) (k : ℕ) :
    Integrable (fun z : Eucl2d ↦ ‖z‖ ^ k * ‖F z‖ ^ 2) volume :=
  (integrable_pow_mul_norm_mul_norm F F k).congr (.of_forall fun z ↦ by ring)

private lemma norm_inner_symbol_le [InnerProductSpace ℂ K] {a : Eucl2d → (K →L[ℂ] K)} {C₀ : ℝ}
    (hbd : ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (z : Eucl2d) (u v : K) :
    ‖⟪u, a z v⟫_ℂ‖ ≤ C₀ * (1 + ‖z‖ ^ 2) * ‖u‖ * ‖v‖ :=
  (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm
    (a z) v).trans (mul_le_mul_of_nonneg_right (hbd z) (norm_nonneg _)))
    (norm_nonneg _)).trans_eq (by ring))

private lemma integrable_inner_symbol [InnerProductSpace ℂ K] (a : Eucl2d → (K →L[ℂ] K))
    (hcont : Continuous a) (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    (G₁ G₂ : 𝓢(Eucl2d, K)) : Integrable (fun z : Eucl2d ↦ ⟪G₁ z, a z (G₂ z)⟫_ℂ) volume := by
  obtain ⟨C₀, _, hbd⟩ := hbound
  refine (((integrable_pow_mul_norm_mul_norm G₁ G₂ 0).add
    (integrable_pow_mul_norm_mul_norm G₁ G₂ 2)).const_mul C₀).mono'
    (G₁.continuous.inner (hcont.clm_apply G₂.continuous)).aestronglyMeasurable
    (.of_forall fun z ↦ (norm_inner_symbol_le hbd z _ _).trans_eq
      (by simp only [Pi.add_apply, pow_zero, one_mul]; ring))

private lemma integral_re_eq_ofReal {f : Eucl2d → ℂ} {g : Eucl2d → ℝ}
    (hf : Integrable f volume) (hfg : ∀ z, (f z).re = g z) : (∫ z, f z).re = ∫ z, g z := by
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf]
  exact integral_congr_ae (.of_forall fun z ↦ by simpa [Complex.reCLM_apply] using hfg z)

private lemma integral_im_eq_zero_of_im_zero {f : Eucl2d → ℂ}
    (hf : Integrable f volume) (him : ∀ z, (f z).im = 0) : (∫ z, f z).im = 0 := by
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hf, integral_congr_ae
    (.of_forall fun z ↦ by simpa [Complex.imCLM_apply] using him z), integral_zero]

/-- For a continuous symbol `a : ℝ^{2d} → (K →L[ℂ] K)` with at most quadratic growth and
`Ψ : 𝓢(ℝ^d, K)`, `z ↦ a z (coherentTransform d K Ψ z)` lies in `L²(ℝ^{2d}; K)`. -/
theorem memLp_symbol_coherentTransform [NormedSpace ℂ K] (a : Eucl2d → (K →L[ℂ] K))
    (hcont : Continuous a) (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    (Ψ : 𝓢(Eucl, K)) :
    MemLp (fun z ↦ a z (coherentTransform d K Ψ z)) 2 (volume : Measure Eucl2d) := by
  let F := coherentTransform d K Ψ
  rw [memLp_two_iff_integrable_sq_norm (hcont.clm_apply F.continuous).aestronglyMeasurable]
  obtain ⟨C₀, _, hbd⟩ := hbound
  refine ((((integrable_sq_norm_schwartz F).add ((integrable_pow_mul_sq_norm F 2).const_mul 2)
      ).add (integrable_pow_mul_sq_norm F 4)).const_mul (C₀ ^ 2)).mono'
    ((hcont.clm_apply F.continuous).norm.pow 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := (ContinuousLinearMap.le_opNorm (a z) (F z)).trans
    (mul_le_mul_of_nonneg_right (hbd z) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by simp only [Pi.add_apply]; ring)

private lemma toLp_injective [NormedSpace ℂ K] :
    Function.Injective (fun Ψ : 𝓢(Eucl, K) ↦ Ψ.toLp 2 (volume : Measure Eucl)) := fun Φ Ψ h ↦ by
  have h' : Φ.toLp 2 (volume : Measure Eucl) = Ψ.toLp 2 (volume : Measure Eucl) := h
  exact DFunLike.coe_injective ((Φ.continuous.ae_eq_iff_eq volume Ψ.continuous).mp
    ((Φ.coeFn_toLp 2 volume).symm.trans (h' ▸ Ψ.coeFn_toLp 2 volume)))

private def schwartzEquivSubmodule [NormedSpace ℂ K] : 𝓢(Eucl, K) ≃ₗ[ℂ] schwartzSubmodule d K :=
  LinearEquiv.ofInjective
    (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure Eucl)).toLinearMap toLp_injective

private lemma norm_sq_toLp_eq_integral [InnerProductSpace ℂ K] {f : Eucl2d → K}
    (hf : MemLp f 2 (volume : Measure Eucl2d)) : ‖hf.toLp f‖ ^ 2 = ∫ z : Eucl2d, ‖f z‖ ^ 2 := by
  have hint : Integrable (fun z : Eucl2d ↦ ⟪f z, f z⟫_ℂ) volume :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mono'
      (hf.aestronglyMeasurable.inner hf.aestronglyMeasurable)
      (.of_forall fun z ↦ by simpa only [← sq] using norm_inner_le_norm (f z) (f z))
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
    integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with z hz; rw [hz])]
  exact integral_re_eq_ofReal hint fun z ↦ by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma norm_toLp_le_harmonicOscillator [InnerProductSpace ℂ K] (Ψ : 𝓢(Eucl, K)) :
    ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ≤
      ‖(harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)‖ := by
  let u := Ψ.toLp 2 (volume : Measure Eucl)
  let Hu := (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)
  have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ‖Hu‖ := by
    have hnn : 0 ≤ ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [sum_norm_sq_toLp_annihilOpCLM Ψ, hnn,
      (Complex.re_le_norm ⟪u, Hu⟫_ℂ).trans (norm_inner_le_norm u Hu)]
  exact (eq_or_lt_of_le (norm_nonneg u)).elim (fun h0 ↦ h0 ▸ norm_nonneg _)
    (fun hpos ↦ le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos)

private noncomputable def phaseComplexCoord (j : Fin d) (z : Eucl2d) : ℂ :=
  ((phaseCoordCLE d z).1 j : ℂ) + Complex.I * ((phaseCoordCLE d z).2 j : ℂ)

private lemma star_phaseComplexCoord (j : Fin d) (z : Eucl2d) : star (phaseComplexCoord j z) =
    ((phaseCoordCLE d z).1 j : ℂ) - Complex.I * ((phaseCoordCLE d z).2 j : ℂ) := by
  simp [phaseComplexCoord, sub_eq_add_neg]

private lemma norm_sq_eucl2d_eq_sum_phaseComplexCoord (z : Eucl2d) :
    ‖z‖ ^ 2 = ∑ j : Fin d, ‖phaseComplexCoord j z‖ ^ 2 := by
  rw [norm_sq_phaseCoordCLE, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, phaseComplexCoord, Complex.normSq_apply]
  simp [sq, Real.norm_eq_abs]

private lemma norm_phaseComplexCoord_le (j : Fin d) (z : Eucl2d) :
    ‖phaseComplexCoord j z‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) (by
    rw [norm_sq_eucl2d_eq_sum_phaseComplexCoord]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖phaseComplexCoord i z‖) (Finset.mem_univ j))

private lemma norm_sq_mul_coherentTransform [NormedSpace ℂ K] (Ψ : 𝓢(Eucl, K)) (z : Eucl2d) :
    ‖z‖ ^ 2 * ‖coherentTransform d K Ψ z‖ ^ 2 =
      ∑ k : Fin d, ‖coherentTransform d K (createOpCLM k Ψ) z‖ ^ 2 := by
  rw [norm_sq_eucl2d_eq_sum_phaseComplexCoord z, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coherentTransform_createOpCLM, ← star_phaseComplexCoord, norm_smul, norm_neg, norm_star,
      mul_pow]

variable [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The `L²` action `V_Ω^* (a · V_Ω Ψ)` of the Toeplitz operator on a Schwartz function `Ψ`. -/
def toeplitzOpLp (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Ψ : 𝓢(Eucl, K)) :
    Lp K 2 (volume : Measure Eucl) :=
  (coherentTransformLp d K).toContinuousLinearMap.adjoint (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) •
    (memLp_symbol_coherentTransform a hcont hbound Ψ).toLp
      (fun z ↦ a z (coherentTransform d K Ψ z)))

/-- Definitional expansion of `PhaseSpace.toeplitzOpLp`. -/
theorem toeplitzOpLp_def (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Ψ : 𝓢(Eucl, K)) :
    toeplitzOpLp a hcont hbound Ψ = (coherentTransformLp d K).toContinuousLinearMap.adjoint
      (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) •
        (memLp_symbol_coherentTransform a hcont hbound Ψ).toLp
          (fun z ↦ a z (coherentTransform d K Ψ z))) := by rfl

/-- Additivity of `PhaseSpace.toeplitzOpLp` in the Schwartz argument. -/
theorem toeplitzOpLp_add (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Φ Ψ : 𝓢(Eucl, K)) :
    toeplitzOpLp a hcont hbound (Φ + Ψ) =
      toeplitzOpLp a hcont hbound Φ + toeplitzOpLp a hcont hbound Ψ := by
  let U := (coherentTransformLp d K).toContinuousLinearMap.adjoint
  let g (X : 𝓢(Eucl, K)) := (memLp_symbol_coherentTransform a hcont hbound X).toLp
    (fun z ↦ a z (coherentTransform d K X z))
  have hLp : g (Φ + Ψ) = g Φ + g Ψ := Lp.ext <| by
    filter_upwards [(memLp_symbol_coherentTransform a hcont hbound (Φ + Ψ)).coeFn_toLp,
      Lp.coeFn_add (g Φ) (g Ψ), (memLp_symbol_coherentTransform a hcont hbound Φ).coeFn_toLp,
      (memLp_symbol_coherentTransform a hcont hbound Ψ).coeFn_toLp] with z h12 hadd h1 h2
    simp only [Pi.add_apply] at hadd ⊢; rw [h12, hadd, h1, h2, map_add, add_apply, map_add]
  simp only [toeplitzOpLp_def]
  change U (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • g (Φ + Ψ)) =
    U (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • g Φ) + U (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • g Ψ)
  rw [hLp, smul_add, U.map_add]

/-- Complex linearity of `PhaseSpace.toeplitzOpLp` with respect to scalar multiplication. -/
theorem toeplitzOpLp_smul (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (c : ℂ) (Ψ : 𝓢(Eucl, K)) :
    toeplitzOpLp a hcont hbound (c • Ψ) = c • toeplitzOpLp a hcont hbound Ψ := by
  let U := (coherentTransformLp d K).toContinuousLinearMap.adjoint
  let g (X : 𝓢(Eucl, K)) := (memLp_symbol_coherentTransform a hcont hbound X).toLp
    (fun z ↦ a z (coherentTransform d K X z))
  have hLp : g (c • Ψ) = c • g Ψ := Lp.ext <| by
    filter_upwards [(memLp_symbol_coherentTransform a hcont hbound (c • Ψ)).coeFn_toLp,
      Lp.coeFn_smul c (g Ψ),
      (memLp_symbol_coherentTransform a hcont hbound Ψ).coeFn_toLp] with z hc hsm h1
    simp only [Pi.smul_apply] at hsm ⊢; rw [hc, hsm, h1, map_smul, smul_apply, map_smul]
  simp only [toeplitzOpLp_def]
  change U (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • g (c • Ψ)) =
    c • U (((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • g Ψ)
  rw [hLp, smul_comm ((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) c, U.map_smul]

/-- The phase-space Toeplitz operator `T_a` as an unbounded partial linear map on `L²(ℝ^d; K)`
with domain `schwartzSubmodule d K`. -/
def toeplitzPMap (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    Lp K 2 (volume : Measure Eucl) →ₗ.[ℂ] Lp K 2 (volume : Measure Eucl) where
  domain := schwartzSubmodule d K
  toFun :=
    { toFun := fun x ↦ toeplitzOpLp a hcont hbound (schwartzEquivSubmodule.symm x)
      map_add' := fun x y ↦ by rw [map_add, toeplitzOpLp_add]
      map_smul' := fun c x ↦ by rw [map_smul, RingHom.id_apply, toeplitzOpLp_smul] }

/-- Domain of `PhaseSpace.toeplitzPMap`. -/
@[simp, grind =]
theorem toeplitzPMap_domain (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    (toeplitzPMap a hcont hbound).domain = schwartzSubmodule d K := by rfl

/-- Every embedded Schwartz function belongs to the domain of `PhaseSpace.toeplitzPMap`. -/
theorem toLp_mem_toeplitzPMap_domain (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Ψ : 𝓢(Eucl, K)) :
    Ψ.toLp 2 (volume : Measure Eucl) ∈ (toeplitzPMap a hcont hbound).domain := by
  rw [toeplitzPMap_domain]; exact ⟨Ψ, rfl⟩

/-- Evaluation of `PhaseSpace.toeplitzPMap` on embedded Schwartz functions. -/
@[simp, grind =]
theorem toeplitzPMap_apply (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Ψ : 𝓢(Eucl, K))
    {hΨ : Ψ.toLp 2 (volume : Measure Eucl) ∈ (toeplitzPMap a hcont hbound).domain} :
    toeplitzPMap a hcont hbound ⟨Ψ.toLp 2 volume, hΨ⟩ = toeplitzOpLp a hcont hbound Ψ := by
  change toeplitzOpLp a hcont hbound (schwartzEquivSubmodule.symm (schwartzEquivSubmodule Ψ)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The domain of `PhaseSpace.toeplitzPMap` is norm-dense in `Lp K 2 volume`. -/
theorem dense_toeplitzPMap_domain (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    Dense ((toeplitzPMap a hcont hbound).domain : Set (Lp K 2 (volume : Measure Eucl))) := by
  rw [toeplitzPMap_domain]; exact dense_schwartzSubmodule d K

/-- Inner product representation of `PhaseSpace.toeplitzOpLp`:
`⟪Φ, T_a Ψ⟫_{L²} = (2π)^{-d} ∫ ⟪V_Ω Φ(z), a(z) V_Ω Ψ(z)⟫ dz`. -/
theorem inner_toeplitzPMap (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (Φ Ψ : 𝓢(Eucl, K)) :
    ⟪Φ.toLp 2 (volume : Measure Eucl), toeplitzOpLp a hcont hbound Ψ⟫_ℂ =
      ((2 * π) ^ d : ℂ)⁻¹ * ∫ z : Eucl2d,
        ⟪coherentTransform d K Φ z, a z (coherentTransform d K Ψ z)⟫_ℂ := by
  let c : ℝ := (Real.sqrt ((2 * π) ^ d))⁻¹
  let hmem := memLp_symbol_coherentTransform a hcont hbound Ψ
  rw [toeplitzOpLp_def, ContinuousLinearMap.adjoint_inner_right]
  change ⟪coherentTransformLp d K (Φ.toLp 2 volume),
      c • hmem.toLp (fun z ↦ a z (coherentTransform d K Ψ z))⟫_ℂ = _
  rw [coherentTransformLp_toLp, RCLike.real_smul_eq_coe_smul (K := ℂ) c,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, ← mul_assoc]
  change ((c : ℂ) * (c : ℂ)) * _ = _
  rw [show (c : ℂ) * (c : ℂ) = ((2 * π) ^ d : ℂ)⁻¹ by
    rw [← Complex.ofReal_mul, ← sq, show c ^ 2 = ((2 * π) ^ d)⁻¹ by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt (pow_pos Real.two_pi_pos d).le]]; push_cast; rfl,
    L2.inner_def]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [(coherentTransform d K Φ).coeFn_toLp 2 volume, hmem.coeFn_toLp] with z h1 h2
  rw [h1, h2]

private lemma inner_toeplitzOpLp_left (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (hsa : ∀ z, IsSelfAdjoint (a z))
    (Φ Ψ : 𝓢(Eucl, K)) :
    ⟪toeplitzOpLp a hcont hbound Φ, Ψ.toLp 2 (volume : Measure Eucl)⟫_ℂ =
      ((2 * π) ^ d : ℂ)⁻¹ * ∫ z : Eucl2d,
        ⟪coherentTransform d K Φ z, a z (coherentTransform d K Ψ z)⟫_ℂ := by
  rw [← inner_conj_symm, inner_toeplitzPMap, map_mul, ← integral_conj, conj_two_pi_pow_inv]
  congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [inner_conj_symm]
  exact (hsa z).isSymmetric (coherentTransform d K Φ z) (coherentTransform d K Ψ z)

/-- Formal self-adjointness of `PhaseSpace.toeplitzPMap a` when `a z` is
pointwise self-adjoint. -/
theorem isFormalAdjoint_toeplitzPMap (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (hsa : ∀ z, IsSelfAdjoint (a z)) :
    (toeplitzPMap a hcont hbound).IsFormalAdjoint (toeplitzPMap a hcont hbound) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [toeplitzPMap_domain] at hx hy
  obtain ⟨Φ, rfl⟩ := (mem_schwartzSubmodule_iff _).mp hx
  obtain ⟨Ψ, rfl⟩ := (mem_schwartzSubmodule_iff _).mp hy
  rw [toeplitzPMap_apply, toeplitzPMap_apply, inner_toeplitzOpLp_left a hcont hbound hsa Φ Ψ,
    inner_toeplitzPMap]

private lemma integral_norm_sq_coherentTransform (Φ : 𝓢(Eucl, K)) :
    ((2 * π) ^ d)⁻¹ * ∫ z : Eucl2d, ‖coherentTransform d K Φ z‖ ^ 2 =
      ‖Φ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  have h := congrArg Complex.re (integral_inner_coherentTransform Φ Φ)
  let F := coherentTransform d K Φ
  have hint : Integrable (fun z : Eucl2d ↦ ⟪F z, F z⟫_ℂ) volume :=
    (integrable_pow_mul_norm_mul_norm F F 0).mono' (by fun_prop)
      (.of_forall fun z ↦ by simpa only [pow_zero, one_mul] using norm_inner_le_norm (F z) (F z))
  rw [two_pi_inv_coe, Complex.re_ofReal_mul, integral_re_eq_ofReal hint fun z ↦ by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]] at h
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]; exact h

private lemma integral_sum_coherentTransform {ι : Type*} (s : Finset ι) (Φ : ι → 𝓢(Eucl, K)) :
    ((2 * π) ^ d)⁻¹ * ∫ z : Eucl2d, ∑ i ∈ s, ‖coherentTransform d K (Φ i) z‖ ^ 2 =
      ∑ i ∈ s, ‖(Φ i).toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_sq_norm_schwartz _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ integral_norm_sq_coherentTransform (Φ i)

/-- Second-order relative operator bound of `PhaseSpace.toeplitzPMap a` against the quantum
harmonic oscillator on `schwartzSubmodule d K`. -/
theorem norm_toeplitzPMap_le (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    ∃ C : ℝ, ∀ Ψ : 𝓢(Eucl, K), ‖toeplitzOpLp a hcont hbound Ψ‖ ≤
      C * ‖(harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := hbound; refine ⟨2 * C₀ * (2 * (d : ℝ) + 3), fun Ψ ↦ ?_⟩
  let F := coherentTransform d K Ψ
  let hmem := memLp_symbol_coherentTransform a hcont ⟨C₀, hC₀, hbd⟩ Ψ
  have hsq_top : ‖toeplitzOpLp a hcont ⟨C₀, hC₀, hbd⟩ Ψ‖ ^ 2 ≤
      ((2 * π) ^ d)⁻¹ * ∫ z : Eucl2d, ‖a z (F z)‖ ^ 2 := by
    have hU : ‖(coherentTransformLp d K).toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact (coherentTransformLp d K).norm_toContinuousLinearMap_le
    have htop : ‖toeplitzOpLp a hcont ⟨C₀, hC₀, hbd⟩ Ψ‖ ≤
        ((Real.sqrt ((2 * π) ^ d))⁻¹) * ‖hmem.toLp (fun z ↦ a z (F z))‖ := by
      rw [toeplitzOpLp_def]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU
        ).trans (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htop 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt (pow_pos Real.two_pi_pos d).le,
      norm_sq_toLp_eq_integral hmem] at h1
  have hint_le : ∫ z, ‖a z (F z)‖ ^ 2 ≤
      2 * C₀ ^ 2 * ((∫ z, ‖F z‖ ^ 2) + ∫ z, ‖z‖ ^ 4 * ‖F z‖ ^ 2) := by
    rw [← integral_add (integrable_sq_norm_schwartz F) (integrable_pow_mul_sq_norm F 4),
      ← integral_const_mul]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm
      (hcont.clm_apply F.continuous).aestronglyMeasurable).mp hmem)
      (((integrable_sq_norm_schwartz F).add (integrable_pow_mul_sq_norm F 4)).const_mul _)
      fun z ↦ ?_
    have h1 := (ContinuousLinearMap.le_opNorm (a z) (F z)).trans
      (mul_le_mul_of_nonneg_right (hbd z) (norm_nonneg _))
    have hsq1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 4) := by nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
    calc ‖a z (F z)‖ ^ 2
        ≤ (C₀ * (1 + ‖z‖ ^ 2) * ‖F z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ C₀ ^ 2 * (2 * (1 + ‖z‖ ^ 4)) * ‖F z‖ ^ 2 := by rw [mul_pow, mul_pow]; gcongr
      _ = 2 * C₀ ^ 2 * (‖F z‖ ^ 2 + ‖z‖ ^ 4 * ‖F z‖ ^ 2) := by ring
  let Nnorm := ‖(harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)‖
  have hz4_int : ((2 * π) ^ d)⁻¹ * ∫ z, ‖z‖ ^ 4 * ‖F z‖ ^ 2 ≤
      (2 * (d : ℝ) + 2) ^ 2 * Nnorm ^ 2 := by
    rw [show (fun z : Eucl2d ↦ ‖z‖ ^ 4 * ‖F z‖ ^ 2) = fun z ↦ ∑ j : Fin d, ∑ k : Fin d,
        ‖coherentTransform d K (createOpCLM k (createOpCLM j Ψ)) z‖ ^ 2 from funext fun z ↦ by
      rw [show ‖z‖ ^ 4 * ‖F z‖ ^ 2 = ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖F z‖ ^ 2) by ring,
        norm_sq_mul_coherentTransform Ψ z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ norm_sq_mul_coherentTransform (createOpCLM j Ψ) z,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_sq_norm_schwartz _, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ integral_sum_coherentTransform Finset.univ
      (fun k ↦ createOpCLM k (createOpCLM j Ψ))).trans_le
      (sum_norm_sq_toLp_createOpCLM_createOpCLM_le Ψ)
  have hF0 : ((2 * π) ^ d)⁻¹ * ∫ z, ‖F z‖ ^ 2 ≤ Nnorm ^ 2 :=
    (integral_norm_sq_coherentTransform Ψ).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_le_harmonicOscillator Ψ) 2)
  have hconst : 2 * C₀ ^ 2 * (1 + (2 * (d : ℝ) + 2) ^ 2) ≤ (2 * C₀ * (2 * (d : ℝ) + 3)) ^ 2 := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith only [hd, sq_nonneg C₀]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [mul_pow]
    calc ‖toeplitzOpLp a hcont ⟨C₀, hC₀, hbd⟩ Ψ‖ ^ 2
        ≤ ((2 * π) ^ d)⁻¹ * ∫ z, ‖a z (F z)‖ ^ 2 := hsq_top
      _ ≤ 2 * C₀ ^ 2 * (((2 * π) ^ d)⁻¹ * (∫ z, ‖F z‖ ^ 2) +
            ((2 * π) ^ d)⁻¹ * ∫ z, ‖z‖ ^ 4 * ‖F z‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
      _ ≤ 2 * C₀ ^ 2 * ((1 + (2 * (d : ℝ) + 2) ^ 2) * Nnorm ^ 2) :=
          mul_le_mul_of_nonneg_left ((add_le_add hF0 hz4_int).trans_eq (by ring)) (by positivity)
      _ ≤ (2 * C₀ * (2 * (d : ℝ) + 3)) ^ 2 * Nnorm ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hconst (sq_nonneg _))

end ToeplitzBasic

/-! ### 2. Commutator estimate and essential self-adjointness via Nelson's theorem -/

section EssentialSelfAdjointness

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private noncomputable def phasePosUnit (j : Fin d) : Eucl2d :=
  (phaseCoordCLE d).symm (EuclideanSpace.single j (1 : ℝ), 0)

private noncomputable def phaseMomUnit (j : Fin d) : Eucl2d :=
  (phaseCoordCLE d).symm (0, EuclideanSpace.single j (1 : ℝ))

private lemma norm_phaseUnit {x ξ : Eucl} (h : ‖x‖ ^ 2 + ‖ξ‖ ^ 2 = 1) :
    ‖(phaseCoordCLE d).symm (x, ξ)‖ = 1 := by
  have hsq : ‖(phaseCoordCLE d).symm (x, ξ)‖ ^ 2 = 1 := by
    rwa [norm_sq_phaseCoordCLE, ContinuousLinearEquiv.apply_symm_apply]
  nlinarith only [norm_nonneg ((phaseCoordCLE d).symm (x, ξ)), hsq]

private noncomputable def conjPhaseCoordCLM (j : Fin d) : Eucl2d →L[ℝ] ℂ :=
  let projX : Eucl2d →L[ℝ] ℝ := (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (phaseCoordCLE d).toContinuousLinearMap)
  let projXi : Eucl2d →L[ℝ] ℝ := (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (phaseCoordCLE d).toContinuousLinearMap)
  Complex.ofRealCLM.comp projX - (Complex.I • Complex.ofRealCLM).comp projXi

private lemma conjPhaseCoordCLM_apply (j : Fin d) (z : Eucl2d) :
    conjPhaseCoordCLM j z = star (phaseComplexCoord j z) := by
  have hpx (u : Eucl) : EuclideanSpace.proj j u = u.ofLp j := rfl
  simp only [conjPhaseCoordCLM, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    hpx, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, star_phaseComplexCoord]

private lemma inner_self_im_zero [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : IsSelfAdjoint T) (u : K) : (⟪u, T u⟫_ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, inner_conj_symm]; exact hT.isSymmetric u u

private lemma integrable_conjPhaseCoord_mul_inner [InnerProductSpace ℂ K]
    (a : Eucl2d → (K →L[ℂ] K)) (hcont : Continuous a)
    (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) (j : Fin d) (G₁ G₂ : 𝓢(Eucl2d, K)) :
    Integrable (fun z : Eucl2d ↦ conjPhaseCoordCLM j z * ⟪G₁ z, a z (G₂ z)⟫_ℂ) volume := by
  obtain ⟨C₀, _, hbd⟩ := hbound
  refine (((integrable_pow_mul_norm_mul_norm G₁ G₂ 1).add
    (integrable_pow_mul_norm_mul_norm G₁ G₂ 3)).const_mul C₀).mono'
    ((conjPhaseCoordCLM j).continuous.mul (G₁.continuous.inner
      (hcont.clm_apply G₂.continuous))).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [norm_mul, conjPhaseCoordCLM_apply, norm_star]
  exact (mul_le_mul (norm_phaseComplexCoord_le j z) (norm_inner_symbol_le hbd z _ _)
    (norm_nonneg _) (norm_nonneg z)).trans_eq (by simp only [Pi.add_apply]; ring)

private lemma integrable_conjPhaseCoord_mul_fderiv [InnerProductSpace ℂ K]
    (a : Eucl2d → (K →L[ℂ] K)) (hcd : ContDiff ℝ 1 a)
    (hb1 : ∃ C₁ ≥ 0, ∀ z, ‖fderiv ℝ a z‖ ≤ C₁ * (1 + ‖z‖)) (j : Fin d) (v : Eucl2d)
    (F : 𝓢(Eucl2d, K)) :
    Integrable (fun z ↦ conjPhaseCoordCLM j z * ⟪F z, fderiv ℝ a z v (F z)⟫_ℂ) volume := by
  obtain ⟨C₁, _, hbd1⟩ := hb1
  refine (((integrable_pow_mul_sq_norm F 1).add (integrable_pow_mul_sq_norm F 2)).const_mul
    (C₁ * ‖v‖)).mono' ((conjPhaseCoordCLM j).continuous.mul (F.continuous.inner
      (((hcd.continuous_fderiv (by decide)).clm_apply continuous_const).clm_apply
        F.continuous))).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [norm_mul, conjPhaseCoordCLM_apply, norm_star]
  have hin : ‖⟪F z, fderiv ℝ a z v (F z)⟫_ℂ‖ ≤ C₁ * (1 + ‖z‖) * ‖v‖ * ‖F z‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _
      ).trans (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbd1 z) (norm_nonneg _))) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring))
  exact (mul_le_mul (norm_phaseComplexCoord_le j z) hin (norm_nonneg _) (norm_nonneg z)).trans_eq
    (by simp only [Pi.add_apply]; ring)

private lemma clm_apply_hasFDerivAt [NormedSpace ℂ K] (a : Eucl2d → (K →L[ℂ] K)) (F : Eucl2d → K)
    (ha : Differentiable ℝ a) (hF : Differentiable ℝ F) (z v : Eucl2d) :
    DifferentiableAt ℝ (fun y ↦ a y (F y)) z ∧
      fderiv ℝ (fun y ↦ a y (F y)) z v = a z (fderiv ℝ F z v) + fderiv ℝ a z v (F z) := by
  have hbil : IsBoundedBilinearMap ℝ (fun p : (K →L[ℂ] K) × K ↦ p.1 p.2) :=
    { add_left := fun _ _ _ ↦ rfl, smul_left := fun _ _ _ ↦ rfl
      add_right := fun x y₁ y₂ ↦ x.map_add y₁ y₂
      smul_right := fun r x y ↦ x.map_smul_of_tower r y
      bound := ⟨1, zero_lt_one, fun x y ↦ by simpa using x.le_opNorm y⟩ }
  have h1 := (hbil.hasFDerivAt (a z, F z)).comp z ((ha z).hasFDerivAt.prodMk (hF z).hasFDerivAt)
  have h2 : HasFDerivAt (fun y ↦ a y (F y)) _ z := h1
  exact ⟨h2.differentiableAt, by rw [h2.fderiv]; simp⟩

variable [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma commutator_term_bound (a : Eucl2d → (K →L[ℂ] K)) (hsa : ∀ z, IsSelfAdjoint (a z))
    (hcd : ContDiff ℝ 1 a) (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hbd1 : ∀ z, ‖fderiv ℝ a z‖ ≤ C₁ * (1 + ‖z‖))
    (j : Fin d) (Ψ : 𝓢(Eucl, K)) :
    |(∫ z : Eucl2d, ⟪coherentTransform d K Ψ z,
        a z (coherentTransform d K (createOpCLM j (annihilOpCLM j Ψ)) z)⟫_ℂ).im| ≤
      2 * C₁ * ∫ z : Eucl2d, (1 + 2 * ‖z‖ ^ 2) * ‖coherentTransform d K Ψ z‖ ^ 2 := by
  let F := coherentTransform d K Ψ; let g : Eucl2d → ℂ := fun z ↦ ⟪F z, a z (F z)⟫_ℂ
  let ej := phasePosUnit j; let fj := phaseMomUnit j
  let Da : Eucl2d → (K →L[ℂ] K) := fun z ↦ fderiv ℝ a z ej + Complex.I • fderiv ℝ a z fj
  have hF_diff : Differentiable ℝ F := (F.smooth ⊤).differentiable (by decide)
  have hg_diff : Differentiable ℝ g := fun z ↦
    (hF_diff z).inner ℂ (clm_apply_hasFDerivAt a F hcd.differentiable_one hF_diff z 0).1
  have hg_fderiv (v z : Eucl2d) : fderiv ℝ g z v =
      ⟪∂_{v} F z, a z (F z)⟫_ℂ + ⟪F z, a z (∂_{v} F z)⟫_ℂ + ⟪F z, fderiv ℝ a z v (F z)⟫_ℂ := by
    have hca := clm_apply_hasFDerivAt a F hcd.differentiable_one hF_diff z v
    rw [fderiv_inner_apply ℂ (hF_diff z) hca.1 v, hca.2, lineDerivOp_apply_eq_fderiv,
      inner_add_right]; ring
  have hg_int : Integrable g volume := integrable_inner_symbol a hcd.continuous hb0 F F
  have hfg'_int (v : Eucl2d) :
      Integrable (fun z ↦ conjPhaseCoordCLM j z * fderiv ℝ g z v) volume :=
    (((integrable_conjPhaseCoord_mul_inner a hcd.continuous hb0 j (∂_{v} F) F).add
      (integrable_conjPhaseCoord_mul_inner a hcd.continuous hb0 j F (∂_{v} F))).add
      (integrable_conjPhaseCoord_mul_fderiv a hcd ⟨C₁, hC₁, hbd1⟩ j v F)).congr
      (.of_forall fun z ↦ by dsimp only [Pi.add_apply]; rw [hg_fderiv v z]; ring)
  have hibp (v : Eucl2d) : ∫ z, conjPhaseCoordCLM j z * fderiv ℝ g z v =
      -(conjPhaseCoordCLM j v * ∫ z, g z) := by
    simpa only [(conjPhaseCoordCLM j).fderiv, integral_const_mul] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := conjPhaseCoordCLM j) (g := g) (v := v)
        (by simpa only [(conjPhaseCoordCLM j).fderiv] using hg_int.const_mul _) (hfg'_int v)
        (integrable_conjPhaseCoord_mul_inner a hcd.continuous hb0 j F F)
        (fun _ _ ↦ (conjPhaseCoordCLM j).differentiableAt) (fun z _ ↦ hg_diff z)
  have hcomb_pt (z : Eucl2d) :
      ⟪F z, a z (coherentTransform d K (createOpCLM j (annihilOpCLM j Ψ)) z)⟫_ℂ =
        (conjPhaseCoordCLM j z * fderiv ℝ g z ej +
          Complex.I * (conjPhaseCoordCLM j z * fderiv ℝ g z fj)) +
          (((‖phaseComplexCoord j z‖ ^ 2 : ℝ) : ℂ) * g z) -
          conjPhaseCoordCLM j z * ⟪F z, Da z (F z)⟫_ℂ := by
    have hconj : conjPhaseCoordCLM j z =
        ((phaseCoordCLE d z).1 j : ℂ) - Complex.I * ((phaseCoordCLE d z).2 j : ℂ) :=
      (conjPhaseCoordCLM_apply j z).trans (star_phaseComplexCoord j z)
    have hca : coherentTransform d K (createOpCLM j (annihilOpCLM j Ψ)) z =
        conjPhaseCoordCLM j z •
          (∂_{ej} F z + Complex.I • ∂_{fj} F z + (phaseComplexCoord j z / 2) • F z) := by
      rw [coherentTransform_createOpCLM, coherentTransform_annihilOpCLM, neg_smul, smul_neg,
        neg_neg, hconj]; rfl
    have hin_w : ⟪∂_{ej} F z, a z (F z)⟫_ℂ + Complex.I * ⟪∂_{fj} F z, a z (F z)⟫_ℂ =
        -(phaseComplexCoord j z / 2) * g z := by
      rw [show ⟪∂_{ej} F z, a z (F z)⟫_ℂ + Complex.I * ⟪∂_{fj} F z, a z (F z)⟫_ℂ =
          ⟪∂_{ej} F z - Complex.I • ∂_{fj} F z, a z (F z)⟫_ℂ by
        rw [inner_sub_left, inner_smul_left, Complex.conj_I]; ring,
        show ∂_{ej} F z - Complex.I • ∂_{fj} F z = -(conjPhaseCoordCLM j z / 2) • F z by
          rw [hconj]; exact wirtinger_conj_coherentTransform j Ψ z, inner_smul_left,
        show (starRingEnd ℂ) (-(conjPhaseCoordCLM j z / 2)) = -(phaseComplexCoord j z / 2) by
          rw [conjPhaseCoordCLM_apply, map_neg, map_div₀, map_ofNat, Complex.star_def,
            Complex.conj_conj]]
    have hmul_w : conjPhaseCoordCLM j z * phaseComplexCoord j z =
        ((‖phaseComplexCoord j z‖ ^ 2 : ℝ) : ℂ) := by
      rw [conjPhaseCoordCLM_apply, mul_comm, Complex.star_def, Complex.mul_conj']; push_cast; rfl
    rw [hca, map_smul, inner_smul_right, map_add, map_add, map_smul, map_smul, inner_add_right,
      inner_add_right, inner_smul_right, inner_smul_right, hg_fderiv ej z, hg_fderiv fj z]
    simp only [Da, add_apply, smul_apply, inner_add_right, inner_smul_right]
    linear_combination -(conjPhaseCoordCLM j z) * hin_w + g z * hmul_w
  let e12 : Eucl2d → ℂ := fun z ↦ conjPhaseCoordCLM j z * fderiv ℝ g z ej +
    Complex.I * (conjPhaseCoordCLM j z * fderiv ℝ g z fj)
  let e3 : Eucl2d → ℂ := fun z ↦ ((‖phaseComplexCoord j z‖ ^ 2 : ℝ) : ℂ) * g z
  let e4 : Eucl2d → ℂ := fun z ↦ conjPhaseCoordCLM j z * ⟪F z, Da z (F z)⟫_ℂ
  have he12 : Integrable e12 volume := (hfg'_int ej).add ((hfg'_int fj).const_mul Complex.I)
  have he3 : Integrable e3 volume := by
    obtain ⟨C₀, _, hbd0⟩ := hb0
    refine (((integrable_pow_mul_sq_norm F 2).add (integrable_pow_mul_sq_norm F 4)).const_mul
      C₀).mono' (((Complex.continuous_ofReal.comp ((conjPhaseCoordCLM j).continuous.norm.pow 2)
      ).congr fun z ↦ by simp [conjPhaseCoordCLM_apply]).mul hg_diff.continuous
      ).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    dsimp only [e3]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseComplexCoord_le j z) 2)
      (norm_inner_symbol_le hbd0 z _ _) (norm_nonneg _) (sq_nonneg _)).trans_eq
      (by simp only [Pi.add_apply]; ring)
  have he4 : Integrable e4 volume :=
    ((integrable_conjPhaseCoord_mul_fderiv a hcd ⟨C₁, hC₁, hbd1⟩ j ej F).add
      ((integrable_conjPhaseCoord_mul_fderiv a hcd ⟨C₁, hC₁, hbd1⟩ j fj F).const_mul Complex.I)
      ).congr (.of_forall fun z ↦ by
        simp only [e4, Da, Pi.add_apply, add_apply, smul_apply, inner_add_right,
          inner_smul_right]; ring)
  have h123 : Integrable (fun z ↦ e12 z + e3 z) volume := he12.add he3
  have hint_eq : ∫ z, ⟪F z, a z (coherentTransform d K (createOpCLM j (annihilOpCLM j Ψ)) z)⟫_ℂ =
      ((-2 : ℂ) * (∫ z, g z) + ∫ z, e3 z) - ∫ z, e4 z := by
    rw [show (fun z ↦ ⟪F z, a z (coherentTransform d K (createOpCLM j (annihilOpCLM j Ψ)) z)⟫_ℂ) =
        fun z ↦ (e12 z + e3 z) - e4 z from funext hcomb_pt,
      integral_sub h123 he4, integral_add he12 he3, show ∫ z, e12 z = (-2 : ℂ) * (∫ z, g z) by
        dsimp only [e12]
        rw [integral_add (hfg'_int ej) ((hfg'_int fj).const_mul Complex.I), integral_const_mul,
          hibp ej, hibp fj]
        simp only [ej, fj, conjPhaseCoordCLM_apply, phaseComplexCoord, phasePosUnit, phaseMomUnit,
          ContinuousLinearEquiv.apply_symm_apply]
        simp [← mul_assoc]; ring]
  have hg_im : (∫ z, g z).im = 0 :=
    integral_im_eq_zero_of_im_zero hg_int fun z ↦ inner_self_im_zero (hsa z) (F z)
  have he3_im : (∫ z, e3 z).im = 0 :=
    integral_im_eq_zero_of_im_zero he3 fun z ↦ by
      dsimp only [e3]; rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
        inner_self_im_zero (hsa z) (F z), mul_zero]
  rw [hint_eq, Complex.sub_im, Complex.add_im, show ((-2 : ℂ) * (∫ z, g z)).im = 0 by
    simp [hg_im], he3_im, zero_add, zero_sub, abs_neg]
  refine (Complex.abs_im_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  have hdom_F : Integrable (fun z : Eucl2d ↦ 2 * C₁ * ((1 + 2 * ‖z‖ ^ 2) * ‖F z‖ ^ 2)) volume :=
    (((integrable_sq_norm_schwartz F).add ((integrable_pow_mul_sq_norm F 2).const_mul 2)
      ).const_mul (2 * C₁)).congr (.of_forall fun z ↦ by simp only [Pi.add_apply]; ring)
  rw [← integral_const_mul]; refine integral_mono he4.norm hdom_F fun z ↦ ?_
  dsimp only [e4]; rw [norm_mul, conjPhaseCoordCLM_apply, norm_star]
  have hda : ‖Da z‖ ≤ 2 * C₁ * (1 + ‖z‖) := by
    have hn {u : Eucl × Eucl} (hu : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1) :
        ‖fderiv ℝ a z ((phaseCoordCLE d).symm u)‖ ≤ ‖fderiv ℝ a z‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [norm_phaseUnit hu, mul_one])
    have h1 : ‖fderiv ℝ a z ej‖ ≤ ‖fderiv ℝ a z‖ := hn (by simp [PiLp.norm_single])
    have h2 : ‖Complex.I • fderiv ℝ a z fj‖ ≤ ‖fderiv ℝ a z‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hn (by simp [PiLp.norm_single])
    dsimp only [Da]; linarith only [(norm_add_le _ _).trans (add_le_add h1 h2), hbd1 z]
  have hin : ‖⟪F z, Da z (F z)⟫_ℂ‖ ≤ 2 * C₁ * (1 + ‖z‖) * ‖F z‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _
      (F z)).trans (mul_le_mul_of_nonneg_right hda (norm_nonneg _))) (norm_nonneg _)).trans_eq
      (by ring))
  have hmul : ‖z‖ * (1 + ‖z‖) ≤ 1 + 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖z‖)]
  calc ‖phaseComplexCoord j z‖ * ‖⟪F z, Da z (F z)⟫_ℂ‖
      ≤ ‖z‖ * (2 * C₁ * (1 + ‖z‖) * ‖F z‖ ^ 2) :=
        mul_le_mul (norm_phaseComplexCoord_le j z) hin (norm_nonneg _) (norm_nonneg z)
    _ = 2 * C₁ * (‖z‖ * (1 + ‖z‖)) * ‖F z‖ ^ 2 := by ring
    _ ≤ 2 * C₁ * ((1 + 2 * ‖z‖ ^ 2) * ‖F z‖ ^ 2) := by
        have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hC₁)
          (sq_nonneg ‖F z‖)
        linarith only [hstep]

private lemma commutator_bound_schwartz (a : Eucl2d → (K →L[ℂ] K))
    (hsa : ∀ z, IsSelfAdjoint (a z)) (hcd : ContDiff ℝ 1 a)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hbd1 : ∀ z, ‖fderiv ℝ a z‖ ≤ C₁ * (1 + ‖z‖)) (Ψ : 𝓢(Eucl, K)) :
    ‖⟪toeplitzOpLp a hcd.continuous hb0 Ψ,
        (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)⟫_ℂ -
        ⟪(harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl),
          toeplitzOpLp a hcd.continuous hb0 Ψ⟫_ℂ‖ ≤
      (4 * C₁ * (d : ℝ) * (4 * (d : ℝ) + 3)) *
        (⟪Ψ.toLp 2 (volume : Measure Eucl),
          (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)⟫_ℂ).re := by
  let HΨ := harmonicOscillatorSchwartzCLM d K Ψ; let F := coherentTransform d K Ψ
  let Tj (j : Fin d) := createOpCLM j (annihilOpCLM j Ψ)
  let Z : ℂ := ⟪HΨ.toLp 2 volume, toeplitzOpLp a hcd.continuous hb0 Ψ⟫_ℂ
  let W : ℂ := ⟪toeplitzOpLp a hcd.continuous hb0 Ψ, HΨ.toLp 2 volume⟫_ℂ
  have hdiff_norm : ‖W - Z‖ = 2 * |W.im| := by
    have hsub : W - Z = ((2 * W.im : ℝ) : ℂ) * Complex.I := by
      rw [show Z = starRingEnd ℂ W from (inner_conj_symm _ _).symm]
      apply Complex.ext <;> simp [sub_eq_add_neg]; ring
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos two_pos]
  have hint0 := integrable_inner_symbol a hcd.continuous hb0 F F
  have hint_j (j : Fin d) :=
    integrable_inner_symbol a hcd.continuous hb0 F (coherentTransform d K (Tj j))
  have hW_im : W.im = ((2 * π) ^ d)⁻¹ * ∑ j : Fin d,
      (∫ z, ⟪F z, a z (coherentTransform d K (Tj j) z)⟫_ℂ).im := by
    have hW_split : W = ((2 * π) ^ d : ℂ)⁻¹ * ((∫ z, ⟪F z, a z (F z)⟫_ℂ) +
        ∑ j : Fin d, ∫ z, ⟪F z, a z (coherentTransform d K (Tj j) z)⟫_ℂ) := by
      rw [show W = ((2 * π) ^ d : ℂ)⁻¹ * ∫ z, ⟪F z, a z (coherentTransform d K HΨ z)⟫_ℂ from
          inner_toeplitzOpLp_left a hcd.continuous hb0 hsa Ψ HΨ,
        show coherentTransform d K HΨ = F + ∑ j : Fin d, coherentTransform d K (Tj j) by
          rw [show HΨ = Ψ + ∑ j : Fin d, Tj j by ext y; simp [HΨ, Tj], map_add, map_sum]]
      congr 1; simp only [add_apply, sum_apply, map_add, map_sum, inner_add_right, inner_sum]
      rw [integral_add hint0 (integrable_finsetSum _ fun j _ ↦ hint_j j),
        integral_finsetSum _ fun j _ ↦ hint_j j]
    rw [hW_split, two_pi_inv_coe, Complex.im_ofReal_mul, Complex.add_im,
      integral_im_eq_zero_of_im_zero hint0 (fun z ↦ inner_self_im_zero (hsa z) (F z)),
      zero_add, Complex.im_sum]
  have hphase_int : ((2 * π) ^ d)⁻¹ * ∫ z : Eucl2d, (1 + 2 * ‖z‖ ^ 2) * ‖F z‖ ^ 2 ≤
      (4 * (d : ℝ) + 3) * (⟪Ψ.toLp 2 (volume : Measure Eucl),
        HΨ.toLp 2 (volume : Measure Eucl)⟫_ℂ).re := by
    rw [show (fun z : Eucl2d ↦ (1 + 2 * ‖z‖ ^ 2) * ‖F z‖ ^ 2) =
        fun z ↦ ‖F z‖ ^ 2 + 2 * (‖z‖ ^ 2 * ‖F z‖ ^ 2) by funext z; ring,
      integral_add (integrable_sq_norm_schwartz F) ((integrable_pow_mul_sq_norm F 2).const_mul 2),
      mul_add, integral_const_mul, mul_left_comm (((2 * π) ^ d)⁻¹)]
    dsimp only [F]; simp_rw [norm_sq_mul_coherentTransform Ψ]
    rw [integral_norm_sq_coherentTransform Ψ,
      integral_sum_coherentTransform Finset.univ (fun k ↦ createOpCLM k Ψ)]
    have hlb := hasLowerBound_harmonicOscillatorPMap d K
      ⟨Ψ.toLp 2 volume, toLp_mem_harmonicOscillatorPMap_domain Ψ⟩
    simp only [one_mul, RCLike.re_to_complex, harmonicOscillatorPMap_apply] at hlb
    linarith only [hlb, sum_norm_sq_toLp_createOpCLM_le Ψ]
  rw [hdiff_norm, hW_im, abs_mul, abs_of_pos (by positivity)]
  calc 2 * (((2 * π) ^ d)⁻¹ *
        |∑ j : Fin d, (∫ z, ⟪F z, a z (coherentTransform d K (Tj j) z)⟫_ℂ).im|)
      ≤ 2 * (((2 * π) ^ d)⁻¹ *
          ∑ _j : Fin d, 2 * C₁ * ∫ z, (1 + 2 * ‖z‖ ^ 2) * ‖F z‖ ^ 2) := by
        gcongr; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact commutator_term_bound a hsa hcd hb0 hC₁ hbd1 j Ψ
    _ = 4 * C₁ * (d : ℝ) * (((2 * π) ^ d)⁻¹ * ∫ z, (1 + 2 * ‖z‖ ^ 2) * ‖F z‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (4 * C₁ * (d : ℝ) * (4 * (d : ℝ) + 3)) *
          (⟪Ψ.toLp 2 (volume : Measure Eucl), HΨ.toLp 2 volume⟫_ℂ).re := by
        rw [mul_assoc (4 * C₁ * (d : ℝ))]
        exact mul_le_mul_of_nonneg_left hphase_int (by positivity)

/-- **Essential self-adjointness of phase-space Toeplitz operators**: if
`a : ℝ^{2d} → (K →L[ℂ] K)` is `C^1` and pointwise self-adjoint with `‖a z‖ ≤ C₀ (1 + ‖z‖²)` and
`‖Df(z)‖ ≤ C₁ (1 + ‖z‖)`, then `PhaseSpace.toeplitzPMap a hcd.continuous hb0` is essentially
self-adjoint on `L²(ℝ^d; K)`. -/
theorem isEssentiallySelfAdjoint_toeplitzPMap (a : Eucl2d → (K →L[ℂ] K))
    (hsa : ∀ z, IsSelfAdjoint (a z)) (hcd : ContDiff ℝ 1 a)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    (hb1 : ∃ C₁ ≥ 0, ∀ z, ‖fderiv ℝ a z‖ ≤ C₁ * (1 + ‖z‖)) :
    (toeplitzPMap a hcd.continuous hb0).IsEssentiallySelfAdjoint := by
  let N := (harmonicOscillatorPMap d K).closure
  let T := toeplitzPMap a hcd.continuous hb0; let S := schwartzSubmodule d K
  have hcore : N.HasCore S := by
    dsimp only [S]; rw [← harmonicOscillatorPMap_domain d K]
    exact (harmonicOscillatorPMap d K).closureHasCore
  have hST : S ≤ T.domain := by rw [toeplitzPMap_domain]
  obtain ⟨C, hC⟩ := norm_toeplitzPMap_le a hcd.continuous hb0; obtain ⟨C₁, hC₁, hbd1⟩ := hb1
  have hTN_eq (x : S) : ∃ Ψ : 𝓢(Eucl, K), (x : Lp K 2 _) = Ψ.toLp 2 volume ∧
      T ⟨(x : Lp K 2 _), hST x.2⟩ = toeplitzOpLp a hcd.continuous hb0 Ψ ∧
      N ⟨(x : Lp K 2 _), hcore.le_domain x.2⟩ =
        (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 volume := by
    obtain ⟨Ψ, hΨ⟩ := (mem_schwartzSubmodule_iff _).mp x.2; refine ⟨Ψ, hΨ.symm, ?_, ?_⟩
    · rw [show (⟨(x : Lp K 2 _), hST x.2⟩ : T.domain) = ⟨Ψ.toLp 2 volume,
          toLp_mem_toeplitzPMap_domain a hcd.continuous hb0 Ψ⟩ from Subtype.ext hΨ.symm,
        toeplitzPMap_apply]
    · rw [show (⟨(x : Lp K 2 _), hcore.le_domain x.2⟩ : N.domain) = ⟨Ψ.toLp 2 volume,
          hΨ ▸ hcore.le_domain x.2⟩ from Subtype.ext hΨ.symm,
        ← (harmonicOscillatorPMap d K).le_closure.2
          (x := ⟨Ψ.toLp 2 volume, toLp_mem_harmonicOscillatorPMap_domain Ψ⟩)
          (y := ⟨Ψ.toLp 2 volume, hΨ ▸ hcore.le_domain x.2⟩) rfl, harmonicOscillatorPMap_apply]
  refine LinearPMap.isEssentiallySelfAdjoint_of_core_commutator_bound
    (isSelfAdjoint_harmonicOscillatorPMap_closure d K) (hasLowerBound_harmonicOscillatorPMap d K
    ).closure hcore hST (isFormalAdjoint_toeplitzPMap a hcd.continuous hb0 hsa)
    (fun x ↦ by obtain ⟨Ψ, _, hTx, hNx⟩ := hTN_eq x; rw [hTx, hNx]; exact hC Ψ) (fun x ↦ by
      obtain ⟨Ψ, hx, hTx, hNx⟩ := hTN_eq x; rw [hTx, hNx, hx]
      exact commutator_bound_schwartz a hsa hcd hb0 hC₁ hbd1 Ψ)

/-- The closure of `PhaseSpace.toeplitzPMap a` is self-adjoint on `L²(ℝ^d; K)`. -/
theorem isSelfAdjoint_toeplitzPMap_closure (a : Eucl2d → (K →L[ℂ] K))
    (hsa : ∀ z, IsSelfAdjoint (a z)) (hcd : ContDiff ℝ 1 a)
    (hb0 : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2))
    (hb1 : ∃ C₁ ≥ 0, ∀ z, ‖fderiv ℝ a z‖ ≤ C₁ * (1 + ‖z‖)) :
    IsSelfAdjoint (toeplitzPMap a hcd.continuous hb0).closure :=
  (isEssentiallySelfAdjoint_toeplitzPMap a hsa hcd hb0 hb1).isSelfAdjoint_closure

end EssentialSelfAdjointness

/-! ### 3. Non-vacuity witness for quadratic-growth Toeplitz symbols -/

section NonVacuity

private lemma contDiff_one_add_norm_sq_id (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_norm_sq ℝ))).smul contDiff_const

private lemma bound_one_add_norm_sq_id (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : ∃ C₀ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin (2 * d)),
      ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K‖ ≤ C₀ * (1 + ‖z‖ ^ 2) :=
  ⟨1, zero_le_one, fun z ↦ by
    rw [one_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le⟩

private lemma fderiv_bound_one_add_norm_sq_id (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : ∃ C₁ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin (2 * d)),
      ‖fderiv ℝ (fun u ↦ ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K) z‖ ≤
        C₁ * (1 + ‖z‖) := by
  refine ⟨2, by positivity, fun z ↦ ?_⟩
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * d)) ↦ ((1 + ‖u‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1)
  rw [(h2.smul_const (ContinuousLinearMap.id ℂ K)).fderiv]
  have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have h2z : ‖(2 : ℕ) • innerSL ℝ z‖ ≤ 2 * ‖z‖ := by
    rw [two_nsmul]; exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith)
  have hlin := (ContinuousLinearMap.opNorm_comp_le Complex.ofRealCLM
    ((2 : ℕ) • innerSL ℝ z)).trans
      ((mul_le_mul hofReal h2z (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  have hw : ‖(Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ z)) w‖ * ‖ContinuousLinearMap.id ℂ K‖ ≤
      (‖Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ z)‖ * ‖w‖) * 1 :=
    mul_le_mul (ContinuousLinearMap.le_opNorm _ _) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) (by positivity)
  nlinarith only [hw, hlin, norm_nonneg z, norm_nonneg w]

/-- Non-vacuity witness: the Toeplitz operator for `a(z) = (1 + ‖z‖²) id_K` is essentially
self-adjoint for every dimension `d` and complex Hilbert space `K`. -/
theorem isEssentiallySelfAdjoint_toeplitzPMap_one_add_norm_sq (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K))
    (hbound : ∃ C₀ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin (2 * d)),
      ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) :
    (toeplitzPMap
      (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦
        ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K)
      hcont hbound).IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_toeplitzPMap _ (fun z ↦ ?_) (contDiff_one_add_norm_sq_id d K)
    hbound (fderiv_bound_one_add_norm_sq_id d K)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Non-vacuity witness: for every `d` and every nontrivial complex Hilbert space `K`, the
Toeplitz operator `T_a` for `a(z) = (1 + ‖z‖²) id_K` is essentially self-adjoint and nonzero on
the Gaussian ground-state tensor. -/
theorem exists_toeplitzPMap_witness (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] :
    let a : EuclideanSpace ℝ (Fin (2 * d)) → (K →L[ℂ] K) :=
      fun z ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K
    ∃ (hcont : Continuous a) (hbound : ∃ C₀ ≥ 0, ∀ z, ‖a z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)),
      let T := toeplitzPMap a hcont hbound
      T.IsEssentiallySelfAdjoint ∧ ∃ u : T.domain,
        (u : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≠ 0 ∧ T u ≠ 0 := by
  intro a
  let hcont := (contDiff_one_add_norm_sq_id d K).continuous
  let hbound := bound_one_add_norm_sq_id d K; let T := toeplitzPMap a hcont hbound
  refine ⟨hcont, hbound,
    isEssentiallySelfAdjoint_toeplitzPMap_one_add_norm_sq d K hcont hbound, ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K) := smulVec (gaussianGroundState d) v
  let uLp : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := Ψ.toLp 2 volume
  have hu_mem : uLp ∈ T.domain := toLp_mem_toeplitzPMap_domain a hcont hbound Ψ
  have hu_norm : ‖uLp‖ = ‖v‖ := by
    dsimp only [uLp, Ψ]; rw [norm_toLp_smulVec, norm_toLp_gaussianGroundState, one_mul]
  refine ⟨⟨uLp, hu_mem⟩, fun h0 ↦ hv (norm_eq_zero.mp (by
      dsimp only at h0; rw [← hu_norm, h0, norm_zero])), fun hT0 ↦ ?_⟩
  have hin : ⟪uLp, toeplitzOpLp a hcont hbound Ψ⟫_ℂ = 0 := by
    rw [← toeplitzPMap_apply a hcont hbound Ψ (hΨ := hu_mem), hT0, inner_zero_right]
  rw [inner_toeplitzPMap] at hin; let F := coherentTransform d K Ψ
  have hF2 : Integrable (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦
      ‖z‖ ^ 2 * ‖F z‖ ^ 2) volume := integrable_pow_mul_sq_norm F 2
  have hpt (z : EuclideanSpace ℝ (Fin (2 * d))) :
      (⟪F z, a z (F z)⟫_ℂ).re = (1 + ‖z‖ ^ 2) * ‖F z‖ ^ 2 := by
    dsimp only [a]; rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hre_pos : 0 < (((2 * π) ^ d : ℂ)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin (2 * d)),
      ⟪F z, a z (F z)⟫_ℂ).re := by
    rw [two_pi_inv_coe, Complex.re_ofReal_mul,
      integral_re_eq_ofReal (integrable_inner_symbol a hcont hbound F F) hpt,
      show (fun z ↦ (1 + ‖z‖ ^ 2) * ‖F z‖ ^ 2) = fun z ↦ ‖F z‖ ^ 2 + ‖z‖ ^ 2 * ‖F z‖ ^ 2 by
        funext z; ring, integral_add (integrable_sq_norm_schwartz F) hF2, mul_add]
    have hnn : 0 ≤ ((2 * π) ^ d)⁻¹ * ∫ z, ‖z‖ ^ 2 * ‖F z‖ ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun z ↦ by positivity)
    have hu_sq : ((2 * π) ^ d)⁻¹ * ∫ z, ‖F z‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [integral_norm_sq_coherentTransform Ψ, show ‖Ψ.toLp 2 volume‖ = ‖uLp‖ from rfl,
        hu_norm]
    linarith only [hnn, hu_sq, sq_pos_iff.mpr (norm_pos_iff.mpr hv).ne']
  rw [hin, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos

end NonVacuity

end PhaseSpace

end
