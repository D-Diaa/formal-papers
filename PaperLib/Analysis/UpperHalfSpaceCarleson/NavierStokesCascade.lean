/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedHeatFlow
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CriticalKato
public import PaperLib.Analysis.UpperHalfSpaceCarleson.LacunaryPackets
public import PaperLib.Analysis.UpperHalfSpaceCarleson.WienerContraction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponentially Weighted Wiener Heat Semigroups and Second-Iterate Bounds for 3D Navier–Stokes

This module specializes the general exponentially weighted heat-semigroup framework of
`PaperLib.Analysis.Fourier.WeightedHeatFlow` to the anisotropic weight `ω_β(ξ) = β |ξ₀|` on
three-dimensional `WienerPath` trajectories, establishes general second-iterate Oseen bilinear upper
bounds from pointwise and Duhamel-integral assumptions, and instantiates the linear heat path,
uniform `Ḃ^{-1, ∞}_∞` bound, weighted `L¹` / Duhamel bounds, and second-iterate upper bounds on the
lacunary wave-packet data under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.UpperHalfSpaceCarleson.expWeightFn`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.expWeightedHeatPath`: anisotropic exponential weight
  `ξ ↦ β |ξ₀|` and general weighted heat path on `WienerPath`.
* `PaperLib.Analysis.UpperHalfSpaceCarleson.inflationLinearFun`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.inflationLinearLp`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.inflationLinearPath`: weighted linear heat evolution of
  the lacunary wave-packet data `inflationFreqSchwartz`.

## Main results

* `PaperLib.Analysis.UpperHalfSpaceCarleson.isHermitianPath_expWeightedHeatPath`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.evalUnweightedFourierInvCLM_expWeightedHeatPath`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.integrableOn_rpow_half_norm_wienerPath`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.norm_weightedOseenBilinear_le_of_bounds`: general
  Hermitian preservation, heat-extension recovery, Duhamel integrability, and second-iterate Oseen
  upper bounds on `WienerPath`.
* `PaperLib.Analysis.UpperHalfSpaceCarleson.isHermitianPath_inflationLinearPath`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.evalUnweightedFourierInvCLM_inflationLinearPath`,
  `PaperLib.Analysis.UpperHalfSpaceCarleson.vecHomBesovNegOneInftySeminorm_inflationDataVec_le`:
  Hermitian symmetry, heat-extension identification, and uniform `Ḃ^{-1, ∞}_∞` bound.
* Lacunary-packet bounds (in `PaperLib.Analysis.UpperHalfSpaceCarleson`):
  `norm_inflationLinearPath_zero_le`, `norm_inflationLinearPath_one_add_two_le`,
  `integral_rpow_half_norm_inflationLinearPath_zero_le`,
  `integral_rpow_half_norm_inflationLinearPath_one_add_two_le`,
  `norm_weightedOseenBilinear_inflationLinearPath_zero_le`,
  `norm_weightedOseenBilinear_inflationLinearPath_one_add_two_le`:
  weighted `L¹`, Duhamel-integral, and second-iterate upper bounds for the lacunary cascade.

## References

* J. Bourgain and N. Pavlović, *Ill-posedness of the Navier-Stokes equations in a critical space in
  3D*, J. Funct. Anal. **255** (2008), 2233–2247, DOI: `10.1016/j.jfa.2008.07.008`.
* T. Yoneda, *Ill-posedness of the 3D-Navier-Stokes equations in a generalized Besov space near
  BMO⁻¹*, J. Funct. Anal. **258** (2010), 3376–3387, DOI: `10.1016/j.jfa.2010.02.005`.
* H. Kozono and Y. Taniuchi, *Limiting case of the Sobolev inequality in BMO, with application to
  the Euler equations*, Comm. Math. Phys. **214** (2000), 191–200, DOI: `10.1007/s002200000267`.
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier-Stokes Equations*,
  Cambridge Univ. Press, 2016, DOI: `10.1017/cbo9781139095143`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.Fourier
open scoped ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace SchwartzMap

namespace PaperLib.Analysis.UpperHalfSpaceCarleson

/-! ### 1. General exponentially weighted Wiener heat paths and Oseen second-iterate bounds -/

section GeneralWienerHeatPath

/-- Anisotropic exponential frequency weight `ξ ↦ β * |ξ₀|` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def expWeightFn (β : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ := β * |ξ 0|

/-- Definitional formula for `expWeightFn`. -/
theorem expWeightFn_def (β : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    expWeightFn β ξ = β * |ξ 0| := rfl

/-- Evenness of `expWeightFn` under negation. -/
@[simp]
theorem expWeightFn_neg (β : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    expWeightFn β (-ξ) = expWeightFn β ξ := by
  simp [expWeightFn]

/-- Nonnegativity of `expWeightFn β` when `0 ≤ β`. -/
theorem expWeightFn_nonneg {β : ℝ} (hβ : 0 ≤ β) (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ expWeightFn β ξ :=
  mul_nonneg hβ (abs_nonneg _)

/-- Measurability of `expWeightFn β`. -/
theorem measurable_expWeightFn (β : ℝ) : Measurable (expWeightFn β) :=
  measurable_const.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs.measurable)

/-- General exponentially weighted heat path `W_β[f] ∈ WienerPath` associated with any three
frequency profiles `f : Fin 3 → ℝ³ → ℂ` satisfying `exp(2 β |ξ₀|) ‖f j ξ‖ ∈ L¹(ℝ³)`. -/
@[expose] def expWeightedHeatPath {β : ℝ} (hβ : 0 ≤ β)
    (f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_meas : ∀ j : Fin 3, AEStronglyMeasurable (f j) volume)
    (hf_int : ∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖f j ξ‖) volume) : WienerPath :=
  ⟨fun t j ↦ weightedHeatLp (expWeightFn_nonneg hβ) (measurable_expWeightFn β) 2 1
      (hf_meas j) ((hf_int j).congr (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc])) t,
    continuous_pi fun j ↦ continuous_weightedHeatLp (expWeightFn_nonneg hβ)
      (measurable_expWeightFn β) 2 1 (hf_meas j)
      ((hf_int j).congr (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc]))⟩

/-- Component evaluation of `expWeightedHeatPath`. -/
@[simp]
theorem expWeightedHeatPath_apply {β : ℝ} (hβ : 0 ≤ β)
    (f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_meas : ∀ j : Fin 3, AEStronglyMeasurable (f j) volume)
    (hf_int : ∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖f j ξ‖) volume)
    (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    expWeightedHeatPath hβ f hf_meas hf_int t j =
      weightedHeatLp (expWeightFn_nonneg hβ) (measurable_expWeightFn β) 2 1
        (hf_meas j) ((hf_int j).congr (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc])) t :=
  rfl

/-- Almost-everywhere evaluation of `expWeightedHeatPath` via `weightedHeatFun`. -/
theorem coeFn_expWeightedHeatPath {β : ℝ} (hβ : 0 ≤ β)
    (f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_meas : ∀ j : Fin 3, AEStronglyMeasurable (f j) volume)
    (hf_int : ∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖f j ξ‖) volume)
    (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    (expWeightedHeatPath hβ f hf_meas hf_int t j : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      weightedHeatFun (expWeightFn β) 2 t.1 (f j) :=
  coeFn_weightedHeatLp (expWeightFn_nonneg hβ) (measurable_expWeightFn β) 2 1 _ _ t

/-- Preservation of Hermitian path symmetry for `expWeightedHeatPath`. -/
theorem isHermitianPath_expWeightedHeatPath {β : ℝ} (hβ : 0 ≤ β)
    (f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_meas : ∀ j : Fin 3, AEStronglyMeasurable (f j) volume)
    (hf_int : ∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖f j ξ‖) volume)
    (hf_herm : ∀ j : Fin 3, IsHermitianFreq (f j)) :
    IsHermitianPath (expWeightedHeatPath hβ f hf_meas hf_int) := by
  intro t j
  exact isHermitianFreqOn_weightedHeatLp (expWeightFn_nonneg hβ) (measurable_expWeightFn β)
    (ae_of_all _ fun ξ ↦ expWeightFn_neg β ξ) 2 1 _ _ (hf_herm j) t

/-- Unweighting `expWeightedHeatPath` at any `t ∈ (0, 1]` recovers the physical-space vector heat
extension of `y ↦ WithLp.toLp 2 fun k ↦ (𝓕⁻ (f k) y).re`. -/
theorem evalUnweightedFourierInvCLM_expWeightedHeatPath {β : ℝ} (hβ : 0 ≤ β)
    (f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_meas : ∀ j : Fin 3, AEStronglyMeasurable (f j) volume)
    (hf_int : ∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖f j ξ‖) volume)
    (hf_herm : ∀ j : Fin 3, IsHermitianFreq (f j))
    (t : Set.Icc (0 : ℝ) 1) (ht : 0 < t.1) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (evalUnweightedFourierInvCLM hβ (t.2.2.trans (by norm_num)) x
      (expWeightedHeatPath hβ f hf_meas hf_int t j)).re =
      vecHeatExtension (fun y ↦ WithLp.toLp 2 fun k ↦ (𝓕⁻ (f k) y).re) x t.1 j := by
  rw [vecHeatExtension_apply, evalUnweightedFourierInvCLM_apply]
  have hrew : unweightFun β t.1 (expWeightedHeatPath hβ f hf_meas hf_int t j) =
      fun ξ ↦ (Real.exp (-((2 - t.1) * expWeightFn β ξ)) : ℂ) *
        weightedHeatLp (expWeightFn_nonneg hβ) (measurable_expWeightFn β) 2 1 (hf_meas j)
          ((hf_int j).congr (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc])) t ξ := by
    ext ξ
    change (Real.exp (-((2 - t.1) * β * |ξ 0|)) : ℂ) *
        expWeightedHeatPath hβ f hf_meas hf_int t j ξ = _
    rw [expWeightedHeatPath_apply, expWeightFn_def, mul_assoc]
  rw [hrew]
  exact fourierInv_unweight_weightedHeatLp_re (expWeightFn_nonneg hβ) (measurable_expWeightFn β)
    zero_le_two 1 (hf_meas j)
    ((hf_int j).congr (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc]))
    (hf_herm j) t ht x

/-- Integrability of `s ↦ (t.1 - s)^{-1/2} ‖F (clamp01Icc s) j‖` on `(0, t.1)` for any
`F : WienerPath`. -/
theorem integrableOn_rpow_half_norm_wienerPath (F : WienerPath) (j : Fin 3)
    (t : Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun s : ℝ ↦ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) j‖)
      (Ioo (0 : ℝ) t.1) volume := by
  have ⟨hr, _⟩ := integrableOn_rpow_half_Ioo t.2.1
  have hcont : ContinuousOn (fun s : ℝ ↦ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) j‖)
      (Ioo (0 : ℝ) t.1) := fun s hs ↦
    ((ContinuousAt.rpow_const (continuous_const.sub continuous_id).continuousAt
      (Or.inl (sub_pos.mpr hs.2).ne')).mul (continuous_norm.comp
      ((continuous_apply j).comp (F.continuous.comp continuous_clamp01Icc))).continuousAt
      ).continuousWithinAt
  refine (hr.const_mul ‖F‖).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _)),
    mul_comm ‖F‖]
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (F (clamp01Icc s)) j).trans (ContinuousMap.norm_coe_le_norm F _))
    (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)

/-- General componentwise second-iterate bounds on `weightedOseenBilinear hβ.le U₁ U₁ t` for any
`U₁ : WienerPath` satisfying pointwise `L¹`, Duhamel `(t - s)^{-1/2}`-integral, and `l = 1`
slice estimates. -/
theorem norm_weightedOseenBilinear_le_of_bounds {β : ℝ} (hβ : 0 < β) (U₁ : WienerPath)
    {M₀ M₁₂ M₂ I₀ I₁₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hM0 : ∀ s : Set.Icc (0 : ℝ) 1, ‖U₁ s 0‖ ≤ M₀)
    (hM12 : ∀ s : Set.Icc (0 : ℝ) 1, ‖U₁ s 1‖ + ‖U₁ s 2‖ ≤ M₁₂)
    (hU2 : ∀ s : Set.Icc (0 : ℝ) 1, ‖U₁ s 2‖ ≤ M₂)
    (t : Set.Icc (0 : ℝ) 1)
    (hI0 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ ≤ I₀)
    (hI12 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
      (‖U₁ (clamp01Icc s) 1‖ + ‖U₁ (clamp01Icc s) 2‖) ≤ I₁₂)
    {B01 B11 B21 : ℝ}
    (hB01 : ∀ j : Fin 3, ‖weightedOseenTerm hβ.le j 0 1 U₁ U₁ t‖ ≤ B01)
    (hB11 : ∀ j : Fin 3, ‖weightedOseenTerm hβ.le j 1 1 U₁ U₁ t‖ ≤ B11)
    (hB21 : ∀ j : Fin 3, ‖weightedOseenTerm hβ.le j 2 1 U₁ U₁ t‖ ≤ B21) :
    let cβ := 4 * Real.sqrt (2 * Real.pi / β)
    ‖weightedOseenBilinear hβ.le U₁ U₁ t 0‖ ≤
      2 * cβ * (M₀ + M₁₂) * M₀ + B01 + B11 + B21 + (I₀ + I₁₂) * M₂ ∧
    ‖weightedOseenBilinear hβ.le U₁ U₁ t 1‖ + ‖weightedOseenBilinear hβ.le U₁ U₁ t 2‖ ≤
      4 * cβ * ((M₀ + M₁₂) * M₀ + M₀ * M₁₂) + 2 * (B11 + B21 + I₁₂ * M₂) := by
  intro cβ
  have hM1 (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 1‖ ≤ M₁₂ := by linarith [hM12 s, norm_nonneg (U₁ s 2)]
  have hM2_le (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 2‖ ≤ M₁₂ := by
    linarith [hM12 s, norm_nonneg (U₁ s 1)]
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (U₁ t 0)).trans (hM0 t)
  have hcβ_nn : 0 ≤ cβ * M₀ * M₀ := by dsimp only [cβ]; positivity
  have hk2 (j k : Fin 3) {Ik : ℝ}
      (hIk : ∫ s in Ioo (0 : ℝ) t.1,
        (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) k‖ ≤ Ik) :
      ‖weightedOseenTerm hβ.le j k 2 U₁ U₁ t‖ ≤ Ik * M₂ := by
    refine (norm_weightedOseenTerm_le hβ.le j k 2 U₁ U₁ t).trans ?_
    have hint_k := integrableOn_rpow_half_norm_wienerPath U₁ k t
    have hint_lhs : IntegrableOn (fun s : ℝ ↦
        (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) k‖ * ‖U₁ (clamp01Icc s) 2‖)
        (Ioo (0 : ℝ) t.1) volume := by
      refine (hint_k.mul_const M₂).mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      · exact hint_k.aestronglyMeasurable.mul
          (continuous_norm.comp ((continuous_apply 2).comp
            (U₁.continuous.comp continuous_clamp01Icc))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _)) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hU2 _) (mul_nonneg
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _))
    have hle : ∫ s in Ioo (0 : ℝ) t.1,
          (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) k‖ * ‖U₁ (clamp01Icc s) 2‖ ≤
        ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) k‖ * M₂ :=
      setIntegral_mono_on hint_lhs (hint_k.mul_const M₂) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_left (hU2 _)
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _))
    rw [integral_mul_const] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hIk hM₂)
  have hk12_22 (j : Fin 3) :
      ‖weightedOseenTerm hβ.le j 1 2 U₁ U₁ t‖ + ‖weightedOseenTerm hβ.le j 2 2 U₁ U₁ t‖ ≤
        I₁₂ * M₂ := by
    have hsum_I : (∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 1‖) +
        (∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 2‖) ≤ I₁₂ := by
      rw [← integral_add (integrableOn_rpow_half_norm_wienerPath U₁ 1 t)
        (integrableOn_rpow_half_norm_wienerPath U₁ 2 t)]
      exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (mul_add _ _ _).symm).le.trans hI12
    have h1 := hk2 j 1 le_rfl
    have h2 := hk2 j 2 le_rfl
    linarith [mul_le_mul_of_nonneg_right hsum_I hM₂]
  have htri (j : Fin 3) : ‖weightedOseenBilinear hβ.le U₁ U₁ t j‖ ≤
      ∑ k : Fin 3, ∑ l : Fin 3, ‖weightedOseenTerm hβ.le j k l U₁ U₁ t‖ := by
    rw [weightedOseenBilinear_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  refine ⟨?_, ?_⟩
  · have h00 := norm_weightedOseenTerm_gain_le (j := 0) (k := 0) (l := 0) (Or.inl rfl) hβ hM0 hM0 t
    have h10 := norm_weightedOseenTerm_gain_le (j := 0) (k := 1) (l := 0) (Or.inl rfl) hβ hM1 hM0 t
    have h20 := norm_weightedOseenTerm_gain_le (j := 0) (k := 2) (l := 0) (Or.inl rfl)
      hβ hM2_le hM0 t
    have h02 := hk2 0 0 hI0
    have h12_sum := hk12_22 0
    have hb01 := hB01 0; have hb11 := hB11 0; have hb21 := hB21 0
    have ht0 := htri 0
    simp only [Fin.sum_univ_three] at ht0
    linarith
  · have hcomp (j : Fin 3) (hj : j ≠ 0) :
        ‖weightedOseenBilinear hβ.le U₁ U₁ t j‖ ≤
          2 * cβ * ((M₀ + M₁₂) * M₀ + M₀ * M₁₂) + B11 + B21 + I₁₂ * M₂ := by
      have h00 := norm_weightedOseenTerm_gain_le (j := j) (k := 0) (l := 0) (Or.inl rfl)
        hβ hM0 hM0 t
      have h10 := norm_weightedOseenTerm_gain_le (j := j) (k := 1) (l := 0) (Or.inl rfl)
        hβ hM1 hM0 t
      have h20 := norm_weightedOseenTerm_gain_le (j := j) (k := 2) (l := 0) (Or.inl rfl)
        hβ hM2_le hM0 t
      have h01 := norm_weightedOseenTerm_gain_le (j := j) (k := 0) (l := 1) (Or.inr ⟨hj, rfl⟩)
        hβ hM0 hM1 t
      have h02 := norm_weightedOseenTerm_gain_le (j := j) (k := 0) (l := 2) (Or.inr ⟨hj, rfl⟩)
        hβ hM0 hM2_le t
      have hb11 := hB11 j; have hb21 := hB21 j
      have h12_sum := hk12_22 j
      have htj := htri j
      simp only [Fin.sum_univ_three] at htj
      linarith
    linarith [hcomp 1 (by decide), hcomp 2 (by decide)]

end GeneralWienerHeatPath

/-! ### 2. Lacunary wave-packet linear heat path and Besov bound -/

section LinearHeatPath

/-- Weighted linear heat integrand at time `t`:
`ξ ↦ exp((2 - t) β |ξ₀| - 4 π² t ‖ξ‖²) â_j(ξ)`. -/
@[expose] def inflationLinearFun (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (t : ℝ) (j : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  weightedHeatFun (expWeightFn β) 2 t (inflationFreqSchwartz α₀ γ hβ r j) ξ

/-- Coordinate formula for `inflationLinearFun`. -/
theorem inflationLinearFun_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (t : ℝ) (j : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    inflationLinearFun α₀ γ hβ r t j ξ =
      (Real.exp ((2 - t) * β * |ξ 0| - 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℂ) *
        inflationFreqSchwartz α₀ γ hβ r j ξ := by
  simp [inflationLinearFun, weightedHeatFun_def, expWeightFn_def, mul_assoc]

private lemma integrable_exp_two_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ Real.exp (2 * β * |x|) * gauss1D β x) volume := by
  have hrew : (fun x : ℝ ↦ Real.exp (2 * β * |x|) * gauss1D β x) =
      fun x ↦ β * Real.exp (2 * |β * x| - Real.pi * (β * x) ^ 2) := by
    ext x; rw [gauss1D_def, abs_mul, abs_of_pos hβ, mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hrew]
  exact (integrable_exp_two_abs_sub_pi_sq.comp_mul_left' hβ.ne').const_mul β

private lemma integrable_abs_exp_two_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ |x| * Real.exp (2 * β * |x|) * gauss1D β x) volume := by
  have hrew : (fun x : ℝ ↦ |x| * Real.exp (2 * β * |x|) * gauss1D β x) =
      fun x ↦ |β * x| * Real.exp (2 * |β * x| - Real.pi * (β * x) ^ 2) := by
    ext x; rw [gauss1D_def, abs_mul, abs_of_pos hβ]
    calc |x| * Real.exp (2 * β * |x|) * (β * Real.exp (-(Real.pi * (β * x) ^ 2)))
      _ = (β * |x|) * (Real.exp (2 * β * |x|) * Real.exp (-(Real.pi * (β * x) ^ 2))) := by ring
      _ = β * |x| * Real.exp (2 * (β * |x|) - Real.pi * (β * x) ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hrew]
  exact integrable_abs_mul_exp_two_abs_sub_pi_sq.comp_mul_left' hβ.ne'

private lemma integrable_shift_abs_gauss1D {β : ℝ} (hβ : 0 < β) (k : ℝ) :
    Integrable (fun x : ℝ ↦ |x| * gauss1D β (x - k)) volume := by
  have hdom : Integrable (fun x : ℝ ↦ (|x - k| + |k|) * gauss1D β (x - k)) volume :=
    (((integrable_abs_mul_gauss1D hβ).comp_sub_right k).add
      (((integrable_gauss1D hβ).comp_sub_right k).const_mul |k|)).congr
      (.of_forall fun _ ↦ by simp [add_mul])
  refine hdom.mono' (by simp_rw [gauss1D_def]; fun_prop : Continuous fun x : ℝ ↦
      |x| * gauss1D β (x - k)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gauss1D_nonneg hβ.le _))]
  exact mul_le_mul_of_nonneg_right
    (by simpa [sub_add_cancel] using abs_add_le (x - k) k) (gauss1D_nonneg hβ.le _)

private lemma abs_sum_gauss1D_diff_le {β : ℝ} (hβ : 0 < β) (r : ℕ) (x₂ : ℝ) :
    |∑ m ∈ Finset.range r, (gauss1D β (x₂ - shellFreq m) - gauss1D β (x₂ + shellFreq m))| ≤
      ∑ m ∈ Finset.range r, (gauss1D β (x₂ - shellFreq m) + gauss1D β (x₂ + shellFreq m)) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (gauss1D_nonneg hβ.le _),
      abs_of_nonneg (gauss1D_nonneg hβ.le _)]))

/-- Exponentially weighted `L¹` integrability of `inflationFreqSchwartz α₀ γ hβ r j`. -/
theorem integrable_exp_weighted_inflationFreq (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (j : Fin 3) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖inflationFreqSchwartz α₀ γ hβ r j ξ‖) volume := by
  have hsum_plain : Integrable (fun x₂ : ℝ ↦ ∑ m ∈ Finset.range r,
      (gauss1D β (x₂ - shellFreq m) + gauss1D β (x₂ + shellFreq m))) volume :=
    integrable_finsetSum _ fun m _ ↦
      ((integrable_gauss1D hβ).comp_sub_right (shellFreq m)).add
        (((integrable_gauss1D hβ).comp_sub_right (-shellFreq m)).congr
          (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))
  have hsum_abs : Integrable (fun x₂ : ℝ ↦ ∑ m ∈ Finset.range r,
      (|x₂| * gauss1D β (x₂ - shellFreq m) + |x₂| * gauss1D β (x₂ + shellFreq m))) volume :=
    integrable_finsetSum _ fun m _ ↦
      (integrable_shift_abs_gauss1D hβ (shellFreq m)).add
        ((integrable_shift_abs_gauss1D hβ (-shellFreq m)).congr
          (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (2 * β * |ξ 0|) * ‖inflationFreqSchwartz α₀ γ hβ r j ξ‖) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs))).mul
      (inflationFreqSchwartz α₀ γ hβ r j).continuous.norm
  have hg01 (ξ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ gauss1D β (ξ 0) * gauss1D 1 (ξ 1) :=
    mul_nonneg (gauss1D_nonneg hβ.le _) (gauss1D_nonneg zero_le_one _)
  match j with
  | 0 =>
    have hdom := (integrable_euclideanSpace_fin3_prod (integrable_exp_two_mul_gauss1D hβ)
      (integrable_gauss1D one_pos) hsum_abs).const_mul |α₀|
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      inflationFreqSchwartz_zero_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_of_nonneg (gauss1D_nonneg hβ.le _),
      abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_gauss1D_diff_le hβ r (ξ 2)) (hg01 ξ)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg α₀) (abs_nonneg (ξ 2)))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * β * |ξ 0|)).le
    refine h3.trans_eq ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | 1 =>
    have hdom := (integrable_euclideanSpace_fin3_prod (integrable_exp_two_mul_gauss1D hβ)
      (integrable_gauss1D one_pos) hsum_abs).const_mul (|α₀| * |γ|)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      inflationFreqSchwartz_one_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (gauss1D_nonneg hβ.le _),
      abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_gauss1D_diff_le hβ r (ξ 2)) (hg01 ξ)
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg (abs_nonneg α₀) (abs_nonneg γ)) (abs_nonneg (ξ 2)))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * β * |ξ 0|)).le
    refine h3.trans_eq ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | 2 =>
    have hdom0 := (integrable_euclideanSpace_fin3_prod (integrable_abs_exp_two_mul_gauss1D hβ)
      (integrable_gauss1D one_pos) hsum_plain).const_mul |α₀|
    have hdom1 := (integrable_euclideanSpace_fin3_prod (integrable_exp_two_mul_gauss1D hβ)
      (integrable_abs_mul_gauss1D one_pos) hsum_plain).const_mul (|α₀| * |γ|)
    refine (hdom0.add hdom1).mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      inflationFreqSchwartz_two_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg (gauss1D_nonneg hβ.le _),
      abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have hlin : |ξ 0 + γ * ξ 1| ≤ |ξ 0| + |γ| * |ξ 1| := by
      simpa [abs_mul] using abs_add_le (ξ 0) (γ * ξ 1)
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_gauss1D_diff_le hβ r (ξ 2)) (hg01 ξ)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hlin (abs_nonneg α₀)) h1
      (mul_nonneg (hg01 ξ) (abs_nonneg _)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * β * |ξ 0|)).le
    refine h3.trans_eq ?_
    dsimp only [Pi.add_apply]; ring

/-- Integrability of `inflationLinearFun α₀ γ hβ r t j` on `ℝ³` for all `t ≥ 0`. -/
theorem integrable_inflationLinearFun (α₀ γ : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (r : ℕ) (j : Fin 3) : Integrable (inflationLinearFun α₀ γ hβ r t j) volume :=
  integrable_weightedHeatFun (expWeightFn_nonneg hβ.le) (measurable_expWeightFn β) ht
    (inflationFreqSchwartz α₀ γ hβ r j).continuous.aestronglyMeasurable
    ((integrable_exp_weighted_inflationFreq α₀ γ hβ r j).congr
      (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc]))

/-- The `Lp ℂ 1` element representing the weighted linear heat flow at time `t ∈ [0, 1]`. -/
@[expose] def inflationLinearLp (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (j : Fin 3) : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  weightedHeatLp (expWeightFn_nonneg hβ.le) (measurable_expWeightFn β) 2 1
    (inflationFreqSchwartz α₀ γ hβ r j).continuous.aestronglyMeasurable
    ((integrable_exp_weighted_inflationFreq α₀ γ hβ r j).congr
      (.of_forall fun ξ ↦ by simp [expWeightFn, mul_assoc])) t

/-- Almost-everywhere equality between `inflationLinearLp` and `inflationLinearFun`. -/
theorem coeFn_inflationLinearLp (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    (inflationLinearLp α₀ γ hβ r t j : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      inflationLinearFun α₀ γ hβ r t.1 j :=
  coeFn_weightedHeatLp (expWeightFn_nonneg hβ.le) (measurable_expWeightFn β) 2 1 _ _ t

/-- Time continuity of `t ↦ inflationLinearLp α₀ γ hβ r t j` on `[0, 1]`. -/
@[fun_prop]
theorem continuous_inflationLinearLp (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (j : Fin 3) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ inflationLinearLp α₀ γ hβ r t j) :=
  continuous_weightedHeatLp (expWeightFn_nonneg hβ.le) (measurable_expWeightFn β) 2 1 _ _

/-- The weighted linear heat evolution `U₁ ∈ WienerPath` of `inflationDataVec`. -/
@[expose] def inflationLinearPath (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) : WienerPath :=
  expWeightedHeatPath hβ.le (fun j ↦ (inflationFreqSchwartz α₀ γ hβ r j : _ → ℂ))
    (fun j ↦ (inflationFreqSchwartz α₀ γ hβ r j).continuous.aestronglyMeasurable)
    (fun j ↦ integrable_exp_weighted_inflationFreq α₀ γ hβ r j)

/-- Component evaluation of `inflationLinearPath`. -/
@[simp]
theorem inflationLinearPath_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    inflationLinearPath α₀ γ hβ r t j = inflationLinearLp α₀ γ hβ r t j := rfl

/-- Hermitian symmetry of `inflationLinearPath`. -/
theorem isHermitianPath_inflationLinearPath (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) :
    IsHermitianPath (inflationLinearPath α₀ γ hβ r) :=
  isHermitianPath_expWeightedHeatPath hβ.le _ _ _ fun j ↦
    ae_of_all _ fun ξ ↦ (inflationFreqSchwartz_star_eq α₀ γ hβ r j ξ).symm

/-- Unweighting `inflationLinearPath` at any `t ∈ (0, 1]` recovers the exact physical-space
heat extension `vecHeatExtension (inflationDataVec α₀ γ hβ r) x t j`. -/
theorem evalUnweightedFourierInvCLM_inflationLinearPath (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (t : Set.Icc (0 : ℝ) 1) (ht : 0 < t.1) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (evalUnweightedFourierInvCLM hβ.le (t.2.2.trans (by norm_num)) x
      (inflationLinearPath α₀ γ hβ r t j)).re =
      vecHeatExtension (inflationDataVec α₀ γ hβ r) x t.1 j := by
  have heq_vec : (fun y ↦ WithLp.toLp 2 fun k ↦
        (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r k : EuclideanSpace ℝ (Fin 3) → ℂ) y).re) =
      inflationDataVec α₀ γ hβ r := by
    ext y k
    simp [inflationDataVec_apply, inflationDataSchwartz_apply, SchwartzMap.fourierInv_coe]
  rw [← heq_vec]
  exact evalUnweightedFourierInvCLM_expWeightedHeatPath hβ.le
    (fun k ↦ (inflationFreqSchwartz α₀ γ hβ r k : _ → ℂ))
    (fun k ↦ (inflationFreqSchwartz α₀ γ hβ r k).continuous.aestronglyMeasurable)
    (fun k ↦ integrable_exp_weighted_inflationFreq α₀ γ hβ r k)
    (fun k ↦ ae_of_all _ fun ξ ↦ (inflationFreqSchwartz_star_eq α₀ γ hβ r k ξ).symm)
    t ht x j

/-- Exact Besov-`Ḃ^{-1, ∞}_∞` upper bound for `inflationDataVec`:
for all `α₀ ≥ 0`, `γ ∈ [0, 1]`, `β ≥ 1`, `r : ℕ`,
`vecHomBesovNegOneInftySeminorm (inflationDataVec α₀ γ hβ r) ≤ ENNReal.ofReal (96 * α₀)`. -/
theorem vecHomBesovNegOneInftySeminorm_inflationDataVec_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) (r : ℕ) :
    vecHomBesovNegOneInftySeminorm (inflationDataVec α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r) ≤
      ENNReal.ofReal (96 * α₀) := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hcomp (j : Fin 3) :
      homBesovNegOneInftySeminorm (fun y ↦ inflationDataVec α₀ γ hβ0 r y j) ≤
        ENNReal.ofReal (32 * α₀) := by
    have ha_eq : (fun y ↦ inflationDataVec α₀ γ hβ0 r y j) =
        fun y ↦ (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ0 r j : EuclideanSpace ℝ (Fin 3) → ℂ) y).re := by
      ext y; simp [inflationDataVec_apply, inflationDataSchwartz_apply, SchwartzMap.fourierInv_coe]
    rw [ha_eq]
    exact homBesovNegOneInftySeminorm_le_of_fourier_heat_bound
      (inflationFreqSchwartz α₀ γ hβ0 r j).integrable
      (ae_of_all _ fun ξ ↦ (inflationFreqSchwartz_star_eq α₀ γ hβ0 r j ξ).symm)
      fun {t} ht ↦ sqrt_mul_integral_heat_inflationFreqSchwartz_le hα₀ hγ0 hγ1 hβ r j ht
  refine (vecHomBesovNegOneInftySeminorm_le_const_mul_of_components
    (mul_nonneg (by norm_num) hα₀) hcomp).trans_eq ?_
  congr 1; norm_num; ring

end LinearHeatPath

/-! ### 3. Weighted `L¹`, Duhamel-integral, and `|ξ₁|`-moment bounds on `U₁` -/

section LinearBounds

private lemma sum_inv_shellFreq_le (r : ℕ) : ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ ≤ 1 := by
  have hterm (m : ℕ) : (shellFreq m)⁻¹ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
    rw [shellFreq_def, pow_succ', mul_inv, one_div, inv_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hdiv : ((1 / 4 : ℝ) ^ r - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ r) := by ring
  rw [hdiv]; nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r by positivity]

private lemma sum_shellFreq_le (r : ℕ) : ∑ m ∈ Finset.range r, shellFreq m ≤ (4 : ℝ) ^ (r + 1) := by
  have hterm (m : ℕ) : shellFreq m = 4 * (4 : ℝ) ^ m := by rw [shellFreq_def, pow_succ']
  simp_rw [hterm, ← Finset.mul_sum]
  rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
  have hdiv : ((4 : ℝ) ^ r - 1) / (4 - 1) = ((4 : ℝ) ^ r - 1) / 3 := by ring
  rw [hdiv, pow_succ']; linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ r by positivity]

/-- Pointwise-in-time `L¹` and `|ξ₁|`-moment bounds on `inflationLinearPath` for `j = 0, 1, 2`. -/
private lemma norm_inflationLinearPath_bounds {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    let hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    let K : ℝ := gaussExpWeightConst
    let K₁ : ℝ := gaussAbsExpWeightConst
    let S₁ : ℝ := ∑ m ∈ Finset.range r,
      shellFreq m * Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))
    let S₀ : ℝ := ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))
    ‖inflationLinearPath α₀ γ hβ0 r t 0‖ ≤ α₀ * K * (3 * S₁ + 8 * β⁻¹) ∧
    ‖inflationLinearPath α₀ γ hβ0 r t 1‖ ≤ α₀ * γ * K * (3 * S₁ + 8 * β⁻¹) ∧
    ‖inflationLinearPath α₀ γ hβ0 r t 2‖ ≤
      α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * S₀ + 4 * β⁻¹) ∧
    (∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ((|ξ 1| : ℝ) : ℂ) * inflationLinearPath α₀ γ hβ0 r t j ξ) volume) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t 0 ξ‖ ≤
      2 * α₀ * K * (3 * S₁ + 8 * β⁻¹) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t 1 ξ‖ ≤
      2 * α₀ * γ * K * (3 * S₁ + 8 * β⁻¹) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t 2 ξ‖ ≤
      2 * α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * S₀ + 4 * β⁻¹) := by
  intro hβ0 K K₁ S₁ S₀
  have ht0 : 0 ≤ t.1 := t.2.1
  have hK_nn : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁_nn : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hint_x0 : Integrable (fun x₀ : ℝ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀) volume :=
    integrable_exp_two_mul_gauss1D hβ0
  have hint_x0_abs : Integrable (fun x₀ : ℝ ↦
      |x₀| * Real.exp (2 * β * |x₀|) * gauss1D β x₀) volume :=
    integrable_abs_exp_two_mul_gauss1D hβ0
  have hint_x1 : Integrable (fun x₁ : ℝ ↦ gauss1D 1 x₁) volume := integrable_gauss1D one_pos
  have hint_x1_abs : Integrable (fun x₁ : ℝ ↦ |x₁| * gauss1D 1 x₁) volume :=
    integrable_abs_mul_gauss1D one_pos
  have hsq_pt (x₁ : ℝ) : |x₁| ^ 2 * gauss1D 1 x₁ ≤ Real.exp (-(Real.pi / 2) * x₁ ^ 2) := by
    rw [gauss1D_def, one_mul, one_mul, sq_abs]
    have h1 : x₁ ^ 2 ≤ Real.exp ((Real.pi / 2) * x₁ ^ 2) := by
      have hadd := Real.add_one_le_exp ((Real.pi / 2) * x₁ ^ 2)
      have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [sq_nonneg x₁]
    calc x₁ ^ 2 * Real.exp (-(Real.pi * x₁ ^ 2))
      _ ≤ Real.exp ((Real.pi / 2) * x₁ ^ 2) * Real.exp (-(Real.pi * x₁ ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(Real.pi / 2) * x₁ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hint_x1_sq : Integrable (fun x₁ : ℝ ↦ |x₁| ^ 2 * gauss1D 1 x₁) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi / 2)).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun x₁ : ℝ ↦
        |x₁| ^ 2 * gauss1D 1 x₁).aestronglyMeasurable
      (.of_forall fun x₁ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gauss1D_nonneg zero_le_one _))]
        exact hsq_pt x₁)
  have hx1_abs_le : ∫ x₁ : ℝ, |x₁| * gauss1D 1 x₁ ≤ 2 := by
    calc ∫ x₁ : ℝ, |x₁| * gauss1D 1 x₁
      _ = ∫ x₁ in {x₁ : ℝ | (0 : ℝ) ≤ |x₁|}, |x₁| * gauss1D 1 x₁ := by simp [abs_nonneg]
      _ ≤ 2 * (1 : ℝ)⁻¹ * Real.exp (-(Real.pi / 4) * (1 * 0) ^ 2) :=
          setIntegral_abs_mul_gauss1D_tail_le one_pos le_rfl
      _ = 2 := by simp
  have hx1_sq_le : ∫ x₁ : ℝ, |x₁| ^ 2 * gauss1D 1 x₁ ≤ 4 := by
    calc ∫ x₁ : ℝ, |x₁| ^ 2 * gauss1D 1 x₁
      _ ≤ ∫ x₁ : ℝ, Real.exp (-(Real.pi / 2) * x₁ ^ 2) :=
          integral_mono hint_x1_sq
            (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi / 2)) hsq_pt
      _ = Real.sqrt 2 := by
          rw [integral_gaussian (Real.pi / 2),
            show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_ne_zero]]
      _ ≤ 4 := (by rw [Real.sqrt_le_left (by norm_num)]; norm_num : Real.sqrt 2 ≤ 2).trans
          (by norm_num)
  have hint_shift_plain (k : ℝ) :
      Integrable (fun u : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - k)) volume :=
    ((integrable_gauss1D hβ0).comp_sub_right k).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - k)).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hint_shift_abs (k : ℝ) :
      Integrable (fun u : ℝ ↦
        |u| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - k)) volume :=
    (integrable_shift_abs_gauss1D hβ0 k).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        |u| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - k)).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (gauss1D_nonneg hβ0.le _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (gauss1D_nonneg hβ0.le _))
  have hint_m_abs (m : ℕ) : Integrable (fun x₂ : ℝ ↦
      |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
        |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
      volume :=
    ((hint_shift_abs (shellFreq m)).add (hint_shift_abs (-shellFreq m))).congr
      (.of_forall fun _ ↦ by simp [sub_neg_eq_add])
  have hint_m_plain (m : ℕ) : Integrable (fun x₂ : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
        Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)) volume :=
    ((hint_shift_plain (shellFreq m)).add (hint_shift_plain (-shellFreq m))).congr
      (.of_forall fun _ ↦ by simp [sub_neg_eq_add])
  set gAbs : ℝ → ℝ := fun x₂ ↦ ∑ m ∈ Finset.range r,
    (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
      |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
  set gPlain : ℝ → ℝ := fun x₂ ↦ ∑ m ∈ Finset.range r,
    (Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
      Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
  have hgAbs_int : Integrable gAbs volume := integrable_finsetSum _ fun m _ ↦ hint_m_abs m
  have hgPlain_int : Integrable gPlain volume := integrable_finsetSum _ fun m _ ↦ hint_m_plain m
  have hsym (w : ℝ → ℝ) (hw : ∀ x, w (-x) = w x) (k : ℝ) :
      ∫ x₂ : ℝ, w x₂ * gauss1D β (x₂ + k) = ∫ x₂ : ℝ, w x₂ * gauss1D β (x₂ - k) := by
    rw [← integral_neg_eq_self (fun x₂ : ℝ ↦ w x₂ * gauss1D β (x₂ - k)) volume]
    refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
    have h1 : gauss1D β (-x₂ - k) = gauss1D β (x₂ + k) := by rw [← gauss1D_neg]; congr 1; ring
    dsimp only; rw [hw, h1]
  have hx2_abs : ∫ x₂, gAbs x₂ ≤ 3 * S₁ + 8 * β⁻¹ := by
    rw [integral_finsetSum _ fun m _ ↦ hint_m_abs m]
    calc ∑ m ∈ Finset.range r, ∫ x₂ : ℝ,
          (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
      _ = ∑ m ∈ Finset.range r, 2 * ∫ x₂ : ℝ,
            |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) *
              gauss1D β (x₂ - shellFreq m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_add (hint_shift_abs (shellFreq m))
            (by simpa [sub_neg_eq_add] using hint_shift_abs (-shellFreq m)),
            hsym (fun u ↦ |u| * Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2))) (by simp)]; ring
      _ ≤ ∑ m ∈ Finset.range r, 2 * ((3 / 2) * shellFreq m *
            Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2)) + 4 * (β * shellFreq m)⁻¹) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (integral_abs_mul_exp_mul_gauss1D_shift_le hβ (four_le_shellFreq m) ht0) zero_le_two
      _ = 3 * S₁ + 8 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_inv]
          congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ 3 * S₁ + 8 * β⁻¹ := by
          linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 8 * β⁻¹) (sum_inv_shellFreq_le r)]
  have hx2_plain : ∫ x₂, gPlain x₂ ≤ 2 * S₀ + 4 * β⁻¹ := by
    rw [integral_finsetSum _ fun m _ ↦ hint_m_plain m]
    calc ∑ m ∈ Finset.range r, ∫ x₂ : ℝ,
          (Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
      _ = ∑ m ∈ Finset.range r, 2 * ∫ x₂ : ℝ,
            Real.exp (-(4 * Real.pi ^ 2 * t.1 * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_add (hint_shift_plain (shellFreq m))
            (by simpa [sub_neg_eq_add] using hint_shift_plain (-shellFreq m)),
            hsym (fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2))) (by simp)]; ring
      _ ≤ ∑ m ∈ Finset.range r, 2 * (Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2)) +
            2 * (β * shellFreq m)⁻¹) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (integral_exp_mul_gauss1D_shift_le hβ (four_le_shellFreq m) ht0) zero_le_two
      _ = 2 * S₀ + 4 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_inv]
          congr 1
          · exact (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * S₀ + 4 * β⁻¹ := by
          linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 4 * β⁻¹) (sum_inv_shellFreq_le r)]
  have hx2_abs_nn : 0 ≤ ∫ x₂, gAbs x₂ :=
    integral_nonneg fun x₂ ↦ Finset.sum_nonneg fun m _ ↦
      add_nonneg (by positivity [gauss1D_nonneg hβ0.le (x₂ - shellFreq m)])
        (by positivity [gauss1D_nonneg hβ0.le (x₂ + shellFreq m)])
  have hx2_plain_nn : 0 ≤ ∫ x₂, gPlain x₂ :=
    integral_nonneg fun x₂ ↦ Finset.sum_nonneg fun m _ ↦
      add_nonneg (by positivity [gauss1D_nonneg hβ0.le (x₂ - shellFreq m)])
        (by positivity [gauss1D_nonneg hβ0.le (x₂ + shellFreq m)])
  have hexp_split (ξ : EuclideanSpace ℝ (Fin 3)) :
      Real.exp ((2 - t.1) * β * |ξ 0| - 4 * Real.pi ^ 2 * t.1 * ‖ξ‖ ^ 2) ≤
        Real.exp (2 * β * |ξ 0|) * Real.exp (-(4 * Real.pi ^ 2 * t.1 * ξ 2 ^ 2)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hnorm : ξ 2 ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : 0 ≤ t.1 * β * |ξ 0| := by positivity
    have h2 : 4 * Real.pi ^ 2 * t.1 * ξ 2 ^ 2 ≤ 4 * Real.pi ^ 2 * t.1 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    linarith
  have hg01 (ξ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ gauss1D β (ξ 0) * gauss1D 1 (ξ 1) :=
    mul_nonneg (gauss1D_nonneg hβ0.le _) (gauss1D_nonneg zero_le_one _)
  have hpt0 (ξ : EuclideanSpace ℝ (Fin 3)) : ‖inflationLinearFun α₀ γ hβ0 r t.1 0 ξ‖ ≤
      α₀ * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) * gAbs (ξ 2)) := by
    rw [inflationLinearFun_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      inflationFreqSchwartz_zero_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg (gauss1D_nonneg hβ0.le _),
      abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_gauss1D_diff_le hβ0 r (ξ 2)) (hg01 ξ)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα₀ (abs_nonneg (ξ 2)))
    refine (mul_le_mul (hexp_split ξ) h2 (by positivity [hg01 ξ]) (by positivity)).trans_eq ?_
    dsimp only [gAbs]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpt1 (ξ : EuclideanSpace ℝ (Fin 3)) : ‖inflationLinearFun α₀ γ hβ0 r t.1 1 ξ‖ ≤
      α₀ * γ * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) * gAbs (ξ 2)) := by
    rw [inflationLinearFun_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      inflationFreqSchwartz_one_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg hγ0,
      abs_of_nonneg (gauss1D_nonneg hβ0.le _), abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_gauss1D_diff_le hβ0 r (ξ 2)) (hg01 ξ)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hα₀ hγ0) (abs_nonneg (ξ 2)))
    refine (mul_le_mul (hexp_split ξ) h2 (by positivity [hg01 ξ]) (by positivity)).trans_eq ?_
    dsimp only [gAbs]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpt2 (ξ : EuclideanSpace ℝ (Fin 3)) : ‖inflationLinearFun α₀ γ hβ0 r t.1 2 ξ‖ ≤
      α₀ * ((|ξ 0| * Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) *
          gPlain (ξ 2)) +
      α₀ * γ * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * (|ξ 1| * gauss1D 1 (ξ 1)) *
          gPlain (ξ 2)) := by
    rw [inflationLinearFun_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      inflationFreqSchwartz_two_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg hα₀, abs_of_nonneg (gauss1D_nonneg hβ0.le _),
      abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have hlin : |ξ 0 + γ * ξ 1| ≤ |ξ 0| + γ * |ξ 1| := by
      simpa [abs_mul, abs_of_nonneg hγ0] using abs_add_le (ξ 0) (γ * ξ 1)
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_gauss1D_diff_le hβ0 r (ξ 2)) (hg01 ξ)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hlin hα₀) h1
      (mul_nonneg (hg01 ξ) (abs_nonneg _)) (by positivity)
    refine (mul_le_mul (hexp_split ξ) h2 (by positivity [hg01 ξ]) (by positivity)).trans_eq ?_
    dsimp only [gPlain]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_eq (j : Fin 3) : ‖inflationLinearPath α₀ γ hβ0 r t j‖ =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖inflationLinearFun α₀ γ hβ0 r t.1 j ξ‖ := by
    rw [inflationLinearPath_apply, L1.norm_eq_integral_norm]
    exact integral_congr_ae ((coeFn_inflationLinearLp α₀ γ hβ0 r t j).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  have hnorm01 (j : Fin 3) (c : ℝ) (hc : 0 ≤ c)
      (hpt : ∀ ξ, ‖inflationLinearFun α₀ γ hβ0 r t.1 j ξ‖ ≤
        c * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) * gAbs (ξ 2))) :
      ‖inflationLinearPath α₀ γ hβ0 r t j‖ ≤ c * K * (3 * S₁ + 8 * β⁻¹) := by
    rw [hnorm_eq j]
    have hdom := (integrable_euclideanSpace_fin3_prod hint_x0 hint_x1 hgAbs_int).const_mul c
    refine (integral_mono (integrable_inflationLinearFun α₀ γ hβ0 ht0 r j).norm hdom hpt).trans ?_
    rw [integral_const_mul, show ∫ ξ : EuclideanSpace ℝ (Fin 3), _ = _ from
      integral_euclideanSpace_fin3_prod (fun x₀ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀)
        (fun x₁ ↦ gauss1D 1 x₁) gAbs,
      integral_exp_mul_gauss1D hβ0, integral_gauss1D one_pos, mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx2_abs (by positivity)
  have hnorm0 := hnorm01 0 α₀ hα₀ hpt0
  have hnorm1 := hnorm01 1 (α₀ * γ) (mul_nonneg hα₀ hγ0) hpt1
  have hnorm2 : ‖inflationLinearPath α₀ γ hβ0 r t 2‖ ≤
      α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * S₀ + 4 * β⁻¹) := by
    rw [hnorm_eq 2]
    have hdom0 := (integrable_euclideanSpace_fin3_prod hint_x0_abs hint_x1 hgPlain_int).const_mul α₀
    have hdom1 := (integrable_euclideanSpace_fin3_prod hint_x0 hint_x1_abs hgPlain_int).const_mul
      (α₀ * γ)
    refine (integral_mono (integrable_inflationLinearFun α₀ γ hβ0 ht0 r 2).norm
      (hdom0.add hdom1) hpt2).trans ?_
    refine (integral_add hdom0 hdom1).trans_le ?_
    rw [integral_const_mul, integral_const_mul,
      show ∫ ξ : EuclideanSpace ℝ (Fin 3), _ = _ from integral_euclideanSpace_fin3_prod
        (fun x₀ ↦ |x₀| * Real.exp (2 * β * |x₀|) * gauss1D β x₀) (fun x₁ ↦ gauss1D 1 x₁) gPlain,
      show ∫ ξ : EuclideanSpace ℝ (Fin 3), _ = _ from integral_euclideanSpace_fin3_prod
        (fun x₀ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀) (fun x₁ ↦ |x₁| * gauss1D 1 x₁) gPlain,
      integral_abs_mul_exp_mul_gauss1D hβ0, integral_exp_mul_gauss1D hβ0,
      integral_gauss1D one_pos, mul_one]
    have h1 : α₀ * (β⁻¹ * K₁ * ∫ x₂, gPlain x₂) +
        α₀ * γ * (K * (∫ x₁, |x₁| * gauss1D 1 x₁) * ∫ x₂, gPlain x₂) ≤
        α₀ * (β⁻¹ * K₁ + 2 * γ * K) * ∫ x₂, gPlain x₂ := by
      linarith [mul_le_mul_of_nonneg_left hx1_abs_le
        (by positivity : 0 ≤ α₀ * γ * K * ∫ x₂, gPlain x₂)]
    exact h1.trans (mul_le_mul_of_nonneg_left hx2_plain (by positivity))
  have hint_m (j : Fin 3) : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((|ξ 1| : ℝ) : ℂ) * inflationLinearPath α₀ γ hβ0 r t j ξ) volume := by
    have hae : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          ((|ξ 1| : ℝ) : ℂ) * inflationLinearPath α₀ γ hβ0 r t j ξ) =ᵐ[volume]
        fun ξ ↦ ((|ξ 1| : ℝ) : ℂ) * inflationLinearFun α₀ γ hβ0 r t.1 j ξ :=
      (coeFn_inflationLinearLp α₀ γ hβ0 r t j).mono fun ξ hξ ↦ by
        simp only [inflationLinearPath_apply, hξ]
    refine Integrable.congr ?_ hae.symm
    have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ((|ξ 1| : ℝ) : ℂ) * inflationLinearFun α₀ γ hβ0 r t.1 j ξ) volume :=
      (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.abs)).aestronglyMeasurable.mul
        (integrable_inflationLinearFun α₀ γ hβ0 ht0 r j).aestronglyMeasurable
    match j with
    | 0 =>
      refine ((integrable_euclideanSpace_fin3_prod hint_x0 hint_x1_abs hgAbs_int).const_mul α₀
        ).mono' hmeas (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hpt0 ξ) (abs_nonneg _)).trans_eq (by ring)
    | 1 =>
      refine ((integrable_euclideanSpace_fin3_prod hint_x0 hint_x1_abs hgAbs_int).const_mul
        (α₀ * γ)).mono' hmeas (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hpt1 ξ) (abs_nonneg _)).trans_eq (by ring)
    | 2 =>
      have hd0 := (integrable_euclideanSpace_fin3_prod hint_x0_abs hint_x1_abs hgPlain_int
        ).const_mul α₀
      have hd1 := (integrable_euclideanSpace_fin3_prod hint_x0 hint_x1_sq hgPlain_int
        ).const_mul (α₀ * γ)
      refine (hd0.add hd1).mono' hmeas (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hpt2 ξ) (abs_nonneg _)).trans_eq (by
        dsimp only [Pi.add_apply]; ring)
  have hmom_eq (j : Fin 3) :
      (∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t j ξ‖) =
        ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearFun α₀ γ hβ0 r t.1 j ξ‖ :=
    integral_congr_ae ((coeFn_inflationLinearLp α₀ γ hβ0 r t j).mono fun ξ hξ ↦ by
      dsimp only; rw [inflationLinearPath_apply, hξ])
  have hmom_int (j : Fin 3) : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      |ξ 1| * ‖inflationLinearFun α₀ γ hβ0 r t.1 j ξ‖) volume :=
    (hint_m j).norm.congr ((coeFn_inflationLinearLp α₀ γ hβ0 r t j).mono fun ξ hξ ↦ by
      simp only [inflationLinearPath_apply, hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (abs_nonneg _)])
  have hmom01 (j : Fin 3) (c : ℝ) (hc : 0 ≤ c)
      (hpt : ∀ ξ, ‖inflationLinearFun α₀ γ hβ0 r t.1 j ξ‖ ≤
        c * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) * gAbs (ξ 2))) :
      ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t j ξ‖ ≤
        2 * c * K * (3 * S₁ + 8 * β⁻¹) := by
    rw [hmom_eq j]
    have hdom := (integrable_euclideanSpace_fin3_prod hint_x0 hint_x1_abs hgAbs_int).const_mul c
    refine (integral_mono (hmom_int j) hdom fun ξ ↦
      (mul_le_mul_of_nonneg_left (hpt ξ) (abs_nonneg _)).trans_eq (by ring)).trans ?_
    rw [integral_const_mul, show ∫ ξ : EuclideanSpace ℝ (Fin 3), _ = _ from
      integral_euclideanSpace_fin3_prod (fun x₀ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀)
        (fun x₁ ↦ |x₁| * gauss1D 1 x₁) gAbs, integral_exp_mul_gauss1D hβ0]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hx1_abs_le hK_nn) hx2_abs hx2_abs_nn
      (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 hc).trans_eq (by ring)
  have hmom0 := hmom01 0 α₀ hα₀ hpt0
  have hmom1 : ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t 1 ξ‖ ≤
      2 * α₀ * γ * K * (3 * S₁ + 8 * β⁻¹) := by
    simpa [mul_assoc] using hmom01 1 (α₀ * γ) (mul_nonneg hα₀ hγ0) hpt1
  have hmom2 : ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖inflationLinearPath α₀ γ hβ0 r t 2 ξ‖ ≤
      2 * α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * S₀ + 4 * β⁻¹) := by
    rw [hmom_eq 2]
    have hd0 := (integrable_euclideanSpace_fin3_prod hint_x0_abs hint_x1_abs hgPlain_int
      ).const_mul α₀
    have hd1 := (integrable_euclideanSpace_fin3_prod hint_x0 hint_x1_sq hgPlain_int
      ).const_mul (α₀ * γ)
    refine (integral_mono (hmom_int 2) (hd0.add hd1) fun ξ ↦
      (mul_le_mul_of_nonneg_left (hpt2 ξ) (abs_nonneg _)).trans_eq (by
        dsimp only [Pi.add_apply]; ring)).trans ?_
    refine (integral_add hd0 hd1).trans_le ?_
    rw [integral_const_mul, integral_const_mul,
      show ∫ ξ : EuclideanSpace ℝ (Fin 3), _ = _ from integral_euclideanSpace_fin3_prod
        (fun x₀ ↦ |x₀| * Real.exp (2 * β * |x₀|) * gauss1D β x₀)
        (fun x₁ ↦ |x₁| * gauss1D 1 x₁) gPlain,
      show ∫ ξ : EuclideanSpace ℝ (Fin 3), _ = _ from integral_euclideanSpace_fin3_prod
        (fun x₀ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀)
        (fun x₁ ↦ |x₁| ^ 2 * gauss1D 1 x₁) gPlain,
      integral_abs_mul_exp_mul_gauss1D hβ0, integral_exp_mul_gauss1D hβ0]
    have h1 : α₀ * (β⁻¹ * K₁ * (∫ x₁, |x₁| * gauss1D 1 x₁) * ∫ x₂, gPlain x₂) +
        α₀ * γ * (K * (∫ x₁, |x₁| ^ 2 * gauss1D 1 x₁) * ∫ x₂, gPlain x₂) ≤
        2 * α₀ * (β⁻¹ * K₁ + 2 * γ * K) * ∫ x₂, gPlain x₂ := by
      have hm1 := mul_le_mul_of_nonneg_left hx1_abs_le
        (by positivity : 0 ≤ α₀ * β⁻¹ * K₁ * ∫ x₂, gPlain x₂)
      have hm2 := mul_le_mul_of_nonneg_left hx1_sq_le
        (by positivity : 0 ≤ α₀ * γ * K * ∫ x₂, gPlain x₂)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hx2_plain (by positivity))
  exact ⟨hnorm0, hnorm1, hnorm2, hint_m, hmom0, hmom1, hmom2⟩

/-- Uniform `L^∞([0, 1])` bound on coordinate `0` of `inflationLinearPath`. -/
theorem norm_inflationLinearPath_zero_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 0‖ ≤
      α₀ * gaussExpWeightConst * (3 * (4 : ℝ) ^ (r + 1) + 8) := by
  have hb := (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r t).1
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα₀ gaussExpWeightConst_pos.le))
  have hS₁ : ∑ m ∈ Finset.range r,
      shellFreq m * Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2)) ≤ (4 : ℝ) ^ (r + 1) :=
    (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (shellFreq_pos m).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := t.2.1; positivity)))).trans
      (sum_shellFreq_le r)
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  linarith

/-- Uniform `L^∞([0, 1])` bound on `‖U₁ t 1‖ + ‖U₁ t 2‖`. -/
theorem norm_inflationLinearPath_one_add_two_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 1‖ +
      ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 2‖ ≤
      α₀ * γ * gaussExpWeightConst * (3 * (4 : ℝ) ^ (r + 1) + 8) +
      α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) * (2 * (r : ℝ) + 4) := by
  have hB := norm_inflationLinearPath_bounds hα₀ hγ0 hβ r t
  have hS₁ : ∑ m ∈ Finset.range r,
      shellFreq m * Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2)) ≤ (4 : ℝ) ^ (r + 1) :=
    (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (shellFreq_pos m).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := t.2.1; positivity)))).trans
      (sum_shellFreq_le r)
  have hS₀ : ∑ m ∈ Finset.range r,
      Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2)) ≤ (r : ℝ) :=
    (Finset.sum_le_sum fun m _ ↦
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := t.2.1; positivity))).trans (by simp)
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  have hK_nn : 0 ≤ gaussExpWeightConst := gaussExpWeightConst_pos.le
  have hK₁_nn : 0 ≤ gaussAbsExpWeightConst := gaussAbsExpWeightConst_nonneg
  have h1 : ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 1‖ ≤
      α₀ * γ * gaussExpWeightConst * (3 * (4 : ℝ) ^ (r + 1) + 8) :=
    hB.2.1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h2 : ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 2‖ ≤
      α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) * (2 * (r : ℝ) + 4) :=
    hB.2.2.1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith

private lemma integral_rpow_half_sum_S1_le {t : ℝ} (ht0 : 0 ≤ t) (r : ℕ) :
    ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) *
      (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) ≤
      6 := by
  by_cases ht : t = 0
  · subst ht; simp
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  have hint_m (m : ℕ) : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))) (Ioo (0 : ℝ) t) volume :=
    ((integrableOn_rpow_half_mul_exp ht0
      (by positivity : 0 ≤ Real.pi ^ 2 * shellFreq m ^ 2)).const_mul (shellFreq m)).congr
      (.of_forall fun _ ↦ by ring_nf)
  have hrew : (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) =
      fun s ↦ ∑ m ∈ Finset.range r, (t - s) ^ (-1 / 2 : ℝ) *
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) := by
    ext s; exact Finset.mul_sum _ _ _
  rw [hrew, integral_finsetSum _ fun m _ ↦ hint_m m]
  exact sum_lacunary_duhamel_exp_le htpos r

private lemma integral_rpow_half_sum_S0_le {t : ℝ} (ht0 : 0 ≤ t) (r : ℕ) :
    ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) *
      (∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) ≤ 2 := by
  by_cases ht : t = 0
  · subst ht; simp
  have hint_m (m : ℕ) : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) (Ioo (0 : ℝ) t) volume :=
    (integrableOn_rpow_half_mul_exp ht0
      (by positivity : 0 ≤ Real.pi ^ 2 * shellFreq m ^ 2)).congr (.of_forall fun _ ↦ by ring_nf)
  have hint_m' (m : ℕ) : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))) (Ioo (0 : ℝ) t) volume :=
    ((hint_m m).const_mul (shellFreq m)).congr (.of_forall fun _ ↦ by ring)
  have hle : ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) *
        (∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) ≤
      (1 / 4 : ℝ) * ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) *
        (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) := by
    rw [← integral_const_mul]
    have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
        ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))
        (Ioo (0 : ℝ) t) volume :=
      (integrable_finsetSum _ fun m _ ↦ hint_m m).congr
        (.of_forall fun s ↦ (Finset.mul_sum _ _ _).symm)
    have h2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
        ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))
        (Ioo (0 : ℝ) t) volume :=
      (integrable_finsetSum _ fun m _ ↦ hint_m' m).congr
        (.of_forall fun s ↦ (Finset.mul_sum _ _ _).symm)
    refine setIntegral_mono_on h1 (h2.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
    have hr_nn : 0 ≤ (t - s) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
    have hsum : ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤
        (1 / 4 : ℝ) * ∑ m ∈ Finset.range r,
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hk4 := four_le_shellFreq m
      have he := (Real.exp_pos (-(Real.pi ^ 2 * s * shellFreq m ^ 2))).le
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsum hr_nn).trans_eq (by ring)
  linarith [integral_rpow_half_sum_S1_le ht0 r]

private lemma integrableOn_S1_of_Ioo {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))
      (Ioo (0 : ℝ) t) volume :=
  (integrable_finsetSum _ fun m _ ↦ ((integrableOn_rpow_half_mul_exp ht
    (by positivity : 0 ≤ Real.pi ^ 2 * shellFreq m ^ 2)).const_mul (shellFreq m)).congr
    (.of_forall fun _ ↦ by ring_nf)).congr (.of_forall fun s ↦ (Finset.mul_sum _ _ _).symm)

private lemma integrableOn_S0_of_Ioo {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))
      (Ioo (0 : ℝ) t) volume :=
  (integrable_finsetSum _ fun m _ ↦ (integrableOn_rpow_half_mul_exp ht
    (by positivity : 0 ≤ Real.pi ^ 2 * shellFreq m ^ 2)).congr
    (.of_forall fun _ ↦ by ring_nf)).congr (.of_forall fun s ↦ (Finset.mul_sum _ _ _).symm)

private lemma integral_rpow_half_norm_le_of_S1 {α₀ γ β c : ℝ} (hc : 0 ≤ c) (hβ : 1 ≤ β) (r : ℕ)
    (t : Set.Icc (0 : ℝ) 1) (j : Fin 3)
    (hb : ∀ s : Set.Icc (0 : ℝ) 1,
      ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r s j‖ ≤
        c * (3 * (∑ m ∈ Finset.range r,
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s.1 * shellFreq m ^ 2))) + 8 * β⁻¹)) :
    ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
        ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r (clamp01Icc s) j‖ ≤
      34 * c := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have ⟨hr_int, hr_eq⟩ := integrableOn_rpow_half_Ioo t.2.1
  have hS1_int := integrableOn_S1_of_Ioo t.2.1 r
  have hdom : IntegrableOn (fun s : ℝ ↦ c * (3 * ((t.1 - s) ^ (-1 / 2 : ℝ) *
      ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
      (8 * β⁻¹) * (t.1 - s) ^ (-1 / 2 : ℝ))) (Ioo (0 : ℝ) t.1) volume :=
    ((hS1_int.const_mul 3).add (hr_int.const_mul (8 * β⁻¹))).const_mul c
  refine (setIntegral_mono_on
    (integrableOn_rpow_half_norm_wienerPath (inflationLinearPath α₀ γ hβ0 r) j t) hdom
    measurableSet_Ioo fun s hs ↦ ?_).trans ?_
  · have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    have hbs := hb (clamp01Icc s); rw [hcl] at hbs
    exact (mul_le_mul_of_nonneg_left hbs (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)).trans_eq
      (by ring)
  · rw [integral_const_mul,
      show ∫ s in Ioo (0 : ℝ) t.1, (_ + _) = (∫ s in Ioo (0 : ℝ) t.1, _) + ∫ s in Ioo (0 : ℝ) t.1, _
        from integral_add (hS1_int.const_mul 3) (hr_int.const_mul (8 * β⁻¹)),
      integral_const_mul, integral_const_mul, hr_eq]
    have h1 := integral_rpow_half_sum_S1_le t.2.1 r
    have hsq : Real.sqrt t.1 ≤ 1 := Real.sqrt_le_one.mpr t.2.2
    have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
    have hinner : 3 * (∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
        ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
        8 * β⁻¹ * (2 * Real.sqrt t.1) ≤ 34 := by
      nlinarith [Real.sqrt_nonneg t.1]
    linarith [mul_le_mul_of_nonneg_left hinner hc]

/-- Uniform Duhamel-weight integral bound on `‖U₁ s 0‖` (independent of `r` and `β ≥ 1`). -/
theorem integral_rpow_half_norm_inflationLinearPath_zero_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) t.1,
        (t.1 - s) ^ (-1 / 2 : ℝ) *
          ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r (clamp01Icc s) 0‖ ≤
      34 * α₀ * gaussExpWeightConst := by
  simpa [mul_assoc] using integral_rpow_half_norm_le_of_S1
    (mul_nonneg hα₀ gaussExpWeightConst_pos.le) hβ r t 0 fun s ↦
      (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r s).1

/-- Uniform Duhamel-weight integral bound on `‖U₁ s 1‖ + ‖U₁ s 2‖` (independent of `r`). -/
theorem integral_rpow_half_norm_inflationLinearPath_one_add_two_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
        (‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r (clamp01Icc s) 1‖ +
          ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r (clamp01Icc s) 2‖) ≤
      58 * α₀ * γ * gaussExpWeightConst + 12 * α₀ * β⁻¹ * gaussAbsExpWeightConst := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have ⟨hr_int, hr_eq⟩ := integrableOn_rpow_half_Ioo t.2.1
  have hS0_int := integrableOn_S0_of_Ioo t.2.1 r
  have hK_nn : 0 ≤ gaussExpWeightConst := gaussExpWeightConst_pos.le
  have hK₁_nn : 0 ≤ gaussAbsExpWeightConst := gaussAbsExpWeightConst_nonneg
  have hsq : Real.sqrt t.1 ≤ 1 := Real.sqrt_le_one.mpr t.2.2
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  have hlhs1 := integrableOn_rpow_half_norm_wienerPath (inflationLinearPath α₀ γ hβ0 r) 1 t
  have hlhs2 := integrableOn_rpow_half_norm_wienerPath (inflationLinearPath α₀ γ hβ0 r) 2 t
  rw [show (fun s : ℝ ↦ (t.1 - s) ^ (-1 / 2 : ℝ) *
      (‖inflationLinearPath α₀ γ hβ0 r (clamp01Icc s) 1‖ +
        ‖inflationLinearPath α₀ γ hβ0 r (clamp01Icc s) 2‖)) =
      fun s ↦ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖inflationLinearPath α₀ γ hβ0 r (clamp01Icc s) 1‖ +
        (t.1 - s) ^ (-1 / 2 : ℝ) * ‖inflationLinearPath α₀ γ hβ0 r (clamp01Icc s) 2‖ from by
          ext s; ring,
    integral_add hlhs1 hlhs2]
  have hI1 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
        ‖inflationLinearPath α₀ γ hβ0 r (clamp01Icc s) 1‖ ≤
      34 * α₀ * γ * gaussExpWeightConst := by
    simpa [mul_assoc] using integral_rpow_half_norm_le_of_S1 (by positivity) hβ r t 1 fun s ↦
      (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r s).2.1
  have hI2 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
        ‖inflationLinearPath α₀ γ hβ0 r (clamp01Icc s) 2‖ ≤
      24 * α₀ * γ * gaussExpWeightConst + 12 * α₀ * β⁻¹ * gaussAbsExpWeightConst := by
    set C₂ := α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst)
    have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hdom : IntegrableOn (fun s : ℝ ↦ C₂ * (2 * ((t.1 - s) ^ (-1 / 2 : ℝ) *
        ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
        (4 * β⁻¹) * (t.1 - s) ^ (-1 / 2 : ℝ))) (Ioo (0 : ℝ) t.1) volume :=
      ((hS0_int.const_mul 2).add (hr_int.const_mul (4 * β⁻¹))).const_mul C₂
    refine (setIntegral_mono_on hlhs2 hdom measurableSet_Ioo fun s hs ↦ ?_).trans ?_
    · have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      have hb := (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)).2.2.1
      rw [hcl] at hb
      exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)).trans_eq
        (by ring)
    · rw [integral_const_mul,
        show ∫ s in Ioo (0 : ℝ) t.1, (_ + _) =
            (∫ s in Ioo (0 : ℝ) t.1, _) + ∫ s in Ioo (0 : ℝ) t.1, _
          from integral_add (hS0_int.const_mul 2) (hr_int.const_mul (4 * β⁻¹)),
        integral_const_mul, integral_const_mul, hr_eq]
      have h1 := integral_rpow_half_sum_S0_le t.2.1 r
      have hinner : 2 * (∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
          ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
          4 * β⁻¹ * (2 * Real.sqrt t.1) ≤ 12 := by
        nlinarith [Real.sqrt_nonneg t.1]
      have h2 := mul_le_mul_of_nonneg_left hinner hC₂_nn
      dsimp only [C₂] at h2; linarith
  linarith

end LinearBounds

/-! ### 4. Sharp upper bounds on the second Picard iterate `U₂ = ℬ(U₁, U₁)` -/

section SecondIterateUpper

private lemma integral_sq_S1_shift_le (β : ℝ) (r : ℕ) :
    ∫ s in Ioo (0 : ℝ) 1,
      (3 * (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
        8 * β⁻¹) ^ 2 ≤
      18 * (r : ℝ) + 128 * β⁻¹ ^ 2 := by
  set S₁ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  have hS1_sq_int : IntegrableOn (fun s ↦ S₁ s ^ 2) (Ioo (0 : ℝ) 1) volume :=
    ((by dsimp only [S₁]; fun_prop : Continuous fun s ↦ S₁ s ^ 2).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hdom : IntegrableOn (fun s ↦ 18 * S₁ s ^ 2 + 128 * β⁻¹ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hS1_sq_int.const_mul 18).add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  calc ∫ s in Ioo (0 : ℝ) 1, (3 * S₁ s + 8 * β⁻¹) ^ 2
    _ ≤ ∫ s in Ioo (0 : ℝ) 1, (18 * S₁ s ^ 2 + 128 * β⁻¹ ^ 2) :=
        setIntegral_mono_on
          ((by dsimp only [S₁]; fun_prop : Continuous fun s ↦ (3 * S₁ s + 8 * β⁻¹) ^ 2
            ).integrableOn_Icc.mono_set Ioo_subset_Icc_self) hdom measurableSet_Ioo fun s _ ↦ by
          nlinarith [sq_nonneg (3 * S₁ s - 8 * β⁻¹)]
    _ = 18 * (∫ s in Ioo (0 : ℝ) 1, S₁ s ^ 2) + 128 * β⁻¹ ^ 2 := by
        rw [show ∫ s in Ioo (0 : ℝ) 1, (18 * S₁ s ^ 2 + 128 * β⁻¹ ^ 2) =
            (∫ s in Ioo (0 : ℝ) 1, 18 * S₁ s ^ 2) + ∫ _s in Ioo (0 : ℝ) 1, 128 * β⁻¹ ^ 2 from
          integral_add (hS1_sq_int.const_mul 18) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
          integral_const_mul]
        simp
    _ ≤ 18 * (r : ℝ) + 128 * β⁻¹ ^ 2 := by linarith [integral_sum_lacunary_sq_le r]

private lemma integral_l1_product_k1_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    let c : ℝ := if k = 0 then 1 else γ
    ‖weightedOseenTerm (lt_of_lt_of_le zero_lt_one hβ).le j k 1
        (inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r)
        (inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r) t‖ ≤
      8 * Real.pi * α₀ ^ 2 * c * γ * gaussExpWeightConst ^ 2 *
        (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) := by
  intro c
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  set U₁ := inflationLinearPath α₀ γ hβ0 r
  set K := gaussExpWeightConst
  set S₁ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  set b : ℝ → ℝ := fun s ↦ 8 * Real.pi * α₀ ^ 2 * c * γ * K ^ 2 * (3 * S₁ s + 8 * β⁻¹) ^ 2
  have hc_nn : 0 ≤ c := by rcases hk with rfl | rfl <;> simp [c, hγ0]
  have hb_cont : Continuous b := by dsimp only [b, S₁]; fun_prop
  have hb_int : IntegrableOn b (Ioo (0 : ℝ) t.1) volume :=
    (hb_cont.integrableOn_Icc).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2))
  have hnorm := norm_weightedOseenTerm_one_le hβ0.le j k U₁ U₁ t hb_int
    (fun s _ ↦ (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)).2.2.2.1 k)
    (fun s _ ↦ (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)).2.2.2.1 1)
    (fun s hs ↦ by
      have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      have hB := norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)
      rw [hcl] at hB
      have hK_nn : 0 ≤ K := gaussExpWeightConst_pos.le
      have hS1_nn : 0 ≤ S₁ s :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (shellFreq_pos m).le (Real.exp_pos _).le
      have hUk : ‖U₁ (clamp01Icc s) k‖ ≤ α₀ * c * K * (3 * S₁ s + 8 * β⁻¹) := by
        rcases hk with rfl | rfl <;> [simpa [c, U₁, K] using hB.1; simpa [c, U₁, K] using hB.2.1]
      have hMk : ∫ ξ : EuclideanSpace ℝ (Fin 3), |ξ 1| * ‖U₁ (clamp01Icc s) k ξ‖ ≤
          2 * α₀ * c * K * (3 * S₁ s + 8 * β⁻¹) := by
        rcases hk with rfl | rfl
        · simpa [c, U₁, K] using hB.2.2.2.2.1
        · simpa [c, U₁, K] using hB.2.2.2.2.2.1
      have h1 := mul_le_mul hMk hB.2.1 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hUk hB.2.2.2.2.2.1
        (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      dsimp only [b]; nlinarith [Real.pi_pos])
  refine hnorm.trans ?_
  have hb_nn (s : ℝ) : 0 ≤ b s := by
    dsimp only [b]; have hK := gaussExpWeightConst_pos.le; positivity
  have hmono : ∫ s in Ioo (0 : ℝ) t.1, b s ≤ ∫ s in Ioo (0 : ℝ) 1, b s :=
    setIntegral_mono_set ((hb_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (.of_forall hb_nn) (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
  refine hmono.trans ?_
  dsimp only [b]; rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_sq_S1_shift_le β r)
    (by have := gaussExpWeightConst_pos.le; positivity)

private lemma integral_l1_product_21_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    ‖weightedOseenTerm (lt_of_lt_of_le zero_lt_one hβ).le j 2 1
        (inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r)
        (inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r) t‖ ≤
      8 * Real.pi * α₀ ^ 2 * γ * gaussExpWeightConst *
        (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) *
        (6 + 3 * β⁻¹ + 16 * β⁻¹ * (r : ℝ) + 32 * β⁻¹ ^ 2) := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  set U₁ := inflationLinearPath α₀ γ hβ0 r
  set K := gaussExpWeightConst; set K₁ := gaussAbsExpWeightConst
  set S₁ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  set S₀ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  set C := 8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁ + 2 * γ * K)
  set b : ℝ → ℝ := fun s ↦ C * ((2 * S₀ s + 4 * β⁻¹) * (3 * S₁ s + 8 * β⁻¹))
  have hb_cont : Continuous b := by dsimp only [b, S₀, S₁]; fun_prop
  have hb_int : IntegrableOn b (Ioo (0 : ℝ) t.1) volume :=
    (hb_cont.integrableOn_Icc).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2))
  have hK_nn : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁_nn : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hnorm := norm_weightedOseenTerm_one_le hβ0.le j 2 U₁ U₁ t hb_int
    (fun s _ ↦ (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)).2.2.2.1 2)
    (fun s _ ↦ (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)).2.2.2.1 1)
    (fun s hs ↦ by
      have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      have hB := norm_inflationLinearPath_bounds hα₀ hγ0 hβ r (clamp01Icc s)
      rw [hcl] at hB
      have h1 := mul_le_mul hB.2.2.2.2.2.2 hB.2.1 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hB.2.2.1 hB.2.2.2.2.2.1
        (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      dsimp only [b, C]; nlinarith [Real.pi_pos])
  refine hnorm.trans ?_
  have hb_nn (s : ℝ) : 0 ≤ b s := by
    dsimp only [b]
    have : 0 ≤ S₁ s := Finset.sum_nonneg fun m _ ↦
      mul_nonneg (shellFreq_pos m).le (Real.exp_pos _).le
    have : 0 ≤ S₀ s := Finset.sum_nonneg fun m _ ↦ (Real.exp_pos _).le
    positivity
  have hmono : ∫ s in Ioo (0 : ℝ) t.1, b s ≤ ∫ s in Ioo (0 : ℝ) 1, b s :=
    setIntegral_mono_set ((hb_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (.of_forall hb_nn) (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
  refine hmono.trans ?_
  have hI_S1 : ∫ s in Ioo (0 : ℝ) 1, S₁ s ≤ 1 / 4 := by
    have hint_m (m : ℕ) : IntegrableOn (fun s : ℝ ↦
        shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) (Ioo (0 : ℝ) 1) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    rw [integral_finsetSum _ fun m _ ↦ hint_m m]
    have hm_le (m : ℕ) : ∫ s in Ioo (0 : ℝ) 1,
        shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤
        (Real.pi ^ 2 * shellFreq m)⁻¹ := by
      set a := Real.pi ^ 2 * shellFreq m ^ 2
      have ha : 0 < a := by positivity [shellFreq_pos m]
      rw [show (fun s : ℝ ↦ shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) =
          fun s ↦ shellFreq m * Real.exp (-a * s) from funext fun s ↦ by dsimp only [a]; ring_nf,
        integral_const_mul]
      have h1 : ∫ s in Ioo (0 : ℝ) 1, Real.exp (-a * s) ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) :=
        setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
          (.of_forall fun _ ↦ (Real.exp_pos _).le) Ioo_subset_Ioi_self.eventuallySubset
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0] at h1
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h1
      refine (mul_le_mul_of_nonneg_left h1 (shellFreq_pos m).le).trans_eq ?_
      dsimp only [a]; field_simp [Real.pi_ne_zero, (shellFreq_pos m).ne']
    calc ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) 1,
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
      _ ≤ ∑ m ∈ Finset.range r, (Real.pi ^ 2 * shellFreq m)⁻¹ := Finset.sum_le_sum fun m _ ↦ hm_le m
      _ = (Real.pi ^ 2)⁻¹ * ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_inv _ _
      _ ≤ (Real.pi ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (sum_inv_shellFreq_le r) (by positivity)
      _ ≤ 1 / 4 := by
          rw [mul_one, inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hI_S0 : ∫ s in Ioo (0 : ℝ) 1, S₀ s ≤ (r : ℝ) := by
    calc ∫ s in Ioo (0 : ℝ) 1, S₀ s
      _ ≤ ∫ _s in Ioo (0 : ℝ) 1, (r : ℝ) := setIntegral_mono_on
          ((by dsimp only [S₀]; fun_prop : Continuous S₀).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo fun s hs ↦ (Finset.sum_le_sum fun m _ ↦ Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (by have := hs.1.le; positivity))).trans (by simp)
      _ = (r : ℝ) := by simp
  have hI_cross : ∫ s in Ioo (0 : ℝ) 1, S₁ s * S₀ s ≤ 1 := integral_sum_lacunary_cross_le r
  have hint_cross : IntegrableOn (fun s ↦ S₁ s * S₀ s) (Ioo (0 : ℝ) 1) volume :=
    ((by dsimp only [S₁, S₀]; fun_prop : Continuous fun s ↦ S₁ s * S₀ s).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint_S1 : IntegrableOn S₁ (Ioo (0 : ℝ) 1) volume :=
    ((by dsimp only [S₁]; fun_prop : Continuous S₁).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_S0 : IntegrableOn S₀ (Ioo (0 : ℝ) 1) volume :=
    ((by dsimp only [S₀]; fun_prop : Continuous S₀).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hstep : ∫ s in Ioo (0 : ℝ) 1, (2 * S₀ s + 4 * β⁻¹) * (3 * S₁ s + 8 * β⁻¹) ≤
      6 + 3 * β⁻¹ + 16 * β⁻¹ * (r : ℝ) + 32 * β⁻¹ ^ 2 := by
    have hrew : (fun s ↦ (2 * S₀ s + 4 * β⁻¹) * (3 * S₁ s + 8 * β⁻¹)) =
        fun s ↦ (6 * (S₁ s * S₀ s) + 12 * β⁻¹ * S₁ s) +
          (16 * β⁻¹ * S₀ s + 32 * β⁻¹ ^ 2) := by ext s; ring
    have ha1 : IntegrableOn (fun s ↦ 6 * (S₁ s * S₀ s) + 12 * β⁻¹ * S₁ s)
        (Ioo (0 : ℝ) 1) volume :=
      (hint_cross.const_mul 6).add (hint_S1.const_mul (12 * β⁻¹))
    have ha2 : IntegrableOn (fun s ↦ 16 * β⁻¹ * S₀ s + 32 * β⁻¹ ^ 2)
        (Ioo (0 : ℝ) 1) volume :=
      (hint_S0.const_mul (16 * β⁻¹)).add
        (integrableOn_const (C := 32 * β⁻¹ ^ 2) (hs := measure_Ioo_lt_top.ne))
    rw [hrew,
      integral_add ha1 ha2,
      integral_add (hint_cross.const_mul 6) (hint_S1.const_mul (12 * β⁻¹)),
      integral_add (hint_S0.const_mul (16 * β⁻¹))
        (integrableOn_const (C := 32 * β⁻¹ ^ 2) (hs := measure_Ioo_lt_top.ne)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
      one_mul]
    have hβinv : 0 ≤ β⁻¹ := by positivity
    nlinarith
  dsimp only [b]; rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hstep hC_nn

/-- Sharp upper bound on coordinate `0` of the second iterate `U₂ = weightedOseenBilinear U₁ U₁`. -/
theorem norm_weightedOseenBilinear_inflationLinearPath_zero_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    let hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let M₀ := α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8)
    let M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) +
      α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let cβ := 4 * Real.sqrt (2 * Real.pi / β)
    ‖weightedOseenBilinear hβ0.le U₁ U₁ t 0‖ ≤
      2 * cβ * (M₀ + M₁₂) * M₀ +
      8 * Real.pi * α₀ ^ 2 * γ * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) +
      8 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) +
      8 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁ + 2 * γ * K) *
        (6 + 3 * β⁻¹ + 16 * β⁻¹ * (r : ℝ) + 32 * β⁻¹ ^ 2) +
      (34 * α₀ * K + 58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁) * M₂ := by
  intro hβ0 U₁ K K₁ M₀ M₁₂ M₂ cβ
  have hM₂_nn : 0 ≤ M₂ := by
    have := gaussExpWeightConst_pos.le; have := gaussAbsExpWeightConst_nonneg
    dsimp only [M₂]; positivity
  have hU2 (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 2‖ ≤ M₂ := by
    have hB := (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r s).2.2.1
    have hS0 : ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s.1 * shellFreq m ^ 2)) ≤ (r : ℝ) :=
      (Finset.sum_le_sum fun m _ ↦
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := s.2.1; positivity))).trans (by simp)
    have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
    have hK := gaussExpWeightConst_pos.le; have hK₁ := gaussAbsExpWeightConst_nonneg
    exact hB.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hgen := (norm_weightedOseenBilinear_le_of_bounds hβ0 U₁ hM₂_nn
    (norm_inflationLinearPath_zero_le hα₀ hγ0 hβ r)
    (norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ r) hU2 t
    (integral_rpow_half_norm_inflationLinearPath_zero_le hα₀ hγ0 hβ r t)
    (integral_rpow_half_norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ r t)
    (fun j ↦ by
      have h := integral_l1_product_k1_le hα₀ hγ0 hβ r t j (Or.inl rfl)
      simp only [↓reduceIte, mul_one, mul_assoc] at h; exact h)
    (fun j ↦ by
      have h := integral_l1_product_k1_le hα₀ hγ0 hβ r t j (Or.inr rfl)
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, mul_assoc, ← sq] at h; exact h)
    (fun j ↦ integral_l1_product_21_le hα₀ hγ0 hβ r t j)).1
  linarith

/-- Sharp upper bound on `‖U₂ t 1‖ + ‖U₂ t 2‖` separating `β^{-1/2}`-gain terms from
`O(γ² r)` terms. -/
theorem norm_weightedOseenBilinear_inflationLinearPath_one_add_two_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    let hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let M₀ := α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8)
    let M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) +
      α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let cβ := 4 * Real.sqrt (2 * Real.pi / β)
    ‖weightedOseenBilinear hβ0.le U₁ U₁ t 1‖ + ‖weightedOseenBilinear hβ0.le U₁ U₁ t 2‖ ≤
      4 * cβ * ((M₀ + M₁₂) * M₀ + M₀ * M₁₂) +
      16 * Real.pi * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) +
      16 * Real.pi * α₀ ^ 2 * γ * K * (β⁻¹ * K₁ + 2 * γ * K) *
        (6 + 3 * β⁻¹ + 16 * β⁻¹ * (r : ℝ) + 32 * β⁻¹ ^ 2) +
      2 * (58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁) * M₂ := by
  intro hβ0 U₁ K K₁ M₀ M₁₂ M₂ cβ
  have hM₂_nn : 0 ≤ M₂ := by
    have := gaussExpWeightConst_pos.le; have := gaussAbsExpWeightConst_nonneg
    dsimp only [M₂]; positivity
  have hU2 (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 2‖ ≤ M₂ := by
    have hB := (norm_inflationLinearPath_bounds hα₀ hγ0 hβ r s).2.2.1
    have hS0 : ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s.1 * shellFreq m ^ 2)) ≤ (r : ℝ) :=
      (Finset.sum_le_sum fun m _ ↦
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := s.2.1; positivity))).trans (by simp)
    have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
    have hK := gaussExpWeightConst_pos.le; have hK₁ := gaussAbsExpWeightConst_nonneg
    exact hB.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hgen := (norm_weightedOseenBilinear_le_of_bounds hβ0 U₁ hM₂_nn
    (norm_inflationLinearPath_zero_le hα₀ hγ0 hβ r)
    (norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ r) hU2 t
    (integral_rpow_half_norm_inflationLinearPath_zero_le hα₀ hγ0 hβ r t)
    (integral_rpow_half_norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ r t)
    (fun j ↦ by
      have h := integral_l1_product_k1_le hα₀ hγ0 hβ r t j (Or.inl rfl)
      simp only [↓reduceIte, mul_one, mul_assoc] at h; exact h)
    (fun j ↦ by
      have h := integral_l1_product_k1_le hα₀ hγ0 hβ r t j (Or.inr rfl)
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, mul_assoc, ← sq] at h; exact h)
    (fun j ↦ integral_l1_product_21_le hα₀ hγ0 hβ r t j)).2
  linarith

end SecondIterateUpper

end PaperLib.Analysis.UpperHalfSpaceCarleson
