/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.HigherOrderElliptic.ComplexSobolevCalculus
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.Spectral.PolyharmonicWeighted.FundamentalProfileDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weighted Polyharmonic Spectral Theory in Rescaled Similarity Variables

Paper-independent, dimension-general (`N ≥ 1`, `m ≥ 1`) spectral framework for the linearized
rescaled higher-order parabolic operator
$\mathcal{L}_m = -(-\Delta)^m - \frac{1}{2m} y \cdot \nabla + I$ and its formal adjoint
$\mathcal{L}_m^* = -(-\Delta)^m + \frac{1}{2m} \nabla \cdot (y\,\cdot) + I$ on $\mathbb{R}^N$ in
the exponentially weighted Hilbert spaces $L^2_\rho(\mathbb{R}^N)$ and
$L^2_{\rho^*}(\mathbb{R}^N)$ with weights $\rho(y) = e^{-a |y|^\nu}$ and
$\rho^*(y) = e^{a |y|^\nu}$, $\nu = \frac{2m}{2m - 1}$.

## Main declarations

* `PaperLib.PolyharmonicWeighted.rescaledDecayExponent`,
  `PaperLib.PolyharmonicWeighted.weightedDensity`,
  `PaperLib.PolyharmonicWeighted.dualWeightedDensity`,
  `PaperLib.PolyharmonicWeighted.weightedMeasure`,
  `PaperLib.PolyharmonicWeighted.dualWeightedMeasure`.
* `PaperLib.PolyharmonicWeighted.weightedSobolevSubmodule`,
  `PaperLib.PolyharmonicWeighted.WeightedSobolevH`,
  `PaperLib.PolyharmonicWeighted.WeightedSobolevH.toLp`,
  `PaperLib.PolyharmonicWeighted.WeightedSobolevH.weakDeriv`.
* `PaperLib.PolyharmonicWeighted.fundamentalProfileIso`,
  `PaperLib.PolyharmonicWeighted.isotropicEigenpoly`,
  `PaperLib.PolyharmonicWeighted.dualIsoEigenfunc`,
  `PaperLib.PolyharmonicWeighted.polyharmonicEigenvalue`.
* `PaperLib.PolyharmonicWeighted.iteratedLaplacianWeak`,
  `PaperLib.PolyharmonicWeighted.linearizedOpExpr`,
  `PaperLib.PolyharmonicWeighted.formalAdjointOpExpr`,
  `PaperLib.PolyharmonicWeighted.linearizedOpPMap`,
  `PaperLib.PolyharmonicWeighted.formalAdjointOpPMap`.
* `PaperLib.PolyharmonicWeighted.linearizedOpND_isotropicEigenpoly`,
  `PaperLib.PolyharmonicWeighted.not_memLp_dualWeightedMeasure_const_one`,
  `PaperLib.PolyharmonicWeighted.memLp_isotropicEigenpoly`.
* `PaperLib.PolyharmonicWeighted.galaktionov_weightedPolyharmonic_direct_spectral`,
  `PaperLib.PolyharmonicWeighted.galaktionov_weightedPolyharmonic_adjoint_spectral`,
  `PaperLib.PolyharmonicWeighted.galaktionov_weightedPolyharmonic_joint_spectral`.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicWeighted

open Filter HigherOrderElliptic MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped RealInnerProductSpace Topology

/-! ### Part 1: Rescaled Decay Exponent, Weights, and Weighted Measures -/

section Weights

/-- Rescaled stretched-exponential exponent $\nu = \frac{2m}{2m - 1}$. -/
@[expose] def rescaledDecayExponent (m : ℕ) : ℝ :=
  (2 * (m : ℝ)) / (2 * (m : ℝ) - 1)

theorem rescaledDecayExponent_def (m : ℕ) :
    rescaledDecayExponent m = (2 * (m : ℝ)) / (2 * (m : ℝ) - 1) := rfl

theorem rescaledDecayExponent_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < rescaledDecayExponent m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_pos (by linarith) (by linarith)

theorem rescaledDecayExponent_gt_one {m : ℕ} (hm : 1 ≤ m) :
    1 < rescaledDecayExponent m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [rescaledDecayExponent_def, one_lt_div (by linarith)]; linarith

private lemma continuous_exp_mul_norm_rpow {N : ℕ} (m : ℕ) (c : ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (c * ‖y‖ ^ rescaledDecayExponent m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rescaledDecayExponent, continuous_const]
  · exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.rpow_const fun _ ↦ Or.inr (rescaledDecayExponent_pos hm).le))

/-- Direct-space stretched-exponential weight $\rho(y) = \exp(-a \|y\|^\nu)$ on $\mathbb{R}^N$. -/
@[expose] def weightedDensity {N : ℕ} (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-a * ‖y‖ ^ rescaledDecayExponent m)

theorem weightedDensity_def {N : ℕ} (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    weightedDensity m a y = Real.exp (-a * ‖y‖ ^ rescaledDecayExponent m) := rfl

@[simp] theorem weightedDensity_pos {N : ℕ} (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    0 < weightedDensity m a y := Real.exp_pos _

theorem continuous_weightedDensity {N : ℕ} (m : ℕ) (a : ℝ) :
    Continuous (weightedDensity (N := N) m a) :=
  continuous_exp_mul_norm_rpow m (-a)

/-- Dual-space stretched-exponential weight $\rho^*(y) = \exp(+a \|y\|^\nu)$ on $\mathbb{R}^N$. -/
@[expose] def dualWeightedDensity {N : ℕ} (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (a * ‖y‖ ^ rescaledDecayExponent m)

theorem dualWeightedDensity_def {N : ℕ} (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    dualWeightedDensity m a y = Real.exp (a * ‖y‖ ^ rescaledDecayExponent m) := rfl

@[simp] theorem dualWeightedDensity_pos {N : ℕ} (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    0 < dualWeightedDensity m a y := Real.exp_pos _

theorem continuous_dualWeightedDensity {N : ℕ} (m : ℕ) (a : ℝ) :
    Continuous (dualWeightedDensity (N := N) m a) :=
  continuous_exp_mul_norm_rpow m a

theorem weightedDensity_mul_dualWeightedDensity {N : ℕ} (m : ℕ) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    weightedDensity m a y * dualWeightedDensity m a y = 1 := by
  rw [weightedDensity_def, dualWeightedDensity_def, ← Real.exp_add]; simp

/-- Weighted Lebesgue measure $\rho(y)\,dy$ on $\mathbb{R}^N$. -/
@[expose] def weightedMeasure (N m : ℕ) (a : ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (weightedDensity m a y))

theorem weightedMeasure_def (N m : ℕ) (a : ℝ) :
    weightedMeasure N m a =
      volume.withDensity (fun y ↦ ENNReal.ofReal (weightedDensity m a y)) := rfl

/-- Dual weighted Lebesgue measure $\rho^*(y)\,dy$ on $\mathbb{R}^N$. -/
@[expose] def dualWeightedMeasure (N m : ℕ) (a : ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (dualWeightedDensity m a y))

theorem dualWeightedMeasure_def (N m : ℕ) (a : ℝ) :
    dualWeightedMeasure N m a =
      volume.withDensity (fun y ↦ ENNReal.ofReal (dualWeightedDensity m a y)) := rfl

end Weights

/-! ### Part 2: Higher-Order Weighted Hilbert–Sobolev Space `WeightedSobolevH` -/

section WeightedSobolevSpace

/-- Scoped `Fintype` instance on `{α : MultiIndex N // MultiIndex.degree α ≤ k}`. -/
scoped instance instFintypeMultiIndexDegreeLe (N k : ℕ) :
    Fintype {α : MultiIndex N // MultiIndex.degree α ≤ k} :=
  Fintype.ofEquiv (multiIndicesLe N k)
    (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ mem_multiIndicesLe)

private lemma ae_withDensity_iff_of_pos {N : ℕ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ x, 0 < w x)
    {P : EuclideanSpace ℝ (Fin N) → Prop} :
    (∀ᵐ x ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (w y))), P x) ↔ ∀ᵐ x ∂volume, P x := by
  rw [ae_withDensity_iff' hw_meas.ennreal_ofReal]
  exact ⟨fun h ↦ h.mono fun x hx ↦ hx (ENNReal.ofReal_pos.mpr (hw_pos x)).ne',
    fun h ↦ h.mono fun _ hx _ ↦ hx⟩

private lemma withDensity_abs_cont_volume {N : ℕ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ x, 0 < w x) :
    volume ≪ volume.withDensity (fun y ↦ ENNReal.ofReal (w y)) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rwa [measure_eq_zero_iff_ae_notMem, ← ae_withDensity_iff_of_pos hw_meas hw_pos,
    ← measure_eq_zero_iff_ae_notMem]

private lemma setLIntegral_enorm_le_of_bound {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ x, 0 < w x) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {c : ℝ} (hc : 0 < c) (hwK : ∀ x ∈ K, c ≤ w x) {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : AEStronglyMeasurable f (volume.withDensity (fun y ↦ ENNReal.ofReal (w y)))) :
    ∫⁻ x in K, ‖f x‖ₑ ∂volume ≤
      ENNReal.ofReal ((volume K).toReal ^ (1 / 2 : ℝ) * c⁻¹ ^ (1 / 2 : ℝ)) *
        eLpNorm f 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (w y))) := by
  set μ := volume.withDensity (fun y ↦ ENNReal.ofReal (w y))
  have hf_vol := hf.mono_ac (withDensity_abs_cont_volume hw_meas hw_pos)
  have hnorm_le : ∫⁻ x in K, ‖f x‖ₑ ∂volume ≤
      (∫⁻ x in K, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ) := by
    have h1 := ENNReal.lintegral_mul_norm_pow_le
      ((hf_vol.restrict (s := K)).eNorm.pow_const 2) (aemeasurable_const (b := (1 : ℝ≥0∞)))
      (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by ring)
    have hsimp : (∫⁻ x in K,
          (‖f x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂volume) =
        ∫⁻ x in K, ‖f x‖ₑ ∂volume := lintegral_congr fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) =
        1 by norm_num,
        ENNReal.rpow_one, ENNReal.one_rpow, mul_one]
    calc ∫⁻ x in K, ‖f x‖ₑ ∂volume
        = ∫⁻ x in K,
            (‖f x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂volume := hsimp.symm
      _ ≤ (∫⁻ x in K, ‖f x‖ₑ ^ (2 : ℕ) ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ _ in K, (1 : ℝ≥0∞) ∂volume) ^ (1 / 2 : ℝ) := h1
      _ = (∫⁻ x in K, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ) := by
          simp [lintegral_const, Measure.restrict_apply MeasurableSet.univ]
  have hw_bound : ∫⁻ x in K, ‖f x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (w x) * ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_indicator hK.isClosed.measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      have hw_inv : (1 : ℝ) ≤ c⁻¹ * w x := by
        rw [mul_comm]; exact (le_mul_inv_iff₀ hc).mpr (by simpa using hwK x hx)
      exact le_mul_of_one_le_left (by positivity)
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hw_inv)
    · simp [hx]
  have hl2 : (∫⁻ x, ENNReal.ofReal (w x) * ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
    eLpNorm f 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
      ENNReal.toReal_ofNat, one_div,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hw_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [Pi.mul_apply, ENNReal.rpow_two]
  have hvol_eq : (volume K) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume K).toReal ^ (1 / 2 : ℝ)) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
  calc ∫⁻ x in K, ‖f x‖ₑ ∂volume
      ≤ (∫⁻ x in K, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) * (volume K) ^ (1 / 2 : ℝ) := hnorm_le
    _ ≤ (ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (w x) * ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
          (volume K) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal ((volume K).toReal ^ (1 / 2 : ℝ) * c⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm f 2 μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hl2, hvol_eq,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc.le) (by norm_num),
          mul_comm (ENNReal.ofReal (c⁻¹ ^ (1 / 2 : ℝ))), mul_right_comm, mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_comm (eLpNorm f 2 μ)]

private lemma locallyIntegrable_of_memLp_withDensity {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (f : Lp ℂ 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (w y)))) :
    LocallyIntegrable (f : EuclideanSpace ℝ (Fin N) → ℂ) volume := by
  intro x; obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
  obtain ⟨x₀, _, hx₀_min⟩ := hKc.exists_isMinOn ⟨x, mem_of_mem_nhds hKn⟩ hw_cont.continuousOn
  have hbd := setLIntegral_enorm_le_of_bound hw_cont.aemeasurable hw_pos hKc (hw_pos x₀)
    hx₀_min (Lp.aestronglyMeasurable f)
  exact ⟨K, hKn, ((Lp.aestronglyMeasurable f).mono_ac
      (withDensity_abs_cont_volume hw_cont.aemeasurable hw_pos)).restrict,
    hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))⟩

private lemma integrable_mul_test_of_locallyIntegrable {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : LocallyIntegrable f volume)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)) :
    Integrable (fun x ↦ f x * (φ : _ → ℂ) x) volume := by
  rw [show (fun x ↦ f x * (φ : _ → ℂ) x) =
      fun x ↦ ContinuousLinearMap.mul ℂ ℂ ((φ : _ → ℂ) x) (f x) from funext fun _ ↦ mul_comm _ _]
  exact φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hf.locallyIntegrableOn _)

private lemma integrable_mul_test_of_withDensity {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (f : Lp ℂ 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (w y))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)) :
    Integrable (fun x ↦ (f : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ : _ → ℂ) x) volume :=
  integrable_mul_test_of_locallyIntegrable
    (locallyIntegrable_of_memLp_withDensity hw_cont hw_pos f) φ

private lemma continuous_integral_mul_test_of_withDensity {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)) :
    Continuous (fun f : Lp ℂ 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (w y))) ↦
      ∫ x, (f : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ : _ → ℂ) x) := by
  set μ := volume.withDensity (fun y ↦ ENNReal.ofReal (w y))
  set K : Set (EuclideanSpace ℝ (Fin N)) := tsupport (φ : EuclideanSpace ℝ (Fin N) → ℂ)
  have hKc : IsCompact K := φ.hasCompactSupport
  by_cases hKne : K.Nonempty
  · obtain ⟨Mφ, hMφ⟩ := hKc.exists_bound_of_continuousOn φ.continuous.continuousOn
    obtain ⟨x₀, _, hx₀_min⟩ := hKc.exists_isMinOn hKne hw_cont.continuousOn
    have hw0 : 0 < w x₀ := hw_pos x₀
    obtain ⟨x, hx⟩ := hKne
    have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ x hx)
    set C₀ : ℝ := (volume K).toReal ^ (1 / 2 : ℝ) * (w x₀)⁻¹ ^ (1 / 2 : ℝ)
    let L : Lp ℂ 2 μ →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ ∫ x, (f : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ : _ → ℂ) x
        map_add' := fun f g ↦ by
          have hae : (fun x ↦ ((f + g : Lp ℂ 2 μ) : _ → ℂ) x * (φ : _ → ℂ) x) =ᵐ[volume]
              fun x ↦ (f : _ → ℂ) x * (φ : _ → ℂ) x + (g : _ → ℂ) x * (φ : _ → ℂ) x :=
            ((withDensity_abs_cont_volume hw_cont.aemeasurable hw_pos).ae_eq
              (Lp.coeFn_add f g)).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add
            (integrable_mul_test_of_withDensity hw_cont hw_pos f φ)
            (integrable_mul_test_of_withDensity hw_cont hw_pos g φ)]
        map_smul' := fun c f ↦ by
          have hae : (fun x ↦ ((c • f : Lp ℂ 2 μ) : _ → ℂ) x * (φ : _ → ℂ) x) =ᵐ[volume]
              fun x ↦ c * ((f : _ → ℂ) x * (φ : _ → ℂ) x) :=
            ((withDensity_abs_cont_volume hw_cont.aemeasurable hw_pos).ae_eq
              (Lp.coeFn_smul c f)).mono fun x hx ↦ by
                dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul]; rfl }
    refine (L.mkContinuous (Mφ * C₀) fun f ↦ ?_).continuous
    have hset : ∫ x, (f : _ → ℂ) x * (φ : _ → ℂ) x = ∫ x in K, (f : _ → ℂ) x * (φ : _ → ℂ) x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).symm
    have hbd_lint := setLIntegral_enorm_le_of_bound hw_cont.aemeasurable hw_pos hKc hw0
      hx₀_min (Lp.aestronglyMeasurable f)
    have hfin : ∫⁻ x in K, ‖(f : _ → ℂ) x‖ₑ ∂volume < ⊤ :=
      hbd_lint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
    have hint_f : IntegrableOn (f : _ → ℂ) K volume :=
      ⟨((Lp.aestronglyMeasurable f).mono_ac
        (withDensity_abs_cont_volume hw_cont.aemeasurable hw_pos)).restrict, hfin⟩
    have hint_norm : ∫ x in K, ‖(f : _ → ℂ) x‖ ∂volume ≤ C₀ * ‖f‖ := by
      have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_lt_top f).ne) hbd_lint
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_f,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htoR
    change ‖∫ x, (f : _ → ℂ) x * (φ : _ → ℂ) x‖ ≤ (Mφ * C₀) * ‖f‖
    rw [hset]
    calc ‖∫ x in K, (f : _ → ℂ) x * (φ : _ → ℂ) x‖
        ≤ ∫ x in K, ‖(f : _ → ℂ) x * (φ : _ → ℂ) x‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ x in K, Mφ * ‖(f : _ → ℂ) x‖ ∂volume := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hint_f.norm.const_mul Mφ) ?_
          filter_upwards [ae_restrict_mem hKc.isClosed.measurableSet] with y hy
          rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMφ y hy) (norm_nonneg _)
      _ = Mφ * ∫ x in K, ‖(f : _ → ℂ) x‖ ∂volume := integral_const_mul _ _
      _ ≤ Mφ * (C₀ * ‖f‖) := mul_le_mul_of_nonneg_left hint_norm hMφ0
      _ = (Mφ * C₀) * ‖f‖ := (mul_assoc _ _ _).symm
  · have hK0 : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have h0 : ∀ x, (φ : EuclideanSpace ℝ (Fin N) → ℂ) x = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (by simp [K, hK0])
    exact (continuous_const (y := (0 : ℂ))).congr fun f ↦ by simp [h0]

/-- Submodule of `PiLp 2 (fun _ : {α : MultiIndex N // MultiIndex.degree α ≤ k} ↦ Lp ℂ 2 μ)`
consisting of distributionally compatible weak derivative tuples. -/
def weightedSobolevSubmodule (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    Submodule ℂ
      (PiLp 2 (fun _ : {α : MultiIndex N // MultiIndex.degree α ≤ k} ↦ Lp ℂ 2 μ)) where
  carrier := {u | ∃ u₀ : {α : MultiIndex N // MultiIndex.degree α ≤ k} →
      EuclideanSpace ℝ (Fin N) → ℂ,
    (∀ α, ((u α : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ] u₀ α) ∧
      LocallyIntegrable (u₀ α) volume) ∧
    ∀ α (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)),
      ∫ x, u₀ α x * (φ : _ → ℂ) x =
        (-1 : ℂ) ^ MultiIndex.degree α.1 *
          ∫ x, u₀ ⟨0, by simp⟩ x * coordMultiDeriv α.1 (φ : _ → ℂ) x}
  zero_mem' := ⟨fun _ _ ↦ 0, fun _ ↦ ⟨Lp.coeFn_zero ℂ 2 μ, locallyIntegrable_zero⟩,
    fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨u₀, hu₀, hcompat_u⟩ ⟨v₀, hv₀, hcompat_v⟩
    refine ⟨fun α x ↦ u₀ α x + v₀ α x, fun α ↦ ?_, fun α φ ↦ ?_⟩
    · refine ⟨?_, (hu₀ α).2.add (hv₀ α).2⟩
      filter_upwards [Lp.coeFn_add (u α) (v α), (hu₀ α).1, (hv₀ α).1] with x h1 h2 h3
      simp only [PiLp.add_apply]; rw [h1, Pi.add_apply, h2, h3]
    · let dφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ) := coordMultiDerivTest α.1 φ
      rw [show (fun x ↦ (u₀ α x + v₀ α x) * (φ : _ → ℂ) x) =
            fun x ↦ u₀ α x * (φ : _ → ℂ) x + v₀ α x * (φ : _ → ℂ) x from
            funext fun _ ↦ add_mul _ _ _,
          show (fun x ↦ (u₀ ⟨0, by simp⟩ x + v₀ ⟨0, by simp⟩ x) *
              coordMultiDeriv α.1 (φ : _ → ℂ) x) =
            fun x ↦ u₀ ⟨0, by simp⟩ x * (dφ : _ → ℂ) x +
              v₀ ⟨0, by simp⟩ x * (dφ : _ → ℂ) x from funext fun _ ↦ add_mul _ _ _,
          integral_add (integrable_mul_test_of_locallyIntegrable (hu₀ α).2 φ)
            (integrable_mul_test_of_locallyIntegrable (hv₀ α).2 φ),
          integral_add (integrable_mul_test_of_locallyIntegrable (hu₀ ⟨0, by simp⟩).2 dφ)
            (integrable_mul_test_of_locallyIntegrable (hv₀ ⟨0, by simp⟩).2 dφ),
          hcompat_u α φ, hcompat_v α φ, mul_add]
      rfl
  smul_mem' := by
    rintro c u ⟨u₀, hu₀, hcompat⟩
    refine ⟨fun α x ↦ c * u₀ α x, fun α ↦ ?_, fun α φ ↦ ?_⟩
    · refine ⟨?_, (hu₀ α).2.smul c⟩
      filter_upwards [Lp.coeFn_smul c (u α), (hu₀ α).1] with x h1 h2
      simp only [PiLp.smul_apply]; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    · rw [show (fun x ↦ c * u₀ α x * (φ : _ → ℂ) x) =
            fun x ↦ c * (u₀ α x * (φ : _ → ℂ) x) from funext fun _ ↦ mul_assoc _ _ _,
          show (fun x ↦ c * u₀ ⟨0, by simp⟩ x * coordMultiDeriv α.1 (φ : _ → ℂ) x) =
            fun x ↦ c * (u₀ ⟨0, by simp⟩ x * coordMultiDeriv α.1 (φ : _ → ℂ) x) from
            funext fun _ ↦ mul_assoc _ _ _,
          integral_const_mul, integral_const_mul, hcompat α φ]
      ring

theorem mem_weightedSobolevSubmodule_withDensity_iff {N k : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u : PiLp 2 (fun _ : {α : MultiIndex N // MultiIndex.degree α ≤ k} ↦
      Lp ℂ 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (w y))))) :
    u ∈ weightedSobolevSubmodule N k (volume.withDensity (fun y ↦ ENNReal.ofReal (w y))) ↔
      ∀ (α : {α : MultiIndex N // MultiIndex.degree α ≤ k})
        (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)),
        ∫ x, (u α : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ : _ → ℂ) x =
          (-1 : ℂ) ^ MultiIndex.degree α.1 *
            ∫ x, (u ⟨0, by simp⟩ : EuclideanSpace ℝ (Fin N) → ℂ) x *
              coordMultiDeriv α.1 (φ : _ → ℂ) x := by
  constructor
  · rintro ⟨u₀, hu₀, hcompat⟩ α φ
    have hα_vol := (ae_withDensity_iff_of_pos hw_cont.aemeasurable hw_pos).mp (hu₀ α).1
    have h0_vol := (ae_withDensity_iff_of_pos hw_cont.aemeasurable hw_pos).mp (hu₀ ⟨0, by simp⟩).1
    have hα_int : ∫ x, (u α : _ → ℂ) x * (φ : _ → ℂ) x = ∫ x, u₀ α x * (φ : _ → ℂ) x :=
      integral_congr_ae (hα_vol.mono fun x hx ↦ congrArg (· * (φ : _ → ℂ) x) hx)
    have h0_int : ∫ x, (u ⟨0, by simp⟩ : _ → ℂ) x * coordMultiDeriv α.1 (φ : _ → ℂ) x =
        ∫ x, u₀ ⟨0, by simp⟩ x * coordMultiDeriv α.1 (φ : _ → ℂ) x :=
      integral_congr_ae (h0_vol.mono fun x hx ↦
        congrArg (· * coordMultiDeriv α.1 (φ : _ → ℂ) x) hx)
    rw [hα_int, h0_int]; exact hcompat α φ
  · exact fun h ↦ ⟨fun α x ↦ (u α : _ → ℂ) x,
      fun α ↦ ⟨EventuallyEq.rfl, locallyIntegrable_of_memLp_withDensity hw_cont hw_pos (u α)⟩, h⟩

theorem isClosed_weightedSobolevSubmodule_withDensity {N k : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    IsClosed (weightedSobolevSubmodule N k
      (volume.withDensity (fun y ↦ ENNReal.ofReal (w y))) :
      Set (PiLp 2 (fun _ : {α : MultiIndex N // MultiIndex.degree α ≤ k} ↦
        Lp ℂ 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (w y)))))) := by
  set μ := volume.withDensity (fun y ↦ ENNReal.ofReal (w y))
  have hset : (weightedSobolevSubmodule N k μ :
        Set (PiLp 2 (fun _ : {α : MultiIndex N // MultiIndex.degree α ≤ k} ↦ Lp ℂ 2 μ))) =
      ⋂ α : {α : MultiIndex N // MultiIndex.degree α ≤ k},
        ⋂ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ),
          {u | ∫ x, (u α : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ : _ → ℂ) x =
            (-1 : ℂ) ^ MultiIndex.degree α.1 *
              ∫ x, (u ⟨0, by simp⟩ : EuclideanSpace ℝ (Fin N) → ℂ) x *
                coordMultiDeriv α.1 (φ : _ → ℂ) x} := by
    ext u; simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    exact mem_weightedSobolevSubmodule_withDensity_iff hw_cont hw_pos u
  rw [hset]
  refine isClosed_iInter fun α ↦ isClosed_iInter fun φ ↦ ?_
  let idx0 : {α : MultiIndex N // MultiIndex.degree α ≤ k} := ⟨0, by simp⟩
  exact isClosed_eq
    ((continuous_integral_mul_test_of_withDensity hw_cont hw_pos φ).comp
      (PiLp.continuous_apply 2 _ α))
    (continuous_const.mul ((continuous_integral_mul_test_of_withDensity hw_cont hw_pos
      (coordMultiDerivTest α.1 φ)).comp (PiLp.continuous_apply 2 _ idx0)))

/-- Higher-order weighted Hilbert–Sobolev space $H^k(\mathbb{R}^N, \mu; \mathbb{C})$. -/
@[expose] def WeightedSobolevH (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) : Type _ :=
  ↥(weightedSobolevSubmodule N k μ)

instance instNormedAddCommGroupWeightedSobolevH (N k : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : NormedAddCommGroup (WeightedSobolevH N k μ) :=
  inferInstanceAs (NormedAddCommGroup (weightedSobolevSubmodule N k μ))

instance instInnerProductSpaceWeightedSobolevH (N k : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : InnerProductSpace ℂ (WeightedSobolevH N k μ) :=
  inferInstanceAs (InnerProductSpace ℂ (weightedSobolevSubmodule N k μ))

theorem completeSpace_weightedSobolevH_withDensity {N k : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    CompleteSpace (WeightedSobolevH N k (volume.withDensity (fun y ↦ ENNReal.ofReal (w y)))) :=
  (isClosed_weightedSobolevSubmodule_withDensity hw_cont hw_pos).completeSpace_coe

instance instCompleteSpaceWeightedSobolevH_weightedMeasure (N k m : ℕ) (a : ℝ) :
    CompleteSpace (WeightedSobolevH N k (weightedMeasure N m a)) :=
  completeSpace_weightedSobolevH_withDensity (continuous_weightedDensity m a)
    (weightedDensity_pos m a)

instance instCompleteSpaceWeightedSobolevH_dualWeightedMeasure (N k m : ℕ) (a : ℝ) :
    CompleteSpace (WeightedSobolevH N k (dualWeightedMeasure N m a)) :=
  completeSpace_weightedSobolevH_withDensity (continuous_dualWeightedDensity m a)
    (dualWeightedDensity_pos m a)

namespace WeightedSobolevH

/-- Continuous linear weak multi-index derivative `D^α : H^k(μ) →L[ℂ] L^2(μ)` for `|α| ≤ k`. -/
@[expose] def weakDeriv {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    WeightedSobolevH N k μ →L[ℂ] Lp ℂ 2 μ :=
  (PiLp.proj 2 (fun _ : {β : MultiIndex N // MultiIndex.degree β ≤ k} ↦ Lp ℂ 2 μ) ⟨α, hα⟩).comp
    (weightedSobolevSubmodule N k μ).subtypeL

/-- Canonical continuous linear embedding `WeightedSobolevH N k μ →L[ℂ] Lp ℂ 2 μ`. -/
@[expose] def toLp {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))} :
    WeightedSobolevH N k μ →L[ℂ] Lp ℂ 2 μ :=
  weakDeriv (0 : MultiIndex N) (by simp)

@[simp] theorem weakDeriv_zero {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N k μ) : weakDeriv (0 : MultiIndex N) (by simp) u = toLp u := rfl

@[simp] theorem weakDeriv_apply {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) (u : WeightedSobolevH N k μ) :
    weakDeriv α hα u = u.1 ⟨α, hα⟩ := rfl

@[simp] theorem toLp_apply {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N k μ) : toLp u = u.1 ⟨0, by simp⟩ := rfl

@[ext] theorem ext {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {u v : WeightedSobolevH N k μ}
    (h : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k),
      weakDeriv α hα u = weakDeriv α hα v) : u = v :=
  Subtype.ext (PiLp.ext fun ⟨α, hα⟩ ↦ h α hα)

theorem norm_weakDeriv_le {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) (u : WeightedSobolevH N k μ) :
    ‖weakDeriv α hα u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.1 ⟨α, hα⟩

theorem norm_toLp_le {N k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N k μ) : ‖toLp u‖ ≤ ‖u‖ := norm_weakDeriv_le 0 (by simp) u

theorem toLp_injective_of_withDensity {N k : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    Function.Injective
      (toLp (N := N) (k := k) (μ := volume.withDensity (fun y ↦ ENNReal.ofReal (w y)))) := by
  set μ := volume.withDensity (fun y ↦ ENNReal.ofReal (w y))
  intro u v huv; ext α hα
  have hw_ae : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      ∫ x, ((weakDeriv α hα u : _ → ℂ) x - (weakDeriv α hα v : _ → ℂ) x) * (ψ x : ℂ) = 0 := by
    intro ψ; let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ) :=
      TestFunction.postcompCLM Complex.ofRealCLM ψ
    have hu := (mem_weightedSobolevSubmodule_withDensity_iff hw_cont hw_pos u.1).mp u.2 ⟨α, hα⟩ φ
    have hv := (mem_weightedSobolevSubmodule_withDensity_iff hw_cont hw_pos v.1).mp v.2 ⟨α, hα⟩ φ
    change ∫ x, (weakDeriv α hα u : _ → ℂ) x * (φ : _ → ℂ) x =
      (-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x, (toLp u : _ → ℂ) x * coordMultiDeriv α (φ : _ → ℂ) x at hu
    change ∫ x, (weakDeriv α hα v : _ → ℂ) x * (φ : _ → ℂ) x =
      (-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x, (toLp v : _ → ℂ) x * coordMultiDeriv α (φ : _ → ℂ) x at hv
    rw [show (fun x ↦ ((weakDeriv α hα u : _ → ℂ) x - (weakDeriv α hα v : _ → ℂ) x) *
            (ψ x : ℂ)) = fun x ↦ (weakDeriv α hα u : _ → ℂ) x * (φ : _ → ℂ) x -
            (weakDeriv α hα v : _ → ℂ) x * (φ : _ → ℂ) x from
          funext fun x ↦ by dsimp only [φ]; rw [sub_mul]; rfl,
        integral_sub (integrable_mul_test_of_withDensity hw_cont hw_pos (weakDeriv α hα u) φ)
          (integrable_mul_test_of_withDensity hw_cont hw_pos (weakDeriv α hα v) φ),
        hu, hv, huv, sub_self]
  have hloc : LocallyIntegrable
      (fun x ↦ (weakDeriv α hα u : _ → ℂ) x - (weakDeriv α hα v : _ → ℂ) x) volume :=
    (locallyIntegrable_of_memLp_withDensity hw_cont hw_pos (weakDeriv α hα u)).sub
      (locallyIntegrable_of_memLp_withDensity hw_cont hw_pos (weakDeriv α hα v))
  have hae_vol : (fun x ↦ (weakDeriv α hα u : _ → ℂ) x - (weakDeriv α hα v : _ → ℂ) x)
      =ᵐ[volume] 0 := by
    have h := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn _)
      fun ψ hψ hψc _ ↦ by
        let Ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
          ⟨ψ, hψ, hψc, fun _ _ ↦ Set.mem_univ _⟩
        rw [show (fun x ↦ ψ x • ((weakDeriv α hα u : _ → ℂ) x - (weakDeriv α hα v : _ → ℂ) x)) =
              fun x ↦ ((weakDeriv α hα u : _ → ℂ) x - (weakDeriv α hα v : _ → ℂ) x) * (Ψ x : ℂ)
              from funext fun x ↦ by rw [Complex.real_smul, mul_comm]; rfl]
        exact hw_ae Ψ
    exact h.mono fun x hx ↦ hx (Set.mem_univ x)
  exact ((withDensity_absolutelyContinuous volume _).ae_eq hae_vol).mono
    fun x hx ↦ sub_eq_zero.mp hx

theorem toLp_injective_weightedMeasure (N k m : ℕ) (a : ℝ) :
    Function.Injective (toLp (N := N) (k := k) (μ := weightedMeasure N m a)) :=
  toLp_injective_of_withDensity (continuous_weightedDensity m a) (weightedDensity_pos m a)

theorem toLp_injective_dualWeightedMeasure (N k m : ℕ) (a : ℝ) :
    Function.Injective (toLp (N := N) (k := k) (μ := dualWeightedMeasure N m a)) :=
  toLp_injective_of_withDensity (continuous_dualWeightedDensity m a) (dualWeightedDensity_pos m a)

end WeightedSobolevH

end WeightedSobolevSpace

/-! ### Part 3: Fundamental Profile, Isotropic Eigenfunctions, and Linearized Operators -/

section EigenfunctionsAndOperators

/-- Isotropic fundamental similarity profile
$F(y) = (2\pi)^{-N} \int_{\mathbb{R}^N} e^{-|\xi|^{2m}} \cos\langle\xi, y\rangle\,d\xi$. -/
def fundamentalProfileIso (N m : ℕ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * Real.pi) ^ (-(N : ℝ)) *
    ∫ ξ : EuclideanSpace ℝ (Fin N), Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, y⟫_ℝ)

theorem fundamentalProfileIso_def (N m : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    fundamentalProfileIso N m y =
      (2 * Real.pi) ^ (-(N : ℝ)) *
        ∫ ξ : EuclideanSpace ℝ (Fin N), Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, y⟫_ℝ) := by
  unfold fundamentalProfileIso; rfl

/-- Isotropic generalized Hermite polynomial eigenfunction $\psi_\beta$ of $\mathcal{L}_m$. -/
def isotropicEigenpoly (N m : ℕ) (β : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (Real.sqrt ((∏ i : Fin N, (β i).factorial : ℕ) : ℝ))⁻¹ *
    ∑ j ∈ Finset.range (MultiIndex.degree β / (2 * m) + 1),
      ((-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)) *
        InnerProductSpace.iteratedLaplacian (j * m)
          (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y

theorem isotropicEigenpoly_def (N m : ℕ) (β : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) :
    isotropicEigenpoly N m β y =
      (Real.sqrt ((∏ i : Fin N, (β i).factorial : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (MultiIndex.degree β / (2 * m) + 1),
          ((-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)) *
            InnerProductSpace.iteratedLaplacian (j * m)
              (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y := by
  unfold isotropicEigenpoly; rfl

/-- Dual isotropic eigenfunction $\psi_\beta^*(y) = \frac{(-1)^{|\beta|}}{\sqrt{\beta!}}
D^\beta F(y)$ of $\mathcal{L}_m^*$. -/
def dualIsoEigenfunc (N m : ℕ) (β : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((-1 : ℝ) ^ MultiIndex.degree β /
      Real.sqrt ((∏ i : Fin N, (β i).factorial : ℕ) : ℝ)) *
    coordMultiDeriv β (fundamentalProfileIso N m) y

theorem dualIsoEigenfunc_def (N m : ℕ) (β : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) :
    dualIsoEigenfunc N m β y =
      ((-1 : ℝ) ^ MultiIndex.degree β /
          Real.sqrt ((∏ i : Fin N, (β i).factorial : ℕ) : ℝ)) *
        coordMultiDeriv β (fundamentalProfileIso N m) y := by
  unfold dualIsoEigenfunc; rfl

/-- Real discrete eigenvalue $\lambda_\beta = 1 - \frac{|\beta|}{2m}$ of $\mathcal{L}_m$ and
$\mathcal{L}_m^*$. -/
@[expose] def polyharmonicEigenvalue {N : ℕ} (m : ℕ) (β : MultiIndex N) : ℝ :=
  1 - (MultiIndex.degree β : ℝ) / (2 * (m : ℝ))

theorem polyharmonicEigenvalue_def {N : ℕ} (m : ℕ) (β : MultiIndex N) :
    polyharmonicEigenvalue m β = 1 - (MultiIndex.degree β : ℝ) / (2 * (m : ℝ)) := rfl

private lemma degree_two_smul_le {N m : ℕ} {α : MultiIndex N} (hα : α ∈ multiIndicesEq N m) :
    MultiIndex.degree (2 • α) ≤ 2 * m := by
  have hdeg : MultiIndex.degree α = m := mem_multiIndicesEq.mp hα
  rw [MultiIndex.degree_def]
  have h : ∑ i : Fin N, (2 • α) i = 2 * m := calc
    ∑ i : Fin N, (2 • α) i = ∑ i : Fin N, 2 * α i := Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = 2 * ∑ i : Fin N, α i := by rw [← Finset.mul_sum]
    _ = 2 * m := by rw [← MultiIndex.degree_def, hdeg]
  exact h.le

/-- Weak $m$-fold iterated Laplacian $\Delta^m : H^{2m}(\mathbb{R}^N, \mu) \toL[\mathbb{C}]
L^2(\mathbb{R}^N, \mu)$ via $\Delta^m u = \sum_{|\alpha| = m} \frac{m!}{\alpha!} D^{2\alpha} u$. -/
def iteratedLaplacianWeak (N m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    WeightedSobolevH N (2 * m) μ →L[ℂ] Lp ℂ 2 μ :=
  ∑ α ∈ (multiIndicesEq N m).attach,
    ((Nat.multinomial Finset.univ α.1 : ℕ) : ℂ) •
      WeightedSobolevH.weakDeriv (2 • α.1) (degree_two_smul_le α.2)

theorem iteratedLaplacianWeak_apply (N m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (u : WeightedSobolevH N (2 * m) μ) :
    iteratedLaplacianWeak N m μ u =
      ∑ α ∈ (multiIndicesEq N m).attach,
        ((Nat.multinomial Finset.univ α.1 : ℕ) : ℂ) •
          WeightedSobolevH.weakDeriv (2 • α.1) (by
            have hdeg := mem_multiIndicesEq.mp α.2
            rw [MultiIndex.degree_def]
            have h : ∑ i : Fin N, (2 • α.1) i = 2 * m := by
              calc ∑ i : Fin N, (2 • α.1) i
                  = ∑ i : Fin N, 2 * α.1 i := Finset.sum_congr rfl fun _ _ ↦ rfl
                _ = 2 * ∑ i : Fin N, α.1 i := by rw [← Finset.mul_sum]
                _ = 2 * m := by rw [← MultiIndex.degree_def, hdeg]
            exact h.le) u := by
  simp only [iteratedLaplacianWeak, sum_apply, smul_apply]

private lemma degree_single_one_le_two_mul {N m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    MultiIndex.degree (Pi.single i 1) ≤ 2 * m := by rw [MultiIndex.degree_single]; omega

private def weakGradVal (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (i : Fin N) (u : WeightedSobolevH N (2 * m) μ) (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  if hm : 1 ≤ m then
    (WeightedSobolevH.weakDeriv (Pi.single i 1)
      (degree_single_one_le_two_mul hm i) u : _ → ℂ) y
  else 0

private lemma weakGradVal_add_ae (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u v : WeightedSobolevH N (2 * m) μ) :
    ∀ᵐ y ∂μ, ∀ i : Fin N, weakGradVal N m i (u + v) y =
      weakGradVal N m i u y + weakGradVal N m i v y := ae_all_iff.2 fun i ↦ by
  by_cases hm : 1 ≤ m
  · filter_upwards [Lp.coeFn_add
      (WeightedSobolevH.weakDeriv (Pi.single i 1) (degree_single_one_le_two_mul hm i) u)
      (WeightedSobolevH.weakDeriv (Pi.single i 1) (degree_single_one_le_two_mul hm i) v)]
      with y hy
    simpa only [weakGradVal, hm, ↓reduceDIte, map_add, Pi.add_apply] using hy
  · exact Eventually.of_forall fun _ ↦ by simp [weakGradVal, hm]

private lemma weakGradVal_smul_ae (c : ℂ) (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N (2 * m) μ) :
    ∀ᵐ y ∂μ, ∀ i : Fin N, weakGradVal N m i (c • u) y = c * weakGradVal N m i u y :=
  ae_all_iff.2 fun i ↦ by
    by_cases hm : 1 ≤ m
    · filter_upwards [Lp.coeFn_smul c
        (WeightedSobolevH.weakDeriv (Pi.single i 1) (degree_single_one_le_two_mul hm i) u)]
        with y hy
      simpa only [weakGradVal, hm, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul] using hy
    · exact Eventually.of_forall fun _ ↦ by simp [weakGradVal, hm]

private def affineDriftOpExpr (c₀ c₁ : ℂ) (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N (2 * m) μ) (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  -((-1 : ℂ) ^ m * (iteratedLaplacianWeak N m μ u : _ → ℂ) y) +
    c₀ * (WeightedSobolevH.toLp u : _ → ℂ) y +
    c₁ * ∑ i : Fin N, (y i : ℂ) * weakGradVal N m i u y

/-- Pointwise weak differential expression for
$\mathcal{L}_m u = -(-\Delta)^m u - \frac{1}{2m} y \cdot \nabla u + u$ on $H^{2m}(\mu)$. -/
def linearizedOpExpr (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N (2 * m) μ) (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  -((-1 : ℂ) ^ m * (iteratedLaplacianWeak N m μ u : _ → ℂ) y) -
    (1 / (2 * (m : ℂ))) * ∑ i : Fin N, (y i : ℂ) *
      (if hm : 1 ≤ m then
        (WeightedSobolevH.weakDeriv (Pi.single i 1)
          (degree_single_one_le_two_mul hm i) u : _ → ℂ) y
      else 0) +
    (WeightedSobolevH.toLp u : _ → ℂ) y

theorem linearizedOpExpr_def (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N (2 * m) μ) (y : EuclideanSpace ℝ (Fin N)) :
    linearizedOpExpr N m u y =
      -((-1 : ℂ) ^ m * (iteratedLaplacianWeak N m μ u : _ → ℂ) y) -
        (1 / (2 * (m : ℂ))) * ∑ i : Fin N, (y i : ℂ) *
          (if hm : 1 ≤ m then
            (WeightedSobolevH.weakDeriv (Pi.single i 1)
              (by rw [MultiIndex.degree_single]; omega) u : _ → ℂ) y
          else 0) +
        (WeightedSobolevH.toLp u : _ → ℂ) y := by
  unfold linearizedOpExpr; rfl

/-- Pointwise weak differential expression for
$\mathcal{L}_m^* v = -(-\Delta)^m v + (\frac{N}{2m} + 1) v + \frac{1}{2m} y \cdot \nabla v$
on $H^{2m}(\mu)$. -/
def formalAdjointOpExpr (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N (2 * m) μ) (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  -((-1 : ℂ) ^ m * (iteratedLaplacianWeak N m μ u : _ → ℂ) y) +
    ((N : ℂ) / (2 * (m : ℂ)) + 1) * (WeightedSobolevH.toLp u : _ → ℂ) y +
    (1 / (2 * (m : ℂ))) * ∑ i : Fin N, (y i : ℂ) *
      (if hm : 1 ≤ m then
        (WeightedSobolevH.weakDeriv (Pi.single i 1)
          (degree_single_one_le_two_mul hm i) u : _ → ℂ) y
      else 0)

theorem formalAdjointOpExpr_def (N m : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (u : WeightedSobolevH N (2 * m) μ) (y : EuclideanSpace ℝ (Fin N)) :
    formalAdjointOpExpr N m u y =
      -((-1 : ℂ) ^ m * (iteratedLaplacianWeak N m μ u : _ → ℂ) y) +
        ((N : ℂ) / (2 * (m : ℂ)) + 1) * (WeightedSobolevH.toLp u : _ → ℂ) y +
        (1 / (2 * (m : ℂ))) * ∑ i : Fin N, (y i : ℂ) *
          (if hm : 1 ≤ m then
            (WeightedSobolevH.weakDeriv (Pi.single i 1)
              (by rw [MultiIndex.degree_single]; omega) u : _ → ℂ) y
          else 0) := by
  unfold formalAdjointOpExpr; rfl

private lemma linearizedOpExpr_eq_affineDriftOpExpr (N m : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (u : WeightedSobolevH N (2 * m) μ) :
    linearizedOpExpr N m u = affineDriftOpExpr 1 (-(1 / (2 * (m : ℂ)))) N m u := by
  funext y; simp only [linearizedOpExpr, affineDriftOpExpr, weakGradVal]; ring

private lemma formalAdjointOpExpr_eq_affineDriftOpExpr (N m : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (u : WeightedSobolevH N (2 * m) μ) :
    formalAdjointOpExpr N m u =
      affineDriftOpExpr ((N : ℂ) / (2 * (m : ℂ)) + 1) (1 / (2 * (m : ℂ))) N m u := rfl

private lemma affineDriftOpExpr_add_ae (c₀ c₁ : ℂ) (N m : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (u v : WeightedSobolevH N (2 * m) μ) :
    affineDriftOpExpr c₀ c₁ N m (u + v) =ᵐ[μ]
      fun y ↦ affineDriftOpExpr c₀ c₁ N m u y + affineDriftOpExpr c₀ c₁ N m v y := by
  filter_upwards [Lp.coeFn_add (iteratedLaplacianWeak N m μ u) (iteratedLaplacianWeak N m μ v),
    Lp.coeFn_add (WeightedSobolevH.toLp u) (WeightedSobolevH.toLp v),
    weakGradVal_add_ae N m u v] with y h1 h2 h3
  simp only [affineDriftOpExpr, map_add]; rw [h1, h2, Pi.add_apply, Pi.add_apply]
  have hs : (∑ i : Fin N, (y i : ℂ) * weakGradVal N m i (u + v) y) =
      (∑ i : Fin N, (y i : ℂ) * weakGradVal N m i u y) +
      (∑ i : Fin N, (y i : ℂ) * weakGradVal N m i v y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h3 i, mul_add]
  rw [hs]; ring

private lemma affineDriftOpExpr_smul_ae (c₀ c₁ c : ℂ) (N m : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (u : WeightedSobolevH N (2 * m) μ) :
    affineDriftOpExpr c₀ c₁ N m (c • u) =ᵐ[μ] fun y ↦ c * affineDriftOpExpr c₀ c₁ N m u y := by
  filter_upwards [Lp.coeFn_smul c (iteratedLaplacianWeak N m μ u),
    Lp.coeFn_smul c (WeightedSobolevH.toLp u), weakGradVal_smul_ae c N m u] with y h1 h2 h3
  simp only [affineDriftOpExpr, map_smul]; rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hs : (∑ i : Fin N, (y i : ℂ) * weakGradVal N m i (c • u) y) =
      c * ∑ i : Fin N, (y i : ℂ) * weakGradVal N m i u y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [h3 i]; ring
  rw [hs, smul_eq_mul]; ring

private def affineDriftOpDomain (c₀ c₁ : ℂ) (N m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | ∃ u : WeightedSobolevH N (2 * m) μ,
    WeightedSobolevH.toLp u = f ∧ MemLp (affineDriftOpExpr c₀ c₁ N m u) 2 μ}
  zero_mem' := ⟨0, map_zero _, (MemLp.zero (μ := μ)).ae_eq <| by
    have h := affineDriftOpExpr_smul_ae c₀ c₁ (0 : ℂ) N m (0 : WeightedSobolevH N (2 * m) μ)
    rw [zero_smul] at h; exact (h.trans (Eventually.of_forall fun _ ↦ zero_mul _)).symm⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    exact ⟨u + v, map_add _ u v, (hu.add hv).ae_eq (affineDriftOpExpr_add_ae c₀ c₁ N m u v).symm⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl, hu⟩
    exact ⟨c • u, map_smul _ c u,
      (hu.const_smul c).ae_eq (affineDriftOpExpr_smul_ae c₀ c₁ c N m u).symm⟩

private lemma mem_affineDriftOpDomain_iff {c₀ c₁ : ℂ} {N m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {f : Lp ℂ 2 μ} :
    f ∈ affineDriftOpDomain c₀ c₁ N m μ ↔
      ∃ u : WeightedSobolevH N (2 * m) μ,
        WeightedSobolevH.toLp u = f ∧ MemLp (affineDriftOpExpr c₀ c₁ N m u) 2 μ := Iff.rfl

private def mkAffineDriftOpPMap (c₀ c₁ : ℂ) (N m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (hinj : Function.Injective (WeightedSobolevH.toLp (N := N) (k := 2 * m) (μ := μ))) :
    Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ where
  domain := affineDriftOpDomain c₀ c₁ N m μ
  toFun :=
    { toFun := fun f ↦
        let hf := mem_affineDriftOpDomain_iff.mp f.2
        hf.choose_spec.2.toLp (affineDriftOpExpr c₀ c₁ N m hf.choose)
      map_add' := fun f g ↦ by
        let hf := mem_affineDriftOpDomain_iff.mp f.2
        let hg := mem_affineDriftOpDomain_iff.mp g.2
        let hfg := mem_affineDriftOpDomain_iff.mp (f + g).2
        have hu_eq : hfg.choose = hf.choose + hg.choose :=
          hinj (by rw [hfg.choose_spec.1, map_add, hf.choose_spec.1, hg.choose_spec.1]; rfl)
        apply Lp.ext
        filter_upwards [hfg.choose_spec.2.coeFn_toLp,
          Lp.coeFn_add (hf.choose_spec.2.toLp _) (hg.choose_spec.2.toLp _),
          hf.choose_spec.2.coeFn_toLp, hg.choose_spec.2.coeFn_toLp,
          affineDriftOpExpr_add_ae c₀ c₁ N m hf.choose hg.choose] with y h1 h2 h3 h4 h5
        change (hfg.choose_spec.2.toLp _ : _ → ℂ) y = _ at h1
        rw [h1, hu_eq, h5, h2, Pi.add_apply, h3, h4]
      map_smul' := fun c f ↦ by
        let hf := mem_affineDriftOpDomain_iff.mp f.2
        let hcf := mem_affineDriftOpDomain_iff.mp (c • f).2
        have hu_eq : hcf.choose = c • hf.choose :=
          hinj (by rw [hcf.choose_spec.1, map_smul, hf.choose_spec.1]; rfl)
        apply Lp.ext
        filter_upwards [hcf.choose_spec.2.coeFn_toLp, Lp.coeFn_smul c (hf.choose_spec.2.toLp _),
          hf.choose_spec.2.coeFn_toLp, affineDriftOpExpr_smul_ae c₀ c₁ c N m hf.choose]
          with y h1 h2 h3 h4
        change (hcf.choose_spec.2.toLp _ : _ → ℂ) y = _ at h1
        rw [h1, hu_eq, h4, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3] }

private lemma mkAffineDriftOpPMap_apply_eq (c₀ c₁ : ℂ) (N m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (hinj : Function.Injective (WeightedSobolevH.toLp (N := N) (k := 2 * m) (μ := μ)))
    {u : WeightedSobolevH N (2 * m) μ} {f : (mkAffineDriftOpPMap c₀ c₁ N m μ hinj).domain}
    (hu : WeightedSobolevH.toLp u = f.1) (hmem : MemLp (affineDriftOpExpr c₀ c₁ N m u) 2 μ) :
    mkAffineDriftOpPMap c₀ c₁ N m μ hinj f = hmem.toLp (affineDriftOpExpr c₀ c₁ N m u) := by
  let hf := mem_affineDriftOpDomain_iff.mp f.2
  have heq : hf.choose = u := hinj (hf.choose_spec.1.trans hu.symm)
  apply Lp.ext; filter_upwards [hf.choose_spec.2.coeFn_toLp, hmem.coeFn_toLp] with y h1 h2
  change (hf.choose_spec.2.toLp _ : _ → ℂ) y = _ at h1
  rw [show (mkAffineDriftOpPMap c₀ c₁ N m μ hinj f : _ → ℂ) y =
    (hf.choose_spec.2.toLp (affineDriftOpExpr c₀ c₁ N m hf.choose) : _ → ℂ) y from rfl,
    h1, h2, heq]

/-- The unbounded linearized similarity operator
$\mathcal{L}_m = -(-\Delta)^m - \frac{1}{2m} y \cdot \nabla + I$ as a `LinearPMap` on
$L^2_\rho(\mathbb{R}^N)$. -/
def linearizedOpPMap (N m : ℕ) (a : ℝ) :
    Lp ℂ 2 (weightedMeasure N m a) →ₗ.[ℂ] Lp ℂ 2 (weightedMeasure N m a) :=
  mkAffineDriftOpPMap 1 (-(1 / (2 * (m : ℂ)))) N m (weightedMeasure N m a)
    (WeightedSobolevH.toLp_injective_weightedMeasure N (2 * m) m a)

theorem mem_linearizedOpDomain_iff {N m : ℕ} {a : ℝ} (f : Lp ℂ 2 (weightedMeasure N m a)) :
    f ∈ (linearizedOpPMap N m a).domain ↔
      ∃ u : WeightedSobolevH N (2 * m) (weightedMeasure N m a),
        WeightedSobolevH.toLp u = f ∧ MemLp (linearizedOpExpr N m u) 2 (weightedMeasure N m a) := by
  simp only [linearizedOpPMap, mkAffineDriftOpPMap, affineDriftOpDomain,
    linearizedOpExpr_eq_affineDriftOpExpr]; rfl

theorem linearizedOpPMap_apply_eq {N m : ℕ} {a : ℝ}
    {u : WeightedSobolevH N (2 * m) (weightedMeasure N m a)} {f : (linearizedOpPMap N m a).domain}
    (hu : WeightedSobolevH.toLp u = f.1)
    (hmem : MemLp (linearizedOpExpr N m u) 2 (weightedMeasure N m a)) :
    linearizedOpPMap N m a f = hmem.toLp (linearizedOpExpr N m u) := by
  have hmem' : MemLp (affineDriftOpExpr 1 (-(1 / (2 * (m : ℂ)))) N m u) 2
      (weightedMeasure N m a) := by rwa [← linearizedOpExpr_eq_affineDriftOpExpr]
  refine (mkAffineDriftOpPMap_apply_eq 1 (-(1 / (2 * (m : ℂ)))) N m (weightedMeasure N m a)
    (WeightedSobolevH.toLp_injective_weightedMeasure N (2 * m) m a) hu hmem').trans ?_
  apply Lp.ext; filter_upwards [hmem'.coeFn_toLp, hmem.coeFn_toLp] with y h1 h2
  rw [h1, h2, linearizedOpExpr_eq_affineDriftOpExpr]

/-- The unbounded formal adjoint operator
$\mathcal{L}_m^* = -(-\Delta)^m + (\frac{N}{2m} + 1) I + \frac{1}{2m} y \cdot \nabla$
as a `LinearPMap` on $L^2_{\rho^*}(\mathbb{R}^N)$. -/
def formalAdjointOpPMap (N m : ℕ) (a : ℝ) :
    Lp ℂ 2 (dualWeightedMeasure N m a) →ₗ.[ℂ] Lp ℂ 2 (dualWeightedMeasure N m a) :=
  mkAffineDriftOpPMap ((N : ℂ) / (2 * (m : ℂ)) + 1) (1 / (2 * (m : ℂ))) N m
    (dualWeightedMeasure N m a)
    (WeightedSobolevH.toLp_injective_dualWeightedMeasure N (2 * m) m a)

theorem mem_formalAdjointOpDomain_iff {N m : ℕ} {a : ℝ}
    (f : Lp ℂ 2 (dualWeightedMeasure N m a)) :
    f ∈ (formalAdjointOpPMap N m a).domain ↔
      ∃ u : WeightedSobolevH N (2 * m) (dualWeightedMeasure N m a),
        WeightedSobolevH.toLp u = f ∧
          MemLp (formalAdjointOpExpr N m u) 2 (dualWeightedMeasure N m a) := by
  simp only [formalAdjointOpPMap, mkAffineDriftOpPMap, affineDriftOpDomain,
    formalAdjointOpExpr_eq_affineDriftOpExpr]; rfl

theorem formalAdjointOpPMap_apply_eq {N m : ℕ} {a : ℝ}
    {u : WeightedSobolevH N (2 * m) (dualWeightedMeasure N m a)}
    {f : (formalAdjointOpPMap N m a).domain} (hu : WeightedSobolevH.toLp u = f.1)
    (hmem : MemLp (formalAdjointOpExpr N m u) 2 (dualWeightedMeasure N m a)) :
    formalAdjointOpPMap N m a f = hmem.toLp (formalAdjointOpExpr N m u) := by
  have hmem' : MemLp (affineDriftOpExpr ((N : ℂ) / (2 * (m : ℂ)) + 1)
      (1 / (2 * (m : ℂ))) N m u) 2 (dualWeightedMeasure N m a) := by
    rwa [← formalAdjointOpExpr_eq_affineDriftOpExpr]
  refine (mkAffineDriftOpPMap_apply_eq ((N : ℂ) / (2 * (m : ℂ)) + 1) (1 / (2 * (m : ℂ))) N m
    (dualWeightedMeasure N m a)
    (WeightedSobolevH.toLp_injective_dualWeightedMeasure N (2 * m) m a) hu hmem').trans ?_
  apply Lp.ext; filter_upwards [hmem'.coeFn_toLp, hmem.coeFn_toLp] with y h1 h2
  rw [h1, h2, formalAdjointOpExpr_eq_affineDriftOpExpr]

end EigenfunctionsAndOperators

/-! ### Part 4: Unmarked (`0`-Megatheorem) Eigenfunction PDE, Membership, and Sharpness -/

section UnmarkedBaseResults

@[simp] theorem polyharmonicEigenvalue_zero {N : ℕ} (m : ℕ) :
    polyharmonicEigenvalue m (0 : MultiIndex N) = 1 := by simp [polyharmonicEigenvalue_def]

theorem polyharmonicEigenvalue_le_one {N : ℕ} {m : ℕ} (hm : 1 ≤ m) (β : MultiIndex N) :
    polyharmonicEigenvalue m β ≤ 1 := by
  rw [polyharmonicEigenvalue_def]
  have hm0 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  linarith [div_nonneg (Nat.cast_nonneg (MultiIndex.degree β)) hm0.le]

@[simp] theorem isotropicEigenpoly_zero (N m : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    isotropicEigenpoly N m (0 : MultiIndex N) y = 1 := by simp [isotropicEigenpoly_def]

private lemma contDiff_monomial_euclid {N : ℕ} (β : MultiIndex N) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) := by
  simpa [MultiIndex.monomial_def] using
    (MultiIndex.contDiff_monomial_euclideanSpace (𝕜 := ℝ) (n := ∞) β)

private lemma coe_add_nat_le_infty (k : ℕ) : ((k : ℕ∞ω)) ≤ (∞ : ℕ∞ω) := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

private lemma infty_add_nat_le_infty (k : ℕ) : (∞ : ℕ∞ω) + (k : ℕ) ≤ (∞ : ℕ∞ω) := by
  change ((⊤ : ℕ∞) : ℕ∞ω) + ((k : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
  rw [← WithTop.coe_add, top_add]

private lemma iteratedLaplacian_monomial_scaling {N : ℕ} (k : ℕ) (β : MultiIndex N)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    t ^ (2 * k) * InnerProductSpace.iteratedLaplacian k
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) (t • y) =
      t ^ MultiIndex.degree β * InnerProductSpace.iteratedLaplacian k
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y := by
  let P : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ∏ i : Fin N, z i ^ β i
  have h1 := congrFun (InnerProductSpace.iteratedLaplacian_comp_smul_right k t P) y
  rw [smul_eq_mul] at h1
  rw [← h1, show (fun z : EuclideanSpace ℝ (Fin N) ↦ P (t • z)) = t ^ MultiIndex.degree β • P from
    funext fun z ↦ by
      have h : (∏ i : Fin N, (t • z) i ^ β i) = ∏ i : Fin N, (t ^ β i * z i ^ β i) :=
        Finset.prod_congr rfl fun _ _ ↦ by simp [mul_pow]
      rw [show P (t • z) = ∏ i : Fin N, (t • z) i ^ β i from rfl, h, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]; rfl]
  simpa [smul_eq_mul] using (InnerProductSpace.iteratedLaplacian_smul_nhds (m := k)
    (t ^ MultiIndex.degree β) ((contDiff_monomial_euclid β).contDiffAt.of_le
      (coe_add_nat_le_infty _)) (x := y)).eq_of_nhds

private lemma iteratedDeriv_pow_zero_of_lt {n k : ℕ} (h : n < k) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ k) 0 = 0 := by
  induction n generalizing k with
  | zero => simp [zero_pow (by omega : k ≠ 0)]
  | succ n ih =>
    rw [iteratedDeriv_succ',
      show (deriv fun t : ℝ ↦ t ^ k) = (k : ℝ) • (fun t : ℝ ↦ t ^ (k - 1)) from
        funext fun t ↦ by simp [smul_eq_mul],
      iteratedDeriv_const_smul ((contDiff_id.pow (k - 1)).contDiffAt.of_le
        (coe_add_nat_le_infty _)), smul_eq_mul, ih (by omega), mul_zero]

private lemma iteratedDeriv_pow_self_zero (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ k) (0 : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      show (deriv fun t : ℝ ↦ t ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (fun t : ℝ ↦ t ^ k) from
        funext fun t ↦ by simp [smul_eq_mul],
      iteratedDeriv_const_smul ((contDiff_id.pow k).contDiffAt.of_le (coe_add_nat_le_infty _)),
      smul_eq_mul, ih, Nat.factorial_succ]
    push_cast; ring

private lemma iteratedLaplacian_monomial_eq_zero_of_lt {N k : ℕ} {β : MultiIndex N}
    (h : MultiIndex.degree β < 2 * k) (y : EuclideanSpace ℝ (Fin N)) :
    InnerProductSpace.iteratedLaplacian k
      (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y = 0 := by
  let g := InnerProductSpace.iteratedLaplacian k
    (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_monomial_euclid β).iteratedLaplacian (infty_add_nat_le_infty (2 * k))
  have heq : (fun t : ℝ ↦ t ^ (2 * k) * g (t • y)) = fun t : ℝ ↦ t ^ MultiIndex.degree β * g y :=
    funext fun t ↦ iteratedLaplacian_monomial_scaling k β t y
  have hd_lhs : iteratedDeriv (MultiIndex.degree β)
      (fun t : ℝ ↦ t ^ (2 * k) * g (t • y)) 0 = 0 := by
    have hmul : (fun t : ℝ ↦ t ^ (2 * k) * g (t • y)) =
        (fun t : ℝ ↦ t ^ (2 * k)) * (fun t : ℝ ↦ g (t • y)) := rfl
    have hpow_cd : ContDiffAt ℝ (MultiIndex.degree β) (fun t : ℝ ↦ t ^ (2 * k)) 0 :=
      (contDiff_id.pow (2 * k)).contDiffAt.of_le (coe_add_nat_le_infty _)
    have hg_cd : ContDiffAt ℝ (MultiIndex.degree β) (fun t : ℝ ↦ g (t • y)) 0 :=
      (hg.comp (contDiff_id.smul contDiff_const)).contDiffAt.of_le (coe_add_nat_le_infty _)
    rw [hmul, iteratedDeriv_mul hpow_cd hg_cd]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [iteratedDeriv_pow_zero_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt h),
      mul_zero, zero_mul]
  have hd_rhs : iteratedDeriv (MultiIndex.degree β)
      (fun t : ℝ ↦ t ^ MultiIndex.degree β * g y) 0 =
        ((MultiIndex.degree β).factorial : ℝ) * g y := by
    rw [iteratedDeriv_mul_const_field (fun t : ℝ ↦ t ^ MultiIndex.degree β) (g y),
      iteratedDeriv_pow_self_zero]
  exact mul_eq_zero.mp (by rw [← hd_rhs, ← heq, hd_lhs]) |>.resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma iteratedLaplacian_monomial_homog {N k : ℕ} {β : MultiIndex N}
    (hk : 2 * k ≤ MultiIndex.degree β) (t : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    InnerProductSpace.iteratedLaplacian k
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) (t • y) =
      t ^ (MultiIndex.degree β - 2 * k) * InnerProductSpace.iteratedLaplacian k
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y := by
  let g := InnerProductSpace.iteratedLaplacian k
    (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_monomial_euclid β).iteratedLaplacian (infty_add_nat_le_infty (2 * k))
  have hne : ∀ s : ℝ, s ≠ 0 → g (s • y) = s ^ (MultiIndex.degree β - 2 * k) * g y := fun s hs ↦ by
    have hsc := iteratedLaplacian_monomial_scaling k β s y
    rw [show s ^ MultiIndex.degree β = s ^ (2 * k) * s ^ (MultiIndex.degree β - 2 * k) from by
      rw [← pow_add, Nat.add_sub_of_le hk], mul_assoc] at hsc
    exact mul_left_cancel₀ (pow_ne_zero (2 * k) hs) hsc
  rcases eq_or_ne t 0 with rfl | ht
  · exact tendsto_nhds_unique
      ((hg.continuous.comp (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      ((((continuous_id.pow _).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun s hs ↦
          (hne s (Set.mem_compl_singleton_iff.mp hs)).symm))
  · exact hne t ht

private lemma inner_gradient_iteratedLaplacian_monomial {N k : ℕ} {β : MultiIndex N}
    (hk : 2 * k ≤ MultiIndex.degree β) (y : EuclideanSpace ℝ (Fin N)) :
    ⟪y, ∇ (InnerProductSpace.iteratedLaplacian k
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i)) y⟫_ℝ =
      ((MultiIndex.degree β - 2 * k : ℕ) : ℝ) *
        InnerProductSpace.iteratedLaplacian k
          (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y := by
  let g := InnerProductSpace.iteratedLaplacian k
    (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_monomial_euclid β).iteratedLaplacian (infty_add_nat_le_infty (2 * k))
  have hd_g : HasDerivAt (fun t : ℝ ↦ g (t • y)) (fderiv ℝ g y y) 1 := by
    have h1 : HasFDerivAt g (fderiv ℝ g y) ((1 : ℝ) • y) := by
      rw [one_smul]; exact ((hg.differentiable (by simp)) y).hasFDerivAt
    exact h1.comp_hasDerivAt 1 (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ t ^ (MultiIndex.degree β - 2 * k) * g y)
      (((MultiIndex.degree β - 2 * k : ℕ) : ℝ) * g y) 1 := by
    simpa using (hasDerivAt_pow (MultiIndex.degree β - 2 * k) (1 : ℝ)).mul_const (g y)
  rw [show (fun t : ℝ ↦ g (t • y)) = fun t : ℝ ↦ t ^ (MultiIndex.degree β - 2 * k) * g y from
    funext fun t ↦ iteratedLaplacian_monomial_homog hk t y] at hd_g
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  exact hd_g.unique hd_rhs

/-- Unmarked (`0`-megatheorem) pointwise PDE identity for `isotropicEigenpoly N m β` on
$\mathbb{R}^N$ ($m \ge 1$):
$-(-\Delta)^m \psi_\beta - \frac{1}{2m} y \cdot \nabla \psi_\beta + \psi_\beta
= \lambda_\beta \psi_\beta$. -/
theorem linearizedOpND_isotropicEigenpoly {N m : ℕ} (hm : 1 ≤ m)
    (β : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) :
    -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (isotropicEigenpoly N m β) y) -
        (1 / (2 * (m : ℝ))) * ⟪y, ∇ (isotropicEigenpoly N m β) y⟫_ℝ +
        isotropicEigenpoly N m β y =
      polyharmonicEigenvalue m β * isotropicEigenpoly N m β y := by
  let P : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ∏ i : Fin N, z i ^ β i
  have hP : ContDiff ℝ ∞ P := contDiff_monomial_euclid β
  let R : ℕ := MultiIndex.degree β / (2 * m)
  let cβ : ℝ := (Real.sqrt ((∏ i : Fin N, (β i).factorial : ℕ) : ℝ))⁻¹
  let coeff : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)
  let term : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun j z ↦ coeff j * InnerProductSpace.iteratedLaplacian (j * m) P z
  have hterm_cd : ∀ j, ContDiff ℝ ∞ (term j) := fun j ↦
    contDiff_const.mul (hP.iteratedLaplacian (infty_add_nat_le_infty (2 * (j * m))))
  have hsum_eq : isotropicEigenpoly N m β = fun z ↦ cβ * ∑ j ∈ Finset.range (R + 1), term j z :=
    rfl
  have hlap_sum : InnerProductSpace.iteratedLaplacian m (isotropicEigenpoly N m β) y =
      cβ * ∑ j ∈ Finset.range (R + 1),
        coeff j * InnerProductSpace.iteratedLaplacian ((j + 1) * m) P y := by
    rw [hsum_eq]
    have hsm := (InnerProductSpace.iteratedLaplacian_smul_nhds (m := m) cβ
      (ContDiffAt.sum (s := Finset.range (R + 1)) fun j _ ↦
        (hterm_cd j).contDiffAt.of_le (coe_add_nat_le_infty _)) (x := y)).eq_of_nhds
    change InnerProductSpace.iteratedLaplacian m
      (fun z ↦ cβ * ∑ j ∈ Finset.range (R + 1), term j z) y =
      cβ * InnerProductSpace.iteratedLaplacian m
        (fun z ↦ ∑ j ∈ Finset.range (R + 1), term j z) y at hsm
    rw [hsm]; congr 1
    have hsum_lap : ∀ s : Finset ℕ,
        InnerProductSpace.iteratedLaplacian m (fun z ↦ ∑ j ∈ s, term j z) y =
          ∑ j ∈ s, InnerProductSpace.iteratedLaplacian m (term j) y := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty =>
        rw [show (fun z : EuclideanSpace ℝ (Fin N) ↦ ∑ j ∈ ∅, term j z) = 0 from by
          ext z; simp, InnerProductSpace.iteratedLaplacian_zero_fun]; rfl
      | insert a s ha ih =>
        have hadd := (InnerProductSpace.iteratedLaplacian_add_nhds (m := m)
          ((hterm_cd a).contDiffAt.of_le (coe_add_nat_le_infty _))
          (ContDiffAt.sum (s := s) fun j _ ↦
            (hterm_cd j).contDiffAt.of_le (coe_add_nat_le_infty _)) (x := y)).eq_of_nhds
        rw [show (fun z ↦ ∑ j ∈ insert a s, term j z) = term a + fun z ↦ ∑ j ∈ s, term j z from
          funext fun z ↦ Finset.sum_insert ha, hadd, Pi.add_apply, ih, Finset.sum_insert ha]
    rw [hsum_lap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm_j := (InnerProductSpace.iteratedLaplacian_smul_nhds (m := m) (coeff j)
      ((hP.iteratedLaplacian (infty_add_nat_le_infty (2 * (j * m)))).contDiffAt.of_le
        (coe_add_nat_le_infty _)) (x := y)).eq_of_nhds
    change InnerProductSpace.iteratedLaplacian m
      (fun z ↦ coeff j * InnerProductSpace.iteratedLaplacian (j * m) P z) y =
      coeff j * InnerProductSpace.iteratedLaplacian m
        (InnerProductSpace.iteratedLaplacian (j * m) P) y at hsm_j
    dsimp only [term]
    rw [hsm_j, ← InnerProductSpace.iteratedLaplacian_add, show m + j * m = (j + 1) * m by ring]
  have hj_le_fn : ∀ j ∈ Finset.range (R + 1), 2 * (j * m) ≤ MultiIndex.degree β := fun j hj ↦
    calc 2 * (j * m) ≤ 2 * (R * m) := by gcongr; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      _ = R * (2 * m) := by ring
      _ ≤ MultiIndex.degree β := Nat.div_mul_le_self (MultiIndex.degree β) (2 * m)
  have hgrad_sum : ⟪y, ∇ (isotropicEigenpoly N m β) y⟫_ℝ =
      cβ * ∑ j ∈ Finset.range (R + 1),
        coeff j * (((MultiIndex.degree β - 2 * (j * m) : ℕ) : ℝ) *
          InnerProductSpace.iteratedLaplacian (j * m) P y) := by
    rw [hsum_eq, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    have hfd_sum := (HasFDerivAt.fun_sum (u := Finset.range (R + 1)) fun j _ ↦
      ((hterm_cd j).differentiable (by simp) y).hasFDerivAt).const_smul cβ
    change HasFDerivAt (fun z ↦ cβ * ∑ j ∈ Finset.range (R + 1), term j z)
      (cβ • ∑ i ∈ Finset.range (R + 1), fderiv ℝ (term i) y) y at hfd_sum
    rw [hfd_sum.fderiv, smul_apply, sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 := ((hP.iteratedLaplacian (infty_add_nat_le_infty (2 * (j * m)))).differentiable
      (by simp) y).hasFDerivAt.const_smul (coeff j)
    change HasFDerivAt (fun z ↦ coeff j * InnerProductSpace.iteratedLaplacian (j * m) P z)
      (coeff j • fderiv ℝ (InnerProductSpace.iteratedLaplacian (j * m) P) y) y at h1
    have hd_j : fderiv ℝ (term j) y y =
        coeff j * ⟪y, ∇ (InnerProductSpace.iteratedLaplacian (j * m) P) y⟫_ℝ := by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      simpa [term, smul_eq_mul] using congrFun (congrArg DFunLike.coe h1.fderiv) y
    rw [hd_j, inner_gradient_iteratedLaplacian_monomial (hj_le_fn j hj) y]
  have hlast_zero : InnerProductSpace.iteratedLaplacian ((R + 1) * m) P y = 0 :=
    iteratedLaplacian_monomial_eq_zero_of_lt (by
      have hlt := Nat.lt_mul_div_succ (MultiIndex.degree β) (by omega : 0 < 2 * m)
      rwa [show 2 * ((R + 1) * m) = 2 * m * (R + 1) by ring]) y
  have hlap_shift : (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (R + 1),
        coeff j * InnerProductSpace.iteratedLaplacian ((j + 1) * m) P y =
      ∑ j ∈ Finset.range (R + 1),
        (j : ℝ) * coeff j * InnerProductSpace.iteratedLaplacian (j * m) P y := by
    rw [Finset.sum_range_succ, hlast_zero, mul_zero, add_zero, Finset.mul_sum,
      show (∑ j ∈ Finset.range (R + 1),
          (j : ℝ) * coeff j * InnerProductSpace.iteratedLaplacian (j * m) P y) =
        ∑ j ∈ Finset.range R, ((j + 1 : ℕ) : ℝ) * coeff (j + 1) *
          InnerProductSpace.iteratedLaplacian ((j + 1) * m) P y from by
        rw [Finset.sum_range_succ']; simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coeff, Nat.factorial_succ]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; rw [show ((j + 1) * m : ℕ) = j * m + m by ring, pow_add]; field_simp
  rw [hlap_sum, hgrad_sum, hsum_eq, polyharmonicEigenvalue_def]
  have hcomb : ∀ S₁ S₂ S₃ : ℝ,
      -((-1 : ℝ) ^ m * (cβ * S₁)) - (1 / (2 * (m : ℝ))) * (cβ * S₂) + cβ * S₃ =
        cβ * (-((-1 : ℝ) ^ m * S₁) - (1 / (2 * (m : ℝ))) * S₂ + S₃) := fun _ _ _ ↦ by ring
  rw [hcomb, hlap_shift,
    show (1 - (MultiIndex.degree β : ℝ) / (2 * (m : ℝ))) *
        (cβ * ∑ j ∈ Finset.range (R + 1), term j y) =
      cβ * ((1 - (MultiIndex.degree β : ℝ) / (2 * (m : ℝ))) *
        ∑ j ∈ Finset.range (R + 1), term j y) from by ring]
  congr 1; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hm0 : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [Nat.cast_sub (hj_le_fn j hj)]; push_cast; dsimp only [term]; field_simp; ring

/-- Sharpness witness (`0` megatheorems): in dimension `1 ≤ N` with `0 ≤ a`, the constant
function `1` is not in `L^2(dualWeightedMeasure N m a)`. -/
theorem not_memLp_dualWeightedMeasure_const_one {N m : ℕ} (hN : 1 ≤ N)
    {a : ℝ} (ha : 0 ≤ a) :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℂ)) 2 (dualWeightedMeasure N m a) := by
  intro hmem
  rcases (eLpNorm_const_lt_top_iff two_ne_zero ENNReal.ofNat_ne_top).mp hmem.eLpNorm_lt_top with
    h1 | hfin
  · exact one_ne_zero h1
  · have hle : volume (Set.univ : Set (EuclideanSpace ℝ (Fin N))) ≤
        dualWeightedMeasure N m a Set.univ := by
      rw [dualWeightedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc volume (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
          = ∫⁻ _ : EuclideanSpace ℝ (Fin N), 1 ∂volume := by simp
        _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (dualWeightedDensity m a y) ∂volume :=
            lintegral_mono fun y ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
              (Real.one_le_exp (mul_nonneg ha (Real.rpow_nonneg (norm_nonneg y) _)))
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    let B : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦ Metric.ball ((k : ℝ) • e₀) (1 / 3)
    have hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ by
      dsimp only; rw [Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
      have hd : (1 : ℝ) ≤ dist ((i : ℝ) • e₀) ((j : ℝ) • e₀) := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hij))
      have tri := dist_triangle ((i : ℝ) • e₀) x ((j : ℝ) • e₀)
      have h1 : dist ((i : ℝ) • e₀) x < 1 / 3 := by simpa [dist_comm] using Metric.mem_ball.mp hxi
      have h2 : dist x ((j : ℝ) • e₀) < 1 / 3 := Metric.mem_ball.mp hxj
      linarith
    have hm_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 3)) :=
      Metric.measure_ball_pos volume 0 (by norm_num)
    have hsum_top : (∑' k : ℕ, volume (B k)) = ⊤ := by
      have hconst : ∀ k : ℕ, volume (B k) =
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 3)) := fun k ↦ by
        simpa [B] using MeasureTheory.Measure.addHaar_ball_center volume ((k : ℝ) • e₀) (1 / 3)
      simp_rw [hconst, ENNReal.tsum_const_eq_top_of_ne_zero hm_pos.ne']
    have htop : volume (Set.univ : Set (EuclideanSpace ℝ (Fin N))) = ⊤ :=
      top_le_iff.mp (hsum_top ▸ (measure_iUnion hdisj fun _ ↦ measurableSet_ball).symm ▸
        measure_mono (Set.subset_univ _))
    exact hfin.ne (top_le_iff.mp (htop ▸ hle))

private lemma poly_bound_iteratedLaplacian_monomial {N k : ℕ} (β : MultiIndex N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin N),
      |InnerProductSpace.iteratedLaplacian k
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y| ≤
        C * (1 + ‖y‖) ^ MultiIndex.degree β := by
  by_cases hk : MultiIndex.degree β < 2 * k
  · exact ⟨0, le_rfl, fun y ↦ by rw [iteratedLaplacian_monomial_eq_zero_of_lt hk y, abs_zero,
    zero_mul]⟩
  · have hle : 2 * k ≤ MultiIndex.degree β := Nat.le_of_not_lt hk
    let g := InnerProductSpace.iteratedLaplacian k
      (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i)
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_monomial_euclid β).iteratedLaplacian (infty_add_nat_le_infty (2 * k))
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn
        hg.continuous.continuousOn
    refine ⟨C, (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one)), fun y ↦ ?_⟩
    change |g y| ≤ C * (1 + ‖y‖) ^ MultiIndex.degree β
    by_cases hy0 : y = 0
    · subst hy0; simpa using hC 0 (mem_closedBall_self zero_le_one)
    · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : EuclideanSpace ℝ (Fin N) := ‖y‖⁻¹ • y
      have hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ hnp.ne']
      have hhom : g y = ‖y‖ ^ (MultiIndex.degree β - 2 * k) * g u := by
        conv_lhs => rw [← show ‖y‖ • u =
          y by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnp.ne', one_smul]]
        exact iteratedLaplacian_monomial_homog hle ‖y‖ u
      rw [hhom, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg y) _)]
      calc ‖y‖ ^ (MultiIndex.degree β - 2 * k) * |g u|
          ≤ ‖y‖ ^ (MultiIndex.degree β - 2 * k) * C :=
            mul_le_mul_of_nonneg_left (by simpa using hC u hu) (pow_nonneg (norm_nonneg y) _)
        _ ≤ (1 + ‖y‖) ^ MultiIndex.degree β * C :=
            mul_le_mul_of_nonneg_right
              ((pow_le_pow_left₀ (norm_nonneg y) (le_add_of_nonneg_left zero_le_one) _).trans
                (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) (Nat.sub_le _ _)))
              ((norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one)))
        _ = C * (1 + ‖y‖) ^ MultiIndex.degree β := mul_comm _ _

private lemma integrable_one_add_norm_pow_mul_weightedDensity {N m : ℕ} (hm : 1 ≤ m)
    {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 +
      ‖y‖) ^ d * weightedDensity m a y) volume := by
  have hν : 1 < rescaledDecayExponent m := rescaledDecayExponent_gt_one hm
  let c : ℝ := a / 2; have hc : 0 < c := half_pos ha
  let M : ℝ := (d.factorial : ℝ) * Real.exp c / c ^ d * Real.exp a
  refine ((TauCeti.integrable_exp_neg_mul_norm volume hc).const_mul M).mono'
    (((continuous_const.add continuous_norm).pow d).mul
      (continuous_weightedDensity m a)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have h1y : 0 ≤ 1 + ‖y‖ := by positivity
  have hpow : (1 + ‖y‖) ^ d ≤ ((d.factorial : ℝ) * Real.exp c / c ^ d) * Real.exp (c * ‖y‖) := by
    have hdiv := Real.pow_div_factorial_le_exp (x := c * (1 + ‖y‖)) (mul_nonneg hc.le h1y) d
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d)), mul_add, mul_one,
      Real.exp_add] at hdiv
    calc (1 + ‖y‖) ^ d = ((1 + ‖y‖) ^ d * c ^ d) / c ^ d :=
          (mul_div_cancel_right₀ _ (pow_ne_zero d hc.ne')).symm
      _ ≤ (Real.exp c * Real.exp (c * ‖y‖) * (d.factorial : ℝ)) / c ^ d :=
          div_le_div_of_nonneg_right (by linarith) (pow_nonneg hc.le d)
      _ = ((d.factorial : ℝ) * Real.exp c / c ^ d) * Real.exp (c * ‖y‖) := by ring
  have hw_bd : weightedDensity m a y ≤ Real.exp a * Real.exp (-a * ‖y‖) := by
    rw [weightedDensity_def, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hnr : ‖y‖ - 1 ≤ ‖y‖ ^ rescaledDecayExponent m := by
      rcases le_or_gt ‖y‖ 1 with hr1 | hr1
      · linarith [Real.rpow_nonneg (norm_nonneg y) (rescaledDecayExponent m)]
      · have h1 := Real.rpow_le_rpow_of_exponent_le hr1.le hν.le; rw [Real.rpow_one] at h1; linarith
    nlinarith [ha]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h1y d) (weightedDensity_pos m a y).le)]
  calc (1 + ‖y‖) ^ d * weightedDensity m a y
      ≤ (((d.factorial : ℝ) * Real.exp c / c ^ d) * Real.exp (c * ‖y‖)) *
          (Real.exp a * Real.exp (-a * ‖y‖)) :=
        mul_le_mul hpow hw_bd (weightedDensity_pos m a y).le (by positivity)
    _ = M * Real.exp (-(c * ‖y‖)) := by
        dsimp [M]
        rw [mul_assoc (_ * Real.exp c / c ^ d), mul_left_comm (Real.exp (c * ‖y‖)) (Real.exp a),
          ← Real.exp_add, show c * ‖y‖ + -a * ‖y‖ = -(c * ‖y‖) from by dsimp [c]; ring]
        ring

/-- Unconditional (`0`-megatheorem) weighted $L^2_\rho(\mathbb{R}^N)$ membership of every
isotropic eigenfunction `isotropicEigenpoly N m β` for `1 ≤ m` and `0 < a`. -/
theorem memLp_isotropicEigenpoly {N m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (β : MultiIndex N) :
    MemLp (fun y ↦ (isotropicEigenpoly N m β y : ℂ)) 2 (weightedMeasure N m a) := by
  let cβ : ℝ := (Real.sqrt ((∏ i : Fin N, (β i).factorial : ℕ) : ℝ))⁻¹
  have hsum_bd : ∀ s : Finset ℕ, Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
      ∑ j ∈ s, ((-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)) *
        InnerProductSpace.iteratedLaplacian (j * m)
          (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin N),
        |∑ j ∈ s, ((-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)) *
          InnerProductSpace.iteratedLaplacian (j * m)
            (fun z : EuclideanSpace ℝ (Fin N) ↦ ∏ i : Fin N, z i ^ β i) y| ≤
          C * (1 + ‖y‖) ^ MultiIndex.degree β := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => exact ⟨by simp [continuous_const], 0, le_rfl, fun _ ↦ by simp⟩
    | @insert j s hj ih =>
      obtain ⟨Cj, hCj0, hCj⟩ := poly_bound_iteratedLaplacian_monomial (k := j * m) β
      obtain ⟨hcs, Cs, hCs0, hCs⟩ := ih
      refine ⟨?_, |(-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)| * Cj + Cs, by positivity, fun y ↦ ?_⟩
      · simp_rw [Finset.sum_insert hj]
        exact (continuous_const.mul ((contDiff_monomial_euclid β).iteratedLaplacian
          (infty_add_nat_le_infty (2 * (j * m)))).continuous).add hcs
      · rw [Finset.sum_insert hj]
        calc |((-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)) *
                InnerProductSpace.iteratedLaplacian (j * m) _ y + _|
            ≤ |((-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)) *
                InnerProductSpace.iteratedLaplacian (j * m) _ y| + |∑ k ∈ s, _| := abs_add_le _ _
          _ ≤ |(-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)| * (Cj * (1 + ‖y‖) ^ MultiIndex.degree β) +
                Cs * (1 + ‖y‖) ^ MultiIndex.degree β := by
              rw [abs_mul]; gcongr
              · exact hCj y
              · exact hCs y
          _ = (|(-1 : ℝ) ^ (j * m) / (j.factorial : ℝ)| * Cj + Cs) *
                (1 + ‖y‖) ^ MultiIndex.degree β := by ring
  obtain ⟨hcont_sum, C₀, hC₀, hbd₀⟩ := hsum_bd (Finset.range (MultiIndex.degree β / (2 * m) + 1))
  let C : ℝ := |cβ| * C₀
  have hbd : ∀ y : EuclideanSpace ℝ (Fin N),
      |isotropicEigenpoly N m β y| ≤ C * (1 + ‖y‖) ^ MultiIndex.degree β := fun y ↦ by
    rw [isotropicEigenpoly_def, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbd₀ y) (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have hcont_iso : Continuous (isotropicEigenpoly N m β) := by
    unfold isotropicEigenpoly; exact continuous_const.mul hcont_sum
  have hmeas : AEStronglyMeasurable (fun y ↦ (isotropicEigenpoly N m β y : ℂ))
      (weightedMeasure N m a) :=
    (Complex.continuous_ofReal.comp hcont_iso).aestronglyMeasurable
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas,
    ENNReal.toReal_ofNat, weightedMeasure_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
      (continuous_weightedDensity m a).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint := (integrable_one_add_norm_pow_mul_weightedDensity (N := N) hm ha
    (2 * MultiIndex.degree β)).const_mul (C ^ 2)
  refine (lintegral_mono fun y ↦ ?_).trans_lt hint.hasFiniteIntegral
  rw [Pi.mul_apply, ENNReal.rpow_two, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.ofReal_mul (weightedDensity_pos m a y).le]
  have hle_sq : |isotropicEigenpoly N m β y| ^ 2 ≤
    C ^ 2 * (1 + ‖y‖) ^ (2 * MultiIndex.degree β) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbd y) 2
    rwa [mul_pow, ← pow_mul, mul_comm (MultiIndex.degree β) 2] at hsq
  have hnn : 0 ≤ C ^ 2 * ((1 + ‖y‖) ^ (2 * MultiIndex.degree β) * weightedDensity m a y) :=
    mul_nonneg (sq_nonneg C)
      (mul_nonneg (pow_nonneg (by positivity) _) (weightedDensity_pos m a y).le)
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ofReal_norm _)
  rw [Real.norm_of_nonneg hnn]
  calc weightedDensity m a y * |isotropicEigenpoly N m β y| ^ 2
      ≤ weightedDensity m a y * (C ^ 2 * (1 + ‖y‖) ^ (2 * MultiIndex.degree β)) :=
        mul_le_mul_of_nonneg_left hle_sq (weightedDensity_pos m a y).le
    _ = C ^ 2 * ((1 + ‖y‖) ^ (2 * MultiIndex.degree β) * weightedDensity m a y) := by ring

end UnmarkedBaseResults

/-! ### Part 5: Galaktionov (2001) Weighted Polyharmonic Spectral Pillars -/

section GalaktionovPillars

/-- **Galaktionov Direct Weighted Polyharmonic Spectral Pillar (2001).**
For $N, m \ge 1$, there exists $a_0 > 0$ such that for all $0 < a \le a_0$ with weight
$\rho(y) = \exp(-a \|y\|^{2m/(2m-1)})$: (1) $\mathcal{L}_m : H^{2m}_\rho \to L^2_\rho$ is
bounded; (2) $\sigma(\mathcal{L}_m) = \{1 - |\beta|/(2m) : \beta \in \mathbb{N}^N\}$; and
(3) $\{\psi_\beta\}$ spans a dense subspace of $L^2_\rho(\mathbb{R}^N)$.

Reference: V. A. Galaktionov, *R. Soc. Lond. Proc. Ser. A Math. Phys. Eng. Sci.* 457 (2001),
no. 2011, 1623–1643. -/
megatheorem galaktionov_weightedPolyharmonic_direct_spectral
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ u : WeightedSobolevH N (2 * m) (weightedMeasure N m a),
          ∃ hmem : MemLp (linearizedOpExpr N m u) 2 (weightedMeasure N m a),
            ‖hmem.toLp (linearizedOpExpr N m u)‖ ≤ C * ‖u‖) ∧
      (linearizedOpPMap N m a).spectrum =
        Set.range (fun β : MultiIndex N ↦ (polyharmonicEigenvalue m β : ℂ)) ∧
      ∃ hmem : ∀ β : MultiIndex N,
          MemLp (fun y ↦ (isotropicEigenpoly N m β y : ℂ)) 2 (weightedMeasure N m a),
        Dense (Submodule.span ℂ
          (Set.range fun β : MultiIndex N ↦
            (hmem β).toLp (fun y ↦ (isotropicEigenpoly N m β y : ℂ))) :
          Set (Lp ℂ 2 (weightedMeasure N m a)))

/-- Discrete spectrum of the direct operator `linearizedOpPMap N m a`. -/
@[megatheorem_corollary]
theorem galaktionov_weightedPolyharmonic_direct_spectrum_eq
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      (linearizedOpPMap N m a).spectrum =
        Set.range (fun β : MultiIndex N ↦ (polyharmonicEigenvalue m β : ℂ)) := by
  obtain ⟨a₀, ha₀, hdir⟩ := galaktionov_weightedPolyharmonic_direct_spectral hN hm
  exact ⟨a₀, ha₀, fun a ha hle ↦ (hdir a ha hle).2.1⟩

/-- **Galaktionov Adjoint Weighted Polyharmonic Spectral Pillar (2001).**
For $N, m \ge 1$, there exists $a_0 > 0$ such that for all $0 < a \le a_0$ with dual weight
$\rho^*(y) = \exp(a \|y\|^{2m/(2m-1)})$: (1) $\mathcal{L}_m^* : H^{2m}_{\rho^*} \to L^2_{\rho^*}$
is bounded; (2) $\sigma(\mathcal{L}_m^*) = \{1 - |\beta|/(2m) : \beta \in \mathbb{N}^N\}$; and
(3) $\{\psi_\beta^*\}$ lies in and spans a dense subspace of $L^2_{\rho^*}(\mathbb{R}^N)$.

Reference: V. A. Galaktionov, *R. Soc. Lond. Proc. Ser. A Math. Phys. Eng. Sci.* 457 (2001),
no. 2011, 1623–1643. -/
megatheorem galaktionov_weightedPolyharmonic_adjoint_spectral
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ u : WeightedSobolevH N (2 * m) (dualWeightedMeasure N m a),
          ∃ hmem : MemLp (formalAdjointOpExpr N m u) 2 (dualWeightedMeasure N m a),
            ‖hmem.toLp (formalAdjointOpExpr N m u)‖ ≤ C * ‖u‖) ∧
      (formalAdjointOpPMap N m a).spectrum =
        Set.range (fun β : MultiIndex N ↦ (polyharmonicEigenvalue m β : ℂ)) ∧
      ∃ hmem : ∀ β : MultiIndex N,
          MemLp (fun y ↦ (dualIsoEigenfunc N m β y : ℂ)) 2 (dualWeightedMeasure N m a),
        Dense (Submodule.span ℂ
          (Set.range fun β : MultiIndex N ↦
            (hmem β).toLp (fun y ↦ (dualIsoEigenfunc N m β y : ℂ))) :
          Set (Lp ℂ 2 (dualWeightedMeasure N m a)))

/-- Discrete spectrum of the formal adjoint operator `formalAdjointOpPMap N m a`. -/
@[megatheorem_corollary]
theorem galaktionov_weightedPolyharmonic_adjoint_spectrum_eq
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      (formalAdjointOpPMap N m a).spectrum =
        Set.range (fun β : MultiIndex N ↦ (polyharmonicEigenvalue m β : ℂ)) := by
  obtain ⟨a₀, ha₀, hadj⟩ := galaktionov_weightedPolyharmonic_adjoint_spectral hN hm
  exact ⟨a₀, ha₀, fun a ha hle ↦ (hadj a ha hle).2.1⟩

/-- **Èĭdel'man–Fedorjuk Stretched-Exponential Decay Theorem (1969, 1977).**
For $N, m \ge 1$, `fundamentalProfileIso N m` and all partial derivatives $D^\alpha F$ satisfy
stretched-exponential bounds $|D^\alpha F(y)| \le D_\alpha \exp(-d \|y\|^{2m/(2m-1)})$.

References: S. D. Èĭdel'man, *Parabolic systems*, North-Holland, 1969; M. V. Fedorjuk,
*Uspehi Mat. Nauk* 32 (1977), no. 6(198), 67–115. -/
theorem fundamentalProfileIso_stretchedExp_decay
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
      (∀ y : EuclideanSpace ℝ (Fin N),
        |fundamentalProfileIso N m y| ≤ D * Real.exp (-d * ‖y‖ ^ rescaledDecayExponent m)) ∧
      (∀ α : MultiIndex N, ∃ Dα : ℝ, 0 < Dα ∧ ∀ y : EuclideanSpace ℝ (Fin N),
        ‖coordMultiDeriv α (fundamentalProfileIso N m) y‖ ≤
          Dα * Real.exp (-d * ‖y‖ ^ rescaledDecayExponent m)) := by
  have hfun : fundamentalProfileIso N m = fun z : EuclideanSpace ℝ (Fin N) ↦
      (2 * Real.pi) ^ (-(N : ℝ)) *
        ∫ ξ : EuclideanSpace ℝ (Fin N), Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, z⟫_ℝ) :=
    funext (fundamentalProfileIso_def N m)
  rw [hfun, rescaledDecayExponent_def]
  exact PaperLib.PolyharmonicWeighted.stretchedExp_decay_polyharmonicKernel hN hm

/-- Joint direct and adjoint Galaktionov spectral theorem at a common threshold
$a_0 = \min(a_1, a_2) > 0$ with Èĭdel'man–Fedorjuk kernel decay bounds. -/
@[megatheorem_corollary]
theorem galaktionov_weightedPolyharmonic_joint_spectral
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ((∃ C : ℝ, 0 ≤ C ∧
          ∀ u : WeightedSobolevH N (2 * m) (weightedMeasure N m a),
            ∃ hmem : MemLp (linearizedOpExpr N m u) 2 (weightedMeasure N m a),
              ‖hmem.toLp (linearizedOpExpr N m u)‖ ≤ C * ‖u‖) ∧
        (linearizedOpPMap N m a).spectrum =
          Set.range (fun β : MultiIndex N ↦ (polyharmonicEigenvalue m β : ℂ)) ∧
        (∃ hmem : ∀ β : MultiIndex N,
            MemLp (fun y ↦ (isotropicEigenpoly N m β y : ℂ)) 2 (weightedMeasure N m a),
          Dense (Submodule.span ℂ
            (Set.range fun β : MultiIndex N ↦
              (hmem β).toLp (fun y ↦ (isotropicEigenpoly N m β y : ℂ))) :
            Set (Lp ℂ 2 (weightedMeasure N m a))))) ∧
      ((∃ C : ℝ, 0 ≤ C ∧
          ∀ u : WeightedSobolevH N (2 * m) (dualWeightedMeasure N m a),
            ∃ hmem : MemLp (formalAdjointOpExpr N m u) 2 (dualWeightedMeasure N m a),
              ‖hmem.toLp (formalAdjointOpExpr N m u)‖ ≤ C * ‖u‖) ∧
        (formalAdjointOpPMap N m a).spectrum =
          Set.range (fun β : MultiIndex N ↦ (polyharmonicEigenvalue m β : ℂ)) ∧
        (∃ hmem : ∀ β : MultiIndex N,
            MemLp (fun y ↦ (dualIsoEigenfunc N m β y : ℂ)) 2 (dualWeightedMeasure N m a),
          Dense (Submodule.span ℂ
            (Set.range fun β : MultiIndex N ↦
              (hmem β).toLp (fun y ↦ (dualIsoEigenfunc N m β y : ℂ))) :
            Set (Lp ℂ 2 (dualWeightedMeasure N m a)))) ∧
        (∃ D d : ℝ, 0 < D ∧ 0 < d ∧
          (∀ y : EuclideanSpace ℝ (Fin N),
            |fundamentalProfileIso N m y| ≤ D * Real.exp (-d * ‖y‖ ^ rescaledDecayExponent m)) ∧
          (∀ α : MultiIndex N, ∃ Dα : ℝ, 0 < Dα ∧ ∀ y : EuclideanSpace ℝ (Fin N),
            ‖coordMultiDeriv α (fundamentalProfileIso N m) y‖ ≤
              Dα * Real.exp (-d * ‖y‖ ^ rescaledDecayExponent m)))) := by
  obtain ⟨a₁, ha₁, hdir⟩ := galaktionov_weightedPolyharmonic_direct_spectral hN hm
  obtain ⟨a₂, ha₂, hadj⟩ := galaktionov_weightedPolyharmonic_adjoint_spectral hN hm
  have hdec := fundamentalProfileIso_stretchedExp_decay hN hm
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun a ha hle ↦ ?_⟩
  have hadja := hadj a ha (hle.trans (min_le_right a₁ a₂))
  exact ⟨hdir a ha (hle.trans (min_le_left a₁ a₂)),
    ⟨hadja.1, hadja.2.1, hadja.2.2, hdec⟩⟩

end GalaktionovPillars

end PaperLib.PolyharmonicWeighted

end
