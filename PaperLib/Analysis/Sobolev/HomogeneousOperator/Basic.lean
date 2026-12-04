/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import PaperLib.Analysis.Sobolev.FourierPlancherel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Derivative Operators `Λ^k = (-Δ)^{k/2}` on `L²(E)`

Defines the complex and real-valued homogeneous derivative operators `homDerivOp` and
`homDerivOpReal` of integer order `k : ℕ` on `L²(E)` via the Fourier multiplier `(2π ‖ξ‖)^k`,
together with linearity, integration-by-parts pairing `⟪Λ^{k+m} f, Λ^{k-m} g⟫ = ⟪Λ^k f, Λ^k g⟫`,
and the Fourier-side directional derivative identity for `C¹` functions.

## Main declarations

* `MeasureTheory.Lp.MemHomSobolev.of_le_nat`: downward monotonicity of integer `\dot{H}^k`.
* `MeasureTheory.Lp.homDerivOp`, `MeasureTheory.Lp.homDerivOpReal`: homogeneous derivative
  operators `Λ^k` on `L²(E, F)` and `L²(E, ℝ)`.
* `MeasureTheory.Lp.fourier_homDerivOp_ae`, `MeasureTheory.Lp.fourier_ofReal_homDerivOpReal_ae`:
  Fourier-side characterizations.
* `MeasureTheory.Lp.inner_homDerivOp_eq`, `MeasureTheory.Lp.inner_homDerivOpReal_eq`:
  self-adjointness and integration-by-parts pairing.
* `MeasureTheory.Lp.fourier_ofReal_dirDeriv_contDiff_ae`: Fourier transform of a classical
  directional derivative `∂_v u` for `u ∈ C¹(E, ℝ)`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TemperedDistribution TopologicalSpace
  Topology
open scoped BesselPotentialSpace ContDiff ENNReal Gradient InnerProductSpace Laplacian LineDeriv
  NNReal Real RealInnerProductSpace SchwartzMap

namespace MeasureTheory.Lp

section HomDerivOp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma memHomSobolev_of_le_real {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev t f) : MemHomSobolev s f := by
  rw [memHomSobolev_iff] at hf ⊢
  have hdom : ∀ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * Real.pi * ‖ξ‖) ^ (2 * t) := by
    intro ξ
    have hnn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
    rcases le_or_gt (2 * Real.pi * ‖ξ‖) 1 with hle | hgt
    · exact (Real.rpow_le_one hnn hle (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hnn _))
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hint : Integrable (fun ξ : E ↦
      (1 + (2 * Real.pi * ‖ξ‖) ^ (2 * t)) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2)
      (volume : Measure E) := by
    have hsum := ((Lp.memLp (𝓕 f)).norm.integrable_sq).add hf
    refine hsum.congr (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2)
      (volume : Measure E) :=
    ((continuous_const.mul continuous_norm).rpow_const
      fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 f)).norm.pow 2)
  refine hint.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hdom ξ) (sq_nonneg _)

/-- Downward monotonicity of integer homogeneous Sobolev membership: if `m ≤ k` and `f ∈ \dot{H}^k`,
then `f ∈ \dot{H}^m`. -/
theorem MemHomSobolev.of_le_nat {m k : ℕ} (hmk : m ≤ k) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) : MemHomSobolev (m : ℝ) f :=
  memHomSobolev_of_le_real (Nat.cast_nonneg m) (Nat.cast_le.mpr hmk) hf

/-- The homogeneous derivative operator `Λ^k = (-Δ)^{k/2}` on `L²(E, F)` for `k : ℕ`, defined on
`f ∈ \dot{H}^k(E, F)` by `𝓕⁻¹ ((2π ‖ξ‖)^k • 𝓕 f)`. -/
@[expose]
def homDerivOp (k : ℕ) {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev (k : ℝ) f) :
    Lp F 2 (volume : Measure E) :=
  𝓕⁻ (((memHomSobolev_def (k : ℝ) f).1 hf).toLp _)

/-- Definitional unfolding of `MeasureTheory.Lp.homDerivOp`. -/
theorem homDerivOp_def (k : ℕ) {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev (k : ℝ) f) :
    homDerivOp k hf = 𝓕⁻ (((memHomSobolev_def (k : ℝ) f).1 hf).toLp _) := rfl

/-- Fourier-side characterization of `Λ^k f`:
`(𝓕 (Λ^k f)) ξ = (2π ‖ξ‖)^k • (𝓕 f) ξ` almost everywhere. -/
theorem fourier_homDerivOp_ae (k : ℕ) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) :
    (⇑(𝓕 (homDerivOp k hf) : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume]
      fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ k : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have heq : (𝓕 (homDerivOp k hf) : Lp F 2 (volume : Measure E)) =
      ((memHomSobolev_def (k : ℝ) f).1 hf).toLp _ := by
    rw [homDerivOp_def]
    exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
  rw [heq]
  filter_upwards [((memHomSobolev_def (k : ℝ) f).1 hf).coeFn_toLp] with ξ hξ
  simpa only [Real.rpow_natCast] using hξ

/-- At order `k = 0`, `Λ^0 f = f`. -/
@[simp]
theorem homDerivOp_zero {f : Lp F 2 (volume : Measure E)} (hf : MemHomSobolev ((0 : ℕ) : ℝ) f) :
    homDerivOp 0 hf = f := by
  apply (Lp.fourierTransformₗᵢ E F).injective
  change (𝓕 (homDerivOp 0 hf) : Lp F 2 (volume : Measure E)) = 𝓕 f
  apply Lp.ext
  filter_upwards [fourier_homDerivOp_ae 0 hf] with ξ hξ
  simpa using hξ

/-- The `L²` norm of `Λ^k f` equals the homogeneous Sobolev norm `homSobolevNorm k f`. -/
theorem norm_homDerivOp_eq (k : ℕ) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) :
    ‖homDerivOp k hf‖ = homSobolevNorm (k : ℝ) f := by
  rw [homDerivOp_def, ← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq,
    Lp.norm_toLp, homSobolevNorm_def]

/-- `homDerivOp k` respects addition. -/
theorem homDerivOp_add (k : ℕ) {f g : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) (hg : MemHomSobolev (k : ℝ) g) :
    homDerivOp k (hf.add hg) = homDerivOp k hf + homDerivOp k hg := by
  apply (Lp.fourierTransformₗᵢ E F).injective
  change (𝓕 (homDerivOp k (hf.add hg)) : Lp F 2 (volume : Measure E)) =
    𝓕 (homDerivOp k hf + homDerivOp k hg)
  apply Lp.ext
  have hF : (𝓕 (homDerivOp k hf + homDerivOp k hg) : Lp F 2 (volume : Measure E)) =
      𝓕 (homDerivOp k hf) + 𝓕 (homDerivOp k hg) := map_add _ _ _
  filter_upwards [fourier_homDerivOp_ae k (hf.add hg),
    fourier_homDerivOp_ae k hf, fourier_homDerivOp_ae k hg,
    Lp.coeFn_add (𝓕 (homDerivOp k hf)) (𝓕 (homDerivOp k hg)),
    Lp.coeFn_add (𝓕 f) (𝓕 g)] with ξ h1 h2 h3 h4 h5
  rw [h1, hF, h4, Pi.add_apply, h2, h3]
  have hFg : (𝓕 (f + g) : Lp F 2 (volume : Measure E)) = 𝓕 f + 𝓕 g := map_add _ _ _
  rw [hFg, h5, Pi.add_apply, smul_add]

/-- `homDerivOp k` respects negation. -/
theorem homDerivOp_neg (k : ℕ) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) :
    homDerivOp k hf.neg = -homDerivOp k hf := by
  apply (Lp.fourierTransformₗᵢ E F).injective
  change (𝓕 (homDerivOp k hf.neg) : Lp F 2 (volume : Measure E)) = 𝓕 (-homDerivOp k hf)
  apply Lp.ext
  have hF : (𝓕 (-homDerivOp k hf) : Lp F 2 (volume : Measure E)) = -𝓕 (homDerivOp k hf) :=
    map_neg _ _
  have hFf : (𝓕 (-f) : Lp F 2 (volume : Measure E)) = -𝓕 f := map_neg _ _
  filter_upwards [fourier_homDerivOp_ae k hf.neg, fourier_homDerivOp_ae k hf,
    Lp.coeFn_neg (𝓕 (homDerivOp k hf)), Lp.coeFn_neg (𝓕 f)] with ξ h1 h2 h3 h4
  rw [h1, hF, h3, Pi.neg_apply, h2, hFf, h4, Pi.neg_apply, smul_neg]

/-- `homDerivOp k` respects subtraction. -/
theorem homDerivOp_sub (k : ℕ) {f g : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) (hg : MemHomSobolev (k : ℝ) g) :
    homDerivOp k (hf.sub hg) = homDerivOp k hf - homDerivOp k hg := by
  apply (Lp.fourierTransformₗᵢ E F).injective
  change (𝓕 (homDerivOp k (hf.sub hg)) : Lp F 2 (volume : Measure E)) =
    𝓕 (homDerivOp k hf - homDerivOp k hg)
  apply Lp.ext
  have hF : (𝓕 (homDerivOp k hf - homDerivOp k hg) : Lp F 2 (volume : Measure E)) =
      𝓕 (homDerivOp k hf) - 𝓕 (homDerivOp k hg) := map_sub _ _ _
  have hFf : (𝓕 (f - g) : Lp F 2 (volume : Measure E)) = 𝓕 f - 𝓕 g := map_sub _ _ _
  filter_upwards [fourier_homDerivOp_ae k (hf.sub hg),
    fourier_homDerivOp_ae k hf, fourier_homDerivOp_ae k hg,
    Lp.coeFn_sub (𝓕 (homDerivOp k hf)) (𝓕 (homDerivOp k hg)),
    Lp.coeFn_sub (𝓕 f) (𝓕 g)] with ξ h1 h2 h3 h4 h5
  rw [h1, hF, h4, Pi.sub_apply, h2, h3, hFf, h5, Pi.sub_apply, smul_sub]

/-- `homDerivOp k` respects complex scalar multiplication. -/
theorem homDerivOp_smul (k : ℕ) (c : ℂ) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) f) :
    homDerivOp k (hf.smul c) = c • homDerivOp k hf := by
  apply (Lp.fourierTransformₗᵢ E F).injective
  change (𝓕 (homDerivOp k (hf.smul c)) : Lp F 2 (volume : Measure E)) = 𝓕 (c • homDerivOp k hf)
  apply Lp.ext
  have hF : (𝓕 (c • homDerivOp k hf) : Lp F 2 (volume : Measure E)) = c • 𝓕 (homDerivOp k hf) :=
    (Lp.fourierTransformₗᵢ E F).map_smul c _
  have hFf : (𝓕 (c • f) : Lp F 2 (volume : Measure E)) = c • 𝓕 f :=
    (Lp.fourierTransformₗᵢ E F).map_smul c _
  filter_upwards [fourier_homDerivOp_ae k (hf.smul c), fourier_homDerivOp_ae k hf,
    Lp.coeFn_smul c (𝓕 (homDerivOp k hf)), Lp.coeFn_smul c (𝓕 f)] with ξ h1 h2 h3 h4
  rw [h1, hF, h3, Pi.smul_apply, h2, hFf, h4, Pi.smul_apply, smul_comm]

/-- Successor energy identity:
`‖Λ^{k+1} f‖² = ∫ ξ, (2π ‖ξ‖)² ‖(𝓕 (Λ^k f)) ξ‖²`. -/
theorem norm_homDerivOp_succ_sq_eq_integral (k : ℕ) {f : Lp F 2 (volume : Measure E)}
    (hf1 : MemHomSobolev ((k + 1 : ℕ) : ℝ) f) (hf0 : MemHomSobolev (k : ℝ) f) :
    ‖homDerivOp (k + 1) hf1‖ ^ 2 =
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ 2 *
        ‖(𝓕 (homDerivOp k hf0) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [norm_homDerivOp_eq, homSobolevNorm_sq_eq_integral hf1]
  refine integral_congr_ae ?_
  filter_upwards [fourier_homDerivOp_ae k hf0] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
  rw [show (2 : ℝ) * ((k + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  ring

/-- Integration-by-parts / self-adjointness identity for `homDerivOp`: for `m ≤ k`,
`inner ℂ (Λ^{k+m} f) (Λ^{k-m} g) = inner ℂ (Λ^k f) (Λ^k g)`. -/
theorem inner_homDerivOp_eq {k m : ℕ} (hm : m ≤ k) {f g : Lp F 2 (volume : Measure E)}
    (hf1 : MemHomSobolev ((k + m : ℕ) : ℝ) f) (hg1 : MemHomSobolev ((k - m : ℕ) : ℝ) g)
    (hf0 : MemHomSobolev (k : ℝ) f) (hg0 : MemHomSobolev (k : ℝ) g) :
    inner ℂ (homDerivOp (k + m) hf1) (homDerivOp (k - m) hg1) =
      inner ℂ (homDerivOp k hf0) (homDerivOp k hg0) := by
  rw [← Lp.inner_fourier_eq (homDerivOp (k + m) hf1),
    ← Lp.inner_fourier_eq (homDerivOp k hf0), L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_homDerivOp_ae (k + m) hf1, fourier_homDerivOp_ae (k - m) hg1,
    fourier_homDerivOp_ae k hf0, fourier_homDerivOp_ae k hg0] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, ← mul_assoc]
  congr 1
  norm_cast
  rw [← pow_add, ← pow_add, show k + m + (k - m) = k + k by omega]

/-- Proof-irrelevance congruence for `homDerivOp`. -/
theorem homDerivOp_congr (k : ℕ) {f g : Lp F 2 (volume : Measure E)}
    (h : f = g) (hf : MemHomSobolev (k : ℝ) f) (hg : MemHomSobolev (k : ℝ) g) :
    homDerivOp k hf = homDerivOp k hg := by
  subst h; rfl

end HomDerivOp

section HomDerivOpReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def conjNegLp : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) where
  toFun g := Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
    (Lp.compMeasurePreserving (fun x : E ↦ -x) (Measure.measurePreserving_neg (volume : Measure E))
      g)
  map_add' x y := by simp [map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have hsm : Lp.compMeasurePreserving (fun y : E ↦ -y)
        (Measure.measurePreserving_neg (volume : Measure E)) (c • x) =
        c • Lp.compMeasurePreserving (fun y : E ↦ -y)
          (Measure.measurePreserving_neg (volume : Measure E)) x := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (c • x)
          (Measure.measurePreserving_neg (volume : Measure E)),
        Lp.coeFn_smul c (Lp.compMeasurePreserving (fun y : E ↦ -y)
          (Measure.measurePreserving_neg (volume : Measure E)) x),
        (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c x),
        Lp.coeFn_compMeasurePreserving x
          (Measure.measurePreserving_neg (volume : Measure E))] with ξ h1 h2 h3 h4
      simp only [Function.comp_apply] at h1 h3 h4
      rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]
    rw [hsm]
    exact ContinuousLinearMap.map_smul
      (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume) c _
  cont :=
    (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous.comp
      (Lp.isometry_compMeasurePreserving
        (Measure.measurePreserving_neg (volume : Measure E))).continuous

private lemma coeFn_conjNegLp (g : Lp ℂ 2 (volume : Measure E)) :
    (conjNegLp g : E → ℂ) =ᵐ[volume] fun ξ ↦ star ((g : E → ℂ) (-ξ)) := by
  change (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
      (Lp.compMeasurePreserving (fun x : E ↦ -x)
        (Measure.measurePreserving_neg (volume : Measure E)) g) : E → ℂ) =ᵐ[volume] _
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL
      (Lp.compMeasurePreserving (fun x : E ↦ -x)
        (Measure.measurePreserving_neg (volume : Measure E)) g),
    Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg (volume : Measure E))]
    with ξ h1 h2
  rw [h1, h2]
  rfl

private lemma fourierInv_conjNegLp (g : Lp ℂ 2 (volume : Measure E)) :
    (𝓕⁻ (conjNegLp g) : Lp ℂ 2 (volume : Measure E)) =
      Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume (𝓕⁻ g) := by
  let L : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ ∘L conjNegLp
  let R : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume ∘L
      (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top
  refine congrFun (hd.equalizer L.continuous R.continuous (funext fun ψ ↦ ?_)) g
  change (𝓕⁻ (conjNegLp (ψ.toLp 2 volume)) : Lp ℂ 2 volume) =
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume (𝓕⁻ (ψ.toLp 2 volume))
  let ψbar : 𝓢(E, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toContinuousLinearEquiv
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap ψ)
  have hconj_eq : conjNegLp (ψ.toLp 2 volume) = ψbar.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_conjNegLp (ψ.toLp 2 volume), ψbar.coeFn_toLp 2 volume,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (ψ.coeFn_toLp 2 volume)] with ξ h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
    rfl
  rw [hconj_eq, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq]
  apply Lp.ext
  filter_upwards [(𝓕⁻ ψbar).coeFn_toLp 2 volume,
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL ((𝓕⁻ ψ).toLp 2 volume),
    (𝓕⁻ ψ).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq]
  have hcov : ∫ ξ : E, 𝐞 ⟪ξ, x⟫ • ψbar ξ = ∫ η : E, 𝐞 (-⟪η, x⟫) • star (ψ η) := by
    have hsub := integral_neg_eq_self (μ := (volume : Measure E))
      (fun η : E ↦ 𝐞 (-⟪η, x⟫) • star (ψ η))
    refine (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)).trans hsub
    change 𝐞 ⟪ξ, x⟫ • Complex.conjCLE (ψ (-ξ)) = 𝐞 (-⟪-ξ, x⟫) • star (ψ (-ξ))
    rw [inner_neg_left, neg_neg]
    rfl
  rw [hcov, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj, Complex.star_def]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma conjNegLp_fourier_ofReal (f : Lp ℝ 2 (volume : Measure E)) :
    conjNegLp (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) =
      𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f) := by
  let L : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    conjNegLp ∘L
      (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ ∘L
      Complex.ofRealCLM.compLpL 2 volume
  let R : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ ∘L
      Complex.ofRealCLM.compLpL 2 volume
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top
  refine congrFun (hd.equalizer L.continuous R.continuous (funext fun φ ↦ ?_)) f
  change conjNegLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume (φ.toLp 2 volume))) =
    𝓕 (Complex.ofRealCLM.compLpL 2 volume (φ.toLp 2 volume))
  have hof : Complex.ofRealCLM.compLpL 2 volume (φ.toLp 2 volume) =
      (SchwartzMap.postcompCLM Complex.ofRealCLM φ).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      (SchwartzMap.postcompCLM Complex.ofRealCLM φ).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [hof, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [coeFn_conjNegLp ((𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM φ)).toLp 2 volume),
    (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM φ)).coeFn_toLp 2 volume,
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM φ)).coeFn_toLp 2 volume)]
    with ξ h1 h2 h3
  rw [h1, h2]
  have h3' : ((𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM φ)).toLp 2 volume : E → ℂ) (-ξ) =
      (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM φ)) (-ξ) := h3
  rw [h3', SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  change Complex.exp _ * (starRingEnd ℂ) (φ x : ℂ) = Complex.exp _ * (φ x : ℂ)
  rw [Complex.conj_ofReal]
  congr 2
  simp only [inner_neg_right, neg_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Real-valued homogeneous derivative operator `Λ^k = (-Δ)^{k/2}` on `L²(E, ℝ)`, defined for
`f : Lp ℝ 2 volume` with `MemHomSobolev k (Complex.ofRealCLM.compLpL 2 volume f)` as the real
part of `homDerivOp k hf`. -/
@[expose]
def homDerivOpReal (k : ℕ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    Lp ℝ 2 (volume : Measure E) :=
  Complex.reCLM.compLpL 2 (volume : Measure E) (homDerivOp k hf)

/-- Definitional unfolding of `MeasureTheory.Lp.homDerivOpReal`. -/
theorem homDerivOpReal_def (k : ℕ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    homDerivOpReal k hf = Complex.reCLM.compLpL 2 (volume : Measure E) (homDerivOp k hf) := rfl

/-- Embedding `homDerivOpReal k hf` back into `L²(E, ℂ)` recovers `homDerivOp k hf`, because the
symbol `(2π ‖ξ‖)^k` is real and even. -/
theorem ofReal_homDerivOpReal (k : ℕ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure E) (homDerivOpReal k hf) =
      homDerivOp k hf := by
  set g : Lp ℂ 2 (volume : Measure E) := 𝓕 (homDerivOp k hf)
  have hg_sym : conjNegLp g = g := by
    apply Lp.ext
    have hconj_f := conjNegLp_fourier_ofReal f
    filter_upwards [coeFn_conjNegLp g,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (fourier_homDerivOp_ae k hf),
      fourier_homDerivOp_ae k hf,
      coeFn_conjNegLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume f)),
      show (conjNegLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume f)) : E → ℂ) =ᵐ[volume]
          ((𝓕 (Complex.ofRealCLM.compLpL 2 volume f) : Lp ℂ 2 volume) : E → ℂ) from by
        rw [hconj_f]]
      with ξ h1 h2 h3 h4 h5
    rw [h1]
    have h2' : (g : E → ℂ) (-ξ) =
        (((2 * Real.pi * ‖-ξ‖) ^ k : ℝ) : ℂ) •
          (𝓕 (Complex.ofRealCLM.compLpL 2 volume f) : Lp ℂ 2 volume) (-ξ) := h2
    rw [h2', h3]
    have h4' : (𝓕 (Complex.ofRealCLM.compLpL 2 volume f) : Lp ℂ 2 volume) (-ξ) =
        star ((𝓕 (Complex.ofRealCLM.compLpL 2 volume f) : Lp ℂ 2 volume) ξ) := by
      have := h4.symm.trans h5
      simpa [star_star] using congrArg star this
    rw [h4']; simp [mul_comm]
  have hinv : Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume (homDerivOp k hf) =
      homDerivOp k hf := by
    have h_eq : (𝓕⁻ g : Lp ℂ 2 volume) = homDerivOp k hf :=
      (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply (homDerivOp k hf)
    rw [← h_eq, ← fourierInv_conjNegLp g, hg_sym]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (homDerivOpReal k hf),
    Complex.reCLM.coeFn_compLpL (homDerivOp k hf),
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (homDerivOp k hf),
    show (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume (homDerivOp k hf) : E → ℂ) =ᵐ[
        volume]
        (homDerivOp k hf : E → ℂ) from by rw [hinv]] with x h1 h2 h3 h4
  rw [h1, homDerivOpReal_def, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply]
  have hconj_x : star ((homDerivOp k hf : E → ℂ) x) = (homDerivOp k hf : E → ℂ) x := by
    simpa [ContinuousLinearEquiv.coe_coe] using h3.symm.trans h4
  have him : ((homDerivOp k hf : E → ℂ) x).im = 0 := by
    simpa [Complex.conj_eq_iff_im] using hconj_x
  exact Complex.ext rfl him.symm

/-- Fourier-side characterization of `homDerivOpReal`:
`(𝓕 (ofReal (homDerivOpReal k hf))) ξ = (2π ‖ξ‖)^k • (𝓕 (ofReal f)) ξ` a.e. -/
theorem fourier_ofReal_homDerivOpReal_ae (k : ℕ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (homDerivOpReal k hf)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ k : ℝ) : ℂ) •
        (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f) : Lp ℂ 2 (volume : Measure E))
          ξ := by
  rw [ofReal_homDerivOpReal]
  exact fourier_homDerivOp_ae k hf

/-- Isometric norm identity for `homDerivOpReal`:
`‖homDerivOpReal k hf‖ = homSobolevNorm k (Complex.ofRealCLM.compLpL 2 volume f)`. -/
theorem norm_homDerivOpReal_eq (k : ℕ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    ‖homDerivOpReal k hf‖ =
      homSobolevNorm (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f) := by
  have hof : ‖Complex.ofRealCLM.compLpL 2 (volume : Measure E) (homDerivOpReal k hf)‖ =
      ‖homDerivOpReal k hf‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (homDerivOpReal k hf)] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  rw [← hof, ofReal_homDerivOpReal, norm_homDerivOp_eq]

/-- At order `k = 0`, `homDerivOpReal 0 hf = f`. -/
@[simp]
theorem homDerivOpReal_zero {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev ((0 : ℕ) : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    homDerivOpReal 0 hf = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (homDerivOp 0 hf),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure E)) f] with x hx1 hx2
  rw [homDerivOpReal_def, hx1, homDerivOp_zero, hx2, Complex.reCLM_apply,
    Complex.ofRealCLM_apply, Complex.ofReal_re]

private lemma ofReal_compLpL_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure E) (c • f) =
      (c : ℂ) • Complex.ofRealCLM.compLpL 2 (volume : Measure E) f := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul (c : ℂ) (Complex.ofRealCLM.compLpL 2 volume f),
    Complex.ofRealCLM.coeFn_compLpL f] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

/-- `homDerivOpReal k` respects addition. -/
theorem homDerivOpReal_add (k : ℕ) {f g : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f))
    (hg : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) g)) :
    homDerivOpReal k (by rw [map_add]; exact hf.add hg :
        MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (f + g))) =
      homDerivOpReal k hf + homDerivOpReal k hg := by
  have hlin : homDerivOp k (by rw [map_add]; exact hf.add hg :
      MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (f + g))) =
      homDerivOp k hf + homDerivOp k hg :=
    (homDerivOp_congr k (map_add _ f g) _ (hf.add hg)).trans (homDerivOp_add k hf hg)
  rw [homDerivOpReal_def, hlin, map_add]; rfl

/-- `homDerivOpReal k` respects negation. -/
theorem homDerivOpReal_neg (k : ℕ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    homDerivOpReal k (by rw [map_neg]; exact hf.neg :
        MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (-f))) =
      -homDerivOpReal k hf := by
  have hlin : homDerivOp k (by rw [map_neg]; exact hf.neg :
      MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (-f))) =
      -homDerivOp k hf :=
    (homDerivOp_congr k (map_neg _ f) _ hf.neg).trans (homDerivOp_neg k hf)
  rw [homDerivOpReal_def, hlin, map_neg]; rfl

/-- `homDerivOpReal k` respects subtraction. -/
theorem homDerivOpReal_sub (k : ℕ) {f g : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f))
    (hg : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) g)) :
    homDerivOpReal k (by rw [map_sub]; exact hf.sub hg :
        MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (f - g))) =
      homDerivOpReal k hf - homDerivOpReal k hg := by
  have hlin : homDerivOp k (by rw [map_sub]; exact hf.sub hg :
      MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (f - g))) =
      homDerivOp k hf - homDerivOp k hg :=
    (homDerivOp_congr k (map_sub _ f g) _ (hf.sub hg)).trans (homDerivOp_sub k hf hg)
  rw [homDerivOpReal_def, hlin, map_sub]; rfl

/-- `homDerivOpReal k` respects real scalar multiplication. -/
theorem homDerivOpReal_smul (k : ℕ) (c : ℝ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) :
    homDerivOpReal k (by rw [ofReal_compLpL_smul]; exact hf.smul (c : ℂ) :
        MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (c • f))) =
      c • homDerivOpReal k hf := by
  have hlin : homDerivOp k (by rw [ofReal_compLpL_smul]; exact hf.smul (c : ℂ) :
      MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (c • f))) =
      (c : ℂ) • homDerivOp k hf :=
    (homDerivOp_congr k (ofReal_compLpL_smul c f) _ (hf.smul (c : ℂ))).trans
      (homDerivOp_smul k (c : ℂ) hf)
  rw [homDerivOpReal_def, hlin]
  change (Complex.reCLM.restrictScalars ℝ).compLpL 2 volume (c • homDerivOp k hf) = _
  rw [ContinuousLinearMap.map_smul]; rfl

/-- Complexification preserves the `L²(E)` inner product on real `L²` functions. -/
theorem inner_ofReal_compLpL (u v : Lp ℝ 2 (volume : Measure E)) :
    inner ℂ (Complex.ofRealCLM.compLpL 2 (volume : Measure E) u)
        (Complex.ofRealCLM.compLpL 2 (volume : Measure E) v) = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u, Complex.ofRealCLM.coeFn_compLpL v]
    with x hx1 hx2
  rw [hx1, hx2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, ← Complex.ofReal_mul]

/-- Real integration-by-parts / self-adjointness identity for `homDerivOpReal`: for `m ≤ k`,
`⟪Λ^{k+m} f, Λ^{k-m} g⟫_ℝ = ⟪Λ^k f, Λ^k g⟫_ℝ`. -/
theorem inner_homDerivOpReal_eq {k m : ℕ} (hm : m ≤ k) {f g : Lp ℝ 2 (volume : Measure E)}
    (hf1 : MemHomSobolev ((k + m : ℕ) : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f))
    (hg1 : MemHomSobolev ((k - m : ℕ) : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) g))
    (hf0 : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f))
    (hg0 : MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E) g)) :
    ⟪homDerivOpReal (k + m) hf1, homDerivOpReal (k - m) hg1⟫_ℝ =
      ⟪homDerivOpReal k hf0, homDerivOpReal k hg0⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← inner_ofReal_compLpL, ← inner_ofReal_compLpL,
    ofReal_homDerivOpReal, ofReal_homDerivOpReal, ofReal_homDerivOpReal, ofReal_homDerivOpReal]
  exact inner_homDerivOp_eq hm hf1 hg1 hf0 hg0

private lemma restrict_top_volume_eq :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Fourier transform of a classical directional derivative `∂_v u` for `u ∈ C¹(E, ℝ)` with
`u, fderiv ℝ u ∈ L²(E)`. -/
theorem fourier_ofReal_dirDeriv_contDiff_ae {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume) (v : E) :
    (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
      (((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hdu2).toLp (fun x ↦ fderiv ℝ u x v)))) :
        E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) *
        (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E) (hu2.toLp u)) :
          Lp ℂ 2 (volume : Measure E)) ξ := by
  have hgu2 : MemLp (∇ u) 2 volume := by
    have hgeq : ∇ u =
        (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap ∘
          fderiv ℝ u := by
      funext x
      rw [_root_.gradient]
      rfl
    rw [hgeq]
    exact ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).comp_memLp'
      hdu2
  set uLp : Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq.symm) (hu2.toLp u)
  set gLp : Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2) restrict_top_volume_eq.symm) (hgu2.toLp (∇ u))
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ uLp
      (fun x ↦ innerSL ℝ (gLp x)) := by
    have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := (⊤ : Opens E)) hu.contDiffOn
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · refine ae_restrict_of_ae ?_
      filter_upwards [hu2.coeFn_toLp] with x hx
      exact ((TauCeti.coeFn_castLpₗᵢ _ (hu2.toLp u) x).trans hx).symm
    · refine ae_restrict_of_ae ?_
      filter_upwards [hgu2.coeFn_toLp] with x hx
      rw [TauCeti.coeFn_castLpₗᵢ _ (hgu2.toLp (∇ u)) x, hx]
  let w : TauCeti.W1p (volume : Measure E) ⊤ 2 := TauCeti.W1p.mk uLp gLp hweak
  have hw_val : TauCeti.W1p.toComplexLp w = Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u) := by
    apply Lp.ext
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae w,
      Complex.ofRealCLM.coeFn_compLpL (hu2.toLp u), hu2.coeFn_toLp] with x h1 h2 h4
    rw [h1, TauCeti.W1p.value_mk, h2, TauCeti.coeFn_castLpₗᵢ _ (hu2.toLp u) x, h4]
    rfl
  have hpv2 : MemLp (fun x ↦ fderiv ℝ u x v) 2 volume :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hdu2
  have hw_dir : TauCeti.W1p.dirDerivComplexLp w v =
      Complex.ofRealCLM.compLpL 2 volume (hpv2.toLp _) := by
    apply Lp.ext
    filter_upwards [TauCeti.W1p.coeFn_dirDerivComplexLp_ae w v,
      Complex.ofRealCLM.coeFn_compLpL (hpv2.toLp _),
      hgu2.coeFn_toLp, hpv2.coeFn_toLp] with x h1 h2 h4 h5
    rw [h1, TauCeti.W1p.gradient_mk, h2, TauCeti.coeFn_castLpₗᵢ _ (hgu2.toLp (∇ u)) x, h4, h5,
      real_inner_comm, show inner ℝ (∇ u x) v = fderiv ℝ u x v from inner_gradient_left]
    rfl
  have hdist : ((𝓕 (Complex.ofRealCLM.compLpL 2 volume (hpv2.toLp _)) : Lp ℂ 2 volume) :
        𝓢'(E, ℂ)) =
      (2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E ↦ (inner ℝ ξ v : ℂ))
        ((𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u)) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    rw [← hw_dir, ← hw_val, ← Lp.fourier_toTemperedDistribution_eq,
      ← Lp.fourier_toTemperedDistribution_eq,
      ← TauCeti.W1p.lineDerivOp_toTemperedDistribution_toComplexLp w v]
    exact TemperedDistribution.fourier_lineDerivOp_eq (TauCeti.W1p.toComplexLp w : 𝓢'(E, ℂ)) v
  have htemp : (fun ξ : E ↦ (inner ℝ ξ v : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip v).hasTemperateGrowth
  have hloc : LocallyIntegrable (fun ξ : E ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) *
      (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) ξ) volume := by
    have hcont : Continuous (fun ξ : E ↦ 2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) := by fun_prop
    exact ((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_mul hcont
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hpv2.toLp _))) hloc fun φ ↦ ?_
  have heval := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hdist
  have hsmul_ap := Lp.smulLeftCLM_toTemperedDistribution_apply htemp
    (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hu2.toLp u))) φ
  rw [smul_apply, hsmul_ap] at heval
  rw [heval, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul]; ring

end HomDerivOpReal

end MeasureTheory.Lp
