/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedBessel
public import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Schwartz Embedding and Duality for Weighted Bessel Sobolev Spaces

This module extends `PaperLib.Analysis.Sobolev.WeightedBessel` with the Schwartz embedding,
general `(k, s) ↔ (-k, -s)` duality pairings, and canonical isometric dual identification for
weighted Bessel Sobolev spaces `H^k_s(E; F)`:

* `WeightedBessel.ofSchwartz`: embedding of Schwartz functions `𝓢(E, F)` into
  `WeightedSobolevSpace E F k s` for arbitrary `(k, s) : ℝ × ℝ`.
* `WeightedBessel.weightedSobolevPairing` and `WeightedBessel.weightedSobolevSesqPairing`:
  general bilinear and sesquilinear duality pairings between `H^k_s` and `H^{-k}_{-s}`, together
  with exact `L²` inner-product compatibility on Schwartz functions via Plancherel's theorem.
* `WeightedBessel.weightedSobolevDualEquiv`: canonical conjugate-linear isometric isomorphism
  `H^{-k}_{-s}(E; F) ≃ₗᵢ⋆[ℂ] StrongDual ℂ (H^k_s(E; F))`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace Laplacian ContDiff Topology

namespace WeightedBessel

/-! ### Schwartz embedding, general `(k, s) ↔ (-k, -s)` duality, and dual identification -/

section SchwartzAndDuality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
private theorem norm_two_pi_smul_sq' (ξ : E) :
    ‖(2 * π) • ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
private theorem hasTemperateGrowth_laplacianSymbol (k : ℝ) :
    (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  have hreal : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)).HasTemperateGrowth := by
    have h := Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := E) (2 * π) (k / 2)
    have heq : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)) =
        fun ξ : E ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (k / 2) := by
      ext ξ; rw [norm_two_pi_smul_sq']
    rwa [heq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
private theorem hasTemperateGrowth_weightSymbol (s : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

private def schwartzLaplacianPower (k : ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  SchwartzMap.fourierMultiplierCLM F
    (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ))

private def schwartzWeightedLaplacian (k s : ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  (SchwartzMap.smulLeftCLM F
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))).comp
    (schwartzLaplacianPower (E := E) (F := F) k)

/-- Embed a Schwartz function `f : 𝓢(E, F)` into the weighted Sobolev space `H^k_s(E; F)`. -/
def ofSchwartz (k s : ℝ) (f : 𝓢(E, F)) : WeightedSobolevSpace E F k s where
  toDistr := (f : 𝓢'(E, F))
  toLp := (schwartzWeightedLaplacian (E := E) (F := F) k s f).toLp 2 (volume : Measure E)
  weight_laplacian_eq := by
    dsimp only [schwartzWeightedLaplacian, ContinuousLinearMap.comp_apply]
    rw [japWeightOp_def, laplacianPowerOp_def]
    change TemperedDistribution.smulLeftCLM F
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (TemperedDistribution.fourierMultiplierCLM F
          (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ))
          (SchwartzMap.toTemperedDistributionCLM E F volume f)) = _
    rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (hasTemperateGrowth_laplacianSymbol k) f]
    change TemperedDistribution.smulLeftCLM F
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (SchwartzMap.toTemperedDistributionCLM E F volume
          (schwartzLaplacianPower (E := E) (F := F) k f)) = _
    rw [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq
        (schwartzLaplacianPower (E := E) (F := F) k f),
      Lp.toTemperedDistribution_toLp_eq]

/-- The underlying tempered distribution of `ofSchwartz k s f` is `f`. -/
@[simp]
theorem toDistr_ofSchwartz (k s : ℝ) (f : 𝓢(E, F)) :
    (ofSchwartz k s f).toDistr = (f : 𝓢'(E, F)) := by rfl

/-- The `L²` representative of `ofSchwartz k s f`. -/
@[simp]
theorem toLp_ofSchwartz (k s : ℝ) (f : 𝓢(E, F)) :
    (ofSchwartz k s f).toLp =
      (SchwartzMap.smulLeftCLM F
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (SchwartzMap.fourierMultiplierCLM F
          (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) f)).toLp
        2 (volume : Measure E) := by rfl

/-- Definitional characterization of `ofSchwartz` via `WeightedSobolevSpace.ofLp`. -/
theorem ofSchwartz_def (k s : ℝ) (f : 𝓢(E, F)) :
    ofSchwartz k s f =
      WeightedSobolevSpace.ofLp k s
        ((SchwartzMap.smulLeftCLM F
          (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (SchwartzMap.fourierMultiplierCLM F
            (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) f)).toLp
          2 (volume : Measure E)) :=
  WeightedSobolevSpace.injective_toLp E F k s (by simp)

/-- `ofSchwartz` maps zero to zero. -/
@[simp]
theorem ofSchwartz_zero (k s : ℝ) : ofSchwartz (E := E) (F := F) k s 0 = 0 :=
  WeightedSobolevSpace.ext (by simp)

/-- `ofSchwartz` preserves addition. -/
@[simp]
theorem ofSchwartz_add (k s : ℝ) (f g : 𝓢(E, F)) :
    ofSchwartz k s (f + g) = ofSchwartz k s f + ofSchwartz k s g :=
  WeightedSobolevSpace.ext (by simp)

/-- `ofSchwartz` preserves subtraction. -/
@[simp]
theorem ofSchwartz_sub (k s : ℝ) (f g : 𝓢(E, F)) :
    ofSchwartz k s (f - g) = ofSchwartz k s f - ofSchwartz k s g :=
  WeightedSobolevSpace.ext (by simp)

/-- `ofSchwartz` preserves negation. -/
@[simp]
theorem ofSchwartz_neg (k s : ℝ) (f : 𝓢(E, F)) :
    ofSchwartz k s (-f) = -ofSchwartz k s f :=
  WeightedSobolevSpace.ext (by simp)

/-- `ofSchwartz` preserves complex scalar multiplication. -/
@[simp]
theorem ofSchwartz_smul (k s : ℝ) (c : ℂ) (f : 𝓢(E, F)) :
    ofSchwartz k s (c • f) = c • ofSchwartz k s f :=
  WeightedSobolevSpace.ext (by simp)

/-- Pointwise a.e. representation of `(ofSchwartz k s f).toLp`. -/
theorem toLp_ofSchwartz_ae_eq (k s : ℝ) (f : 𝓢(E, F)) :
    (ofSchwartz k s f).toLp =ᵐ[volume]
      fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (SchwartzMap.fourierMultiplierCLM F
          (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) f) x := by
  change ((schwartzWeightedLaplacian (E := E) (F := F) k s f).toLp 2 (volume : Measure E))
    =ᵐ[volume] _
  filter_upwards [SchwartzMap.coeFn_toLp (schwartzWeightedLaplacian (E := E) (F := F) k s f) 2
    (volume : Measure E)] with x hx
  rw [hx, schwartzWeightedLaplacian, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_weightSymbol s)]
  rfl

section Pairings

variable {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

/-- Canonical bilinear duality pairing between `H^k_s(E; F)` and `H^{-k}_{-s}(E; G)` induced by a
continuous bilinear map `B : F →L[ℂ] G →L[ℂ] K`:
`⟨u, v⟩ = ∫ B ((⟨·⟩^s (1 - Δ)^{k/2} u) x) ((⟨·⟩^{-s} (1 - Δ)^{-k/2} v) x) dx`. -/
def weightedSobolevPairing (B : F →L[ℂ] G →L[ℂ] K) (k s : ℝ) :
    WeightedSobolevSpace E F k s →L[ℂ] WeightedSobolevSpace E G (-k) (-s) →L[ℂ] K :=
  (B.lpPairing (volume : Measure E) 2 2).bilinearComp
    (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap
    (WeightedSobolevSpace.toLpₗᵢ E G (-k) (-s)).toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `weightedSobolevPairing`. -/
theorem weightedSobolevPairing_def (B : F →L[ℂ] G →L[ℂ] K) (k s : ℝ) :
    weightedSobolevPairing (E := E) B k s =
      (B.lpPairing (volume : Measure E) 2 2).bilinearComp
        (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap
        (WeightedSobolevSpace.toLpₗᵢ E G (-k) (-s)).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Integral formula for `weightedSobolevPairing`. -/
@[simp]
theorem weightedSobolevPairing_apply (B : F →L[ℂ] G →L[ℂ] K) (k s : ℝ)
    (u : WeightedSobolevSpace E F k s) (v : WeightedSobolevSpace E G (-k) (-s)) :
    weightedSobolevPairing B k s u v = ∫ x, B (u.toLp x) (v.toLp x) := by
  simp [weightedSobolevPairing, ContinuousLinearMap.lpPairing_eq_integral]

/-- Cauchy–Schwarz bound for `weightedSobolevPairing`. -/
theorem norm_weightedSobolevPairing_le (B : F →L[ℂ] G →L[ℂ] K) (k s : ℝ)
    (u : WeightedSobolevSpace E F k s) (v : WeightedSobolevSpace E G (-k) (-s)) :
    ‖weightedSobolevPairing B k s u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  rw [weightedSobolevPairing_apply, ← WeightedSobolevSpace.norm_toLp_eq u,
    ← WeightedSobolevSpace.norm_toLp_eq v]
  calc ‖∫ x, B (u.toLp x) (v.toLp x)‖
      ≤ ∫ x, ‖B (u.toLp x) (v.toLp x)‖ := norm_integral_le_integral_norm _
    _ = ‖B.holder 1 u.toLp v.toLp‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae
          ((B.coeFn_holder (r := 1) u.toLp v.toLp).mono fun x hx ↦ by simp only [hx])
    _ ≤ ‖B‖ * ‖u.toLp‖ * ‖v.toLp‖ := B.norm_holder_apply_apply_le _ _

end Pairings

/-- Canonical sesquilinear duality pairing between `H^k_s(E; F)` and `H^{-k}_{-s}(E; F)`:
`⟨u, v⟩ = ⟪⟨·⟩^s (1 - Δ)^{k/2} u, ⟨·⟩^{-s} (1 - Δ)^{-k/2} v⟫_{L²}`. -/
def weightedSobolevSesqPairing (k s : ℝ) (u : WeightedSobolevSpace E F k s)
    (v : WeightedSobolevSpace E F (-k) (-s)) : ℂ :=
  inner ℂ u.toLp v.toLp

/-- Definitional formula for `weightedSobolevSesqPairing`. -/
theorem weightedSobolevSesqPairing_def (k s : ℝ) (u : WeightedSobolevSpace E F k s)
    (v : WeightedSobolevSpace E F (-k) (-s)) :
    weightedSobolevSesqPairing k s u v = inner ℂ u.toLp v.toLp := by rfl

/-- Cauchy–Schwarz inequality for `weightedSobolevSesqPairing`. -/
theorem norm_weightedSobolevSesqPairing_le (k s : ℝ) (u : WeightedSobolevSpace E F k s)
    (v : WeightedSobolevSpace E F (-k) (-s)) :
    ‖weightedSobolevSesqPairing k s u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [weightedSobolevSesqPairing_def, ← WeightedSobolevSpace.norm_toLp_eq u,
    ← WeightedSobolevSpace.norm_toLp_eq v]
  exact norm_inner_le_norm u.toLp v.toLp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace F] in
private theorem inner_ofReal_rpow_smul {t : ℝ} (ht : 0 < t) (r : ℝ) (x y : F) :
    inner ℂ ((((t ^ (r / 2) : ℝ) : ℂ)) • x) ((((t ^ (-r / 2) : ℝ) : ℂ)) • y) =
      inner ℂ x y := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add ht, neg_div, add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

/-- Exact `L²` inner-product compatibility of `weightedSobolevSesqPairing` on Schwartz functions:
`⟨ofSchwartz k s f, ofSchwartz (-k) (-s) g⟩ = ⟪f, g⟫_{L²}`. -/
theorem weightedSobolevSesqPairing_ofSchwartz (k s : ℝ) (f g : 𝓢(E, F)) :
    weightedSobolevSesqPairing k s (ofSchwartz k s f) (ofSchwartz (-k) (-s) g) =
      inner ℂ (f.toLp 2 (volume : Measure E)) (g.toLp 2 (volume : Measure E)) := by
  let f₁ : 𝓢(E, F) := schwartzLaplacianPower (E := E) (F := F) k f
  let g₁ : 𝓢(E, F) := schwartzLaplacianPower (E := E) (F := F) (-k) g
  have h1 :
      weightedSobolevSesqPairing k s (ofSchwartz k s f) (ofSchwartz (-k) (-s) g) =
        inner ℂ (f₁.toLp 2 (volume : Measure E)) (g₁.toLp 2 (volume : Measure E)) := by
    rw [weightedSobolevSesqPairing_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toLp_ofSchwartz_ae_eq k s f, toLp_ofSchwartz_ae_eq (-k) (-s) g,
      SchwartzMap.coeFn_toLp f₁ 2 (volume : Measure E),
      SchwartzMap.coeFn_toLp g₁ 2 (volume : Measure E)] with x hf hg hf₁ hg₁
    rw [hf, hg, hf₁, hg₁]
    exact inner_ofReal_rpow_smul (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2) s (f₁ x) (g₁ x)
  have hf₁_fourier :
      ((𝓕 f₁ : 𝓢(E, F)) : E → F) = fun ξ : E ↦
        (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ) • (𝓕 f : 𝓢(E, F)) ξ := by
    ext ξ
    have heq : (𝓕 f₁ : 𝓢(E, F)) = SchwartzMap.smulLeftCLM F
        (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) (𝓕 f) := by
      simp [f₁, schwartzLaplacianPower, SchwartzMap.fourierMultiplierCLM_apply]
    rw [heq, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_laplacianSymbol k)]
  have hg₁_fourier :
      ((𝓕 g₁ : 𝓢(E, F)) : E → F) = fun ξ : E ↦
        (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ) • (𝓕 g : 𝓢(E, F)) ξ := by
    ext ξ
    have heq : (𝓕 g₁ : 𝓢(E, F)) = SchwartzMap.smulLeftCLM F
        (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)) (𝓕 g) := by
      simp [g₁, schwartzLaplacianPower, SchwartzMap.fourierMultiplierCLM_apply]
    rw [heq, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_laplacianSymbol (-k))]
  have h2 :
      inner ℂ (f₁.toLp 2 (volume : Measure E)) (g₁.toLp 2 (volume : Measure E)) =
        inner ℂ (f.toLp 2 (volume : Measure E)) (g.toLp 2 (volume : Measure E)) := by
    rw [← MeasureTheory.Lp.inner_fourier_eq (f₁.toLp 2 (volume : Measure E))
        (g₁.toLp 2 (volume : Measure E)),
      ← MeasureTheory.Lp.inner_fourier_eq (f.toLp 2 (volume : Measure E))
        (g.toLp 2 (volume : Measure E)),
      SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 f₁ : 𝓢(E, F)) 2 (volume : Measure E),
      SchwartzMap.coeFn_toLp (𝓕 g₁ : 𝓢(E, F)) 2 (volume : Measure E),
      SchwartzMap.coeFn_toLp (𝓕 f : 𝓢(E, F)) 2 (volume : Measure E),
      SchwartzMap.coeFn_toLp (𝓕 g : 𝓢(E, F)) 2 (volume : Measure E)] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4, hf₁_fourier, hg₁_fourier]
    exact inner_ofReal_rpow_smul (by positivity : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) k
      ((𝓕 f : 𝓢(E, F)) ξ) ((𝓕 g : 𝓢(E, F)) ξ)
  exact h1.trans h2

variable (E F) in
/-- Canonical conjugate-linear isometric isomorphism identifying the strong dual of
`H^k_s(E; F)` with `H^{-k}_{-s}(E; F)`. -/
def weightedSobolevDualEquiv (k s : ℝ) :
    WeightedSobolevSpace E F (-k) (-s) ≃ₗᵢ⋆[ℂ] StrongDual ℂ (WeightedSobolevSpace E F k s) where
  toFun v :=
    (InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).comp
      (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap
  invFun φ :=
    WeightedSobolevSpace.ofLp (-k) (-s)
      ((InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E))).symm
        (φ.comp
          (WeightedSobolevSpace.toLpₗᵢ E F k s).symm.toLinearIsometry.toContinuousLinearMap))
  left_inv v := by
    apply WeightedSobolevSpace.injective_toLp E F (-k) (-s)
    rw [WeightedSobolevSpace.toLp_ofLp]
    have hcomp :
        ((InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).comp
          (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap).comp
          (WeightedSobolevSpace.toLpₗᵢ E F k s).symm.toLinearIsometry.toContinuousLinearMap =
        InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp := by
      ext w; simp
    rw [hcomp, LinearIsometryEquiv.symm_apply_apply]
  right_inv φ := by ext u; simp
  map_add' v₁ v₂ := by ext u; simp
  map_smul' c v := by ext u; simp [inner_smul_left]
  norm_map' v := by
    have hle :
        ‖(InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).comp
          (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap‖ ≤
        ‖v‖ := by
      refine ContinuousLinearMap.opNorm_le_iff (norm_nonneg _) |>.2 fun u ↦ ?_
      have h1 := (InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).le_opNorm
        ((WeightedSobolevSpace.toLpₗᵢ E F k s) u)
      simpa [ContinuousLinearMap.comp_apply] using h1
    have hge :
        ‖v‖ ≤
        ‖(InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).comp
          (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap‖ := by
      have hnorm : ‖v‖ = ‖InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp‖ := by
        simp
      rw [hnorm]
      refine ContinuousLinearMap.opNorm_le_iff (norm_nonneg _) |>.2 fun w ↦ ?_
      have h := ((InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).comp
        (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap).le_opNorm
        ((WeightedSobolevSpace.toLpₗᵢ E F k s).symm w)
      have hew : (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap
          ((WeightedSobolevSpace.toLpₗᵢ E F k s).symm w) = w :=
        (WeightedSobolevSpace.toLpₗᵢ E F k s).apply_symm_apply w
      rw [ContinuousLinearMap.comp_apply, hew,
        (WeightedSobolevSpace.toLpₗᵢ E F k s).symm.norm_map] at h
      exact h
    exact le_antisymm hle hge

/-- Definitional formula for `weightedSobolevDualEquiv` as a continuous linear functional. -/
theorem weightedSobolevDualEquiv_apply_eq (k s : ℝ) (v : WeightedSobolevSpace E F (-k) (-s)) :
    weightedSobolevDualEquiv E F k s v =
      (InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E)) v.toLp).comp
        (WeightedSobolevSpace.toLpₗᵢ E F k s).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Evaluation formula for `weightedSobolevDualEquiv`. -/
@[simp]
theorem weightedSobolevDualEquiv_apply (k s : ℝ) (v : WeightedSobolevSpace E F (-k) (-s))
    (u : WeightedSobolevSpace E F k s) :
    weightedSobolevDualEquiv E F k s v u = inner ℂ v.toLp u.toLp := by
  simp [weightedSobolevDualEquiv, InnerProductSpace.toDual_apply_apply]

/-- Definitional formula for `(weightedSobolevDualEquiv E F k s).symm`. -/
@[simp]
theorem weightedSobolevDualEquiv_symm_apply (k s : ℝ)
    (φ : StrongDual ℂ (WeightedSobolevSpace E F k s)) :
    (weightedSobolevDualEquiv E F k s).symm φ =
      WeightedSobolevSpace.ofLp (-k) (-s)
        ((InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E))).symm
          (φ.comp
            (WeightedSobolevSpace.toLpₗᵢ E F k s).symm.toLinearIsometry.toContinuousLinearMap)) :=
  by rfl

/-- `L²` representative of `(weightedSobolevDualEquiv E F k s).symm φ`. -/
theorem weightedSobolevDualEquiv_symm_apply_toLp (k s : ℝ)
    (φ : StrongDual ℂ (WeightedSobolevSpace E F k s)) :
    ((weightedSobolevDualEquiv E F k s).symm φ).toLp =
      (InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure E))).symm
        (φ.comp
          (WeightedSobolevSpace.toLpₗᵢ E F k s).symm.toLinearIsometry.toContinuousLinearMap) := by
  simp

/-- Inner-product identity for `(weightedSobolevDualEquiv E F k s).symm φ`. -/
theorem inner_weightedSobolevDualEquiv_symm_toLp (k s : ℝ)
    (φ : StrongDual ℂ (WeightedSobolevSpace E F k s)) (u : WeightedSobolevSpace E F k s) :
    inner ℂ ((weightedSobolevDualEquiv E F k s).symm φ).toLp u.toLp = φ u := by
  rw [weightedSobolevDualEquiv_symm_apply_toLp, InnerProductSpace.toDual_symm_apply]
  simp

/-- `weightedSobolevDualEquiv` is an isometry. -/
theorem norm_weightedSobolevDualEquiv (k s : ℝ) (v : WeightedSobolevSpace E F (-k) (-s)) :
    ‖weightedSobolevDualEquiv E F k s v‖ = ‖v‖ :=
  (weightedSobolevDualEquiv E F k s).norm_map v

/-- Compatibility between `weightedSobolevDualEquiv` and `weightedSobolevSesqPairing`. -/
theorem weightedSobolevDualEquiv_apply_eq_conj_sesqPairing (k s : ℝ)
    (v : WeightedSobolevSpace E F (-k) (-s)) (u : WeightedSobolevSpace E F k s) :
    weightedSobolevDualEquiv E F k s v u =
      starRingEnd ℂ (weightedSobolevSesqPairing k s u v) := by
  rw [weightedSobolevDualEquiv_apply, weightedSobolevSesqPairing_def, inner_conj_symm]

end SchwartzAndDuality

end WeightedBessel
