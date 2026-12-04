/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff
public import PaperLib.Analysis.Sobolev.BesselKernel

import PaperLib.Analysis.FractionalSobolev.Embedding
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.BesselKernelBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Riesz Upper Bounds and Convolution Capacity Estimates for the Bessel Kernel

Establishes the extended-norm Riesz-potential upper bound for the Fourier-normalized Bessel
potential kernel `TauCeti.besselKernel s` in the supercritical regime `0 < s < dim E` (reusing
`PaperLib.RealFracSobolev.besselKernel_le_rieszKernel`), the Schwartz-space Bessel-potential
convolution representation, and the convolution-potential upper bound for
`TauCeti.PDE.besselCapacity`:

1. **Extended-norm Riesz upper bound** (`TauCeti.PDE.ofReal_besselKernel_le_enorm_rpow`):
   for `0 < s < dim E`, there exists `C > 0` such that in `ℝ≥0∞`,
   `ENNReal.ofReal (TauCeti.besselKernel s z) ≤ ENNReal.ofReal C * ‖z‖ₑ ^ (s - dim E)` for all
   `z : E`.
2. **Schwartz convolution representation and Bessel-potential `L^q` norm**
   (`TauCeti.PDE.schwartz_eq_convolution_besselKernel`,
   `TauCeti.PDE.eLpNorm_fourierMultiplier_eq_toBesselPotentialSpaceCLM`,
   `TauCeti.PDE.exists_schwartz_besselPotential_eq_convolution`):
   every Schwartz function `φ : 𝓢(E, ℝ)` equals the convolution of `TauCeti.besselKernel s` with
   the Bessel-potential multiplier `J^s φ` whose `L^q` seminorm equals
   `‖SchwartzMap.toBesselPotentialSpaceCLM s q (φ.postcompCLM Complex.ofRealCLM)‖ₑ`, and
   conversely every `ψ : 𝓢(E, ℝ)` produces `φ = G_s ⋆ ψ ∈ 𝓢(E, ℝ)` with `H^{s,q}` norm
   `eLpNorm ψ q volume`.
3. **Capacity upper bound from positive convolution densities**
   (`TauCeti.PDE.besselCapacity_le_of_convolution_besselKernel`):
   if `h ≥ 0` is bounded, measurable, compactly supported, and satisfies `1 ≤ (G_p ⋆ h)(x)` on a
   set `F`, then `besselCapacity p s F ≤ ∫⁻ y, ENNReal.ofReal (h y) ^ s ∂volume` (`s ≥ 1`).
4. **Concrete 3D Euclidean witness** (`TauCeti.PDE.besselKernel_le_rieszKernel_witness_fin3`):
   exhibits `C > 0` and `z` with `‖z‖ = 1 / 2` in `EuclideanSpace ℝ (Fin 3)` at `s = 1`.

## Main declarations

* `TauCeti.PDE.ofReal_besselKernel_le_enorm_rpow`: `ℝ≥0∞` extended-norm bound for all `z : E`.
* `TauCeti.PDE.schwartz_eq_convolution_besselKernel`: pointwise representation
  `(φ x : ℂ) = ∫ y, (G_s (x - y) : ℂ) * (J^s φC) y`.
* `TauCeti.PDE.eLpNorm_fourierMultiplier_eq_toBesselPotentialSpaceCLM`: `L^q` seminorm of `J^s φC`
  equals `‖toBesselPotentialSpaceCLM s q φC‖ₑ`.
* `TauCeti.PDE.exists_schwartz_besselPotential_eq_convolution`: Schwartz inversion
  `φ = G_s ⋆ ψ` with exact `H^{s,q}` norm `eLpNorm ψ q volume`.
* `TauCeti.PDE.besselCapacity_le_of_convolution_besselKernel`: Bessel capacity upper bound from a
  compactly supported bounded nonnegative density with `G_p ⋆ h ≥ 1` on `F`.
* `TauCeti.PDE.besselKernel_le_rieszKernel_witness_fin3`: active non-vacuity witness on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform NNReal Real SchwartzMap Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.PDE

/-! ### 1. Global Riesz Upper Bound for the Bessel Kernel -/

section RieszUpper

/-- **Extended-norm Riesz upper bound for the Bessel potential kernel.** For `0 < s < dim E`,
there exists `C > 0` such that
`ENNReal.ofReal (TauCeti.besselKernel s z) ≤ ENNReal.ofReal C * ‖z‖ₑ ^ (s - dim E)` for all
`z : E` (including `z = 0`, where the right-hand side is `⊤`). -/
theorem ofReal_besselKernel_le_enorm_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : 0 < s) (hsN : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : E,
      ENNReal.ofReal (TauCeti.besselKernel s z) ≤
        ENNReal.ofReal C * ‖z‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.RealFracSobolev.besselKernel_le_rieszKernel (E := E) hs hsN
  refine ⟨C, hC_pos, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz
    rw [eNorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hsN),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz_pos, ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal (hC z hz)

end RieszUpper

/-! ### 2. Schwartz Bessel-Potential Convolution Representation -/

section SchwartzConvolution

private lemma fourierMultiplier_neg_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (ψ : 𝓢(E, ℂ)) (x : E) :
    SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) ψ x =
      ∫ y : E, (TauCeti.besselKernel s (x - y) : ℂ) * ψ y := by
  let K : E → ℂ := fun z ↦ (TauCeti.besselKernel s z : ℂ)
  have hK_int : Integrable K := (TauCeti.integrable_besselKernel hs).ofReal
  let conv : E → ℂ := K ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : E → ℂ)
  have hconv_int : Integrable conv := hK_int.integrable_convolution _ ψ.integrable
  have hψ_bdd : BddAbove (range fun z : E ↦ ‖ψ z‖) := by
    obtain ⟨C, _, hC⟩ := ψ.decay 0 0
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa [norm_iteratedFDeriv_zero] using hC z
  have hconv_cont : Continuous conv :=
    hψ_bdd.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.mul ℂ ℂ)
      hK_int ψ.continuous
  have hsym : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hF_eq : 𝓕⁻ conv =
      ⇑(SchwartzMap.smulLeftCLM ℂ
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ ψ)) := by
    ext ξ
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hK_int ψ.integrable,
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      TauCeti.fourierInv_besselKernel hs, SchwartzMap.smulLeftCLM_apply_apply hsym,
      smul_eq_mul, SchwartzMap.fourierInv_coe]
  have hF_int : Integrable (𝓕 conv) := by
    have h1 : Integrable (𝓕⁻ conv) := by
      rw [hF_eq]
      exact (SchwartzMap.smulLeftCLM ℂ
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ ψ)).integrable
    have h2 : 𝓕 conv = fun ξ : E ↦ 𝓕⁻ conv (-ξ) := by
      ext ξ
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h2]
    exact h1.comp_neg
  have hinv := congrFun (hconv_cont.fourier_fourierInv_eq hconv_int hF_int) x
  rw [hF_eq, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq hsym ψ] at hinv
  have hsym_even :
      (fun ξ : E ↦ (((1 + ‖-ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) =
        fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
    ext ξ; simp only [norm_neg]
  rw [hsym_even] at hinv
  rw [hinv]
  simp only [conv, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [K]

/-- **Schwartz Bessel-potential convolution representation.** For `s > 0` and `φ : 𝓢(E, ℝ)`,
setting `φC := φ.postcompCLM Complex.ofRealCLM` and
`h := SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φC`,
we have `(φ x : ℂ) = ∫ y, (TauCeti.besselKernel s (x - y) : ℂ) * h y` for every `x : E`. -/
theorem schwartz_eq_convolution_besselKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (φ : 𝓢(E, ℝ)) (x : E) :
    (φ x : ℂ) =
      ∫ y : E, (TauCeti.besselKernel s (x - y) : ℂ) *
        SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (φ.postcompCLM Complex.ofRealCLM) y := by
  let φC : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  let h : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φC
  rw [← fourierMultiplier_neg_eq_convolution hs h x]
  have hinv :
      SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) h = φC := by
    have heq :
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
          fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(-s) / 2) : ℝ) : ℂ) := by
      ext ξ; simp only [neg_neg]
    dsimp only [h]
    rw [heq]
    exact SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg (-s) φC
  rw [hinv]
  rfl

/-- **Exact `L^q` identification of `SchwartzMap.toBesselPotentialSpaceCLM`.** For any `s : ℝ`,
`1 ≤ q ≤ ∞`, and `φ : 𝓢(E, ℝ)`, the `L^q` seminorm of the Bessel multiplier `J^s φC` equals
`‖SchwartzMap.toBesselPotentialSpaceCLM s q φC‖ₑ`. -/
theorem eLpNorm_fourierMultiplier_eq_toBesselPotentialSpaceCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (φ : 𝓢(E, ℝ)) :
    eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (φ.postcompCLM Complex.ofRealCLM) : E → ℂ) q volume =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s q (φ.postcompCLM Complex.ofRealCLM)‖ₑ := by
  let φC := φ.postcompCLM Complex.ofRealCLM
  let h := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φC
  rw [← ofReal_norm, ← BesselPotentialSpace.norm_toLp_eq,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact (eLpNorm_congr_ae (h.coeFn_toLp q volume)).symm

/-- **Schwartz Bessel-potential inversion with `L^q` norm preservation.** For `s > 0` and any
real Schwartz function `ψ : 𝓢(E, ℝ)`, there exists `φ : 𝓢(E, ℝ)` such that
`φ x = ∫ y, TauCeti.besselKernel s (x - y) * ψ y` for all `x` and
`‖SchwartzMap.toBesselPotentialSpaceCLM s q (φ.postcompCLM Complex.ofRealCLM)‖ₑ =
eLpNorm (ψ : E → ℝ) q volume` for all `1 ≤ q ≤ ∞`. -/
theorem exists_schwartz_besselPotential_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (ψ : 𝓢(E, ℝ)) :
    ∃ φ : 𝓢(E, ℝ),
      (∀ x : E, φ x = ∫ y : E, TauCeti.besselKernel s (x - y) * ψ y) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
        ‖SchwartzMap.toBesselPotentialSpaceCLM s q (φ.postcompCLM Complex.ofRealCLM)‖ₑ =
          eLpNorm (ψ : E → ℝ) q volume := by
  let ψC : 𝓢(E, ℂ) := ψ.postcompCLM Complex.ofRealCLM
  let φC : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) ψC
  let φ : 𝓢(E, ℝ) := φC.postcompCLM Complex.reCLM
  have hconv : ∀ x : E, φC x = ((∫ y : E, TauCeti.besselKernel s (x - y) * ψ y : ℝ) : ℂ) := by
    intro x
    rw [fourierMultiplier_neg_eq_convolution hs ψC x, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [ψC]
  have hφ_eq : ∀ x : E, φ x = ∫ y : E, TauCeti.besselKernel s (x - y) * ψ y := by
    intro x
    simp [φ, hconv x]
  have hφC : φ.postcompCLM Complex.ofRealCLM = φC := by
    ext x
    simp [φ, hconv x]
  refine ⟨φ, hφ_eq, fun q _ ↦ ?_⟩
  rw [← eLpNorm_fourierMultiplier_eq_toBesselPotentialSpaceCLM (s := s) (q := q) φ, hφC]
  have hmul :
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φC = ψC :=
    SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg s ψC
  rw [hmul]
  refine le_antisymm ?_ ?_
  · refine eLpNorm_mono_eNorm ψC.continuous.aestronglyMeasurable fun x ↦ ?_
    simp [ψC, ← ofReal_norm]
  · refine eLpNorm_mono_eNorm ψ.continuous.aestronglyMeasurable fun x ↦ ?_
    simp [ψC, ← ofReal_norm]

end SchwartzConvolution

/-! ### 3. Bessel Capacity Upper Bound from Positive Convolution Densities -/

section CapacityUpper

private lemma convolution_besselKernel_assoc {N : ℕ} {p : ℝ} (hp : 0 < p)
    {h ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hm : Measurable h)
    (hbdd : ∃ M : ℝ, ∀ y, h y ≤ M) (hnn : ∀ y, 0 ≤ h y)
    (hρ_int : Integrable ρ volume) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y, TauCeti.besselKernel p (x - y) * (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) y =
      ∫ z, ρ z * ∫ u, TauCeti.besselKernel p ((x - z) - u) * h u := by
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max M 0
  have hM₀ : ∀ y, ‖h y‖ ≤ M₀ := fun y ↦ by
    rw [Real.norm_of_nonneg (hnn y)]
    exact (hM y).trans (le_max_left M 0)
  have hK_int : Integrable (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ) :=
    TauCeti.integrable_besselKernel hp
  have hprod_int :
      Integrable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin N) ↦
        TauCeti.besselKernel p (x - y) * (ρ z * h (y - z))) (volume.prod volume) := by
    have hmeas :
        AEStronglyMeasurable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin N) ↦
          TauCeti.besselKernel p (x - y) * (ρ z * h (y - z))) (volume.prod volume) := by
      have hK_shift :
          AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦ TauCeti.besselKernel p (x - y))
            volume :=
        hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      exact hK_shift.comp_fst.mul
        (hρ_int.aestronglyMeasurable.comp_snd.mul
          (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    have hdom_left :
        Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖TauCeti.besselKernel p (x - y)‖) :=
      (hK_int.comp_sub_left x).norm
    have hdom :
        Integrable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin N) ↦
          M₀ * (‖TauCeti.besselKernel p (x - y)‖ * ‖ρ z‖)) (volume.prod volume) :=
      (hdom_left.mul_prod hρ_int.norm).const_mul M₀
    refine hdom.mono' hmeas (.of_forall fun ⟨y, z⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, norm_mul]
    calc ‖TauCeti.besselKernel p (x - y)‖ * (‖ρ z‖ * ‖h (y - z)‖)
        ≤ ‖TauCeti.besselKernel p (x - y)‖ * (‖ρ z‖ * M₀) := by gcongr; exact hM₀ (y - z)
      _ = M₀ * (‖TauCeti.besselKernel p (x - y)‖ * ‖ρ z‖) := by ring
  calc ∫ y, TauCeti.besselKernel p (x - y) *
          (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) y
      = ∫ y, ∫ z, TauCeti.besselKernel p (x - y) * (ρ z * h (y - z)) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
          integral_const_mul]
    _ = ∫ z, ∫ y, TauCeti.besselKernel p (x - y) * (ρ z * h (y - z)) :=
        integral_integral_swap hprod_int
    _ = ∫ z, ρ z * ∫ u, TauCeti.besselKernel p ((x - z) - u) * h u := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have hswap :
            (fun y ↦ TauCeti.besselKernel p (x - y) * (ρ z * h (y - z))) =
              fun y ↦ ρ z * (TauCeti.besselKernel p (x - y) * h (y - z)) := by
          ext y; ring
        dsimp only
        rw [hswap, integral_const_mul,
          ← integral_sub_right_eq_self (fun u ↦ TauCeti.besselKernel p (x - z - u) * h u) z]
        refine congrArg (ρ z * ·) (integral_congr_ae (.of_forall fun y ↦ ?_))
        abel_nf

private lemma integrable_besselKernel_sub_mul_bdd {N : ℕ} {p M₀ : ℝ} (hp : 0 < p)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hm : Measurable h) (hM₀ : ∀ y, ‖h y‖ ≤ M₀)
    (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun y ↦ TauCeti.besselKernel p (x - y) * h y) volume := by
  have hK_int : Integrable (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ) :=
    TauCeti.integrable_besselKernel hp
  refine ((hK_int.comp_sub_left x).norm.const_mul M₀).mono'
    ((hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
      hm.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [norm_mul, mul_comm M₀]
  exact mul_le_mul_of_nonneg_left (hM₀ y) (norm_nonneg _)

private lemma norm_besselConvolution_sub_le {N : ℕ} {p M₀ : ℝ} (hp : 0 < p)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hm : Measurable h) (hM₀ : ∀ y, ‖h y‖ ≤ M₀)
    (x₁ x₂ : EuclideanSpace ℝ (Fin N)) :
    ‖(∫ y, TauCeti.besselKernel p (x₁ - y) * h y) -
        (∫ y, TauCeti.besselKernel p (x₂ - y) * h y)‖ ≤
      M₀ * ∫ u, ‖TauCeti.besselKernel p (u - (x₁ - x₂)) -
        TauCeti.besselKernel p (u - 0)‖ := by
  have hK_int : Integrable (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ) :=
    TauCeti.integrable_besselKernel hp
  have hint1 := integrable_besselKernel_sub_mul_bdd hp hm hM₀ x₁
  have hint2 := integrable_besselKernel_sub_mul_bdd hp hm hM₀ x₂
  have hdiff :
      (∫ y, TauCeti.besselKernel p (x₁ - y) * h y) -
          (∫ y, TauCeti.besselKernel p (x₂ - y) * h y) =
        ∫ y, (TauCeti.besselKernel p (x₁ - y) - TauCeti.besselKernel p (x₂ - y)) * h y := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    ring
  rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hchg :
      ∫ u, ‖TauCeti.besselKernel p (u - (x₁ - x₂)) - TauCeti.besselKernel p (u - 0)‖ =
        ∫ y, ‖TauCeti.besselKernel p (x₁ - y) - TauCeti.besselKernel p (x₂ - y)‖ := by
    rw [← integral_sub_left_eq_self _ volume x₁]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [sub_zero, norm_sub_rev]
    congr 2
    congr 1; abel
  rw [hchg, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (((hK_int.comp_sub_left x₁).sub (hK_int.comp_sub_left x₂)).norm.const_mul M₀)
    (.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_mul, mul_comm M₀]
  exact mul_le_mul_of_nonneg_left (hM₀ y) (norm_nonneg _)

/-- **Bessel capacity upper bound from a positive kernel convolution.** Let `p > 0`, `s ≥ 1`, and
let `F ⊆ ℝ^N`. If `h : ℝ^N → ℝ` is nonnegative, measurable, bounded, and compactly supported with
`1 ≤ ∫ y, TauCeti.besselKernel p (x - y) * h y` for every `x ∈ F`, then
`besselCapacity p s F ≤ ∫⁻ y, ENNReal.ofReal (h y) ^ s ∂volume`. -/
theorem besselCapacity_le_of_convolution_besselKernel {N : ℕ} {p s : ℝ} (hp : 0 < p)
    (hs : 1 ≤ s) {F : Set (EuclideanSpace ℝ (Fin N))}
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hm : Measurable h) (hnn : ∀ y, 0 ≤ h y)
    (hbdd : ∃ M : ℝ, ∀ y, h y ≤ M) (hcs : HasCompactSupport h)
    (hge : ∀ x ∈ F, 1 ≤ ∫ y, TauCeti.besselKernel p (x - y) * h y) :
    besselCapacity p s F ≤ ∫⁻ y, ENNReal.ofReal (h y) ^ s ∂volume := by
  let E := EuclideanSpace ℝ (Fin N)
  let sE : ℝ≥0∞ := ENNReal.ofReal s
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsE1 : 1 ≤ sE := ENNReal.one_le_ofReal.mpr hs
  have : Fact (1 ≤ sE) := ⟨hsE1⟩
  have hsE_top : sE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsE_pos : 0 < sE := ENNReal.ofReal_pos.mpr hs0
  have hsE_toReal : sE.toReal = s := ENNReal.toReal_ofReal hs0.le
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max M 0
  have hM₀ : ∀ y : E, ‖h y‖ ≤ M₀ := fun y ↦ by
    rw [Real.norm_of_nonneg (hnn y)]
    exact (hM y).trans (le_max_left M 0)
  have hh_memLp_top : MemLp h ⊤ volume :=
    memLp_top_of_bound hm.aestronglyMeasurable M₀ (.of_forall hM₀)
  have hh_loc : LocallyIntegrable h volume := hh_memLp_top.locallyIntegrable le_top
  have hh_memLp_s : MemLp h sE volume := by
    obtain ⟨K, hK, hK_supp⟩ := exists_compact_iff_hasCompactSupport.mpr hcs
    exact hh_memLp_top.mono_exponent_of_measure_support_ne_top hK_supp hK.measure_lt_top.ne le_top
  have hI_eq : eLpNorm h sE volume ^ s = ∫⁻ y : E, ENNReal.ofReal (h y) ^ s ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hsE_pos.ne' hsE_top hm.aestronglyMeasurable,
      hsE_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal (hnn y)]
  have hI_lt_top : (∫⁻ y : E, ENNReal.ofReal (h y) ^ s ∂volume) < ⊤ := by
    rw [← hI_eq]
    exact ENNReal.rpow_lt_top_of_nonneg hs0.le hh_memLp_s.eLpNorm_ne_top
  let U : E → ℝ := fun x ↦ ∫ y : E, TauCeti.besselKernel p (x - y) * h y
  have hK_int : Integrable (TauCeti.besselKernel p : E → ℝ) := TauCeti.integrable_besselKernel hp
  have hU_cont : Continuous (fun z : E ↦ ∫ u : E, ‖TauCeti.besselKernel p (u - z) -
      TauCeti.besselKernel p (u - 0)‖) :=
    hK_int.continuous_integral_norm_translate_sub 0
  have hU_cont_fn : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : M₀ * ∫ u : E, ‖TauCeti.besselKernel p (u - (x₀ - x₀)) -
        TauCeti.besselKernel p (u - 0)‖ = 0 := by simp
    have hlim :
        Tendsto (fun x₁ : E ↦ M₀ * ∫ u : E, ‖TauCeti.besselKernel p (u - (x₁ - x₀)) -
            TauCeti.besselKernel p (u - 0)‖) (𝓝 x₀) (𝓝 0) := by
      have hsub_cont : Continuous (fun x₁ : E ↦ x₁ - x₀) :=
        continuous_id.sub continuous_const
      have ht := (tendsto_const_nhds (x := M₀)).mul ((hU_cont.comp hsub_cont).tendsto x₀)
      simpa only [Function.comp_def, h0] using ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall fun x₁ ↦ norm_besselConvolution_sub_le hp hm hM₀ x₁ x₀)
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      besselCapacity p s F ≤
        ENNReal.ofReal ((1 - ε)⁻¹ ^ s) * ∫⁻ y : E, ENNReal.ofReal (h y) ^ s ∂volume := by
    intro ε hε0 hε1
    have htend :
        Tendsto (fun z : E ↦ M₀ * ∫ u : E, ‖TauCeti.besselKernel p (u - z) -
            TauCeti.besselKernel p (u - 0)‖) (𝓝 0) (𝓝 0) := by
      have h0 : M₀ * ∫ u : E, ‖TauCeti.besselKernel p (u - 0) -
          TauCeti.besselKernel p (u - 0)‖ = 0 := by simp
      simpa only [h0] using (tendsto_const_nhds (x := M₀)).mul (hU_cont.tendsto 0)
    have hball_mem :
        {z : E | M₀ * ∫ u : E, ‖TauCeti.besselKernel p (u - z) -
            TauCeti.besselKernel p (u - 0)‖ < ε} ∈ 𝓝 (0 : E) :=
      htend (gt_mem_nhds hε0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hball_mem
    let bump : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    let ρ : E → ℝ := bump.normed volume
    let ψ_fun : E → ℝ := ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h
    have hψ_supp : HasCompactSupport ψ_fun :=
      HasCompactSupport.convolution (L := ContinuousLinearMap.mul ℝ ℝ)
        bump.hasCompactSupport_normed hcs
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_fun :=
      bump.hasCompactSupport_normed.contDiff_convolution_left _ bump.contDiff_normed hh_loc
    let ψ : 𝓢(E, ℝ) := hψ_supp.toSchwartzMap hψ_smooth
    obtain ⟨φ, hφ_eq, hφ_norm⟩ := exists_schwartz_besselPotential_eq_convolution hp ψ
    have hφ_ge : ∀ x ∈ F, 1 - ε ≤ φ x := by
      intro x hx
      rw [hφ_eq x]
      have hconv_x :
          ∫ y, TauCeti.besselKernel p (x - y) * ψ y = ∫ z, ρ z * U (x - z) :=
        convolution_besselKernel_assoc hp hm ⟨M, hM⟩ hnn bump.integrable_normed x
      have hdiff_bound : |U x - ∫ z, ρ z * U (x - z)| ≤ ε := by
        have h1 : U x = ∫ z, ρ z * U x := by
          rw [integral_mul_const, bump.integral_normed, one_mul]
        have hU_int_sub : Integrable (fun z : E ↦ ρ z * (U x - U (x - z))) := by
          have hmeas : AEStronglyMeasurable (fun z : E ↦ ρ z * (U x - U (x - z))) volume :=
            bump.continuous_normed.aestronglyMeasurable.mul
              (continuous_const.sub
                (hU_cont_fn.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          have hU_bdd : ∀ w : E, |U w| ≤ M₀ * ∫ u : E, ‖TauCeti.besselKernel p u‖ := by
            intro w
            rw [← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans ?_
            rw [← integral_sub_left_eq_self (fun y ↦ ‖TauCeti.besselKernel p y‖) volume w,
              ← integral_const_mul]
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((hK_int.comp_sub_left w).norm.const_mul M₀) (.of_forall fun y ↦ ?_)
            dsimp only
            rw [norm_mul, mul_comm M₀]
            exact mul_le_mul_of_nonneg_left (hM₀ y) (norm_nonneg _)
          let C_U : ℝ := 2 * (M₀ * ∫ u : E, ‖TauCeti.besselKernel p u‖)
          refine (bump.integrable_normed.norm.const_mul C_U).mono' hmeas (.of_forall fun z ↦ ?_)
          rw [norm_mul, mul_comm C_U]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          calc |U x - U (x - z)| ≤ |U x| + |U (x - z)| := abs_sub _ _
            _ ≤ (M₀ * ∫ u : E, ‖TauCeti.besselKernel p u‖) +
                (M₀ * ∫ u : E, ‖TauCeti.besselKernel p u‖) :=
              add_le_add (hU_bdd x) (hU_bdd (x - z))
            _ = C_U := by dsimp only [C_U]; ring
        have hdiff_sub : U x - ∫ z, ρ z * U (x - z) = ∫ z, ρ z * (U x - U (x - z)) := by
          conv_lhs => rw [h1]
          have hconst_int : Integrable (fun z : E ↦ ρ z * U x) :=
            bump.integrable_normed.mul_const (U x)
          have hprod_int : Integrable (fun z : E ↦ ρ z * U (x - z)) :=
            (hconst_int.sub hU_int_sub).congr (.of_forall fun z ↦ by simp only [Pi.sub_apply]; ring)
          rw [← integral_sub hconst_int hprod_int]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          ring
        rw [hdiff_sub, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ z : E, ‖ρ z * (U x - U (x - z))‖ ≤ ρ z * ε := by
          intro z
          by_cases hz : z ∈ Function.support ρ
          · rw [bump.support_normed_eq, mem_ball_zero_iff] at hz
            have hbound := hδ (mem_ball_zero_iff.mpr hz)
            have hU_diff : |U x - U (x - z)| ≤ ε := by
              have hle := norm_besselConvolution_sub_le hp hm hM₀ x (x - z)
              rw [sub_sub_cancel, Real.norm_eq_abs] at hle
              exact hle.trans hbound.le
            rw [norm_mul, Real.norm_of_nonneg (bump.nonneg_normed z), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hU_diff (bump.nonneg_normed z)
          · have hρ0 : ρ z = 0 := Function.notMem_support.mp hz
            simp [hρ0]
        calc ∫ z, ‖ρ z * (U x - U (x - z))‖
            ≤ ∫ z, ρ z * ε :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (bump.integrable_normed.mul_const ε) (.of_forall hpt)
          _ = ε := by rw [integral_mul_const, bump.integral_normed, one_mul]
      rw [hconv_x]
      linarith [hge x hx, (abs_sub_le_iff.mp hdiff_bound).1]
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    let c : ℝ := (1 - ε)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr h1ε_pos
    let φ_tilde : 𝓢(E, ℝ) := c • φ
    have hφ_tilde_ge : ∀ x ∈ F, 1 ≤ φ_tilde x := by
      intro x hx
      rw [smul_apply, smul_eq_mul]
      calc 1 = c * (1 - ε) := (inv_mul_cancel₀ h1ε_pos.ne').symm
        _ ≤ c * φ x := mul_le_mul_of_nonneg_left (hφ_ge x hx) hc_pos.le
    have hcap_le :
        besselCapacity p s F ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM p sE
            (φ_tilde.postcompCLM Complex.ofRealCLM)‖ₑ ^ s := by
      rw [besselCapacity_def]
      simp only [hs, ↓reduceDIte]
      exact sInf_le (mem_image_of_mem _ hφ_tilde_ge)
    have hφ_tilde_post :
        φ_tilde.postcompCLM Complex.ofRealCLM = (c : ℂ) • (φ.postcompCLM Complex.ofRealCLM) := by
      ext x
      simp [φ_tilde]
    have hnorm_φ_tilde :
        ‖SchwartzMap.toBesselPotentialSpaceCLM p sE (φ_tilde.postcompCLM Complex.ofRealCLM)‖ₑ =
          ENNReal.ofReal c * eLpNorm (ψ : E → ℝ) sE volume := by
      rw [hφ_tilde_post, ContinuousLinearMap.map_smul, eNorm_smul, hφ_norm sE,
        ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hψ_eLp_le : eLpNorm (ψ : E → ℝ) sE volume ≤ eLpNorm h sE volume := by
      have hψ_eq : (ψ : E → ℝ) = ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h := rfl
      rw [hψ_eq]
      have hρ1 : eLpNorm ρ 1 volume = 1 := by
        rw [eLpNorm_one_eq_lintegral_eNorm bump.integrable_normed.aestronglyMeasurable]
        have hcongr : ∫⁻ z : E, ‖ρ z‖ₑ = ∫⁻ z : E, ENNReal.ofReal (ρ z) :=
          lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (bump.nonneg_normed z)
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed
          (.of_forall bump.nonneg_normed), bump.integral_normed, ENNReal.ofReal_one]
      have hmul_op : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
        rw [← ENNReal.ofReal_one, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
      calc eLpNorm (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) sE volume
          ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm ρ 1 volume * eLpNorm h sE volume :=
            eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
              bump.integrable_normed.aestronglyMeasurable hm.aestronglyMeasurable hsE1
        _ ≤ 1 * 1 * eLpNorm h sE volume := by gcongr; exact hρ1.le
        _ = eLpNorm h sE volume := by rw [one_mul, one_mul]
    calc besselCapacity p s F
        ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM p sE
            (φ_tilde.postcompCLM Complex.ofRealCLM)‖ₑ ^ s := hcap_le
      _ = (ENNReal.ofReal c * eLpNorm (ψ : E → ℝ) sE volume) ^ s := by rw [hnorm_φ_tilde]
      _ ≤ (ENNReal.ofReal c * eLpNorm h sE volume) ^ s := by gcongr
      _ = ENNReal.ofReal c ^ s * eLpNorm h sE volume ^ s :=
          ENNReal.mul_rpow_of_nonneg _ _ hs0.le
      _ = ENNReal.ofReal (c ^ s) * ∫⁻ y : E, ENNReal.ofReal (h y) ^ s ∂volume := by
          rw [ENNReal.ofReal_rpow_of_nonneg hc_pos.le hs0.le, hI_eq]
  have hlim :
      Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((1 - (1 / ((n : ℝ) + 2)))⁻¹ ^ s) *
          ∫⁻ y : E, ENNReal.ofReal (h y) ^ s ∂volume)
        atTop (𝓝 (1 * ∫⁻ y : E, ENNReal.ofReal (h y) ^ s ∂volume)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hI_lt_top.ne)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.tendsto_ofReal ?_
    have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub_lim : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hε_lim
    have hinv_lim : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2))⁻¹) atTop (𝓝 1) := by
      simpa using hsub_lim.inv₀ one_ne_zero
    simpa using hinv_lim.rpow_const (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  refine ge_of_tendsto hlim (.of_forall fun n ↦ hstep (1 / ((n : ℝ) + 2)) (by positivity) ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_lt_one (by linarith)]
  linarith

end CapacityUpper

/-! ### 4. Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Concrete Riesz upper-bound witness on `ℝ³ = EuclideanSpace ℝ (Fin 3)` at order `s = 1`:
there exists `C > 0` and a point `z` with `‖z‖ = 1 / 2` such that
`0 < TauCeti.besselKernel 1 z ≤ C * ‖z‖ ^ (-2 : ℝ)`. -/
theorem besselKernel_le_rieszKernel_witness_fin3 :
    ∃ (C : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      0 < C ∧ ‖z‖ = 1 / 2 ∧
        0 < TauCeti.besselKernel 1 z ∧
        TauCeti.besselKernel 1 z ≤ C * ‖z‖ ^ (-2 : ℝ) := by
  have hlt : (1 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    simp
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.RealFracSobolev.besselKernel_le_rieszKernel (E := EuclideanSpace ℝ (Fin 3)) one_pos hlt
  let z : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hz_norm : ‖z‖ = 1 / 2 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single]
    norm_num
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    norm_num at hz_norm
  have hle := hC z hz_ne
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, show (1 : ℝ) - 3 = -2 by ring] at hle
  exact ⟨C, z, hC_pos, hz_norm, besselKernel_pos_of_ne_zero one_pos hz_ne, hle⟩

end Witnesses

end TauCeti.PDE
