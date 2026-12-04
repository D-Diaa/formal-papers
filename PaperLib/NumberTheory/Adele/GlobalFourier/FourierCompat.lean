/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Adele.GlobalFourier.Archimedean
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Archimedean Fourier Compatibility for Multiplicative Directional Derivatives

This module establishes the archimedean Fourier transform on `mixedSpace K` of a number field `K`
and proves its compatibility with the multiplicative directional derivative along `C¹` paths near
`t = 1`, under standard Lean axioms.

## Main definitions

* `PaperLib.NumberField.AdelicTheta.archFourierTransform`: the archimedean Fourier transform
  `f̂_Λ(x) = ∫ y, f y * ψ_Λ (x * y)` against a continuous `ℝ`-linear functional `Λ` and Lebesgue
  measure on `mixedSpace K`.

## Main results

* `PaperLib.NumberField.AdelicTheta.integrable_schwartz_mul_archAddChar` and
  `PaperLib.NumberField.AdelicTheta.archFourierTransform_comp_mul`: integrability for Schwartz
  functions and multiplicative change of variables under invertible scaling.
* `PaperLib.NumberField.AdelicTheta.phaseDiffQuot_norm_le` and
  `PaperLib.NumberField.AdelicTheta.tendsto_kernelDiffQuot`: uniform phase difference-quotient
  bounds and the pointwise kernel limit along differentiable paths near `t = 1`.
* `PaperLib.NumberField.AdelicTheta.tendsto_archFourier_diffQuot_eq_integral`: dominated
  convergence exchange for the archimedean Fourier difference quotient on `𝓢(mixedSpace K, ℂ)`.
* `archFourier_archDirectionalDeriv_eq_tendsto_of_hasCompactSupport` (in
  `PaperLib.NumberField.AdelicTheta`): Fourier--directional derivative compatibility on compactly
  supported Schwartz functions.
* `PaperLib.NumberField.AdelicTheta.continuous_archFourierTransform_eval` and
  `PaperLib.NumberField.AdelicTheta.continuous_archFourier_limitIntegral`: continuity of both
  functionals on `𝓢(mixedSpace K, ℂ)`.
* `PaperLib.NumberField.AdelicTheta.archFourier_archDirectionalDeriv_eq_integral`,
  `PaperLib.NumberField.AdelicTheta.archFourier_archDirectionalDeriv_eq_tendsto`, and
  `PaperLib.NumberField.AdelicTheta.archFourier_archDirectionalDeriv_zero`: full compatibility and
  Dirac evaluation at `0` on `𝓢(mixedSpace K, ℂ)` via density of compactly supported Schwartz
  functions.
* `PaperLib.NumberField.AdelicTheta.archFourier_powerPath_eq_tendsto` and
  `PaperLib.NumberField.AdelicTheta.archFourier_powerPath_zero`: specialization to coordinatewise
  archimedean power paths.

## References

* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics, vol. 186, Springer, New York, 1999. DOI: `10.1007/978-1-4757-3085-2`.
* A. Weil, *Basic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 144,
  Springer-Verlag, Berlin, 1967. DOI: `10.1007/978-1-4612-9834-2`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, Boca Raton, 2015.
  DOI: `10.1201/b19172`.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. **127** (2005), 519–595. DOI: `10.1215/s0012-7094-04-12734-4`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Measure NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open scoped NNReal Real SchwartzMap

namespace PaperLib.NumberField.AdelicTheta

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealFourierCompat
    {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsReal w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexFourierCompat
    {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsComplex w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

variable {K : Type*} [Field K] [NumberField K]

section ArchimedeanFourier

/-- The archimedean Fourier transform of `f : mixedSpace K → ℂ` against the unitary character
`ψ_Λ(u) = exp (2πi Λ(u))` and Lebesgue measure `volume`:
`f̂_Λ(x) = ∫ y : mixedSpace K, f y * archAddChar Λ (x * y)`. -/
@[expose] def archFourierTransform (Λ : mixedSpace K →L[ℝ] ℝ) (f : mixedSpace K → ℂ)
    (x : mixedSpace K) : ℂ :=
  ∫ y : mixedSpace K, f y * archAddChar Λ (x * y)

/-- Definitional formula for `archFourierTransform`. -/
theorem archFourierTransform_def (Λ : mixedSpace K →L[ℝ] ℝ) (f : mixedSpace K → ℂ)
    (x : mixedSpace K) :
    archFourierTransform Λ f x = ∫ y : mixedSpace K, f y * archAddChar Λ (x * y) := rfl

/-- Integrability of `y ↦ f y * archAddChar Λ (x * y)` for a Schwartz function `f`. -/
theorem integrable_schwartz_mul_archAddChar (Λ : mixedSpace K →L[ℝ] ℝ)
    (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    Integrable (fun y : mixedSpace K ↦ f y * archAddChar Λ (x * y)) := by
  refine f.integrable.norm.mono ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact (f.continuous.mul ((continuous_archAddChar Λ).comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [norm_mul, norm_archAddChar, mul_one, norm_norm]

/-- Change of variables in `archFourierTransform` under multiplication by an invertible
`g : mixedSpace K`:
`∫ y, f (g * y) * ψ_Λ(x * y) = |g|_∞⁻¹ * f̂_Λ(g_inv * x)`. -/
theorem archFourierTransform_comp_mul (Λ : mixedSpace K →L[ℝ] ℝ)
    (f : mixedSpace K → ℂ) {g g_inv : mixedSpace K}
    (hg : g * g_inv = 1) (hg_norm : mixedEmbedding.norm g ≠ 0) (x : mixedSpace K) :
    ∫ y : mixedSpace K, f (g * y) * archAddChar Λ (x * y) =
      ((mixedEmbedding.norm g)⁻¹ : ℝ) * archFourierTransform Λ f (g_inv * x) := by
  have hsub : ∀ y : mixedSpace K,
      f (g * y) * archAddChar Λ (x * y) =
        (fun z : mixedSpace K ↦ f z * archAddChar Λ ((g_inv * x) * z)) (g * y) := by
    intro y
    congr 2
    calc
      x * y = (1 : mixedSpace K) * (x * y) := (one_mul _).symm
      _ = (g * g_inv) * (x * y) := by rw [hg]
      _ = (g_inv * x) * (g * y) := by ring
  simp_rw [hsub]
  rw [NumberField.mixedEmbedding.integral_comp_mul_left
      (fun z ↦ f z * archAddChar Λ ((g_inv * x) * z)) hg_norm,
    Complex.real_smul, archFourierTransform_def]

/-- Helper: `t ↦ t - 1` maps the punctured neighborhood `𝓝[≠] 1` into `𝓝[≠] 0`. -/
private lemma tendsto_sub_one_nhdsWithin :
    Tendsto (fun t : ℝ ↦ t - 1) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ ↦ t - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_id.sub tendsto_const_nhds
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr ht

/-- Helper: differentiability of `t ↦ (mixedEmbedding.norm (γ t))⁻¹` at `t = 1`. -/
private lemma hasDerivAt_inv_norm_path {γ : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1) :
    HasDerivAt (fun t : ℝ ↦ (mixedEmbedding.norm (γ t))⁻¹) (-α) 1 := by
  have h1 : mixedEmbedding.norm (γ 1) = 1 := by
    rw [hγ1, map_one]
  have hne : mixedEmbedding.norm (γ 1) ≠ 0 := by rw [h1]; exact one_ne_zero
  have hinv := hnorm_deriv.inv hne
  rw [h1, one_pow, div_one] at hinv
  exact hinv

/-- Uniform phase difference-quotient bound along a path `γ : ℝ → mixedSpace K` differentiable
near `1` with `γ 1 = 1` and derivative `γ'` continuous at `1`: there exists `M ≥ 0` such that on
a punctured neighborhood of `1`,
`‖(ψ_Λ(γ(t⁻¹) * x * y) - ψ_Λ(x * y)) / (t - 1)‖ ≤ M * ‖x‖ * ‖y‖` for all `x, y : mixedSpace K`. -/
theorem phaseDiffQuot_norm_le (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ γ' : ℝ → mixedSpace K}
    (hγ1 : γ 1 = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1) :
    ∃ M ≥ 0, ∀ᶠ t in 𝓝[≠] (1 : ℝ),
      ∀ x y : mixedSpace K,
        ‖(archAddChar Λ (γ t⁻¹ * x * y) - archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ)‖ ≤
          M * ‖x‖ * ‖y‖ := by
  set B : ℝ := ‖γ' 1‖ + 1
  have hB : 0 ≤ B := by positivity
  have hγ'_bdd : ∀ᶠ u in 𝓝 (1 : ℝ), ‖γ' u‖ ≤ B := by
    have hlt : ‖γ' 1‖ < B := by dsimp only [B]; linarith
    filter_upwards [hγ'_cont.norm.eventually (gt_mem_nhds hlt)] with u hu
    exact hu.le
  have h_inv_tendsto : Tendsto (fun v : ℝ ↦ v⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [inv_one] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto
  have hgood : ∀ᶠ v in 𝓝 (1 : ℝ),
      (1 / 2 : ℝ) ≤ v ∧ HasDerivAt γ (γ' v⁻¹) v⁻¹ ∧ ‖γ' v⁻¹‖ ≤ B := by
    filter_upwards [lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1),
      h_inv_tendsto.eventually hγ_deriv, h_inv_tendsto.eventually hγ'_bdd] with v hv1 hv2 hv3
    exact ⟨hv1.le, hv2, hv3⟩
  rw [Metric.eventually_nhds_iff] at hgood
  obtain ⟨ε, hε_pos, hε⟩ := hgood
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hIcc_good : ∀ v ∈ Set.Icc (1 - δ) (1 + δ),
      (1 / 2 : ℝ) ≤ v ∧ HasDerivAt γ (γ' v⁻¹) v⁻¹ ∧ ‖γ' v⁻¹‖ ≤ B := by
    intro v hv
    apply hε
    rw [Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hv.1, hv.2]
  refine ⟨8 * Real.pi * ‖Λ‖ * B, by positivity, ?_⟩
  have hIcc_mem : Set.Icc (1 - δ) (1 + δ) ∈ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hIcc_mem, self_mem_nhdsWithin] with t ht ht1 x y
  let φ : ℝ → ℂ := fun v ↦ archAddChar Λ (γ v⁻¹ * x * y)
  let φ' : ℝ → ℂ := fun v ↦
    (2 * Real.pi * Complex.I) * φ v *
      ((Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) : ℝ) : ℂ)
  have hφ_deriv : ∀ v ∈ Set.Icc (1 - δ) (1 + δ), HasDerivAt φ (φ' v) v := by
    intro v hv
    obtain ⟨hv_half, hv_deriv, _⟩ := hIcc_good v hv
    have hv0 : v ≠ 0 := by linarith
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv0
    have hγinv : HasDerivAt (fun s : ℝ ↦ γ s⁻¹) ((-(v ^ 2)⁻¹ : ℝ) • γ' v⁻¹) v :=
      hv_deriv.scomp v hinv
    have hxy : HasDerivAt (fun s : ℝ ↦ γ s⁻¹ * x * y)
        ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) v := by
      let L : mixedSpace K →L[ℝ] mixedSpace K :=
        (mulBilinCLM.flip y).comp (mulBilinCLM.flip x)
      have h := L.hasFDerivAt.comp_hasDerivAt v hγinv
      have hL : ∀ z : mixedSpace K, L z = z * x * y := fun z ↦ by
        simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.flip_apply, mulBilinCLM_apply]
      have hfun : (L ∘ fun s : ℝ ↦ γ s⁻¹) = fun s : ℝ ↦ γ s⁻¹ * x * y :=
        funext fun s ↦ hL (γ s⁻¹)
      have hval : L ((-(v ^ 2)⁻¹ : ℝ) • γ' v⁻¹) = (-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y) := by
        rw [map_smul, hL]
      rwa [hfun, hval] at h
    have hΛ : HasDerivAt (fun s : ℝ ↦ Λ (γ s⁻¹ * x * y))
        (Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y))) v :=
      Λ.hasFDerivAt.comp_hasDerivAt v hxy
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (Λ (γ s⁻¹ * x * y) : ℂ))
        (2 * Real.pi * Complex.I *
          ((Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) : ℝ) : ℂ)) v :=
      hΛ.ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    have hexp := harg.cexp
    have hfun_eq : (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (Λ (γ s⁻¹ * x * y) : ℂ))) =
        φ := by
      funext s; exact (archAddChar_apply Λ (γ s⁻¹ * x * y)).symm
    have heq : φ' v = Complex.exp (2 * Real.pi * Complex.I * (Λ (γ v⁻¹ * x * y) : ℂ)) *
        (2 * Real.pi * Complex.I * ((Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) : ℝ) : ℂ)) := by
      dsimp only [φ', φ]
      rw [archAddChar_apply]
      ring
    rw [hfun_eq, ← heq] at hexp
    exact hexp
  have hφ'_bound : ∀ v ∈ Set.Icc (1 - δ) (1 + δ),
      ‖φ' v‖ ≤ 8 * Real.pi * ‖Λ‖ * B * ‖x‖ * ‖y‖ := by
    intro v hv
    obtain ⟨hv_half, _, hv_bdd⟩ := hIcc_good v hv
    have hv_pos : (0 : ℝ) < v := by linarith
    have hv2 : (v ^ 2)⁻¹ ≤ 4 := by
      have : (1 / 4 : ℝ) ≤ v ^ 2 := by nlinarith
      rw [inv_le_comm₀ (sq_pos_of_pos hv_pos) (by norm_num)]
      linarith
    have hnorm_φ : ‖φ v‖ = 1 := norm_archAddChar Λ _
    have hnorm_2piI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    have hnorm_Λ : ‖((Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) : ℝ) : ℂ)‖ ≤
        4 * ‖Λ‖ * B * ‖x‖ * ‖y‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg v))]
      have h1 : |Λ (γ' v⁻¹ * x * y)| ≤ ‖Λ‖ * ‖γ' v⁻¹ * x * y‖ := by
        simpa [Real.norm_eq_abs] using Λ.le_opNorm (γ' v⁻¹ * x * y)
      have h2 : ‖γ' v⁻¹ * x * y‖ ≤ B * ‖x‖ * ‖y‖ :=
        (norm_mul_le_mixedSpace _ _).trans <|
          mul_le_mul_of_nonneg_right
            ((norm_mul_le_mixedSpace _ _).trans
              (mul_le_mul_of_nonneg_right hv_bdd (norm_nonneg x)))
            (norm_nonneg y)
      calc
        (v ^ 2)⁻¹ * |Λ (γ' v⁻¹ * x * y)| ≤ 4 * (‖Λ‖ * (B * ‖x‖ * ‖y‖)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg Λ))
        _ = 4 * ‖Λ‖ * B * ‖x‖ * ‖y‖ := by ring
    calc
      ‖φ' v‖ = ‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖φ v‖ *
          ‖((Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) : ℝ) : ℂ)‖ := by
        simp [φ']
      _ = 2 * Real.pi * ‖((Λ ((-(v ^ 2)⁻¹ : ℝ) • (γ' v⁻¹ * x * y)) : ℝ) : ℂ)‖ := by
        rw [hnorm_2piI, hnorm_φ, mul_one]
      _ ≤ 2 * Real.pi * (4 * ‖Λ‖ * B * ‖x‖ * ‖y‖) := by gcongr
      _ = 8 * Real.pi * ‖Λ‖ * B * ‖x‖ * ‖y‖ := by ring
  have h1_mem : (1 : ℝ) ∈ Set.Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := φ') (s := Set.Icc (1 - δ) (1 + δ))
    (fun v hv ↦ (hφ_deriv v hv).hasDerivWithinAt)
    hφ'_bound (convex_Icc _ _) h1_mem ht
  have hφ1 : φ 1 = archAddChar Λ (x * y) := by simp [φ, hγ1]
  have hsub_ne : (t - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr ht1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hsub_ne)]
  have hmv' : ‖φ t - φ 1‖ ≤ (8 * Real.pi * ‖Λ‖ * B * ‖x‖ * ‖y‖) * |t - 1| := by
    simpa [Real.norm_eq_abs] using hmv
  rw [hφ1] at hmv'
  exact hmv'

/-- Pointwise limit of the kernel difference quotient as `t → 1` (`t ≠ 1`):
`(|γ(t)|_∞⁻¹ * ψ_Λ(γ(t⁻¹) * x * y) - ψ_Λ(x * y)) / (t - 1) →
ψ_Λ(x * y) * (-α - 2πi Λ(v * x * y))`. -/
theorem tendsto_kernelDiffQuot (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ : ℝ → mixedSpace K} {v : mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1) (hγ' : HasDerivAt γ v 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    (x y : mixedSpace K) :
    Tendsto
      (fun t : ℝ ↦
        (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y) -
          archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ))
      (𝓝 (archAddChar Λ (x * y) *
        (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (v * x * y) : ℂ)))) := by
  let g : ℝ → ℂ := fun t ↦ ((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y)
  have hnorm1 : mixedEmbedding.norm (γ 1) = 1 := by rw [hγ1, map_one mixedEmbedding.norm]
  have hg1 : g 1 = archAddChar Λ (x * y) := by simp [g, hγ1]
  have hnorm_inv : HasDerivAt (fun t : ℝ ↦ (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) : ℂ))
      (((-α : ℝ) : ℂ)) 1 :=
    (hasDerivAt_inv_norm_path hγ1 hnorm_deriv).ofReal_comp
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 : ℝ) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hγinv : HasDerivAt (fun t : ℝ ↦ γ t⁻¹) (-v) 1 := by
    have h := (by simpa using hγ' : HasDerivAt γ v (1 : ℝ)⁻¹).scomp 1 hinv
    have hfun : (γ ∘ fun t : ℝ ↦ t⁻¹) = fun t : ℝ ↦ γ t⁻¹ := rfl
    rw [hfun, neg_one_smul] at h
    exact h
  have hxy : HasDerivAt (fun t : ℝ ↦ γ t⁻¹ * x * y) (-(v * x * y)) 1 := by
    let L : mixedSpace K →L[ℝ] mixedSpace K :=
      (mulBilinCLM.flip y).comp (mulBilinCLM.flip x)
    have h := L.hasFDerivAt.comp_hasDerivAt 1 hγinv
    have hL : ∀ z : mixedSpace K, L z = z * x * y := fun z ↦ by
        simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.flip_apply, mulBilinCLM_apply]
    have hfun : (L ∘ fun s : ℝ ↦ γ s⁻¹) = fun s : ℝ ↦ γ s⁻¹ * x * y :=
      funext fun s ↦ hL (γ s⁻¹)
    have hval : L (-v) = -(v * x * y) := by rw [map_neg, hL]
    rwa [hfun, hval] at h
  have hψ : HasDerivAt (fun t : ℝ ↦ archAddChar Λ (γ t⁻¹ * x * y))
      (-(2 * Real.pi * Complex.I * (Λ (v * x * y) : ℂ)) * archAddChar Λ (x * y)) 1 := by
    have hΛC : HasDerivAt (fun t : ℝ ↦ (Λ (γ t⁻¹ * x * y) : ℂ))
        (-(Λ (v * x * y) : ℂ)) 1 := by
      have h := (Λ.hasFDerivAt.comp_hasDerivAt 1 hxy).ofReal_comp
      have hval : ((Λ (-(v * x * y)) : ℝ) : ℂ) = -(Λ (v * x * y) : ℂ) := by
        rw [map_neg, Complex.ofReal_neg]
      rwa [hval] at h
    have hexp := (hΛC.const_mul (2 * Real.pi * Complex.I)).cexp
    have h1 : γ (1 : ℝ)⁻¹ * x * y = x * y := by rw [inv_one, hγ1, one_mul]
    rw [h1] at hexp
    have hfun_eq : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (Λ (γ t⁻¹ * x * y) : ℂ))) =
        fun t : ℝ ↦ archAddChar Λ (γ t⁻¹ * x * y) := by
      funext t; exact (archAddChar_apply Λ (γ t⁻¹ * x * y)).symm
    have heq : -(2 * Real.pi * Complex.I * (Λ (v * x * y) : ℂ)) * archAddChar Λ (x * y) =
        Complex.exp (2 * Real.pi * Complex.I * (Λ (x * y) : ℂ)) *
          (2 * Real.pi * Complex.I * -(Λ (v * x * y) : ℂ)) := by
      rw [archAddChar_apply]
      ring
    rw [hfun_eq, ← heq] at hexp
    exact hexp
  have hg : HasDerivAt g
      (archAddChar Λ (x * y) *
        (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (v * x * y) : ℂ))) 1 := by
    have hmul := hnorm_inv.mul hψ
    have h1 : γ (1 : ℝ)⁻¹ * x * y = x * y := by rw [inv_one, hγ1, one_mul]
    rw [h1] at hmul
    convert hmul using 1
    simp only [hnorm1, inv_one, Complex.ofReal_one, one_mul]
    ring
  refine (hg.tendsto_slope_zero.comp tendsto_sub_one_nhdsWithin).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [Function.comp_apply, add_sub_cancel, Complex.real_smul, hg1, g]
  rw [div_eq_inv_mul, Complex.ofReal_inv]

/-- Dominated convergence exchange for the archimedean Fourier difference quotient on
`𝓢(mixedSpace K, ℂ)` along a path `γ` differentiable near `1` with `γ 1 = 1`, `γ'` continuous
at `1`, and `HasDerivAt (fun t ↦ mixedEmbedding.norm (γ t)) α 1`. -/
theorem tendsto_archFourier_diffQuot_eq_integral (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ γ' : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    Tendsto
      (fun t : ℝ ↦
        (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archFourierTransform Λ f (γ t⁻¹ * x) -
          archFourierTransform Λ f x) / ((t - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ))
      (𝓝 (∫ y : mixedSpace K,
        f y * archAddChar Λ (x * y) *
          (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (γ' 1 * x * y) : ℂ)))) := by
  obtain ⟨M, _, hM⟩ := phaseDiffQuot_norm_le Λ hγ1 hγ_deriv hγ'_cont
  have hnorm_inv_tendsto :
      Tendsto
        (fun t : ℝ ↦ ((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) : ℂ) - 1) / ((t - 1 : ℝ) : ℂ))
        (𝓝[≠] (1 : ℝ)) (𝓝 (((-α : ℝ) : ℂ))) := by
    have hnorm1 : mixedEmbedding.norm (γ 1) = 1 := by rw [hγ1, map_one mixedEmbedding.norm]
    have hd := (hasDerivAt_inv_norm_path hγ1 hnorm_deriv).ofReal_comp
    refine (hd.tendsto_slope_zero.comp tendsto_sub_one_nhdsWithin).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_apply, add_sub_cancel, Complex.real_smul, hnorm1, inv_one,
      Complex.ofReal_one]
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  set C : ℝ := |α| + 1
  have hC_ev : ∀ᶠ t in 𝓝[≠] (1 : ℝ),
      ‖((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) : ℂ) - 1) / ((t - 1 : ℝ) : ℂ)‖ ≤ C := by
    have hlt : ‖(((-α : ℝ) : ℂ))‖ < C := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
      dsimp only [C]
      linarith
    filter_upwards [hnorm_inv_tendsto.norm.eventually (gt_mem_nhds hlt)] with t ht
    exact ht.le
  have hrewrite : ∀ t : ℝ,
      (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archFourierTransform Λ f (γ t⁻¹ * x) -
        archFourierTransform Λ f x) / ((t - 1 : ℝ) : ℂ) =
      ∫ y : mixedSpace K,
        f y * ((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y) -
          archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ)) := by
    intro t
    have hi1 : Integrable (fun y : mixedSpace K ↦ f y * archAddChar Λ ((γ t⁻¹ * x) * y)) :=
      integrable_schwartz_mul_archAddChar Λ f (γ t⁻¹ * x)
    have hi2 : Integrable (fun y : mixedSpace K ↦ f y * archAddChar Λ (x * y)) :=
      integrable_schwartz_mul_archAddChar Λ f x
    rw [archFourierTransform_def, archFourierTransform_def,
      ← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2, ← integral_div]
    congr 1; funext y; ring
  simp_rw [hrewrite]
  let bound : mixedSpace K → ℝ := fun y ↦ (C + M * ‖x‖ * ‖y‖) * ‖f y‖
  have hbound_int : Integrable bound := by
    have h1 : Integrable (fun y : mixedSpace K ↦ C * ‖f y‖) := f.integrable.norm.const_mul C
    have h2 : Integrable (fun y : mixedSpace K ↦ (M * ‖x‖) * (‖y‖ * ‖f y‖)) := by
      have hpow : Integrable (fun y : mixedSpace K ↦ ‖y‖ ^ 1 * ‖f y‖) :=
        f.integrable_pow_mul volume 1
      simpa [pow_one] using hpow.const_mul (M * ‖x‖)
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun y ↦ by dsimp [bound]; ring)
  have hmeas : ∀ᶠ t in 𝓝[≠] (1 : ℝ),
      AEStronglyMeasurable
        (fun y : mixedSpace K ↦
          f y * ((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y) -
            archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ))) volume := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    exact (f.continuous.mul (((continuous_const.mul ((continuous_archAddChar Λ).comp
      (continuous_const.mul continuous_id))).sub
      ((continuous_archAddChar Λ).comp (continuous_const.mul continuous_id))).div_const
      _)).aestronglyMeasurable
  have hdom : ∀ᶠ t in 𝓝[≠] (1 : ℝ), ∀ᵐ y : mixedSpace K ∂volume,
      ‖f y * ((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y) -
        archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ))‖ ≤ bound y := by
    filter_upwards [hC_ev, hM, self_mem_nhdsWithin] with t hCt hMt ht1
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hsplit :
        (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y) -
            archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ) =
        (((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) : ℂ) - 1) / ((t - 1 : ℝ) : ℂ)) *
            archAddChar Λ (γ t⁻¹ * x * y) +
          (archAddChar Λ (γ t⁻¹ * x * y) - archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ) := by
      have hne : ((t - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht1)
      field_simp [hne]
      ring
    rw [norm_mul, hsplit]
    have htri :
        ‖(((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) : ℂ) - 1) / ((t - 1 : ℝ) : ℂ)) *
              archAddChar Λ (γ t⁻¹ * x * y) +
            (archAddChar Λ (γ t⁻¹ * x * y) - archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ)‖ ≤
          C + M * ‖x‖ * ‖y‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hMt x y))
      rw [norm_mul, norm_archAddChar, mul_one]
      exact hCt
    calc
      ‖f y‖ * _ ≤ ‖f y‖ * (C + M * ‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left htri (norm_nonneg _)
      _ = bound y := by dsimp [bound]; ring
  have hlim : ∀ᵐ y : mixedSpace K ∂volume,
      Tendsto
        (fun t : ℝ ↦
          f y * ((((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archAddChar Λ (γ t⁻¹ * x * y) -
            archAddChar Λ (x * y)) / ((t - 1 : ℝ) : ℂ)))
        (𝓝[≠] (1 : ℝ))
        (𝓝 (f y * archAddChar Λ (x * y) *
          (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (γ' 1 * x * y) : ℂ)))) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have h := (tendsto_kernelDiffQuot Λ hγ1 hγ_deriv.self_of_nhds hnorm_deriv x y).const_mul (f y)
    simpa [mul_assoc] using h
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim

/-- For a compactly supported Schwartz function `f`, the archimedean Fourier transform of
`archDirectionalDerivCLM (γ' 1) f` equals the limit of difference quotients of the Fourier
transform along any `C¹` path `γ` near `1` satisfying `γ 1 = 1` and `γ t * γ t⁻¹ = 1` near `1`. -/
theorem archFourier_archDirectionalDeriv_eq_tendsto_of_hasCompactSupport
    (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ γ' : ℝ → mixedSpace K}
    (hγ1 : γ 1 = 1)
    (hγ_mul_inv : ∀ᶠ t in 𝓝 (1 : ℝ), γ t * γ t⁻¹ = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (f : 𝓢(mixedSpace K, ℂ)) (hf_cpt : HasCompactSupport (f : mixedSpace K → ℂ))
    (x : mixedSpace K) :
    Tendsto
      (fun t : ℝ ↦
        (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archFourierTransform Λ f (γ t⁻¹ * x) -
          archFourierTransform Λ f x) / ((t - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ))
      (𝓝 (archFourierTransform Λ (archDirectionalDerivCLM (γ' 1) f) x)) := by
  classical
  set B' : ℝ := ‖γ' 1‖ + 1
  have hγ'_bdd : ∀ᶠ u in 𝓝 (1 : ℝ), ‖γ' u‖ ≤ B' := by
    have hlt : ‖γ' 1‖ < B' := by dsimp only [B']; linarith
    filter_upwards [hγ'_cont.norm.eventually (gt_mem_nhds hlt)] with u hu
    exact hu.le
  have h_inv_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [inv_one] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto
  have hgood : ∀ᶠ t in 𝓝 (1 : ℝ),
      (0 : ℝ) < t ∧ γ t * γ t⁻¹ = 1 ∧ HasDerivAt γ (γ' t) t ∧ ‖γ' t‖ ≤ B' ∧
        HasDerivAt γ (γ' t⁻¹) t⁻¹ := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1), hγ_mul_inv, hγ_deriv, hγ'_bdd,
      h_inv_tendsto.eventually hγ_deriv] with t ht0 hmul hd hbdd hdinv
    exact ⟨ht0, hmul, hd, hbdd, hdinv⟩
  rw [Metric.eventually_nhds_iff] at hgood
  obtain ⟨ε, hε_pos, hε⟩ := hgood
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by positivity
  let I : Set ℝ := Set.Icc (1 - δ) (1 + δ)
  have hI_good : ∀ t ∈ I,
      (0 : ℝ) < t ∧ γ t * γ t⁻¹ = 1 ∧ HasDerivAt γ (γ' t) t ∧ ‖γ' t‖ ≤ B' ∧
        HasDerivAt γ (γ' t⁻¹) t⁻¹ := by
    intro t ht
    apply hε
    rw [Real.dist_eq, abs_lt]
    have hδ_eq : δ = ε / 2 := rfl
    constructor <;> linarith [ht.1, ht.2, hδ_eq]
  have hI_mem : I ∈ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have hchange : ∀ t ∈ I,
      (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archFourierTransform Λ f (γ t⁻¹ * x) -
        archFourierTransform Λ f x) / ((t - 1 : ℝ) : ℂ) =
      ∫ y : mixedSpace K,
        ((f (γ t * y) - f y) / ((t - 1 : ℝ) : ℂ)) * archAddChar Λ (x * y) := by
    intro t ht
    obtain ⟨_, hmul, _, _, _⟩ := hI_good t ht
    have hunit : IsUnit (γ t) := isUnit_iff_exists_inv.mpr ⟨γ t⁻¹, hmul⟩
    have hnorm_ne : mixedEmbedding.norm (γ t) ≠ 0 :=
      TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp hunit
    have hcov := archFourierTransform_comp_mul Λ f hmul hnorm_ne x
    have hi1 : Integrable (fun y : mixedSpace K ↦ f (γ t * y) * archAddChar Λ (x * y)) := by
      let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mulLeftCLE hunit.unit) f
      simpa [g] using integrable_schwartz_mul_archAddChar Λ g x
    have hi2 : Integrable (fun y : mixedSpace K ↦ f y * archAddChar Λ (x * y)) :=
      integrable_schwartz_mul_archAddChar Λ f x
    rw [← hcov, archFourierTransform_def, ← integral_sub hi1 hi2, ← integral_div]
    congr 1; funext y; ring
  have hγinv_cont : ContinuousOn (fun t : ℝ ↦ γ t⁻¹) I := by
    intro t ht
    obtain ⟨ht0, _, _, _, hdinv⟩ := hI_good t ht
    exact (hdinv.continuousAt.comp (continuousAt_inv₀ ht0.ne')).continuousWithinAt
  let K_set : Set (mixedSpace K) :=
    (fun p : ℝ × mixedSpace K ↦ γ p.fst⁻¹ * p.snd) ''
      (I ×ˢ tsupport (f : mixedSpace K → ℂ))
  have hK_cpt : IsCompact K_set :=
    (isCompact_Icc.prod hf_cpt).image_of_continuousOn
      ((hγinv_cont.comp continuousOn_fst
        (fun _ (hp : _ ∈ I ×ˢ tsupport (f : mixedSpace K → ℂ)) ↦ hp.1)).mul
        (continuous_snd.continuousOn (s := I ×ˢ tsupport (f : mixedSpace K → ℂ))))
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : mixedSpace K)
  set D : ℝ := SchwartzMap.seminorm ℝ 0 1 f * B' * max R 0
  let bound : mixedSpace K → ℝ := K_set.indicator (fun _ ↦ D)
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := hK_cpt.measure_lt_top.ne)).integrable_indicator
      hK_cpt.isClosed.measurableSet
  refine Tendsto.congr' (by filter_upwards [hI_mem] with t ht using (hchange t ht).symm) ?_
  rw [archFourierTransform_def]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    exact ((((f.continuous.comp (continuous_const.mul continuous_id)).sub
      f.continuous).div_const _).mul
      ((continuous_archAddChar Λ).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [hI_mem, self_mem_nhdsWithin] with t ht ht1
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [norm_mul, norm_archAddChar, mul_one]
    dsimp only [bound]
    by_cases hyK : y ∈ K_set
    · rw [Set.indicator_of_mem hyK]
      have hyR : ‖y‖ ≤ max R 0 := by
        have hmem : y ∈ Metric.closedBall (0 : mixedSpace K) R := hR hyK
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left _ _)
      have hderiv : ∀ s ∈ I,
          HasDerivWithinAt (fun r : ℝ ↦ f (γ r * y))
            (fderiv ℝ (f : mixedSpace K → ℂ) (γ s * y) (γ' s * y)) I s := by
        intro s hs
        obtain ⟨_, _, hd_s, _, _⟩ := hI_good s hs
        exact (hasDerivAt_schwartz_comp_path hd_s f y).hasDerivWithinAt
      have hbd : ∀ s ∈ I,
          ‖fderiv ℝ (f : mixedSpace K → ℂ) (γ s * y) (γ' s * y)‖ ≤ D := by
        intro s hs
        obtain ⟨_, _, _, hbdd_s, _⟩ := hI_good s hs
        have h1 : ‖fderiv ℝ (f : mixedSpace K → ℂ) (γ s * y) (γ' s * y)‖ ≤
            ‖fderiv ℝ (f : mixedSpace K → ℂ) (γ s * y)‖ * ‖γ' s * y‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖fderiv ℝ (f : mixedSpace K → ℂ) (γ s * y)‖ ≤
            SchwartzMap.seminorm ℝ 0 1 f := by
          have := SchwartzMap.le_seminorm ℝ 0 1 f (γ s * y)
          simpa [norm_iteratedFDeriv_one] using this
        have h3 : ‖γ' s * y‖ ≤ B' * max R 0 :=
          (norm_mul_le_mixedSpace _ _).trans
            (mul_le_mul hbdd_s hyR (norm_nonneg y) (by positivity))
        rw [show D = SchwartzMap.seminorm ℝ 0 1 f * (B' * max R 0) by dsimp only [D]; ring]
        exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (apply_nonneg _ _))
      have h1_mem : (1 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbd (convex_Icc _ _) h1_mem ht
      have hmv' : ‖f (γ t * y) - f y‖ ≤ D * |t - 1| := by
        simpa [hγ1, Real.norm_eq_abs] using hmv
      have hsub_ne : (t - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr ht1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hsub_ne)]
      exact hmv'
    · rw [Set.indicator_of_notMem hyK]
      have hfy : f y = 0 := by
        by_contra hne
        apply hyK
        refine ⟨(1, y), ⟨⟨by linarith, by linarith⟩, subset_tsupport _ hne⟩, ?_⟩
        simp [hγ1]
      have hfγy : f (γ t * y) = 0 := by
        by_contra hne
        apply hyK
        refine ⟨(t, γ t * y), ⟨ht, subset_tsupport _ hne⟩, ?_⟩
        dsimp only
        obtain ⟨_, hmul_t, _, _, _⟩ := hI_good t ht
        rw [← mul_assoc, mul_comm (γ t⁻¹) (γ t), hmul_t, one_mul]
      simp [hfy, hfγy]
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hderiv := hasDerivAt_schwartz_comp_path_one hγ1 hγ_deriv.self_of_nhds f y
    have hquot : Tendsto (fun t : ℝ ↦ (f (γ t * y) - f y) / ((t - 1 : ℝ) : ℂ))
        (𝓝[≠] (1 : ℝ)) (𝓝 (archDirectionalDerivCLM (γ' 1) f y)) := by
      refine (hderiv.tendsto_slope_zero.comp tendsto_sub_one_nhdsWithin).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [Function.comp_apply, add_sub_cancel, hγ1, one_mul, Complex.real_smul]
      rw [div_eq_inv_mul, Complex.ofReal_inv]
    exact hquot.mul_const (archAddChar Λ (x * y))

/-- The evaluation map `f ↦ archFourierTransform Λ f x` is continuous on `𝓢(mixedSpace K, ℂ)`
for each fixed `x : mixedSpace K`. -/
theorem continuous_archFourierTransform_eval (Λ : mixedSpace K →L[ℝ] ℝ) (x : mixedSpace K) :
    Continuous (fun f : 𝓢(mixedSpace K, ℂ) ↦ archFourierTransform Λ f x) := by
  let L : 𝓢(mixedSpace K, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ archFourierTransform Λ f x
      map_add' := fun f g ↦ by
        simp only [archFourierTransform_def, add_apply, add_mul]
        exact integral_add (integrable_schwartz_mul_archAddChar Λ f x)
          (integrable_schwartz_mul_archAddChar Λ g x)
      map_smul' := fun c f ↦ by
        simp only [archFourierTransform_def, _root_.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  refine WithSeminorms.continuous_normedSpace_rng ℂ
    (schwartz_withSeminorms ℂ (mixedSpace K) ℂ) L ?_
  let p := Measure.integrablePower (volume : Measure (mixedSpace K))
  let C : ℝ := 2 ^ p * ∫ y : mixedSpace K, (1 + ‖y‖) ^ (-(p : ℝ))
  refine ⟨Finset.Iic (p, 0), ⟨2 * C, by positivity⟩, fun f ↦ ?_⟩
  change ‖L f‖ ≤
    (2 * C) * ((Finset.Iic (p, 0)).sup (schwartzSeminormFamily ℂ (mixedSpace K) ℂ)) f
  have hnorm_le : ‖L f‖ ≤ ∫ y : mixedSpace K, ‖f y‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_mul, norm_archAddChar, mul_one]
  have hint_le := f.integral_pow_mul_iteratedFDeriv_le (𝕜 := ℂ) (μ := volume) 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add] at hint_le
  refine hnorm_le.trans (hint_le.trans ?_)
  have hs0 : SchwartzMap.seminorm ℂ 0 0 f ≤
      ((Finset.Iic (p, 0)).sup (schwartzSeminormFamily ℂ (mixedSpace K) ℂ)) f :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (mixedSpace K) ℂ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le p, le_rfl⟩))) f
  have hsp : SchwartzMap.seminorm ℂ p 0 f ≤
      ((Finset.Iic (p, 0)).sup (schwartzSeminormFamily ℂ (mixedSpace K) ℂ)) f :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (mixedSpace K) ℂ)
      (Finset.mem_Iic.mpr (le_refl (p, 0)))) f
  have hC0 : 0 ≤ C := by positivity
  change C * (SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ p 0 f) ≤ _
  nlinarith

/-- The limiting integral functional
`f ↦ ∫ y, f y * ψ_Λ(x * y) * (-α - 2πi Λ(v * x * y))`
is continuous on `𝓢(mixedSpace K, ℂ)` for every fixed `α : ℝ` and `v, x : mixedSpace K`. -/
theorem continuous_archFourier_limitIntegral (Λ : mixedSpace K →L[ℝ] ℝ)
    (α : ℝ) (v x : mixedSpace K) :
    Continuous (fun f : 𝓢(mixedSpace K, ℂ) ↦
      ∫ y : mixedSpace K, f y * archAddChar Λ (x * y) *
        (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (v * x * y) : ℂ))) := by
  let w : mixedSpace K → ℂ := fun y ↦
    (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (v * x * y) : ℂ))
  have hw_le (y : mixedSpace K) : ‖w y‖ ≤ |α| + 2 * Real.pi * ‖Λ‖ * ‖v * x‖ * ‖y‖ := by
    dsimp [w]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp [Complex.norm_real]
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hΛ : |Λ (v * x * y)| ≤ ‖Λ‖ * ‖v * x * y‖ := by
        simpa [Real.norm_eq_abs] using Λ.le_opNorm (v * x * y)
      have hmul : ‖v * x * y‖ ≤ ‖v * x‖ * ‖y‖ := norm_mul_le_mixedSpace (v * x) y
      calc
        2 * Real.pi * |Λ (v * x * y)| ≤ 2 * Real.pi * (‖Λ‖ * (‖v * x‖ * ‖y‖)) := by
          gcongr
          exact hΛ.trans (mul_le_mul_of_nonneg_left hmul (norm_nonneg Λ))
        _ = 2 * Real.pi * ‖Λ‖ * ‖v * x‖ * ‖y‖ := by ring
  have hint_w (f : 𝓢(mixedSpace K, ℂ)) :
      Integrable (fun y : mixedSpace K ↦ f y * archAddChar Λ (x * y) * w y) := by
    have h1 : Integrable (fun y : mixedSpace K ↦ (|α| : ℝ) * ‖f y‖) :=
      f.integrable.norm.const_mul |α|
    have h2 : Integrable (fun y : mixedSpace K ↦
        (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (‖y‖ ^ 1 * ‖f y‖)) :=
      (f.integrable_pow_mul volume 1).const_mul _
    refine (h1.add h2).mono ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · have hw_cont : Continuous w := by
        dsimp [w]
        fun_prop
      exact ((f.continuous.mul ((continuous_archAddChar Λ).comp
        (continuous_const.mul continuous_id))).mul hw_cont).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_archAddChar, mul_one, Pi.add_apply]
      have hstep : ‖f y‖ * ‖w y‖ ≤ ‖f y‖ * (|α| + 2 * Real.pi * ‖Λ‖ * ‖v * x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (hw_le y) (norm_nonneg _)
      have hnn : 0 ≤ |α| * ‖f y‖ + 2 * Real.pi * ‖Λ‖ * ‖v * x‖ * (‖y‖ ^ 1 * ‖f y‖) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      linarith [show ‖y‖ ^ 1 = ‖y‖ from pow_one _]
  let L : 𝓢(mixedSpace K, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ y : mixedSpace K, f y * archAddChar Λ (x * y) * w y
      map_add' := fun f g ↦ by
        have h : (fun y ↦ (f + g) y * archAddChar Λ (x * y) * w y) =
            fun y ↦ f y * archAddChar Λ (x * y) * w y + g y * archAddChar Λ (x * y) * w y := by
          funext y; simp [add_mul]
        rw [h]
        exact integral_add (hint_w f) (hint_w g)
      map_smul' := fun c f ↦ by
        have h : (fun y ↦ (c • f) y * archAddChar Λ (x * y) * w y) =
            fun y ↦ c * (f y * archAddChar Λ (x * y) * w y) := by
          funext y; simp [mul_assoc]
        rw [h, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
  refine WithSeminorms.continuous_normedSpace_rng ℂ
    (schwartz_withSeminorms ℂ (mixedSpace K) ℂ) L ?_
  let p := Measure.integrablePower (volume : Measure (mixedSpace K))
  let C_int : ℝ := 2 ^ p * ∫ y : mixedSpace K, (1 + ‖y‖) ^ (-(p : ℝ))
  let K_const : ℝ := 2 * C_int * (|α| + 2 * Real.pi * ‖Λ‖ * ‖v * x‖)
  refine ⟨Finset.Iic (p + 1, 0), ⟨K_const, by positivity⟩, fun f ↦ ?_⟩
  let S_sup := ((Finset.Iic (p + 1, 0)).sup (schwartzSeminormFamily ℂ (mixedSpace K) ℂ)) f
  change ‖L f‖ ≤ K_const * S_sup
  have hle_sup : ∀ k ≤ p + 1, SchwartzMap.seminorm ℂ k 0 f ≤ S_sup := fun k hk ↦
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (mixedSpace K) ℂ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hk, le_rfl⟩))) f
  have h0 : ∫ y : mixedSpace K, ‖f y‖ ≤ 2 * C_int * S_sup := by
    have h := f.integral_pow_mul_iteratedFDeriv_le (𝕜 := ℂ) (μ := volume) 0 0
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add] at h
    have hs0 := hle_sup 0 (Nat.zero_le _)
    have hsp := hle_sup p (Nat.le_succ p)
    have hC0 : 0 ≤ C_int := by positivity
    dsimp only [C_int] at *
    nlinarith
  have h1 : ∫ y : mixedSpace K, ‖y‖ * ‖f y‖ ≤ 2 * C_int * S_sup := by
    have h := f.integral_pow_mul_iteratedFDeriv_le (𝕜 := ℂ) (μ := volume) 1 0
    simp only [pow_one, norm_iteratedFDeriv_zero] at h
    have hs0 := hle_sup 0 (Nat.zero_le _)
    have hs1p : SchwartzMap.seminorm ℂ (1 + p) 0 f ≤ S_sup := by
      rw [Nat.add_comm]; exact hle_sup (p + 1) le_rfl
    have hC0 : 0 ≤ C_int := by positivity
    dsimp only [C_int] at *
    nlinarith
  have hbound : ‖L f‖ ≤
      |α| * (∫ y : mixedSpace K, ‖f y‖) +
        (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (∫ y : mixedSpace K, ‖y‖ * ‖f y‖) := by
    have hint1 : Integrable (fun y : mixedSpace K ↦ |α| * ‖f y‖) :=
      f.integrable.norm.const_mul |α|
    have hint2 :
        Integrable (fun y : mixedSpace K ↦ (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (‖y‖ * ‖f y‖)) := by
      simpa [pow_one] using
        (f.integrable_pow_mul volume 1).const_mul (2 * Real.pi * ‖Λ‖ * ‖v * x‖)
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y : mixedSpace K,
        ‖f y * archAddChar Λ (x * y) * w y‖ ≤
          |α| * ‖f y‖ + (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (‖y‖ * ‖f y‖) := by
      intro y
      rw [norm_mul, norm_mul, norm_archAddChar, mul_one]
      have hstep := mul_le_mul_of_nonneg_left (hw_le y) (norm_nonneg (f y))
      linarith
    calc
      ∫ y : mixedSpace K, ‖f y * archAddChar Λ (x * y) * w y‖ ≤
          ∫ y : mixedSpace K, (|α| * ‖f y‖ + (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (‖y‖ * ‖f y‖)) :=
        integral_mono (hint_w f).norm (hint1.add hint2) hpt
      _ = (∫ y : mixedSpace K, |α| * ‖f y‖) +
            ∫ y : mixedSpace K, (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (‖y‖ * ‖f y‖) :=
        integral_add hint1 hint2
      _ = |α| * (∫ y : mixedSpace K, ‖f y‖) +
            (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (∫ y : mixedSpace K, ‖y‖ * ‖f y‖) := by
        rw [integral_const_mul, integral_const_mul]
  calc
    ‖L f‖ ≤ |α| * (2 * C_int * S_sup) + (2 * Real.pi * ‖Λ‖ * ‖v * x‖) * (2 * C_int * S_sup) :=
      hbound.trans (add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg α))
        (mul_le_mul_of_nonneg_left h1 (by positivity)))
    _ = K_const * S_sup := by dsimp [K_const]; ring

/-- Global archimedean integral identity for every `f : 𝓢(mixedSpace K, ℂ)`:
`(∂_{γ'(1)} f)̂_Λ(x) = ∫ y, f y * ψ_Λ(x * y) * (-α - 2πi Λ(γ'(1) * x * y))`. -/
theorem archFourier_archDirectionalDeriv_eq_integral (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ γ' : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hγ_mul_inv : ∀ᶠ t in 𝓝 (1 : ℝ), γ t * γ t⁻¹ = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    archFourierTransform Λ (archDirectionalDerivCLM (γ' 1) f) x =
      ∫ y : mixedSpace K,
        f y * archAddChar Λ (x * y) *
          (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (γ' 1 * x * y) : ℂ)) := by
  let lhs : 𝓢(mixedSpace K, ℂ) → ℂ := fun g ↦
    archFourierTransform Λ (archDirectionalDerivCLM (γ' 1) g) x
  let rhs : 𝓢(mixedSpace K, ℂ) → ℂ := fun g ↦
    ∫ y : mixedSpace K,
      g y * archAddChar Λ (x * y) *
        (((-α : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (Λ (γ' 1 * x * y) : ℂ))
  have hlhs_cont : Continuous lhs :=
    (continuous_archFourierTransform_eval Λ x).comp (archDirectionalDerivCLM (γ' 1)).continuous
  have hrhs_cont : Continuous rhs :=
    continuous_archFourier_limitIntegral Λ α (γ' 1) x
  have hagree :
      Set.EqOn lhs rhs {g : 𝓢(mixedSpace K, ℂ) | HasCompactSupport (g : mixedSpace K → ℂ)} := by
    intro g hg
    have h1 := archFourier_archDirectionalDeriv_eq_tendsto_of_hasCompactSupport
      Λ hγ1 hγ_mul_inv hγ_deriv hγ'_cont g hg x
    have h2 := tendsto_archFourier_diffQuot_eq_integral
      Λ hγ1 hγ_deriv hγ'_cont hnorm_deriv g x
    exact tendsto_nhds_unique h1 h2
  have heq : lhs = rhs :=
    hlhs_cont.ext_on SchwartzMap.dense_hasCompactSupport hrhs_cont hagree
  exact congrFun heq f

/-- Full archimedean Fourier--directional derivative compatibility theorem: for every
`f : 𝓢(mixedSpace K, ℂ)` and `x : mixedSpace K`,
`(|γ(t)|_∞⁻¹ * f̂_Λ(γ(t⁻¹) * x) - f̂_Λ(x)) / (t - 1) → (∂_{γ'(1)} f)̂_Λ(x)` as `t → 1`, `t ≠ 1`. -/
theorem archFourier_archDirectionalDeriv_eq_tendsto (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ γ' : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hγ_mul_inv : ∀ᶠ t in 𝓝 (1 : ℝ), γ t * γ t⁻¹ = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    Tendsto
      (fun t : ℝ ↦
        (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * archFourierTransform Λ f (γ t⁻¹ * x) -
          archFourierTransform Λ f x) / ((t - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ))
      (𝓝 (archFourierTransform Λ (archDirectionalDerivCLM (γ' 1) f) x)) := by
  have htend := tendsto_archFourier_diffQuot_eq_integral
    Λ hγ1 hγ_deriv hγ'_cont hnorm_deriv f x
  rwa [← archFourier_archDirectionalDeriv_eq_integral Λ hγ1 hγ_mul_inv hγ_deriv hγ'_cont
    hnorm_deriv f x] at htend

/-- Archimedean Dirac evaluation at `0` of the Fourier transform:
`(∂_{γ'(1)} f)̂_Λ(0) = -α * f̂_Λ(0)`. -/
theorem archFourier_archDirectionalDeriv_zero (Λ : mixedSpace K →L[ℝ] ℝ)
    {γ γ' : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hγ_mul_inv : ∀ᶠ t in 𝓝 (1 : ℝ), γ t * γ t⁻¹ = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    (f : 𝓢(mixedSpace K, ℂ)) :
    archFourierTransform Λ (archDirectionalDerivCLM (γ' 1) f) 0 =
      ((-α : ℝ) : ℂ) * archFourierTransform Λ f 0 := by
  rw [archFourier_archDirectionalDeriv_eq_integral Λ hγ1 hγ_mul_inv hγ_deriv hγ'_cont
    hnorm_deriv f 0]
  simp only [mul_zero, zero_mul, map_zero, Complex.ofReal_zero, sub_zero, archAddChar_apply,
    Complex.exp_zero, mul_one, archFourierTransform_def]
  rw [← integral_const_mul]
  congr 1; funext y; ring

/-- Helper: derivative of `t ↦ mixedEmbedding.norm (archPowerPath c t)` at `t = 1`. -/
private lemma hasDerivAt_norm_archPowerPath_one (c : InfinitePlace K → ℝ) :
    HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (archPowerPath c t))
      (archPowerPathExponent c) 1 := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ archPowerPathExponent c)
      (archPowerPathExponent c) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := archPowerPathExponent c)
      (Or.inl one_ne_zero)
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
  exact mixedEmbedding_norm_archPowerPath c ht

/-- Specialization of `archFourier_archDirectionalDeriv_eq_tendsto` to the coordinatewise
archimedean power path `archPowerPath c` and `standardArchTrace K`. -/
theorem archFourier_powerPath_eq_tendsto (c : InfinitePlace K → ℝ)
    (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    Tendsto
      (fun t : ℝ ↦
        (((mixedEmbedding.norm (archPowerPath c t))⁻¹ : ℝ) *
            archFourierTransform (standardArchTrace K) f (archPowerPath c t⁻¹ * x) -
          archFourierTransform (standardArchTrace K) f x) / ((t - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ))
      (𝓝 (archFourierTransform (standardArchTrace K)
        (archDirectionalDerivCLM (archPowerPathDerivAtOne c) f) x)) := by
  let γ' : ℝ → mixedSpace K := fun u ↦
    (fun w : {w : InfinitePlace K // IsReal w} ↦ c w.val * u ^ (c w.val - 1),
     fun w : {w : InfinitePlace K // IsComplex w} ↦
       ((c w.val * u ^ (c w.val - 1) : ℝ) : ℂ))
  have hmul : ∀ᶠ t in 𝓝 (1 : ℝ), archPowerPath c t * archPowerPath c t⁻¹ = 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact archPowerPath_inv c ht
  have hderiv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt (archPowerPath c) (γ' u) u := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with u hu
    exact hasDerivAt_archPowerPath c hu
  have hcont : ContinuousAt γ' 1 :=
    (continuousOn_archPowerPath_deriv c).continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hmain := archFourier_archDirectionalDeriv_eq_tendsto (standardArchTrace K)
    (archPowerPath_one c) hmul hderiv hcont (hasDerivAt_norm_archPowerPath_one c) f x
  have h1 : γ' 1 = archPowerPathDerivAtOne c := by
    ext w <;> simp [γ']
  rwa [h1] at hmain

/-- Specialization of the archimedean Dirac evaluation at `0` to `archPowerPath c`:
`(∂_{γ_c} f)̂_∞(0) = -(∑_{w ∣ ∞} m_w c_w) * f̂_∞(0)`. -/
theorem archFourier_powerPath_zero (c : InfinitePlace K → ℝ) (f : 𝓢(mixedSpace K, ℂ)) :
    archFourierTransform (standardArchTrace K)
      (archDirectionalDerivCLM (archPowerPathDerivAtOne c) f) 0 =
      ((-archPowerPathExponent c : ℝ) : ℂ) *
        archFourierTransform (standardArchTrace K) f 0 := by
  let γ' : ℝ → mixedSpace K := fun u ↦
    (fun w : {w : InfinitePlace K // IsReal w} ↦ c w.val * u ^ (c w.val - 1),
     fun w : {w : InfinitePlace K // IsComplex w} ↦
       ((c w.val * u ^ (c w.val - 1) : ℝ) : ℂ))
  have hmul : ∀ᶠ t in 𝓝 (1 : ℝ), archPowerPath c t * archPowerPath c t⁻¹ = 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact archPowerPath_inv c ht
  have hderiv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt (archPowerPath c) (γ' u) u := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with u hu
    exact hasDerivAt_archPowerPath c hu
  have hcont : ContinuousAt γ' 1 :=
    (continuousOn_archPowerPath_deriv c).continuousAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hmain := archFourier_archDirectionalDeriv_zero (standardArchTrace K)
    (archPowerPath_one c) hmul hderiv hcont (hasDerivAt_norm_archPowerPath_one c) f
  have h1 : γ' 1 = archPowerPathDerivAtOne c := by
    ext w <;> simp [γ']
  rwa [h1] at hmain

end ArchimedeanFourier

end PaperLib.NumberField.AdelicTheta
