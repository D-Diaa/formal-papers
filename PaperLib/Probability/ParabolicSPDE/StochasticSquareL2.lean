module

public import PaperLib.Probability.ParabolicSPDE.ParabolicFeffermanStein
public import PaperLib.Probability.ParabolicSPDE.StochasticHalfKernel

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Stochastic Half-Kernel Square-Function Operators: Smooth `Lᵖ` and Laplacian `L²` Bounds

This module defines the `ℓ²`-valued space-time square-function operators for the stochastic
half-order Bessel–heat kernel `N_u = N_u^{(0)} + N_u^{(1)}` from `StochasticHalfKernel` and
proves:

1. **Smooth part `Lᵖ` bound (`p ≥ 2`)** (`lintegral_eStochasticSmoothSquareOp_rpow_le`): sharp
   constant `T^{p/2}` via Cauchy–Schwarz in space, Tonelli, and Hölder on `(0, T) × ℝ^d`.
2. **Laplacian part `L²` bound** (`lintegral_sq_eStochasticLapSquareOp_le`): sharp constant `1/2`
   (independent of `d` and `T`) via spatial Plancherel and Tonelli.
3. **Measurability, `eLpNorm` representation, and `Lᵖ` convolution integrability helpers** used
   by `StochasticKernelLp` for the `BMO_par` and Fefferman–Stein interpolation estimates.

## Main declarations

* `ProbabilityTheory.seqL2ENorm`
* `ProbabilityTheory.eKernelSquareOp`
* `ProbabilityTheory.eStochasticSmoothSquareOp`
* `ProbabilityTheory.eStochasticLapSquareOp`
* `ProbabilityTheory.eStochasticSquareOp`
* `ProbabilityTheory.lintegral_eStochasticSmoothSquareOp_rpow_le`
* `ProbabilityTheory.lintegral_sq_eStochasticLapSquareOp_le`
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Convolution ENNReal FourierTransform NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: `ℓ²` sequence norm and kernel square-function operators -/

section SquareOpDefs

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Pointwise `ℓ²(ℕ)` extended norm of a sequence of space-time fields. -/
noncomputable def seqL2ENorm (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (∑' k : ℕ, ‖H k z‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)

theorem seqL2ENorm_def (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    seqL2ENorm H z = (∑' k : ℕ, ‖H k z‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := rfl

@[simp] theorem seqL2ENorm_zero (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    seqL2ENorm (fun _ _ => (0 : ℝ)) z = 0 := by
  simp [seqL2ENorm]

theorem seqL2ENorm_indicator_of_mem {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ S) :
    seqL2ENorm (fun k => S.indicator (H k)) z = seqL2ENorm H z := by
  simp only [seqL2ENorm, Set.indicator_of_mem hz]

theorem seqL2ENorm_indicator_of_notMem {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∉ S) :
    seqL2ENorm (fun k => S.indicator (H k)) z = 0 := by
  simp [seqL2ENorm, hz]

theorem seqL2ENorm_rpow_two (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    seqL2ENorm H z ^ (2 : ℝ) = ∑' k : ℕ, ‖H k z‖ₑ ^ (2 : ℝ) := by
  rw [seqL2ENorm, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

theorem seqL2ENorm_rpow (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    seqL2ENorm H z ^ p = (∑' k : ℕ, ‖H k z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  rw [seqL2ENorm, ← ENNReal.rpow_mul, inv_mul_eq_div]

theorem enorm_le_seqL2ENorm (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖H k z‖ₑ ≤ seqL2ENorm H z := by
  have hle : ‖H k z‖ₑ ^ (2 : ℝ) ≤ ∑' j : ℕ, ‖H j z‖ₑ ^ (2 : ℝ) :=
    le_tsum (fun j => ‖H j z‖ₑ ^ (2 : ℝ)) k
  have h1 := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at h1

theorem measurable_seqL2ENorm {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, Measurable (H k)) :
    Measurable (seqL2ENorm H) :=
  (Measurable.tsum fun k => ((hH k).eNorm).pow_const (2 : ℝ)).pow_const _

theorem aemeasurable_seqL2ENorm {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, AEStronglyMeasurable (H k) volume) :
    AEMeasurable (seqL2ENorm H) volume :=
  (AEMeasurable.tsum fun k => ((hH k).eNorm).pow_const (2 : ℝ)).pow_const _

theorem seqL2ENorm_congr_ae {H₁ H₂ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ k, H₁ k =ᵐ[volume] H₂ k) :
    seqL2ENorm H₁ =ᵐ[volume] seqL2ENorm H₂ := by
  have hall : ∀ᵐ z ∂volume, ∀ k : ℕ, H₁ k z = H₂ k z := ae_all_iff.2 h
  filter_upwards [hall] with z hz
  simp only [seqL2ENorm, hz]

/-- General space-time `L²((0, T); ℓ²(ℕ))` square-function operator associated to a spatial kernel
family `K : ℝ → ℝ^d → ℝ`. -/
noncomputable def eKernelSquareOp (K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (∫⁻ u in Ioo (0 : ℝ) T, ∑' k : ℕ,
    ‖∫ y : EuclideanSpace ℝ (Fin d), K u y * H k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)

theorem eKernelSquareOp_def (K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eKernelSquareOp K T H z =
      (∫⁻ u in Ioo (0 : ℝ) T, ∑' k : ℕ,
        ‖∫ y : EuclideanSpace ℝ (Fin d), K u y * H k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)) ^
          ((2 : ℝ)⁻¹) := rfl

@[simp] theorem eKernelSquareOp_zero (K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eKernelSquareOp K T (fun _ _ => (0 : ℝ)) z = 0 := by
  simp [eKernelSquareOp]

theorem eKernelSquareOp_rpow_two (K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eKernelSquareOp K T H z ^ (2 : ℝ) =
      ∫⁻ u in Ioo (0 : ℝ) T, ∑' k : ℕ,
        ‖∫ y : EuclideanSpace ℝ (Fin d), K u y * H k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) := by
  rw [eKernelSquareOp, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

theorem eKernelSquareOp_rpow (K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    eKernelSquareOp K T H z ^ p =
      (∫⁻ u in Ioo (0 : ℝ) T, ∑' k : ℕ,
        ‖∫ y : EuclideanSpace ℝ (Fin d), K u y * H k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  rw [eKernelSquareOp, ← ENNReal.rpow_mul, inv_mul_eq_div]

/-- Smooth-kernel stochastic square function (`K = stochasticSmoothKernel d`). -/
noncomputable def eStochasticSmoothSquareOp (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  eKernelSquareOp (stochasticSmoothKernel d) T H z

theorem eStochasticSmoothSquareOp_def (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eStochasticSmoothSquareOp d T H z = eKernelSquareOp (stochasticSmoothKernel d) T H z := rfl

@[simp] theorem eStochasticSmoothSquareOp_zero (d : ℕ) (T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eStochasticSmoothSquareOp d T (fun _ _ => (0 : ℝ)) z = 0 :=
  eKernelSquareOp_zero _ _ _

/-- Laplacian-kernel stochastic square function (`K = stochasticLapKernel d`). -/
noncomputable def eStochasticLapSquareOp (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  eKernelSquareOp (stochasticLapKernel d) T H z

theorem eStochasticLapSquareOp_def (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eStochasticLapSquareOp d T H z = eKernelSquareOp (stochasticLapKernel d) T H z := rfl

@[simp] theorem eStochasticLapSquareOp_zero (d : ℕ) (T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eStochasticLapSquareOp d T (fun _ _ => (0 : ℝ)) z = 0 :=
  eKernelSquareOp_zero _ _ _

/-- Full stochastic half-kernel square function (`K = stochasticHalfKernel d`). -/
noncomputable def eStochasticSquareOp (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  eKernelSquareOp (stochasticHalfKernel d) T H z

theorem eStochasticSquareOp_def (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eStochasticSquareOp d T H z = eKernelSquareOp (stochasticHalfKernel d) T H z := rfl

@[simp] theorem eStochasticSquareOp_zero (d : ℕ) (T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eStochasticSquareOp d T (fun _ _ => (0 : ℝ)) z = 0 :=
  eKernelSquareOp_zero _ _ _

lemma measurable_spatialConvSlice {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K))
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ =>
      ∫ y : EuclideanSpace ℝ (Fin d), K p.2 y * F (p.1.1 - p.2, p.1.2 - y)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm : Measurable (fun q : ((ℝ × E) × ℝ) × E =>
      K q.1.2 q.2 * F (q.1.1.1 - q.1.2, q.1.1.2 - q.2)) := by
    have h1 : Measurable (fun q : ((ℝ × E) × ℝ) × E => K q.1.2 q.2) :=
      hK.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)
    have h2 : Measurable (fun q : ((ℝ × E) × ℝ) × E =>
        F (q.1.1.1 - q.1.2, q.1.1.2 - q.2)) :=
      hF.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub measurable_snd))
    exact h1.mul h2
  exact (hm.stronglyMeasurable.integral_prod_right).measurable

theorem measurable_eKernelSquareOp {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) (T : ℝ)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ k, Measurable (H k)) :
    Measurable (eKernelSquareOp K T H) := by
  have hsum : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ =>
      ∑' k : ℕ, ‖∫ y : EuclideanSpace ℝ (Fin d),
        K p.2 y * H k (p.1.1 - p.2, p.1.2 - y)‖ₑ ^ (2 : ℝ)) :=
    Measurable.tsum fun k =>
      ((measurable_spatialConvSlice hK (hH k)).eNorm).pow_const (2 : ℝ)
  exact (hsum.lintegral_prod_right').pow_const _

/-- A null set `N ⊆ ℝ × ℝ^d` is avoided by `(z.1 - u, z.2 - y)` for a.e. `z`, a.e. `u ∈ (0, T)`,
and a.e. `y ∈ ℝ^d`. -/
lemma ae_ae_ae_notMem_of_measure_zero {T : ℝ}
    {N : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hNm : MeasurableSet N) (hN : volume N = 0) :
    ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ u : ℝ ∂(volume.restrict (Ioo (0 : ℝ) T)),
        ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume, (z.1 - u, z.2 - y) ∉ N := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hm : Measurable (fun p : (ℝ × E) × (ℝ × E) =>
      N.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 - p.2)) :=
    (measurable_const.indicator hNm).comp (measurable_fst.sub measurable_snd)
  have hzero : ∫⁻ z : ℝ × E, ∫⁻ q : ℝ × E,
      N.indicator (fun _ => (1 : ℝ≥0∞)) (z - q) ∂(μT.prod volume) ∂volume = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hinner : ∀ q : ℝ × E,
        ∫⁻ z : ℝ × E, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - q) ∂volume = 0 := fun q => by
      rw [lintegral_sub_right_eq_self (N.indicator fun _ => (1 : ℝ≥0∞)) q,
        lintegral_indicator_const hNm, hN, mul_zero]
    simp [hinner]
  have hae1 : ∀ᵐ z : ℝ × E ∂volume,
      ∫⁻ q : ℝ × E, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - q) ∂(μT.prod volume) = 0 :=
    (lintegral_eq_zero_iff (hm.lintegral_prod_right')).1 hzero
  filter_upwards [hae1] with z hz
  change ∫⁻ q : ℝ × E, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - q) ∂(μT.prod volume) = 0 at hz
  have hmz : Measurable (fun q : ℝ × E => N.indicator (fun _ => (1 : ℝ≥0∞)) (z - q)) :=
    (measurable_const.indicator hNm).comp (measurable_const.sub measurable_id)
  rw [lintegral_prod _ hmz.aemeasurable] at hz
  have hae2 : ∀ᵐ u : ℝ ∂μT,
      ∫⁻ y : E, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - (u, y)) ∂volume = 0 :=
    (lintegral_eq_zero_iff (hmz.lintegral_prod_right')).1 hz
  filter_upwards [hae2] with u hu
  have hmu : Measurable (fun y : E => N.indicator (fun _ => (1 : ℝ≥0∞)) (z - (u, y))) :=
    hmz.comp (measurable_const.prodMk measurable_id)
  have hae3 := (lintegral_eq_zero_iff hmu).1 hu
  filter_upwards [hae3] with y hy
  intro hmem
  change N.indicator (fun _ => (1 : ℝ≥0∞)) (z - (u, y)) = 0 at hy
  rw [Set.indicator_of_mem (show z - (u, y) ∈ N from hmem)] at hy
  exact one_ne_zero hy

theorem eKernelSquareOp_congr_ae (K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    {H₁ H₂ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ k, H₁ k =ᵐ[volume] H₂ k) :
    eKernelSquareOp K T H₁ =ᵐ[volume] eKernelSquareOp K T H₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsingle : ∀ k : ℕ, ∀ᵐ z : ℝ × E ∂volume,
      ∀ᵐ u : ℝ ∂(volume.restrict (Ioo (0 : ℝ) T)),
        ∫ y : E, K u y * H₁ k (z.1 - u, z.2 - y) =
          ∫ y : E, K u y * H₂ k (z.1 - u, z.2 - y) := fun k => by
    obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 (h k))
    filter_upwards [ae_ae_ae_notMem_of_measure_zero (T := T) hNm hN] with z hz
    filter_upwards [hz] with u hu
    refine integral_congr_ae ?_
    filter_upwards [hu] with y hy
    have heq : H₁ k (z.1 - u, z.2 - y) = H₂ k (z.1 - u, z.2 - y) := by
      by_contra hne
      exact hy (hsub hne)
    rw [heq]
  filter_upwards [ae_all_iff.2 hsingle] with z hz
  have hu : ∀ᵐ u : ℝ ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ k : ℕ, ∫ y : E, K u y * H₁ k (z.1 - u, z.2 - y) =
        ∫ y : E, K u y * H₂ k (z.1 - u, z.2 - y) := ae_all_iff.2 hz
  simp only [eKernelSquareOp]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hu] with u hu'
  refine tsum_congr fun k => ?_
  rw [hu' k]

theorem aemeasurable_eKernelSquareOp {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) (T : ℝ)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, AEStronglyMeasurable (H k) volume) :
    AEMeasurable (eKernelSquareOp K T H) volume := by
  let H' : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun k => (hH k).mk (H k)
  have hm : Measurable (eKernelSquareOp K T H') :=
    measurable_eKernelSquareOp hK T fun k => (hH k).stronglyMeasurable_mk.measurable
  exact hm.aemeasurable.congr (eKernelSquareOp_congr_ae K T fun k => (hH k).ae_eq_mk.symm)

/-- Pointwise `eLpNorm` representation of `eKernelSquareOp` on `(Ioo 0 T) × ℕ`. -/
lemma eKernelSquareOp_eq_eLpNorm {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) (T : ℝ)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ k, Measurable (H k))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    eKernelSquareOp K T H z =
      eLpNorm (fun p : ℝ × ℕ =>
        ∫ y : EuclideanSpace ℝ (Fin d), K p.1 y * H p.2 (z.1 - p.1, z.2 - y))
        2 ((volume.restrict (Ioo (0 : ℝ) T)).prod Measure.count) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure (ℝ × ℕ) := (volume.restrict (Ioo (0 : ℝ) T)).prod Measure.count
  have hmeas : Measurable (fun p : ℝ × ℕ => ∫ y : E, K p.1 y * H p.2 (z.1 - p.1, z.2 - y)) := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact (measurable_spatialConvSlice hK (hH k)).comp (measurable_const.prodMk measurable_id)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmeas.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    lintegral_prod _ (hmeas.eNorm.pow_const (2 : ℝ)).aemeasurable]
  simp_rw [lintegral_count]
  rfl

/-- Convolution integrability for a.e. `(z, u)` when `K u ∈ L¹(ℝ^d)` for all `u ∈ (0, T)` and
`F ∈ Lᵖ(ℝ × ℝ^d)` (`2 ≤ p`). -/
lemma ae_ae_integrable_kernel_mul_sub {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) {T p : ℝ} (hp : 2 ≤ p)
    (hKint : ∀ u ∈ Ioo (0 : ℝ) T, Integrable (K u) volume)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F)
    (hFp : ∫⁻ z, ‖F z‖ₑ ^ p ∂volume < ∞) :
    ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ u : ℝ ∂(volume.restrict (Ioo (0 : ℝ) T)),
        Integrable (fun y : EuclideanSpace ℝ (Fin d) => K u y * F (z.1 - u, z.2 - y)) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.2 ⟨hp1, by
    simp only [q]
    have hne : p ≠ 0 := hp0.ne'
    have hne1 : p - 1 ≠ 0 := sub_ne_zero.2 hp1.ne'
    field_simp; ring⟩
  have hq0 : 0 < q := hconj.symm.pos
  have hprod_m : Measurable (fun w : ((ℝ × E) × ℝ) × E =>
      ‖K w.1.2 w.2‖ₑ * ‖F (w.1.1.1 - w.1.2, w.1.1.2 - w.2)‖ₑ) :=
    ((hK.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)).eNorm).mul
      ((hF.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub measurable_snd))).eNorm)
  have hI_m : Measurable (fun w : (ℝ × E) × ℝ =>
      ∫⁻ y : E, ‖K w.2 y‖ₑ * ‖F (w.1.1 - w.2, w.1.2 - y)‖ₑ ∂volume) :=
    hprod_m.lintegral_prod_right'
  have hslice_ae : ∀ u ∈ Ioo (0 : ℝ) T, ∀ᵐ z : ℝ × E ∂volume,
      ∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ∂volume < ∞ := fun u hu => by
    have hKu_fin : ∫⁻ y : E, ‖K u y‖ₑ ∂volume < ∞ := (hKint u hu).2
    have hKu_m : Measurable (K u) := hK.comp (measurable_const.prodMk measurable_id)
    have hpt : ∀ z : ℝ × E,
        (∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ∂volume) ^ p ≤
          (∫⁻ y : E, ‖K u y‖ₑ ∂volume) ^ (p / q) *
            ∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ^ p ∂volume := fun z => by
      have hrew : ∀ y : E,
          ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ =
            (‖K u y‖ₑ ^ (1 / p) * ‖F (z.1 - u, z.2 - y)‖ₑ) * ‖K u y‖ₑ ^ (1 / q) := fun y => by
        rw [mul_right_comm,
          ← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q)
            (one_div_nonneg.2 hp0.le) (one_div_nonneg.2 hq0.le),
          one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      simp_rw [hrew]
      have hf1 : AEMeasurable (fun y : E =>
          ‖K u y‖ₑ ^ (1 / p) * ‖F (z.1 - u, z.2 - y)‖ₑ) volume :=
        ((hKu_m.eNorm.pow_const _).mul
          ((hF.comp (measurable_const.prodMk
            (measurable_const.sub measurable_id))).eNorm)).aemeasurable
      have hg1 : AEMeasurable (fun y : E => ‖K u y‖ₑ ^ (1 / q)) volume :=
        (hKu_m.eNorm.pow_const _).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf1 hg1
      simp only [Pi.mul_apply] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div, mul_comm] at hpow
      refine hpow.trans_eq ?_
      congr 1
      · congr 1
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      · refine lintegral_congr fun y => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hint_fin : ∫⁻ z : ℝ × E,
        (∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ∂volume) ^ p ∂volume < ∞ := by
      have hm2 : Measurable (fun r : (ℝ × E) × E =>
          ‖K u r.2‖ₑ * ‖F (r.1.1 - u, r.1.2 - r.2)‖ₑ ^ p) :=
        (hKu_m.comp measurable_snd).eNorm.mul
          ((hF.comp (((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
            ((measurable_snd.comp measurable_fst).sub measurable_snd))).eNorm.pow_const p)
      calc ∫⁻ z : ℝ × E, (∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ∂volume) ^ p ∂volume
          ≤ ∫⁻ z : ℝ × E, (∫⁻ y : E, ‖K u y‖ₑ ∂volume) ^ (p / q) *
              ∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ^ p ∂volume ∂volume :=
            lintegral_mono hpt
        _ = (∫⁻ y : E, ‖K u y‖ₑ ∂volume) ^ (p / q) *
              ∫⁻ y : E, ‖K u y‖ₑ *
                ∫⁻ z : ℝ × E, ‖F (z.1 - u, z.2 - y)‖ₑ ^ p ∂volume ∂volume := by
            rw [lintegral_const_mul _ hm2.lintegral_prod_right',
              lintegral_lintegral_swap hm2.aemeasurable]
            congr 1
            refine lintegral_congr fun y => ?_
            dsimp only
            exact lintegral_const_mul _ ((hF.comp
              ((measurable_fst.sub measurable_const).prodMk
                (measurable_snd.sub measurable_const))).eNorm.pow_const p)
        _ = (∫⁻ y : E, ‖K u y‖ₑ ∂volume) ^ (p / q) *
              ((∫⁻ y : E, ‖K u y‖ₑ ∂volume) * ∫⁻ z : ℝ × E, ‖F z‖ₑ ^ p ∂volume) := by
            congr 1
            have htrans : ∀ y : E,
                ∫⁻ z : ℝ × E, ‖F (z.1 - u, z.2 - y)‖ₑ ^ p ∂volume =
                  ∫⁻ z : ℝ × E, ‖F z‖ₑ ^ p ∂volume := fun y =>
              lintegral_sub_right_eq_self (fun z : ℝ × E => ‖F z‖ₑ ^ p) (u, y)
            simp_rw [htrans]
            rw [lintegral_mul_const _ hKu_m.eNorm]
        _ < ∞ := ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKu_fin.ne)
            (ENNReal.mul_lt_top hKu_fin hFp)
    filter_upwards [ae_lt_top ((hI_m.comp (measurable_id.prodMk measurable_const)).pow_const p)
      hint_fin.ne] with z hz
    dsimp only [Function.comp_apply, id_eq] at hz
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hz
    exact hz.false
  set S : Set ((ℝ × E) × ℝ) := {w | ∫⁻ y : E, ‖K w.2 y‖ₑ * ‖F (w.1.1 - w.2, w.1.2 - y)‖ₑ = ∞}
  have hSm : MeasurableSet S := measurableSet_eq_fun hI_m measurable_const
  have hS0 : (volume.prod μT) S = 0 := by
    have h0 : ∫⁻ u : ℝ, ∫⁻ z : ℝ × E, S.indicator (fun _ => (1 : ℝ≥0∞)) (z, u) ∂volume ∂μT = 0 := by
      refine lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
        ((measurable_const.indicator hSm).comp measurable_swap)) |>.2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine (lintegral_eq_zero_iff ((measurable_const.indicator hSm).comp
        (measurable_id.prodMk measurable_const))).2 ?_
      filter_upwards [hslice_ae u hu] with z hz
      have hnm : (z, u) ∉ S := hz.ne
      simp [Set.indicator_of_notMem hnm]
    have hSm_ae : AEMeasurable (Function.uncurry fun (z : ℝ × E) (u : ℝ) =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) (z, u)) (volume.prod μT) :=
      (measurable_const.indicator hSm).aemeasurable
    rw [← lintegral_lintegral_swap hSm_ae,
      ← lintegral_prod _ (measurable_const.indicator hSm).aemeasurable,
      lintegral_indicator_const hSm, one_mul] at h0
    exact h0
  have hae_prod : ∀ᵐ w : (ℝ × E) × ℝ ∂(volume.prod μT), w ∉ S := by
    rw [ae_iff]; simpa using hS0
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with z hz
  filter_upwards [hz] with u hu
  have hfin : ∫⁻ y : E, ‖K u y‖ₑ * ‖F (z.1 - u, z.2 - y)‖ₑ ∂volume < ∞ :=
    lt_top_iff_ne_top.2 hu
  have hmeas_y : Measurable (fun y : E => K u y * F (z.1 - u, z.2 - y)) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul
      (hF.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))
  refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [eNorm_mul] using hfin

end SquareOpDefs

/-! ### Section 2: Smooth-part `Lᵖ` bound (`p ≥ 2`, sharp constant `T^{p/2}`) -/

section SmoothSquareLp

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- **Sharp `Lᵖ` (`p ≥ 2`) bound for the smooth stochastic square function `N_u^{(0)}`**:
`∫⁻ z, eStochasticSmoothSquareOp d T H z ^ p ≤ T^{p/2} * ∫⁻ z, seqL2ENorm H z ^ p`. -/
theorem lintegral_eStochasticSmoothSquareOp_rpow_le (d : ℕ) {T p : ℝ} (hT : 0 < T) (hp : 2 ≤ p)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, AEStronglyMeasurable (H k) volume) :
    ∫⁻ z, eStochasticSmoothSquareOp d T H z ^ p ∂volume ≤
      ENNReal.ofReal (T ^ (p / 2)) * ∫⁻ z, seqL2ENorm H z ^ p ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let H' : ℕ → ℝ × E → ℝ := fun k => (hH k).mk (H k)
  have hH'm : ∀ k, Measurable (H' k) := fun k => (hH k).stronglyMeasurable_mk.measurable
  have hHeq : ∀ k, H k =ᵐ[volume] H' k := fun k => (hH k).ae_eq_mk
  have hcongr1 : (fun z => eStochasticSmoothSquareOp d T H z ^ p) =ᵐ[volume]
      (fun z => eStochasticSmoothSquareOp d T H' z ^ p) :=
    (eKernelSquareOp_congr_ae (stochasticSmoothKernel d) T hHeq).mono fun z hz => by
      simp only [eStochasticSmoothSquareOp, hz]
  have hcongr2 : (fun z => seqL2ENorm H z ^ p) =ᵐ[volume] (fun z => seqL2ENorm H' z ^ p) :=
    (seqL2ENorm_congr_ae hHeq).mono fun z hz => by simp only [hz]
  rw [lintegral_congr_ae hcongr1, lintegral_congr_ae hcongr2]
  set μT : Measure (ℝ × E) := (volume.restrict (Ioo (0 : ℝ) T)).prod volume
  set N : ℝ × E → ℝ≥0∞ := fun q => ENNReal.ofReal (stochasticSmoothKernel d q.1 q.2)
  have hNm : Measurable N :=
    ENNReal.measurable_ofReal.comp (measurable_stochasticSmoothKernel_uncurry d)
  have hSm : Measurable (seqL2ENorm H') := measurable_seqL2ENorm hH'm
  have hN_mass : ∫⁻ q : ℝ × E, N q ∂μT = ENNReal.ofReal T := by
    rw [lintegral_prod _ hNm.aemeasurable]
    have hinner : ∀ u ∈ Ioo (0 : ℝ) T, ∫⁻ y : E, N (u, y) ∂volume = 1 := fun u hu => by
      have hu0 : 0 < u := hu.1
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stochasticSmoothKernel hu0)
          (.of_forall fun y => stochasticSmoothKernel_nonneg u y),
        integral_stochasticSmoothKernel hu0, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_const, one_mul,
      Real.volume_Ioo, sub_zero]
  have hpt2 : ∀ z : ℝ × E,
      eStochasticSmoothSquareOp d T H' z ^ (2 : ℝ) ≤
        ∫⁻ q : ℝ × E, N q * seqL2ENorm H' (z - q) ^ (2 : ℝ) ∂μT := fun z => by
    have hprod_eq : ∫⁻ q : ℝ × E, N q * seqL2ENorm H' (z - q) ^ (2 : ℝ) ∂μT =
        ∫⁻ u in Ioo (0 : ℝ) T, ∫⁻ y : E, N (u, y) * seqL2ENorm H' (z - (u, y)) ^ (2 : ℝ) ∂volume :=
      lintegral_prod (fun q : ℝ × E => N q * seqL2ENorm H' (z - q) ^ (2 : ℝ))
        (hNm.mul ((hSm.comp (measurable_const.sub measurable_id)).pow_const (2 : ℝ))).aemeasurable
    rw [eStochasticSmoothSquareOp, eKernelSquareOp_rpow_two, hprod_eq]
    refine setLIntegral_mono' (μ := volume) measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hNu_m : Measurable (fun y : E => N (u, y)) :=
      hNm.comp (measurable_const.prodMk measurable_id)
    have hNu_int : ∫⁻ y : E, N (u, y) ∂volume = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stochasticSmoothKernel hu0)
          (.of_forall fun y => stochasticSmoothKernel_nonneg u y),
        integral_stochasticSmoothKernel hu0, ENNReal.ofReal_one]
    have hk_le : ∀ k : ℕ,
        ‖∫ y : E, stochasticSmoothKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ y : E, N (u, y) * ‖H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) ∂volume := fun k => by
      have h1 : ‖∫ y : E, stochasticSmoothKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ≤
          ∫⁻ y : E, N (u, y) * ‖H' k (z.1 - u, z.2 - y)‖ₑ ∂volume := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
        rw [eNorm_mul, Real.eNorm_eq_ofReal (stochasticSmoothKernel_nonneg u y)]
      have hrew : ∀ y : E, N (u, y) * ‖H' k (z.1 - u, z.2 - y)‖ₑ =
          (N (u, y) ^ (1 / 2 : ℝ)) * (N (u, y) ^ (1 / 2 : ℝ) * ‖H' k (z.1 - u, z.2 - y)‖ₑ) :=
        fun y => by
          rw [← mul_assoc,
            ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by positivity) (by positivity),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (hNu_m.pow_const (1 / 2 : ℝ)).aemeasurable
        ((hNu_m.pow_const (1 / 2 : ℝ)).mul
          ((hH'm k).comp ((measurable_const (a := z.1 - u)).prodMk
            ((measurable_const (a := z.2)).sub measurable_id))).eNorm).aemeasurable
      simp only [Pi.mul_apply] at hcs
      have hsq := ENNReal.rpow_le_rpow (h1.trans ((lintegral_congr hrew).trans_le hcs)) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      refine hsq.trans_eq ?_
      have hl : ∫⁻ y : E, (N (u, y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂volume = 1 := by
        simp_rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        exact hNu_int
      rw [hl, one_mul]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      rfl
    calc ∑' k : ℕ, ‖∫ y : E, stochasticSmoothKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)
        ≤ ∑' k : ℕ, ∫⁻ y : E, N (u, y) * ‖H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) ∂volume :=
          tsum_le_tsum hk_le
      _ = ∫⁻ y : E, ∑' k : ℕ, N (u, y) * ‖H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) ∂volume :=
          (lintegral_tsum fun k =>
            (hNu_m.mul (((hH'm k).comp (measurable_const.prodMk
              (measurable_const.sub measurable_id))).eNorm.pow_const (2 : ℝ))).aemeasurable).symm
      _ = ∫⁻ y : E, N (u, y) * seqL2ENorm H' (z - (u, y)) ^ (2 : ℝ) ∂volume := by
          refine lintegral_congr fun y => ?_
          rw [ENNReal.tsum_mul_left, seqL2ENorm_rpow_two]
          rfl
  rcases hp.eq_or_lt with rfl | hp2
  · rw [div_self two_ne_zero, Real.rpow_one]
    have hprod_m : Measurable (fun r : (ℝ × E) × (ℝ × E) =>
        N r.2 * seqL2ENorm H' (r.1 - r.2) ^ (2 : ℝ)) :=
      (hNm.comp measurable_snd).mul
        ((hSm.comp (measurable_fst.sub measurable_snd)).pow_const (2 : ℝ))
    calc ∫⁻ z : ℝ × E, eStochasticSmoothSquareOp d T H' z ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ z : ℝ × E, ∫⁻ q : ℝ × E, N q * seqL2ENorm H' (z - q) ^ (2 : ℝ) ∂μT ∂volume :=
          lintegral_mono hpt2
      _ = ∫⁻ q : ℝ × E, N q * ∫⁻ z : ℝ × E, seqL2ENorm H' (z - q) ^ (2 : ℝ) ∂volume ∂μT := by
          rw [lintegral_lintegral_swap hprod_m.aemeasurable]
          refine lintegral_congr fun q => ?_
          exact lintegral_const_mul _ ((hSm.comp (measurable_id.sub measurable_const)).pow_const _)
      _ = ENNReal.ofReal T * ∫⁻ z : ℝ × E, seqL2ENorm H' z ^ (2 : ℝ) ∂volume := by
          have htr : ∀ q : ℝ × E, ∫⁻ z : ℝ × E, seqL2ENorm H' (z - q) ^ (2 : ℝ) ∂volume =
              ∫⁻ z : ℝ × E, seqL2ENorm H' z ^ (2 : ℝ) ∂volume := fun q =>
            lintegral_sub_right_eq_self (fun z => seqL2ENorm H' z ^ (2 : ℝ)) q
          simp_rw [htr]
          rw [lintegral_mul_const _ hNm, hN_mass]
  · set r : ℝ := p / 2
    have hr1 : 1 < r := by simp [r]; linarith
    have hr0 : 0 < r := by linarith
    set r' : ℝ := r / (r - 1)
    have hconj : Real.HolderConjugate r r' := Real.holderConjugate_iff.2 ⟨hr1, by
      simp only [r']
      have hne : r ≠ 0 := hr0.ne'
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.2 hr1.ne'
      field_simp; ring⟩
    have hr'0 : 0 < r' := hconj.symm.pos
    have hpt_p : ∀ z : ℝ × E,
        eStochasticSmoothSquareOp d T H' z ^ p ≤
          ENNReal.ofReal T ^ (r / r') *
            ∫⁻ q : ℝ × E, N q * seqL2ENorm H' (z - q) ^ p ∂μT := fun z => by
      have hpow : eStochasticSmoothSquareOp d T H' z ^ p =
          (eStochasticSmoothSquareOp d T H' z ^ (2 : ℝ)) ^ r := by
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * r = p by simp [r]; ring]
      rw [hpow]
      have h1 := ENNReal.rpow_le_rpow (hpt2 z) hr0.le
      have hrew : ∀ q : ℝ × E, N q * seqL2ENorm H' (z - q) ^ (2 : ℝ) =
          (N q ^ (1 / r) * seqL2ENorm H' (z - q) ^ (2 : ℝ)) * N q ^ (1 / r') := fun q => by
        rw [mul_right_comm,
          ← ENNReal.rpow_add_of_nonneg (1 / r) (1 / r')
            (one_div_nonneg.2 hr0.le) (one_div_nonneg.2 hr'0.le),
          one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μT hconj
        ((hNm.pow_const (1 / r)).mul
          ((hSm.comp ((measurable_const (a := z)).sub measurable_id)).pow_const
            (2 : ℝ))).aemeasurable
        (hNm.pow_const (1 / r')).aemeasurable
      simp only [Pi.mul_apply] at hhold
      refine h1.trans ((ENNReal.rpow_le_rpow
          ((lintegral_congr hrew).trans_le hhold) hr0.le).trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr0.ne', ENNReal.rpow_one, one_div_mul_eq_div, mul_comm]
      congr 1
      · congr 1
        refine (lintegral_congr fun q => ?_).trans hN_mass
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr'0.ne', ENNReal.rpow_one]
      · refine lintegral_congr fun q => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
          show (2 : ℝ) * r = p by simp [r]; ring]
        rfl
    have hprod_m : Measurable (fun w : (ℝ × E) × (ℝ × E) =>
        N w.2 * seqL2ENorm H' (w.1 - w.2) ^ p) :=
      (hNm.comp measurable_snd).mul ((hSm.comp (measurable_fst.sub measurable_snd)).pow_const p)
    calc ∫⁻ z : ℝ × E, eStochasticSmoothSquareOp d T H' z ^ p ∂volume
        ≤ ∫⁻ z : ℝ × E, ENNReal.ofReal T ^ (r / r') *
            ∫⁻ q : ℝ × E, N q * seqL2ENorm H' (z - q) ^ p ∂μT ∂volume :=
          lintegral_mono hpt_p
      _ = ENNReal.ofReal T ^ (r / r') *
            ∫⁻ q : ℝ × E, N q * ∫⁻ z : ℝ × E, seqL2ENorm H' (z - q) ^ p ∂volume ∂μT := by
          rw [lintegral_const_mul _ hprod_m.lintegral_prod_right',
            lintegral_lintegral_swap hprod_m.aemeasurable]
          congr 1
          refine lintegral_congr fun q => ?_
          dsimp only
          exact lintegral_const_mul _ ((hSm.comp (measurable_id.sub measurable_const)).pow_const p)
      _ = (ENNReal.ofReal T ^ (r / r') * ENNReal.ofReal T) *
            ∫⁻ z : ℝ × E, seqL2ENorm H' z ^ p ∂volume := by
          have htr : ∀ q : ℝ × E, ∫⁻ z : ℝ × E, seqL2ENorm H' (z - q) ^ p ∂volume =
              ∫⁻ z : ℝ × E, seqL2ENorm H' z ^ p ∂volume := fun q =>
            lintegral_sub_right_eq_self (fun z => seqL2ENorm H' z ^ p) q
          simp_rw [htr]
          rw [lintegral_mul_const _ hNm, hN_mass, mul_assoc]
      _ = ENNReal.ofReal (T ^ (p / 2)) * ∫⁻ z : ℝ × E, seqL2ENorm H' z ^ p ∂volume := by
          congr 1
          have hexp : r / r' + 1 = r := by
            have := hconj.inv_add_inv_eq_one
            have hne : r ≠ 0 := hr0.ne'
            have hne' : r' ≠ 0 := hr'0.ne'
            field_simp at this ⊢
            linarith
          have hTpow : ENNReal.ofReal T ^ (r / r') * ENNReal.ofReal T =
              ENNReal.ofReal T ^ (r / r' + 1) := by
            rw [ENNReal.rpow_add_of_nonneg (r / r') 1 (div_nonneg hr0.le hr'0.le) zero_le_one,
              ENNReal.rpow_one]
          rw [hTpow, hexp, ENNReal.ofReal_rpow_of_pos hT]

end SmoothSquareLp

/-! ### Section 3: Laplacian-part `L²` Plancherel bound (sharp constant `1/2`) -/

section LapSquareL2

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

private lemma lintegral_sq_eq_lintegral_sq_fourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ ξ : E, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) ∂volume := by
  have hp := hf1.eLpNorm_fourier_two_eq hf2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf1.memLp_fourier_two hf2).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf2.aestronglyMeasurable, ENNReal.toReal_ofNat] at hp
  have hsq := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) hp.symm
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_one] at hsq

lemma rpow_liminf_eq {u : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) :
    (liminf u atTop) ^ c = liminf (fun n => u n ^ c) atTop :=
  (ENNReal.monotone_rpow_of_nonneg hc.le).map_liminf_of_continuousAt u
    (ENNReal.continuous_rpow_const.continuousAt)

/-- Spatial Plancherel `L²` bound for `N_u^{(1)}` on `L¹(ℝ^d) ∩ L²(ℝ^d)`. -/
private lemma lintegral_Ioo_conv_stochasticLapKernel_sq_le_of_integrable
    (d : ℕ) {T : ℝ} (_hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ u in Ioo (0 : ℝ) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖∫ y : EuclideanSpace ℝ (Fin d), stochasticLapKernel d u y * g (x - y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g x‖ₑ ^ (2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let gc : E → ℂ := fun x => (g x : ℂ)
  have hgc1 : Integrable gc volume := hg1.ofReal
  have hgc2 : MemLp gc 2 volume := by
    rw [memLp_iff]
    have hgcm : AEStronglyMeasurable gc volume :=
      (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable
    have := hg2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgcm,
      ENNReal.toReal_ofNat]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofNat] at this
    simpa only [gc, ← ofReal_norm, Complex.norm_real] using this
  have hgc_cont : Continuous (𝓕 gc) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgc1
  have hslice : ∀ u ∈ Ioo (0 : ℝ) T,
      ∫⁻ x : E, ‖∫ y : E, stochasticLapKernel d u y * g (x - y)‖ₑ ^ (2 : ℝ) =
        ∫⁻ ξ : E,
          ENNReal.ofReal ((4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) *
            Real.exp (-(8 * π ^ 2 * u * ‖ξ‖ ^ 2))) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) := fun u hu => by
    have hu0 : 0 < u := hu.1
    let Ku : E → ℝ := stochasticLapKernel d u
    let Kuc : E → ℂ := fun x => (Ku x : ℂ)
    have hKu1 : Integrable Ku volume := integrable_stochasticLapKernel hu0
    have hKuc1 : Integrable Kuc volume := hKu1.ofReal
    let hc : E → ℂ := Kuc ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gc
    have hconv_eq : ∀ x : E,
        ((∫ y : E, Ku y * g (x - y) : ℝ) : ℂ) = hc x := fun x => by
      simp only [hc, convolution, ContinuousLinearMap.mul_apply', Kuc, gc,
        ← integral_complex_ofReal, Complex.ofReal_mul]
    have hhc1 : Integrable hc volume := by
      have hconv_r : Integrable (Ku ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) volume :=
        hKu1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg1
      refine hconv_r.ofReal.congr (.of_forall fun x => ?_)
      simpa [convolution_lsmul, smul_eq_mul] using hconv_eq x
    have hhc2 : MemLp hc 2 volume := by
      have hconv_m : AEStronglyMeasurable (Ku ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) volume :=
        (hKu1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg1).aestronglyMeasurable
      have hbd := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
        hKu1.aestronglyMeasurable hg2.aestronglyMeasurable one_le_two
      have hlt : eLpNorm (Ku ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 2 volume < ∞ :=
        hbd.trans_lt (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.2 hKu1).eLpNorm_lt_top)
          hg2.eLpNorm_lt_top)
      have hme : MemLp (fun x =>
          ((Ku ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x : ℂ)) 2 volume := by
        rw [memLp_iff,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hconv_m),
          ENNReal.toReal_ofNat]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hconv_m,
          ENNReal.toReal_ofNat] at hlt
        simpa only [← ofReal_norm, Complex.norm_real] using hlt
      refine hme.ae_eq (.of_forall fun x => ?_)
      simpa [convolution_lsmul, smul_eq_mul] using hconv_eq x
    have hpl := lintegral_sq_eq_lintegral_sq_fourier hhc1 hhc2
    have hreal : ∫⁻ x : E, ‖∫ y : E, Ku y * g (x - y)‖ₑ ^ (2 : ℝ) =
        ∫⁻ x : E, ‖hc x‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun x => ?_
      rw [← hconv_eq x, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    rw [hreal, hpl]
    refine lintegral_congr fun ξ => ?_
    rw [Real.fourier_mul_convolution_eq hKuc1 hgc1, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    congr 1
    rw [fourier_stochasticLapKernel hu0 ξ, ← ofReal_norm, Complex.norm_real]
    set a : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have ha0 : 0 ≤ a := by positivity
    have h1a : 0 < 1 + a := by linarith
    have hnn : 0 ≤ a * (1 + a) ^ (-1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) := by
      positivity
    rw [Real.norm_of_nonneg hnn, ENNReal.ofReal_rpow_of_nonneg hnn zero_le_two]
    congr 1
    rw [Real.rpow_two, mul_pow, mul_pow, ← Real.rpow_natCast ((1 + a) ^ (-1 / 2 : ℝ)),
      ← Real.rpow_mul h1a.le, show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      ← Real.exp_nat_mul]
    rw [div_eq_mul_inv]
    congr 2
    push_cast
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice]
  have hf_meas : Measurable (fun p : ℝ × E =>
      ENNReal.ofReal ((4 * π ^ 2 * ‖p.2‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖p.2‖ ^ 2) *
        Real.exp (-(8 * π ^ 2 * p.1 * ‖p.2‖ ^ 2))) * ‖𝓕 gc p.2‖ₑ ^ (2 : ℝ)) := by
    have hm1 : Measurable (fun p : ℝ × E =>
        (4 * π ^ 2 * ‖p.2‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖p.2‖ ^ 2) *
          Real.exp (-(8 * π ^ 2 * p.1 * ‖p.2‖ ^ 2))) := by
      have hc : Continuous (fun p : ℝ × E =>
          (4 * π ^ 2 * ‖p.2‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖p.2‖ ^ 2) *
            Real.exp (-(8 * π ^ 2 * p.1 * ‖p.2‖ ^ 2))) := by
        refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity)
          (by fun_prop)
      exact hc.measurable
    have hm2 : Measurable (fun p : ℝ × E => ‖𝓕 gc p.2‖ₑ ^ (2 : ℝ)) :=
      (hgc_cont.comp continuous_snd).measurable.eNorm.pow_const _
    exact (ENNReal.measurable_ofReal.comp hm1).mul hm2
  rw [lintegral_lintegral_swap hf_meas.aemeasurable]
  have hfreq : ∀ ξ : E,
      ∫⁻ u in Ioo (0 : ℝ) T,
          ENNReal.ofReal ((4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) *
            Real.exp (-(8 * π ^ 2 * u * ‖ξ‖ ^ 2))) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (1 / 2) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) := fun ξ => by
    have hmul : ∫⁻ u in Ioo (0 : ℝ) T,
          ENNReal.ofReal ((4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) *
            Real.exp (-(8 * π ^ 2 * u * ‖ξ‖ ^ 2))) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) =
        (∫⁻ u in Ioo (0 : ℝ) T,
          ENNReal.ofReal ((4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) *
            Real.exp (-(8 * π ^ 2 * u * ‖ξ‖ ^ 2)))) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) :=
      lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [hmul]
    refine mul_le_mul_left ?_ _
    set a : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    by_cases ha : a = 0
    · simp [a, ha]
    · have ha0 : 0 < a := lt_of_le_of_ne (by positivity) (Ne.symm ha)
      have hsub : Ioo (0 : ℝ) T ⊆ Ioi (0 : ℝ) := fun _ hu => hu.1
      have hint_exp : IntegrableOn (fun u : ℝ =>
          a ^ 2 / (1 + a) * Real.exp (-(2 * a * u))) (Ioi 0) volume := by
        have h1 := (integrableOn_Ioi_rpow_mul_exp_neg_mul one_pos
          (by positivity : 0 < 2 * a)).const_mul (a ^ 2 / (1 + a))
        exact h1.congr (.of_forall fun u => by simp [sub_self, Real.rpow_zero])
      have hval : ∫ u in Ioi (0 : ℝ), a ^ 2 / (1 + a) * Real.exp (-(2 * a * u)) =
          a / (2 * (1 + a)) := by
        rw [integral_const_mul]
        have heq : ∫ u in Ioi (0 : ℝ), Real.exp (-(2 * a * u)) =
            ∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-(2 * a * u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          rw [sub_self, Real.rpow_zero, one_mul]
        rw [heq, integral_Ioi_rpow_mul_exp_neg_mul one_pos (by positivity : 0 < 2 * a),
          Real.Gamma_one, mul_one, Real.rpow_neg_one]
        have hne : a ≠ 0 := ha0.ne'
        have h1a : 1 + a ≠ 0 := by linarith
        field_simp
      have hrew_u : ∀ u : ℝ,
          a ^ 2 / (1 + a) * Real.exp (-(8 * π ^ 2 * u * ‖ξ‖ ^ 2)) =
            a ^ 2 / (1 + a) * Real.exp (-(2 * a * u)) := fun u => by
        congr 2; simp only [a]; ring
      simp_rw [hrew_u]
      calc ∫⁻ u in Ioo (0 : ℝ) T, ENNReal.ofReal (a ^ 2 / (1 + a) * Real.exp (-(2 * a * u)))
          ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2 / (1 + a) * Real.exp (-(2 * a * u))) :=
            lintegral_mono_set hsub
        _ = ENNReal.ofReal (∫ u in Ioi (0 : ℝ), a ^ 2 / (1 + a) * Real.exp (-(2 * a * u))) :=
            (ofReal_integral_eq_lintegral_ofReal hint_exp (.of_forall fun _ => by positivity)).symm
        _ = ENNReal.ofReal (a / (2 * (1 + a))) := by rw [hval]
        _ ≤ ENNReal.ofReal (1 / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_div_iff₀ (by positivity) two_pos]
            linarith
  calc ∫⁻ ξ : E, ∫⁻ u in Ioo (0 : ℝ) T,
          ENNReal.ofReal ((4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) *
            Real.exp (-(8 * π ^ 2 * u * ‖ξ‖ ^ 2))) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ ξ : E, ENNReal.ofReal (1 / 2) * ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) := lintegral_mono hfreq
    _ = ENNReal.ofReal (1 / 2) * ∫⁻ ξ : E, ‖𝓕 gc ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul _ ((hgc_cont.measurable.eNorm).pow_const _)
    _ = ENNReal.ofReal (1 / 2) * ∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_sq_eq_lintegral_sq_fourier hgc1 hgc2]
        congr 1
        refine lintegral_congr fun x => by
          simp only [gc, ← ofReal_norm, Complex.norm_real]

/-- Spatial Plancherel `L²` bound for `N_u^{(1)}` on all measurable `g : ℝ^d → ℝ`. -/
private lemma lintegral_Ioo_conv_stochasticLapKernel_sq_le (d : ℕ) {T : ℝ} (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    ∫⁻ u in Ioo (0 : ℝ) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖∫ y : EuclideanSpace ℝ (Fin d), stochasticLapKernel d u y * g (x - y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g x‖ₑ ^ (2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases htop : ∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℝ) = ∞
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  have hg2 : MemLp g 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) htop
  let gn : ℕ → E → ℝ := fun n => (Metric.ball (0 : E) (n : ℝ)).indicator g
  have hgn_m : ∀ n, Measurable (gn n) := fun n => hg.indicator Metric.isOpen_ball.measurableSet
  have hgn_le : ∀ n x, ‖gn n x‖ₑ ≤ ‖g x‖ₑ := fun n x => by
    by_cases hx : x ∈ Metric.ball (0 : E) (n : ℝ) <;> simp [gn, hx]
  have hgn2 : ∀ n, MemLp (gn n) 2 volume := fun n =>
    hg2.mono (hgn_m n).aestronglyMeasurable (.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball (0 : E) (n : ℝ) <;> simp [gn, hx])
  have hgn1 : ∀ n, Integrable (gn n) volume := fun n => by
    have hfin : volume (Metric.ball (0 : E) (n : ℝ)) < ∞ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) (n : ℝ))) :=
      isFiniteMeasure_restrict.2 hfin.ne
    exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      ((hg2.restrict _).integrable one_le_two)
  have htend_diff : Tendsto (fun n : ℕ => eLpNorm (g - gn n) 2 volume) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => ∫⁻ x : E, ‖(g - gn n) x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
      have h0 : ∫⁻ _x : E, (0 : ℝ≥0∞) = 0 := lintegral_zero
      rw [← h0]
      refine tendsto_lintegral_of_dominated_convergence (fun x => ‖g x‖ₑ ^ (2 : ℝ))
        (fun n => ((hg.sub (hgn_m n)).eNorm.pow_const (2 : ℝ))) (fun n => .of_forall fun x => ?_)
        htop (.of_forall fun x => ?_)
      · by_cases hx : x ∈ Metric.ball (0 : E) (n : ℝ) <;> simp [gn, hx]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hx : x ∈ Metric.ball (0 : E) (n : ℝ) := by
          rw [Metric.mem_ball, dist_zero_right]
          exact hN.trans_le (Nat.cast_le.2 hn)
        simp [gn, hx]
    have hrew : (fun n : ℕ => eLpNorm (g - gn n) 2 volume) =
        (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ)) ∘ fun n => ∫⁻ x : E, ‖(g - gn n) x‖ₑ ^ (2 : ℝ) := by
      ext n
      simp only [Function.comp_apply]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hg.sub (hgn_m n)).aestronglyMeasurable, ENNReal.toReal_ofNat]
    rw [hrew]
    simpa [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hsq
  have hpt_u : ∀ u ∈ Ioo (0 : ℝ) T,
      ∫⁻ x : E, ‖∫ y : E, stochasticLapKernel d u y * g (x - y)‖ₑ ^ (2 : ℝ) ≤
        liminf (fun n : ℕ => ∫⁻ x : E,
          ‖∫ y : E, stochasticLapKernel d u y * gn n (x - y)‖ₑ ^ (2 : ℝ)) atTop := fun u hu => by
    have hu0 : 0 < u := hu.1
    let Ku : E → ℝ := stochasticLapKernel d u
    have hKu1 : Integrable Ku volume := integrable_stochasticLapKernel hu0
    have hKu_m : Measurable Ku :=
      (measurable_stochasticLapKernel_uncurry d).comp (measurable_const.prodMk measurable_id)
    have hconv_meas : ∀ f : E → ℝ, Measurable f →
        Measurable (fun x : E => ∫ y : E, Ku y * f (x - y)) := fun f hf =>
      ((hKu_m.comp measurable_snd).mul
        (hf.comp (measurable_fst.sub
          measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
    have hadd_ae : ∀ n : ℕ, ∀ᵐ x : E ∂volume,
        ∫ y : E, Ku y * g (x - y) =
          (∫ y : E, Ku y * gn n (x - y)) + ∫ y : E, Ku y * (g - gn n) (x - y) := fun n => by
      have hae_int : ∀ f : E → ℝ, Measurable f → ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) < ∞ →
          ∀ᵐ x : E ∂volume, Integrable (fun y : E => Ku y * f (x - y)) volume := fun f hf hf2 => by
        have hKu_f : ∫⁻ y : E, ‖Ku y‖ₑ < ∞ := hKu1.2
        have hbd : ∫⁻ x : E, (∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ) ^ (2 : ℝ) < ∞ := by
          have hcs : ∀ x : E, (∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ) ^ (2 : ℝ) ≤
              (∫⁻ y : E, ‖Ku y‖ₑ) * ∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ ^ (2 : ℝ) := fun x => by
            have hrew : ∀ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ =
                (‖Ku y‖ₑ ^ (1 / 2 : ℝ)) * (‖Ku y‖ₑ ^ (1 / 2 : ℝ) * ‖f (x - y)‖ₑ) := fun y => by
              rw [← mul_assoc,
                ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ)
                  (by positivity) (by positivity),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
            have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
              (hKu_m.eNorm.pow_const (1 / 2 : ℝ)).aemeasurable
              ((hKu_m.eNorm.pow_const (1 / 2 : ℝ)).mul
                (hf.comp ((measurable_const (a := x)).sub measurable_id)).eNorm).aemeasurable
            simp only [Pi.mul_apply] at h1
            have h2 := ENNReal.rpow_le_rpow ((lintegral_congr hrew).trans_le h1) zero_le_two
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at h2
            refine h2.trans_eq ?_
            congr 1
            · refine lintegral_congr fun y => by
                rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
            · refine lintegral_congr fun y => by
                rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
                  show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
                rfl
          have hm_xy : Measurable (fun p : E × E => ‖Ku p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ ^ (2 : ℝ)) :=
            (hKu_m.comp measurable_snd).eNorm.mul
              ((hf.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const _)
          calc ∫⁻ x : E, (∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ) ^ (2 : ℝ)
              ≤ ∫⁻ x : E, (∫⁻ y : E, ‖Ku y‖ₑ) * ∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ ^ (2 : ℝ) :=
                lintegral_mono hcs
            _ = (∫⁻ y : E, ‖Ku y‖ₑ) * ((∫⁻ y : E, ‖Ku y‖ₑ) * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ)) := by
                rw [lintegral_const_mul _ hm_xy.lintegral_prod_right',
                  lintegral_lintegral_swap hm_xy.aemeasurable]
                congr 1
                have htr : ∀ y : E,
                    ∫⁻ x : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ ^ (2 : ℝ) =
                      ‖Ku y‖ₑ * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) := fun y => by
                  rw [lintegral_const_mul (f := fun x : E => ‖f (x - y)‖ₑ ^ (2 : ℝ)) _
                      ((hf.comp (measurable_id.sub measurable_const)).eNorm.pow_const _),
                    lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ (2 : ℝ)) y]
                simp_rw [htr]
                rw [lintegral_mul_const _ hKu_m.eNorm]
            _ < ∞ := ENNReal.mul_lt_top hKu_f (ENNReal.mul_lt_top hKu_f hf2)
        have hI_m : Measurable (fun x : E => ∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ) :=
          ((hKu_m.comp measurable_snd).eNorm.mul
            (hf.comp (measurable_fst.sub measurable_snd)).eNorm).lintegral_prod_right'
        filter_upwards [ae_lt_top (hI_m.pow_const (2 : ℝ)) hbd.ne] with x hx
        have hfin : ∫⁻ y : E, ‖Ku y‖ₑ * ‖f (x - y)‖ₑ < ∞ := by
          by_contra ht
          rw [not_lt, top_le_iff] at ht
          rw [ht, ENNReal.top_rpow_of_pos two_pos] at hx
          exact hx.false
        refine ⟨(hKu_m.mul (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        simpa only [eNorm_mul] using hfin
      have hgn2_fin : ∫⁻ x : E, ‖gn n x‖ₑ ^ (2 : ℝ) < ∞ :=
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (hgn_le n x) zero_le_two).trans_lt
          (lt_top_iff_ne_top.2 htop)
      have hdiff_fin : ∫⁻ x : E, ‖(g - gn n) x‖ₑ ^ (2 : ℝ) < ∞ :=
        (lintegral_mono fun x => by
          by_cases hx : x ∈ Metric.ball (0 : E) (n : ℝ) <;> simp [gn, hx]).trans_lt
          (lt_top_iff_ne_top.2 htop)
      filter_upwards [hae_int (gn n) (hgn_m n) hgn2_fin,
        hae_int (g - gn n) (hg.sub (hgn_m n)) hdiff_fin] with x h1 h2
      rw [← integral_add h1 h2]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [Pi.sub_apply]
      ring
    have hmink : ∀ n : ℕ,
        eLpNorm (fun x : E => ∫ y : E, Ku y * g (x - y)) 2 volume ≤
          eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume +
            eLpNorm Ku 1 volume * eLpNorm (g - gn n) 2 volume := fun n => by
      have h1 : eLpNorm (fun x : E => ∫ y : E, Ku y * g (x - y)) 2 volume ≤
          eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume +
            eLpNorm (fun x : E => ∫ y : E, Ku y * (g - gn n) (x - y)) 2 volume := by
        rw [eLpNorm_congr_ae (hadd_ae n)]
        exact eLpNorm_add_le one_le_two
      refine h1.trans (add_le_add_right ?_ _)
      have hy := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
        hKu1.aestronglyMeasurable (hg.sub (hgn_m n)).aestronglyMeasurable one_le_two
      have heq : (Ku ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - gn n)) =
          fun x : E => ∫ y : E, Ku y * (g - gn n) (x - y) := by
        ext x; simp [convolution_lsmul, smul_eq_mul]
      rw [heq] at hy
      refine hy.trans ?_
      have hnorm : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => by simp [norm_mul])
      calc ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * eLpNorm Ku 1 volume *
            eLpNorm (g - gn n) 2 volume
          ≤ 1 * eLpNorm Ku 1 volume * eLpNorm (g - gn n) 2 volume := by gcongr
        _ = eLpNorm Ku 1 volume * eLpNorm (g - gn n) 2 volume := by rw [one_mul]
    have htend_err : Tendsto (fun n : ℕ => eLpNorm Ku 1 volume * eLpNorm (g - gn n) 2 volume)
        atTop (𝓝 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul htend_diff
        (Or.inr (memLp_one_iff_integrable.2 hKu1).eLpNorm_lt_top.ne)
    have hliminf_le :
        eLpNorm (fun x : E => ∫ y : E, Ku y * g (x - y)) 2 volume ≤
          liminf (fun n : ℕ =>
            eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume) atTop := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev : ∀ᶠ n : ℕ in atTop, eLpNorm Ku 1 volume * eLpNorm (g - gn n) 2 volume ≤ ε := by
        have hlt := htend_err.eventually (Iio_mem_nhds hε)
        exact hlt.mono fun n hn => hn.le
      have hle_ev : ∀ᶠ n : ℕ in atTop,
          eLpNorm (fun x : E => ∫ y : E, Ku y * g (x - y)) 2 volume ≤
            eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume + ε :=
        hev.mono fun n hn => (hmink n).trans (add_le_add_right hn _)
      calc eLpNorm (fun x : E => ∫ y : E, Ku y * g (x - y)) 2 volume
          ≤ liminf (fun n => eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume +
              ε) atTop := le_liminf_of_le (by isBoundedDefault) hle_ev
        _ = liminf (fun n => eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume) atTop +
              ε := ((show Monotone (fun a : ℝ≥0∞ => a + ε) from fun _ _ h => add_le_add_left h ε
                ).map_liminf_of_continuousAt
                  (fun n => eLpNorm (fun x : E => ∫ y : E, Ku y * gn n (x - y)) 2 volume)
                  (continuous_id.add continuous_const).continuousAt).symm
    have hsq := ENNReal.rpow_le_rpow hliminf_le zero_le_two
    rw [rpow_liminf_eq two_pos] at hsq
    have hrw : ∀ f : E → ℝ, Measurable f →
        eLpNorm (fun x : E => ∫ y : E, Ku y * f (x - y)) 2 volume ^ (2 : ℝ) =
          ∫⁻ x : E, ‖∫ y : E, Ku y * f (x - y)‖ₑ ^ (2 : ℝ) := fun f hf => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (hconv_meas f hf).aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    simpa only [hrw g hg, hrw (gn _) (hgn_m _)] using hsq
  have hm_n : ∀ n : ℕ, Measurable (fun u : ℝ =>
      ∫⁻ x : E, ‖∫ y : E, stochasticLapKernel d u y * gn n (x - y)‖ₑ ^ (2 : ℝ)) := fun n => by
    have hm1 : Measurable (Function.uncurry fun (p : ℝ × E) (y : E) =>
        stochasticLapKernel d p.1 y * gn n (p.2 - y)) :=
      ((measurable_stochasticLapKernel_uncurry d).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hgn_m n).comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact (hm1.stronglyMeasurable.integral_prod_right.measurable.eNorm.pow_const
      (2 : ℝ)).lintegral_prod_right'
  calc ∫⁻ u in Ioo (0 : ℝ) T, ∫⁻ x : E,
          ‖∫ y : E, stochasticLapKernel d u y * g (x - y)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ u in Ioo (0 : ℝ) T, liminf (fun n : ℕ => ∫⁻ x : E,
          ‖∫ y : E, stochasticLapKernel d u y * gn n (x - y)‖ₑ ^ (2 : ℝ)) atTop :=
        setLIntegral_mono' (μ := volume) measurableSet_Ioo hpt_u
    _ ≤ liminf (fun n : ℕ => ∫⁻ u in Ioo (0 : ℝ) T, ∫⁻ x : E,
          ‖∫ y : E, stochasticLapKernel d u y * gn n (x - y)‖ₑ ^ (2 : ℝ)) atTop :=
        lintegral_liminf_le hm_n
    _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℝ) := by
        refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
        refine (lintegral_Ioo_conv_stochasticLapKernel_sq_le_of_integrable d hT (hgn_m n)
          (hgn1 n) (hgn2 n)).trans ?_
        exact mul_le_mul_right
          (lintegral_mono fun x => ENNReal.rpow_le_rpow (hgn_le n x) zero_le_two) _

/-- **Sharp `L²` bound for the Laplacian stochastic square function `N_u^{(1)}`**:
`∫⁻ z, eStochasticLapSquareOp d T H z ^ 2 ≤ (1 / 2) * ∫⁻ z, seqL2ENorm H z ^ 2`
(independent of `d` and `T > 0`). -/
theorem lintegral_sq_eStochasticLapSquareOp_le (d : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, AEStronglyMeasurable (H k) volume) :
    ∫⁻ z, eStochasticLapSquareOp d T H z ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ z, seqL2ENorm H z ^ (2 : ℝ) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let H' : ℕ → ℝ × E → ℝ := fun k => (hH k).mk (H k)
  have hH'm : ∀ k, Measurable (H' k) := fun k => (hH k).stronglyMeasurable_mk.measurable
  have hHeq : ∀ k, H k =ᵐ[volume] H' k := fun k => (hH k).ae_eq_mk
  have hcongr1 : (fun z => eStochasticLapSquareOp d T H z ^ (2 : ℝ)) =ᵐ[volume]
      (fun z => eStochasticLapSquareOp d T H' z ^ (2 : ℝ)) :=
    (eKernelSquareOp_congr_ae (stochasticLapKernel d) T hHeq).mono fun z hz => by
      simp only [eStochasticLapSquareOp, hz]
  have hcongr2 : (fun z => seqL2ENorm H z ^ (2 : ℝ)) =ᵐ[volume]
      (fun z => seqL2ENorm H' z ^ (2 : ℝ)) :=
    (seqL2ENorm_congr_ae hHeq).mono fun z hz => by simp only [hz]
  rw [lintegral_congr_ae hcongr1, lintegral_congr_ae hcongr2]
  have hm_slice : ∀ k : ℕ, Measurable (fun p : (ℝ × E) × ℝ =>
      ‖∫ y : E, stochasticLapKernel d p.2 y * H' k (p.1.1 - p.2, p.1.2 - y)‖ₑ ^ (2 : ℝ)) :=
    fun k => ((measurable_spatialConvSlice (measurable_stochasticLapKernel_uncurry d)
      (hH'm k)).eNorm).pow_const (2 : ℝ)
  have hterm : ∀ k : ℕ,
      ∫⁻ z : ℝ × E, ∫⁻ u in Ioo (0 : ℝ) T,
          ‖∫ y : E, stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (1 / 2) * ∫⁻ z : ℝ × E, ‖H' k z‖ₑ ^ (2 : ℝ) := fun k => by
    rw [lintegral_lintegral_swap (hm_slice k).aemeasurable]
    have hshift : ∀ u : ℝ,
        ∫⁻ z : ℝ × E, ‖∫ y : E, stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) =
          ∫⁻ s : ℝ, ∫⁻ x : E,
            ‖∫ y : E, stochasticLapKernel d u y * H' k (s, x - y)‖ₑ ^ (2 : ℝ) := fun u => by
      have hm_z : Measurable (fun z : ℝ × E =>
          ‖∫ y : E, stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)) :=
        (hm_slice k).comp (measurable_id.prodMk measurable_const)
      rw [Measure.volume_eq_prod, lintegral_prod _ hm_z.aemeasurable]
      exact lintegral_sub_right_eq_self (fun s : ℝ => ∫⁻ x : E,
        ‖∫ y : E, stochasticLapKernel d u y * H' k (s, x - y)‖ₑ ^ (2 : ℝ)) u
    simp_rw [hshift]
    have hm_us : Measurable (fun p : ℝ × ℝ =>
        ∫⁻ x : E, ‖∫ y : E, stochasticLapKernel d p.1 y * H' k (p.2, x - y)‖ₑ ^ (2 : ℝ)) := by
      have hm1 : Measurable (Function.uncurry fun (q : (ℝ × ℝ) × E) (y : E) =>
          stochasticLapKernel d q.1.1 y * H' k (q.1.2, q.2 - y)) :=
        ((measurable_stochasticLapKernel_uncurry d).comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
          ((hH'm k).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).sub measurable_snd)))
      exact (hm1.stronglyMeasurable.integral_prod_right.measurable.eNorm.pow_const
        (2 : ℝ)).lintegral_prod_right'
    rw [lintegral_lintegral_swap hm_us.aemeasurable]
    calc ∫⁻ s : ℝ, ∫⁻ u in Ioo (0 : ℝ) T, ∫⁻ x : E,
            ‖∫ y : E, stochasticLapKernel d u y * H' k (s, x - y)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal (1 / 2) * ∫⁻ x : E, ‖H' k (s, x)‖ₑ ^ (2 : ℝ) :=
          lintegral_mono fun s =>
            lintegral_Ioo_conv_stochasticLapKernel_sq_le d hT
              ((hH'm k).comp (measurable_const.prodMk measurable_id))
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ z : ℝ × E, ‖H' k z‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul _ (((hH'm k).eNorm.pow_const (2 : ℝ)).lintegral_prod_right'),
            Measure.volume_eq_prod,
            lintegral_prod _ ((hH'm k).eNorm.pow_const (2 : ℝ)).aemeasurable]
  calc ∫⁻ z : ℝ × E, eStochasticLapSquareOp d T H' z ^ (2 : ℝ)
      = ∫⁻ z : ℝ × E, ∑' k : ℕ, ∫⁻ u in Ioo (0 : ℝ) T,
          ‖∫ y : E, stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun z => ?_
        rw [eStochasticLapSquareOp, eKernelSquareOp_rpow_two]
        exact lintegral_tsum fun k =>
          ((hm_slice k).comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∑' k : ℕ, ∫⁻ z : ℝ × E, ∫⁻ u in Ioo (0 : ℝ) T,
          ‖∫ y : E, stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) :=
        lintegral_tsum fun k => (hm_slice k).lintegral_prod_right'.aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (1 / 2) * ∫⁻ z : ℝ × E, ‖H' k z‖ₑ ^ (2 : ℝ) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (1 / 2) * ∫⁻ z : ℝ × E, seqL2ENorm H' z ^ (2 : ℝ) := by
        rw [ENNReal.tsum_mul_left,
          ← lintegral_tsum fun k => ((hH'm k).eNorm.pow_const _).aemeasurable]
        congr 1
        refine lintegral_congr fun z => (seqL2ENorm_rpow_two H' z).symm

end LapSquareL2


section SquareOpHelpers

variable {d : ℕ}

theorem seqL2ENorm_indicator_le {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    seqL2ENorm (fun k => S.indicator (H k)) w ≤ seqL2ENorm H w := by
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun k =>
    ENNReal.rpow_le_rpow ?_ zero_le_two) (by positivity)
  by_cases hw : w ∈ S <;> simp [hw]

theorem ae_lt_top_eStochasticLapSquareOp (d : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hHm : ∀ k, Measurable (H k))
    (hHL2 : ∫⁻ w, seqL2ENorm H w ^ (2 : ℝ) ∂volume < ∞) :
    ∀ᵐ w ∂volume, eStochasticLapSquareOp d T H w < ∞ := by
  have hsq : ∫⁻ w, eStochasticLapSquareOp d T H w ^ (2 : ℝ) ∂volume < ∞ :=
    (lintegral_sq_eStochasticLapSquareOp_le d hT fun k => (hHm k).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hHL2)
  filter_upwards [ae_lt_top ((measurable_eKernelSquareOp
    (measurable_stochasticLapKernel_uncurry d) T hHm).pow_const (2 : ℝ)) hsq.ne] with w hw
  by_contra ht
  rw [not_lt, top_le_iff] at ht
  dsimp only [eStochasticLapSquareOp] at ht
  rw [ht, ENNReal.top_rpow_of_pos two_pos] at hw
  exact hw.false

theorem memLp_toReal_eStochasticLapSquareOp (d : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hHm : ∀ k, Measurable (H k))
    (hHL2 : ∫⁻ w, seqL2ENorm H w ^ (2 : ℝ) ∂volume < ∞) :
    MemLp (fun w => (eStochasticLapSquareOp d T H w).toReal) 2 volume := by
  have hm : Measurable (fun w => (eStochasticLapSquareOp d T H w).toReal) :=
    (measurable_eKernelSquareOp (measurable_stochasticLapKernel_uncurry d) T hHm).ennreal_toReal
  have hsq : ∫⁻ w, eStochasticLapSquareOp d T H w ^ (2 : ℝ) ∂volume < ∞ :=
    (lintegral_sq_eStochasticLapSquareOp_le d hT fun k => (hHm k).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hHL2)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_mono fun w => ENNReal.rpow_le_rpow
      (by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
      zero_le_two).trans_lt hsq).ne

end SquareOpHelpers

end ProbabilityTheory
