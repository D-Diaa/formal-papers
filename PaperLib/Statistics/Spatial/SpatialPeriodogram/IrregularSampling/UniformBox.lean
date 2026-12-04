/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
public import PaperLib.Statistics.Spatial.SpatialPeriodogram.IrregularSampling.MatsudaYajima

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Uniform Box Sampling, Euclidean Fejér Consistency, and Harmonic Random Fields

This module specializes the Matsuda–Yajima stochastic sampling theory on `d → ℝ` (`[Fintype d]`)
to centered uniform hyperrectangles and constructs a nontrivial stationary harmonic random field on
`Fin 2 → ℝ`, with all results proved under standard Lean axioms:

1. **Increasing-domain uniform box sampling and Euclidean Fejér consistency**: under uniform box
   sampling `PaperLib.ProbabilityTheory.uniformBoxMeasure L` (`∀ i, 0 < L i`),
   `(∏ i, L i) * ‖spatialCharFun (uniformBoxMeasure L) η‖ ^ 2 =`
   `PaperLib.Real.mEuclideanFejerKernel L η`, and for bounded continuous `f_Z` the volume-scaled
   off-diagonal expectation converges pointwise to `f_Z ω` along `Filter.pi fun _ ↦ Filter.atTop`.
2. **Harmonic random field and non-vacuity realization**:
   `PaperLib.ProbabilityTheory.harmonicRandomField` equipped with
   `PaperLib.Real.mEuclideanFejerMeasure (fun _ ↦ 1)` on `Fin 2 → ℝ` satisfies the Matsuda–Yajima
   measurability, `L²`, covariance, continuity, and boundedness hypotheses and attains limiting
   off-diagonal spectral density `1` at frequency `0`.

## Main definitions

* `PaperLib.ProbabilityTheory.uniformBoxMeasure`: normalized uniform probability measure on the
  centered hyperrectangle `∏ i, [-L i / 2, L i / 2]` for `∀ i, 0 < L i` (`0` otherwise).
* `PaperLib.ProbabilityTheory.harmonicRandomField`: canonical single-harmonic complex random
  field `exp(2πi ∑ᵢ uᵢ ξᵢ)` on `(d → ℝ) × (d → ℝ)`.

## Main results

* `PaperLib.ProbabilityTheory.isProbabilityMeasure_uniformBoxMeasure`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_uniformBoxMeasure`,
  `PaperLib.ProbabilityTheory.not_isProbabilityMeasure_uniformBoxMeasure_zero`: probability-measure
  criterion, unconditional finiteness, and zero-side degeneracy of `uniformBoxMeasure`.
* `PaperLib.ProbabilityTheory.spatialCharFun_uniformBoxMeasure`,
  `PaperLib.ProbabilityTheory.prod_mul_norm_spatialCharFun_uniformBoxMeasure_sq`: tensor-product
  `sinc` characteristic functional and multidimensional Euclidean Fejér kernel identity.
* `PaperLib.ProbabilityTheory.prod_mul_integral_offDiagIrregularPeriodogram_uniformBoxMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_prod_mul_integral_offDiagIrregularPeriodogram`: exact
  Euclidean Fejér convolution identity and increasing-domain asymptotic unbiasedness of the
  off-diagonal irregular spatial periodogram.
* `PaperLib.ProbabilityTheory.norm_harmonicRandomField`,
  `PaperLib.ProbabilityTheory.harmonicRandomField_mul_conj`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_matsuda_yajima_field`: unit modulus, covariance
  product identity, and joint realization on `Fin 2 → ℝ`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, ISBN
  0-07-100276-6.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

uniform box sampling, spatial periodogram, Euclidean Fejér kernel, spectral density
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory PaperLib.Real
open _root_.ProbabilityTheory (offDiagIrregularPeriodogram)
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Increasing-domain uniform box sampling and Euclidean Fejér consistency -/

section UniformBoxMeasure

variable {d : Type*} [Fintype d]

/-- **Normalized uniform probability measure** on the centered hyperrectangle
`∏ i, [-L i / 2, L i / 2]` when `∀ i : d, 0 < L i`, and the zero measure otherwise. -/
def uniformBoxMeasure (L : d → ℝ) : Measure (d → ℝ) :=
  if ∀ i : d, 0 < L i then
    Measure.pi fun i : d ↦ TauCeti.Probability.uniformMeasure (-(L i / 2)) (L i / 2)
  else 0

private lemma uniformMeasure_symm_eq {T : ℝ} (hT : 0 < T) :
    TauCeti.Probability.uniformMeasure (-(T / 2)) (T / 2) =
      ENNReal.ofReal T⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-(T / 2)) (T / 2)) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, show T / 2 - -(T / 2) = T by ring,
    ← ENNReal.ofReal_inv_of_pos hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma uniformBoxMeasure_of_forall_pos_eq_pi {L : d → ℝ} (hL : ∀ i : d, 0 < L i) :
    uniformBoxMeasure L =
      Measure.pi fun i : d ↦ TauCeti.Probability.uniformMeasure (-(L i / 2)) (L i / 2) :=
  ite_eq_left hL

/-- Definitional unfolding of `uniformBoxMeasure`. -/
theorem uniformBoxMeasure_def (L : d → ℝ) :
    uniformBoxMeasure L =
      if ∀ i : d, 0 < L i then
        Measure.pi fun i : d ↦
          ENNReal.ofReal (L i)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-(L i / 2)) (L i / 2))
      else 0 := by
  by_cases hL : ∀ i : d, 0 < L i
  · rw [ite_eq_left hL, uniformBoxMeasure_of_forall_pos_eq_pi hL]
    congr 1; funext i; exact uniformMeasure_symm_eq (hL i)
  · rw [ite_eq_right hL, uniformBoxMeasure, ite_eq_right hL]

/-- For positive box side lengths `∀ i, 0 < L i`, `uniformBoxMeasure L` is the product of the
normalized Lebesgue restrictions on `[-L i / 2, L i / 2]`. -/
theorem uniformBoxMeasure_of_forall_pos {L : d → ℝ} (hL : ∀ i : d, 0 < L i) :
    uniformBoxMeasure L =
      Measure.pi fun i : d ↦
        ENNReal.ofReal (L i)⁻¹ •
          (volume : Measure ℝ).restrict (Set.Icc (-(L i / 2)) (L i / 2)) := by
  rw [uniformBoxMeasure_def, ite_eq_left hL]

/-- When some coordinate side length is nonpositive (`¬ ∀ i, 0 < L i`),
`uniformBoxMeasure L = 0`. -/
theorem uniformBoxMeasure_of_not_forall_pos {L : d → ℝ} (hL : ¬ ∀ i : d, 0 < L i) :
    uniformBoxMeasure L = 0 :=
  ite_eq_right hL

/-- On any nonempty index type `d`, `uniformBoxMeasure 0` is the zero measure. -/
@[simp, grind =]
theorem uniformBoxMeasure_zero [Nonempty d] : uniformBoxMeasure (0 : d → ℝ) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  exact uniformBoxMeasure_of_not_forall_pos fun h ↦ lt_irrefl 0 (h i₀)

/-- On any nonempty index type `d`, `uniformBoxMeasure 0` is the zero measure and therefore not a
probability measure. -/
theorem not_isProbabilityMeasure_uniformBoxMeasure_zero [Nonempty d] :
    ¬ IsProbabilityMeasure (uniformBoxMeasure (0 : d → ℝ)) := by
  intro hprob
  have huniv := hprob.measure_univ
  simp at huniv

/-- When all side lengths are strictly positive (`∀ i, 0 < L i`), `uniformBoxMeasure L` is a Borel
probability measure on `d → ℝ`. -/
theorem isProbabilityMeasure_uniformBoxMeasure {L : d → ℝ} (hL : ∀ i : d, 0 < L i) :
    IsProbabilityMeasure (uniformBoxMeasure L) := by
  rw [uniformBoxMeasure_of_forall_pos_eq_pi hL]
  have : ∀ i : d, IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-(L i / 2)) (L i / 2)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [hL i])
  infer_instance

/-- Every uniform box measure `uniformBoxMeasure L` is a finite Borel measure on `d → ℝ`. -/
instance isFiniteMeasure_uniformBoxMeasure (L : d → ℝ) :
    IsFiniteMeasure (uniformBoxMeasure L) := by
  by_cases hL : ∀ i : d, 0 < L i
  · have : IsProbabilityMeasure (uniformBoxMeasure L) :=
      isProbabilityMeasure_uniformBoxMeasure hL
    infer_instance
  · rw [uniformBoxMeasure_of_not_forall_pos hL]
    infer_instance

private lemma integral_coord_box_cexp {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))
      ∂TauCeti.Probability.uniformMeasure (-(T / 2)) (T / 2) =
      Real.sinc (Real.pi * T * t) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -(T / 2) ≤ T / 2),
    show T / 2 - -(T / 2) = T by ring, Complex.real_smul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.sinc_zero, Complex.ofReal_one]
    rw [intervalIntegral.integral_const, show T / 2 - -(T / 2) = T by ring, Complex.real_smul,
      mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne', Complex.ofReal_one]
  · set c : ℝ := -2 * Real.pi * t
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht
    have hcomp : (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))) =
        fun u : ℝ ↦ Complex.exp (((c * u : ℝ) : ℂ) * Complex.I) := by
      ext u; congr 1; simp only [c]; push_cast; ring
    rw [hcomp, intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) hc,
      show c * -(T / 2) = Real.pi * T * t by simp only [c]; ring,
      show c * (T / 2) = -(Real.pi * T * t) by simp only [c]; ring,
      intervalIntegral.integral_symm, integral_exp_mul_I_eq_sinc, Complex.real_smul]
    simp only [c]; push_cast
    field_simp [Real.pi_ne_zero, hT.ne', ht]

/-- For `∀ i, 0 < L i`, the spatial characteristic functional of `uniformBoxMeasure L` factors as
the tensor product `∏ i, Real.sinc (π Lᵢ ηᵢ)`. -/
theorem spatialCharFun_uniformBoxMeasure {L : d → ℝ} (hL : ∀ i : d, 0 < L i) (η : d → ℝ) :
    spatialCharFun (uniformBoxMeasure L) η = ∏ i : d, (Real.sinc (Real.pi * L i * η i) : ℂ) := by
  let μ : d → Measure ℝ := fun i ↦ TauCeti.Probability.uniformMeasure (-(L i / 2)) (L i / 2)
  have : ∀ i : d, IsProbabilityMeasure (μ i) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [hL i])
  rw [spatialCharFun_def, uniformBoxMeasure_of_forall_pos_eq_pi hL]
  have hprod : (fun u : d → ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ))) =
      fun u : d → ℝ ↦ ∏ i : d, Complex.exp (-2 * Real.pi * Complex.I * (u i : ℂ) * (η i : ℂ)) := by
    ext u; rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : d ↦ ℝ)
    (fun i u ↦ Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (η i : ℂ)))]
  exact Finset.prod_congr rfl fun i _ ↦ integral_coord_box_cexp (hL i) (η i)

/-- **Uniform box characteristic-function Fejér identity**: for `∀ i, 0 < L i`, multiplying
`‖spatialCharFun (uniformBoxMeasure L) η‖ ^ 2` by the box volume `∏ i, L i` yields the
multidimensional Euclidean Fejér kernel `PaperLib.Real.mEuclideanFejerKernel L η`. -/
theorem prod_mul_norm_spatialCharFun_uniformBoxMeasure_sq {L : d → ℝ} (hL : ∀ i : d, 0 < L i)
    (η : d → ℝ) :
    (∏ i : d, L i) * ‖spatialCharFun (uniformBoxMeasure L) η‖ ^ 2 =
      PaperLib.Real.mEuclideanFejerKernel L η := by
  rw [spatialCharFun_uniformBoxMeasure hL η, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, PaperLib.Real.mEuclideanFejerKernel_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, PaperLib.Real.euclideanFejerKernel_of_pos (hL i)]

end UniformBoxMeasure

section IrregularPeriodogram

variable {d Ω_Z : Type*} [Fintype d] [MeasurableSpace Ω_Z]

/-- **Euclidean Fejér convolution identity under uniform box sampling**: for `2 ≤ n` locations drawn
i.i.d. from `uniformBoxMeasure L` (`∀ i, 0 < L i`), multiplying the expected off-diagonal irregular
periodogram by `∏ i,
  L i` gives the exact `PaperLib.Real.mEuclideanFejerKernel L` convolution of `f_Z`. -/
theorem prod_mul_integral_offDiagIrregularPeriodogram_uniformBoxMeasure {n : ℕ} (hn : 2 ≤ n)
    {L : d → ℝ} (hL : ∀ i : d, 0 < L i) (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hf_int : Integrable f_Z volume)
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (ω : d → ℝ) :
    (∏ i : d, L i) *
        ∫ p : (Fin n → d → ℝ) × Ω_Z,
          offDiagIrregularPeriodogram p.1 (fun j ↦ Z (p.1 j) p.2) ω
          ∂((Measure.pi fun _ : Fin n ↦ uniformBoxMeasure L).prod P_Z) =
      ∫ ξ : d → ℝ, f_Z ξ * PaperLib.Real.mEuclideanFejerKernel L (ω - ξ) := by
  have : IsProbabilityMeasure (uniformBoxMeasure L) :=
    isProbabilityMeasure_uniformBoxMeasure hL
  rw [integral_offDiagIrregularPeriodogram_prod hn (uniformBoxMeasure L) P_Z hZ_meas
    hf_int hint hcov ω, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [← prod_mul_norm_spatialCharFun_uniformBoxMeasure_sq hL (ω - ξ)]; ring)

private lemma tendsto_mEuclideanFejerKernel_conv {f_Z : (d → ℝ) → ℝ} (hf_cont : Continuous f_Z)
    (hf_bdd : ∃ M : ℝ, ∀ ξ : d → ℝ, |f_Z ξ| ≤ M) (ω : d → ℝ) :
    Tendsto
      (fun L : d → ℝ ↦ ∫ ξ : d → ℝ, f_Z ξ * PaperLib.Real.mEuclideanFejerKernel L (ω - ξ))
      (Filter.pi fun _ : d ↦ atTop) (nhds (f_Z ω)) := by
  -- Step 1: Choose a continuity cube `Q = [-δ', δ']^d` and tail threshold `L₀`.
  obtain ⟨M, hM⟩ := hf_bdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f_Z ω)) (hM ω)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : Continuous fun η : d → ℝ ↦ f_Z (ω - η)).continuousAt (ε / 2) hε2
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  let cube : Set (d → ℝ) := Set.pi Set.univ fun _ : d ↦ Set.Icc (-δ') δ'
  have hcube_meas : MeasurableSet cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcube_close : ∀ η ∈ cube, |f_Z (ω - η) - f_Z ω| ≤ ε / 2 := fun η hη ↦ by
    have hdist : dist η 0 < δ := (dist_pi_lt_iff hδ).mpr fun i ↦ by
      have hi := Set.mem_Icc.mp (hη i (Set.mem_univ i))
      rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_lt]
      exact ⟨by linarith [hi.1, show δ' = δ / 2 from rfl],
        by linarith [hi.2, show δ' = δ / 2 from rfl]⟩
    simpa only [sub_zero, Real.dist_eq] using (hclose hdist).le
  set B : ℝ := 2 * M + 1
  have hB : 0 < B := by positivity
  set L₀ : ℝ := max 1 (4 * B * (Fintype.card d : ℝ) / (Real.pi ^ 2 * δ' * ε))
  have h_ev : ∀ᶠ L : d → ℝ in Filter.pi (fun _ : d ↦ atTop), ∀ i : d, L₀ < L i :=
    eventually_all.mpr fun i ↦ (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop L₀)
  filter_upwards [h_ev] with L hL
  have hL_pos : ∀ i : d, 0 < L i :=
    fun i ↦ lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hL i).le)
  -- Step 2: Set up centered error integrability and translation invariance.
  have hcov_var : (∫ ξ : d → ℝ, f_Z ξ * PaperLib.Real.mEuclideanFejerKernel L (ω - ξ)) =
      ∫ η : d → ℝ, f_Z (ω - η) * PaperLib.Real.mEuclideanFejerKernel L η := by
    simpa only [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
      (fun ξ : d → ℝ ↦ f_Z ξ * PaperLib.Real.mEuclideanFejerKernel L (ω - ξ)) volume ω).symm
  have hint_prod : Integrable (fun η : d →
    ℝ ↦ f_Z (ω - η) * PaperLib.Real.mEuclideanFejerKernel L η) :=
    ((PaperLib.Real.integrable_mEuclideanFejerKernel L).const_mul M).mono' (by fun_prop)
      (.of_forall fun η ↦ by
        change ‖f_Z (ω - η) * PaperLib.Real.mEuclideanFejerKernel L η‖ ≤
          M * PaperLib.Real.mEuclideanFejerKernel L η
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg L η)]
        exact mul_le_mul_of_nonneg_right (hM (ω -
          η)) (PaperLib.Real.mEuclideanFejerKernel_nonneg L η))
  have hint_const : Integrable (fun η : d → ℝ ↦ f_Z ω * PaperLib.Real.mEuclideanFejerKernel L η) :=
    (PaperLib.Real.integrable_mEuclideanFejerKernel L).const_mul (f_Z ω)
  have hint_diff : Integrable
      (fun η : d → ℝ ↦ (f_Z (ω - η) - f_Z ω) * PaperLib.Real.mEuclideanFejerKernel L η) :=
    (hint_prod.sub hint_const).congr (.of_forall fun η ↦ by simp only [Pi.sub_apply]; ring)
  have hint_norm : Integrable
      (fun η : d → ℝ ↦ |f_Z (ω - η) - f_Z ω| * PaperLib.Real.mEuclideanFejerKernel L η) :=
    hint_diff.norm.congr (.of_forall fun η ↦ by
      change ‖(f_Z (ω - η) - f_Z ω) * PaperLib.Real.mEuclideanFejerKernel L η‖ =
        |f_Z (ω - η) - f_Z ω| * PaperLib.Real.mEuclideanFejerKernel L η
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg L η)])
  have hdiff_eq : (∫ η : d → ℝ, f_Z (ω - η) * PaperLib.Real.mEuclideanFejerKernel L η) - f_Z ω =
      ∫ η : d → ℝ, (f_Z (ω - η) - f_Z ω) * PaperLib.Real.mEuclideanFejerKernel L η := by
    have hunit : f_Z ω = ∫ η : d → ℝ, f_Z ω * PaperLib.Real.mEuclideanFejerKernel L η := by
      rw [integral_const_mul, PaperLib.Real.integral_mEuclideanFejerKernel hL_pos, mul_one]
    calc
      (∫ η : d → ℝ, f_Z (ω - η) * PaperLib.Real.mEuclideanFejerKernel L η) - f_Z ω
          = (∫ η : d → ℝ, f_Z (ω - η) * PaperLib.Real.mEuclideanFejerKernel L η) -
              ∫ η : d → ℝ, f_Z ω * PaperLib.Real.mEuclideanFejerKernel L η := by congr 1
      _ = ∫ η : d → ℝ, (f_Z (ω - η) - f_Z ω) * PaperLib.Real.mEuclideanFejerKernel L η :=
            (integral_sub hint_prod hint_const).symm.trans
              (integral_congr_ae (.of_forall fun η ↦ by ring))
  -- Step 3: Bound the Fejér tail integral outside `cube`.
  have htail_lt : B * ∫ η in cubeᶜ, PaperLib.Real.mEuclideanFejerKernel L η < ε / 2 := by
    refine (mul_le_mul_of_nonneg_left
      (PaperLib.Real.setIntegral_compl_pi_Icc_mEuclideanFejerKernel_le hL_pos hδ')
      hB.le).trans_lt ?_
    rcases isEmpty_or_nonempty d with hd | hd
    · simp [hε2]
    · have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
      have hterm (i : d) : 2 / (Real.pi ^ 2 * δ' * L i) < ε / (2 * B * Fintype.card d) := by
        have hLi := (div_lt_iff₀ (by positivity : 0 < Real.pi ^ 2 * δ' * ε)).mp
          (lt_of_le_of_lt (le_max_right _ _) (hL i))
        rw [div_lt_div_iff₀ (mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hδ') (hL_pos i))
          (by positivity)]
        nlinarith
      calc
        B * ∑ i : d, 2 / (Real.pi ^ 2 * δ' * L i)
            < B * ∑ _i : d, ε / (2 * B * Fintype.card d) :=
              mul_lt_mul_of_pos_left
                (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i) hB
        _ = B * ((Fintype.card d : ℝ) * (ε / (2 * B * Fintype.card d))) := by simp
        _ = ε / 2 := by field_simp [hB.ne', hcard.ne']
  -- Step 4: Combine interior continuity and exterior tail bounds.
  rw [Real.dist_eq, hcov_var, hdiff_eq]
  calc
    |∫ η : d → ℝ, (f_Z (ω - η) - f_Z ω) * PaperLib.Real.mEuclideanFejerKernel L η|
        ≤ ∫ η : d → ℝ, |f_Z (ω - η) - f_Z ω| * PaperLib.Real.mEuclideanFejerKernel L η :=
          abs_integral_le_integral_abs.trans_eq <| integral_congr_ae (.of_forall fun η ↦ by
            dsimp only; rw [abs_mul,
              abs_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg L η)])
    _ = (∫ η in cube, |f_Z (ω - η) - f_Z ω| * PaperLib.Real.mEuclideanFejerKernel L η) +
          ∫ η in cubeᶜ, |f_Z (ω - η) - f_Z ω| * PaperLib.Real.mEuclideanFejerKernel L η :=
          (integral_add_compl hcube_meas hint_norm).symm
    _ ≤ ε / 2 + B * ∫ η in cubeᶜ, PaperLib.Real.mEuclideanFejerKernel L η := by
          refine add_le_add ?_ ?_
          · refine (setIntegral_mono_on hint_norm.integrableOn
              ((PaperLib.Real.integrable_mEuclideanFejerKernel L).const_mul
                _).integrableOn hcube_meas
              fun η hη ↦ mul_le_mul_of_nonneg_right (hcube_close η hη)
                (PaperLib.Real.mEuclideanFejerKernel_nonneg L η)).trans ?_
            exact (setIntegral_le_integral
              ((PaperLib.Real.integrable_mEuclideanFejerKernel L).const_mul _)
              (.of_forall fun η ↦
                mul_nonneg hε2.le (PaperLib.Real.mEuclideanFejerKernel_nonneg L η))).trans_eq
              (by rw [integral_const_mul, PaperLib.Real.integral_mEuclideanFejerKernel hL_pos,
                mul_one])
          · rw [← integral_const_mul]
            refine setIntegral_mono_on hint_norm.integrableOn
              ((PaperLib.Real.integrable_mEuclideanFejerKernel L).const_mul _).integrableOn
              hcube_meas.compl fun η _ ↦ mul_le_mul_of_nonneg_right ?_
                (PaperLib.Real.mEuclideanFejerKernel_nonneg L η)
            linarith [hM (ω - η), hM ω, abs_sub (f_Z (ω - η)) (f_Z ω),
              show B = 2 * M + 1 from rfl]
    _ < ε := by linarith

/-- **Increasing-domain uniform box asymptotic unbiasedness**: for `2 ≤ n` locations drawn i.i.d.
from `uniformBoxMeasure L` independent of a stationary random field `Z` whose spectral density
`f_Z` is integrable, continuous, and bounded on `d → ℝ`, the volume-scaled off-diagonal expectation
converges to `f_Z ω` at every frequency `ω : d → ℝ` as `L i → ∞` independently across coordinates
`i : d` (`Filter.pi fun _ ↦ Filter.atTop`). -/
theorem tendsto_prod_mul_integral_offDiagIrregularPeriodogram {n : ℕ} (hn : 2 ≤ n)
    (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hf_int : Integrable f_Z volume)
    (hf_cont : Continuous f_Z) (hf_bdd : ∃ M : ℝ, ∀ ξ : d → ℝ, |f_Z ξ| ≤ M)
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (ω : d → ℝ) :
    Tendsto
      (fun L : d → ℝ ↦
        (∏ i : d, L i) *
          ∫ p : (Fin n → d → ℝ) × Ω_Z,
            offDiagIrregularPeriodogram p.1 (fun j ↦ Z (p.1 j) p.2) ω
            ∂((Measure.pi fun _ : Fin n ↦ uniformBoxMeasure L).prod P_Z))
      (Filter.pi fun _ : d ↦ atTop) (nhds (f_Z ω)) := by
  refine (tendsto_mEuclideanFejerKernel_conv hf_cont hf_bdd ω).congr' ?_
  filter_upwards [eventually_all.mpr fun i : d ↦
    (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)] with L hL
  exact (prod_mul_integral_offDiagIrregularPeriodogram_uniformBoxMeasure
    hn hL P_Z hZ_meas hf_int hint hcov ω).symm

end IrregularPeriodogram

/-! ### 2. Harmonic random field and nontrivial realization -/

section HarmonicRandomField

variable {d : Type*} [Fintype d]

/-- Canonical single-harmonic random field `Z(u, ξ) = exp(2πi ∑ᵢ uᵢ ξᵢ)` on `(d → ℝ) × (d → ℝ)`,
whose covariance under `PaperLib.Real.mEuclideanFejerMeasure T` (`∀ i, 0 < T i`) has spectral
density `PaperLib.Real.mEuclideanFejerKernel T`. -/
def harmonicRandomField (u ξ : d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (ξ i : ℂ))

/-- Definitional unfolding of `harmonicRandomField`. -/
theorem harmonicRandomField_def (u ξ : d → ℝ) :
    harmonicRandomField u ξ =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (ξ i : ℂ)) := by rfl

/-- At zero spatial location `u = 0`, `harmonicRandomField 0 ξ = 1`. -/
@[simp, grind =]
theorem harmonicRandomField_zero_left (ξ : d → ℝ) :
    harmonicRandomField (0 : d → ℝ) ξ = 1 := by
  simp [harmonicRandomField_def]

/-- At zero frequency `ξ = 0`, `harmonicRandomField u 0 = 1`. -/
@[simp, grind =]
theorem harmonicRandomField_zero_right (u : d → ℝ) :
    harmonicRandomField u (0 : d → ℝ) = 1 := by
  simp [harmonicRandomField_def]

/-- Every value of `harmonicRandomField u ξ` has unit complex modulus. -/
@[simp, grind =]
theorem norm_harmonicRandomField (u ξ : d → ℝ) :
    ‖harmonicRandomField u ξ‖ = 1 := by
  have harg : 2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (ξ i : ℂ) =
      ((2 * Real.pi * ∑ i : d, u i * ξ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harmonicRandomField_def, harg, Complex.norm_exp_ofReal_mul_I]

/-- Conjugating `harmonicRandomField u ξ` negates the spatial argument `u`. -/
@[simp, grind =]
theorem conj_harmonicRandomField (u ξ : d → ℝ) :
    conj (harmonicRandomField u ξ) = harmonicRandomField (-u) ξ := by
  rw [harmonicRandomField_def, harmonicRandomField_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum, Pi.neg_apply,
    Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Product of `harmonicRandomField u ξ` with `conj (harmonicRandomField v ξ)` equals
`harmonicRandomField (u - v) ξ`. -/
theorem harmonicRandomField_mul_conj (u v ξ : d → ℝ) :
    harmonicRandomField u ξ * conj (harmonicRandomField v ξ) = harmonicRandomField (u - v) ξ := by
  rw [conj_harmonicRandomField, harmonicRandomField_def, harmonicRandomField_def,
    harmonicRandomField_def, ← Complex.exp_add]
  congr 1
  simp only [Pi.neg_apply, Pi.sub_apply, Complex.ofReal_neg, Complex.ofReal_sub, neg_mul,
    sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

/-- Joint continuity of `Function.uncurry harmonicRandomField` on `(d → ℝ) × (d → ℝ)`. -/
@[fun_prop]
theorem continuous_uncurry_harmonicRandomField :
    Continuous (Function.uncurry (harmonicRandomField (d := d))) := by
  change Continuous fun p : (d → ℝ) × (d → ℝ) ↦
    Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (p.1 i : ℂ) * (p.2 i : ℂ))
  fun_prop

/-- Continuity of `harmonicRandomField u` in the frequency variable. -/
@[fun_prop]
theorem continuous_harmonicRandomField (u : d → ℝ) :
    Continuous (harmonicRandomField u) :=
  continuous_uncurry_harmonicRandomField.comp (continuous_const.prodMk continuous_id)

/-- Joint Borel measurability of `Function.uncurry harmonicRandomField` on
`(d → ℝ) × (d → ℝ)`. -/
@[fun_prop]
theorem measurable_uncurry_harmonicRandomField :
    Measurable (Function.uncurry (harmonicRandomField (d := d))) :=
  continuous_uncurry_harmonicRandomField.measurable

/-- **Nontrivial realization** of the Matsuda–Yajima stochastic sampling hypotheses on
two-dimensional Euclidean space `Fin 2 → ℝ`: equipping `Ω_Z = Fin 2 → ℝ` with
`PaperLib.Real.mEuclideanFejerMeasure (fun _ ↦ 1)`, `harmonicRandomField` is non-constant,
satisfies all measurability, `L²`, covariance, positivity, continuity, and boundedness hypotheses
with spectral density `f_Z = PaperLib.Real.mEuclideanFejerKernel (fun _ ↦ 1)` (`f_Z 0 = 1`), and
its volume-scaled off-diagonal expectation converges to `1` at frequency `0`. -/
theorem exists_nontrivial_matsuda_yajima_field :
    ∃ (P_Z : Measure (Fin 2 → ℝ)) (Z : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℂ)
      (f_Z : (Fin 2 → ℝ) → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ IsProbabilityMeasure P_Z ∧ Measurable (Function.uncurry Z) ∧
      (∃ u ω₁ ω₂ : Fin 2 → ℝ, Z u ω₁ ≠ Z u ω₂) ∧ (∀ ξ, 0 ≤ f_Z ξ) ∧ 0 < f_Z 0 ∧
      Integrable f_Z volume ∧ Continuous f_Z ∧ (∃ M : ℝ, ∀ ξ, |f_Z ξ| ≤ M) ∧
      (∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z) ∧
      (∀ u v : Fin 2 → ℝ,
        ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
          ∫ ξ : Fin 2 → ℝ,
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin 2, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ)) ∧
      Tendsto
        (fun L : Fin 2 → ℝ ↦
          (∏ i : Fin 2, L i) *
            ∫ p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ),
              offDiagIrregularPeriodogram p.1 (fun j ↦ Z (p.1 j) p.2) 0
              ∂((Measure.pi fun _ : Fin 2 ↦ uniformBoxMeasure L).prod P_Z))
        (Filter.pi fun _ : Fin 2 ↦ atTop) (nhds 1) := by
  let T : Fin 2 → ℝ := fun _ ↦ 1
  have hT : ∀ i : Fin 2, 0 < T i := fun _ ↦ zero_lt_one
  let P_Z : Measure (Fin 2 → ℝ) := PaperLib.Real.mEuclideanFejerMeasure T
  have hprob : IsProbabilityMeasure P_Z :=
    PaperLib.Real.isProbabilityMeasure_mEuclideanFejerMeasure hT
  let f_Z : (Fin 2 → ℝ) → ℝ := PaperLib.Real.mEuclideanFejerKernel T
  have hZ_meas : Measurable (Function.uncurry (harmonicRandomField (d := Fin 2))) :=
    measurable_uncurry_harmonicRandomField
  have hf_bdd : ∃ M : ℝ, ∀ ξ : Fin 2 → ℝ, |f_Z ξ| ≤ M :=
    ⟨∏ i : Fin 2, T i, fun ξ ↦ by
      rw [abs_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg T ξ)]
      exact PaperLib.Real.mEuclideanFejerKernel_le (fun i ↦ (hT i).le) ξ⟩
  have hint : ∀ u : Fin 2 → ℝ,
      Integrable (fun ω_Z : Fin 2 → ℝ ↦ ‖harmonicRandomField u ω_Z‖ ^ 2) P_Z := fun u ↦ by
    simp only [norm_harmonicRandomField, one_pow]; exact integrable_const 1
  have hcov : ∀ u v : Fin 2 → ℝ,
      ∫ ω_Z : Fin 2 → ℝ, harmonicRandomField u ω_Z * conj (harmonicRandomField v ω_Z) ∂P_Z =
        ∫ ξ : Fin 2 → ℝ,
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin 2, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ) := fun u v ↦ by
    rw [PaperLib.Real.integral_mEuclideanFejerMeasure]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [f_Z]
    rw [harmonicRandomField_mul_conj, harmonicRandomField_def, Complex.real_smul,
      mul_comm (PaperLib.Real.mEuclideanFejerKernel T ξ : ℂ)]
    rfl
  have hf0 : f_Z 0 = 1 := by simp [f_Z, T, PaperLib.Real.mEuclideanFejerKernel_zero_right hT]
  have htend := tendsto_prod_mul_integral_offDiagIrregularPeriodogram le_rfl P_Z hZ_meas
    (PaperLib.Real.integrable_mEuclideanFejerKernel T)
    (PaperLib.Real.continuous_mEuclideanFejerKernel T) hf_bdd hint hcov 0
  rw [show PaperLib.Real.mEuclideanFejerKernel T 0 = 1 from hf0] at htend
  refine ⟨P_Z, harmonicRandomField, f_Z, inferInstance, hprob, hZ_meas,
    ⟨![1, 0], 0, ![1 / 2, 0], ?_⟩, PaperLib.Real.mEuclideanFejerKernel_nonneg T, by linarith,
    PaperLib.Real.integrable_mEuclideanFejerKernel T,
      PaperLib.Real.continuous_mEuclideanFejerKernel T,
    hf_bdd, hint, hcov, htend⟩
  rw [harmonicRandomField_zero_right, harmonicRandomField_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
    Complex.ofReal_zero, one_mul, zero_mul, add_zero]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I]
  norm_num

end HarmonicRandomField

end PaperLib.ProbabilityTheory
