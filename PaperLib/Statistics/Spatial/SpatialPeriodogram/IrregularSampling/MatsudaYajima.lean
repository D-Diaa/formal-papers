module

public import PaperLib.Statistics.SpatialPeriodogram.IrregularSampling.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Matsuda–Yajima Stochastic Sampling Expectation

This module develops the stochastic sampling expectation theory of irregular spatial periodograms
on `d → ℝ` (`[Fintype d]`):

1. **Spatial characteristic functional**: for a Borel measure `ν` on `d → ℝ`,
   `PaperLib.ProbabilityTheory.spatialCharFun ν η = ∫ u, exp(-2πi ∑ᵢ uᵢ ηᵢ) ∂ν` is continuous for
   finite measures, bounded by `1` for probability measures, evaluates to `1` at `0`, and satisfies
   Hermitian symmetry `spatialCharFun ν (-η) = conj (spatialCharFun ν η)`.
2. **Matsuda–Yajima stochastic sampling expectation**: for a product-measurable stationary random
   field `Z : (d → ℝ) → Ω_Z → ℂ` with integrable spectral density `f_Z` sampled at `n` i.i.d.
   locations with Borel probability law `ν`, the expected unit-weight irregular periodogram on
   `((Fin n → d → ℝ) × Ω_Z)` equals `∫ ξ, f_Z ξ` plus
   `(n - 1) * ∫ ξ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2` (`1 ≤ n`), while the expected
   off-diagonal estimator removes the shot-noise floor (`2 ≤ n`).

## Main declarations

* `PaperLib.ProbabilityTheory.spatialCharFun`,
  `PaperLib.ProbabilityTheory.integrable_irregularSpatialPeriodogram_prod`,
  `PaperLib.ProbabilityTheory.integral_irregularSpatialPeriodogram_prod`,
  `PaperLib.ProbabilityTheory.integrable_offDiagIrregularPeriodogram_prod`,
  `PaperLib.ProbabilityTheory.integral_offDiagIrregularPeriodogram_prod`
-/

public section

noncomputable section

open ComplexConjugate MeasureTheory
open _root_.ProbabilityTheory (irregularSpatialPeriodogram offDiagIrregularPeriodogram
  offDiagIrregularPeriodogram_def ofReal_irregularSpatialPeriodogram_eq_sum
  irregularSpatialPeriodogram_const_one_eq_add_offDiag)
open scoped Finset

namespace PaperLib.ProbabilityTheory

/-! ### Internal exponential and combinatorics helpers -/

private lemma norm_cexp_neg_two_pi_I_sum {d : Type*} [Fintype d] (u η : d → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ))‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ) =
      ((-2 * Real.pi * ∑ i : d, u i * η i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma conj_cexp_neg_two_pi_I_sum {d : Type*} [Fintype d] (u η : d → ℝ) :
    conj (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum]; ring

private lemma neg_two_pi_I_sum_neg_sub {d : Type*} [Fintype d] (u v η : d → ℝ) :
    -2 * Real.pi * Complex.I * ∑ i : d, ((v i - u i : ℝ) : ℂ) * (η i : ℂ) =
      2 * Real.pi * Complex.I * ∑ i : d, ((u i - v i : ℝ) : ℂ) * (η i : ℂ) := by
  have hs : (∑ i : d, ((v i - u i : ℝ) : ℂ) * (η i : ℂ)) =
      -(∑ i : d, ((u i - v i : ℝ) : ℂ) * (η i : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hs]; ring

private lemma offDiagFilter_eq_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι] :
    {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2} =
      (Finset.univ : Finset ι).offDiag := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_offDiag]

private lemma card_offDiagFilter {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (#{p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2} : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  rw [offDiagFilter_eq_offDiag, Finset.offDiag_card, Finset.card_univ,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

/-! ### 1. Matsuda–Yajima stochastic sampling expectation -/

section MatsudaYajima

variable {d Ω_Z : Type*} [Fintype d] [MeasurableSpace Ω_Z]

/-- **Spatial characteristic functional** `φ_ν(η) = ∫ u, exp(-2πi ∑ᵢ uᵢ ηᵢ) ∂ν` of a Borel measure
`ν` on `d → ℝ` under the `-2πi` Fourier convention. -/
def spatialCharFun (ν : Measure (d → ℝ)) (η : d → ℝ) : ℂ :=
  ∫ u : d → ℝ, Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ)) ∂ν

/-- Definitional unfolding of `spatialCharFun`. -/
theorem spatialCharFun_def (ν : Measure (d → ℝ)) (η : d → ℝ) :
    spatialCharFun ν η =
      ∫ u : d → ℝ, Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ)) ∂ν := by
  rfl

/-- For any finite Borel measure `ν` on `d → ℝ`, `spatialCharFun ν` is continuous on `d → ℝ`. -/
@[fun_prop]
theorem continuous_spatialCharFun (ν : Measure (d → ℝ)) [IsFiniteMeasure ν] :
    Continuous (spatialCharFun ν) :=
  continuous_of_dominated
    (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun η ↦ .of_forall fun u ↦ (norm_cexp_neg_two_pi_I_sum u η).le)
    (integrable_const (1 : ℝ)) (.of_forall fun _ ↦ by fun_prop)

/-- For a probability measure `ν` on `d → ℝ`, `‖spatialCharFun ν η‖ ≤ 1` at every frequency `η`. -/
theorem norm_spatialCharFun_le_one (ν : Measure (d → ℝ)) [IsProbabilityMeasure ν] (η : d → ℝ) :
    ‖spatialCharFun ν η‖ ≤ 1 :=
  (norm_integral_le_integral_norm _).trans_eq <| by simp_rw [norm_cexp_neg_two_pi_I_sum]; simp

/-- At frequency `0`, the spatial characteristic functional of a probability measure equals `1`. -/
@[simp, grind =]
theorem spatialCharFun_zero (ν : Measure (d → ℝ)) [IsProbabilityMeasure ν] :
    spatialCharFun ν 0 = 1 := by simp [spatialCharFun_def]

/-- Hermitian symmetry `spatialCharFun ν (-η) = conj (spatialCharFun ν η)`. -/
@[simp, grind =]
theorem spatialCharFun_neg (ν : Measure (d → ℝ)) (η : d → ℝ) :
    spatialCharFun ν (-η) = conj (spatialCharFun ν η) := by
  rw [spatialCharFun_def, spatialCharFun_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only; rw [conj_cexp_neg_two_pi_I_sum u η]; congr 1
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]; ring

private lemma integral_field_norm_sq_eq_integral_spec {P_Z : Measure Ω_Z}
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (u : d → ℝ) : ∫ ω_Z, ‖Z u ω_Z‖ ^ 2 ∂P_Z = ∫ ξ : d → ℝ, f_Z ξ := by
  have hlhs : ((∫ ω_Z, ‖Z u ω_Z‖ ^ 2 ∂P_Z : ℝ) : ℂ) = ∫ ω_Z, Z u ω_Z * conj (Z u ω_Z) ∂P_Z := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun ω_Z ↦ by
      change ((‖Z u ω_Z‖ ^ 2 : ℝ) : ℂ) = Z u ω_Z * conj (Z u ω_Z)
      rw [Complex.ofReal_pow, ← Complex.mul_conj'])
  have hrhs : ∫ ω_Z, Z u ω_Z * conj (Z u ω_Z) ∂P_Z = ((∫ ξ : d → ℝ, f_Z ξ : ℝ) : ℂ) := by
    rw [hcov u u, ← integral_complex_ofReal]; exact integral_congr_ae (.of_forall fun _ ↦ by simp)
  exact Complex.ofReal_inj.mp (hlhs.trans hrhs)

private lemma integrable_field_norm_sq_prod {n : ℕ} (ν : Measure (d → ℝ)) [IsProbabilityMeasure ν]
    (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (r : Fin n) :
    Integrable (fun p : (Fin n → d → ℝ) × Ω_Z ↦ ‖Z (p.1 r) p.2‖ ^ 2)
      ((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) := by
  have hm : Measurable (fun p : (Fin n → d → ℝ) × Ω_Z ↦ ‖Z (p.1 r) p.2‖ ^ 2) := by
    have hZ_r : Measurable (fun p : (Fin n → d → ℝ) × Ω_Z ↦ Z (p.1 r) p.2) := by
      change Measurable (Function.uncurry Z ∘ fun p : (Fin n → d → ℝ) × Ω_Z ↦ (p.1 r, p.2))
      exact hZ_meas.comp (((measurable_pi_apply r).comp measurable_fst).prodMk measurable_snd)
    exact (continuous_norm.measurable.comp hZ_r).pow_const 2
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall fun S ↦ hint (S r), ?_⟩
  have hconst : (fun S : Fin n → d → ℝ ↦ ∫ ω_Z, ‖‖Z (S r) ω_Z‖ ^ 2‖ ∂P_Z) =
      fun _ ↦ ∫ ξ : d → ℝ, f_Z ξ := by
    ext S
    simp only [Real.norm_of_nonneg (sq_nonneg _), integral_field_norm_sq_eq_integral_spec hcov]
  rw [hconst]; exact integrable_const _

private lemma integrable_pair_mode_prod {n : ℕ} (ν : Measure (d → ℝ)) [IsProbabilityMeasure ν]
    (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (j l : Fin n) (ω : d → ℝ) :
    Integrable
      (fun p : (Fin n → d → ℝ) × Ω_Z ↦ Z (p.1 j) p.2 * conj (Z (p.1 l) p.2) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((p.1 j i - p.1 l i : ℝ) : ℂ) * (ω i : ℂ)))
      ((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) := by
  have hmeas_r (r : Fin n) : Measurable (fun p : (Fin n → d → ℝ) × Ω_Z ↦ Z (p.1 r) p.2) := by
    change Measurable (Function.uncurry Z ∘ fun p : (Fin n → d → ℝ) × Ω_Z ↦ (p.1 r, p.2))
    exact hZ_meas.comp (((measurable_pi_apply r).comp measurable_fst).prodMk measurable_snd)
  have hmeas_tot : Measurable (fun p : (Fin n → d → ℝ) × Ω_Z ↦
      Z (p.1 j) p.2 * conj (Z (p.1 l) p.2) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : d, ((p.1 j i - p.1 l i : ℝ) : ℂ) * (ω i : ℂ))) :=
    ((hmeas_r j).mul (Complex.continuous_conj.measurable.comp (hmeas_r l))).mul (by fun_prop)
  have hsq_j := integrable_field_norm_sq_prod ν P_Z hZ_meas hint hcov j
  have hsq_l := integrable_field_norm_sq_prod ν P_Z hZ_meas hint hcov l
  refine ((hsq_j.add hsq_l).const_mul 2⁻¹).mono' hmeas_tot.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  change ‖Z (p.1 j) p.2 * conj (Z (p.1 l) p.2) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (((p.1 j - p.1 l) i : ℝ) : ℂ) * (ω i : ℂ))‖ ≤
    2⁻¹ * (‖Z (p.1 j) p.2‖ ^ 2 + ‖Z (p.1 l) p.2‖ ^ 2)
  rw [norm_mul, norm_cexp_neg_two_pi_I_sum (p.1 j - p.1 l) ω, mul_one, norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖Z (p.1 j) p.2‖ - ‖Z (p.1 l) p.2‖)]

private lemma integral_offDiag_pair_cov (ν : Measure (d → ℝ)) [IsProbabilityMeasure ν]
    {f_Z : (d → ℝ) → ℝ} (hf_int : Integrable f_Z volume) (ω : d → ℝ) :
    ∫ q : (d → ℝ) × (d → ℝ),
      (∫ ξ : d → ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ)) *
          (f_Z ξ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ω i : ℂ))
      ∂(ν.prod ν) =
      ((∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2 : ℝ) : ℂ) := by
  let μ2 := ν.prod ν
  let φ : (d → ℝ) → (d → ℝ) → ℂ := fun u η ↦
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ))
  let G : ((d → ℝ) × (d → ℝ)) × (d → ℝ) → ℂ := fun p ↦
    (f_Z p.2 : ℂ) * (φ p.1.1 (ω - p.2) * conj (φ p.1.2 (ω - p.2)))
  have hG_aesm : AEStronglyMeasurable G (μ2.prod volume) :=
    hf_int.ofReal.aestronglyMeasurable.comp_snd.mul
      (by fun_prop : Continuous fun p : ((d → ℝ) × (d → ℝ)) × (d → ℝ) ↦
        φ p.1.1 (ω - p.2) * conj (φ p.1.2 (ω - p.2))).aestronglyMeasurable
  have hG_int : Integrable G (μ2.prod volume) := by
    have hdom : Integrable (fun p : ((d → ℝ) × (d → ℝ)) × (d → ℝ) ↦ ‖f_Z p.2‖)
        (μ2.prod volume) :=
      ((integrable_const (1 : ℝ)).mul_prod hf_int.norm).congr (.of_forall fun p ↦ by simp)
    refine hdom.mono' hG_aesm (.of_forall fun p ↦ ?_)
    dsimp only [G, φ]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      norm_cexp_neg_two_pi_I_sum p.1.1 (ω - p.2), norm_cexp_neg_two_pi_I_sum p.1.2 (ω - p.2)]
    linarith
  have hpoint (q : (d → ℝ) × (d → ℝ)) (ξ : d → ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ)) *
          (f_Z ξ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ω i : ℂ)) =
        G (q, ξ) := by
    dsimp only [G, φ]
    rw [conj_cexp_neg_two_pi_I_sum q.2 (ω - ξ), ← Complex.exp_add, mul_comm _ (f_Z ξ : ℂ),
      mul_assoc, ← Complex.exp_add]; congr 2
    have hlin : (∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ)) -
        (∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ω i : ℂ)) =
        -(∑ i : d, (q.1 i : ℂ) * (((ω - ξ) i : ℝ) : ℂ)) +
          ∑ i : d, (q.2 i : ℂ) * (((ω - ξ) i : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; push_cast; ring
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hlin
  have hlhs :
      (∫ q : (d → ℝ) × (d → ℝ),
        (∫ ξ : d → ℝ,
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ)) *
            (f_Z ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ω i : ℂ))
        ∂μ2) = ∫ q : (d → ℝ) × (d → ℝ), ∫ ξ : d → ℝ, G (q, ξ) ∂volume ∂μ2 :=
    integral_congr_ae (.of_forall fun q ↦ by
      dsimp only; rw [← integral_mul_const]; exact integral_congr_ae (.of_forall (hpoint q)))
  rw [hlhs, ← integral_prod G hG_int, integral_prod_symm G hG_int, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [G, μ2]
  rw [integral_const_mul, integral_prod_mul (fun u ↦ φ u (ω - ξ)) (fun v ↦ conj (φ v (ω - ξ))),
    show ∫ u : d → ℝ, φ u (ω - ξ) ∂ν = spatialCharFun ν (ω - ξ) from rfl,
    show ∫ v : d → ℝ, conj (φ v (ω - ξ)) ∂ν = conj (spatialCharFun ν (ω - ξ)) from integral_conj,
    Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]

private lemma integral_distinct_pair_mode_prod {n : ℕ} (ν : Measure (d → ℝ))
    [IsProbabilityMeasure ν] (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hf_int : Integrable f_Z volume)
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    {j l : Fin n} (hjl : j ≠ l) (ω : d → ℝ) :
    ∫ p : (Fin n → d → ℝ) × Ω_Z,
      (Z (p.1 j) p.2 * conj (Z (p.1 l) p.2) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : d, ((p.1 j i - p.1 l i : ℝ) : ℂ) * (ω i : ℂ))).re
      ∂((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) =
      ∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2 := by
  let μS := Measure.pi fun _ : Fin n ↦ ν
  let F : (Fin n → d → ℝ) × Ω_Z → ℂ := fun p ↦
    Z (p.1 j) p.2 * conj (Z (p.1 l) p.2) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((p.1 j i - p.1 l i : ℝ) : ℂ) * (ω i : ℂ))
  have hF_int : Integrable F (μS.prod P_Z) :=
    integrable_pair_mode_prod ν P_Z hZ_meas hint hcov j l ω
  let H : (d → ℝ) × (d → ℝ) → ℂ := fun q ↦
    (∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
      ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ω i : ℂ))
  have hH_cont : Continuous H := by
    have hc1 : Continuous (fun q : (d → ℝ) × (d → ℝ) ↦ ∫ ξ : d → ℝ,
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ)) := by
      refine continuous_of_dominated
        (fun q ↦ (by fun_prop : Continuous fun ξ : d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : d, ((q.1 i - q.2 i : ℝ) : ℂ) * (ξ i : ℂ))).aestronglyMeasurable.mul
          hf_int.ofReal.aestronglyMeasurable)
        (fun q ↦ .of_forall fun ξ ↦ ?_) hf_int.norm (.of_forall fun _ ↦ by fun_prop)
      have hn := norm_cexp_neg_two_pi_I_sum (q.2 - q.1) ξ
      simp only [Pi.sub_apply] at hn
      rw [norm_mul, ← neg_two_pi_I_sum_neg_sub q.1 q.2 ξ, hn, one_mul, Complex.norm_real]
    exact hc1.mul (by fun_prop)
  have hcplx : ∫ p : (Fin n → d → ℝ) × Ω_Z, F p ∂(μS.prod P_Z) =
      ((∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_prod F hF_int]
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hjl
    have hinner : (∫ S : Fin n → d → ℝ, (∫ ω_Z : Ω_Z, F (S, ω_Z) ∂P_Z) ∂μS) =
        ∫ q : (d → ℝ) × (d → ℝ), H q ∂(ν.prod ν) := by
      trans ∫ S : Fin n → d → ℝ, H (S j, S l) ∂(Measure.pi fun _ : Fin n ↦ ν)
      · exact integral_congr_ae (.of_forall fun S ↦ by
          dsimp only [F, H]; rw [integral_mul_const, hcov (S j) (S l)])
      · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hH_cont.aestronglyMeasurable]
    rw [hinner, integral_offDiag_pair_cov ν hf_int ω]
  have hre := congrArg Complex.re hcplx
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF_int] at hre
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, F] using hre

/-- Product-measure integrability of `offDiagIrregularPeriodogram` on `((Fin n → d → ℝ) × Ω_Z)`
under Matsuda–Yajima stochastic sampling. -/
theorem integrable_offDiagIrregularPeriodogram_prod {n : ℕ} (ν : Measure (d → ℝ))
    [IsProbabilityMeasure ν] (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (ω : d → ℝ) :
    Integrable
      (fun p : (Fin n → d → ℝ) × Ω_Z ↦
        offDiagIrregularPeriodogram p.1 (fun j ↦ Z (p.1 j) p.2) ω)
      ((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) := by
  simp_rw [offDiagIrregularPeriodogram_def]
  by_cases hcard : 2 ≤ Fintype.card (Fin n) <;> simp only [hcard, ↓reduceIte]
  · exact (integrable_finsetSum _ fun q _ ↦ Complex.reCLM.integrable_comp
      (integrable_pair_mode_prod ν P_Z hZ_meas hint hcov q.1 q.2 ω)).const_mul _
  · exact integrable_zero _ _ _

/-- Product-measure integrability of `irregularSpatialPeriodogram` at unit weights on
`((Fin n → d → ℝ) × Ω_Z)` under Matsuda–Yajima stochastic sampling. -/
theorem integrable_irregularSpatialPeriodogram_prod {n : ℕ} (ν : Measure (d → ℝ))
    [IsProbabilityMeasure ν] (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z))
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (ω : d → ℝ) :
    Integrable
      (fun p : (Fin n → d → ℝ) × Ω_Z ↦
        irregularSpatialPeriodogram p.1 (fun _ ↦ 1) (fun j ↦ Z (p.1 j) p.2) ω)
      ((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) := by
  have hcplx : Integrable
      (fun p : (Fin n → d → ℝ) × Ω_Z ↦
        (irregularSpatialPeriodogram p.1 (fun _ ↦ 1) (fun j ↦ Z (p.1 j) p.2) ω : ℂ))
      ((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) := by
    simp_rw [ofReal_irregularSpatialPeriodogram_eq_sum, map_one, one_mul]
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        integrable_pair_mode_prod ν P_Z hZ_meas hint hcov j l ω).const_mul _
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hcplx

/-- **Matsuda–Yajima unbiased off-diagonal expectation**: for `2 ≤ n` i.i.d. sampling locations
with probability law `ν` independent of a stationary random field `Z` with integrable spectral
density `f_Z`, the expected off-diagonal irregular periodogram equals the blurred spectrum
`∫ ξ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2` with zero shot-noise floor. -/
theorem integral_offDiagIrregularPeriodogram_prod {n : ℕ} (hn : 2 ≤ n) (ν : Measure (d → ℝ))
    [IsProbabilityMeasure ν] (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hf_int : Integrable f_Z volume)
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (ω : d → ℝ) :
    ∫ p : (Fin n → d → ℝ) × Ω_Z,
      offDiagIrregularPeriodogram p.1 (fun j ↦ Z (p.1 j) p.2) ω
      ∂((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) =
      ∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2 := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  simp_rw [offDiagIrregularPeriodogram_def, ite_eq_left hcard, Fintype.card_fin]
  have hint_re (q : Fin n × Fin n) : Integrable
      (fun p : (Fin n → d → ℝ) × Ω_Z ↦
        (Z (p.1 q.1) p.2 * conj (Z (p.1 q.2) p.2) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : d, ((p.1 q.1 i - p.1 q.2 i : ℝ) : ℂ) * (ω i : ℂ))).re)
      ((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) :=
    Complex.reCLM.integrable_comp (integrable_pair_mode_prod ν P_Z hZ_meas hint hcov q.1 q.2 ω)
  rw [integral_const_mul, integral_finsetSum _ fun q _ ↦ hint_re q]
  set S := {q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) | q.1 ≠ q.2}
  have hsum : (∑ q ∈ S,
      ∫ p : (Fin n → d → ℝ) × Ω_Z,
        (Z (p.1 q.1) p.2 * conj (Z (p.1 q.2) p.2) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : d, ((p.1 q.1 i - p.1 q.2 i : ℝ) : ℂ) * (ω i : ℂ))).re
        ∂((Measure.pi fun _ : Fin n ↦ ν).prod P_Z)) =
      (#S : ℝ) * ∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2 := by
    trans ∑ _q ∈ S, ∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2
    · exact Finset.sum_congr rfl fun q hq ↦
        integral_distinct_pair_mode_prod ν P_Z hZ_meas hf_int hint hcov
          (Finset.mem_filter.mp hq).2 ω
    · simp
  have hcard_S : (#S : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    simpa only [Fintype.card_fin] using (card_offDiagFilter (ι := Fin n))
  have hprod_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    exact mul_ne_zero (by linarith) (by linarith)
  rw [hsum, hcard_S, inv_mul_cancel_left₀ hprod_ne]

/-- **Matsuda–Yajima shot-noise plus blurred-spectrum decomposition**: for `1 ≤ n` i.i.d. sampling
locations with probability law `ν` independent of a stationary random field `Z` with integrable
spectral density `f_Z`, the expected unit-weight irregular periodogram equals the diagonal
shot-noise floor `∫ ξ, f_Z ξ` plus `(n - 1) * ∫ ξ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2`. -/
theorem integral_irregularSpatialPeriodogram_prod {n : ℕ} (hn : 1 ≤ n) (ν : Measure (d → ℝ))
    [IsProbabilityMeasure ν] (P_Z : Measure Ω_Z) [IsProbabilityMeasure P_Z]
    {Z : (d → ℝ) → Ω_Z → ℂ} {f_Z : (d → ℝ) → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hf_int : Integrable f_Z volume)
    (hint : ∀ u, Integrable (fun ω_Z ↦ ‖Z u ω_Z‖ ^ 2) P_Z)
    (hcov : ∀ u v : d → ℝ, ∫ ω_Z, Z u ω_Z * conj (Z v ω_Z) ∂P_Z =
      ∫ ξ : d → ℝ, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : d, ((u i - v i : ℝ) : ℂ) * (ξ i : ℂ)) * (f_Z ξ : ℂ))
    (ω : d → ℝ) :
    ∫ p : (Fin n → d → ℝ) × Ω_Z,
      irregularSpatialPeriodogram p.1 (fun _ ↦ 1) (fun j ↦ Z (p.1 j) p.2) ω
      ∂((Measure.pi fun _ : Fin n ↦ ν).prod P_Z) =
      (∫ ξ : d → ℝ, f_Z ξ) +
        ((n : ℝ) - 1) * ∫ ξ : d → ℝ, f_Z ξ * ‖spatialCharFun ν (ω - ξ)‖ ^ 2 := by
  let μS := Measure.pi fun _ : Fin n ↦ ν
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hsq_int (j : Fin n) :
      Integrable (fun p : (Fin n → d → ℝ) × Ω_Z ↦ ‖Z (p.1 j) p.2‖ ^ 2) (μS.prod P_Z) :=
    integrable_field_norm_sq_prod ν P_Z hZ_meas hint hcov j
  have hsq_val (j : Fin n) :
      ∫ p : (Fin n → d → ℝ) × Ω_Z, ‖Z (p.1 j) p.2‖ ^ 2 ∂(μS.prod P_Z) =
        ∫ ξ : d → ℝ, f_Z ξ := by
    rw [integral_prod _ (hsq_int j)]
    simp_rw [integral_field_norm_sq_eq_integral_spec hcov]; simp
  have hpt : (fun p : (Fin n → d → ℝ) × Ω_Z ↦
        irregularSpatialPeriodogram p.1 (fun _ ↦ 1) (fun j ↦ Z (p.1 j) p.2) ω) =
      fun p ↦ (n : ℝ)⁻¹ * (∑ j : Fin n, ‖Z (p.1 j) p.2‖ ^ 2) +
        ((n : ℝ) - 1) * offDiagIrregularPeriodogram p.1 (fun j ↦ Z (p.1 j) p.2) ω := by
    ext p
    simpa only [Fintype.card_fin] using
      irregularSpatialPeriodogram_const_one_eq_add_offDiag p.1 (fun j ↦ Z (p.1 j) p.2) ω hcard
  rw [hpt, integral_add ((integrable_finsetSum Finset.univ fun j _ ↦ hsq_int j).const_mul _)
    ((integrable_offDiagIrregularPeriodogram_prod ν P_Z hZ_meas hint hcov ω).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hsq_int j]
  simp_rw [hsq_val]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (n : ℝ)⁻¹ * ∑ _j : Fin n, (∫ ξ : d → ℝ, f_Z ξ) = ∫ ξ : d → ℝ, f_Z ξ by
    simp [inv_mul_cancel_left₀ hn_ne]]
  congr 1
  by_cases hn2 : 2 ≤ n
  · rw [integral_const_mul,
      integral_offDiagIrregularPeriodogram_prod hn2 ν P_Z hZ_meas hf_int hint hcov ω]
  · obtain rfl : n = 1 := by omega
    simp

end MatsudaYajima

end PaperLib.ProbabilityTheory
