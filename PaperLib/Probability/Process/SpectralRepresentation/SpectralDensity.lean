module

public import PaperLib.Probability.Process.SpectralRepresentation.CramerRozanov
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral Density Matrices, Discrete Lévy–Rozanov Inversion, and Sharpness Witnesses

This module completes the discrete-time spectral theory of multivariate wide-sense stationary
sequences on top of `PaperLib.Probability.Process.SpectralRepresentation.CramerRozanov`:

1. **Discrete spectral density matrices under `ℓ¹(ℤ)` correlation summability
   (`discreteSpectralDensity`)**:
   proves continuity on `ℝ`, `2π`-periodicity, Fourier inversion `B_{uν}(τ) = ∫_{[0, 2π)} e^{iωτ}
   f_{uν}(ω) dω`, Borel subset recovery `F_{uν}(A) = ∫_A f_{uν}(λ) dλ` for all measurable
   `A ⊆ [0, 2π)`, Hermitian symmetry `(f(ω)).IsHermitian`, and positive semidefiniteness
   `(f(ω)).PosSemidef`.
2. **Discrete Lévy–Rozanov interval inversion formula
   (`tendsto_levyRozanov_interval_general`, `tendsto_levyRozanov_interval`)**:
   establishes uniform boundedness (`≤ 1 + 2π`) and pointwise convergence (`→ (π - θ)/2` on
   `(0, 2π)`) of the Dirichlet sine partial sums `∑_{k=1}^N sin(kθ)/k`, and proves recovery of
   `spectralDistMatrix hη u ν (Set.Ioo λ₁ λ₂)` from truncated correlation series at continuity
   endpoints `0 < λ₁ < λ₂ < 2π`.
3. **Nontrivial base-case and sharpness witnesses (under standard Lean axioms)
   (`whiteNoiseStationarySeq`, `diracModeStationarySeq`)**:
   * odd-Fourier white noise on `(AddCircle (2π), haarAddCircle)` with flat spectral density
     `(2π)⁻¹` and uniform spectral measure on `[0, 2π)`;
   * centered unit-variance time-constant sequences with atomic Dirac spectrum at `{0}`, refuting
     both `ℓ¹(ℤ)` correlation summability and existence of any Lebesgue-integrable spectral density
     on `[0, 2π)`.

## Main declarations

* `PaperLib.ProbabilityTheory.discreteSpectralDensity`,
  `PaperLib.ProbabilityTheory.continuous_discreteSpectralDensity_apply`,
  `PaperLib.ProbabilityTheory.norm_discreteSpectralDensity_apply_le`,
  `PaperLib.ProbabilityTheory.norm_discreteSpectralDensity_stationaryCorrMatrix_le`,
  `PaperLib.ProbabilityTheory.stationaryCorrMatrix_eq_setIntegral_discreteSpectralDensity`,
  `PaperLib.ProbabilityTheory.spectralDistMatrix_apply_eq_setIntegral_discreteSpectralDensity`,
  `PaperLib.ProbabilityTheory.isHermitian_discreteSpectralDensity_of_isPosDefKernel`,
  `PaperLib.ProbabilityTheory.isHermitian_discreteSpectralDensity`,
  `PaperLib.ProbabilityTheory.posSemidef_discreteSpectralDensity`:
  discrete spectral density matrix, uniform `ℓ¹(ℤ)` norm bound, Fourier/Borel recovery, and
  Hermitian positive semidefiniteness.
* `PaperLib.ProbabilityTheory.abs_sum_Icc_sin_div_le`,
  `PaperLib.ProbabilityTheory.tendsto_sum_Icc_sin_div`,
  `PaperLib.ProbabilityTheory.tendsto_levyRozanov_interval_general`,
  `PaperLib.ProbabilityTheory.tendsto_levyRozanov_interval`:
  Dirichlet sine partial-sum estimates and discrete Lévy–Rozanov interval inversion.
* `PaperLib.ProbabilityTheory.whiteNoiseStationarySeq`,
  `PaperLib.ProbabilityTheory.isMultiWideSenseStationarySeq_whiteNoiseStationarySeq`,
  `PaperLib.ProbabilityTheory.discreteSpectralDensity_whiteNoiseStationarySeq`,
  `PaperLib.ProbabilityTheory.spectralDistMatrix_whiteNoiseStationarySeq`:
  concrete orthonormal white-noise witness with flat spectral density `(2π)⁻¹`.
* `PaperLib.ProbabilityTheory.isMultiWideSenseStationarySeq_timeConstant`,
  `PaperLib.ProbabilityTheory.not_summable_stationaryCorrMatrix_timeConstant`,
  `PaperLib.ProbabilityTheory.spectralDistMatrix_timeConstant_singleton_zero`,
  `PaperLib.ProbabilityTheory.not_exists_integrableOn_spectralDistMatrix_timeConstant`,
  `PaperLib.ProbabilityTheory.diracModeStationarySeq`:
  atomic Dirac time-constant witness demonstrating sharpness of `ℓ¹(ℤ)` summability.
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace intervalIntegral Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Spectral Density Matrix under `ℓ¹(ℤ)` Correlation Summability -/

section SpectralDensity

/-- The **discrete spectral density matrix** `f(ω)` of a matrix sequence `B : ℤ → Matrix (Fin q)
(Fin q) ℂ` at angular frequency `ω : ℝ`, with `(u, ν)`-entry
`(2 * π)⁻¹ * ∑' τ : ℤ, B τ u ν * exp(-i ω τ)`. -/
noncomputable def discreteSpectralDensity {q : ℕ} (B : ℤ → Matrix (Fin q) (Fin q) ℂ) (ω : ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun u ν ↦
    (2 * Real.pi)⁻¹ * ∑' τ : ℤ, B τ u ν * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))

/-- Definitional formula for `discreteSpectralDensity`. -/
theorem discreteSpectralDensity_def {q : ℕ} (B : ℤ → Matrix (Fin q) (Fin q) ℂ) (ω : ℝ) :
    discreteSpectralDensity B ω =
      Matrix.of fun u ν ↦
        (2 * Real.pi)⁻¹ * ∑' τ : ℤ, B τ u ν * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) := by rfl

@[simp, grind =]
theorem discreteSpectralDensity_apply {q : ℕ} (B : ℤ → Matrix (Fin q) (Fin q) ℂ) (ω : ℝ)
    (u ν : Fin q) :
    discreteSpectralDensity B ω u ν =
      (2 * Real.pi)⁻¹ * ∑' τ : ℤ, B τ u ν * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) := by rfl

/-- `discreteSpectralDensity B` is `2π`-periodic in the angular frequency `ω`. -/
theorem discreteSpectralDensity_periodic {q : ℕ} (B : ℤ → Matrix (Fin q) (Fin q) ℂ) :
    Function.Periodic (discreteSpectralDensity B) (2 * Real.pi) := by
  intro ω
  ext u ν
  simp only [discreteSpectralDensity_apply]
  congr 1
  refine tsum_congr fun τ ↦ ?_
  congr 1
  have hsplit : -Complex.I * (((ω + 2 * Real.pi : ℝ) : ℂ)) * (τ : ℂ) =
      (-Complex.I * (ω : ℂ) * (τ : ℂ)) + ((-τ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-τ), mul_one]

private theorem norm_exp_neg_I_mul (ω : ℝ) (τ : ℤ) :
    ‖Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))‖ = 1 := by
  have h : -Complex.I * (ω : ℂ) * (τ : ℂ) = (((-(ω * τ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_I_mul (ω : ℝ) (τ : ℤ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))‖ = 1 := by
  have h : Complex.I * (ω : ℂ) * (τ : ℂ) = (((ω * τ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Under `ℓ¹(ℤ)` summability of `τ ↦ B τ u ν`, `ω ↦ discreteSpectralDensity B ω u ν` is
continuous on `ℝ`. -/
theorem continuous_discreteSpectralDensity_apply_of_summable {q : ℕ}
    {B : ℤ → Matrix (Fin q) (Fin q) ℂ} {u ν : Fin q}
    (hsum : Summable fun τ : ℤ ↦ B τ u ν) :
    Continuous fun ω : ℝ ↦ discreteSpectralDensity B ω u ν := by
  simp only [discreteSpectralDensity_apply]
  refine continuous_const.mul <| continuous_tsum (fun τ ↦ by fun_prop) hsum.norm fun τ ω ↦ ?_
  rw [norm_mul, norm_exp_neg_I_mul, mul_one]

/-- Under `ℓ¹(ℤ)` summability of `τ ↦ stationaryCorrMatrix η P τ u ν`, the `(u, ν)`-entry of
`discreteSpectralDensity (stationaryCorrMatrix η P)` is continuous on `ℝ`. -/
theorem continuous_discreteSpectralDensity_apply {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} {u ν : Fin q}
    (hsum : Summable fun τ : ℤ ↦ stationaryCorrMatrix η P τ u ν) :
    Continuous fun ω : ℝ ↦ discreteSpectralDensity (stationaryCorrMatrix η P) ω u ν :=
  continuous_discreteSpectralDensity_apply_of_summable hsum

/-- Under `ℓ¹(ℤ)` summability of `τ ↦ B τ u ν`, the `(u, ν)`-entry of `discreteSpectralDensity B`
is uniformly bounded on `ℝ` by `(2 * Real.pi)⁻¹ * ∑' τ : ℤ, ‖B τ u ν‖`. -/
theorem norm_discreteSpectralDensity_apply_le {q : ℕ} {B : ℤ → Matrix (Fin q) (Fin q) ℂ}
    {u ν : Fin q} (hsum : Summable fun τ : ℤ ↦ B τ u ν) (ω : ℝ) :
    ‖discreteSpectralDensity B ω u ν‖ ≤ (2 * Real.pi)⁻¹ * ∑' τ : ℤ, ‖B τ u ν‖ := by
  rw [discreteSpectralDensity_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  gcongr
  have hsumm : Summable fun τ : ℤ ↦
      B τ u ν * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) :=
    Summable.of_norm <| hsum.norm.congr fun τ ↦ by rw [norm_mul, norm_exp_neg_I_mul, mul_one]
  exact (norm_tsum_le_tsum_norm hsumm.norm).trans_eq <|
    tsum_congr fun τ ↦ by rw [norm_mul, norm_exp_neg_I_mul, mul_one]

/-- Uniform bound `‖f_{uν}(ω)‖ ≤ (2π)⁻¹ ∑' τ, ‖B_{uν}(τ)‖` for the discrete spectral density of a
wide-sense stationary correlation matrix. -/
theorem norm_discreteSpectralDensity_stationaryCorrMatrix_le {q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} {u ν : Fin q}
    (hsum : Summable fun τ : ℤ ↦ stationaryCorrMatrix η P τ u ν) (ω : ℝ) :
    ‖discreteSpectralDensity (stationaryCorrMatrix η P) ω u ν‖ ≤
      (2 * Real.pi)⁻¹ * ∑' τ : ℤ, ‖stationaryCorrMatrix η P τ u ν‖ :=
  norm_discreteSpectralDensity_apply_le hsum ω

private theorem setIntegral_Ico_exp_int (k : ℤ) :
    (∫ ω in Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [Real.volume_real_Ico_of_le Real.two_pi_pos.le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hck : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun ω ↦ Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (x : ℂ) * (k : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * (k : ℂ))
          (Complex.I * (k : ℂ)) x := by
        have hc := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).mul_const (k : ℂ)
        exact hc.congr_deriv (by simp)
      have h2 := (h1.cexp).div_const (Complex.I * (k : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hck] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (k : ℂ))).intervalIntegrable _ _)]
    dsimp only [F]
    have h2pi : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I k]
    simp

/-- **Fourier recovery from the discrete spectral density.** Under `ℓ¹(ℤ)` summability of
`τ ↦ stationaryCorrMatrix η P τ u ν`, integrating `e^{iωτ} f_{uν}(ω)` over `[0, 2π)` recovers
`stationaryCorrMatrix η P τ u ν`. -/
theorem stationaryCorrMatrix_eq_setIntegral_discreteSpectralDensity {q : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} {u ν : Fin q}
    (hsum : Summable fun τ : ℤ ↦ stationaryCorrMatrix η P τ u ν) (τ₀ : ℤ) :
    stationaryCorrMatrix η P τ₀ u ν =
      ∫ ω in Set.Ico 0 (2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) * (τ₀ : ℂ)) *
          discreteSpectralDensity (stationaryCorrMatrix η P) ω u ν := by
  let μI : Measure ℝ := volume.restrict (Set.Ico 0 (2 * Real.pi))
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; finiteness⟩
  let g : ℤ → ℝ → ℂ := fun τ ω ↦
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * stationaryCorrMatrix η P τ u ν *
      Complex.exp (Complex.I * (ω : ℂ) * ((τ₀ - τ : ℤ) : ℂ))
  have hpoint : ∀ ω : ℝ,
      Complex.exp (Complex.I * (ω : ℂ) * (τ₀ : ℂ)) *
        discreteSpectralDensity (stationaryCorrMatrix η P) ω u ν = ∑' τ : ℤ, g τ ω := by
    intro ω
    rw [discreteSpectralDensity_apply, ← mul_assoc, mul_comm _ (((2 * Real.pi)⁻¹ : ℝ) : ℂ),
      mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun τ ↦ ?_
    dsimp only [g]
    have hexp : Complex.exp (Complex.I * (ω : ℂ) * (τ₀ : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
          Complex.exp (Complex.I * (ω : ℂ) * ((τ₀ - τ : ℤ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (τ₀ : ℂ)) *
          (stationaryCorrMatrix η P τ u ν * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))))
        = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * stationaryCorrMatrix η P τ u ν *
            (Complex.exp (Complex.I * (ω : ℂ) * (τ₀ : ℂ)) *
              Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) := by ring
      _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * stationaryCorrMatrix η P τ u ν *
            Complex.exp (Complex.I * (ω : ℂ) * ((τ₀ - τ : ℤ) : ℂ)) := by rw [hexp]
  simp_rw [hpoint]
  have hg_meas : ∀ τ : ℤ, AEStronglyMeasurable (g τ) μI := fun τ ↦ by
    dsimp only [g]; fun_prop
  have hg_norm : ∀ τ ω, ‖g τ ω‖ = (2 * Real.pi)⁻¹ * ‖stationaryCorrMatrix η P τ u ν‖ := by
    intro τ ω
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have htsum_lt : (∑' τ : ℤ, ∫⁻ ω, ‖g τ ω‖ₑ ∂μI) ≠ ∞ := by
    have hterm : ∀ τ : ℤ, (∫⁻ ω, ‖g τ ω‖ₑ ∂μI) =
        ENNReal.ofReal (‖stationaryCorrMatrix η P τ u ν‖) := by
      intro τ
      simp_rw [← ofReal_norm, hg_norm τ, lintegral_const]
      rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.two_pi_pos.ne']
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum.norm]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hg_meas htsum_lt]
  have hterm_int : ∀ τ : ℤ, (∫ ω, g τ ω ∂μI) =
      if τ = τ₀ then stationaryCorrMatrix η P τ₀ u ν else 0 := by
    intro τ
    dsimp only [g, μI]
    rw [integral_const_mul, setIntegral_Ico_exp_int (τ₀ - τ)]
    by_cases hτ : τ = τ₀
    · subst hτ
      simp only [sub_self, ↓reduceIte]
      push_cast
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [hpi]
    · have hsub : τ₀ - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
      simp [hτ, hsub]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

private theorem integral_norm_lp_two_le {σ : Measure ℝ} [IsFiniteMeasure σ] (g : Lp ℂ 2 σ) :
    (∫ x, ‖g x‖ ∂σ) ≤ (σ.real Set.univ) ^ (1 / (2 : ℝ)) * ‖g‖ := by
  have h2 : eLpNorm (⇑g) 1 σ ≤ σ Set.univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) * eLpNorm (⇑g) 2 σ := by
    rw [mul_comm]
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (Lp.aestronglyMeasurable g)
  rw [show (1 / (1 : ℝ) - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num] at h2
  have hfin : σ Set.univ ^ (1 / (2 : ℝ)) * eLpNorm (⇑g) 2 σ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top σ _))
      (Lp.eLpNorm_ne_top g)
  have h3 := (ENNReal.toReal_mono hfin h2).trans_eq
    (by rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def, ← Lp.norm_def])
  rwa [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)] at h3

private theorem clm_eq_of_eq_on_fourierModeLp {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hsupp : σ (Set.Ico 0 (2 * Real.pi))ᶜ = 0) {Λ₁ Λ₂ : Lp ℂ 2 σ →L[ℂ] ℂ}
    (hagree : ∀ τ : ℤ, Λ₁ (fourierModeLp σ τ) = Λ₂ (fourierModeLp σ τ)) : Λ₁ = Λ₂ := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourierModeLp σ)), Λ₁ g = Λ₂ g := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨τ, rfl⟩; exact hagree τ
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
    | smul _ _ _ ih => rw [map_smul, map_smul, ih]
  ext1 g
  have htop : g ∈ (Submodule.span ℂ (Set.range (fourierModeLp σ))).topologicalClosure := by
    rw [span_fourierModeLp_closure_eq_top hsupp]; trivial
  exact closure_minimal (fun y hy ↦ hspan y hy) (isClosed_eq Λ₁.continuous Λ₂.continuous) htop

/-- **Borel subset recovery from the discrete spectral density.** Under `ℓ¹(ℤ)` summability of
`τ ↦ stationaryCorrMatrix η P τ u ν`, `spectralDistMatrix hη u ν` agrees with the Lebesgue integral
of `discreteSpectralDensity (stationaryCorrMatrix η P) · u ν` on every Borel subset
`A ⊆ Set.Ico 0 (2 * Real.pi)`. -/
theorem spectralDistMatrix_apply_eq_setIntegral_discreteSpectralDensity {q : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω}
    (hη : IsMultiWideSenseStationarySeq η P) {u ν : Fin q}
    (hsum : Summable fun τ : ℤ ↦ stationaryCorrMatrix η P τ u ν)
    {A : Set ℝ} (hA_sub : A ⊆ Set.Ico 0 (2 * Real.pi)) (hA : MeasurableSet A) :
    spectralDistMatrix hη u ν A =
      ∫ x in A, discreteSpectralDensity (stationaryCorrMatrix η P) x u ν := by
  let I : Set ℝ := Set.Ico 0 (2 * Real.pi)
  let F := spectralDistMatrix hη u ν
  let μL : Measure ℝ := volume.restrict I
  have hfinL : IsFiniteMeasure μL :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; finiteness⟩
  let σ : Measure ℝ := F.variation + μL
  have hsupp_σ : σ Iᶜ = 0 := by
    simp [σ, F, μL, I, variation_spectralDistMatrix_compl_Ico,
      Measure.restrict_apply measurableSet_Ico.compl]
  let dens : ℝ → ℂ := fun x ↦ discreteSpectralDensity (stationaryCorrMatrix η P) x u ν
  have hdens_cont : Continuous dens := continuous_discreteSpectralDensity_apply hsum
  let M : ℝ := (2 * Real.pi)⁻¹ * ∑' τ : ℤ, ‖stationaryCorrMatrix η P τ u ν‖
  have hdens_bdd : ∀ x : ℝ, ‖dens x‖ ≤ M :=
    norm_discreteSpectralDensity_stationaryCorrMatrix_le hsum
  have hint_σ : ∀ g : Lp ℂ 2 σ, Integrable (⇑g) σ := fun g ↦ (Lp.memLp g).integrable one_le_two
  let Λ₁ : Lp ℂ 2 σ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; F]
        map_add' := fun g₁ g₂ ↦ by
          have hae := (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).ae_eq
            (Lp.coeFn_add g₁ g₂)
          rw [VectorMeasure.integral_congr_ae hae, VectorMeasure.integral_add
            ((hint_σ g₁).mono_measure (Measure.le_add_right le_rfl))
            ((hint_σ g₂).mono_measure (Measure.le_add_right le_rfl))]
        map_smul' := fun c g ↦ by
          have hae := (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).ae_eq
            (Lp.coeFn_smul c g)
          rw [VectorMeasure.integral_congr_ae hae, VectorMeasure.integral_eq_setToFun,
            VectorMeasure.integral_eq_setToFun, RingHom.id_apply, smul_eq_mul]
          exact setToFun_smul _ (fun c s x ↦ by change (c * x) * F s = c * (x * F s); ring) c (⇑g) }
      (‖ContinuousLinearMap.mul ℝ ℂ‖ * (σ.real Set.univ) ^ (1 / (2 : ℝ)))
      fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine VectorMeasure.norm_integral_le_integral_norm.trans ?_; rw [mul_assoc]; gcongr
        exact (integral_mono_measure (Measure.le_add_right le_rfl)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (hint_σ g).norm).trans
          (integral_norm_lp_two_le g)
  let Λ₂ : Lp ℂ 2 σ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ x, g x * dens x ∂μL
        map_add' := fun g₁ g₂ ↦ by
          have hi (g : Lp ℂ 2 σ) : Integrable (fun x ↦ g x * dens x) μL :=
            (((hint_σ g).mono_measure (Measure.le_add_left le_rfl)).bdd_mul
              hdens_cont.aestronglyMeasurable (Eventually.of_forall hdens_bdd)).congr
              (Eventually.of_forall fun _ ↦ mul_comm _ _)
          have hae : (fun x ↦ (g₁ + g₂) x * dens x) =ᵐ[μL]
              fun x ↦ g₁ x * dens x + g₂ x * dens x := by
            filter_upwards [(Measure.absolutelyContinuous_of_le
              (Measure.le_add_left le_rfl)).ae_eq (Lp.coeFn_add g₁ g₂)] with x hx
            rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add (hi g₁) (hi g₂)]
        map_smul' := fun c g ↦ by
          have hae : (fun x ↦ (c • g) x * dens x) =ᵐ[μL] fun x ↦ c * (g x * dens x) := by
            filter_upwards [(Measure.absolutelyContinuous_of_le
              (Measure.le_add_left le_rfl)).ae_eq (Lp.coeFn_smul c g)] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      (M * (σ.real Set.univ) ^ (1 / (2 : ℝ)))
      fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hiL : Integrable (fun x ↦ ‖g x‖) μL :=
          ((hint_σ g).mono_measure (Measure.le_add_left le_rfl)).norm
        calc
          ‖∫ x, g x * dens x ∂μL‖ ≤ ∫ x, ‖g x * dens x‖ ∂μL := norm_integral_le_integral_norm _
          _ ≤ ∫ x, M * ‖g x‖ ∂μL := integral_mono ((hiL.const_mul M).mono'
              ((Lp.aestronglyMeasurable g).mono_ac
                (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
                |>.mul hdens_cont.aestronglyMeasurable).norm
              (Eventually.of_forall fun x ↦ by
                rw [norm_norm, norm_mul, mul_comm]; gcongr; exact hdens_bdd x))
              (hiL.const_mul M) fun x ↦ by rw [norm_mul, mul_comm]; gcongr; exact hdens_bdd x
          _ = M * ∫ x, ‖g x‖ ∂μL := integral_const_mul M _
          _ ≤ M * ((σ.real Set.univ) ^ (1 / (2 : ℝ)) * ‖g‖) := by
            gcongr; exact (integral_mono_measure (Measure.le_add_left le_rfl)
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (hint_σ g).norm).trans
              (integral_norm_lp_two_le g)
          _ = M * (σ.real Set.univ) ^ (1 / (2 : ℝ)) * ‖g‖ := by ring
  have hΛ_eq : Λ₁ = Λ₂ := clm_eq_of_eq_on_fourierModeLp hsupp_σ fun τ ↦ by
    have h1 : Λ₁ (fourierModeLp σ τ) = stationaryCorrMatrix η P τ u ν := by
      change (∫ᵛ x, (fourierModeLp σ τ) x ∂[ContinuousLinearMap.mul ℝ ℂ; F]) = _
      rw [VectorMeasure.integral_congr_ae
        ((Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).ae_eq
          (coeFn_fourierModeLp σ τ)),
        ← stationaryCorrMatrix_eq_integral_spectralDistMatrix hη u ν τ]
    have h2 : Λ₂ (fourierModeLp σ τ) = stationaryCorrMatrix η P τ u ν := by
      change (∫ x, (fourierModeLp σ τ) x * dens x ∂μL) = _
      have hae := ((Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_eq
        (coeFn_fourierModeLp σ τ)).mono fun x hx ↦ congrArg (· * dens x) hx
      rw [integral_congr_ae hae,
        ← stationaryCorrMatrix_eq_setIntegral_discreteSpectralDensity hsum τ]
    exact h1.trans h2.symm
  let indA := indicatorConstLp 2 hA (measure_ne_top σ A) (1 : ℂ)
  have hval := congrArg (fun L : Lp ℂ 2 σ →L[ℂ] ℂ ↦ L indA) hΛ_eq
  have hLHS : Λ₁ indA = F A := by
    change (∫ᵛ x, indA x ∂[ContinuousLinearMap.mul ℝ ℂ; F]) = F A
    rw [VectorMeasure.integral_congr_ae
      ((Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).ae_eq
        (@indicatorConstLp_coeFn _ _ _ 2 σ _ A hA (measure_ne_top σ A) (1 : ℂ))),
      VectorMeasure.integral_eq_setToFun,
      setToFun_indicator_const _ hA (measure_ne_top F.variation A) (1 : ℂ)]
    exact one_mul (F A)
  have hRHS : Λ₂ indA = ∫ x in A, dens x := by
    change (∫ x, indA x * dens x ∂μL) = ∫ x in A, dens x
    have hae' : (fun x ↦ indA x * dens x) =ᵐ[μL] A.indicator dens := by
      filter_upwards [(Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_eq
        (@indicatorConstLp_coeFn _ _ _ 2 σ _ A hA (measure_ne_top σ A) (1 : ℂ))] with x hx
      rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA]
    rw [integral_congr_ae hae', integral_indicator hA, Measure.restrict_restrict hA,
      Set.inter_eq_self_of_subset_left hA_sub]
  exact hLHS.symm.trans (hval.trans hRHS)

/-- **Hermitian symmetry of the discrete spectral density matrix.** For any positive-definite
matrix kernel `B : ℤ → Matrix (Fin q) (Fin q) ℂ`, `discreteSpectralDensity B ω` is Hermitian at
every frequency `ω : ℝ`. -/
theorem isHermitian_discreteSpectralDensity_of_isPosDefKernel {q : ℕ}
    {B : ℤ → Matrix (Fin q) (Fin q) ℂ} (hB : Matrix.IsPosDefKernel B) (ω : ℝ) :
    (discreteSpectralDensity B ω).IsHermitian := by
  ext u ν
  simp only [Matrix.conjTranspose_apply, RCLike.star_def,
    discreteSpectralDensity_apply, map_mul, conj_ofReal]
  congr 1
  have htsum_conj : conj (∑' τ : ℤ, B τ ν u * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) =
      ∑' τ : ℤ, conj (B τ ν u * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) :=
    Complex.conjCLE.map_tsum
  rw [htsum_conj, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun τ ↦ ?_
  have hexp_eq : conj (-Complex.I * (ω : ℂ) * ((-τ : ℤ) : ℂ)) =
      -Complex.I * (ω : ℂ) * (τ : ℂ) := by
    push_cast; simp [conj_I, conj_ofReal]
  rw [Equiv.neg_apply, map_mul, hB.apply_eq_conj_neg_swap (-τ) ν u, neg_neg, conj_conj,
    ← Complex.exp_conj, hexp_eq]

/-- For any wide-sense stationary sequence `η`,
`discreteSpectralDensity (stationaryCorrMatrix η P) ω` is Hermitian at every `ω : ℝ`. -/
theorem isHermitian_discreteSpectralDensity {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} (hη : IsMultiWideSenseStationarySeq η P) (ω : ℝ) :
    (discreteSpectralDensity (stationaryCorrMatrix η P) ω).IsHermitian :=
  isHermitian_discreteSpectralDensity_of_isPosDefKernel hη.isPosDefKernel_stationaryCorrMatrix ω

private theorem integrableOn_of_continuous_subset_Ico {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) {a b : ℝ} {A : Set ℝ} (hA : A ⊆ Set.Ico a b) :
    IntegrableOn f A volume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hA.trans Set.Ico_subset_Icc_self)

/-- **Positive semidefiniteness of the discrete spectral density matrix.** For any wide-sense
stationary sequence `η` with entrywise summable correlation sequence,
`discreteSpectralDensity (stationaryCorrMatrix η P) ω` is positive semidefinite at every `ω : ℝ`. -/
theorem posSemidef_discreteSpectralDensity {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} (hη : IsMultiWideSenseStationarySeq η P)
    (hsum : ∀ u ν, Summable fun τ : ℤ ↦ stationaryCorrMatrix η P τ u ν) (ω : ℝ) :
    (discreteSpectralDensity (stationaryCorrMatrix η P) ω).PosSemidef := by
  have hper : ∀ x : ℝ,
      discreteSpectralDensity (stationaryCorrMatrix η P) (toIcoMod Real.two_pi_pos 0 x) =
        discreteSpectralDensity (stationaryCorrMatrix η P) x := fun x ↦
    (discreteSpectralDensity_periodic (stationaryCorrMatrix η P)).sub_zsmul_eq
      (toIcoDiv Real.two_pi_pos 0 x)
  rw [← hper ω]
  set ω₀ : ℝ := toIcoMod Real.two_pi_pos 0 ω
  have hω₀ : ω₀ ∈ Set.Ico 0 (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) ω
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_discreteSpectralDensity hη ω₀) fun v ↦ ?_
  let quad : ℝ → ℂ := fun x ↦
    star v ⬝ᵥ (discreteSpectralDensity (stationaryCorrMatrix η P) x *ᵥ v)
  have hquad_eq : ∀ x : ℝ, quad x =
      ∑ u, ∑ ν, conj (v u) * discreteSpectralDensity (stationaryCorrMatrix η P) x u ν * v ν := by
    intro x
    simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hquad_im : ∀ x : ℝ, (quad x).im = 0 := by
    intro x
    have hself : conj (quad x) = quad x := by
      simp only [hquad_eq x, map_sum, map_mul, conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      have hherm := Matrix.IsHermitian.apply (isHermitian_discreteSpectralDensity hη x) u ν
      simp only [RCLike.star_def] at hherm
      rw [hherm]; ring
    exact Complex.conj_eq_iff_im.mp hself
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hquad_im ω₀).symm⟩
  let g : ℝ → ℝ := fun x ↦ (quad x).re
  have hquad_cont : Continuous quad := by
    rw [funext hquad_eq]
    exact continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun ν _ ↦
      (continuous_const.mul (continuous_discreteSpectralDensity_apply (hsum u ν))).mul
        continuous_const
  have hg_cont : Continuous g := Complex.continuous_re.comp hquad_cont
  have hset_nonneg : ∀ A ⊆ Set.Ico (0 : ℝ) (2 * Real.pi), MeasurableSet A →
      0 ≤ ∫ x in A, g x := by
    intro A hA_sub hA
    have hg_eq : (∫ x in A, g x) = (∫ x in A, quad x).re := by
      have hquad_cont : Continuous quad :=
        (Complex.continuous_ofReal.comp hg_cont).congr fun x ↦ Complex.ext rfl (hquad_im x).symm
      have hi_quad : IntegrableOn quad A volume :=
        integrableOn_of_continuous_subset_Ico hquad_cont hA_sub
      exact (Complex.reCLM.integral_comp_comm hi_quad)
    rw [hg_eq]
    have hquad_int : (∫ x in A, quad x) =
        ∑ u, ∑ ν, conj (v u) * spectralDistMatrix hη u ν A * v ν := by
      simp_rw [hquad_eq]
      have hi_uv : ∀ u ν, IntegrableOn
          (fun x ↦ conj (v u) * discreteSpectralDensity (stationaryCorrMatrix η P) x u ν * v ν)
          A volume := fun u ν ↦
        integrableOn_of_continuous_subset_Ico
          ((continuous_const.mul (continuous_discreteSpectralDensity_apply (hsum u ν))).mul
            continuous_const) hA_sub
      rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun ν _ ↦ hi_uv u ν]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_finsetSum _ fun ν _ ↦ hi_uv u ν]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hfactor : (fun x ↦
          conj (v u) * discreteSpectralDensity (stationaryCorrMatrix η P) x u ν * v ν) =
          fun x ↦ (conj (v u) * v ν) *
            discreteSpectralDensity (stationaryCorrMatrix η P) x u ν := by
        ext x; ring
      rw [hfactor, integral_const_mul,
        ← spectralDistMatrix_apply_eq_setIntegral_discreteSpectralDensity hη (hsum u ν) hA_sub hA]
      ring
    rw [hquad_int]
    let W : Lp ℂ 2 P := ∑ u, conj (v u) • (cramerRozanovMeasure hη u).toVectorMeasure A
    have hW : (∑ u, ∑ ν, conj (v u) * spectralDistMatrix hη u ν A * v ν) = ⟪W, W⟫_ℂ := by
      dsimp only [W]
      rw [sum_inner]
      simp_rw [inner_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, conj_conj, L2.inner_def]
      have hexp := integral_mul_conj_cramerRozanovMeasure_self hη u ν hA
      have hinner : (∫ α, ⟪((cramerRozanovMeasure hη ν).toVectorMeasure A) α,
          ((cramerRozanovMeasure hη u).toVectorMeasure A) α⟫_ℂ ∂P) =
          spectralDistMatrix hη u ν A := by
        rw [← hexp]
        exact integral_congr_ae (Eventually.of_forall fun α ↦ by simp)
      rw [hinner]; ring
    rw [hW]
    exact inner_self_nonneg (𝕜 := ℂ)
  by_contra! hneg
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    (-(g ω₀) / 2) (by linarith)
  let b : ℝ := min (ω₀ + δ / 2) (2 * Real.pi)
  have hω₀_lt_b : ω₀ < b := lt_min (by linarith) hω₀.2
  let A : Set ℝ := Set.Ico ω₀ b
  have hA_sub : A ⊆ Set.Ico 0 (2 * Real.pi) := fun x hx ↦
    ⟨hω₀.1.trans hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hg_le_A : ∀ x ∈ A, g x ≤ g ω₀ / 2 := by
    intro x hx
    have hdist : dist x ω₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hxb : x < ω₀ + δ / 2 := hx.2.trans_le (min_le_left _ _)
      linarith
    have habs := Real.dist_eq (g x) (g ω₀) ▸ hball hdist
    linarith [(abs_lt.mp habs).2]
  have hint_A : IntegrableOn g A volume :=
    integrableOn_of_continuous_subset_Ico hg_cont le_rfl
  have hupper : (∫ x in A, g x) ≤ (g ω₀ / 2) * (b - ω₀) := by
    have h1 := setIntegral_mono_on hint_A
      (integrableOn_const (by rw [Real.volume_Ico]; finiteness)) measurableSet_Ico hg_le_A
    rwa [setIntegral_const, Real.volume_real_Ico_of_le hω₀_lt_b.le, smul_eq_mul, mul_comm] at h1
  have hneg_int : (∫ x in A, g x) < 0 :=
    hupper.trans_lt (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hω₀_lt_b))
  exact hneg_int.not_ge (hset_nonneg A hA_sub measurableSet_Ico)

end SpectralDensity

/-! ### Part 2: Dirichlet Sine Partial Sums and Discrete Lévy–Rozanov Inversion -/

section LevyRozanovInversion

private theorem sum_Ico_telescope {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, (f (j + 1) - f j)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

private theorem two_sin_half_mul_sum_Ico_sin (θ : ℝ) {a b : ℕ} (hab : a ≤ b) :
    2 * Real.sin (θ / 2) * (∑ j ∈ Finset.Ico a b, Real.sin ((j : ℝ) * θ)) =
      Real.cos (((a : ℝ) - 1 / 2) * θ) - Real.cos (((b : ℝ) - 1 / 2) * θ) := by
  rw [Finset.mul_sum]
  have hterm : ∀ j : ℕ,
      2 * Real.sin (θ / 2) * Real.sin ((j : ℝ) * θ) =
        Real.cos (((j : ℝ) - 1 / 2) * θ) - Real.cos (((j + 1 : ℕ) : ℝ) * θ - θ / 2) := by
    intro j
    have h1 : ((j : ℝ) - 1 / 2) * θ = (j : ℝ) * θ - θ / 2 := by ring
    have h2 : ((j + 1 : ℕ) : ℝ) * θ - θ / 2 = (j : ℝ) * θ + θ / 2 := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have hterm' : ∀ j : ℕ,
      2 * Real.sin (θ / 2) * Real.sin ((j : ℝ) * θ) =
        (-Real.cos ((((j + 1 : ℕ) : ℝ) - 1 / 2) * θ)) -
          (-Real.cos (((j : ℝ) - 1 / 2) * θ)) := by
    intro j
    rw [hterm j]
    have hcast : ((j + 1 : ℕ) : ℝ) * θ - θ / 2 = (((j + 1 : ℕ) : ℝ) - 1 / 2) * θ := by
      push_cast; ring
    rw [hcast]; ring
  simp_rw [hterm']
  rw [sum_Ico_telescope (f := fun j : ℕ ↦ -Real.cos (((j : ℝ) - 1 / 2) * θ)) hab]
  ring

private theorem abs_sum_Icc_sin_div_le_of_mem_Icc (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 + Real.pi := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp [le_add_of_nonneg_of_le zero_le_one Real.pi_pos.le]
  let M : ℕ := min N ⌊1 / θ⌋₊
  have hM_le_N : M ≤ N := min_le_left _ _
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ico (M + 1) (N + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ico (M + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ k ∈ Finset.Icc 1 M, |Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ θ := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos, mul_comm]
      exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
    refine (Finset.sum_le_sum fun k hk ↦ hle k hk).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hM_le_inv : (M : ℝ) ≤ 1 / θ :=
      (Nat.cast_le.mpr (min_le_right N ⌊1 / θ⌋₊)).trans (Nat.floor_le (by positivity))
    exact (mul_le_mul_of_nonneg_right hM_le_inv hθ_pos.le).trans_eq (one_div_mul_cancel hθ_pos.ne')
  rcases eq_or_lt_of_le hM_le_N with hMN | hMN
  · rw [← hMN, Finset.Ico_self, Finset.sum_empty, add_zero]
    linarith [Real.pi_pos, hhead]
  have hM_eq : M = ⌊1 / θ⌋₊ := by dsimp [M]; omega
  have hinv_lt : 1 / θ < (M + 1 : ℕ) := by
    rw [hM_eq]; push_cast; exact Nat.lt_floor_add_one (1 / θ)
  have hM1_inv : ((M + 1 : ℕ) : ℝ)⁻¹ < θ := by
    rw [inv_lt_comm₀ (by positivity) hθ_pos]; simpa [one_div] using hinv_lt
  have hsin_half_ge : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h1 := Real.mul_le_sin (half_pos hθ_pos).le (div_le_div_of_nonneg_right hθ.2 zero_le_two)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    (div_pos hθ_pos Real.pi_pos).trans_le hsin_half_ge
  let g : ℕ → ℝ := fun j ↦ if M + 1 ≤ j then Real.sin ((j : ℝ) * θ) else 0
  let f : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹
  have hg_sum_bound : ∀ r : ℕ, |∑ j ∈ Finset.range r, g j| ≤ Real.pi / θ := by
    intro r
    rcases lt_or_ge r (M + 1) with hr | hr
    · have h0 : ∑ j ∈ Finset.range r, g j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        dsimp only [g]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp at hj; omega)
      rw [h0, abs_zero]; positivity
    · have hr_union : Finset.range r = Finset.range (M + 1) ∪ Finset.Ico (M + 1) r := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hr_disj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) r) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      have hsum_eq : ∑ j ∈ Finset.range r, g j =
          ∑ j ∈ Finset.Ico (M + 1) r, Real.sin ((j : ℝ) * θ) := by
        rw [hr_union, Finset.sum_union hr_disj]
        have hz : ∑ j ∈ Finset.range (M + 1), g j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          dsimp only [g]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp at hj; omega)
        rw [hz, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [g]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hj).1 h
      rw [hsum_eq]
      have hprod := two_sin_half_mul_sum_Ico_sin θ hr
      have habs2 :
          |2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Ico (M + 1) r, Real.sin ((j : ℝ) * θ)| ≤ 2 := by
        rw [hprod]
        exact (abs_sub _ _).trans
          ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num))
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin (θ / 2))] at habs2
      have hle1 : |∑ j ∈ Finset.Ico (M + 1) r, Real.sin ((j : ℝ) * θ)| ≤ 1 / Real.sin (θ / 2) := by
        rw [le_div_iff₀ hsin_half_pos]; linarith
      exact hle1.trans ((one_div_le_one_div hsin_half_pos (div_pos hθ_pos Real.pi_pos)).mpr
        hsin_half_ge |>.trans_eq (one_div_div _ _))
  have htail_eq : (∑ k ∈ Finset.Ico (M + 1) (N + 1), Real.sin ((k : ℝ) * θ) / (k : ℝ)) =
      ∑ k ∈ Finset.Ico (M + 1) (N + 1), f k • g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [f, g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hk).1 h, smul_eq_mul,
      div_eq_inv_mul]
  have htail : |∑ k ∈ Finset.Ico (M + 1) (N + 1), Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ Real.pi := by
    rw [htail_eq, Finset.sum_Ico_by_parts f g (by omega : M + 1 < N + 1)]
    have hGM : ∑ j ∈ Finset.range (M + 1), g j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      dsimp only [g]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp at hj; omega)
    simp only [Nat.add_sub_cancel, hGM, smul_eq_mul, mul_zero, sub_zero]
    have hdiff_neg : ∀ i ∈ Finset.Ico (M + 1) N, f (i + 1) - f i ≤ 0 := by
      intro i hi
      dsimp only [f]
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hi).1; omega)
      exact sub_nonpos.mpr (inv_anti₀ hi_pos (by push_cast; linarith))
    have htri1 : |f N * (∑ i ∈ Finset.range (N + 1), g i) -
        ∑ i ∈ Finset.Ico (M + 1) N, (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)| ≤
        f N * (Real.pi / θ) +
          ∑ i ∈ Finset.Ico (M + 1) N, (f i - f (i + 1)) * (Real.pi / θ) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by dsimp [f]; positivity)]
        exact mul_le_mul_of_nonneg_left (hg_sum_bound (N + 1)) (by dsimp [f]; positivity)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, abs_of_nonpos (hdiff_neg i hi), neg_sub]
        exact mul_le_mul_of_nonneg_left (hg_sum_bound (i + 1))
          (sub_nonneg.mpr (by linarith [hdiff_neg i hi]))
    have htele_f : f N + ∑ i ∈ Finset.Ico (M + 1) N, (f i - f (i + 1)) = f (M + 1) := by
      have ht := sum_Ico_telescope (f := fun i ↦ -f i) (Nat.succ_le_of_lt hMN)
      have hcf : (∑ i ∈ Finset.Ico (M + 1) N, (-f (i + 1) - -f i)) =
          ∑ i ∈ Finset.Ico (M + 1) N, (f i - f (i + 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [ht, hcf]
    refine htri1.trans ?_
    rw [← Finset.sum_mul, ← add_mul, htele_f]
    dsimp only [f]
    calc
      ((M + 1 : ℕ) : ℝ)⁻¹ * (Real.pi / θ) ≤ θ * (Real.pi / θ) :=
        mul_le_mul_of_nonneg_right hM1_inv.le (by positivity)
      _ = Real.pi := mul_div_cancel₀ _ hθ_pos.ne'
  exact (abs_add_le _ _).trans (add_le_add hhead htail)

/-- **Uniform bound on Dirichlet sine partial sums.** For every `N : ℕ` and every `θ : ℝ`,
`|∑_{k=1}^N sin(k θ) / k| ≤ 1 + 2 * π`. -/
theorem abs_sum_Icc_sin_div_le (N : ℕ) (θ : ℝ) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 + 2 * Real.pi := by
  let ψ : ℝ := toIcoMod Real.two_pi_pos 0 θ
  have hψ_mem : ψ ∈ Set.Ico 0 (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  have hper : (∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * ψ) / (k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hdiff : ∃ m : ℤ, θ = ψ + (m : ℝ) * (2 * Real.pi) :=
      ⟨toIcoDiv Real.two_pi_pos 0 θ, by
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
        dsimp only [ψ]
        rw [zsmul_eq_mul] at this
        linarith⟩
    rcases hdiff with ⟨m, hθ_eq⟩
    rw [hθ_eq]
    have harg : (k : ℝ) * (ψ + (m : ℝ) * (2 * Real.pi)) =
        (k : ℝ) * ψ + ((k : ℤ) * m : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hper]
  rcases le_or_gt ψ Real.pi with hle | hgt
  · exact (abs_sum_Icc_sin_div_le_of_mem_Icc N ⟨hψ_mem.1, hle⟩).trans (by linarith [Real.pi_pos])
  · let φ : ℝ := 2 * Real.pi - ψ
    have hφ_mem : φ ∈ Set.Icc 0 Real.pi :=
      ⟨by dsimp [φ]; linarith [hψ_mem.2], by dsimp [φ]; linarith⟩
    have hodd : (∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * ψ) / (k : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * φ) / (k : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : (k : ℝ) * ψ = -((k : ℝ) * φ) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [φ]; push_cast; ring
      rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_div]
    rw [hodd, abs_neg]
    exact (abs_sum_Icc_sin_div_le_of_mem_Icc N hφ_mem).trans (by linarith [Real.pi_pos])

/-- **Pointwise limit of Dirichlet sine partial sums on `(0, 2π)`.** For every
`θ ∈ Set.Ioo 0 (2 * Real.pi)`, `∑_{k=1}^N sin(k θ) / k → (π - θ) / 2` as `N → ∞`. -/
theorem tendsto_sum_Icc_sin_div {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ))
      atTop (𝓝 ((Real.pi - θ) / 2)) := by
  have huIcc_sub : Set.uIcc Real.pi θ ⊆ Set.Ioo 0 (2 * Real.pi) := by
    intro u hu
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Real.pi_pos.trans_le h1, h2.trans_lt hθ.2⟩
    · exact ⟨hθ.1.trans_le h1, h2.trans_lt (by linarith [Real.pi_pos])⟩
  have hsin_pos : ∀ u ∈ Set.uIcc Real.pi θ, 0 < Real.sin (u / 2) := fun u hu ↦ by
    have hu' := huIcc_sub hu
    exact Real.sin_pos_of_pos_of_lt_pi (half_pos hu'.1) (by linarith [hu'.2])
  let g : ℝ → ℝ := fun u ↦ (2 * Real.sin (u / 2))⁻¹
  let g' : ℝ → ℝ := fun u ↦ -Real.cos (u / 2) / (4 * Real.sin (u / 2) ^ 2)
  have hg_deriv : ∀ u ∈ Set.uIcc Real.pi θ, HasDerivAt g (g' u) u := by
    intro u hu
    have hs_ne : 2 * Real.sin (u / 2) ≠ 0 := by linarith [hsin_pos u hu]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.sin (x / 2)) (Real.cos (u / 2)) u := by
      have h := ((hasDerivAt_id u).div_const (2 : ℝ)).sin.const_mul 2
      exact h.congr_deriv (by dsimp only [id]; ring)
    exact (hd1.inv hs_ne).congr_deriv (by dsimp [g']; ring)
  have hg'_cont : ContinuousOn g' (Set.uIcc Real.pi θ) := by
    dsimp only [g']
    refine ContinuousOn.div
      (by fun_prop : Continuous fun u : ℝ ↦ -Real.cos (u / 2)).continuousOn
      (by fun_prop : Continuous fun u : ℝ ↦ 4 * Real.sin (u / 2) ^ 2).continuousOn
      fun u hu ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsin_pos u hu).ne')
  have hsum_int_cos : ∀ s : Finset ℕ,
      (∑ k ∈ s, ∫ u in Real.pi..θ, Real.cos ((k : ℝ) * u)) =
        ∫ u in Real.pi..θ, ∑ k ∈ s, Real.cos ((k : ℝ) * u) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih,
        ← intervalIntegral.integral_add
          ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos ((a : ℝ) * u)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun u : ℝ ↦
            ∑ k ∈ s, Real.cos ((k : ℝ) * u)).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun u _ ↦
        (Finset.sum_insert (f := fun k : ℕ ↦ Real.cos ((k : ℝ) * u)) ha).symm
  -- Express (θ - π)/2 + ∑_{k=1}^N sin(kθ)/k as the Dirichlet cosine integral
  have hident : ∀ N : ℕ,
      (θ - Real.pi) / 2 + (∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)) =
        ∫ u in Real.pi..θ, g u * Real.sin (((N : ℝ) + 1 / 2) * u) := by
    intro N
    have hterm_int : ∀ k ∈ Finset.Icc 1 N,
        Real.sin ((k : ℝ) * θ) / (k : ℝ) = ∫ u in Real.pi..θ, Real.cos ((k : ℝ) * u) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hd : ∀ u ∈ Set.uIcc Real.pi θ,
          HasDerivAt (fun x : ℝ ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * u)) u :=
        fun u _ ↦ by
          have h := (((hasDerivAt_id u).const_mul (k : ℝ)).sin).div_const (k : ℝ)
          simpa [mul_div_cancel_right₀ _ hk_pos.ne'] using h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos ((k : ℝ) * u)).intervalIntegrable _ _)]
      have hsin_pi : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
      rw [hsin_pi, zero_div, sub_zero]
    have hconst_int : (θ - Real.pi) / 2 = ∫ u in Real.pi..θ, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl hterm_int, hconst_int, hsum_int_cos,
      ← intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun u : ℝ ↦
          ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * u)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hs_ne : 2 * Real.sin (u / 2) ≠ 0 := by linarith [hsin_pos u hu]
    have hdir : 2 * Real.sin (u / 2) *
        (1 / 2 + ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * u)) =
          Real.sin (((N : ℝ) + 1 / 2) * u) := by
      rw [mul_add, (by ring : 2 * Real.sin (u / 2) * (1 / 2) = Real.sin (u / 2)), Finset.mul_sum,
        ← Finset.Ico_add_one_right_eq_Icc]
      have hcos : ∀ k : ℕ, 2 * Real.sin (u / 2) * Real.cos ((k : ℝ) * u) =
          Real.sin ((((k + 1 : ℕ) : ℝ) - 1 / 2) * u) - Real.sin (((k : ℝ) - 1 / 2) * u) := by
        intro k
        have h1 : (((k + 1 : ℕ) : ℝ) - 1 / 2) * u = (k : ℝ) * u + u / 2 := by push_cast; ring
        have h2 : ((k : ℝ) - 1 / 2) * u = (k : ℝ) * u - u / 2 := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hcos]
      rw [sum_Ico_telescope (f := fun k : ℕ ↦ Real.sin (((k : ℝ) - 1 / 2) * u))
        (by omega : 1 ≤ N + 1)]
      have htop : (((N + 1 : ℕ) : ℝ) - 1 / 2) * u = ((N : ℝ) + 1 / 2) * u := by push_cast; ring
      have hbot : (((1 : ℕ) : ℝ) - 1 / 2) * u = u / 2 := by norm_num; ring
      rw [htop, hbot]; ring
    dsimp only [g]
    rw [eq_inv_mul_iff_mul_eq₀ hs_ne, hdir]
  -- Integration by parts shows the right-hand side tends to 0 as N → ∞
  have hlim_zero : Tendsto
      (fun N : ℕ ↦ ∫ u in Real.pi..θ, g u * Real.sin (((N : ℝ) + 1 / 2) * u))
      atTop (𝓝 0) := by
    obtain ⟨Kg', hKg'⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg'_cont
    let C : ℝ := |g θ| + |g Real.pi| + max Kg' 0 * |θ - Real.pi|
    have hbound : ∀ N : ℕ,
        ‖∫ u in Real.pi..θ, g u * Real.sin (((N : ℝ) + 1 / 2) * u)‖ ≤
          C / ((N : ℝ) + 1 / 2) := by
      intro N
      let M : ℝ := (N : ℝ) + 1 / 2
      have hM_pos : 0 < M := by dsimp [M]; positivity
      let v : ℝ → ℝ := fun u ↦ -Real.cos (M * u) / M
      have hv_deriv : ∀ u ∈ Set.uIcc Real.pi θ, HasDerivAt v (Real.sin (M * u)) u := by
        intro u _
        have h := ((((hasDerivAt_id u).const_mul M).cos).neg).div_const M
        simpa [v, hM_pos.ne'] using h
      rw [Real.norm_eq_abs, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv_deriv
        hg'_cont.intervalIntegrable
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.sin (M * u)).intervalIntegrable _ _)]
      have hv_le : ∀ u : ℝ, |v u| ≤ 1 / M := fun u ↦ by
        dsimp only [v]
        rw [abs_div, abs_neg, abs_of_pos hM_pos]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hM_pos.le
      have h1 : |g θ * v θ - g Real.pi * v Real.pi| ≤ (|g θ| + |g Real.pi|) / M := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, add_div]
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (hv_le θ) (abs_nonneg _)).trans_eq (mul_one_div _ _))
          ((mul_le_mul_of_nonneg_left (hv_le Real.pi) (abs_nonneg _)).trans_eq (mul_one_div _ _))
      have h2 : |∫ u in Real.pi..θ, g' u * v u| ≤ (max Kg' 0 * |θ - Real.pi|) / M := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := max Kg' 0 / M) fun u hu ↦ ?_).trans_eq (by ring)
        rw [Real.norm_eq_abs, abs_mul]
        have hu' : ‖g' u‖ ≤ max Kg' 0 :=
          (hKg' u (Set.uIoc_subset_uIcc hu)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs] at hu'
        exact (mul_le_mul hu' (hv_le u) (abs_nonneg _) (le_max_right _ _)).trans_eq
          (mul_one_div _ _)
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      dsimp only [C, M]; ring
    refine squeeze_zero_norm hbound ?_
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hlim_sum := hlim_zero.sub_const ((θ - Real.pi) / 2)
  rw [zero_sub, (by ring : -((θ - Real.pi) / 2) = (Real.pi - θ) / 2)] at hlim_sum
  refine hlim_sum.congr fun N ↦ ?_
  linarith [hident N]

private noncomputable def dirichletStepApprox (N : ℕ) (θ : ℝ) : ℝ :=
  θ / (2 * Real.pi) + Real.pi⁻¹ * ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)

private theorem levyRozanov_pair_term_eq {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (x₁ x₂ ω : ℝ) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (x₂ : ℂ) * (k : ℂ)) -
          Complex.exp (-Complex.I * (x₁ : ℂ) * (k : ℂ))) / (-Complex.I * (k : ℂ))) *
        Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) +
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (x₂ : ℂ) * -(k : ℂ)) -
          Complex.exp (-Complex.I * (x₁ : ℂ) * -(k : ℂ))) / (-Complex.I * -(k : ℂ))) *
        Complex.exp (Complex.I * (ω : ℂ) * -(k : ℂ)) =
      (Real.pi : ℂ)⁻¹ *
        (((Real.sin ((k : ℝ) * (x₂ - ω)) / (k : ℝ) -
          Real.sin ((k : ℝ) * (x₁ - ω)) / (k : ℝ) : ℝ) : ℂ)) := by
  have hk_ne : ((k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsin_diff (α : ℝ) :
      Complex.exp (-Complex.I * ((k : ℝ) : ℂ) * (α : ℂ)) -
        Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (α : ℂ)) =
          -2 * Complex.I * (Real.sin ((k : ℝ) * α) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin,
      show (((k : ℝ) * α : ℝ) : ℂ) * Complex.I = Complex.I * ((k : ℝ) : ℂ) * (α : ℂ) by
        push_cast; ring,
      show -(((k : ℝ) * α : ℝ) : ℂ) * Complex.I = -Complex.I * ((k : ℝ) : ℂ) * (α : ℂ) by
        push_cast; ring]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]
    simp only [show -(Complex.I * ((k : ℝ) : ℂ) * (α : ℂ)) =
      -Complex.I * ((k : ℝ) : ℂ) * (α : ℂ) by ring]; ring
  have he_mul (y : ℝ) (s : ℂ) :
      Complex.exp (-Complex.I * (y : ℂ) * s) * Complex.exp (Complex.I * (ω : ℂ) * s) =
        Complex.exp (-Complex.I * s * ((y - ω : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  conv_lhs => simp only [sub_div, mul_sub, sub_mul]
  have hrew (c A B D : ℂ) : c * (A / D) * B = c * ((A * B) / D) := by ring
  rw [hrew, hrew, hrew, hrew, he_mul x₂ (k : ℂ), he_mul x₁ (k : ℂ), he_mul x₂ (-(k : ℂ)),
    he_mul x₁ (-(k : ℂ)), neg_mul_neg, show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hgoal :
      (2 * (Real.pi : ℂ))⁻¹ *
        (Complex.exp (-Complex.I * ((k : ℝ) : ℂ) * ((x₂ - ω : ℝ) : ℂ)) /
          (-Complex.I * ((k : ℝ) : ℂ))) -
      (2 * (Real.pi : ℂ))⁻¹ *
        (Complex.exp (-Complex.I * ((k : ℝ) : ℂ) * ((x₁ - ω : ℝ) : ℂ)) /
          (-Complex.I * ((k : ℝ) : ℂ))) +
      ((2 * (Real.pi : ℂ))⁻¹ *
        (Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((x₂ - ω : ℝ) : ℂ)) /
          (Complex.I * ((k : ℝ) : ℂ))) -
      (2 * (Real.pi : ℂ))⁻¹ *
        (Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((x₁ - ω : ℝ) : ℂ)) /
          (Complex.I * ((k : ℝ) : ℂ)))) =
      (2 * (Real.pi : ℂ))⁻¹ *
        (((Complex.exp (-Complex.I * ((k : ℝ) : ℂ) * ((x₂ - ω : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((x₂ - ω : ℝ) : ℂ))) -
        (Complex.exp (-Complex.I * ((k : ℝ) : ℂ) * ((x₁ - ω : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((x₁ - ω : ℝ) : ℂ)))) /
          (-Complex.I * ((k : ℝ) : ℂ))) := by field_simp [Complex.I_ne_zero, hk_ne, hpi_ne]; ring
  rw [hgoal, hsin_diff (x₂ - ω), hsin_diff (x₁ - ω)]
  push_cast; field_simp [Complex.I_ne_zero, hk_ne, hpi_ne]; ring

private theorem levyRozanov_partialSum_eq_integral {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (x₁ x₂ : ℝ) (N : ℕ) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * stationaryCorrMatrix η P 0 u ν * ((x₂ : ℂ) - (x₁ : ℂ)) +
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∑ τ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
        stationaryCorrMatrix η P τ u ν *
          ((Complex.exp (-Complex.I * (x₂ : ℂ) * (τ : ℂ)) -
            Complex.exp (-Complex.I * (x₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))) =
      ∫ᵛ ω, ((dirichletStepApprox N (x₂ - ω) - dirichletStepApprox N (x₁ - ω) : ℝ) : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; spectralDistMatrix hη u ν] := by
  let F := spectralDistMatrix hη u ν
  have hmul_int (c : ℂ) (g : ℝ → ℂ) :
      (∫ᵛ ω, c * g ω ∂[ContinuousLinearMap.mul ℝ ℂ; F]) =
        c * ∫ᵛ ω, g ω ∂[ContinuousLinearMap.mul ℝ ℂ; F] := by
    rw [VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun]
    exact setToFun_smul _ (fun r s x ↦ by change (r * x) * F s = r * (x * F s); ring) c g
  have hint_exp (τ : ℤ) : F.Integrable fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ (norm_exp_I_mul ω τ).le)
  have h0_term :
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * stationaryCorrMatrix η P 0 u ν * ((x₂ : ℂ) - (x₁ : ℂ)) =
        ∫ᵛ ω, ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((x₂ : ℂ) - (x₁ : ℂ))) *
          Complex.exp (Complex.I * (ω : ℂ) * ((0 : ℤ) : ℂ))
            ∂[ContinuousLinearMap.mul ℝ ℂ; F] := by
    rw [hmul_int, ← stationaryCorrMatrix_eq_integral_spectralDistMatrix hη u ν 0]; ring
  have hτ_term (τ : ℤ) :
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (stationaryCorrMatrix η P τ u ν *
        ((Complex.exp (-Complex.I * (x₂ : ℂ) * (τ : ℂ)) -
          Complex.exp (-Complex.I * (x₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ)))) =
        ∫ᵛ ω, ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ((Complex.exp (-Complex.I * (x₂ : ℂ) * (τ : ℂ)) -
            Complex.exp (-Complex.I * (x₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ)))) *
          Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; F] := by
    rw [hmul_int, ← stationaryCorrMatrix_eq_integral_spectralDistMatrix hη u ν τ]; ring
  rw [Finset.mul_sum]; simp_rw [h0_term, hτ_term]
  let f0 : ℝ → ℂ := fun ω ↦ ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((x₂ : ℂ) - (x₁ : ℂ))) *
    Complex.exp (Complex.I * (ω : ℂ) * ((0 : ℤ) : ℂ))
  let fτ : ℤ → ℝ → ℂ := fun τ ω ↦
    ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((Complex.exp (-Complex.I * (x₂ : ℂ) * (τ : ℂ)) -
      Complex.exp (-Complex.I * (x₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ)))) *
      Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))
  rw [← VectorMeasure.integral_finsetSum (f := fτ) _ fun τ _ ↦ (hint_exp τ).const_mul _,
    ← VectorMeasure.integral_fun_add ((hint_exp 0).const_mul _)
      (VectorMeasure.Integrable.fun_finsetSum _ fun τ _ ↦ (hint_exp τ).const_mul _)]
  refine VectorMeasure.integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [f0, fτ, dirichletStepApprox]
  have herase_union : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
      (Finset.Icc 1 N).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc 1 N).image (fun k : ℕ ↦ -(k : ℤ)) := by
    ext τ; simp only [Finset.mem_erase, ne_eq, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hne, h1, h2⟩; rcases lt_trichotomy τ 0 with hneg | rfl | hpos
      · right; refine ⟨(-τ).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · exact (hne rfl).elim
      · left; refine ⟨τ.toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have herase_disj : Disjoint ((Finset.Icc 1 N).image (fun k : ℕ ↦ (k : ℤ)))
      ((Finset.Icc 1 N).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]; rintro τ hpos hneg
    simp only [Finset.mem_image, Finset.mem_Icc] at hpos hneg
    rcases hpos with ⟨k1, ⟨hk1, _⟩, rfl⟩; rcases hneg with ⟨k2, ⟨_, _⟩, h⟩; omega
  rw [herase_union, Finset.sum_union herase_disj,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h)), ← Finset.sum_add_distrib]
  simp_rw [Int.cast_neg, Int.cast_natCast]
  rw [Finset.sum_congr rfl fun k hk ↦ levyRozanov_pair_term_eq hk x₁ x₂ ω, ← Finset.mul_sum]
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_sub,
    Finset.sum_sub_distrib]
  push_cast; ring

private theorem tendsto_dirichletStepApprox {θ : ℝ} (hθ_abs : |θ| < 2 * Real.pi) :
    Tendsto (fun N : ℕ ↦ dirichletStepApprox N θ) atTop
      (𝓝 (if 0 < θ then (1 / 2 : ℝ) else if θ = 0 then 0 else -(1 / 2 : ℝ))) := by
  rcases lt_trichotomy 0 θ with hpos | rfl | hneg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have h := ((tendsto_sum_Icc_sin_div ⟨hpos, (abs_lt.mp hθ_abs).2⟩).const_mul
      Real.pi⁻¹).const_add (θ / (2 * Real.pi))
    rwa [show θ / (2 * Real.pi) + Real.pi⁻¹ * ((Real.pi - θ) / 2) = 1 / 2 by
      field_simp [Real.pi_pos.ne']; ring] at h
  · simp [dirichletStepApprox]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h hneg.ne]
    have h := (((tendsto_sum_Icc_sin_div ⟨neg_pos.mpr hneg,
      by linarith [(abs_lt.mp hθ_abs).1]⟩).const_mul Real.pi⁻¹).const_add
      ((-θ) / (2 * Real.pi))).neg
    rw [show -((-θ) / (2 * Real.pi) + Real.pi⁻¹ * ((Real.pi - (-θ)) / 2)) = -(1 / 2 : ℝ) by
      field_simp [Real.pi_pos.ne']; ring] at h
    refine h.congr fun N ↦ ?_; dsimp only [dirichletStepApprox]
    rw [show (∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * (-θ)) / (k : ℝ)) =
      -(∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.sin_neg, neg_div]]; ring

/-- **General discrete Lévy–Rozanov interval inversion formula** (including endpoint atoms).
For `0 < x₁ < x₂ < 2π`, the truncated correlation Fourier inversion series converges to
`F_{uν}((x₁, x₂)) + 2⁻¹ * F_{uν}({x₁}) + 2⁻¹ * F_{uν}({x₂})`. -/
theorem tendsto_levyRozanov_interval_general {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω}
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q)
    {x₁ x₂ : ℝ} (hx₁_pos : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂_lt : x₂ < 2 * Real.pi) :
    Tendsto
      (fun N : ℕ ↦
        (2 * Real.pi)⁻¹ * stationaryCorrMatrix η P 0 u ν * ((x₂ : ℂ) - (x₁ : ℂ)) +
          (2 * Real.pi)⁻¹ * ∑ τ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
            stationaryCorrMatrix η P τ u ν *
              ((Complex.exp (-Complex.I * (x₂ : ℂ) * (τ : ℂ)) -
                Complex.exp (-Complex.I * (x₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))))
      atTop
      (𝓝 (spectralDistMatrix hη u ν (Set.Ioo x₁ x₂) +
        2⁻¹ * spectralDistMatrix hη u ν {x₁} +
        2⁻¹ * spectralDistMatrix hη u ν {x₂})) := by
  let F := spectralDistMatrix hη u ν
  let K : ℕ → ℝ → ℂ := fun N ω ↦
    ((dirichletStepApprox N (x₂ - ω) - dirichletStepApprox N (x₁ - ω) : ℝ) : ℂ)
  simp_rw [fun N ↦ levyRozanov_partialSum_eq_integral hη u ν x₁ x₂ N]
  let Klim : ℝ → ℂ := fun ω ↦
    (Set.Ioo x₁ x₂).indicator (fun _ ↦ (1 : ℂ)) ω +
      ({x₁} : Set ℝ).indicator (fun _ ↦ (2⁻¹ : ℂ)) ω +
      ({x₂} : Set ℝ).indicator (fun _ ↦ (2⁻¹ : ℂ)) ω
  have hK_ae_lim : ∀ᵐ ω ∂F.variation, Tendsto (fun N : ℕ ↦ K N ω) atTop (𝓝 (Klim ω)) := by
    rw [eventually_iff, MeasureTheory.mem_ae_iff]
    have hsub1 : {ω | Tendsto (fun N : ℕ ↦ K N ω) atTop (𝓝 (Klim ω))}ᶜ ⊆
        (Set.Ico 0 (2 * Real.pi))ᶜ := by
      intro ω hω_not hω
      refine hω_not ?_
      have h2_abs : |x₂ - ω| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩
      have h1_abs : |x₁ - ω| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩
      have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_dirichletStepApprox h2_abs).sub (tendsto_dirichletStepApprox h1_abs))
      have htarget :
          (((if 0 < x₂ - ω then (1 / 2 : ℝ) else if x₂ - ω = 0 then 0 else -(1 / 2 : ℝ)) -
            (if 0 < x₁ - ω then (1 / 2 : ℝ) else if x₁ - ω = 0 then 0 else -(1 / 2 : ℝ)) :
              ℝ) : ℂ) = Klim ω := by
        dsimp only [Klim]
        rcases lt_trichotomy ω x₁ with hlt1 | rfl | hgt1
        · simp [sub_pos.mpr (hlt1.trans hx₁₂), sub_pos.mpr hlt1,
            show ω ∉ Set.Ioo x₁ x₂ from fun h ↦ hlt1.not_gt h.1, hlt1.ne, (hlt1.trans hx₁₂).ne]
        · simp [sub_pos.mpr hx₁₂, show ω ∉ Set.Ioo ω x₂ from fun h ↦ h.1.false, hx₁₂.ne]
        · rcases lt_trichotomy ω x₂ with hlt2 | rfl | hgt2
          · simp [sub_pos.mpr hlt2, not_lt.mpr (sub_nonpos.mpr hgt1.le), sub_ne_zero.mpr hgt1.ne,
              (⟨hgt1, hlt2⟩ : ω ∈ Set.Ioo x₁ x₂), hgt1.ne', hlt2.ne]; norm_num
          · simp [not_lt.mpr (sub_nonpos.mpr hgt1.le), sub_ne_zero.mpr hgt1.ne,
              show ω ∉ Set.Ioo x₁ ω from fun h ↦ h.2.false, hgt1.ne']
          · simp [not_lt.mpr (sub_nonpos.mpr hgt2.le), sub_ne_zero.mpr hgt2.ne,
              not_lt.mpr (sub_nonpos.mpr (hx₁₂.trans hgt2).le),
              sub_ne_zero.mpr (hx₁₂.trans hgt2).ne,
              show ω ∉ Set.Ioo x₁ x₂ from fun h ↦ hgt2.not_gt h.2,
              (hx₁₂.trans hgt2).ne', hgt2.ne']
      rwa [htarget] at hlim
    exact measure_mono_null hsub1 (variation_spectralDistMatrix_compl_Ico hη u ν)
  let Bnd : ℝ := 2 * (1 + Real.pi⁻¹ * (1 + 2 * Real.pi))
  have hK_ae_bdd : ∀ N : ℕ, ∀ᵐ ω ∂F.variation, ‖K N ω‖ ≤ Bnd := fun N ↦ by
    rw [eventually_iff, MeasureTheory.mem_ae_iff]
    have hsub2 : {ω | ‖K N ω‖ ≤ Bnd}ᶜ ⊆ (Set.Ico 0 (2 * Real.pi))ᶜ := by
      intro ω hω_not hω
      refine hω_not ?_
      have hS_bdd (θ : ℝ) (hθ : |θ| ≤ 2 * Real.pi) :
          |dirichletStepApprox N θ| ≤ 1 + Real.pi⁻¹ * (1 + 2 * Real.pi) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_one Real.two_pi_pos]; exact hθ
        · rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_Icc_sin_div_le N θ) (inv_nonneg.mpr Real.pi_pos.le)
      change ‖(((dirichletStepApprox N (x₂ - ω) - dirichletStepApprox N (x₁ - ω) : ℝ) : ℂ))‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [(abs_sub _ _).trans (add_le_add
        (hS_bdd (x₂ - ω) (abs_le.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩))
        (hS_bdd (x₁ - ω) (abs_le.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩)))]
    exact measure_mono_null hsub2 (variation_spectralDistMatrix_compl_Ico hη u ν)
  have hdct := VectorMeasure.tendsto_integral_of_dominated_convergence
    (B := ContinuousLinearMap.mul ℝ ℂ) (fun _ ↦ Bnd)
    (fun N ↦ by dsimp only [K, dirichletStepApprox]; fun_prop)
    (integrable_const Bnd) hK_ae_bdd hK_ae_lim
  have hKlim_int : (∫ᵛ ω, Klim ω ∂[ContinuousLinearMap.mul ℝ ℂ; F]) =
      F (Set.Ioo x₁ x₂) + 2⁻¹ * F {x₁} + 2⁻¹ * F {x₂} := by
    have hi1 : F.Integrable ((Set.Ioo x₁ x₂).indicator fun _ ↦ (1 : ℂ)) :=
      (integrable_const (1 : ℂ)).indicator isOpen_Ioo.measurableSet
    have hi2 : F.Integrable (({x₁} : Set ℝ).indicator fun _ ↦ (2⁻¹ : ℂ)) :=
      (integrable_const (2⁻¹ : ℂ)).indicator (measurableSet_singleton x₁)
    have hi3 : F.Integrable (({x₂} : Set ℝ).indicator fun _ ↦ (2⁻¹ : ℂ)) :=
      (integrable_const (2⁻¹ : ℂ)).indicator (measurableSet_singleton x₂)
    dsimp only [Klim]
    rw [VectorMeasure.integral_fun_add (hi1.fun_add hi2) hi3,
      VectorMeasure.integral_fun_add hi1 hi2, VectorMeasure.integral_eq_setToFun,
      VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun,
      setToFun_indicator_const _ isOpen_Ioo.measurableSet (measure_ne_top F.variation _) (1 : ℂ),
      setToFun_indicator_const _ (measurableSet_singleton x₁)
        (measure_ne_top F.variation _) (2⁻¹ : ℂ),
      setToFun_indicator_const _ (measurableSet_singleton x₂)
        (measure_ne_top F.variation _) (2⁻¹ : ℂ)]
    change (1 : ℂ) * F (Set.Ioo x₁ x₂) + (2⁻¹ : ℂ) * F {x₁} + (2⁻¹ : ℂ) * F {x₂} = _; ring
  rwa [hKlim_int] at hdct

/-- **Discrete Lévy–Rozanov interval inversion at continuity points.** For `0 < x₁ < x₂ < 2π` with
`spectralDistMatrix hη u ν {x₁} = 0` and `spectralDistMatrix hη u ν {x₂} = 0`, the truncated
Fourier inversion sums of `stationaryCorrMatrix η P` converge to
`spectralDistMatrix hη u ν (Set.Ioo x₁ x₂)`. -/
theorem tendsto_levyRozanov_interval {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω}
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q)
    {x₁ x₂ : ℝ} (hx₁_pos : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂_lt : x₂ < 2 * Real.pi)
    (hx₁_cont : spectralDistMatrix hη u ν {x₁} = 0)
    (hx₂_cont : spectralDistMatrix hη u ν {x₂} = 0) :
    Tendsto
      (fun N : ℕ ↦
        (2 * Real.pi)⁻¹ * stationaryCorrMatrix η P 0 u ν * ((x₂ : ℂ) - (x₁ : ℂ)) +
          (2 * Real.pi)⁻¹ * ∑ τ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
            stationaryCorrMatrix η P τ u ν *
              ((Complex.exp (-Complex.I * (x₂ : ℂ) * (τ : ℂ)) -
                Complex.exp (-Complex.I * (x₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))))
      atTop
      (𝓝 (spectralDistMatrix hη u ν (Set.Ioo x₁ x₂))) := by
  simpa [hx₁_cont, hx₂_cont] using
    tendsto_levyRozanov_interval_general hη u ν hx₁_pos hx₁₂ hx₂_lt

end LevyRozanovInversion

/-! ### Part 3: Nontrivial Orthonormal White-Noise and Atomic Dirac Sharpness Witnesses -/

section Witnesses

/-- Concrete `1`-dimensional centered orthonormal white-noise sequence on the probability space
`(AddCircle (2 * Real.pi), AddCircle.haarAddCircle)` defined by the odd Fourier characters
`ω ↦ fourier (2 * n + 1) ω`. -/
noncomputable def whiteNoiseStationarySeq : Fin 1 → ℤ → AddCircle (2 * Real.pi) → ℂ :=
  fun _ n ω ↦ @fourier (2 * Real.pi) (2 * n + 1) ω

/-- Definitional formula for `whiteNoiseStationarySeq`. -/
theorem whiteNoiseStationarySeq_def (u : Fin 1) (n : ℤ) (ω : AddCircle (2 * Real.pi)) :
    whiteNoiseStationarySeq u n ω = @fourier (2 * Real.pi) (2 * n + 1) ω := by rfl

private theorem integral_fourier_haarAddCircle_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ ω, @fourier (2 * Real.pi) k ω
      ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have horth := orthonormal_iff_ite.mp (@orthonormal_fourier (2 * Real.pi) _) 0 k
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm] at horth
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle (2 * Real.pi) _) (fourier 0) (fourier k)]
    at horth
  simpa [fourier_zero] using horth

/-- `whiteNoiseStationarySeq` has zero mean at every time `n : ℤ`. -/
@[simp]
theorem integral_whiteNoiseStationarySeq (u : Fin 1) (n : ℤ) :
    (∫ ω, whiteNoiseStationarySeq u n ω
      ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) = 0 :=
  integral_fourier_haarAddCircle_of_ne_zero (by omega)

/-- Covariance of `whiteNoiseStationarySeq` at times `m, n : ℤ` is `if m = n then 1 else 0`. -/
theorem integral_mul_conj_whiteNoiseStationarySeq (u ν : Fin 1) (m n : ℤ) :
    (∫ ω, whiteNoiseStationarySeq u m ω * conj (whiteNoiseStationarySeq ν n ω)
      ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) =
        if m = n then 1 else 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have horth := orthonormal_iff_ite.mp (@orthonormal_fourier (2 * Real.pi) _)
    (2 * n + 1) (2 * m + 1)
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle (2 * Real.pi) _)
    (fourier (2 * n + 1)) (fourier (2 * m + 1))] at horth
  have hinj : (2 * n + 1 = 2 * m + 1) ↔ (m = n) := by omega
  simp only [hinj] at horth
  exact horth

/-- `whiteNoiseStationarySeq` is wide-sense stationary on
`(AddCircle (2 * Real.pi), AddCircle.haarAddCircle)`. -/
theorem isMultiWideSenseStationarySeq_whiteNoiseStationarySeq :
    IsMultiWideSenseStationarySeq whiteNoiseStationarySeq
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [isMultiWideSenseStationarySeq_iff]
  refine ⟨fun u n ↦ ?_, fun u n τ ↦ ?_, fun u ν n τ ↦ ?_⟩
  · exact MemLp.of_bound
      (@fourier (2 * Real.pi) (2 * n + 1)).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        simp [whiteNoiseStationarySeq, fourier_apply, Circle.norm_coe])
  · simp [integral_whiteNoiseStationarySeq]
  · rw [integral_mul_conj_whiteNoiseStationarySeq, integral_mul_conj_whiteNoiseStationarySeq]
    have heq : (n + τ = n) ↔ (τ = 0) := by omega
    simp only [heq]

/-- The correlation sequence of `whiteNoiseStationarySeq` is the Kronecker delta at lag `0`. -/
theorem stationaryCorrMatrix_whiteNoiseStationarySeq (τ : ℤ) (u ν : Fin 1) :
    stationaryCorrMatrix whiteNoiseStationarySeq
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) τ u ν =
        if τ = 0 then 1 else 0 := by
  rw [stationaryCorrMatrix_apply, integral_mul_conj_whiteNoiseStationarySeq]

/-- `stationaryCorrMatrix` of `whiteNoiseStationarySeq` is summable over `ℤ`. -/
theorem summable_stationaryCorrMatrix_whiteNoiseStationarySeq (u ν : Fin 1) :
    Summable fun τ : ℤ ↦
      stationaryCorrMatrix whiteNoiseStationarySeq
        (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) τ u ν := by
  simp_rw [stationaryCorrMatrix_whiteNoiseStationarySeq]
  exact summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.notMem_singleton.mp hτ)

/-- **Flat white-noise spectral density.** `whiteNoiseStationarySeq` has constant spectral density
`(2 * Real.pi)⁻¹` at every frequency `ω : ℝ`. -/
theorem discreteSpectralDensity_whiteNoiseStationarySeq (ω : ℝ) (u ν : Fin 1) :
    discreteSpectralDensity
      (stationaryCorrMatrix whiteNoiseStationarySeq
        (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) ω u ν =
        (2 * Real.pi)⁻¹ := by
  rw [discreteSpectralDensity_apply]
  simp_rw [stationaryCorrMatrix_whiteNoiseStationarySeq, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  simp

/-- On every Borel subset `A ⊆ [0, 2π)`, the spectral distribution of `whiteNoiseStationarySeq`
equals `(2 * Real.pi)⁻¹ * volume.real A`. -/
theorem spectralDistMatrix_whiteNoiseStationarySeq {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ico 0 (2 * Real.pi)) (hA : MeasurableSet A) :
    spectralDistMatrix isMultiWideSenseStationarySeq_whiteNoiseStationarySeq 0 0 A =
      (2 * Real.pi)⁻¹ * (volume.real A : ℂ) := by
  rw [spectralDistMatrix_apply_eq_setIntegral_discreteSpectralDensity
    isMultiWideSenseStationarySeq_whiteNoiseStationarySeq
    (summable_stationaryCorrMatrix_whiteNoiseStationarySeq 0 0) hA_sub hA]
  simp_rw [discreteSpectralDensity_whiteNoiseStationarySeq]
  rw [setIntegral_const, Complex.real_smul, mul_comm]

/-- Any square-integrable random variable `Z` defines a `1`-dimensional time-constant wide-sense
stationary sequence `η 0 n = Z`. -/
theorem isMultiWideSenseStationarySeq_timeConstant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    IsMultiWideSenseStationarySeq (fun (_ : Fin 1) (_ : ℤ) ↦ Z) P :=
  isMultiWideSenseStationarySeq_iff.mpr ⟨fun _ _ ↦ hZ, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- If `∫ ω, ‖Z ω‖ ^ 2 ∂P = 1`, the time-constant sequence `η 0 n = Z` has unit correlation `1` at
every lag `τ : ℤ`. -/
theorem stationaryCorrMatrix_timeConstant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1) (τ : ℤ) :
    stationaryCorrMatrix (fun (_ : Fin 1) (_ : ℤ) ↦ Z) P τ 0 0 = 1 := by
  rw [stationaryCorrMatrix_apply]
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, hZ_var, ofReal_one]

/-- Sharpness of `ℓ¹(ℤ)` summability (part 1): the correlation sequence of a unit-variance
time-constant process is not summable on `ℤ`. -/
theorem not_summable_stationaryCorrMatrix_timeConstant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1) :
    ¬ Summable fun τ : ℤ ↦
      stationaryCorrMatrix (fun (_ : Fin 1) (_ : ℤ) ↦ Z) P τ 0 0 := by
  simp_rw [stationaryCorrMatrix_timeConstant hZ_var]
  intro hsum
  have hlim := (hsum.comp_injective Nat.cast_injective).tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- A unit-variance time-constant stationary sequence has an atom of mass `1` at frequency `{0}` in
its Cramér–Rozanov spectral distribution. -/
theorem spectralDistMatrix_timeConstant_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : MemLp Z 2 P) (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1) :
    spectralDistMatrix (isMultiWideSenseStationarySeq_timeConstant hZ) 0 0 {0} = 1 := by
  rw [spectralDistMatrix_diag_apply _ 0 (measurableSet_singleton 0),
    spectralControlMeasure_eq_herglotzIcoMeasure]
  have h1 : (fun τ : ℤ ↦ stationaryCorrMatrix (fun (_ : Fin 1) (_ : ℤ) ↦ Z) P τ 0 0) = 1 :=
    funext (stationaryCorrMatrix_timeConstant hZ_var)
  rw [h1, herglotzIcoMeasure_one, Measure.real, Measure.dirac_apply' 0 (measurableSet_singleton 0)]
  simp

/-- **Sharpness of `ℓ¹(ℤ)` summability (part 2): non-existence of an `L¹` spectral density.**
For any unit-variance time-constant stationary sequence, no Lebesgue-integrable function
`g : ℝ → ℂ` on `[0, 2π)` represents `spectralDistMatrix` on Borel subsets of `[0, 2π)`. -/
theorem not_exists_integrableOn_spectralDistMatrix_timeConstant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : MemLp Z 2 P) (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1) :
    ¬ ∃ g : ℝ → ℂ, IntegrableOn g (Set.Ico 0 (2 * Real.pi)) ∧
      ∀ A ⊆ Set.Ico 0 (2 * Real.pi), MeasurableSet A →
        spectralDistMatrix (isMultiWideSenseStationarySeq_timeConstant hZ) 0 0 A =
          ∫ x in A, g x := by
  rintro ⟨g, _, hrep⟩
  have hsub : ({0} : Set ℝ) ⊆ Set.Ico 0 (2 * Real.pi) :=
    Set.singleton_subset_iff.mpr ⟨le_rfl, Real.two_pi_pos⟩
  have h0 := hrep {0} hsub (measurableSet_singleton 0)
  rw [spectralDistMatrix_timeConstant_singleton_zero hZ hZ_var,
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure] at h0
  exact one_ne_zero h0

/-- Unconditional centered unit-variance time-constant sequence on
`(AddCircle (2 * Real.pi), AddCircle.haarAddCircle)` defined by `fourier 1`. -/
noncomputable def diracModeStationarySeq : Fin 1 → ℤ → AddCircle (2 * Real.pi) → ℂ :=
  fun _ _ ω ↦ @fourier (2 * Real.pi) 1 ω

/-- Definitional formula for `diracModeStationarySeq`. -/
theorem diracModeStationarySeq_def (u : Fin 1) (n : ℤ) (ω : AddCircle (2 * Real.pi)) :
    diracModeStationarySeq u n ω = @fourier (2 * Real.pi) 1 ω := by rfl

/-- `diracModeStationarySeq` is centered, wide-sense stationary, and has an atomic spectral measure
at `{0}` admitting no Lebesgue-integrable spectral density on `[0, 2π)`. -/
private theorem diracModeStationarySeq_witness :
    (∀ n : ℤ, ∫ ω, diracModeStationarySeq 0 n ω
      ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ = 0) ∧
    (∃ hη : IsMultiWideSenseStationarySeq diracModeStationarySeq
        (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩),
      spectralDistMatrix hη 0 0 {0} = 1 ∧
      ¬ Summable (fun τ : ℤ ↦
          stationaryCorrMatrix diracModeStationarySeq
            (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) τ 0 0) ∧
      ¬ ∃ g : ℝ → ℂ, IntegrableOn g (Set.Ico 0 (2 * Real.pi)) ∧
        ∀ A ⊆ Set.Ico 0 (2 * Real.pi), MeasurableSet A →
          spectralDistMatrix hη 0 0 A = ∫ x in A, g x) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let P := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
  let Z : AddCircle (2 * Real.pi) → ℂ := fun ω ↦ @fourier (2 * Real.pi) 1 ω
  have hZ : MemLp Z 2 P :=
    MemLp.of_bound (@fourier (2 * Real.pi) 1).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simp [Z, fourier_apply, Circle.norm_coe])
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1 := by
    have hnorm : ∀ ω, ‖Z ω‖ ^ 2 = 1 := fun ω ↦ by
      dsimp only [Z]; rw [fourier_apply, Circle.norm_coe, one_pow]
    simp_rw [hnorm]
    simp [P]
  refine ⟨fun _ ↦ integral_fourier_haarAddCircle_of_ne_zero one_ne_zero,
    isMultiWideSenseStationarySeq_timeConstant hZ,
    spectralDistMatrix_timeConstant_singleton_zero hZ hZ_var,
    not_summable_stationaryCorrMatrix_timeConstant hZ_var,
    not_exists_integrableOn_spectralDistMatrix_timeConstant hZ hZ_var⟩

end Witnesses

end PaperLib.ProbabilityTheory
