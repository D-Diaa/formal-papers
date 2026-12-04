module

public import PaperLib.Probability.HypoellipticDiffusion.BoundaryLangevin

/-!
# Stationary Non-Equilibrium States, Current Constancy, and Shifted-Gaussian Realizations

This module develops the stationary theory of boundary-driven Langevin–Hamiltonian diffusions on
$\iota \to \mathbb{R}$: the invariance hierarchy, telescoping current constancy, stationary
Stein–Fisher and Dirichlet covariance bounds, equilibrium realizations on two-bath and three-site
harmonic chains, and the forced shifted-Gaussian NESS.

## Main declarations

- `ProbabilityTheory.IsStationaryLangevinNESS.isGeneratorStationaryMeasure`,
  `ProbabilityTheory.IsGeneratorStationaryMeasure.isInfinitesimallyInvariantProbMeasure`:
  invariance hierarchy across NESS, generator stationarity, and Stratonovich invariance.
- `ProbabilityTheory.IsGeneratorStationaryMeasure.integral_eq_const_of_unscaledGeneratorAt_sub`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.totalDissipation_one_eq_zero`: telescoping
  microscopic current constancy and unit-density vanishing dissipation at equal temperatures.
- `ProbabilityTheory.IsStationaryLangevinNESS.abs_integral_coord_le_fisher`,
  `ProbabilityTheory.IsStationaryLangevinNESS.abs_integral_iPlus_le_totalDissipation`,
  `ProbabilityTheory.IsStationaryLangevinNESS.abs_integral_mul_vecFieldAct_le_dirichlet`,
  `ProbabilityTheory.IsStationaryLangevinNESS.abs_integral_iMinus_le_tiltedFisher`,
  `ProbabilityTheory.IsStationaryLangevinNESS.abs_integral_iMinus_le_totalDissipation`: stationary
  boundary and bulk Stein–Fisher and Dirichlet covariance bounds.
- `ProbabilityTheory.isStationaryLangevinNESS_unit_of_integral_generatorAt_eq_zero`,
  `ProbabilityTheory.isStationaryLangevinNESS_twoBath_equilibrium`,
  `ProbabilityTheory.isStationaryLangevinNESS_threeSiteHarmonic_equilibrium`,
  `ProbabilityTheory.twoBathForcedDensity`, `ProbabilityTheory.twoBathForcedMeasure`,
  `ProbabilityTheory.twoBathForcedMeasure_eq_pi`,
  `ProbabilityTheory.isStationaryLangevinNESS_twoBath_forced`,
  `ProbabilityTheory.totalDissipation_twoBathForcedDensity`: equilibrium and forced realizations.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section StationaryNESSProperties

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma mul_sqrt_le_sqrt_div_mul_sqrt {T γ I E : ℝ} (hT : 0 ≤ T) (hγ : 0 < γ)
    (hle : γ * T * I ≤ E) : T * Real.sqrt I ≤ Real.sqrt (T / γ) * Real.sqrt E := by
  have h1 : Real.sqrt (T / γ) * Real.sqrt (γ * T * I) = T * Real.sqrt I := by
    rw [← Real.sqrt_mul (div_nonneg hT hγ.le),
      show T / γ * (γ * T * I) = T ^ 2 * I by have := hγ.ne'; field_simp,
      Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT]
  rw [← h1]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)

/-- Every smooth stationary NESS $(\mu_{\mathrm{ss}}, f_{\mathrm{ss}})$ of `B` yields a
generator-stationary probability measure `IsGeneratorStationaryMeasure B μ_ss`. -/
theorem IsStationaryLangevinNESS.isGeneratorStationaryMeasure
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) : IsGeneratorStationaryMeasure B μ_ss := by
  rw [isStationaryLangevinNESS_iff] at hss; rw [isGeneratorStationaryMeasure_iff]
  exact ⟨hss.1, fun hF ↦ ⟨(hss.2.2.2.2.2.1 (B.continuous_generatorAt 0 hF.contDiff)
    (B.hasPolynomialGrowth_generatorAt 0 hF)).1, hss.2.2.2.2.2.2.2.2.2 hF⟩⟩

/-- Every generator-stationary probability measure $\nu$ of `B` is an infinitesimally invariant
probability measure of `(B.stratonovichDriftAt 0, B.stratonovichDiffusion)`. -/
theorem IsGeneratorStationaryMeasure.isInfinitesimallyInvariantProbMeasure
    {B : BoundaryLangevinDiffusion ι κ} {ν : Measure (ι → ℝ)}
    (hν : IsGeneratorStationaryMeasure B ν) :
    IsInfinitesimallyInvariantProbMeasure (B.stratonovichDriftAt 0) B.stratonovichDiffusion ν := by
  rw [isGeneratorStationaryMeasure_iff] at hν; rw [isInfinitesimallyInvariantProbMeasure_iff]
  refine ⟨hν.1, fun φ hφ hsupp ↦ ?_⟩
  have heq : stratonovichDiffusionOp (B.stratonovichDriftAt 0) B.stratonovichDiffusion φ =
      B.generatorAt 0 φ := funext (B.stratonovichDiffusionOp_eq_generatorAt 0 hφ)
  rw [heq]; exact hν.2 (IsAdmissibleObservable.of_hasCompactSupport hφ hsupp)

/-- Under any generator-stationary measure $\nu$ of `B`, `B.unscaledGeneratorAt 0 F` is integrable
for every admissible observable $F$. -/
theorem IsGeneratorStationaryMeasure.integrable_unscaledGeneratorAt
    {B : BoundaryLangevinDiffusion ι κ} {ν : Measure (ι → ℝ)}
    (hν : IsGeneratorStationaryMeasure B ν) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    Integrable (B.unscaledGeneratorAt 0 F) ν := by
  rw [isGeneratorStationaryMeasure_iff] at hν
  have heq : B.unscaledGeneratorAt 0 F = fun x ↦ B.scale⁻¹ * B.generatorAt 0 F x := by
    ext x; rw [BoundaryLangevinDiffusion.generatorAt_apply, inv_mul_cancel_left₀ B.scale_pos.ne']
  rw [heq]; exact ((hν.2 hF).1).const_mul B.scale⁻¹

/-- Under any generator-stationary measure $\nu$ of `B`, `B.unscaledGeneratorAt 0 F` has zero
expectation for every admissible observable $F$. -/
theorem IsGeneratorStationaryMeasure.integral_unscaledGeneratorAt_eq_zero
    {B : BoundaryLangevinDiffusion ι κ} {ν : Measure (ι → ℝ)}
    (hν : IsGeneratorStationaryMeasure B ν) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, B.unscaledGeneratorAt 0 F x ∂ν = 0 := by
  rw [isGeneratorStationaryMeasure_iff] at hν
  have hgen := (hν.2 hF).2
  simp only [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul] at hgen
  exact (mul_eq_zero.mp hgen).resolve_left B.scale_pos.ne'

/-- Under any smooth stationary NESS $(\mu_{\mathrm{ss}}, f_{\mathrm{ss}})$ of `B`,
`B.unscaledGeneratorAt 0 F` has zero expectation for every admissible observable $F$. -/
theorem IsStationaryLangevinNESS.integral_unscaledGeneratorAt_eq_zero
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {F : (ι → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) : ∫ x, B.unscaledGeneratorAt 0 F x ∂μ_ss = 0 :=
  hss.isGeneratorStationaryMeasure.integral_unscaledGeneratorAt_eq_zero hF

/-- Telescoping current constancy under `IsGeneratorStationaryMeasure` when $L_0^{(0)} E_m =
J_m - J_{m + 1}$. -/
theorem IsGeneratorStationaryMeasure.integral_eq_const_of_unscaledGeneratorAt_sub
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)}
    (hμ : IsGeneratorStationaryMeasure B μ_ss) {N : ℕ}
    {E : ℕ → (ι → ℝ) → ℝ} {J : ℕ → (ι → ℝ) → ℝ}
    (hE : ∀ m ≤ N, IsAdmissibleObservable (E m))
    (hJ : ∀ m ≤ N + 1, Integrable (J m) μ_ss)
    (hbal : ∀ m ≤ N, ∀ x, B.unscaledGeneratorAt 0 (E m) x = J m x - J (m + 1) x) :
    ∀ m ≤ N + 1, ∫ x, J m x ∂μ_ss = ∫ x, J 0 x ∂μ_ss := by
  intro m hm
  induction m with
  | zero => rfl
  | succ k ih =>
    have hk : k ≤ N := Nat.le_of_succ_le_succ hm
    have h0 := hμ.integral_unscaledGeneratorAt_eq_zero (hE k hk)
    simp_rw [hbal k hk] at h0
    rw [integral_sub (hJ k (by omega)) (hJ (k + 1) hm), sub_eq_zero] at h0
    exact h0.symm.trans (ih (by omega))

/-- Telescoping current constancy under `IsStationaryLangevinNESS` for polynomial-growth $J_m$. -/
theorem IsStationaryLangevinNESS.integral_eq_const_of_unscaledGeneratorAt_sub
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {N : ℕ}
    {E : ℕ → (ι → ℝ) → ℝ} {J : ℕ → (ι → ℝ) → ℝ}
    (hE : ∀ m ≤ N, IsAdmissibleObservable (E m))
    (hJ_cont : ∀ m ≤ N + 1, Continuous (J m))
    (hJ_poly : ∀ m ≤ N + 1, HasPolynomialGrowth (J m))
    (hbal : ∀ m ≤ N, ∀ x, B.unscaledGeneratorAt 0 (E m) x = J m x - J (m + 1) x) :
    ∀ m ≤ N + 1, ∫ x, J m x ∂μ_ss = ∫ x, J 0 x ∂μ_ss := by
  have hss' := (isStationaryLangevinNESS_iff B μ_ss f_ss).mp hss
  exact hss.isGeneratorStationaryMeasure.integral_eq_const_of_unscaledGeneratorAt_sub hE
    (fun m hm ↦ (hss'.2.2.2.2.2.1 (hJ_cont m hm) (hJ_poly m hm)).1) hbal

private lemma IsStationaryLangevinNESS.eval_mul_and_sq
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) (i : ι) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G) :
    (Integrable (fun x ↦ x i * G x * f_ss x) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ x, x i * G x ∂μ_ss = ∫ x, x i * G x * f_ss x ∂(gaussianRefMeasure ι B.TPlus)) ∧
    (Integrable (fun x ↦ (G x) ^ 2 * f_ss x) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ x, (G x) ^ 2 ∂μ_ss = ∫ x, (G x) ^ 2 * f_ss x ∂(gaussianRefMeasure ι B.TPlus)) := by
  rw [isStationaryLangevinNESS_iff] at hss
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc1 : Continuous (fun x : ι → ℝ ↦ x i * G x) := pr.continuous.fun_mul hG_smooth.continuous
  have hc2 : Continuous (fun x : ι → ℝ ↦ (G x) ^ 2) := hG_smooth.continuous.pow 2
  exact ⟨(hss.2.2.2.2.2.1 hc1 (hG_poly.eval_mul i)).2, (hss.2.2.2.2.2.1 hc2 hG_poly.sq).2⟩

/-- Coordinate Stein–Fisher bound under `IsStationaryLangevinNESS` when $\partial_i G = 0$ and the
$i$-th Fisher integrand is integrable. -/
theorem IsStationaryLangevinNESS.abs_integral_coord_le_fisher
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) (i : ι) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial i G x = 0)
    (hfish_int : Integrable (fun x ↦ (coordPartial i f_ss x) ^ 2 / f_ss x)
      (gaussianRefMeasure ι B.TPlus)) :
    |∫ x, x i * G x ∂μ_ss| ≤
      (B.TPlus : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
        Real.sqrt (coordFisherInfo i (gaussianRefMeasure ι B.TPlus) f_ss) := by
  obtain ⟨⟨hxG_int, hxG_eq⟩, ⟨hG2_int, hG2_eq⟩⟩ := hss.eval_mul_and_sq i hG_smooth hG_poly
  rw [isStationaryLangevinNESS_iff] at hss; rw [hxG_eq, hG2_eq]
  exact abs_integral_eval_mul_le_coordFisherInfo i B.TPlus
    (hG_smooth.differentiable (by simp)) (hss.2.1.differentiable (by simp))
    hss.2.2.1 hG_indep hxG_int hG2_int hfish_int

/-- Right-bath Stein–Fisher covariance bound under `IsStationaryLangevinNESS` when
$\partial_{i_+} G = 0$. -/
theorem IsStationaryLangevinNESS.abs_integral_iPlus_le_fisher
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iPlus G x = 0) :
    |∫ x, x B.iPlus * G x ∂μ_ss| ≤
      (B.TPlus : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
        Real.sqrt (coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f_ss) :=
  hss.abs_integral_coord_le_fisher B.iPlus hG_smooth hG_poly hG_indep
    ((isStationaryLangevinNESS_iff B μ_ss f_ss).mp hss).2.2.2.2.2.2.1

/-- Right-bath covariance bound against `B.totalDissipation f_ss` when $\partial_{i_+} G = 0$. -/
theorem IsStationaryLangevinNESS.abs_integral_iPlus_le_totalDissipation
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iPlus G x = 0) :
    |∫ x, x B.iPlus * G x ∂μ_ss| ≤
      Real.sqrt ((B.TPlus : ℝ) / B.γTilde) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
        Real.sqrt (B.totalDissipation f_ss) := by
  have h1 := hss.abs_integral_iPlus_le_fisher hG_smooth hG_poly hG_indep
  have hf_nn : ∀ x, 0 ≤ f_ss x := fun x ↦ (((isStationaryLangevinNESS_iff B μ_ss f_ss).mp
    hss).2.2.1 x).le
  have h2 := mul_sqrt_le_sqrt_div_mul_sqrt B.TPlus.coe_nonneg B.γTilde_pos
    (B.coordFisherInfo_iPlus_le_totalDissipation hf_nn)
  calc |∫ x, x B.iPlus * G x ∂μ_ss|
      ≤ Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
          ((B.TPlus : ℝ) * Real.sqrt (coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f_ss))
          := by linarith
    _ ≤ Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
          (Real.sqrt ((B.TPlus : ℝ) / B.γTilde) * Real.sqrt (B.totalDissipation f_ss)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = Real.sqrt ((B.TPlus : ℝ) / B.γTilde) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
          Real.sqrt (B.totalDissipation f_ss) := by ring

/-- Bulk vector-field Cauchy–Schwarz bound against `dirichletDissipation (B.X k)`. -/
theorem IsStationaryLangevinNESS.abs_integral_mul_vecFieldAct_le_dirichlet
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G) (k : κ) :
    |∫ x, G x * vecFieldAct (B.X k) f_ss x ∂(gaussianRefMeasure ι B.TPlus)| ≤
      Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
        Real.sqrt (dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) f_ss) := by
  obtain ⟨_, ⟨hG2_int, hG2_eq⟩⟩ := hss.eval_mul_and_sq B.iPlus hG_smooth hG_poly
  rw [isStationaryLangevinNESS_iff] at hss; rw [hG2_eq, dirichletDissipation_apply]
  exact abs_integral_mul_le_sqrt_mul_sqrt_density _ hss.2.2.1
    hG_smooth.continuous.aestronglyMeasurable
    (contDiff_vecFieldAct (B.contDiff_X k) hss.2.1).continuous.aestronglyMeasurable
    hG2_int (hss.2.2.2.2.2.2.2.1 k)

/-- Left-bath tilted Stein–Fisher bound when $\partial_{i_-} G = 0$. -/
theorem IsStationaryLangevinNESS.abs_integral_iMinus_le_tiltedFisher
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iMinus G x = 0) :
    |∫ x, x B.iMinus * G x ∂μ_ss| ≤
      (B.TMinus : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
        Real.sqrt (tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f_ss) := by
  obtain ⟨⟨hxG_int, hxG_eq⟩, ⟨hG2_int, hG2_eq⟩⟩ := hss.eval_mul_and_sq B.iMinus hG_smooth hG_poly
  rw [isStationaryLangevinNESS_iff] at hss; rw [hxG_eq, hG2_eq]
  exact abs_integral_eval_mul_le_tiltedFisherInfo B.iMinus B.TMinus_ne_zero B.TPlus_ne_zero
    hG_smooth hss.2.1 hss.2.2.1 hG_indep hxG_int hG2_int hss.2.2.2.2.2.2.2.2.1

/-- Left-bath covariance bound against `B.totalDissipation f_ss` when $\partial_{i_-} G = 0$. -/
theorem IsStationaryLangevinNESS.abs_integral_iMinus_le_totalDissipation
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) {G : (ι → ℝ) → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iMinus G x = 0) :
    |∫ x, x B.iMinus * G x ∂μ_ss| ≤
      Real.sqrt ((B.TMinus : ℝ) / B.γTilde) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
        Real.sqrt (B.totalDissipation f_ss) := by
  have h1 := hss.abs_integral_iMinus_le_tiltedFisher hG_smooth hG_poly hG_indep
  have hf_nn : ∀ x, 0 ≤ f_ss x := fun x ↦ (((isStationaryLangevinNESS_iff B μ_ss f_ss).mp
    hss).2.2.1 x).le
  have h2 := mul_sqrt_le_sqrt_div_mul_sqrt B.TMinus.coe_nonneg B.γTilde_pos
    (B.tiltedCoordFisherInfo_iMinus_le_totalDissipation hf_nn)
  calc |∫ x, x B.iMinus * G x ∂μ_ss|
      ≤ Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
          ((B.TMinus : ℝ) * Real.sqrt (tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f_ss)) := by
        linarith
    _ ≤ Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
          (Real.sqrt ((B.TMinus : ℝ) / B.γTilde) * Real.sqrt (B.totalDissipation f_ss)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = Real.sqrt ((B.TMinus : ℝ) / B.γTilde) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ_ss) *
          Real.sqrt (B.totalDissipation f_ss) := by ring

end StationaryNESSProperties

section EquilibriumAndForcedRealizations

/-- At equal bath temperatures $T_- = T_+$, the constant unit density $f \equiv 1$ has vanishing
total dissipation and boundary Fisher informations. -/
theorem BoundaryLangevinDiffusion.totalDissipation_one_eq_zero {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) (hT : B.TMinus = B.TPlus) :
    B.totalDissipation (fun _ ↦ 1) = 0 ∧
      coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (fun _ ↦ 1) = 0 ∧
      tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (fun _ ↦ 1) = 0 := by
  have hq1 : (fun y : ι → ℝ ↦ (1 : ℝ) / gaussianRefRatio ι B.TMinus B.TPlus y) = fun _ ↦ 1 := by
    ext y
    rw [hT, gaussianRefRatio_apply, div_self (gaussianRefDensity_pos B.TPlus_ne_zero y).ne',
      div_self one_ne_zero]
  refine ⟨?_, by simp, ?_⟩
  · rw [BoundaryLangevinDiffusion.totalDissipation_apply, tiltedCoordFisherInfo_apply, hq1]
    simp
  · rw [tiltedCoordFisherInfo_apply, hq1]; simp

/-- General isothermal equilibrium criterion making $(\nu_{T_+}, 1)$ a stationary NESS. -/
theorem isStationaryLangevinNESS_unit_of_integral_generatorAt_eq_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hT : B.TMinus = B.TPlus) (_ : B.τExt 0 = 0)
    (hgen : ∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F →
      ∫ x, B.generatorAt 0 F x ∂(gaussianRefMeasure ι B.TPlus) = 0) :
    IsStationaryLangevinNESS B (gaussianRefMeasure ι B.TPlus) (fun _ ↦ 1) := by
  rw [isStationaryLangevinNESS_iff]
  have hq1 : (fun y : ι → ℝ ↦ (1 : ℝ) / gaussianRefRatio ι B.TMinus B.TPlus y) = fun _ ↦ 1 := by
    ext y
    rw [hT, gaussianRefRatio_apply, div_self (gaussianRefDensity_pos B.TPlus_ne_zero y).ne',
      div_self one_ne_zero]
  refine ⟨inferInstance, contDiff_const, fun _ ↦ zero_lt_one, by simp, by simp, ?_,
    by simp, fun _ ↦ by simp, ?_, fun hF ↦ hgen hF⟩
  · intro F hFc hFp
    have hint := integrable_gaussianRefMeasure_of_hasPolynomialGrowth B.TPlus hFc hFp
    exact ⟨hint, by simpa using hint, by simp⟩
  · rw [hq1]; simp

/-- Equilibrium NESS realization on `twoBathLangevin` when $\tau_{\mathrm{ext}}(0) = 0$. -/
theorem isStationaryLangevinNESS_twoBath_equilibrium (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsStationaryLangevinNESS (twoBathLangevin T T τExt hτ) (gaussianRefMeasure (Fin 2) T)
      (fun _ ↦ 1) := by
  refine isStationaryLangevinNESS_unit_of_integral_generatorAt_eq_zero
    (twoBathLangevin T T τExt hτ) rfl hτ0 fun {F} hF ↦ ?_
  obtain ⟨hi0, hz0⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (0 : Fin 2) T hF
  obtain ⟨hi1, hz1⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (1 : Fin 2) T hF
  have hgen_eq : ∀ x : Fin 2 → ℝ, (twoBathLangevin T T τExt hτ).generatorAt 0 F x =
      coordOrnsteinUhlenbeck 0 T F x + coordOrnsteinUhlenbeck 1 T F x := fun x ↦ by
    have hdr0 : (twoBathLangevin T T τExt hτ).driftAt 0 x = 0 := by
      ext i; simp [BoundaryLangevinDiffusion.driftAt_apply, hτ0]
    have hv0 : vecFieldAct ((twoBathLangevin T T τExt hτ).driftAt 0) F x = 0 := by
      rw [vecFieldAct_eq_fderiv _ ((hF.contDiff.differentiable (by simp)) x), hdr0, map_zero]
    simp only [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hv0, twoBathLangevin_scale,
      twoBathLangevin_γ, twoBathLangevin_γTilde, twoBathLangevin_TMinus, twoBathLangevin_TPlus,
      twoBathLangevin_iMinus, twoBathLangevin_iPlus, Fintype.sum_empty]
    ring
  rw [twoBathLangevin_TPlus]; simp_rw [hgen_eq]; rw [integral_add hi0 hi1, hz0, hz1, add_zero]

/-- Equilibrium NESS realization on `threeSiteHarmonicLangevin` at $\tau_{\mathrm{ext}}(0) = 0$. -/
theorem isStationaryLangevinNESS_threeSiteHarmonic_equilibrium (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsStationaryLangevinNESS (threeSiteHarmonicLangevin T T τExt hτ)
      (gaussianRefMeasure (Fin 3) T) (fun _ ↦ 1) := by
  refine isStationaryLangevinNESS_unit_of_integral_generatorAt_eq_zero
    (threeSiteHarmonicLangevin T T τExt hτ) rfl hτ0 fun {F} hF ↦ ?_
  obtain ⟨hi_r01, hz_r01⟩ := integrable_and_integral_rotation_eq_zero
    (i := (0 : Fin 3)) (j := 1) (by decide) T hF
  obtain ⟨hi_r12, hz_r12⟩ := integrable_and_integral_rotation_eq_zero
    (i := (1 : Fin 3)) (j := 2) (by decide) T hF
  obtain ⟨hi_ou0, hz_ou0⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (0 : Fin 3) T hF
  obtain ⟨hi_ou2, hz_ou2⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (2 : Fin 3) T hF
  have hgen_eq : ∀ x : Fin 3 → ℝ,
      (threeSiteHarmonicLangevin T T τExt hτ).generatorAt 0 F x =
        ((x 1 * coordPartial 0 F x - x 0 * coordPartial 1 F x) +
          (x 2 * coordPartial 1 F x - x 1 * coordPartial 2 F x)) +
        (coordOrnsteinUhlenbeck 0 T F x + coordOrnsteinUhlenbeck 2 T F x) := fun x ↦ by
    have hdF : DifferentiableAt ℝ F x := (hF.contDiff.differentiable (by simp)) x
    have hdr : vecFieldAct ((threeSiteHarmonicLangevin T T τExt hτ).driftAt 0) F x =
        (x 1 * coordPartial 0 F x - x 0 * coordPartial 1 F x) +
          (x 2 * coordPartial 1 F x - x 1 * coordPartial 2 F x) := by
      have hv : (threeSiteHarmonicLangevin T T τExt hτ).driftAt 0 x =
          x 1 • Pi.single (0 : Fin 3) 1 + (x 2 - x 0) • Pi.single 1 1 +
            (-x 1) • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp [BoundaryLangevinDiffusion.driftAt_apply,
          threeSiteHarmonicDrift_apply, hτ0]
      rw [vecFieldAct_eq_fderiv _ hdF, hv, coordPartial_apply, coordPartial_apply,
        coordPartial_apply, hdF.lineDeriv_eq_fderiv, hdF.lineDeriv_eq_fderiv,
        hdF.lineDeriv_eq_fderiv]
      simp only [map_add, map_smul, smul_eq_mul]; ring
    simp only [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdr,
      threeSiteHarmonicLangevin_scale, threeSiteHarmonicLangevin_γ,
      threeSiteHarmonicLangevin_γTilde, threeSiteHarmonicLangevin_TMinus,
      threeSiteHarmonicLangevin_TPlus, threeSiteHarmonicLangevin_iMinus,
      threeSiteHarmonicLangevin_iPlus, Fintype.sum_empty]; ring
  have hadd1 := integral_add (hi_r01.add hi_r12) (hi_ou0.add hi_ou2)
  have hadd2 := integral_add hi_r01 hi_r12
  have hadd3 := integral_add hi_ou0 hi_ou2
  dsimp only [Pi.add_apply] at hadd1
  rw [threeSiteHarmonicLangevin_TPlus]; simp_rw [hgen_eq]
  rw [hadd1, hadd2, hadd3, hz_r01, hz_r12, hz_ou0, hz_ou2]; ring

/-- Under $\tau_{\mathrm{ext}}(0) = 0$, $\nu_T$ is an infinitesimally invariant Stratonovich
probability measure of `twoBathLangevin T T τExt hτ`. -/
theorem isInfinitesimallyInvariantProbMeasure_twoBath_gaussian (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsInfinitesimallyInvariantProbMeasure
      ((twoBathLangevin T T τExt hτ).stratonovichDriftAt 0)
      (twoBathLangevin T T τExt hτ).stratonovichDiffusion (gaussianRefMeasure (Fin 2) T) :=
  (isStationaryLangevinNESS_twoBath_equilibrium T τExt hτ
    hτ0).isGeneratorStationaryMeasure.isInfinitesimallyInvariantProbMeasure

/-- Under $\tau_{\mathrm{ext}}(0) = 0$, $\nu_T$ is an infinitesimally invariant Stratonovich
probability measure of `threeSiteHarmonicLangevin T T τExt hτ`. -/
theorem isInfinitesimallyInvariantProbMeasure_threeSiteHarmonic_gaussian (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsInfinitesimallyInvariantProbMeasure
      ((threeSiteHarmonicLangevin T T τExt hτ).stratonovichDriftAt 0)
      (threeSiteHarmonicLangevin T T τExt hτ).stratonovichDiffusion
      (gaussianRefMeasure (Fin 3) T) :=
  (isStationaryLangevinNESS_threeSiteHarmonic_equilibrium T τExt hτ
    hτ0).isGeneratorStationaryMeasure.isInfinitesimallyInvariantProbMeasure

/-- Shifted-Gaussian NESS density $f_{\tau_0}(x_0, x_1) = \exp\bigl(\frac{\tau_0}{T} x_1 -
\frac{\tau_0^2}{2 T}\bigr)$ on $\mathrm{Fin}\,2 \to \mathbb{R}$ relative to $\nu_T$. -/
noncomputable def twoBathForcedDensity (T : ℝ≥0) (τ₀ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.exp ((τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ)))

/-- Pointwise evaluation of `ProbabilityTheory.twoBathForcedDensity`. -/
@[simp, grind =] lemma twoBathForcedDensity_apply (T : ℝ≥0) (τ₀ : ℝ) (x : Fin 2 → ℝ) :
    twoBathForcedDensity T τ₀ x = Real.exp ((τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ))) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.twoBathForcedDensity`. -/
lemma twoBathForcedDensity_def (T : ℝ≥0) (τ₀ : ℝ) : twoBathForcedDensity T τ₀ =
    fun x : Fin 2 → ℝ ↦ Real.exp ((τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ))) := rfl

/-- At zero forcing $\tau_0 = 0$, `twoBathForcedDensity T 0` reduces to the unit density $1$. -/
lemma twoBathForcedDensity_zero_force (T : ℝ≥0) (x : Fin 2 → ℝ) :
    twoBathForcedDensity T 0 x = 1 := by simp [twoBathForcedDensity_apply]

/-- Shifted-Gaussian stationary measure $\mu_{\tau_0} = \mathcal{N}(0, T) \otimes
\mathcal{N}(\tau_0, T)$ on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
noncomputable def twoBathForcedMeasure (T : ℝ≥0) (τ₀ : ℝ) : Measure (Fin 2 → ℝ) :=
  (gaussianRefMeasure (Fin 2) T).map (MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ))

/-- Evaluation of `ProbabilityTheory.twoBathForcedMeasure` on a set `s`. -/
@[simp, grind =] lemma twoBathForcedMeasure_apply (T : ℝ≥0) (τ₀ : ℝ) (s : Set (Fin 2 → ℝ)) :
    twoBathForcedMeasure T τ₀ s =
      gaussianRefMeasure (Fin 2) T (MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ) ⁻¹' s) :=
  (MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ)).map_apply s

/-- Definitional equation for `ProbabilityTheory.twoBathForcedMeasure` as a translated Gaussian
product measure. -/
lemma twoBathForcedMeasure_def (T : ℝ≥0) (τ₀ : ℝ) : twoBathForcedMeasure T τ₀ =
    (gaussianRefMeasure (Fin 2) T).map (MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ)) := rfl

/-- At zero forcing $\tau_0 = 0$, `twoBathForcedMeasure T 0` reduces to `gaussianRefMeasure`. -/
@[simp] lemma twoBathForcedMeasure_zero_force (T : ℝ≥0) :
    twoBathForcedMeasure T 0 = gaussianRefMeasure (Fin 2) T := by
  have h0 : (![0, (0 : ℝ)] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  ext s _; rw [twoBathForcedMeasure_apply, h0]; simp

/-- Product-measure identification $\mu_{\tau_0} = \mathcal{N}(0, T) \otimes \mathcal{N}(\tau_0, T)$
of `ProbabilityTheory.twoBathForcedMeasure`. -/
theorem twoBathForcedMeasure_eq_pi (T : ℝ≥0) (τ₀ : ℝ) :
    twoBathForcedMeasure T τ₀ = Measure.pi ![gaussianReal 0 T, gaussianReal τ₀ T] := by
  have : ∀ i : Fin 2, SigmaFinite (![gaussianReal 0 T, gaussianReal τ₀ T] i) := fun i ↦ by
    fin_cases i <;> dsimp <;> infer_instance
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [twoBathForcedMeasure_apply, gaussianRefMeasure_def]
  have hpre : MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ) ⁻¹' Set.univ.pi s =
      Set.univ.pi ![s 0, (· + τ₀) ⁻¹' s 1] := by
    ext x
    change (x + ![0, τ₀]) ∈ Set.univ.pi s ↔ x ∈ Set.univ.pi ![s 0, (· + τ₀) ⁻¹' s 1]
    simp only [Set.mem_univ_pi, Fin.forall_fin_two, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, mem_preimage]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1
  have hm := gaussianReal_map_add_const (μ := 0) (v := T) τ₀
  rw [zero_add] at hm
  rw [← hm, Measure.map_apply (measurable_add_const τ₀) (hs 1)]

private lemma twoBathForcedMeasure_eq_withDensity {T : ℝ≥0} (hT : T ≠ 0) (τ₀ : ℝ) :
    twoBathForcedMeasure T τ₀ = (gaussianRefMeasure (Fin 2) T).withDensity
      (fun x ↦ ENNReal.ofReal (twoBathForcedDensity T τ₀ x)) := by
  let e := MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ)
  have hT0 : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT
  have hmp : MeasurePreserving e (volume : Measure (Fin 2 → ℝ)) volume :=
    measurePreserving_add_right volume (![0, τ₀] : Fin 2 → ℝ)
  have hmf : Measurable (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (twoBathForcedDensity T τ₀ x)) := by
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    exact (Real.continuous_exp.comp ((continuous_const.mul p1.continuous).sub
      continuous_const)).measurable.ennreal_ofReal
  symm; ext s hs
  rw [twoBathForcedMeasure_def, gaussianRefMeasure_eq_withDensity hT,
    ← withDensity_mul _ (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal hmf,
    e.map_apply s, withDensity_apply _ hs, withDensity_apply _ (e.measurable hs),
    ← lintegral_indicator hs, ← lintegral_indicator (e.measurable hs),
    ← hmp.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ s
  · have hxe : x ∈ e ⁻¹' s := hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxe, Pi.mul_apply,
      ← ENNReal.ofReal_mul (gaussianRefDensity_nonneg T (e x))]
    congr 1
    have he0 : (e x) 0 = x 0 := add_zero (x 0)
    have he1 : (e x) 1 = x 1 + τ₀ := rfl
    rw [gaussianRefDensity_apply, gaussianRefDensity_apply, Fin.prod_univ_two, Fin.prod_univ_two,
      he0, twoBathForcedDensity_apply, he1, mul_assoc]; congr 1
    rw [gaussianPDFReal, gaussianPDFReal, sub_zero, sub_zero, mul_assoc, ← Real.exp_add]
    congr 1; congr 1; field_simp; ring
  · have hxe : x ∉ e ⁻¹' s := hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxe]

private lemma coordPartial_zero_twoBathForcedDensity (T : ℝ≥0) (τ₀ : ℝ) (x : Fin 2 → ℝ) :
    coordPartial (0 : Fin 2) (twoBathForcedDensity T τ₀) x = 0 := by
  rw [coordPartial_eq_deriv_update]
  have hc : (fun t : ℝ ↦ twoBathForcedDensity T τ₀ (Function.update x 0 t)) =
      fun _ ↦ twoBathForcedDensity T τ₀ x := by
    ext t; simp [twoBathForcedDensity_apply]
  rw [hc, deriv_const]

private lemma coordPartial_one_twoBathForcedDensity (T : ℝ≥0) (τ₀ : ℝ) (x : Fin 2 → ℝ) :
    coordPartial (1 : Fin 2) (twoBathForcedDensity T τ₀) x =
      (τ₀ / (T : ℝ)) * twoBathForcedDensity T τ₀ x := by
  rw [coordPartial_eq_deriv_update]
  have hlin : (fun t : ℝ ↦ twoBathForcedDensity T τ₀ (Function.update x 1 t)) =
      fun t ↦ Real.exp ((τ₀ / (T : ℝ)) * t - τ₀ ^ 2 / (2 * (T : ℝ))) := by
    ext t; simp [twoBathForcedDensity_apply]
  rw [hlin]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp ((τ₀ / (T : ℝ)) * t - τ₀ ^ 2 / (2 * (T : ℝ))))
      (Real.exp ((τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ))) * (τ₀ / (T : ℝ))) (x 1) :=
    (((hasDerivAt_id' (x 1)).const_mul (τ₀ / (T : ℝ))).sub_const
      (τ₀ ^ 2 / (2 * (T : ℝ)))).exp.congr_deriv (by ring)
  rw [hd.deriv, mul_comm, twoBathForcedDensity_apply]

private lemma integral_eval_one_twoBathForcedMeasure (T : ℝ≥0) (τ₀ : ℝ) :
    ∫ x, x 1 ∂(twoBathForcedMeasure T τ₀) = τ₀ := by
  let e := MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ)
  have hev := isAdmissibleObservable_eval (1 : Fin 2)
  rw [twoBathForcedMeasure_def,
    integral_map e.measurable.aemeasurable (measurable_pi_apply (1 : Fin 2)).aestronglyMeasurable]
  have he1 : (fun x : Fin 2 → ℝ ↦ (e x) 1) = fun x ↦ x 1 + τ₀ := rfl
  rw [he1, integral_add (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
      hev.contDiff.continuous hev.hasPolynomialGrowth) (integrable_const τ₀),
    integral_eval_gaussianRefMeasure, integral_const, probReal_univ, smul_eq_mul]; ring

private lemma integral_generatorAt_twoBathForcedMeasure_eq_zero (T : ℝ≥0) [NeZero T] (τ₀ : ℝ)
    {F : (Fin 2 → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).generatorAt 0 F x
      ∂(twoBathForcedMeasure T τ₀) = 0 := by
  let e := MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ)
  have hss0 := (isStationaryLangevinNESS_iff _ _ _).mp
    (isStationaryLangevinNESS_twoBath_equilibrium T (fun _ ↦ 0) contDiff_const rfl)
  let F_shift : (Fin 2 → ℝ) → ℝ := fun x ↦ F (x + ![0, τ₀])
  have hFs : IsAdmissibleObservable F_shift := hF.comp_add_right ![0, τ₀]
  have hgen_form : ∀ (τ : ℝ) {H : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ}, DifferentiableAt ℝ H z →
      (twoBathLangevin T T (fun _ ↦ τ) contDiff_const).generatorAt 0 H z =
        τ * coordPartial 1 H z +
          ((T : ℝ) * coordPartial 0 (coordPartial 0 H) z - z 0 * coordPartial 0 H z) +
          ((T : ℝ) * coordPartial 1 (coordPartial 1 H) z - z 1 * coordPartial 1 H z) :=
    fun τ {H z} hdH ↦ by
      have hdr_vec : (twoBathLangevin T T (fun _ ↦ τ) contDiff_const).driftAt 0 z =
          τ • Pi.single 1 1 := by ext i; simp [BoundaryLangevinDiffusion.driftAt_apply]
      have hdr : vecFieldAct ((twoBathLangevin T T (fun _ ↦ τ) contDiff_const).driftAt 0) H z =
          τ * coordPartial 1 H z := by
        rw [vecFieldAct_eq_fderiv _ hdH, hdr_vec, map_smul, smul_eq_mul, coordPartial_apply,
          hdH.lineDeriv_eq_fderiv]
      simp only [BoundaryLangevinDiffusion.generatorAt_apply,
        BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdr, twoBathLangevin_scale,
        twoBathLangevin_γ, twoBathLangevin_γTilde, twoBathLangevin_TMinus, twoBathLangevin_TPlus,
        twoBathLangevin_iMinus, twoBathLangevin_iPlus, coordOrnsteinUhlenbeck_apply,
        Fintype.sum_empty]; ring
  have hgen_shift : ∀ x : Fin 2 → ℝ,
      (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).generatorAt 0 F (e x) =
        (twoBathLangevin T T (fun _ ↦ 0) contDiff_const).generatorAt 0 F_shift x := fun x ↦ by
    rw [hgen_form τ₀ ((hF.contDiff.differentiable (by simp)) (e x)),
      hgen_form 0 ((hFs.contDiff.differentiable (by simp)) x)]
    have hcp2 : ∀ i : Fin 2, coordPartial i (coordPartial i F_shift) x =
        coordPartial i (coordPartial i F) (e x) := fun i ↦ by
      have hfun : coordPartial i F_shift = fun z ↦ coordPartial i F (z + ![0, τ₀]) :=
        funext fun z ↦ coordPartial_comp_add_right ![0, τ₀] i F z
      rw [hfun]; exact coordPartial_comp_add_right ![0, τ₀] i (coordPartial i F) x
    have he0 : (e x) 0 = x 0 := add_zero (x 0)
    have he1 : (e x) 1 = x 1 + τ₀ := rfl
    have he : e x = x + ![0, τ₀] := rfl
    rw [coordPartial_comp_add_right ![0, τ₀] 0 F x, hcp2 0,
      coordPartial_comp_add_right ![0, τ₀] 1 F x, hcp2 1, he0, he1, he]; ring
  have hgen_cont := (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).continuous_generatorAt 0
    hF.contDiff
  rw [twoBathForcedMeasure_def,
    integral_map e.measurable.aemeasurable hgen_cont.aestronglyMeasurable]
  simp_rw [hgen_shift]; exact hss0.2.2.2.2.2.2.2.2.2 hFs

/-- Forced non-equilibrium shifted-Gaussian NESS realization on `twoBathLangevin`. -/
theorem isStationaryLangevinNESS_twoBath_forced (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    IsStationaryLangevinNESS (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const)
      (twoBathForcedMeasure T τ₀) (twoBathForcedDensity T τ₀) := by
  rw [isStationaryLangevinNESS_iff]
  have hT : T ≠ 0 := NeZero.ne T
  let e := MeasurableEquiv.addRight (![0, τ₀] : Fin 2 → ℝ)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hprob : IsProbabilityMeasure (twoBathForcedMeasure T τ₀) :=
    ⟨by rw [twoBathForcedMeasure_apply, Set.preimage_univ, measure_univ]⟩
  have hf_smooth : ContDiff ℝ ∞ (twoBathForcedDensity T τ₀) := by
    rw [twoBathForcedDensity_def]
    exact Real.contDiff_exp.comp ((contDiff_const.mul p1.contDiff).sub contDiff_const)
  have hf_pos : ∀ x, 0 < twoBathForcedDensity T τ₀ x := fun _ ↦ Real.exp_pos _
  have hwd := twoBathForcedMeasure_eq_withDensity hT τ₀
  have hmf : Measurable (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (twoBathForcedDensity T τ₀ x)) :=
    hf_smooth.continuous.measurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂(gaussianRefMeasure (Fin 2) T),
      ENNReal.ofReal (twoBathForcedDensity T τ₀ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hpoly_int : ∀ {F : (Fin 2 → ℝ) → ℝ}, Continuous F → HasPolynomialGrowth F →
      Integrable F (twoBathForcedMeasure T τ₀) ∧
      Integrable (fun x ↦ F x * twoBathForcedDensity T τ₀ x) (gaussianRefMeasure (Fin 2) T) ∧
      ∫ x, F x ∂(twoBathForcedMeasure T τ₀) =
        ∫ x, F x * twoBathForcedDensity T τ₀ x ∂(gaussianRefMeasure (Fin 2) T) := by
    intro F hFc hFp
    have hcomp_int : Integrable (F ∘ e) (gaussianRefMeasure (Fin 2) T) :=
      integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        (hFc.comp (continuous_id.add continuous_const)) (hFp.comp_add_right ![0, τ₀])
    have hint_mu : Integrable F (twoBathForcedMeasure T τ₀) := by
      rw [twoBathForcedMeasure_def]
      exact (integrable_map_measure hFc.aestronglyMeasurable e.measurable.aemeasurable).mpr
        hcomp_int
    have hint_wd : Integrable (fun x ↦ F x * twoBathForcedDensity T τ₀ x)
        (gaussianRefMeasure (Fin 2) T) := by
      have hw := hint_mu; rw [hwd, integrable_withDensity_iff hmf hlt] at hw
      exact hw.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hf_pos x).le])
    have heq_wd : ∫ x, F x ∂(twoBathForcedMeasure T τ₀) =
        ∫ x, F x * twoBathForcedDensity T τ₀ x ∂(gaussianRefMeasure (Fin 2) T) := by
      rw [hwd, integral_withDensity_eq_integral_toReal_smul hmf hlt]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hf_pos x).le, smul_eq_mul, mul_comm]
    exact ⟨hint_mu, hint_wd, heq_wd⟩
  have hmass : ∫ x, twoBathForcedDensity T τ₀ x ∂(gaussianRefMeasure (Fin 2) T) = 1 := by
    obtain ⟨_, _, heq1⟩ := hpoly_int continuous_const
      (isAdmissibleObservable_const (E := Fin 2 → ℝ) 1).hasPolynomialGrowth
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at heq1
    exact heq1.symm
  have hq_eq : (fun y : Fin 2 → ℝ ↦
      twoBathForcedDensity T τ₀ y / gaussianRefRatio (Fin 2) T T y) =
      twoBathForcedDensity T τ₀ := by
    ext y; rw [gaussianRefRatio_apply, div_self (gaussianRefDensity_pos hT y).ne', div_one]
  refine ⟨hprob, hf_smooth, hf_pos, hmass, hwd, hpoly_int, ?_, fun k ↦ k.elim, ?_,
    fun hF ↦ integral_generatorAt_twoBathForcedMeasure_eq_zero T τ₀ hF⟩
  · simp only [twoBathLangevin_iPlus, twoBathLangevin_TPlus, coordPartial_one_twoBathForcedDensity]
    have h2 : (fun x ↦ (τ₀ / (T : ℝ) * twoBathForcedDensity T τ₀ x) ^ 2 /
        twoBathForcedDensity T τ₀ x) =
        fun x ↦ (τ₀ / (T : ℝ)) ^ 2 * twoBathForcedDensity T τ₀ x := by
      ext x; have := (hf_pos x).ne'; field_simp
    rw [h2]
    exact (hpoly_int continuous_const (hasPolynomialGrowth_const _)).2.1
  · simp only [twoBathLangevin_iMinus, twoBathLangevin_TMinus, twoBathLangevin_TPlus, hq_eq,
      coordPartial_zero_twoBathForcedDensity, sq, mul_zero, zero_div]
    exact integrable_zero _ _ _

/-- Relative-entropy integrability $f_{\tau_0} \log f_{\tau_0} \in L^1(\nu_T)$ of the shifted
Gaussian density `twoBathForcedDensity T τ₀`. -/
theorem integrable_mul_log_twoBathForcedDensity (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    Integrable (fun x ↦ twoBathForcedDensity T τ₀ x * Real.log (twoBathForcedDensity T τ₀ x))
      (gaussianRefMeasure (Fin 2) T) := by
  have hss := (isStationaryLangevinNESS_iff _ _ _).mp (isStationaryLangevinNESS_twoBath_forced T τ₀)
  have hlog : (fun x : Fin 2 → ℝ ↦ twoBathForcedDensity T τ₀ x *
      Real.log (twoBathForcedDensity T τ₀ x)) =
      fun x ↦ ((τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ))) * twoBathForcedDensity T τ₀ x := by
    ext x; simp only [twoBathForcedDensity_apply, Real.log_exp]; ring
  rw [hlog]
  have hF : IsAdmissibleObservable
      (fun x : Fin 2 → ℝ ↦ (τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ))) := by
    have hsub : (fun x : Fin 2 → ℝ ↦ (τ₀ / (T : ℝ)) * x 1 - τ₀ ^ 2 / (2 * (T : ℝ))) =
        fun x ↦ (τ₀ / (T : ℝ)) * x 1 + (-(τ₀ ^ 2 / (2 * (T : ℝ)))) := by ext x; ring
    rw [hsub]
    exact ((isAdmissibleObservable_eval (1 : Fin 2)).const_mul _).add
      (isAdmissibleObservable_const _)
  exact (hss.2.2.2.2.2.1 hF.contDiff.continuous hF.hasPolynomialGrowth).2.1

/-- Exact entropy production $\mathcal{E}_{\mathrm{diss}}(f_{\tau_0}) = 2 \tau_0^2 / T$ of the
forced shifted-Gaussian NESS density `twoBathForcedDensity T τ₀`. -/
theorem totalDissipation_twoBathForcedDensity (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).totalDissipation
      (twoBathForcedDensity T τ₀) = 2 * τ₀ ^ 2 / (T : ℝ) := by
  have hT : T ≠ 0 := NeZero.ne T
  have hT0 : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT
  have hss := (isStationaryLangevinNESS_iff _ _ _).mp
    (isStationaryLangevinNESS_twoBath_forced T τ₀)
  have hf_pos : ∀ x, 0 < twoBathForcedDensity T τ₀ x := hss.2.2.1
  have hmass : ∫ x, twoBathForcedDensity T τ₀ x ∂(gaussianRefMeasure (Fin 2) T) = 1 :=
    hss.2.2.2.1
  have hq_eq : (fun y : Fin 2 → ℝ ↦
      twoBathForcedDensity T τ₀ y / gaussianRefRatio (Fin 2) T T y) =
      twoBathForcedDensity T τ₀ := by
    ext y; rw [gaussianRefRatio_apply, div_self (gaussianRefDensity_pos hT y).ne', div_one]
  have hfish1 : coordFisherInfo 1 (gaussianRefMeasure (Fin 2) T) (twoBathForcedDensity T τ₀) =
      (τ₀ / (T : ℝ)) ^ 2 := by
    rw [coordFisherInfo_apply]
    have hpt : (fun x ↦ (coordPartial 1 (twoBathForcedDensity T τ₀) x) ^ 2 /
        twoBathForcedDensity T τ₀ x) =
        fun x ↦ (τ₀ / (T : ℝ)) ^ 2 * twoBathForcedDensity T τ₀ x := by
      ext x; rw [coordPartial_one_twoBathForcedDensity]; have := (hf_pos x).ne'; field_simp
    rw [hpt, integral_const_mul, hmass, mul_one]
  have hfish0 : tiltedCoordFisherInfo 0 T T (twoBathForcedDensity T τ₀) = 0 := by
    rw [tiltedCoordFisherInfo_apply, hq_eq, coordFisherInfo_apply]
    simp [coordPartial_zero_twoBathForcedDensity]
  rw [BoundaryLangevinDiffusion.totalDissipation_apply]
  simp only [twoBathLangevin_γ, twoBathLangevin_γTilde, twoBathLangevin_TMinus,
    twoBathLangevin_TPlus, twoBathLangevin_iMinus, twoBathLangevin_iPlus,
    zero_mul, zero_add, mul_zero, add_zero, hfish0, hfish1]
  field_simp [hT0]

/-- Stationary entropy-production balance for the forced shifted-Gaussian NESS density
`twoBathForcedDensity T τ₀`. -/
theorem totalDissipation_twoBathForcedDensity_eq_balance (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    let B := twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const
    B.totalDissipation (twoBathForcedDensity T τ₀) =
      2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(twoBathForcedMeasure T τ₀)) +
        B.γTilde * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
          ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(twoBathForcedMeasure T τ₀)) := by
  intro B
  have hexp1 := integral_eval_one_twoBathForcedMeasure T τ₀
  dsimp only [B]
  rw [totalDissipation_twoBathForcedDensity]
  simp only [twoBathLangevin_τExt, twoBathLangevin_TPlus, twoBathLangevin_TMinus,
    twoBathLangevin_iPlus, sub_self, mul_zero, zero_mul, add_zero, hexp1]
  ring

/-- Strict positivity $0 < \mathcal{E}_{\mathrm{diss}}(f_{\tau_0})$ of entropy production under
nonzero boundary forcing $\tau_0 \ne 0$. -/
theorem totalDissipation_twoBathForcedDensity_pos (T : ℝ≥0) [NeZero T] {τ₀ : ℝ} (hτ₀ : τ₀ ≠ 0) :
    0 < (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).totalDissipation
      (twoBathForcedDensity T τ₀) := by
  rw [totalDissipation_twoBathForcedDensity]
  exact div_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hτ₀))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne T)))

/-- Negative non-tautology witness: the zero measure fails `IsGeneratorStationaryMeasure`. -/
theorem not_isGeneratorStationaryMeasure_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) :
    ¬ IsGeneratorStationaryMeasure B (0 : Measure (ι → ℝ)) := by
  rw [isGeneratorStationaryMeasure_iff]; rintro ⟨hprob, _⟩; exact hprob.ne_zero _ rfl

/-- Probability-measure negative witness: the Dirac mass $\delta_0$ at the origin on
$\iota \to \mathbb{R}$ fails `IsGeneratorStationaryMeasure` for every
`B : BoundaryLangevinDiffusion ι κ`. -/
theorem not_isGeneratorStationaryMeasure_dirac_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) :
    ¬ IsGeneratorStationaryMeasure B (Measure.dirac 0) := by
  intro hν
  have hQ := isAdmissibleObservable_halfSumSq (ι := ι)
  have h0 := (((isGeneratorStationaryMeasure_iff B _).mp hν).2 hQ).2
  rw [integral_dirac' _ 0
    (B.continuous_generatorAt 0 hQ.contDiff).measurable.stronglyMeasurable] at h0
  have hfdQ : ∀ (x v : ι → ℝ), fderiv ℝ halfSumSq x v = ∑ i : ι, x i * v i := fun x v ↦ by
    let pr : ι → (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((pr i).hasFDerivAt (x := x)).fun_mul ((pr i).hasFDerivAt (x := x))
    have heqQ : halfSumSq = fun y : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ i : ι, pr i y * pr i y := by
      ext y; simp [halfSumSq_apply, pr, sq]
    have hd : HasFDerivAt halfSumSq
        ((1 / 2 : ℝ) • ∑ i : ι, (pr i x • pr i + pr i x • pr i)) x := by
      rw [heqQ]; exact hsum.const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp only [smul_apply, sum_apply, add_apply, pr,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdQ : Differentiable ℝ halfSumSq := hQ.contDiff.differentiable (by simp)
  have hdr0 : vecFieldAct (B.driftAt 0) halfSumSq 0 = 0 := by
    rw [vecFieldAct_eq_fderiv _ (hdQ 0), hfdQ]; simp
  have hXk0 : ∀ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) halfSumSq) 0 = 0 := fun k ↦ by
    have h1 : vecFieldAct (B.X k) halfSumSq = 0 := funext fun x ↦ by
      rw [vecFieldAct_eq_fderiv _ (hdQ x), hfdQ, B.sum_mul_X_eq_zero k x]; rfl
    rw [h1, vecFieldAct_zero]
  have hcp1 : ∀ i : ι, coordPartial i halfSumSq = fun x ↦ x i := fun i ↦ funext fun x ↦ by
    rw [coordPartial_apply, (hdQ x).lineDeriv_eq_fderiv, hfdQ]; simp [Pi.single_apply]
  have hou : ∀ (i : ι) (T : ℝ), coordOrnsteinUhlenbeck i T halfSumSq 0 = T := fun i T ↦ by
    rw [coordOrnsteinUhlenbeck_apply, hcp1 i]; simp
  rw [BoundaryLangevinDiffusion.generatorAt_apply,
    BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdr0, hou, hou] at h0
  simp_rw [hXk0] at h0
  simp only [Finset.sum_const_zero, mul_zero, add_zero, zero_add] at h0
  have hTp : 0 < (B.TPlus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
  have hTm : 0 < (B.TMinus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)
  have hpos : 0 < B.scale * (B.γTilde / 2 * ((B.TMinus : ℝ) + (B.TPlus : ℝ))) :=
    mul_pos B.scale_pos (mul_pos (half_pos B.γTilde_pos) (add_pos hTm hTp))
  linarith

/-- Negative non-tautology witness: the zero density fails `IsStationaryLangevinNESS`. -/
theorem not_isStationaryLangevinNESS_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (μ : Measure (ι → ℝ)) :
    ¬ IsStationaryLangevinNESS B μ (fun _ ↦ 0) := by
  rw [isStationaryLangevinNESS_iff]; intro hss; exact lt_irrefl 0 (hss.2.2.1 0)

end EquilibriumAndForcedRealizations

end ProbabilityTheory
