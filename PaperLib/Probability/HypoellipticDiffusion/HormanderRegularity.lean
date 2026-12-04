module

import PaperLib.Probability.HypoellipticDiffusion.HormanderProof
public import PaperLib.Probability.HypoellipticDiffusion.StationaryLangevin

/-!
# Hörmander Regularity for Infinitesimally Invariant Probability Measures

This module proves Hörmander's regularity theorem asserting that every
infinitesimally invariant probability measure of a smooth finite-dimensional Stratonovich diffusion
satisfying Hörmander's parabolic bracket-generating condition admits a smooth ($C^\infty$)
nonnegative unit-integral Lebesgue density, together with its standard measure-theoretic and
boundary-driven Langevin corollaries, (under standard Lean axioms) base-case witnesses, and sharp
pure-counterexamples under standard Lean axioms refuting the conclusion when either
hypoellipticity or infinitesimal invariance is
dropped.

## Main declarations

- `ProbabilityTheory.integral_gaussianRefDensity`,
  `ProbabilityTheory.exists_smooth_density_of_isEmpty`,
  `ProbabilityTheory.exists_smooth_density_twoBath_equilibrium`,
  `ProbabilityTheory.exists_smooth_density_threeSiteHarmonic_equilibrium`,
  `ProbabilityTheory.exists_smooth_density_twoBath_forced`: proved under standard Lean axioms,
  base-case witnesses for
  Hörmander smooth-density regularity (zero-dimensional spaces, elliptic two-bath equilibrium,
  step-$1$ non-elliptic three-site harmonic equilibrium, and forced shifted-Gaussian NESS).
- `ProbabilityTheory.isInfinitesimallyInvariantProbMeasure_zero_dirac`,
  `ProbabilityTheory.not_exists_density_dirac`,
  `ProbabilityTheory.exists_smooth_nonHormander_infinitesimallyInvariant_no_density`,
  `ProbabilityTheory.decoupledSingularMeasure`,
  `ProbabilityTheory.isGeneratorStationaryMeasure_decoupledThreeSite_singular`,
  `ProbabilityTheory.not_exists_density_decoupledSingularMeasure`,
  `ProbabilityTheory.exists_nonHypoelliptic_langevin_stationary_no_density`,
  `ProbabilityTheory.exists_hormander_probMeasure_not_invariant_no_density`: proved in Lean with
  standard axioms, hypothesis-sharpness counterexamples refuting Lebesgue-density existence when
  either
  `IsHormanderDiffusion` (both zero diffusion and nonzero decoupled boundary-driven Langevin
  diffusion) or `IsInfinitesimallyInvariantProbMeasure` is dropped.
- `ProbabilityTheory.hormander_exists_smooth_density`: Hörmander's regularity theorem (1967)
  giving a smooth nonnegative unit-integral Lebesgue density for any infinitesimally invariant
  probability measure of a finite-dimensional Hörmander diffusion.
- `ProbabilityTheory.absolutelyContinuous_volume_of_isInfinitesimallyInvariantProbMeasure`,
  `ProbabilityTheory.measure_eq_zero_of_volume_eq_zero_of_isInfinitesimallyInvariantProbMeasure`,
  `ProbabilityTheory.nullSingletonClass_of_isInfinitesimallyInvariantProbMeasure`,
  `ProbabilityTheory.ne_dirac_of_isInfinitesimallyInvariantProbMeasure`,
  `ProbabilityTheory.not_isInfinitesimallyInvariantProbMeasure_dirac`,
  `ProbabilityTheory.exists_smooth_gaussianDensity_of_isInfinitesimallyInvariantProbMeasure`,
  `BoundaryLangevinDiffusion.exists_smooth_density_of_isGeneratorStationaryMeasure`,
  `BoundaryLangevinDiffusion.exists_smooth_gaussianDensity_of_isGeneratorStationaryMeasure`,
  `ProbabilityTheory.exists_smooth_density_of_isInfinitesimallyInvariantProbMeasure_kolmogorov`:
  standard consequences under standard Lean axioms of Hörmander's regularity theorem.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

universe u v

namespace ProbabilityTheory

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

section StandardAxiomsBaseCasesAndSharpness

private lemma integral_eq_one_of_eq_withDensity {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] {ρ : α → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ ν) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    ∫ x, ρ x ∂ν = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (ρ x) ∂ν = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ_nn) hρ_meas, hlint, ENNReal.toReal_one]

private lemma volume_singleton_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (x₀ : ι → ℝ) :
    (volume : Measure (ι → ℝ)) {x₀} = 0 := by
  have hsing : ({x₀} : Set (ι → ℝ)) = Set.univ.pi fun i ↦ ({x₀ i} : Set ℝ) := by
    ext x
    simp [funext_iff]
  rw [hsing]
  change Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) (Set.univ.pi fun i ↦ ({x₀ i} : Set ℝ)) = 0
  rw [Measure.pi_pi]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)

/-- The homogeneous Gaussian product density `ProbabilityTheory.gaussianRefDensity` integrates to
$1$ against Lebesgue measure on $\iota \to \mathbb{R}$ whenever $T \ne 0$. -/
theorem integral_gaussianRefDensity {ι : Type*} [Fintype ι] {T : ℝ≥0} (hT : T ≠ 0) :
    ∫ x, gaussianRefDensity ι T x = 1 :=
  integral_eq_one_of_eq_withDensity (contDiff_gaussianRefDensity T).continuous.aestronglyMeasurable
    (gaussianRefDensity_nonneg T) (gaussianRefMeasure_eq_withDensity hT)

/-- Base case (under standard Lean axioms) in dimension $0$: when `ι` is empty, every probability
measure on
$\iota \to \mathbb{R}$ coincides with Lebesgue measure and hence admits the constant smooth
unit-integral density $\rho \equiv 1$. -/
theorem exists_smooth_density_of_isEmpty {ι : Type u} [Fintype ι] [IsEmpty ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] :
    ∃ ρ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hvol_univ : (volume : Measure (ι → ℝ)) Set.univ = 1 := by
    have huniv : (Set.univ : Set (ι → ℝ)) = Set.univ.pi fun _ : ι ↦ (Set.univ : Set ℝ) := by
      ext x; simp
    change Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [huniv, Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ ↦ isEmptyElim i
  have hμ_eq : μ = volume := by
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ, hvol_univ]
  refine ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ zero_le_one, ?_, ?_⟩
  · rw [integral_const, Measure.real, hvol_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  · simp [hμ_eq]

/-- Under standard Lean axioms, elliptic base case: at equal bath temperatures $T_- = T_+ = T > 0$
and vanishing
initial forcing $\tau_{\mathrm{ext}}(0) = 0$, `twoBathLangevin` is a Hörmander diffusion whose
invariant equilibrium measure `gaussianRefMeasure (Fin 2) T` admits an explicit smooth
unit-integral Lebesgue density. -/
theorem exists_smooth_density_twoBath_equilibrium (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsHormanderDiffusion ((twoBathLangevin T T τExt hτ).stratonovichDriftAt 0)
      (twoBathLangevin T T τExt hτ).stratonovichDiffusion ∧
    IsInfinitesimallyInvariantProbMeasure ((twoBathLangevin T T τExt hτ).stratonovichDriftAt 0)
      (twoBathLangevin T T τExt hτ).stratonovichDiffusion (gaussianRefMeasure (Fin 2) T) ∧
    ∃ ρ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      gaussianRefMeasure (Fin 2) T = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  ⟨inferInstance, isInfinitesimallyInvariantProbMeasure_twoBath_gaussian T τExt hτ hτ0,
    gaussianRefDensity (Fin 2) T, contDiff_gaussianRefDensity T, gaussianRefDensity_nonneg T,
    integral_gaussianRefDensity (NeZero.ne T), gaussianRefMeasure_eq_withDensity (NeZero.ne T)⟩

/-- Under standard Lean axioms, step-$1$ non-elliptic hypoelliptic base case: at equal bath
temperatures
$T_- = T_+ = T > 0$ and $\tau_{\mathrm{ext}}(0) = 0$, `threeSiteHarmonicLangevin` satisfies
Hörmander's condition and its invariant equilibrium measure `gaussianRefMeasure (Fin 3) T` admits
an explicit smooth unit-integral Lebesgue density. -/
theorem exists_smooth_density_threeSiteHarmonic_equilibrium (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsHormanderDiffusion ((threeSiteHarmonicLangevin T T τExt hτ).stratonovichDriftAt 0)
      (threeSiteHarmonicLangevin T T τExt hτ).stratonovichDiffusion ∧
    IsInfinitesimallyInvariantProbMeasure
      ((threeSiteHarmonicLangevin T T τExt hτ).stratonovichDriftAt 0)
      (threeSiteHarmonicLangevin T T τExt hτ).stratonovichDiffusion
      (gaussianRefMeasure (Fin 3) T) ∧
    ∃ ρ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      gaussianRefMeasure (Fin 3) T = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  ⟨inferInstance, isInfinitesimallyInvariantProbMeasure_threeSiteHarmonic_gaussian T τExt hτ hτ0,
    gaussianRefDensity (Fin 3) T, contDiff_gaussianRefDensity T, gaussianRefDensity_nonneg T,
    integral_gaussianRefDensity (NeZero.ne T), gaussianRefMeasure_eq_withDensity (NeZero.ne T)⟩

/-- Under standard Lean axioms, forced non-equilibrium base case: under constant boundary forcing
$\tau_0 \in
\mathbb{R}$, `twoBathLangevin` is a Hörmander diffusion whose forced stationary measure
`twoBathForcedMeasure T τ₀` admits the smooth unit-integral Lebesgue density
$x \mapsto g_T(x) f_{\tau_0}(x)$. -/
theorem exists_smooth_density_twoBath_forced (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    IsHormanderDiffusion ((twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).stratonovichDriftAt 0)
      (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).stratonovichDiffusion ∧
    IsInfinitesimallyInvariantProbMeasure
      ((twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).stratonovichDriftAt 0)
      (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).stratonovichDiffusion
      (twoBathForcedMeasure T τ₀) ∧
    ∃ ρ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      twoBathForcedMeasure T τ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hss := isStationaryLangevinNESS_twoBath_forced T τ₀
  have hss' := (isStationaryLangevinNESS_iff _ _ _).mp hss
  have hprob : IsProbabilityMeasure (twoBathForcedMeasure T τ₀) := hss'.1
  have hf_smooth : ContDiff ℝ ∞ (twoBathForcedDensity T τ₀) := hss'.2.1
  have hf_pos : ∀ x, 0 < twoBathForcedDensity T τ₀ x := hss'.2.2.1
  have hwd : twoBathForcedMeasure T τ₀ =
      (gaussianRefMeasure (Fin 2) T).withDensity
        (fun x ↦ ENNReal.ofReal (twoBathForcedDensity T τ₀ x)) := hss'.2.2.2.2.1
  let ρ : (Fin 2 → ℝ) → ℝ := fun x ↦ gaussianRefDensity (Fin 2) T x * twoBathForcedDensity T τ₀ x
  have hρ_smooth : ContDiff ℝ ∞ ρ := (contDiff_gaussianRefDensity T).mul hf_smooth
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (gaussianRefDensity_nonneg T x) (hf_pos x).le
  have hμ_eq : twoBathForcedMeasure T τ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    rw [hwd, gaussianRefMeasure_eq_withDensity (NeZero.ne T),
      ← withDensity_mul _ (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal
        hf_smooth.continuous.measurable.ennreal_ofReal]
    congr 1 with x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianRefDensity_nonneg T x)]
  refine ⟨inferInstance, hss.isGeneratorStationaryMeasure.isInfinitesimallyInvariantProbMeasure,
    ρ, hρ_smooth, hρ_nn,
    integral_eq_one_of_eq_withDensity hρ_smooth.continuous.aestronglyMeasurable hρ_nn hμ_eq, hμ_eq⟩

/-- Every Dirac probability measure $\delta_{x_0}$ is infinitesimally invariant for the identically
zero Stratonovich diffusion pair $(0, 0)$. -/
theorem isInfinitesimallyInvariantProbMeasure_zero_dirac {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x₀ : ι → ℝ) :
    IsInfinitesimallyInvariantProbMeasure (0 : (ι → ℝ) → (ι → ℝ))
      (fun _ : κ ↦ (0 : (ι → ℝ) → (ι → ℝ))) (Measure.dirac x₀) := by
  rw [isInfinitesimallyInvariantProbMeasure_iff]
  refine ⟨inferInstance, fun φ _ _ ↦ ?_⟩
  have hzero : stratonovichDiffusionOp (0 : (ι → ℝ) → (ι → ℝ))
      (fun _ : κ ↦ (0 : (ι → ℝ) → (ι → ℝ))) φ = 0 := by
    ext x
    simp [stratonovichDiffusionOp_apply, vecFieldAct_apply, lineDeriv_zero]
  rw [hzero]
  exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

/-- On any positive-dimensional coordinate space $\iota \to \mathbb{R}$ (`Nonempty ι`), no Dirac
measure $\delta_{x_0}$ admits a Lebesgue density. -/
theorem not_exists_density_dirac {ι : Type*} [Fintype ι] [Nonempty ι] (x₀ : ι → ℝ) :
    ¬ ∃ ρ : (ι → ℝ) → ℝ, Measure.dirac x₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  rintro ⟨ρ, hρ⟩
  have h1 : Measure.dirac x₀ ({x₀} : Set (ι → ℝ)) = 1 := by simp
  rw [hρ, withDensity_apply _ (measurableSet_singleton x₀),
    setLIntegral_measure_zero _ _ (volume_singleton_eq_zero x₀)] at h1
  exact zero_ne_one h1

/-- Under standard Lean axioms, hypothesis-sharpness witness (zero-diffusion obstruction):
dropping
`IsHormanderDiffusion` allows smooth Stratonovich vector fields $(V_0, V)$ and an infinitesimally
invariant probability measure $\mu$ on $\mathrm{Fin}\,2 \to \mathbb{R}$ admitting no Lebesgue
density. -/
theorem exists_smooth_nonHormander_infinitesimallyInvariant_no_density :
    ∃ (V₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (μ : Measure (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ ContDiff ℝ ∞ V₀ ∧ (∀ k, ContDiff ℝ ∞ (V k)) ∧
      ¬ IsHormanderDiffusion V₀ V ∧ IsInfinitesimallyInvariantProbMeasure V₀ V μ ∧
      ¬ ∃ ρ : (Fin 2 → ℝ) → ℝ, μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  ⟨0, fun _ ↦ 0, Measure.dirac 0, inferInstance, contDiff_const, fun _ ↦ contDiff_const,
    not_isHormanderDiffusion_zero (Fin 2) (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    isInfinitesimallyInvariantProbMeasure_zero_dirac 0, not_exists_density_dirac 0⟩

/-- Singular product measure $\mathcal{N}(0, T) \otimes \delta_0 \otimes \mathcal{N}(0, T)$ on
$\mathrm{Fin}\,3 \to \mathbb{R}$, stationary for `decoupledThreeSiteLangevin` yet concentrated on
the Lebesgue-null hyperplane $\{x_1 = 0\}$. -/
noncomputable def decoupledSingularMeasure (T : ℝ≥0) : Measure (Fin 3 → ℝ) :=
  Measure.pi ![gaussianReal 0 T, Measure.dirac 0, gaussianReal 0 T]

/-- Definitional equation for `ProbabilityTheory.decoupledSingularMeasure` as a product measure. -/
@[grind =]
lemma decoupledSingularMeasure_def (T : ℝ≥0) :
    decoupledSingularMeasure T =
      Measure.pi ![gaussianReal 0 T, Measure.dirac 0, gaussianReal 0 T] := rfl

/-- `ProbabilityTheory.decoupledSingularMeasure T` is a probability measure on
$\mathrm{Fin}\,3 \to \mathbb{R}$. -/
instance instIsProbabilityMeasureDecoupledSingularMeasure (T : ℝ≥0) :
    IsProbabilityMeasure (decoupledSingularMeasure T) := by
  have : ∀ i : Fin 3, IsProbabilityMeasure
      (![gaussianReal 0 T, Measure.dirac (0 : ℝ), gaussianReal 0 T] i) := fun i ↦ by
    fin_cases i <;> dsimp <;> infer_instance
  rw [decoupledSingularMeasure_def]; infer_instance

private noncomputable def decoupledEmbed : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight ![1, 0, 0] +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight ![0, 0, 1]

private lemma decoupledEmbed_apply (y : Fin 2 → ℝ) : decoupledEmbed y = ![y 0, 0, y 1] := by
  ext i; fin_cases i <;> simp [decoupledEmbed]

private lemma norm_decoupledEmbed_le (y : Fin 2 → ℝ) : ‖decoupledEmbed y‖ ≤ ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro i
  fin_cases i
  · simpa [decoupledEmbed_apply] using norm_le_pi_norm y 0
  · simp [decoupledEmbed_apply]
  · simpa [decoupledEmbed_apply] using norm_le_pi_norm y 1

private lemma decoupledSingularMeasure_eq_map (T : ℝ≥0) :
    decoupledSingularMeasure T = (gaussianRefMeasure (Fin 2) T).map decoupledEmbed := by
  have : ∀ i : Fin 3, SigmaFinite
      (![gaussianReal 0 T, Measure.dirac (0 : ℝ), gaussianReal 0 T] i) := fun i ↦ by
    fin_cases i <;> dsimp <;> infer_instance
  rw [decoupledSingularMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply decoupledEmbed.continuous.measurable (MeasurableSet.univ_pi hs)]
  by_cases h0 : (0 : ℝ) ∈ s 1
  · have hpre : decoupledEmbed ⁻¹' Set.univ.pi s = Set.univ.pi ![s 0, s 2] := by
      ext y
      simp only [mem_preimage, mem_univ_pi, decoupledEmbed_apply, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun h ↦ ⟨h 0, h 2⟩, fun ⟨h0', h2'⟩ i ↦ ?_⟩
      fin_cases i
      · exact h0'
      · exact h0
      · exact h2'
    rw [hpre, gaussianRefMeasure_def, Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_three]
    simp [Measure.dirac_apply' _ (hs 1), Set.indicator_of_mem h0]
  · have hpre : decoupledEmbed ⁻¹' Set.univ.pi s = ∅ := by
      ext y
      simp only [mem_preimage, mem_univ_pi, decoupledEmbed_apply, mem_empty_iff_false, iff_false]
      exact fun h ↦ h0 (h 1)
    rw [hpre, measure_empty, Fin.prod_univ_three]
    simp [Measure.dirac_apply' _ (hs 1), Set.indicator_of_notMem h0]

private lemma isAdmissibleObservable_comp_decoupledEmbed {F : (Fin 3 → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) : IsAdmissibleObservable (F ∘ decoupledEmbed) := by
  rw [isAdmissibleObservable_iff_fderiv] at hF ⊢
  rcases hF with ⟨hcF, hpF, hd1F, hd2F⟩
  have comp_poly : ∀ {G' : Type} [SeminormedAddCommGroup G'] {H : (Fin 3 → ℝ) → G'},
      HasPolynomialGrowth H → HasPolynomialGrowth (fun y ↦ H (decoupledEmbed y)) := by
    intro G' _ H hH
    obtain ⟨C, k, hC, hb⟩ := hH
    refine ⟨C, k, hC, fun y ↦ (hb (decoupledEmbed y)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (norm_decoupledEmbed_le y) k) 1) hC
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  let P : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (Fin 3 → ℝ) ℝ).flip decoupledEmbed
  have hf1 : fderiv ℝ (F ∘ decoupledEmbed) = fun y ↦ P (fderiv ℝ F (decoupledEmbed y)) := by
    ext y v
    have hfd : HasFDerivAt (F ∘ decoupledEmbed)
        ((fderiv ℝ F (decoupledEmbed y)).comp decoupledEmbed) y :=
      (hdF (decoupledEmbed y)).hasFDerivAt.comp y decoupledEmbed.hasFDerivAt
    rw [hfd.fderiv]; rfl
  have hf2 : fderiv ℝ (fderiv ℝ (F ∘ decoupledEmbed)) =
      fun y ↦ (P.comp (fderiv ℝ (fderiv ℝ F) (decoupledEmbed y))).comp decoupledEmbed := by
    ext y v w
    have h1 := (hdfF (decoupledEmbed y)).hasFDerivAt.comp y decoupledEmbed.hasFDerivAt
    have hfd := P.hasFDerivAt.comp y h1
    rw [hf1]
    exact DFunLike.congr_fun (DFunLike.congr_fun hfd.fderiv v) w
  refine ⟨hcF.comp decoupledEmbed.contDiff, comp_poly hpF, ?_, ?_⟩
  · rw [hf1]
    obtain ⟨C, k, hC, hb⟩ := comp_poly hd1F
    refine ⟨‖P‖ * C, k, mul_nonneg (norm_nonneg P) hC, fun y ↦ ?_⟩
    calc ‖P (fderiv ℝ F (decoupledEmbed y))‖
        ≤ ‖P‖ * ‖fderiv ℝ F (decoupledEmbed y)‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (C * (1 + ‖y‖ ^ k)) := mul_le_mul_of_nonneg_left (hb y) (norm_nonneg P)
      _ = ‖P‖ * C * (1 + ‖y‖ ^ k) := (mul_assoc _ _ _).symm
  · rw [hf2]
    obtain ⟨C, k, hC, hb⟩ := comp_poly hd2F
    refine ⟨‖P‖ * ‖decoupledEmbed‖ * C, k, by positivity, fun y ↦ ?_⟩
    calc ‖(P.comp (fderiv ℝ (fderiv ℝ F) (decoupledEmbed y))).comp decoupledEmbed‖
        ≤ ‖P.comp (fderiv ℝ (fderiv ℝ F) (decoupledEmbed y))‖ * ‖decoupledEmbed‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖P‖ * ‖fderiv ℝ (fderiv ℝ F) (decoupledEmbed y)‖) * ‖decoupledEmbed‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖P‖ * ‖decoupledEmbed‖ * ‖fderiv ℝ (fderiv ℝ F) (decoupledEmbed y)‖ := by ring
      _ ≤ ‖P‖ * ‖decoupledEmbed‖ * (C * (1 + ‖y‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (hb y) (by positivity)
      _ = ‖P‖ * ‖decoupledEmbed‖ * C * (1 + ‖y‖ ^ k) := by ring

private lemma coordPartial_comp_decoupledEmbed_zero {F : (Fin 3 → ℝ) → ℝ} (y : Fin 2 → ℝ) :
    coordPartial (0 : Fin 2) (F ∘ decoupledEmbed) y = coordPartial (0 : Fin 3) F (decoupledEmbed y)
      := by
  have heq : (fun t : ℝ ↦ (F ∘ decoupledEmbed) (y + t • Pi.single (0 : Fin 2) 1)) =
      fun t : ℝ ↦ F (decoupledEmbed y + t • Pi.single (0 : Fin 3) 1) := by
    ext t
    dsimp only [Function.comp_apply]
    congr 1; ext i; fin_cases i <;> simp [decoupledEmbed_apply]
  rw [coordPartial_apply, coordPartial_apply, lineDeriv, lineDeriv, heq]

private lemma coordPartial_comp_decoupledEmbed_one {F : (Fin 3 → ℝ) → ℝ} (y : Fin 2 → ℝ) :
    coordPartial (1 : Fin 2) (F ∘ decoupledEmbed) y = coordPartial (2 : Fin 3) F (decoupledEmbed y)
      := by
  have heq : (fun t : ℝ ↦ (F ∘ decoupledEmbed) (y + t • Pi.single (1 : Fin 2) 1)) =
      fun t : ℝ ↦ F (decoupledEmbed y + t • Pi.single (2 : Fin 3) 1) := by
    ext t
    dsimp only [Function.comp_apply]
    congr 1; ext i; fin_cases i <;> simp [decoupledEmbed_apply]
  rw [coordPartial_apply, coordPartial_apply, lineDeriv, lineDeriv, heq]

/-- Under equal bath temperatures $T_- = T_+ = T > 0$ and $\tau_{\mathrm{ext}}(0) = 0$, the
singular product measure `decoupledSingularMeasure T` is generator-stationary for the
non-hypoelliptic diffusion `decoupledThreeSiteLangevin T T τExt hτ`. -/
theorem isGeneratorStationaryMeasure_decoupledThreeSite_singular (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    IsGeneratorStationaryMeasure (decoupledThreeSiteLangevin T T τExt hτ)
      (decoupledSingularMeasure T) := by
  have htwo := (isGeneratorStationaryMeasure_iff _ _).mp
    (isStationaryLangevinNESS_twoBath_equilibrium T τExt hτ hτ0).isGeneratorStationaryMeasure
  rw [isGeneratorStationaryMeasure_iff]
  refine ⟨inferInstance, fun {F} hF ↦ ?_⟩
  let G : (Fin 2 → ℝ) → ℝ := F ∘ decoupledEmbed
  have hG : IsAdmissibleObservable G := isAdmissibleObservable_comp_decoupledEmbed hF
  have hgen_comp : ∀ y : Fin 2 → ℝ,
      (decoupledThreeSiteLangevin T T τExt hτ).generatorAt 0 F (decoupledEmbed y) =
        (twoBathLangevin T T τExt hτ).generatorAt 0 G y := fun y ↦ by
    have hdr3 : (decoupledThreeSiteLangevin T T τExt hτ).driftAt 0 (decoupledEmbed y) = 0 := by
      ext i; simp [BoundaryLangevinDiffusion.driftAt_apply, hτ0]
    have hdr2 : (twoBathLangevin T T τExt hτ).driftAt 0 y = 0 := by
      ext i; simp [BoundaryLangevinDiffusion.driftAt_apply, hτ0]
    have hv3 : vecFieldAct ((decoupledThreeSiteLangevin T T τExt hτ).driftAt 0) F
        (decoupledEmbed y) = 0 := by
      rw [vecFieldAct_apply, hdr3, lineDeriv_zero]
    have hv2 : vecFieldAct ((twoBathLangevin T T τExt hτ).driftAt 0) G y = 0 := by
      rw [vecFieldAct_apply, hdr2, lineDeriv_zero]
    have hcp0 : coordPartial (0 : Fin 2) G = coordPartial (0 : Fin 3) F ∘ decoupledEmbed :=
      funext coordPartial_comp_decoupledEmbed_zero
    have hcp1 : coordPartial (1 : Fin 2) G = coordPartial (2 : Fin 3) F ∘ decoupledEmbed :=
      funext coordPartial_comp_decoupledEmbed_one
    have he0 : decoupledEmbed y 0 = y 0 := by simp [decoupledEmbed_apply]
    have he2 : decoupledEmbed y 2 = y 1 := by simp [decoupledEmbed_apply]
    simp only [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hv3, hv2,
      decoupledThreeSiteLangevin_scale, decoupledThreeSiteLangevin_γ,
      decoupledThreeSiteLangevin_γTilde, decoupledThreeSiteLangevin_TMinus,
      decoupledThreeSiteLangevin_TPlus, decoupledThreeSiteLangevin_iMinus,
      decoupledThreeSiteLangevin_iPlus, twoBathLangevin_scale, twoBathLangevin_γ,
      twoBathLangevin_γTilde, twoBathLangevin_TMinus, twoBathLangevin_TPlus,
      twoBathLangevin_iMinus, twoBathLangevin_iPlus, coordOrnsteinUhlenbeck_apply,
      Fintype.sum_empty, hcp0, hcp1, coordPartial_comp_decoupledEmbed_zero,
      coordPartial_comp_decoupledEmbed_one, Function.comp_apply, he0, he2]
  have hcont := (decoupledThreeSiteLangevin T T τExt hτ).continuous_generatorAt 0 hF.contDiff
  obtain ⟨hintG, hzeroG⟩ := htwo.2 hG
  rw [decoupledSingularMeasure_eq_map T]
  constructor
  · exact (integrable_map_measure hcont.aestronglyMeasurable
      decoupledEmbed.continuous.measurable.aemeasurable).mpr
      (by simpa only [Function.comp_def, hgen_comp] using hintG)
  · rw [integral_map decoupledEmbed.continuous.measurable.aemeasurable
      hcont.aestronglyMeasurable]
    simpa only [hgen_comp] using hzeroG

/-- `ProbabilityTheory.decoupledSingularMeasure T` admits no Lebesgue density on
$\mathrm{Fin}\,3 \to \mathbb{R}$, as it assigns full mass $1$ to the Lebesgue-null hyperplane
$\{x_1 = 0\}$. -/
theorem not_exists_density_decoupledSingularMeasure (T : ℝ≥0) :
    ¬ ∃ ρ : (Fin 3 → ℝ) → ℝ,
      decoupledSingularMeasure T = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  rintro ⟨ρ, hρ⟩
  have : ∀ i : Fin 3, SigmaFinite
      (![gaussianReal 0 T, Measure.dirac (0 : ℝ), gaussianReal 0 T] i) := fun i ↦ by
    fin_cases i <;> dsimp <;> infer_instance
  let S : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.univ, ({0} : Set ℝ), Set.univ]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp
  have hS_one : decoupledSingularMeasure T S = 1 := by
    rw [decoupledSingularMeasure_def, Measure.pi_pi, Fin.prod_univ_three]
    simp
  have hS_vol : (volume : Measure (Fin 3 → ℝ)) S = 0 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) S = 0
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp
  rw [hρ, withDensity_apply _ hS_meas, setLIntegral_measure_zero _ _ hS_vol] at hS_one
  exact zero_ne_one hS_one

/-- Under standard Lean axioms, hypothesis-sharpness witness (nonzero decoupled boundary-driven
Langevin obstruction):
even for a non-degenerate boundary-driven Langevin diffusion, dropping `IsHypoelliptic` allows a
generator-stationary and infinitesimally invariant probability measure with no Lebesgue density. -/
theorem exists_nonHypoelliptic_langevin_stationary_no_density :
    ∃ (B : BoundaryLangevinDiffusion (Fin 3) Empty) (ν : Measure (Fin 3 → ℝ)),
      Nontrivial (Fin 3 → ℝ) ∧ ¬ B.IsHypoelliptic ∧
      IsGeneratorStationaryMeasure B ν ∧
      IsInfinitesimallyInvariantProbMeasure (B.stratonovichDriftAt 0) B.stratonovichDiffusion ν ∧
      ¬ ∃ ρ : (Fin 3 → ℝ) → ℝ, ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hstat := isGeneratorStationaryMeasure_decoupledThreeSite_singular 1 (fun _ ↦ 0)
    contDiff_const rfl
  exact ⟨decoupledThreeSiteLangevin 1 1 (fun _ ↦ 0) contDiff_const, decoupledSingularMeasure 1,
    inferInstance, not_isHypoelliptic_decoupledThreeSiteLangevin 1 1 (fun _ ↦ 0) contDiff_const,
    hstat, hstat.isInfinitesimallyInvariantProbMeasure,
    not_exists_density_decoupledSingularMeasure 1⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness (dropping infinitesimal invariance):
on Kolmogorov's
step-$1$ Hörmander diffusion on $\mathrm{Fin}\,2 \to \mathbb{R}$, the Dirac mass $\delta_0$ is a
probability measure failing `IsInfinitesimallyInvariantProbMeasure` and admitting no Lebesgue
density. -/
theorem exists_hormander_probMeasure_not_invariant_no_density :
    ∃ (V₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (V : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (μ : Measure (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ IsHormanderDiffusion V₀ V ∧ IsProbabilityMeasure μ ∧
      ¬ IsInfinitesimallyInvariantProbMeasure V₀ V μ ∧
      ¬ ∃ ρ : (Fin 2 → ℝ) → ℝ, μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  ⟨kolmogorovDrift, kolmogorovDiffusion (κ := Fin 1), Measure.dirac 0, inferInstance,
    isHormanderDiffusion_kolmogorov, inferInstance,
    not_isInfinitesimallyInvariantProbMeasure_kolmogorov_dirac_zero,
    not_exists_density_dirac 0⟩

end StandardAxiomsBaseCasesAndSharpness

/-! ### Canonical pillar: Hörmander's smooth invariant density regularity theorem -/

section HormanderRegularityPillar

/-- **Hörmander's Smooth Invariant Density Regularity Theorem** (L. Hörmander,
*Hypoelliptic second order differential equations*, Acta Math. 119 (1967), 147–171, Theorem 1.1,
p. 149): if $(V_0, (V_k)_{k \in \kappa})$ is a smooth Stratonovich diffusion pair on
$\iota \to \mathbb{R}$ satisfying Hörmander's parabolic bracket-generating condition
`ProbabilityTheory.IsHormanderDiffusion` and $\mu$ is an infinitesimally invariant probability
measure satisfying $\int (L \varphi)(x) \, d\mu(x) = 0$ for all $\varphi \in C_c^\infty$, then
$L^* \mu = 0$ in the sense of distributions with hypoelliptic formal adjoint $L^*$ and hence $\mu$
admits a smooth ($C^\infty$) nonnegative unit-integral Lebesgue density $\rho$. -/
theorem hormander_exists_smooth_density
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V] {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) :
    ∃ ρ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  hormander_exists_smooth_density_proof hμ

end HormanderRegularityPillar

/-! ### Standard consequences -/

section HormanderRegularityCorollaries

/-- Every infinitesimally invariant probability measure of a finite-dimensional Hörmander
diffusion is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_volume_of_isInfinitesimallyInvariantProbMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V] {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) :
    μ ≪ (volume : Measure (ι → ℝ)) := by
  obtain ⟨ρ, _, _, _, rfl⟩ := hormander_exists_smooth_density hμ
  exact withDensity_absolutelyContinuous volume _

/-- Every infinitesimally invariant probability measure of a finite-dimensional Hörmander
diffusion vanishes on every Lebesgue-null set. -/
theorem measure_eq_zero_of_volume_eq_zero_of_isInfinitesimallyInvariantProbMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V] {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ)
    {s : Set (ι → ℝ)} (hs : (volume : Measure (ι → ℝ)) s = 0) :
    μ s = 0 :=
  absolutelyContinuous_volume_of_isInfinitesimallyInvariantProbMeasure hμ hs

/-- On any positive-dimensional coordinate space (`Nonempty ι`), every infinitesimally invariant
probability measure of a Hörmander diffusion is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_of_isInfinitesimallyInvariantProbMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V] {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) :
    NullSingletonClass μ :=
  ⟨fun x ↦ measure_eq_zero_of_volume_eq_zero_of_isInfinitesimallyInvariantProbMeasure hμ
    (volume_singleton_eq_zero x)⟩

/-- On any positive-dimensional coordinate space (`Nonempty ι`), no infinitesimally invariant
probability measure of a Hörmander diffusion can equal a Dirac mass $\delta_{x_0}$. -/
theorem ne_dirac_of_isInfinitesimallyInvariantProbMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V] {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) (x₀ : ι → ℝ) :
    μ ≠ Measure.dirac x₀ := by
  intro heq
  have h0 := measure_eq_zero_of_volume_eq_zero_of_isInfinitesimallyInvariantProbMeasure hμ
    (volume_singleton_eq_zero x₀)
  rw [heq] at h0
  simp at h0

/-- On any positive-dimensional coordinate space (`Nonempty ι`), no Dirac mass $\delta_{x_0}$ is
infinitesimally invariant for any Hörmander diffusion $(V_0, V)$. -/
theorem not_isInfinitesimallyInvariantProbMeasure_dirac
    {ι : Type u} {κ : Type v} [Fintype ι] [Nonempty ι] [Fintype κ]
    (V₀ : (ι → ℝ) → (ι → ℝ)) (V : κ → (ι → ℝ) → (ι → ℝ))
    [IsHormanderDiffusion V₀ V] (x₀ : ι → ℝ) :
    ¬ IsInfinitesimallyInvariantProbMeasure V₀ V (Measure.dirac x₀) :=
  fun h ↦ ne_dirac_of_isInfinitesimallyInvariantProbMeasure h x₀ rfl

/-- Relative to any non-degenerate homogeneous Gaussian reference measure
`gaussianRefMeasure ι T` ($T \ne 0$), every infinitesimally invariant probability measure of a
Hörmander diffusion admits a smooth nonnegative unit-integral Radon–Nikodym density. -/
theorem exists_smooth_gaussianDensity_of_isInfinitesimallyInvariantProbMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V] {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ)
    {T : ℝ≥0} (hT : T ≠ 0) :
    ∃ f : (ι → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, f x ∂(gaussianRefMeasure ι T) = 1 ∧
      μ = (gaussianRefMeasure ι T).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  obtain ⟨ρ, hρ_smooth, hρ_nn, _, hμ_eq⟩ := hormander_exists_smooth_density hμ
  have hprob : IsProbabilityMeasure μ := hμ.1
  let f : (ι → ℝ) → ℝ := fun x ↦ ρ x / gaussianRefDensity ι T x
  have hf_smooth : ContDiff ℝ ∞ f :=
    hρ_smooth.div (contDiff_gaussianRefDensity T) fun x ↦ (gaussianRefDensity_pos hT x).ne'
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ div_nonneg (hρ_nn x) (gaussianRefDensity_nonneg T x)
  have hμ_gauss : μ = (gaussianRefMeasure ι T).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [gaussianRefMeasure_eq_withDensity hT,
      ← withDensity_mul _ (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal
        hf_smooth.continuous.measurable.ennreal_ofReal, hμ_eq]
    congr 1 with x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianRefDensity_nonneg T x),
      mul_div_cancel₀ _ (gaussianRefDensity_pos hT x).ne']
  exact ⟨f, hf_smooth, hf_nn,
    integral_eq_one_of_eq_withDensity hf_smooth.continuous.aestronglyMeasurable hf_nn hμ_gauss,
    hμ_gauss⟩

/-- Every generator-stationary probability measure of a hypoelliptic boundary-driven Langevin
diffusion admits a smooth nonnegative unit-integral Lebesgue density. -/
theorem BoundaryLangevinDiffusion.exists_smooth_density_of_isGeneratorStationaryMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    {ν : Measure (ι → ℝ)} (hν : IsGeneratorStationaryMeasure B ν) :
    ∃ ρ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  hormander_exists_smooth_density hν.isInfinitesimallyInvariantProbMeasure

/-- Every generator-stationary probability measure of a hypoelliptic boundary-driven Langevin
diffusion admits a smooth nonnegative unit-integral density relative to the right-bath Gaussian
reference measure `gaussianRefMeasure ι B.TPlus`. -/
theorem BoundaryLangevinDiffusion.exists_smooth_gaussianDensity_of_isGeneratorStationaryMeasure
    {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    {ν : Measure (ι → ℝ)} (hν : IsGeneratorStationaryMeasure B ν) :
    ∃ f : (ι → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, f x ∂(gaussianRefMeasure ι B.TPlus) = 1 ∧
      ν = (gaussianRefMeasure ι B.TPlus).withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  exists_smooth_gaussianDensity_of_isInfinitesimallyInvariantProbMeasure
    hν.isInfinitesimallyInvariantProbMeasure B.TPlus_ne_zero

/-- Concrete specialization of Hörmander's smooth-density regularity pillar to Kolmogorov's step-$1$
shear diffusion `(kolmogorovDrift, kolmogorovDiffusion)` on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem exists_smooth_density_of_isInfinitesimallyInvariantProbMeasure_kolmogorov
    {κ : Type v} [Fintype κ] [Nonempty κ] {μ : Measure (Fin 2 → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure kolmogorovDrift
      (kolmogorovDiffusion (κ := κ)) μ) :
    ∃ ρ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  hormander_exists_smooth_density hμ

end HormanderRegularityCorollaries

end ProbabilityTheory
