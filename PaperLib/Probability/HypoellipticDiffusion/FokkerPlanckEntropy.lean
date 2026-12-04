module

public import PaperLib.Probability.HypoellipticDiffusion.StationaryLangevin

/-!
# Fokker–Planck Density Evolutions, Lyapunov H-Theorem, and Space-Time Fisher Bounds

This module formalizes admissible initial densities and smooth non-stationary Fokker–Planck density
evolutions for boundary-driven Langevin–Hamiltonian diffusions relative to homogeneous Gaussian
reference measures. Along any smooth evolution we establish admissibility of the initial slice,
rescaled Dynkin expectation identities, instantaneous Kipnis–Landim quadratic-energy bounds, the
two-time isothermal unforced relative-entropy dissipation balance and Lyapunov H-theorem,
space-time Cauchy–Schwarz Stein–Fisher covariance bounds in terms of Fisher information and total
dissipation, stationary-to-evolution embedding for autonomous non-equilibrium steady states, and
zero-density obstructions.

## Main declarations

- `ProbabilityTheory.IsAdmissibleInitialDensity`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution`: admissible smooth strictly positive initial
  densities and smooth Fokker–Planck density evolutions with finite-horizon relative-entropy
  dissipation balance.
- `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.isAdmissibleInitialDensity_zero`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_sub_eq_scale_mul_integral`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.inv_scale_integral_sub_eq`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_halfSumSq_le`: initial-slice
  admissibility, scaled Dynkin forward identities, and instantaneous quadratic-energy bound.
- `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.relativeEntropy_add_eq_of_eq_temp`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.relativeEntropy_le_of_eq_temp`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_totalDissipation_le_of_eq_temp`:
  two-time isothermal unforced entropy-dissipation balance, Lyapunov monotonicity, and integrated
  dissipation bound.
- `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_abs_le_fisher`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_abs_iPlus_le_totalDissipation`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_abs_iMinus_le_tiltedFisher`,
  `ProbabilityTheory.IsFokkerPlanckLangevinEvolution.integral_abs_iMinus_le_totalDissipation`:
  space-time Stein–Fisher covariance inequalities at general and boundary coordinates.
- `ProbabilityTheory.IsStationaryLangevinNESS.isFokkerPlanckLangevinEvolution_const`,
  `ProbabilityTheory.isFokkerPlanckLangevinEvolution_twoBath_forced`,
  `ProbabilityTheory.isAdmissibleInitialDensity_twoBathForcedDensity`,
  `ProbabilityTheory.isFokkerPlanckLangevinEvolution_twoBath_const`,
  `ProbabilityTheory.isFokkerPlanckLangevinEvolution_threeSiteHarmonic_const`,
  `ProbabilityTheory.isAdmissibleInitialDensity_const_one`,
  `ProbabilityTheory.not_isAdmissibleInitialDensity_zero`,
  `ProbabilityTheory.not_isFokkerPlanckLangevinEvolution_zero`: autonomous stationary-to-evolution
  embedding, unit equilibrium witness, and zero-density obstructions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section AdmissibleInitialDensities

/-- Admissible smooth strictly positive initial density relative to `gaussianRefMeasure ι TPlus`:
$f_0 \in C^\infty(\iota \to \mathbb{R})$, $f_0(x) > 0$ everywhere, $\int f_0 \, d\nu_{T_+} = 1$,
$G f_0 \in L^1(\nu_{T_+})$ for every continuous polynomial-growth observable $G$, and
$f_0 \log f_0 \in L^1(\nu_{T_+})$. -/
def IsAdmissibleInitialDensity {ι : Type*} [Fintype ι] (TPlus : ℝ≥0)
    (f₀ : (ι → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ f₀ ∧ (∀ x, 0 < f₀ x) ∧ ∫ x, f₀ x ∂(gaussianRefMeasure ι TPlus) = 1 ∧
    (∀ {G : (ι → ℝ) → ℝ}, Continuous G → HasPolynomialGrowth G →
      Integrable (fun x ↦ G x * f₀ x) (gaussianRefMeasure ι TPlus)) ∧
    Integrable (fun x ↦ f₀ x * Real.log (f₀ x)) (gaussianRefMeasure ι TPlus)

/-- Definitional characterization of `ProbabilityTheory.IsAdmissibleInitialDensity`. -/
@[simp, grind =]
lemma isAdmissibleInitialDensity_iff {ι : Type*} [Fintype ι] (TPlus : ℝ≥0)
    (f₀ : (ι → ℝ) → ℝ) :
    IsAdmissibleInitialDensity TPlus f₀ ↔
      ContDiff ℝ ∞ f₀ ∧ (∀ x, 0 < f₀ x) ∧ ∫ x, f₀ x ∂(gaussianRefMeasure ι TPlus) = 1 ∧
        (∀ {G : (ι → ℝ) → ℝ}, Continuous G → HasPolynomialGrowth G →
          Integrable (fun x ↦ G x * f₀ x) (gaussianRefMeasure ι TPlus)) ∧
        Integrable (fun x ↦ f₀ x * Real.log (f₀ x)) (gaussianRefMeasure ι TPlus) := Iff.rfl

/-- For every variance $T_+ \in \mathbb{R}_{\ge 0}$, the constant unit density $f_0 \equiv 1$
satisfies `ProbabilityTheory.IsAdmissibleInitialDensity`. -/
theorem isAdmissibleInitialDensity_const_one {ι : Type*} [Fintype ι] (TPlus : ℝ≥0) :
    IsAdmissibleInitialDensity TPlus (fun _ : ι → ℝ ↦ 1) :=
  ⟨contDiff_const, fun _ ↦ zero_lt_one, by simp,
    fun hGc hGp ↦ by simpa only [mul_one] using
      integrable_gaussianRefMeasure_of_hasPolynomialGrowth TPlus hGc hGp,
    by simp⟩

/-- The identically zero function fails `ProbabilityTheory.IsAdmissibleInitialDensity` at every
variance $T_+ \in \mathbb{R}_{\ge 0}$. -/
theorem not_isAdmissibleInitialDensity_zero {ι : Type*} [Fintype ι] (TPlus : ℝ≥0) :
    ¬ IsAdmissibleInitialDensity TPlus (0 : (ι → ℝ) → ℝ) := fun h ↦
  lt_irrefl 0 (h.2.1 0)

end AdmissibleInitialDensities

section FokkerPlanckEvolution

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Smooth non-stationary Fokker–Planck density evolution $(\mu_t, f_t)_{t \ge 0}$ for
`B : BoundaryLangevinDiffusion ι κ` relative to `gaussianRefMeasure ι B.TPlus`, bundling smooth
strictly positive probability densities with finite relative entropy, polynomial-growth expectation
transfer and finite-horizon integrability, coordinate / bulk / tilted Fisher-information
integrability, integrated Kolmogorov forward / Dynkin evolution on admissible observables, and the
exact finite-horizon relative-entropy dissipation balance. -/
def IsFokkerPlanckLangevinEvolution (B : BoundaryLangevinDiffusion ι κ)
    (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ) : Prop :=
  (∀ t ≥ 0, IsProbabilityMeasure (μ t) ∧ ContDiff ℝ ∞ (f t) ∧ (∀ x, 0 < f t x) ∧
    ∫ x, f t x ∂(gaussianRefMeasure ι B.TPlus) = 1 ∧
    Integrable (fun x ↦ f t x * Real.log (f t x)) (gaussianRefMeasure ι B.TPlus) ∧
    μ t = (gaussianRefMeasure ι B.TPlus).withDensity (fun x ↦ ENNReal.ofReal (f t x))) ∧
  (∀ {G : (ι → ℝ) → ℝ}, Continuous G → HasPolynomialGrowth G →
    (∀ t ≥ 0, Integrable G (μ t) ∧
      Integrable (fun x ↦ G x * f t x) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ x, G x ∂(μ t) = ∫ x, G x * f t x ∂(gaussianRefMeasure ι B.TPlus)) ∧
    (∀ t ≥ 0, IntegrableOn (fun s ↦ ∫ x, G x ∂(μ s)) (Icc 0 t) volume)) ∧
  ((∀ s ≥ 0, Integrable (fun x ↦ (coordPartial B.iPlus (f s) x) ^ 2 / f s x)
      (gaussianRefMeasure ι B.TPlus)) ∧
    (∀ t ≥ 0, IntegrableOn (fun s ↦ coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (f s))
      (Icc 0 t) volume)) ∧
  (∀ (k : κ) (s : ℝ), 0 ≤ s → Integrable (fun x ↦ (vecFieldAct (B.X k) (f s) x) ^ 2 / f s x)
    (gaussianRefMeasure ι B.TPlus)) ∧
  ((∀ s ≥ 0, Integrable (fun x ↦
      (coordPartial B.iMinus (fun y ↦ f s y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        (f s x / gaussianRefRatio ι B.TMinus B.TPlus x))
      (gaussianRefMeasure ι B.TMinus)) ∧
    (∀ t ≥ 0, IntegrableOn (fun s ↦ tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (f s))
      (Icc 0 t) volume)) ∧
  (∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F → ∀ t ≥ 0,
    IntegrableOn (fun s ↦ ∫ x, B.unscaledGeneratorAt s F x ∂(μ s)) (Icc 0 t) volume ∧
    ∫ x, F x ∂(μ t) - ∫ x, F x ∂(μ 0) =
      ∫ s in Icc 0 t, (∫ x, B.generatorAt s F x ∂(μ s))) ∧
  (∀ t ≥ 0, IntegrableOn (fun s ↦ B.totalDissipation (f s)) (Icc 0 t) volume ∧
    IntegrableOn (fun s ↦ (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(μ s)))
      (Icc 0 t) volume ∧
    IntegrableOn (fun s ↦ ∫ x, (x B.iMinus) ^ 2 ∂(μ s)) (Icc 0 t) volume ∧
    relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) +
      (B.scale / 2) * ∫ s in Icc 0 t, B.totalDissipation (f s) =
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (f 0) +
        B.scale * ∫ s in Icc 0 t,
          ((B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(μ s)) +
            (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
              ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(μ s))))

/-- Definitional characterization of `ProbabilityTheory.IsFokkerPlanckLangevinEvolution`. -/
@[simp, grind =]
lemma isFokkerPlanckLangevinEvolution_iff (B : BoundaryLangevinDiffusion ι κ)
    (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ) :
    IsFokkerPlanckLangevinEvolution B μ f ↔
      (∀ t ≥ 0, IsProbabilityMeasure (μ t) ∧ ContDiff ℝ ∞ (f t) ∧ (∀ x, 0 < f t x) ∧
        ∫ x, f t x ∂(gaussianRefMeasure ι B.TPlus) = 1 ∧
        Integrable (fun x ↦ f t x * Real.log (f t x)) (gaussianRefMeasure ι B.TPlus) ∧
        μ t = (gaussianRefMeasure ι B.TPlus).withDensity (fun x ↦ ENNReal.ofReal (f t x))) ∧
      (∀ {G : (ι → ℝ) → ℝ}, Continuous G → HasPolynomialGrowth G →
        (∀ t ≥ 0, Integrable G (μ t) ∧
          Integrable (fun x ↦ G x * f t x) (gaussianRefMeasure ι B.TPlus) ∧
          ∫ x, G x ∂(μ t) = ∫ x, G x * f t x ∂(gaussianRefMeasure ι B.TPlus)) ∧
        (∀ t ≥ 0, IntegrableOn (fun s ↦ ∫ x, G x ∂(μ s)) (Icc 0 t) volume)) ∧
      ((∀ s ≥ 0, Integrable (fun x ↦ (coordPartial B.iPlus (f s) x) ^ 2 / f s x)
          (gaussianRefMeasure ι B.TPlus)) ∧
        (∀ t ≥ 0, IntegrableOn
          (fun s ↦ coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (f s))
          (Icc 0 t) volume)) ∧
      (∀ (k : κ) (s : ℝ), 0 ≤ s →
        Integrable (fun x ↦ (vecFieldAct (B.X k) (f s) x) ^ 2 / f s x)
          (gaussianRefMeasure ι B.TPlus)) ∧
      ((∀ s ≥ 0, Integrable (fun x ↦
          (coordPartial B.iMinus (fun y ↦ f s y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
            (f s x / gaussianRefRatio ι B.TMinus B.TPlus x))
          (gaussianRefMeasure ι B.TMinus)) ∧
        (∀ t ≥ 0, IntegrableOn (fun s ↦ tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (f s))
          (Icc 0 t) volume)) ∧
      (∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F → ∀ t ≥ 0,
        IntegrableOn (fun s ↦ ∫ x, B.unscaledGeneratorAt s F x ∂(μ s)) (Icc 0 t) volume ∧
        ∫ x, F x ∂(μ t) - ∫ x, F x ∂(μ 0) =
          ∫ s in Icc 0 t, (∫ x, B.generatorAt s F x ∂(μ s))) ∧
      (∀ t ≥ 0, IntegrableOn (fun s ↦ B.totalDissipation (f s)) (Icc 0 t) volume ∧
        IntegrableOn (fun s ↦ (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(μ s)))
          (Icc 0 t) volume ∧
        IntegrableOn (fun s ↦ ∫ x, (x B.iMinus) ^ 2 ∂(μ s)) (Icc 0 t) volume ∧
        relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) +
          (B.scale / 2) * ∫ s in Icc 0 t, B.totalDissipation (f s) =
          relativeEntropy (gaussianRefMeasure ι B.TPlus) (f 0) +
            B.scale * ∫ s in Icc 0 t,
              ((B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(μ s)) +
                (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
                  ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(μ s)))) := Iff.rfl

/-- Along any `IsFokkerPlanckLangevinEvolution`, the initial density $f_0 = f(0)$ satisfies
`IsAdmissibleInitialDensity B.TPlus`. -/
theorem IsFokkerPlanckLangevinEvolution.isAdmissibleInitialDensity_zero
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f) :
    IsAdmissibleInitialDensity B.TPlus (f 0) := by
  obtain ⟨_, hf0_smooth, hf0_pos, hf0_mass, hf0_log, _⟩ := hevol.1 0 le_rfl
  exact ⟨hf0_smooth, hf0_pos, hf0_mass,
    fun hGc hGp ↦ ((hevol.2.1 hGc hGp).1 0 le_rfl).2.1, hf0_log⟩

/-- Factored Dynkin expectation identity
$\int F \, d\mu_t - \int F \, d\mu_0 = \alpha_{\mathrm{scale}} \int_0^t \int L_0^{(s)} F \, d\mu_s
\, ds$ for every admissible observable $F$ and $t \ge 0$. -/
theorem IsFokkerPlanckLangevinEvolution.integral_sub_eq_scale_mul_integral
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, F x ∂(μ t) - ∫ x, F x ∂(μ 0) =
      B.scale * ∫ s in Icc 0 t, (∫ x, B.unscaledGeneratorAt s F x ∂(μ s)) := by
  rw [(hevol.2.2.2.2.2.1 hF t ht).2]
  simp_rw [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul]

/-- Divided Dynkin expectation identity
$\alpha_{\mathrm{scale}}^{-1} (\int F \, d\mu_t - \int F \, d\mu_0) = \int_0^t \int L_0^{(s)} F \,
d\mu_s \, ds$ for every admissible observable $F$ and $t \ge 0$. -/
theorem IsFokkerPlanckLangevinEvolution.inv_scale_integral_sub_eq
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {t : ℝ} (ht : 0 ≤ t) :
    B.scale⁻¹ * (∫ x, F x ∂(μ t) - ∫ x, F x ∂(μ 0)) =
      ∫ s in Icc 0 t, (∫ x, B.unscaledGeneratorAt s F x ∂(μ s)) := by
  rw [hevol.integral_sub_eq_scale_mul_integral hF ht, inv_mul_cancel_left₀ B.scale_pos.ne']

/-- Instantaneous Kipnis–Landim quadratic-energy bound along a smooth Fokker–Planck evolution: for
every $t \ge 0$, $\int \mathcal{Q}(x) \, d\mu_t(x) \le T_+ |\iota| \log 2 + 2 T_+
H_{\nu_{T_+}}(f_t)$. -/
theorem IsFokkerPlanckLangevinEvolution.integral_halfSumSq_le
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, halfSumSq x ∂(μ t) ≤
      (B.TPlus : ℝ) * (Fintype.card ι : ℝ) * Real.log 2 +
        2 * (B.TPlus : ℝ) * relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) := by
  obtain ⟨_, _, hft_pos, hft_mass, hft_log, _⟩ := hevol.1 t ht
  have hQ := isAdmissibleObservable_halfSumSq (ι := ι)
  obtain ⟨_, hQf_int, hQf_eq⟩ := (hevol.2.1 hQ.contDiff.continuous hQ.hasPolynomialGrowth).1 t ht
  rw [hQf_eq]
  exact integral_halfSumSq_mul_le_of_relativeEntropy B.TPlus_ne_zero
    (ae_of_all _ fun x ↦ (hft_pos x).le) hft_mass hQf_int hft_log

/-- Isothermal unforced relative-entropy dissipation balance from $0$ to $t \ge 0$: when
$T_- = T_+$ and $\tau_{\mathrm{ext}}(u) = 0$ for all $u \ge 0$,
$H_{\nu_{T_+}}(f_t) + \frac{\alpha_{\mathrm{scale}}}{2} \int_0^t \mathcal{E}_{\mathrm{diss}}(f_u)
\, du = H_{\nu_{T_+}}(f_0)$. -/
theorem IsFokkerPlanckLangevinEvolution.relativeEntropy_add_eq_of_eq_temp_zero
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    (hT : B.TMinus = B.TPlus) (hτ : ∀ u ≥ 0, B.τExt u = 0) {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) +
      (B.scale / 2) * ∫ u in Icc 0 t, B.totalDissipation (f u) =
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (f 0) := by
  have hent := (hevol.2.2.2.2.2.2 t ht).2.2.2
  have h0 : ∫ u in Icc 0 t,
      ((B.τExt u / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(μ u)) +
        (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
          ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(μ u))) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ))
      fun u hu ↦ by simp [hτ u hu.1, hT], integral_zero]
  rwa [h0, mul_zero, add_zero] at hent

/-- Two-time isothermal unforced relative-entropy dissipation balance: when $T_- = T_+$ and
$\tau_{\mathrm{ext}}(u) = 0$ for all $u \ge 0$, for every $0 \le s \le t$,
$H_{\nu_{T_+}}(f_t) + \frac{\alpha_{\mathrm{scale}}}{2} \int_s^t \mathcal{E}_{\mathrm{diss}}(f_u)
\, du = H_{\nu_{T_+}}(f_s)$. -/
theorem IsFokkerPlanckLangevinEvolution.relativeEntropy_add_eq_of_eq_temp
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    (hT : B.TMinus = B.TPlus) (hτ : ∀ u ≥ 0, B.τExt u = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) +
      (B.scale / 2) * ∫ u in Icc s t, B.totalDissipation (f u) =
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (f s) := by
  have ht : 0 ≤ t := hs.trans hst
  have hbt := hevol.relativeEntropy_add_eq_of_eq_temp_zero hT hτ ht
  have hbs := hevol.relativeEntropy_add_eq_of_eq_temp_zero hT hτ hs
  have hint := (hevol.2.2.2.2.2.2 t ht).1
  have hdisj : Disjoint (Icc 0 s) (Ioc s t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  rw [← Icc_union_Ioc_eq_Icc hs hst,
    setIntegral_union hdisj measurableSet_Ioc (hint.mono_set (Icc_subset_Icc_right hst))
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs))),
    setIntegral_congr_set Ioc_ae_eq_Icc] at hbt
  linarith

/-- Two-time Lyapunov relative-entropy monotonicity (H-theorem) for isothermal unforced evolutions:
when $T_- = T_+$ and $\tau_{\mathrm{ext}}(u) = 0$ for all $u \ge 0$, $H_{\nu_{T_+}}(f_t) \le
H_{\nu_{T_+}}(f_s)$ whenever $0 \le s \le t$. -/
theorem IsFokkerPlanckLangevinEvolution.relativeEntropy_le_of_eq_temp
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    (hT : B.TMinus = B.TPlus) (hτ : ∀ u ≥ 0, B.τExt u = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) ≤
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (f s) := by
  have hbal := hevol.relativeEntropy_add_eq_of_eq_temp hT hτ hs hst
  have hdiss_nn : 0 ≤ ∫ u in Icc s t, B.totalDissipation (f u) :=
    setIntegral_nonneg measurableSet_Icc fun u hu ↦
      B.totalDissipation_nonneg fun x ↦ ((hevol.1 u (hs.trans hu.1)).2.2.1 x).le
  have hterm_nn : 0 ≤ (B.scale / 2) * ∫ u in Icc s t, B.totalDissipation (f u) :=
    mul_nonneg (div_nonneg B.scale_pos.le zero_le_two) hdiss_nn
  linarith

/-- Decay of relative entropy below its initial value along isothermal unforced evolutions: when
$T_- = T_+$ and $\tau_{\mathrm{ext}}(u) = 0$ for all $u \ge 0$, $H_{\nu_{T_+}}(f_t) \le
H_{\nu_{T_+}}(f_0)$ for every $t \ge 0$. -/
theorem IsFokkerPlanckLangevinEvolution.relativeEntropy_le_initial_of_eq_temp
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    (hT : B.TMinus = B.TPlus) (hτ : ∀ u ≥ 0, B.τExt u = 0) {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) ≤
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (f 0) :=
  hevol.relativeEntropy_le_of_eq_temp hT hτ le_rfl ht

/-- Finite-horizon integrated total-dissipation bound for isothermal unforced evolutions: when
$T_- = T_+$ and $\tau_{\mathrm{ext}}(u) = 0$ for all $u \ge 0$,
$\int_0^t \mathcal{E}_{\mathrm{diss}}(f_u) \, du \le \frac{2}{\alpha_{\mathrm{scale}}}
H_{\nu_{T_+}}(f_0)$ for all $t \ge 0$. -/
theorem IsFokkerPlanckLangevinEvolution.integral_totalDissipation_le_of_eq_temp
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    (hT : B.TMinus = B.TPlus) (hτ : ∀ u ≥ 0, B.τExt u = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Icc 0 t, B.totalDissipation (f u) ≤
      (2 / B.scale) * relativeEntropy (gaussianRefMeasure ι B.TPlus) (f 0) := by
  have hbal := hevol.relativeEntropy_add_eq_of_eq_temp_zero hT hτ ht
  obtain ⟨_, _, hft_pos, hft_mass, hft_log, _⟩ := hevol.1 t ht
  have hent_nn : 0 ≤ relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) :=
    relativeEntropy_nonneg_of_integral_eq_one (ae_of_all _ fun x ↦ (hft_pos x).le) hft_log hft_mass
  have hle : (B.scale / 2) * ∫ u in Icc 0 t, B.totalDissipation (f u) ≤
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (f 0) := by linarith
  have hm := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two B.scale_pos.le)
  have hsc : (2 / B.scale) * ((B.scale / 2) * ∫ u in Icc 0 t, B.totalDissipation (f u)) =
      ∫ u in Icc 0 t, B.totalDissipation (f u) := by
    have hs0 : B.scale ≠ 0 := B.scale_pos.ne'
    field_simp
  rwa [hsc] at hm

end FokkerPlanckEvolution

section SpaceTimeCauchySchwarzHelpers

private lemma integral_sqrt_mul_sqrt_eq_zero_of_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {A D : Ω → ℝ} (h0 : A =ᵐ[ν] 0 ∨ D =ᵐ[ν] 0) :
    ∫ s, Real.sqrt (A s) * Real.sqrt (D s) ∂ν = 0 := by
  have hae : (fun s ↦ Real.sqrt (A s) * Real.sqrt (D s)) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
    rcases h0 with hA | hD
    · filter_upwards [hA] with s hs; dsimp only [Pi.zero_apply] at hs; simp [hs]
    · filter_upwards [hD] with s hs; dsimp only [Pi.zero_apply] at hs; simp [hs]
  rw [integral_congr_ae hae, integral_zero]

private lemma integrable_sqrt_mul_sqrt_of_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {A D : Ω → ℝ} (hA_nn : ∀ᵐ s ∂ν, 0 ≤ A s) (hD_nn : ∀ᵐ s ∂ν, 0 ≤ D s)
    (hA_int : Integrable A ν) (hD_int : Integrable D ν) :
    Integrable (fun s ↦ Real.sqrt (A s) * Real.sqrt (D s)) ν := by
  have hm : AEStronglyMeasurable (fun s ↦ Real.sqrt (A s) * Real.sqrt (D s)) ν :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hA_int.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hD_int.aestronglyMeasurable)
  refine (hA_int.add hD_int).mono' hm ?_
  filter_upwards [hA_nn, hD_nn] with s hAs hDs
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsq : 0 ≤ (Real.sqrt (A s) - Real.sqrt (D s)) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt (A s) - Real.sqrt (D s)) ^ 2 =
      A s + D s - 2 * (Real.sqrt (A s) * Real.sqrt (D s)) := by
    calc (Real.sqrt (A s) - Real.sqrt (D s)) ^ 2
        = (Real.sqrt (A s)) ^ 2 + (Real.sqrt (D s)) ^ 2 -
            2 * (Real.sqrt (A s) * Real.sqrt (D s)) := by ring
      _ = A s + D s - 2 * (Real.sqrt (A s) * Real.sqrt (D s)) := by
          rw [Real.sq_sqrt hAs, Real.sq_sqrt hDs]
  linarith

private lemma integral_sqrt_mul_sqrt_le_ae {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {A D : Ω → ℝ} (hA_nn : ∀ᵐ s ∂ν, 0 ≤ A s) (hD_nn : ∀ᵐ s ∂ν, 0 ≤ D s)
    (hA_int : Integrable A ν) (hD_int : Integrable D ν) :
    ∫ s, Real.sqrt (A s) * Real.sqrt (D s) ∂ν ≤
      Real.sqrt (∫ s, A s ∂ν) * Real.sqrt (∫ s, D s ∂ν) := by
  have IA_nn : 0 ≤ ∫ s, A s ∂ν := integral_nonneg_of_ae hA_nn
  have ID_nn : 0 ≤ ∫ s, D s ∂ν := integral_nonneg_of_ae hD_nn
  by_cases hID0 : (∫ s, D s ∂ν) = 0
  · rw [hID0, Real.sqrt_zero, mul_zero, integral_sqrt_mul_sqrt_eq_zero_of_ae_zero
      (Or.inr ((integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp hID0))]
  · have hID_pos : 0 < ∫ s, D s ∂ν := lt_of_le_of_ne ID_nn (Ne.symm hID0)
    by_cases hIA0 : (∫ s, A s ∂ν) = 0
    · rw [hIA0, Real.sqrt_zero, zero_mul, integral_sqrt_mul_sqrt_eq_zero_of_ae_zero
        (Or.inl ((integral_eq_zero_iff_of_nonneg_ae hA_nn hA_int).mp hIA0))]
    · have hIA_pos : 0 < ∫ s, A s ∂ν := lt_of_le_of_ne IA_nn (Ne.symm hIA0)
      set IA := ∫ s, A s ∂ν
      set ID := ∫ s, D s ∂ν
      set r : ℝ := Real.sqrt (ID / IA)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hID_pos hIA_pos)
      have hpt : ∀ᵐ s ∂ν, Real.sqrt (A s) * Real.sqrt (D s) ≤ (r / 2) * A s + (r⁻¹ / 2) * D s := by
        filter_upwards [hA_nn, hD_nn] with s hAs hDs
        have hsq : 0 ≤ (Real.sqrt r * Real.sqrt (A s) -
            (Real.sqrt r)⁻¹ * Real.sqrt (D s)) ^ 2 := sq_nonneg _
        have hsr0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hexp : (Real.sqrt r * Real.sqrt (A s) - (Real.sqrt r)⁻¹ * Real.sqrt (D s)) ^ 2 =
            r * A s + r⁻¹ * D s - 2 * (Real.sqrt (A s) * Real.sqrt (D s)) := by
          calc (Real.sqrt r * Real.sqrt (A s) - (Real.sqrt r)⁻¹ * Real.sqrt (D s)) ^ 2
              = (Real.sqrt r) ^ 2 * (Real.sqrt (A s)) ^ 2 +
                ((Real.sqrt r) ^ 2)⁻¹ * (Real.sqrt (D s)) ^ 2 -
                2 * ((Real.sqrt r * (Real.sqrt r)⁻¹) * (Real.sqrt (A s) * Real.sqrt (D s))) := by
                  ring
            _ = r * A s + r⁻¹ * D s - 2 * (Real.sqrt (A s) * Real.sqrt (D s)) := by
                rw [Real.sq_sqrt hr_pos.le, Real.sq_sqrt hAs, Real.sq_sqrt hDs,
                  mul_inv_cancel₀ hsr0, one_mul]
        linarith
      have hprod_int := integrable_sqrt_mul_sqrt_of_integrable ν hA_nn hD_nn hA_int hD_int
      have hdom : Integrable (fun s ↦ (r / 2) * A s + (r⁻¹ / 2) * D s) ν :=
        (hA_int.const_mul (r / 2)).add (hD_int.const_mul (r⁻¹ / 2))
      calc ∫ s, Real.sqrt (A s) * Real.sqrt (D s) ∂ν
          ≤ ∫ s, ((r / 2) * A s + (r⁻¹ / 2) * D s) ∂ν := integral_mono_ae hprod_int hdom hpt
        _ = (r / 2) * IA + (r⁻¹ / 2) * ID := by
            rw [integral_add (hA_int.const_mul _) (hD_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = Real.sqrt IA * Real.sqrt ID := by
            rw [show r = Real.sqrt ID / Real.sqrt IA from Real.sqrt_div ID_nn IA]
            have hsA : Real.sqrt IA ≠ 0 := (Real.sqrt_pos.mpr hIA_pos).ne'
            have hsD : Real.sqrt ID ≠ 0 := (Real.sqrt_pos.mpr hID_pos).ne'
            field_simp; rw [Real.sq_sqrt IA_nn, Real.sq_sqrt ID_nn]; ring

private lemma setIntegral_le_const_mul_sqrt_mul_sqrt {U A D : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c)
    (hU_int : IntegrableOn U (Icc 0 t) volume) (hA_int : IntegrableOn A (Icc 0 t) volume)
    (hD_int : IntegrableOn D (Icc 0 t) volume)
    (hA_nn : ∀ s ∈ Icc 0 t, 0 ≤ A s) (hD_nn : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hpt : ∀ s ∈ Icc 0 t, U s ≤ c * (Real.sqrt (A s) * Real.sqrt (D s))) :
    ∫ s in Icc 0 t, U s ≤
      c * Real.sqrt (∫ s in Icc 0 t, A s) * Real.sqrt (∫ s in Icc 0 t, D s) := by
  have hA_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), 0 ≤ A s :=
    (ae_restrict_mem measurableSet_Icc).mono hA_nn
  have hD_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), 0 ≤ D s :=
    (ae_restrict_mem measurableSet_Icc).mono hD_nn
  have hrhs_int : IntegrableOn (fun s ↦ c * (Real.sqrt (A s) * Real.sqrt (D s)))
      (Icc 0 t) volume :=
    (integrable_sqrt_mul_sqrt_of_integrable _ hA_ae hD_ae hA_int hD_int).const_mul c
  calc ∫ s in Icc 0 t, U s
      ≤ ∫ s in Icc 0 t, c * (Real.sqrt (A s) * Real.sqrt (D s)) :=
        setIntegral_mono_on hU_int hrhs_int measurableSet_Icc hpt
    _ = c * ∫ s in Icc 0 t, Real.sqrt (A s) * Real.sqrt (D s) := integral_const_mul _ _
    _ ≤ c * (Real.sqrt (∫ s in Icc 0 t, A s) * Real.sqrt (∫ s in Icc 0 t, D s)) :=
        mul_le_mul_of_nonneg_left
          (integral_sqrt_mul_sqrt_le_ae _ hA_ae hD_ae hA_int hD_int) hc
    _ = c * Real.sqrt (∫ s in Icc 0 t, A s) * Real.sqrt (∫ s in Icc 0 t, D s) :=
        (mul_assoc _ _ _).symm

private lemma mul_sqrt_le_of_mul_le_totalDissipation {T γ A I E : ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hI_le : I ≤ (γ * T)⁻¹ * E) :
    T * Real.sqrt A * Real.sqrt I ≤ Real.sqrt (T / γ) * Real.sqrt A * Real.sqrt E := by
  have hγT : 0 < γ * T := mul_pos hγ hT
  have hsqrt_le : Real.sqrt I ≤ Real.sqrt ((γ * T)⁻¹) * Real.sqrt E :=
    (Real.sqrt_le_sqrt hI_le).trans_eq (Real.sqrt_mul (inv_nonneg.mpr hγT.le) E)
  have hcoef : T * Real.sqrt ((γ * T)⁻¹) = Real.sqrt (T / γ) := by
    calc T * Real.sqrt ((γ * T)⁻¹)
        = Real.sqrt (T ^ 2) * Real.sqrt ((γ * T)⁻¹) := by rw [Real.sqrt_sq hT.le]
      _ = Real.sqrt (T ^ 2 * (γ * T)⁻¹) := (Real.sqrt_mul (sq_nonneg T) _).symm
      _ = Real.sqrt (T / γ) := by congr 1; field_simp
  calc T * Real.sqrt A * Real.sqrt I
      ≤ T * Real.sqrt A * (Real.sqrt ((γ * T)⁻¹) * Real.sqrt E) :=
        mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hT.le (Real.sqrt_nonneg A))
    _ = (T * Real.sqrt ((γ * T)⁻¹)) * Real.sqrt A * Real.sqrt E := by ring
    _ = Real.sqrt (T / γ) * Real.sqrt A * Real.sqrt E := by rw [hcoef]

end SpaceTimeCauchySchwarzHelpers

section SpaceTimeSteinFisherBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma IsFokkerPlanckLangevinEvolution.observable_mul_and_sq
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f) (i : ι)
    {G : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G) :
    (∀ t ≥ 0, IntegrableOn (fun s ↦ |∫ x, x i * G x ∂(μ s)|) (Icc 0 t) volume ∧
      IntegrableOn (fun s ↦ ∫ x, (G x) ^ 2 ∂(μ s)) (Icc 0 t) volume) ∧
    (∀ s ≥ 0, ContDiff ℝ ∞ (f s) ∧ (∀ x, 0 < f s x) ∧
      Integrable (fun x ↦ x i * G x * f s x) (gaussianRefMeasure ι B.TPlus) ∧
      Integrable (fun x ↦ (G x) ^ 2 * f s x) (gaussianRefMeasure ι B.TPlus) ∧
      (∫ x, x i * G x ∂(μ s) = ∫ x, x i * G x * f s x ∂(gaussianRefMeasure ι B.TPlus)) ∧
      (∫ x, (G x) ^ 2 ∂(μ s) = ∫ x, (G x) ^ 2 * f s x ∂(gaussianRefMeasure ι B.TPlus))) := by
  have hxG_cont : Continuous (fun x : ι → ℝ ↦ x i * G x) :=
    (continuous_apply i).mul hG_smooth.continuous
  have hG2_cont : Continuous (fun x : ι → ℝ ↦ (G x) ^ 2) := hG_smooth.continuous.pow 2
  refine ⟨fun t ht ↦ ⟨((hevol.2.1 hxG_cont (hG_poly.eval_mul i)).2 t ht).abs,
    (hevol.2.1 hG2_cont hG_poly.sq).2 t ht⟩, fun s hs ↦ ?_⟩
  obtain ⟨_, hfs_smooth, hfs_pos, _, _, _⟩ := hevol.1 s hs
  obtain ⟨_, hxG_int, hxG_eq⟩ := (hevol.2.1 hxG_cont (hG_poly.eval_mul i)).1 s hs
  obtain ⟨_, hG2_int, hG2_eq⟩ := (hevol.2.1 hG2_cont hG_poly.sq).1 s hs
  exact ⟨hfs_smooth, hfs_pos, hxG_int, hG2_int, hxG_eq, hG2_eq⟩

/-- Space-time coordinate Stein–Fisher covariance bound along a smooth Fokker–Planck evolution: for
every coordinate $i \in \iota$, every smooth polynomial-growth $G$ satisfying $\partial_i G = 0$,
and every $t \ge 0$,
$\int_0^t \bigl|\int x_i G \, d\mu_s\bigr| \, ds \le T_+ \sqrt{\int_0^t \int G^2 \, d\mu_s \, ds}\,
\sqrt{\int_0^t \mathcal{I}_{i, \nu_{T_+}}(f_s) \, ds}$. -/
theorem IsFokkerPlanckLangevinEvolution.integral_abs_le_fisher
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f) (i : ι)
    {G : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial i G x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hfish_slice : ∀ s ≥ 0, Integrable (fun x ↦ (coordPartial i (f s) x) ^ 2 / f s x)
      (gaussianRefMeasure ι B.TPlus))
    (hfish_int_on : IntegrableOn (fun s ↦ coordFisherInfo i (gaussianRefMeasure ι B.TPlus) (f s))
      (Icc 0 t) volume) :
    ∫ s in Icc 0 t, |∫ x, x i * G x ∂(μ s)| ≤
      (B.TPlus : ℝ) * Real.sqrt (∫ s in Icc 0 t, ∫ x, (G x) ^ 2 ∂(μ s)) *
        Real.sqrt (∫ s in Icc 0 t, coordFisherInfo i (gaussianRefMeasure ι B.TPlus) (f s)) := by
  obtain ⟨hint_on, hslice⟩ := hevol.observable_mul_and_sq i hG_smooth hG_poly
  obtain ⟨hxG_int_on, hG2_int_on⟩ := hint_on t ht
  refine setIntegral_le_const_mul_sqrt_mul_sqrt B.TPlus.coe_nonneg hxG_int_on hG2_int_on
    hfish_int_on (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun s hs ↦ coordFisherInfo_nonneg i _ fun x ↦ ((hslice s hs.1).2.1 x).le) fun s hs ↦ ?_
  obtain ⟨hfs_smooth, hfs_pos, hxG_int, hG2_int, hxG_eq, hG2_eq⟩ := hslice s hs.1
  rw [hxG_eq, hG2_eq, ← mul_assoc]
  exact abs_integral_eval_mul_le_coordFisherInfo i B.TPlus (hG_smooth.differentiable (by simp))
    (hfs_smooth.differentiable (by simp)) hfs_pos hG_indep hxG_int hG2_int (hfish_slice s hs.1)

/-- Space-time right-bath Stein–Fisher covariance bound along a smooth Fokker–Planck evolution when
$\partial_{i_+} G = 0$. -/
theorem IsFokkerPlanckLangevinEvolution.integral_abs_iPlus_le_fisher
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    {G : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iPlus G x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, |∫ x, x B.iPlus * G x ∂(μ s)| ≤
      (B.TPlus : ℝ) * Real.sqrt (∫ s in Icc 0 t, ∫ x, (G x) ^ 2 ∂(μ s)) *
        Real.sqrt (∫ s in Icc 0 t, coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (f s)) :=
  hevol.integral_abs_le_fisher B.iPlus hG_smooth hG_poly hG_indep ht hevol.2.2.1.1
    (hevol.2.2.1.2 t ht)

/-- Space-time right-bath covariance bound in terms of integrated total dissipation: for smooth
polynomial-growth $G$ satisfying $\partial_{i_+} G = 0$ and $t \ge 0$,
$\int_0^t \bigl|\int x_{i_+} G \, d\mu_s\bigr| \, ds \le \sqrt{T_+ / \tilde{\gamma}}\,
\sqrt{\int_0^t \int G^2 \, d\mu_s \, ds}\,\sqrt{\int_0^t \mathcal{E}_{\mathrm{diss}}(f_s) \, ds}$.
-/
theorem IsFokkerPlanckLangevinEvolution.integral_abs_iPlus_le_totalDissipation
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    {G : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iPlus G x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, |∫ x, x B.iPlus * G x ∂(μ s)| ≤
      Real.sqrt ((B.TPlus : ℝ) / B.γTilde) *
        Real.sqrt (∫ s in Icc 0 t, ∫ x, (G x) ^ 2 ∂(μ s)) *
          Real.sqrt (∫ s in Icc 0 t, B.totalDissipation (f s)) := by
  have hTp_pos : 0 < (B.TPlus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
  have hγT_pos : 0 < B.γTilde * (B.TPlus : ℝ) := mul_pos B.γTilde_pos hTp_pos
  have hfish_int := hevol.2.2.1.2 t ht
  have hdiss_int := (hevol.2.2.2.2.2.2 t ht).1
  have hI_le : ∫ s in Icc 0 t, coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (f s) ≤
      (B.γTilde * (B.TPlus : ℝ))⁻¹ * ∫ s in Icc 0 t, B.totalDissipation (f s) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hfish_int (hdiss_int.const_mul _) measurableSet_Icc fun s hs ↦ ?_
    have hle := B.coordFisherInfo_iPlus_le_totalDissipation fun x ↦ ((hevol.1 s hs.1).2.2.1 x).le
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγT_pos.le)
    rwa [inv_mul_cancel_left₀ hγT_pos.ne'] at hm
  exact (hevol.integral_abs_iPlus_le_fisher hG_smooth hG_poly hG_indep ht).trans
    (mul_sqrt_le_of_mul_le_totalDissipation hTp_pos B.γTilde_pos hI_le)

/-- Space-time left-bath tilted Stein–Fisher covariance bound along a smooth Fokker–Planck
evolution: for smooth polynomial-growth $G$ satisfying $\partial_{i_-} G = 0$ and $t \ge 0$,
$\int_0^t \bigl|\int x_{i_-} G \, d\mu_s\bigr| \, ds \le T_- \sqrt{\int_0^t \int G^2 \, d\mu_s
\, ds}\,\sqrt{\int_0^t \mathcal{I}_{i_-, T_-, T_+}(f_s) \, ds}$. -/
theorem IsFokkerPlanckLangevinEvolution.integral_abs_iMinus_le_tiltedFisher
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    {G : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iMinus G x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, |∫ x, x B.iMinus * G x ∂(μ s)| ≤
      (B.TMinus : ℝ) * Real.sqrt (∫ s in Icc 0 t, ∫ x, (G x) ^ 2 ∂(μ s)) *
        Real.sqrt (∫ s in Icc 0 t, tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (f s)) := by
  obtain ⟨hint_on, hslice⟩ := hevol.observable_mul_and_sq B.iMinus hG_smooth hG_poly
  obtain ⟨hxG_int_on, hG2_int_on⟩ := hint_on t ht
  have hfish_int_on := hevol.2.2.2.2.1.2 t ht
  refine setIntegral_le_const_mul_sqrt_mul_sqrt B.TMinus.coe_nonneg hxG_int_on hG2_int_on
    hfish_int_on (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun s hs ↦ tiltedCoordFisherInfo_nonneg B.iMinus B.TMinus B.TPlus
      fun x ↦ ((hslice s hs.1).2.1 x).le) fun s hs ↦ ?_
  obtain ⟨hfs_smooth, hfs_pos, hxG_int, hG2_int, hxG_eq, hG2_eq⟩ := hslice s hs.1
  rw [hxG_eq, hG2_eq, ← mul_assoc]
  exact abs_integral_eval_mul_le_tiltedFisherInfo B.iMinus B.TMinus_ne_zero B.TPlus_ne_zero
    hG_smooth hfs_smooth hfs_pos hG_indep hxG_int hG2_int (hevol.2.2.2.2.1.1 s hs.1)

/-- Space-time left-bath covariance bound in terms of integrated total dissipation: for smooth
polynomial-growth $G$ satisfying $\partial_{i_-} G = 0$ and $t \ge 0$,
$\int_0^t \bigl|\int x_{i_-} G \, d\mu_s\bigr| \, ds \le \sqrt{T_- / \tilde{\gamma}}\,
\sqrt{\int_0^t \int G^2 \, d\mu_s \, ds}\,\sqrt{\int_0^t \mathcal{E}_{\mathrm{diss}}(f_s) \, ds}$.
-/
theorem IsFokkerPlanckLangevinEvolution.integral_abs_iMinus_le_totalDissipation
    {B : BoundaryLangevinDiffusion ι κ} {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f)
    {G : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hG_poly : HasPolynomialGrowth G)
    (hG_indep : ∀ x, coordPartial B.iMinus G x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, |∫ x, x B.iMinus * G x ∂(μ s)| ≤
      Real.sqrt ((B.TMinus : ℝ) / B.γTilde) *
        Real.sqrt (∫ s in Icc 0 t, ∫ x, (G x) ^ 2 ∂(μ s)) *
          Real.sqrt (∫ s in Icc 0 t, B.totalDissipation (f s)) := by
  have hTm_pos : 0 < (B.TMinus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)
  have hγT_pos : 0 < B.γTilde * (B.TMinus : ℝ) := mul_pos B.γTilde_pos hTm_pos
  have hfish_int := hevol.2.2.2.2.1.2 t ht
  have hdiss_int := (hevol.2.2.2.2.2.2 t ht).1
  have hI_le : ∫ s in Icc 0 t, tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (f s) ≤
      (B.γTilde * (B.TMinus : ℝ))⁻¹ * ∫ s in Icc 0 t, B.totalDissipation (f s) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hfish_int (hdiss_int.const_mul _) measurableSet_Icc fun s hs ↦ ?_
    have hle := B.tiltedCoordFisherInfo_iMinus_le_totalDissipation
      fun x ↦ ((hevol.1 s hs.1).2.2.1 x).le
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγT_pos.le)
    rwa [inv_mul_cancel_left₀ hγT_pos.ne'] at hm
  exact (hevol.integral_abs_iMinus_le_tiltedFisher hG_smooth hG_poly hG_indep ht).trans
    (mul_sqrt_le_of_mul_le_totalDissipation hTm_pos B.γTilde_pos hI_le)

end SpaceTimeSteinFisherBounds

section StationaryEmbeddingAndObstructions

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Stationary-to-evolution embedding: when `B.τExt t = B.τExt 0` for all $t \ge 0$, every smooth
stationary NESS $(\mu_{\mathrm{ss}}, f_{\mathrm{ss}})$ with $f_{\mathrm{ss}} \log f_{\mathrm{ss}}
\in L^1(\nu_{T_+})$ satisfying the stationary entropy-production balance defines a constant smooth
Fokker–Planck density evolution $(\mu_t, f_t) := (\mu_{\mathrm{ss}}, f_{\mathrm{ss}})_{t \ge 0}$. -/
theorem IsStationaryLangevinNESS.isFokkerPlanckLangevinEvolution_const
    {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)} {f_ss : (ι → ℝ) → ℝ}
    (hss : IsStationaryLangevinNESS B μ_ss f_ss) (hτ : ∀ t ≥ 0, B.τExt t = B.τExt 0)
    (hflog : Integrable (fun x ↦ f_ss x * Real.log (f_ss x)) (gaussianRefMeasure ι B.TPlus))
    (hbal : B.totalDissipation f_ss =
      2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss) +
        B.γTilde * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
          ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_ss)) :
    IsFokkerPlanckLangevinEvolution B (fun _ ↦ μ_ss) (fun _ ↦ f_ss) := by
  rw [isStationaryLangevinNESS_iff] at hss
  rcases hss with ⟨hprob, hfs, hfpos, hmass, hwd, hpoly, hfish, hbulk, htilt, hgen0⟩
  refine ⟨fun _ _ ↦ ⟨hprob, hfs, hfpos, hmass, hflog, hwd⟩,
    fun hGc hGp ↦ ⟨fun _ _ ↦ hpoly hGc hGp, fun _ _ ↦ integrableOn_const (by simp)⟩,
    ⟨fun _ _ ↦ hfish, fun _ _ ↦ integrableOn_const (by simp)⟩,
    fun k _ _ ↦ hbulk k,
    ⟨fun _ _ ↦ htilt, fun _ _ ↦ integrableOn_const (by simp)⟩, ?_, ?_⟩
  · intro F hF t _
    have hdr_eq : ∀ s ≥ 0, B.driftAt s = B.driftAt 0 := fun s hs ↦ by
      ext x i; simp [BoundaryLangevinDiffusion.driftAt_apply, hτ s hs]
    have hugen_eq : ∀ s ≥ 0, B.unscaledGeneratorAt s F = B.unscaledGeneratorAt 0 F := fun s hs ↦ by
      ext x; rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply,
        BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdr_eq s hs]
    have hgen_eq : ∀ s ≥ 0, B.generatorAt s F = B.generatorAt 0 F := fun s hs ↦ by
      ext x; rw [BoundaryLangevinDiffusion.generatorAt_apply, hugen_eq s hs,
        BoundaryLangevinDiffusion.generatorAt_apply]
    have hu0 : ∫ x, B.unscaledGeneratorAt 0 F x ∂μ_ss = 0 := by
      have hg0 := hgen0 hF
      simp_rw [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul] at hg0
      exact (mul_eq_zero.mp hg0).resolve_left B.scale_pos.ne'
    refine ⟨integrableOn_zero.congr_fun
      (fun s hs ↦ by dsimp only; rw [hugen_eq s hs.1, hu0]) measurableSet_Icc, ?_⟩
    rw [sub_self, setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ by dsimp only; rw [hgen_eq s hs.1, hgen0 hF], integral_zero]
  · intro t ht
    have hforce_eq : EqOn (fun s ↦ (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss))
        (fun _ ↦ (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss)) (Icc 0 t) :=
      fun s hs ↦ by simp [hτ s hs.1]
    refine ⟨integrableOn_const (by simp),
      (integrableOn_const (by simp)).congr_fun hforce_eq.symm measurableSet_Icc,
      integrableOn_const (by simp), ?_⟩
    have hrhs_eq : EqOn (fun s ↦ (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss) +
          (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
            ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_ss))
        (fun _ ↦ (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss) +
          (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
            ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_ss)) (Icc 0 t) :=
      fun s hs ↦ by simp [hτ s hs.1]
    rw [setIntegral_congr_fun measurableSet_Icc hrhs_eq, setIntegral_const, setIntegral_const,
      Real.volume_real_Icc_of_le ht, sub_zero, smul_eq_mul, smul_eq_mul, hbal]
    ring

/-- No smooth Fokker–Planck density evolution can start from the identically zero initial profile
$f(0) = 0$. -/
theorem not_isFokkerPlanckLangevinEvolution_of_zero_initial
    (B : BoundaryLangevinDiffusion ι κ) (μ : ℝ → Measure (ι → ℝ))
    {f : ℝ → (ι → ℝ) → ℝ} (hf0 : f 0 = 0) :
    ¬ IsFokkerPlanckLangevinEvolution B μ f := fun hevol ↦
  not_isAdmissibleInitialDensity_zero B.TPlus (hf0 ▸ hevol.isAdmissibleInitialDensity_zero)

/-- The identically zero density family fails `ProbabilityTheory.IsFokkerPlanckLangevinEvolution`.
-/
theorem not_isFokkerPlanckLangevinEvolution_zero
    (B : BoundaryLangevinDiffusion ι κ) (μ : ℝ → Measure (ι → ℝ)) :
    ¬ IsFokkerPlanckLangevinEvolution B μ 0 :=
  not_isFokkerPlanckLangevinEvolution_of_zero_initial B μ rfl

/-- Unconditional forced non-equilibrium smooth Fokker–Planck evolution on `twoBathLangevin` at
equal bath temperatures $T > 0$ and constant boundary forcing $\tau_0 \in \mathbb{R}$. -/
theorem isFokkerPlanckLangevinEvolution_twoBath_forced (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    IsFokkerPlanckLangevinEvolution (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const)
      (fun _ ↦ twoBathForcedMeasure T τ₀) (fun _ ↦ twoBathForcedDensity T τ₀) :=
  (isStationaryLangevinNESS_twoBath_forced T τ₀).isFokkerPlanckLangevinEvolution_const
    (fun _ _ ↦ rfl) (integrable_mul_log_twoBathForcedDensity T τ₀)
    (totalDissipation_twoBathForcedDensity_eq_balance T τ₀)

/-- Non-constant positive witness for `ProbabilityTheory.IsAdmissibleInitialDensity`: the shifted
Gaussian density `twoBathForcedDensity T τ₀` is an admissible initial density relative to $\nu_T$.
-/
theorem isAdmissibleInitialDensity_twoBathForcedDensity (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    IsAdmissibleInitialDensity T (twoBathForcedDensity T τ₀) :=
  (isFokkerPlanckLangevinEvolution_twoBath_forced T τ₀).isAdmissibleInitialDensity_zero

/-- Unconditional equilibrium smooth Fokker–Planck evolution on `twoBathLangevin` when
$\tau_{\mathrm{ext}}(t) = 0$ for all $t \ge 0$. -/
theorem isFokkerPlanckLangevinEvolution_twoBath_const (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : ∀ t ≥ 0, τExt t = 0) :
    IsFokkerPlanckLangevinEvolution (twoBathLangevin T T τExt hτ)
      (fun _ ↦ gaussianRefMeasure (Fin 2) T) (fun _ _ ↦ 1) :=
  (isStationaryLangevinNESS_twoBath_equilibrium T τExt hτ
    (hτ0 0 le_rfl)).isFokkerPlanckLangevinEvolution_const
    (fun t ht ↦ (hτ0 t ht).trans (hτ0 0 le_rfl).symm) (by simp)
    (by
      rw [((twoBathLangevin T T τExt hτ).totalDissipation_one_eq_zero rfl).1]
      simp [hτ0 0 le_rfl])

/-- Unconditional step-$1$ non-elliptic hypoelliptic smooth Fokker–Planck evolution on the
three-site coupled harmonic chain `threeSiteHarmonicLangevin` when $\tau_{\mathrm{ext}}(t) = 0$
for all $t \ge 0$. -/
theorem isFokkerPlanckLangevinEvolution_threeSiteHarmonic_const (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : ∀ t ≥ 0, τExt t = 0) :
    IsFokkerPlanckLangevinEvolution (threeSiteHarmonicLangevin T T τExt hτ)
      (fun _ ↦ gaussianRefMeasure (Fin 3) T) (fun _ _ ↦ 1) :=
  (isStationaryLangevinNESS_threeSiteHarmonic_equilibrium T τExt hτ
    (hτ0 0 le_rfl)).isFokkerPlanckLangevinEvolution_const
    (fun t ht ↦ (hτ0 t ht).trans (hτ0 0 le_rfl).symm) (by simp)
    (by
      rw [((threeSiteHarmonicLangevin T T τExt hτ).totalDissipation_one_eq_zero rfl).1]
      simp [hτ0 0 le_rfl])

end StationaryEmbeddingAndObstructions

end ProbabilityTheory
