module

public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import PaperLib.Probability.MonteCarlo.Leapfrog.Basic
public import PaperLib.Probability.MonteCarlo.Leapfrog.InvolutionKernel

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Hamiltonian Monte Carlo Kernels, MALA Equivalence, and Harmonic Witness

Full Hamiltonian Monte Carlo (HMC) transition kernels on Euclidean space `EuclideanSpace ℝ ι`,
their equivalence with preconditioned Metropolis-Adjusted Langevin Algorithm (MALA) at a single
leapfrog step, two-stage Delayed-Acceptance HMC, and non-degeneracy witnesses:

1. **Boltzmann densities, phase-space densities, and HMC kernels**: Boltzmann target densities
   `ProbabilityTheory.hmcBoltzmannDensity`, joint position–momentum phase densities
   `ProbabilityTheory.hmcPhaseDensity`, phase-space and Hamiltonian-difference acceptance
   probabilities `ProbabilityTheory.hmcPhaseAcceptProb` and
   `ProbabilityTheory.hmcHamiltonianAcceptProb`, phase-space and marginalized HMC kernels
   `ProbabilityTheory.hmcPhaseKernel`, `ProbabilityTheory.hmcKernel`, and
   `ProbabilityTheory.hmcBoltzmannKernel`, and the auxiliary-variable HMC step map
   `ProbabilityTheory.hmcStep`.
2. **HMC detailed balance, auxiliary sampling, and two-stage Delayed Acceptance**: momentum-flip
   invariance, reduction of `ProbabilityTheory.hmcPhaseAcceptProb` on Boltzmann densities to
   `ProbabilityTheory.hmcHamiltonianAcceptProb`, Markov conservation, exact pushforward equivalence
   between `ProbabilityTheory.hmcStep` on $\mathcal{N}(0, M) \otimes \mathrm{Unif}(0, 1)$ and
   `ProbabilityTheory.hmcKernel`, reversibility and invariance with respect to `volume.withDensity`,
   and two-stage Christen–Fox Delayed-Acceptance HMC via
   `ProbabilityTheory.delayedAcceptanceKernel`.
3. **Preconditioned MALA and single-step HMC equivalence**: preconditioned drift means
   `ProbabilityTheory.malaDriftMean`, Gaussian transition densities
   `ProbabilityTheory.malaProposalDensity`, MALA kernels `ProbabilityTheory.malaKernel` and
   `ProbabilityTheory.malaBoltzmannKernel`, forward/reverse drift and acceptance-ratio identities,
   affine pushforward of $\mathcal{N}(0, M)$, and exact kernel equality
   `ProbabilityTheory.hmcKernel_one_eq_malaKernel` and
   `ProbabilityTheory.hmcBoltzmannKernel_one_eq_malaBoltzmannKernel`.
4. **Non-degeneracy and planar harmonic oscillator witness**: strict non-degeneracy
   `ProbabilityTheory.hmcBoltzmannKernel_one_ne_id` on every nonempty finite-dimensional Euclidean
   space, and the planar harmonic witness `ProbabilityTheory.hmcBoltzmannKernel_harmonic_ne_id` and
   `ProbabilityTheory.hmcBoltzmannKernel_harmonic_eq_malaBoltzmannKernel` on
   `EuclideanSpace ℝ (Fin 2)` using `ProbabilityTheory.hmcHarmonicPotential`.

## Main declarations

* `ProbabilityTheory.hmcBoltzmannDensity`, `ProbabilityTheory.hmcPhaseDensity`,
  `ProbabilityTheory.hmcPhaseAcceptProb`, `ProbabilityTheory.hmcHamiltonianAcceptProb`,
  `ProbabilityTheory.hmcPhaseKernel`, `ProbabilityTheory.hmcKernel`,
  `ProbabilityTheory.hmcBoltzmannKernel`, `ProbabilityTheory.hmcStep`.
* `ProbabilityTheory.hmcPhaseDensity_momentumFlip`,
  `ProbabilityTheory.hmcPhaseAcceptProb_momentumFlip_right`,
  `ProbabilityTheory.hmcPhaseAcceptProb_hmcBoltzmannDensity_eq_hmcHamiltonianAcceptProb`,
  `ProbabilityTheory.isMarkovKernel_hmcPhaseKernel`, `ProbabilityTheory.isMarkovKernel_hmcKernel`,
  `ProbabilityTheory.isMarkovKernel_hmcBoltzmannKernel`,
  `ProbabilityTheory.map_hmcStep_prod_eq_hmcKernel`, `ProbabilityTheory.isReversible_hmcKernel`,
  `ProbabilityTheory.invariant_hmcKernel`, `ProbabilityTheory.isReversible_hmcBoltzmannKernel`,
  `ProbabilityTheory.invariant_hmcBoltzmannKernel`.
* `ProbabilityTheory.isMarkovKernel_delayedAcceptanceKernel_hmcKernel`,
  `ProbabilityTheory.isReversible_delayedAcceptanceKernel_hmcKernel`,
  `ProbabilityTheory.invariant_delayedAcceptanceKernel_hmcKernel`.
* `ProbabilityTheory.malaDriftMean`, `ProbabilityTheory.malaProposalDensity`,
  `ProbabilityTheory.malaKernel`, `ProbabilityTheory.malaBoltzmannKernel`,
  `ProbabilityTheory.leapfrogTrajectory_one_fst_eq_malaDriftMean_add`,
  `ProbabilityTheory.sub_malaDriftMean_leapfrogTrajectory_one_fst`,
  `ProbabilityTheory.mhAcceptProb_malaProposalDensity_eq_hmcPhaseAcceptProb`,
  `ProbabilityTheory.map_leapfrogTrajectory_one_fst_multivariateGaussian`,
  `ProbabilityTheory.hmcKernel_one_eq_malaKernel`,
  `ProbabilityTheory.hmcBoltzmannKernel_one_eq_malaBoltzmannKernel`.
* `ProbabilityTheory.hmcBoltzmannKernel_one_ne_id`,
  `ProbabilityTheory.hmcBoltzmannKernel_harmonic_eq_malaBoltzmannKernel`,
  `ProbabilityTheory.hmcBoltzmannKernel_harmonic_ne_id`.
-/

@[expose] public section

section HMCKernels

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section BoltzmannDensity

variable {Θ : Type*}

/-- Unnormalized Boltzmann density $\pi_U(\theta) = \exp(-U(\theta)) \in (0, \infty)$ associated
with a real-valued potential $U : \Theta \to \mathbb{R}$, lifted to $[0, \infty]$. -/
noncomputable def hmcBoltzmannDensity (U : Θ → ℝ) (θ : Θ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-U θ))

/-- Definitional unfolding of `ProbabilityTheory.hmcBoltzmannDensity`. -/
theorem hmcBoltzmannDensity_def (U : Θ → ℝ) (θ : Θ) :
    hmcBoltzmannDensity U θ = ENNReal.ofReal (Real.exp (-U θ)) := rfl

/-- The Boltzmann density `ProbabilityTheory.hmcBoltzmannDensity` is strictly positive everywhere.
-/
theorem hmcBoltzmannDensity_pos (U : Θ → ℝ) (θ : Θ) : 0 < hmcBoltzmannDensity U θ :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- The Boltzmann density `ProbabilityTheory.hmcBoltzmannDensity` is nonzero everywhere. -/
theorem hmcBoltzmannDensity_ne_zero (U : Θ → ℝ) (θ : Θ) : hmcBoltzmannDensity U θ ≠ 0 :=
  (hmcBoltzmannDensity_pos U θ).ne'

/-- The Boltzmann density `ProbabilityTheory.hmcBoltzmannDensity` is finite everywhere. -/
@[simp]
theorem hmcBoltzmannDensity_ne_top (U : Θ → ℝ) (θ : Θ) : hmcBoltzmannDensity U θ ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Conversion of `ProbabilityTheory.hmcBoltzmannDensity` back to $\mathbb{R}$ recovers
$\exp(-U(\theta))$. -/
@[simp]
theorem toReal_hmcBoltzmannDensity (U : Θ → ℝ) (θ : Θ) :
    (hmcBoltzmannDensity U θ).toReal = Real.exp (-U θ) := ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- Measurability of `ProbabilityTheory.hmcBoltzmannDensity` when the potential $U$ is measurable.
-/
theorem measurable_hmcBoltzmannDensity [MeasurableSpace Θ] {U : Θ → ℝ} (hU : Measurable U) :
    Measurable (hmcBoltzmannDensity U) := hU.neg.exp.ennreal_ofReal

end BoltzmannDensity

section PhaseAndMarginalKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint phase-space unnormalized density $\Pi_{M, \psi}(\theta, p) = \psi(\theta)\,\rho_{0, M}(p)$
on $\ell^2(\iota) \times \ell^2(\iota)$, where $\rho_{0, M}$ is the centered Gaussian density
`TauCeti.Probability.multivariateGaussianPDF 0 M`. -/
noncomputable def hmcPhaseDensity (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ψ z.1 * TauCeti.Probability.multivariateGaussianPDF 0 M z.2

/-- Definitional unfolding of `ProbabilityTheory.hmcPhaseDensity`. -/
theorem hmcPhaseDensity_def (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcPhaseDensity M ψ z = ψ z.1 * TauCeti.Probability.multivariateGaussianPDF 0 M z.2 := rfl

/-- Tuple-form evaluation of `ProbabilityTheory.hmcPhaseDensity`. -/
@[simp, grind =]
theorem hmcPhaseDensity_mk (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (θ p : EuclideanSpace ℝ ι) :
    hmcPhaseDensity M ψ (θ, p) = ψ θ * TauCeti.Probability.multivariateGaussianPDF 0 M p := rfl

/-- Measurability of `ProbabilityTheory.hmcPhaseDensity` when $\psi$ is measurable. -/
theorem measurable_hmcPhaseDensity (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hψ : Measurable ψ) : Measurable (hmcPhaseDensity M ψ) :=
  (hψ.comp measurable_fst).mul
    ((TauCeti.Probability.measurable_multivariateGaussianPDF 0 M).comp measurable_snd)

/-- Finiteness of `ProbabilityTheory.hmcPhaseDensity` at any phase point whose position density
$\psi(z_1)$ is finite. -/
theorem hmcPhaseDensity_ne_top (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hψ : ψ z.1 ≠ ⊤) :
    hmcPhaseDensity M ψ z ≠ ⊤ :=
  ENNReal.mul_ne_top hψ (TauCeti.Probability.multivariateGaussianPDF_ne_top 0 M z.2)

/-- Momentum-flip invariance of `ProbabilityTheory.hmcPhaseDensity`:
$\Pi_{M, \psi}(R(z)) = \Pi_{M, \psi}(z)$. -/
@[simp, grind =]
theorem hmcPhaseDensity_momentumFlip (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcPhaseDensity M ψ (momentumFlip z) = hmcPhaseDensity M ψ z := by
  rw [hmcPhaseDensity_def, hmcPhaseDensity_def, momentumFlip_fst, momentumFlip_snd,
    multivariateGaussianPDF_zero_neg]

/-- Phase-space HMC acceptance probability $A_{M, \psi} = \alpha_{\mathrm{sym}}(\Pi_{M, \psi})$. -/
noncomputable def hmcPhaseAcceptProb (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
  targetRatioAcceptProb (hmcPhaseDensity M ψ)

/-- Definitional unfolding of `ProbabilityTheory.hmcPhaseAcceptProb`. -/
theorem hmcPhaseAcceptProb_def (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞) :
    hmcPhaseAcceptProb M ψ = targetRatioAcceptProb (hmcPhaseDensity M ψ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.hmcPhaseAcceptProb`. -/
theorem hmcPhaseAcceptProb_apply (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcPhaseAcceptProb M ψ z z' = targetRatioAcceptProb (hmcPhaseDensity M ψ) z z' := rfl

/-- The phase-space HMC acceptance probability is at most $1$ everywhere. -/
theorem hmcPhaseAcceptProb_le_one (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : hmcPhaseAcceptProb M ψ z z' ≤ 1 :=
  targetRatioAcceptProb_le_one (hmcPhaseDensity M ψ) z z'

/-- Joint measurability of `ProbabilityTheory.hmcPhaseAcceptProb` when $\psi$ is measurable. -/
theorem measurable_uncurry_hmcPhaseAcceptProb (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hψ : Measurable ψ) : Measurable (Function.uncurry (hmcPhaseAcceptProb M ψ)) :=
  measurable_uncurry_targetRatioAcceptProb (measurable_hmcPhaseDensity M hψ)

/-- Momentum-flip invariance of `ProbabilityTheory.hmcPhaseAcceptProb` in the proposed state:
$A_{M, \psi}(z, R(z')) = A_{M, \psi}(z, z')$. -/
@[simp, grind =]
theorem hmcPhaseAcceptProb_momentumFlip_right (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcPhaseAcceptProb M ψ z (momentumFlip z') = hmcPhaseAcceptProb M ψ z z' := by
  simp only [hmcPhaseAcceptProb_apply, targetRatioAcceptProb_def, hmcPhaseDensity_momentumFlip]

/-- Momentum-flip invariance of `ProbabilityTheory.hmcPhaseAcceptProb` in the current state:
$A_{M, \psi}(R(z), z') = A_{M, \psi}(z, z')$. -/
@[simp, grind =]
theorem hmcPhaseAcceptProb_momentumFlip_left (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcPhaseAcceptProb M ψ (momentumFlip z) z' = hmcPhaseAcceptProb M ψ z z' := by
  simp only [hmcPhaseAcceptProb_apply, targetRatioAcceptProb_def, hmcPhaseDensity_momentumFlip]

/-- Hamiltonian-difference HMC acceptance probability
$A^{\mathrm{H}}_{M, U}(z, z') = \min\bigl(1, \exp(H_{M, U}(z) - H_{M, U}(z'))\bigr)$ for
separable Hamiltonian $H_{M, U}$. -/
noncomputable def hmcHamiltonianAcceptProb (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (Real.exp (separableHamiltonian M U z - separableHamiltonian M U z')))

/-- Definitional unfolding of `ProbabilityTheory.hmcHamiltonianAcceptProb`. -/
theorem hmcHamiltonianAcceptProb_def (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcHamiltonianAcceptProb M U z z' =
      min 1 (ENNReal.ofReal
        (Real.exp (separableHamiltonian M U z - separableHamiltonian M U z'))) := rfl

/-- The Hamiltonian-difference HMC acceptance probability is at most $1$ everywhere. -/
theorem hmcHamiltonianAcceptProb_le_one (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcHamiltonianAcceptProb M U z z' ≤ 1 := min_le_left 1 _

/-- Momentum-flip invariance of `ProbabilityTheory.hmcHamiltonianAcceptProb` in the proposed state:
$A^{\mathrm{H}}_{M, U}(z, R(z')) = A^{\mathrm{H}}_{M, U}(z, z')$. -/
@[simp, grind =]
theorem hmcHamiltonianAcceptProb_momentumFlip_right (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcHamiltonianAcceptProb M U z (momentumFlip z') = hmcHamiltonianAcceptProb M U z z' := by
  simp only [hmcHamiltonianAcceptProb_def, separableHamiltonian_momentumFlip]

/-- For symmetric positive definite $M$ and any potential $U : \ell^2(\iota) \to \mathbb{R}$, the
phase-space acceptance probability on the Boltzmann density $\pi_U$ coincides with the
Hamiltonian-difference acceptance probability: $A_{M, \pi_U} = A^{\mathrm{H}}_{M, U}$. -/
theorem hmcPhaseAcceptProb_hmcBoltzmannDensity_eq_hmcHamiltonianAcceptProb {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (U : EuclideanSpace ℝ ι → ℝ) :
    hmcPhaseAcceptProb M (hmcBoltzmannDensity U) = hmcHamiltonianAcceptProb M U := by
  ext z z'
  have hdet : 0 < M.det := hM.det_pos
  have hdens : ∀ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      hmcPhaseDensity M (hmcBoltzmannDensity U) w =
        ENNReal.ofReal (Real.exp (-U w.1 + hmcGaussianLogDensity M w.2)) := fun w ↦ by
    rw [hmcPhaseDensity_def, hmcBoltzmannDensity_def,
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 M) w.2,
      ← exp_hmcGaussianLogDensity_eq_multivariateGaussianPDFReal hdet w.2,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hne : hmcPhaseDensity M (hmcBoltzmannDensity U) z ≠ 0 := by
    rw [hdens z]; exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  rw [hmcPhaseAcceptProb_apply, targetRatioAcceptProb_of_ne_zero hne, hdens z, hdens z',
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, hmcHamiltonianAcceptProb_def]
  congr 3
  have hlog := hmcGaussianLogDensity_sub_hmcGaussianLogDensity M z.2 z'.2
  rw [separableHamiltonian_def, separableHamiltonian_def]; linarith

/-- Phase-space HMC transition kernel
$K^{\mathrm{phase}}_{\mathrm{HMC}}(M, \psi, g, \delta, L) =
K_{\mathrm{inv}}(T_{\delta, L}, \Pi_{M, \psi})$ when $g$ is measurable, and $0$ otherwise. -/
noncomputable def hmcPhaseKernel (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  @ite _ (Measurable g) (Classical.propDecidable _)
    (involutionMetropolisKernel (flippedLeapfrog M g δ L) (hmcPhaseDensity M ψ)) 0

/-- Definitional unfolding of `ProbabilityTheory.hmcPhaseKernel`. -/
theorem hmcPhaseKernel_def (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    hmcPhaseKernel M ψ g δ L =
      @ite _ (Measurable g) (Classical.propDecidable _)
        (involutionMetropolisKernel (flippedLeapfrog M g δ L) (hmcPhaseDensity M ψ)) 0 := rfl

/-- When $g$ is measurable, `ProbabilityTheory.hmcPhaseKernel` equals the involution Metropolis
kernel driven by `ProbabilityTheory.flippedLeapfrog` and `ProbabilityTheory.hmcPhaseDensity`. -/
@[grind =]
theorem hmcPhaseKernel_eq (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    hmcPhaseKernel M ψ g δ L =
      involutionMetropolisKernel (flippedLeapfrog M g δ L) (hmcPhaseDensity M ψ) := by
  rw [hmcPhaseKernel_def]; exact ite_eq_left hg

/-- When $g$ is not measurable, `ProbabilityTheory.hmcPhaseKernel` defaults to the zero kernel. -/
@[simp]
theorem hmcPhaseKernel_of_not_measurable (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : ¬ Measurable g) (δ : ℝ) (L : ℕ) :
    hmcPhaseKernel M ψ g δ L = 0 := by
  rw [hmcPhaseKernel_def]; exact ite_eq_right hg

/-- Every `ProbabilityTheory.hmcPhaseKernel` is s-finite. -/
instance isSFiniteKernel_hmcPhaseKernel (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    IsSFiniteKernel (hmcPhaseKernel M ψ g δ L) := by
  by_cases hg : Measurable g
  · rw [hmcPhaseKernel_eq M ψ hg δ L]; infer_instance
  · rw [hmcPhaseKernel_of_not_measurable M ψ hg δ L]; infer_instance

/-- For measurable $\psi$ and $g$, `ProbabilityTheory.hmcPhaseKernel` is a Markov kernel. -/
theorem isMarkovKernel_hmcPhaseKernel (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) : IsMarkovKernel (hmcPhaseKernel M ψ g δ L) := by
  rw [hmcPhaseKernel_eq M ψ hg δ L]
  exact isMarkovKernel_involutionMetropolisKernel (measurable_flippedLeapfrog M hg δ L)
    (measurable_hmcPhaseDensity M hψ)

/-- Measure-level evaluation of `ProbabilityTheory.hmcPhaseKernel` at phase point $z$. -/
@[simp, grind =]
theorem hmcPhaseKernel_apply (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcPhaseKernel M ψ g δ L z =
      hmcPhaseAcceptProb M ψ z (leapfrogTrajectory M g δ L z) •
          Measure.dirac (flippedLeapfrog M g δ L z) +
        (1 - hmcPhaseAcceptProb M ψ z (leapfrogTrajectory M g δ L z)) • Measure.dirac z := by
  rw [hmcPhaseKernel_eq M ψ hg δ L,
    involutionMetropolisKernel_apply (measurable_flippedLeapfrog M hg δ L)
      (measurable_hmcPhaseDensity M hψ) z]
  have hacc : targetRatioAcceptProb (hmcPhaseDensity M ψ) z (flippedLeapfrog M g δ L z) =
      hmcPhaseAcceptProb M ψ z (leapfrogTrajectory M g δ L z) :=
    hmcPhaseAcceptProb_momentumFlip_right M ψ z (leapfrogTrajectory M g δ L z)
  rw [hacc]

/-- Setwise evaluation of `ProbabilityTheory.hmcPhaseKernel` on a measurable set $s$. -/
theorem hmcPhaseKernel_apply' (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    {s : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    hmcPhaseKernel M ψ g δ L z s =
      s.indicator 1 (flippedLeapfrog M g δ L z) *
          hmcPhaseAcceptProb M ψ z (leapfrogTrajectory M g δ L z) +
        s.indicator 1 z * (1 - hmcPhaseAcceptProb M ψ z (leapfrogTrajectory M g δ L z)) := by
  rw [hmcPhaseKernel_apply M hψ hg δ L z, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul,
    mul_comm (hmcPhaseAcceptProb M ψ z _), mul_comm (1 - hmcPhaseAcceptProb M ψ z _)]

/-- Marginal Hamiltonian Monte Carlo transition kernel
$K_{\mathrm{HMC}}(M, \psi, g, \delta, L) =
K_{\mathrm{marg}}(\gamma_{0, M}, K^{\mathrm{phase}}_{\mathrm{HMC}}(M, \psi, g, \delta, L))$
on $\ell^2(\iota)$. -/
noncomputable def hmcKernel (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  marginalAuxKernel (multivariateGaussian 0 M) (hmcPhaseKernel M ψ g δ L)

/-- Definitional unfolding of `ProbabilityTheory.hmcKernel`. -/
theorem hmcKernel_def (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    hmcKernel M ψ g δ L =
      marginalAuxKernel (multivariateGaussian 0 M) (hmcPhaseKernel M ψ g δ L) := rfl

/-- Every `ProbabilityTheory.hmcKernel` is s-finite. -/
instance isSFiniteKernel_hmcKernel (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    IsSFiniteKernel (hmcKernel M ψ g δ L) := by rw [hmcKernel_def]; infer_instance

/-- For measurable $\psi$ and $g$, `ProbabilityTheory.hmcKernel` is a Markov kernel. -/
theorem isMarkovKernel_hmcKernel (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) : IsMarkovKernel (hmcKernel M ψ g δ L) := by
  have : IsMarkovKernel (hmcPhaseKernel M ψ g δ L) := isMarkovKernel_hmcPhaseKernel M hψ hg δ L
  exact isMarkovKernel_marginalAuxKernel (multivariateGaussian 0 M) (hmcPhaseKernel M ψ g δ L)

/-- Setwise evaluation of `ProbabilityTheory.hmcKernel` on any measurable set $B$. -/
theorem hmcKernel_apply' (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) (θ : EuclideanSpace ℝ ι) {B : Set (EuclideanSpace ℝ ι)}
    (hB : MeasurableSet B) :
    hmcKernel M ψ g δ L θ B =
      ∫⁻ p, (B.indicator 1 (leapfrogTrajectory M g δ L (θ, p)).1 *
          hmcPhaseAcceptProb M ψ (θ, p) (leapfrogTrajectory M g δ L (θ, p)) +
        B.indicator 1 θ *
          (1 - hmcPhaseAcceptProb M ψ (θ, p) (leapfrogTrajectory M g δ L (θ, p))))
        ∂(multivariateGaussian 0 M) := by
  rw [hmcKernel_def, marginalAuxKernel_apply' _ _ θ hB]
  refine lintegral_congr fun p ↦ ?_
  rw [hmcPhaseKernel_apply' M hψ hg δ L (θ, p) (hB.prod MeasurableSet.univ)]
  have hind : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (B ×ˢ (univ : Set (EuclideanSpace ℝ ι))).indicator
        (1 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞) z = B.indicator 1 z.1 := fun z ↦ by
    by_cases hz : z.1 ∈ B <;> simp [hz]
  rw [hind (flippedLeapfrog M g δ L (θ, p)), hind (θ, p), flippedLeapfrog_fst]

/-- Boltzmann Hamiltonian Monte Carlo transition kernel
$K^{\mathrm{Boltz}}_{\mathrm{HMC}}(M, U, g, \delta, L) = K_{\mathrm{HMC}}(M, \pi_U, g, \delta, L)$
for potential energy $U : \ell^2(\iota) \to \mathbb{R}$. -/
noncomputable def hmcBoltzmannKernel (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) := hmcKernel M (hmcBoltzmannDensity U) g δ L

/-- Definitional unfolding of `ProbabilityTheory.hmcBoltzmannKernel`. -/
theorem hmcBoltzmannKernel_def (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    hmcBoltzmannKernel M U g δ L = hmcKernel M (hmcBoltzmannDensity U) g δ L := rfl

/-- For measurable potential $U$ and drift $g$, `ProbabilityTheory.hmcBoltzmannKernel` is a Markov
kernel. -/
theorem isMarkovKernel_hmcBoltzmannKernel (M : Matrix ι ι ℝ) {U : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : Measurable U) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) : IsMarkovKernel (hmcBoltzmannKernel M U g δ L) :=
  isMarkovKernel_hmcKernel M (measurable_hmcBoltzmannDensity hU) hg δ L

/-- Auxiliary-variable HMC step map: given current position $\theta$ and auxiliary draw
$(p, u) \in \ell^2(\iota) \times \mathbb{R}$, moves to $(\Phi_{\delta, L}(\theta, p))_1$ when
$\mathrm{ofReal}(u) \le A_{M, \psi}((\theta, p), \Phi_{\delta, L}(\theta, p))$ and retains
$\theta$ otherwise. -/
noncomputable def hmcStep (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (θ : EuclideanSpace ℝ ι) (pu : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι :=
  if ENNReal.ofReal pu.2 ≤ hmcPhaseAcceptProb M ψ (θ, pu.1) (leapfrogTrajectory M g δ L (θ, pu.1))
  then (leapfrogTrajectory M g δ L (θ, pu.1)).1
  else θ

/-- Definitional unfolding of `ProbabilityTheory.hmcStep`. -/
theorem hmcStep_def (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (θ : EuclideanSpace ℝ ι) (pu : EuclideanSpace ℝ ι × ℝ) :
    hmcStep M ψ g δ L θ pu =
      if ENNReal.ofReal pu.2 ≤
          hmcPhaseAcceptProb M ψ (θ, pu.1) (leapfrogTrajectory M g δ L (θ, pu.1))
      then (leapfrogTrajectory M g δ L (θ, pu.1)).1 else θ := rfl

/-- Measurability of `ProbabilityTheory.hmcStep` at a fixed position $\theta$ when $\psi$ and $g$
are measurable. -/
theorem measurable_hmcStep (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) (θ : EuclideanSpace ℝ ι) : Measurable (hmcStep M ψ g δ L θ) := by
  have hz : Measurable (fun pu : EuclideanSpace ℝ ι × ℝ ↦ (θ, pu.1)) :=
    measurable_const.prodMk measurable_fst
  have htraj : Measurable (fun pu : EuclideanSpace ℝ ι × ℝ ↦
      leapfrogTrajectory M g δ L (θ, pu.1)) := (measurable_leapfrogTrajectory M hg δ L).comp hz
  have hacc : Measurable (fun pu : EuclideanSpace ℝ ι × ℝ ↦
      hmcPhaseAcceptProb M ψ (θ, pu.1) (leapfrogTrajectory M g δ L (θ, pu.1))) :=
    (measurable_uncurry_hmcPhaseAcceptProb M hψ).comp (hz.prodMk htraj)
  exact Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) hacc)
    (measurable_fst.comp htraj) measurable_const

end PhaseAndMarginalKernels

end ProbabilityTheory

end HMCKernels

section HMCReversibilityAndSampling

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary-variable sampling equivalence: pushing forward
$\mathcal{N}(0, M) \otimes \mathrm{Unif}(0, 1)$ along `ProbabilityTheory.hmcStep` yields the
marginal HMC transition distribution `ProbabilityTheory.hmcKernel`. -/
theorem map_hmcStep_prod_eq_hmcKernel (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (δ : ℝ) (L : ℕ) (θ : EuclideanSpace ℝ ι) :
    ((multivariateGaussian 0 M).prod (TauCeti.Probability.uniformMeasure 0 1)).map
        (hmcStep M ψ g δ L θ) = hmcKernel M ψ g δ L θ := by
  ext B hB
  have hstep : Measurable (hmcStep M ψ g δ L θ) := measurable_hmcStep M hψ hg δ L θ
  have hT : Measurable (flippedLeapfrog M g δ L) := measurable_flippedLeapfrog M hg δ L
  have hα : Measurable (Function.uncurry (hmcPhaseAcceptProb M ψ)) :=
    measurable_uncurry_hmcPhaseAcceptProb M hψ
  rw [Measure.map_apply hstep hB, Measure.prod_apply (hstep hB), hmcKernel_def,
    marginalAuxKernel_apply' _ _ θ hB]
  refine lintegral_congr fun p ↦ ?_
  have har := congrArg (fun μ ↦ μ (B ×ˢ (univ : Set (EuclideanSpace ℝ ι))))
    (map_acceptRejectStep_prod_eq_acceptRejectKernel (Kernel.deterministic _ hT) hα
      (hmcPhaseAcceptProb_le_one M ψ) (θ, p))
  rw [Kernel.deterministic_apply hT (θ, p),
    Measure.map_apply (measurable_acceptRejectStep hα (θ, p)) (hB.prod MeasurableSet.univ),
    Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
      (measurable_acceptRejectStep hα (θ, p) (hB.prod MeasurableSet.univ))] at har
  nth_rw 2 [hmcPhaseAcceptProb_def] at har
  rw [← involutionMetropolisKernel_eq hT (hmcPhaseDensity M ψ),
    ← hmcPhaseKernel_eq M ψ hg δ L] at har
  rw [← har]
  congr 1
  ext u
  simp only [mem_preimage, mem_prod, mem_univ, and_true, acceptRejectStep_apply, hmcStep_def]
  have hacc : hmcPhaseAcceptProb M ψ (θ, p) (flippedLeapfrog M g δ L (θ, p)) =
      hmcPhaseAcceptProb M ψ (θ, p) (leapfrogTrajectory M g δ L (θ, p)) :=
    hmcPhaseAcceptProb_momentumFlip_right M ψ (θ, p) (leapfrogTrajectory M g δ L (θ, p))
  rw [hacc]
  split_ifs <;> simp

/-- Detailed balance of `ProbabilityTheory.hmcPhaseKernel` with respect to the joint phase-space
measure `(volume.prod volume).withDensity (hmcPhaseDensity M ψ)`. -/
theorem isReversible_hmcPhaseKernel (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (hψ_top : ∀ θ, ψ θ ≠ ⊤) (δ : ℝ) (L : ℕ) :
    (hmcPhaseKernel M ψ g δ L).IsReversible
      ((volume.prod volume).withDensity (hmcPhaseDensity M ψ)) := by
  rw [hmcPhaseKernel_eq M ψ hg δ L]
  exact isReversible_involutionMetropolisKernel (measurePreserving_flippedLeapfrog M hg δ L)
    (flippedLeapfrog_involutive M g δ L) (measurable_hmcPhaseDensity M hψ)
    (fun z ↦ hmcPhaseDensity_ne_top M (hψ_top z.1))

/-- Detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of `ProbabilityTheory.hmcKernel`
with respect to `volume.withDensity ψ` whenever $M$ is symmetric positive definite, $\psi$ and $g$
are measurable, and $\psi < \infty$ everywhere. -/
theorem isReversible_hmcKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ψ : EuclideanSpace ℝ ι → ℝ≥0∞} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ : Measurable ψ) (hg : Measurable g) (hψ_top : ∀ θ, ψ θ ≠ ⊤) (δ : ℝ) (L : ℕ) :
    (hmcKernel M ψ g δ L).IsReversible (volume.withDensity ψ) := by
  rw [hmcKernel_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0]
  exact isReversible_marginalAuxKernel_withDensity hψ
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 M)
    (isReversible_hmcPhaseKernel M hψ hg hψ_top δ L)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `volume.withDensity ψ` under
`ProbabilityTheory.hmcKernel`. -/
theorem invariant_hmcKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ψ : EuclideanSpace ℝ ι → ℝ≥0∞} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ : Measurable ψ) (hg : Measurable g) (hψ_top : ∀ θ, ψ θ ≠ ⊤) (δ : ℝ) (L : ℕ) :
    (hmcKernel M ψ g δ L).Invariant (volume.withDensity ψ) := by
  have : IsMarkovKernel (hmcKernel M ψ g δ L) := isMarkovKernel_hmcKernel M hψ hg δ L
  exact (isReversible_hmcKernel hM hψ hg hψ_top δ L).invariant

/-- Detailed balance of `ProbabilityTheory.hmcBoltzmannKernel` with respect to
`volume.withDensity (hmcBoltzmannDensity U)`. -/
theorem isReversible_hmcBoltzmannKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hU : Measurable U) (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    (hmcBoltzmannKernel M U g δ L).IsReversible (volume.withDensity (hmcBoltzmannDensity U)) :=
  isReversible_hmcKernel hM (measurable_hmcBoltzmannDensity hU) hg (hmcBoltzmannDensity_ne_top U)
    δ L

/-- Stationarity of `volume.withDensity (hmcBoltzmannDensity U)` under
`ProbabilityTheory.hmcBoltzmannKernel`. -/
theorem invariant_hmcBoltzmannKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hU : Measurable U) (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    (hmcBoltzmannKernel M U g δ L).Invariant (volume.withDensity (hmcBoltzmannDensity U)) :=
  invariant_hmcKernel hM (measurable_hmcBoltzmannDensity hU) hg (hmcBoltzmannDensity_ne_top U) δ L

/-- Markov preservation for two-stage Delayed-Acceptance HMC with Stage-1 kernel
`ProbabilityTheory.hmcKernel`. -/
theorem isMarkovKernel_delayedAcceptanceKernel_hmcKernel (M : Matrix ι ι ℝ)
    {ψHat ψTilde : EuclideanSpace ℝ ι → ℝ≥0∞} {gHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hHat : Measurable ψHat) (hTilde : Measurable ψTilde) (hgHat : Measurable gHat)
    (δ : ℝ) (L : ℕ) :
    IsMarkovKernel (delayedAcceptanceKernel (hmcKernel M ψHat gHat δ L) ψHat ψTilde) := by
  have : IsMarkovKernel (hmcKernel M ψHat gHat δ L) := isMarkovKernel_hmcKernel M hHat hgHat δ L
  exact isMarkovKernel_delayedAcceptanceKernel (hmcKernel M ψHat gHat δ L) hHat hTilde

/-- Detailed balance of two-stage Delayed-Acceptance HMC with respect to
`volume.withDensity ψTilde` under symmetric positive definite $M$ and Lebesgue-almost-everywhere
support domination $\widehat{\psi} = 0 \implies \widetilde{\psi} = 0$. -/
theorem isReversible_delayedAcceptanceKernel_hmcKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ψHat ψTilde : EuclideanSpace ℝ ι → ℝ≥0∞} {gHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hHat : Measurable ψHat) (hTilde : Measurable ψTilde) (hgHat : Measurable gHat)
    (hHat_top : ∀ θ, ψHat θ ≠ ⊤) (hTilde_top : ∀ θ, ψTilde θ ≠ ⊤)
    (hdom : ∀ᵐ θ ∂volume, ψHat θ = 0 → ψTilde θ = 0) (δ : ℝ) (L : ℕ) :
    (delayedAcceptanceKernel (hmcKernel M ψHat gHat δ L) ψHat ψTilde).IsReversible
      (volume.withDensity ψTilde) := by
  have : IsMarkovKernel (hmcKernel M ψHat gHat δ L) := isMarkovKernel_hmcKernel M hHat hgHat δ L
  exact isReversible_delayedAcceptanceKernel volume (hmcKernel M ψHat gHat δ L) hHat hTilde
    hHat_top hTilde_top (isReversible_hmcKernel hM hHat hgHat hHat_top δ L) hdom

/-- Stationarity of `volume.withDensity ψTilde` under two-stage Delayed-Acceptance HMC. -/
theorem invariant_delayedAcceptanceKernel_hmcKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ψHat ψTilde : EuclideanSpace ℝ ι → ℝ≥0∞} {gHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hHat : Measurable ψHat) (hTilde : Measurable ψTilde) (hgHat : Measurable gHat)
    (hHat_top : ∀ θ, ψHat θ ≠ ⊤) (hTilde_top : ∀ θ, ψTilde θ ≠ ⊤)
    (hdom : ∀ᵐ θ ∂volume, ψHat θ = 0 → ψTilde θ = 0) (δ : ℝ) (L : ℕ) :
    (delayedAcceptanceKernel (hmcKernel M ψHat gHat δ L) ψHat ψTilde).Invariant
      (volume.withDensity ψTilde) := by
  have : IsMarkovKernel (hmcKernel M ψHat gHat δ L) := isMarkovKernel_hmcKernel M hHat hgHat δ L
  exact invariant_delayedAcceptanceKernel volume (hmcKernel M ψHat gHat δ L) hHat hTilde
    hHat_top hTilde_top (isReversible_hmcKernel hM hHat hgHat hHat_top δ L) hdom

end ProbabilityTheory

end HMCReversibilityAndSampling

section PreconditionedMALA

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Preconditioned MALA drift mean
$\mu_{\mathrm{MALA}}(\theta) = \theta - \frac{\delta^2}{2} M^{-1} g(\theta)$. -/
noncomputable def malaDriftMean (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := θ - (δ ^ 2 / 2 : ℝ) • M⁻¹.toEuclideanLin (g θ)

/-- Definitional unfolding of `ProbabilityTheory.malaDriftMean`. -/
theorem malaDriftMean_def (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ : EuclideanSpace ℝ ι) :
    malaDriftMean M g δ θ = θ - (δ ^ 2 / 2 : ℝ) • M⁻¹.toEuclideanLin (g θ) := rfl

/-- Measurability of `ProbabilityTheory.malaDriftMean` when $g$ is measurable. -/
theorem measurable_malaDriftMean (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    Measurable (malaDriftMean M g δ) :=
  measurable_id.sub
    ((M⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hg).const_smul
      (δ ^ 2 / 2 : ℝ))

/-- Preconditioned MALA Gaussian transition density
$q_{\mathrm{MALA}}(\theta, \theta') = \rho_{\mu_{\mathrm{MALA}}(\theta), \delta^2 M^{-1}}(\theta')$
in $[0, \infty]$. -/
noncomputable def malaProposalDensity (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ θ' : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  TauCeti.Probability.multivariateGaussianPDF (malaDriftMean M g δ θ) (δ ^ 2 • M⁻¹) θ'

/-- Definitional unfolding of `ProbabilityTheory.malaProposalDensity`. -/
theorem malaProposalDensity_def (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ θ' : EuclideanSpace ℝ ι) :
    malaProposalDensity M g δ θ θ' =
      TauCeti.Probability.multivariateGaussianPDF (malaDriftMean M g δ θ) (δ ^ 2 • M⁻¹) θ' := rfl

/-- The preconditioned MALA proposal density is finite everywhere. -/
@[simp]
theorem malaProposalDensity_ne_top (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ θ' : EuclideanSpace ℝ ι) :
    malaProposalDensity M g δ θ θ' ≠ ⊤ := TauCeti.Probability.multivariateGaussianPDF_ne_top _ _ _

/-- When $M$ is symmetric positive definite and $\delta \neq 0$, the preconditioned MALA proposal
density is strictly positive everywhere. -/
theorem malaProposalDensity_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ θ' : EuclideanSpace ℝ ι) :
    0 < malaProposalDensity M g δ θ θ' :=
  TauCeti.Probability.multivariateGaussianPDF_pos
    (hM.inv.smul (sq_pos_of_ne_zero hδ)).det_pos _ _

/-- Joint measurability of `ProbabilityTheory.malaProposalDensity` when $g$ is measurable. -/
theorem measurable_uncurry_malaProposalDensity (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    Measurable (Function.uncurry (malaProposalDensity M g δ)) := by
  let S : Matrix ι ι ℝ := δ ^ 2 • M⁻¹
  have hdiff : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p.2 - malaDriftMean M g δ p.1) :=
    measurable_snd.sub ((measurable_malaDriftMean M hg δ).comp measurable_fst)
  have hquad : Measurable (fun y : EuclideanSpace ℝ ι ↦ ⟪y, S⁻¹.toEuclideanLin y⟫) :=
    (Continuous.inner continuous_id S⁻¹.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hreal : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal (malaDriftMean M g δ p.1) S p.2) := by
    have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        TauCeti.Probability.multivariateGaussianPDFReal (malaDriftMean M g δ p.1) S p.2) =
        fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.2 - malaDriftMean M g δ p.1,
            S⁻¹.toEuclideanLin (p.2 - malaDriftMean M g δ p.1)⟫ / 2) := by
      ext p; exact congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ S) p.2
    rw [heq]; exact measurable_const.mul ((((hquad.comp hdiff).neg).div_const 2).exp)
  have heq : Function.uncurry (malaProposalDensity M g δ) = fun p ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal (malaDriftMean M g δ p.1) S p.2) := by
    ext p
    exact congrFun (TauCeti.Probability.multivariateGaussianPDF_def (malaDriftMean M g δ p.1) S) p.2
  rw [heq]; exact hreal.ennreal_ofReal

/-- Normalization of `ProbabilityTheory.malaProposalDensity` against Lebesgue measure when $M$ is
symmetric positive definite and $\delta \neq 0$. -/
theorem lintegral_malaProposalDensity {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    ∫⁻ θ', malaProposalDensity M g δ θ θ' ∂volume = 1 := by
  have hS : (δ ^ 2 • M⁻¹).PosDef := hM.inv.smul (sq_pos_of_ne_zero hδ)
  have hwd := congrArg (fun μ ↦ μ univ)
    (TauCeti.Probability.multivariateGaussian_eq_withDensity hS (malaDriftMean M g δ θ))
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hwd
  exact hwd.symm

/-- Preconditioned Metropolis-Adjusted Langevin (MALA) transition kernel
$K_{\mathrm{MALA}}(M, \psi, g, \delta) = K_{\mathrm{MH}}(\lambda_E, \psi, q_{\mathrm{MALA}})$. -/
noncomputable def malaKernel (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  mhKernel volume ψ (malaProposalDensity M g δ)

/-- Definitional unfolding of `ProbabilityTheory.malaKernel`. -/
theorem malaKernel_def (M : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    malaKernel M ψ g δ = mhKernel volume ψ (malaProposalDensity M g δ) := rfl

/-- Boltzmann preconditioned MALA transition kernel
$K^{\mathrm{Boltz}}_{\mathrm{MALA}}(M, U, g, \delta) = K_{\mathrm{MALA}}(M, \pi_U, g, \delta)$. -/
noncomputable def malaBoltzmannKernel (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) := malaKernel M (hmcBoltzmannDensity U) g δ

/-- Definitional unfolding of `ProbabilityTheory.malaBoltzmannKernel`. -/
theorem malaBoltzmannKernel_def (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    malaBoltzmannKernel M U g δ = malaKernel M (hmcBoltzmannDensity U) g δ := rfl

/-- For symmetric positive definite $M$, $\delta \neq 0$, and measurable $\psi, g$,
`ProbabilityTheory.malaKernel` is a Markov kernel. -/
theorem isMarkovKernel_malaKernel {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0)
    {ψ : EuclideanSpace ℝ ι → ℝ≥0∞} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ : Measurable ψ) (hg : Measurable g) : IsMarkovKernel (malaKernel M ψ g δ) :=
  isMarkovKernel_mhKernel volume hψ (measurable_uncurry_malaProposalDensity M hg δ)
    (lintegral_malaProposalDensity hM hδ g)

/-- Detailed balance of `ProbabilityTheory.malaKernel` with respect to `volume.withDensity ψ`. -/
theorem isReversible_malaKernel (M : Matrix ι ι ℝ) {ψ : EuclideanSpace ℝ ι → ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hψ : Measurable ψ) (hg : Measurable g)
    (hψ_top : ∀ θ, ψ θ ≠ ⊤) (δ : ℝ) :
    (malaKernel M ψ g δ).IsReversible (volume.withDensity ψ) :=
  isReversible_mhKernel volume hψ (measurable_uncurry_malaProposalDensity M hg δ) hψ_top
    (malaProposalDensity_ne_top M g δ)

/-- Stationarity of `volume.withDensity ψ` under `ProbabilityTheory.malaKernel`. -/
theorem invariant_malaKernel {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0)
    {ψ : EuclideanSpace ℝ ι → ℝ≥0∞} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ : Measurable ψ) (hg : Measurable g) (hψ_top : ∀ θ, ψ θ ≠ ⊤) :
    (malaKernel M ψ g δ).Invariant (volume.withDensity ψ) :=
  invariant_mhKernel volume hψ (measurable_uncurry_malaProposalDensity M hg δ) hψ_top
    (malaProposalDensity_ne_top M g δ) (lintegral_malaProposalDensity hM hδ g)

/-- Forward position formula for a single leapfrog step in terms of
`ProbabilityTheory.malaDriftMean`:
$(\Phi_{\delta, 1}(\theta, p))_1 = \mu_{\mathrm{MALA}}(\theta) + \delta M^{-1} p$. -/
theorem leapfrogTrajectory_one_fst_eq_malaDriftMean_add (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ p : EuclideanSpace ℝ ι) :
    (leapfrogTrajectory M g δ 1 (θ, p)).1 =
      malaDriftMean M g δ θ + δ • M⁻¹.toEuclideanLin p := by
  have hsq : δ * (δ / 2) = δ ^ 2 / 2 := by ring
  rw [leapfrogTrajectory_one, leapfrogStep_mk_fst, malaDriftMean_def, map_sub, map_smul,
    smul_sub, smul_smul, hsq]; abel

/-- Reverse drift identity for a single leapfrog step: writing
$(\theta', p') = \Phi_{\delta, 1}(\theta, p)$, one has
$\theta - \mu_{\mathrm{MALA}}(\theta') = -(\delta M^{-1} p')$. -/
theorem sub_malaDriftMean_leapfrogTrajectory_one_fst (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ p : EuclideanSpace ℝ ι) :
    θ - malaDriftMean M g δ (leapfrogTrajectory M g δ 1 (θ, p)).1 =
      -(δ • M⁻¹.toEuclideanLin (leapfrogTrajectory M g δ 1 (θ, p)).2) := by
  have hsq : δ * (δ / 2) = δ ^ 2 / 2 := by ring
  rw [leapfrogTrajectory_one, malaDriftMean_def, leapfrogStep_mk_snd, map_sub, map_smul,
    smul_sub, smul_smul, hsq, leapfrogStep_mk_fst]; abel

private lemma inv_sq_smul_inv {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0) :
    (δ ^ 2 • M⁻¹)⁻¹ = (δ ^ 2)⁻¹ • M := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hδ), one_smul,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]

private lemma inner_inv_sq_smul_inv {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0)
    (q : EuclideanSpace ℝ ι) :
    ⟪δ • M⁻¹.toEuclideanLin q, (δ ^ 2 • M⁻¹)⁻¹.toEuclideanLin (δ • M⁻¹.toEuclideanLin q)⟫ =
      ⟪q, M⁻¹.toEuclideanLin q⟫ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hlin : (δ ^ 2 • M⁻¹)⁻¹.toEuclideanLin (δ • M⁻¹.toEuclideanLin q) = δ⁻¹ • q := by
    rw [inv_sq_smul_inv hM hδ, map_smul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hmul, Matrix.toLpLin_one, LinearMap.id_apply,
      smul_smul]
    congr 1
    field_simp [hδ]
  rw [hlin, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, ← mul_assoc,
    mul_inv_cancel₀ hδ, one_mul, real_inner_comm]

/-- Acceptance-ratio equivalence between preconditioned MALA and single-step HMC: for symmetric
positive definite $M$ and $\delta \neq 0$,
$\alpha_{\mathrm{MH}}(\psi, q_{\mathrm{MALA}})(\theta, \theta') =
A_{M, \psi}((\theta, p), (\theta', p'))$ where $(\theta', p') = \Phi_{\delta, 1}(\theta, p)$. -/
theorem mhAcceptProb_malaProposalDensity_eq_hmcPhaseAcceptProb {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {δ : ℝ} (hδ : δ ≠ 0) (ψ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ p : EuclideanSpace ℝ ι) :
    mhAcceptProb ψ (malaProposalDensity M g δ) θ (leapfrogTrajectory M g δ 1 (θ, p)).1 =
      hmcPhaseAcceptProb M ψ (θ, p) (leapfrogTrajectory M g δ 1 (θ, p)) := by
  let S : Matrix ι ι ℝ := δ ^ 2 • M⁻¹
  have hdetM : 0 < M.det := hM.det_pos
  have hdetS : 0 < S.det := (hM.inv.smul (sq_pos_of_ne_zero hδ)).det_pos
  let r : ℝ := S.det ^ (-(1 : ℝ) / 2) / M.det ^ (-(1 : ℝ) / 2)
  have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos hdetS _) (Real.rpow_pos_of_pos hdetM _)
  let R : ℝ≥0∞ := ENNReal.ofReal r
  have hR_ne_zero : R ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr_pos
  have hR_ne_top : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale : ∀ (m x q : EuclideanSpace ℝ ι),
      (x - m = δ • M⁻¹.toEuclideanLin q ∨ x - m = -(δ • M⁻¹.toEuclideanLin q)) →
      TauCeti.Probability.multivariateGaussianPDF m S x =
        R * TauCeti.Probability.multivariateGaussianPDF 0 M q := fun m x q hxm ↦ by
    have hquad : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = ⟪q, M⁻¹.toEuclideanLin q⟫ := by
      rcases hxm with h | h
      · rw [h]; exact inner_inv_sq_smul_inv hM hδ q
      · rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
        exact inner_inv_sq_smul_inv hM hδ q
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S) x,
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 M) q,
      ← ENNReal.ofReal_mul hr_pos.le]
    congr 1
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) x,
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 M) q, sub_zero, hquad]
    have hpowM : M.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdetM _).ne'
    simp only [r]
    field_simp [hpowM]
  set z' := leapfrogTrajectory M g δ 1 (θ, p)
  have hfwd_q : malaProposalDensity M g δ θ z'.1 =
      R * TauCeti.Probability.multivariateGaussianPDF 0 M p :=
    hscale (malaDriftMean M g δ θ) z'.1 p <| Or.inl <| by
      rw [leapfrogTrajectory_one_fst_eq_malaDriftMean_add, add_sub_cancel_left]
  have hrev_q : malaProposalDensity M g δ z'.1 θ =
      R * TauCeti.Probability.multivariateGaussianPDF 0 M z'.2 :=
    hscale (malaDriftMean M g δ z'.1) θ z'.2 <| Or.inr <|
      sub_malaDriftMean_leapfrogTrajectory_one_fst M g δ θ p
  have hfwd : ψ θ * malaProposalDensity M g δ θ z'.1 = hmcPhaseDensity M ψ (θ, p) * R := by
    rw [hfwd_q, hmcPhaseDensity_mk]; ring
  have hrev : ψ z'.1 * malaProposalDensity M g δ z'.1 θ = hmcPhaseDensity M ψ z' * R := by
    rw [hrev_q, hmcPhaseDensity_def]; ring
  rw [mhAcceptProb_def, hmcPhaseAcceptProb_apply, targetRatioAcceptProb_def, hfwd, hrev]
  by_cases h0 : hmcPhaseDensity M ψ (θ, p) = 0
  · simp [h0]
  · have hmul0 : hmcPhaseDensity M ψ (θ, p) * R ≠ 0 := mul_ne_zero h0 hR_ne_zero
    rw [ite_eq_right hmul0, ite_eq_right h0, ENNReal.mul_div_mul_right _ _ hR_ne_zero hR_ne_top]

/-- Affine pushforward of the centered momentum Gaussian $\mathcal{N}(0, M)$ along the single-step
leapfrog position map $p \mapsto (\Phi_{\delta, 1}(\theta, p))_1$ equals the preconditioned MALA
proposal measure `volume.withDensity (malaProposalDensity M g δ θ)`. -/
theorem map_leapfrogTrajectory_one_fst_multivariateGaussian {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {δ : ℝ} (hδ : δ ≠ 0) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 M).map (fun p ↦ (leapfrogTrajectory M g δ 1 (θ, p)).1) =
      volume.withDensity (malaProposalDensity M g δ θ) := by
  have hS : (δ ^ 2 • M⁻¹).PosDef := hM.inv.smul (sq_pos_of_ne_zero hδ)
  have hfun : (fun p : EuclideanSpace ℝ ι ↦ (leapfrogTrajectory M g δ 1 (θ, p)).1) =
      fun p ↦ (δ • M⁻¹).toEuclideanLin p + malaDriftMean M g δ θ := by
    ext p
    rw [leapfrogTrajectory_one_fst_eq_malaDriftMean_add, map_smul Matrix.toEuclideanLin,
      LinearMap.smul_apply, add_comm]
  have htrans : (δ • M⁻¹).transpose = δ • M⁻¹ := by
    rw [Matrix.transpose_smul]
    congr 1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  have hcov : (δ • M⁻¹) * M * (δ • M⁻¹).transpose = δ ^ 2 • M⁻¹ := by
    rw [htrans, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), Matrix.smul_mul,
      Matrix.one_mul, smul_smul, ← sq]
  rw [hfun,
    TauCeti.Probability.map_affine_multivariateGaussian 0 hM.posSemidef (δ • M⁻¹)
      (malaDriftMean M g δ θ),
    map_zero, zero_add, hcov,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (malaDriftMean M g δ θ)]
  rfl

/-- Exact equivalence between single-step Hamiltonian Monte Carlo ($L = 1$) and preconditioned
MALA: for symmetric positive definite $M$, $\delta \neq 0$, and measurable $\psi, g$,
$K_{\mathrm{HMC}}(M, \psi, g, \delta, 1) = K_{\mathrm{MALA}}(M, \psi, g, \delta)$. -/
theorem hmcKernel_one_eq_malaKernel {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0)
    {ψ : EuclideanSpace ℝ ι → ℝ≥0∞} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψ : Measurable ψ) (hg : Measurable g) :
    hmcKernel M ψ g δ 1 = malaKernel M ψ g δ := by
  have hq : Measurable (Function.uncurry (malaProposalDensity M g δ)) :=
    measurable_uncurry_malaProposalDensity M hg δ
  have hα : Measurable (Function.uncurry (mhAcceptProb ψ (malaProposalDensity M g δ))) :=
    measurable_uncurry_mhAcceptProb hψ hq
  have : IsSFiniteKernel (proposalDensityKernel volume (malaProposalDensity M g δ)) :=
    isSFiniteKernel_proposalDensityKernel volume (malaProposalDensity_ne_top M g δ)
  ext θ B hB
  rw [hmcKernel_apply' M hψ hg δ 1 θ hB, malaKernel_def, mhKernel_def,
    acceptRejectKernel_apply' _ hα θ hB, proposalDensityKernel_apply volume hq θ]
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ (leapfrogTrajectory M g δ 1 (θ, p)).1
  have hf : Measurable f :=
    measurable_fst.comp
      ((measurable_leapfrogTrajectory M hg δ 1).comp (measurable_const.prodMk measurable_id))
  let F : EuclideanSpace ℝ ι → ℝ≥0∞ := fun θ' ↦
    B.indicator (mhAcceptProb ψ (malaProposalDensity M g δ) θ) θ' +
      B.indicator 1 θ * (1 - mhAcceptProb ψ (malaProposalDensity M g δ) θ θ')
  have hF : Measurable F :=
    (hα.of_uncurry_left.indicator hB).add
      (measurable_const.mul (measurable_const.sub hα.of_uncurry_left))
  have hcongr : (∫⁻ p, (B.indicator 1 (leapfrogTrajectory M g δ 1 (θ, p)).1 *
        hmcPhaseAcceptProb M ψ (θ, p) (leapfrogTrajectory M g δ 1 (θ, p)) +
      B.indicator 1 θ *
        (1 - hmcPhaseAcceptProb M ψ (θ, p) (leapfrogTrajectory M g δ 1 (θ, p))))
      ∂(multivariateGaussian 0 M)) = ∫⁻ p, F (f p) ∂(multivariateGaussian 0 M) :=
    lintegral_congr fun p ↦ by
      dsimp only [F, f]
      rw [← mhAcceptProb_malaProposalDensity_eq_hmcPhaseAcceptProb hM hδ ψ g θ p]
      by_cases hmem : (leapfrogTrajectory M g δ 1 (θ, p)).1 ∈ B
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul]
  rw [hcongr, ← lintegral_map hF hf,
    map_leapfrogTrajectory_one_fst_multivariateGaussian hM hδ g θ]
  dsimp only [F]
  have hsub : Measurable (fun a : EuclideanSpace ℝ ι ↦
      1 - mhAcceptProb ψ (malaProposalDensity M g δ) θ a) :=
    measurable_const.sub hα.of_uncurry_left
  rw [lintegral_add_left (hα.of_uncurry_left.indicator hB), lintegral_indicator hB,
    lintegral_const_mul _ hsub]

/-- Boltzmann specialization of single-step HMC–MALA equivalence:
$K^{\mathrm{Boltz}}_{\mathrm{HMC}}(M, U, g, \delta, 1) =
K^{\mathrm{Boltz}}_{\mathrm{MALA}}(M, U, g, \delta)$. -/
theorem hmcBoltzmannKernel_one_eq_malaBoltzmannKernel {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {δ : ℝ} (hδ : δ ≠ 0) {U : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : Measurable U) (hg : Measurable g) :
    hmcBoltzmannKernel M U g δ 1 = malaBoltzmannKernel M U g δ :=
  hmcKernel_one_eq_malaKernel hM hδ (measurable_hmcBoltzmannDensity hU) hg

end ProbabilityTheory

end PreconditionedMALA

section NondegeneracyAndHarmonicWitness

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- Strict non-degeneracy of single-step Boltzmann HMC: on every nonempty finite-dimensional
Euclidean space $\ell^2(\iota)$, for symmetric positive definite $M$, $\delta \neq 0$, and
measurable $U, g$, one has $K^{\mathrm{Boltz}}_{\mathrm{HMC}}(M, U, g, \delta, 1) \neq
\mathrm{id}$. -/
theorem hmcBoltzmannKernel_one_ne_id {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {δ : ℝ} (hδ : δ ≠ 0) {U : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : Measurable U) (hg : Measurable g) :
    hmcBoltzmannKernel M U g δ 1 ≠ Kernel.id := by
  rw [hmcBoltzmannKernel_one_eq_malaBoltzmannKernel hM hδ hU hg]
  intro hid
  let S : Set (EuclideanSpace ℝ ι) := ({0} : Set (EuclideanSpace ℝ ι))ᶜ
  have hS : MeasurableSet S := (measurableSet_singleton 0).compl
  have hπ : Measurable (hmcBoltzmannDensity U) := measurable_hmcBoltzmannDensity hU
  have hq : Measurable (Function.uncurry (malaProposalDensity M g δ)) :=
    measurable_uncurry_malaProposalDensity M hg δ
  have hα : Measurable (Function.uncurry
      (mhAcceptProb (hmcBoltzmannDensity U) (malaProposalDensity M g δ))) :=
    measurable_uncurry_mhAcceptProb hπ hq
  have : IsSFiniteKernel (proposalDensityKernel volume (malaProposalDensity M g δ)) :=
    isSFiniteKernel_proposalDensityKernel volume (malaProposalDensity_ne_top M g δ)
  have h0 := congrArg (fun κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) ↦ κ 0 S) hid
  rw [malaBoltzmannKernel_def, malaKernel_def, mhKernel_def,
    acceptRejectKernel_apply' _ hα 0 hS, proposalDensityKernel_apply volume hq 0,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hq.of_uncurry_left hα.of_uncurry_left hS,
    Kernel.id_apply, Measure.dirac_apply' 0 hS] at h0
  have hnot0 : (0 : EuclideanSpace ℝ ι) ∉ S := fun h ↦ h rfl
  rw [indicator_of_notMem hnot0, zero_mul, add_zero] at h0
  let f : EuclideanSpace ℝ ι → ℝ≥0∞ := fun θ' ↦
    malaProposalDensity M g δ 0 θ' *
      mhAcceptProb (hmcBoltzmannDensity U) (malaProposalDensity M g δ) 0 θ'
  have hf_meas : Measurable f := hq.of_uncurry_left.mul hα.of_uncurry_left
  have hf_pos : ∀ θ' : EuclideanSpace ℝ ι, 0 < f θ' := fun θ' ↦ by
    have hq0 : 0 < malaProposalDensity M g δ 0 θ' := malaProposalDensity_pos hM hδ g 0 θ'
    have hq' : 0 < malaProposalDensity M g δ θ' 0 := malaProposalDensity_pos hM hδ g θ' 0
    have hden_pos : 0 < hmcBoltzmannDensity U 0 * malaProposalDensity M g δ 0 θ' :=
      ENNReal.mul_pos (hmcBoltzmannDensity_ne_zero U 0) hq0.ne'
    have hnum_pos : 0 < hmcBoltzmannDensity U θ' * malaProposalDensity M g δ θ' 0 :=
      ENNReal.mul_pos (hmcBoltzmannDensity_ne_zero U θ') hq'.ne'
    have hden_top : hmcBoltzmannDensity U 0 * malaProposalDensity M g δ 0 θ' ≠ ⊤ :=
      ENNReal.mul_ne_top (hmcBoltzmannDensity_ne_top U 0) (malaProposalDensity_ne_top M g δ 0 θ')
    have hacc_pos : 0 < mhAcceptProb (hmcBoltzmannDensity U) (malaProposalDensity M g δ) 0 θ' := by
      rw [mhAcceptProb_of_mul_ne_zero hden_pos.ne']
      exact lt_min zero_lt_one (ENNReal.div_pos hnum_pos.ne' hden_top)
    exact ENNReal.mul_pos hq0.ne' hacc_pos.ne'
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ ι)) S := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hne : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
      intro h
      have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h
      simp at hi
    exact isClosed_singleton.isOpen_compl.measure_pos volume ⟨EuclideanSpace.single i 1, hne⟩
  have hzero : ∀ᵐ θ' ∂volume, θ' ∈ S → f θ' = 0 := (setLIntegral_eq_zero_iff hS hf_meas).mp h0
  have hS0 : (volume : Measure (EuclideanSpace ℝ ι)) S = 0 := by
    have heq : {θ' : EuclideanSpace ℝ ι | ¬ (θ' ∈ S → f θ' = 0)} = S := by
      ext θ'; simp [(hf_pos θ').ne']
    rw [← heq]
    exact ae_iff.mp hzero
  exact hvol_pos.ne' hS0

/-- Measurability of the isotropic harmonic potential `ProbabilityTheory.hmcHarmonicPotential`. -/
theorem measurable_hmcHarmonicPotential {ι : Type*} [Fintype ι] :
    Measurable (hmcHarmonicPotential (ι := ι)) :=
  (continuous_const.mul (continuous_norm.pow 2)).measurable

/-- Planar harmonic oscillator HMC–MALA identity on `EuclideanSpace ℝ (Fin 2)` with identity mass
matrix $I_2$, potential `ProbabilityTheory.hmcHarmonicPotential`, gradient $\mathrm{id}$, step size
$\delta = 1$, and $L = 1$. -/
theorem hmcBoltzmannKernel_harmonic_eq_malaBoltzmannKernel :
    hmcBoltzmannKernel (1 : Matrix (Fin 2) (Fin 2) ℝ) hmcHarmonicPotential id 1 1 =
      malaBoltzmannKernel (1 : Matrix (Fin 2) (Fin 2) ℝ) hmcHarmonicPotential id 1 :=
  hmcBoltzmannKernel_one_eq_malaBoltzmannKernel Matrix.PosDef.one one_ne_zero
    measurable_hmcHarmonicPotential measurable_id

/-- Non-degeneracy witness for single-step Boltzmann HMC on the planar harmonic oscillator
`(1, hmcHarmonicPotential)` over `EuclideanSpace ℝ (Fin 2)`. -/
theorem hmcBoltzmannKernel_harmonic_ne_id :
    hmcBoltzmannKernel (1 : Matrix (Fin 2) (Fin 2) ℝ) hmcHarmonicPotential id 1 1 ≠ Kernel.id :=
  hmcBoltzmannKernel_one_ne_id Matrix.PosDef.one one_ne_zero
    measurable_hmcHarmonicPotential measurable_id

end ProbabilityTheory

end NondegeneracyAndHarmonicWitness
