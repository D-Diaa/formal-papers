module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LandauDampingWitnesses
public import PaperLib.Analysis.NonlinearKineticDecoupling.PhaseSpaceMixing
public import PaperLib.Analysis.NonlinearKineticDecoupling.VillaniGuoCutoff
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.NonlinearKineticDecoupling.GuoTheorem
import PaperLib.Analysis.NonlinearKineticDecoupling.LandauDampingWeighted
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! # Mouhot–Villani Nonlinear Landau Damping and Villani–Guo Collisional Hypocoercivity
Canonical formalization of Mouhot–Villani / Bedrossian–Masmoudi–Mouhot nonlinear Landau damping
in Gevrey classes for periodic Vlasov–Poisson and Villani–Guo collisional hypocoercivity for
the periodic hard-potential Grad Boltzmann equation, with (under standard Lean axioms) conditional
reductions,
`@[megatheorem_corollary]` consequences, base-case witnesses, and sharpness counterexamples.

## Main declarations
- **Mouhot–Villani predicates, `megatheorem`, & corollaries**: `IsMouhotVillaniEquilibrium`,
  `IsMouhotVillaniInitialPerturbation`, `IsSmoothVlasovPoissonSolution`,
  `IsMouhotVillaniSolutionOutcome`, `asymptoticVelocityDist`,
  `mouhotVillani_nonlinear_landau_damping`, `electricEnergy_decay_of_mouhotVillani_landau_damping`,
  `kineticEnergy_convergence_of_mouhotVillani_landau_damping`,
  `weakPhaseSpaceRelaxation_of_mouhotVillani_landau_damping`,
  `casimir_conservation_sq_of_mouhotVillani_landau_damping`,
  `casimir_conservation_of_mouhotVillani_landau_damping`.
- **Villani–Guo predicates, `megatheorem`, & corollaries**: `gradCutoffKernel`,
  `IsGradCutoffProfile`, `IsVillaniGuoInitialPerturbation`, `IsPeriodicBoltzmannSolution`,
  `villaniGuo_boltzmann_hypocoercivity`, `villaniGuo_boltzmann_l2_relaxation_to_maxwellian`,
  `villaniGuo_boltzmann_sobolev_decay_to_zero`.
- **Witnesses (under standard Lean axioms) & counterexamples**:
  `isMouhotVillaniEquilibrium_standardMaxwellian`,
  `isMouhotVillaniEquilibrium_standardMaxwellian_of_nu`,
  `not_isMouhotVillaniEquilibrium_twoStream`,
  `not_isMouhotVillaniInitialPerturbation_indicator_zero`,
  `isVillaniGuoInitialPerturbation_vgCosPerturbation`,
  `not_tendsto_phaseSobolevNorm_boltzmannScaledMaxwellian`. -/

@[expose] public section

open Complex Real FourierTransform Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Mouhot–Villani Nonlinear Landau Damping Predicates -/
section MouhotVillaniPredicates
/-- Admissible Penrose-stable Gevrey equilibrium $f^0 \in L^1(\mathbb{R}^d) \cap C^\infty$
of unit mass with fourth and velocity-localized moments, unweighted and velocity-weighted
Gevrey-$(\lambda_0, \mu_0; \nu)$ Fourier decay, and Penrose linear stability. -/
def IsMouhotVillaniEquilibrium {d : ℕ} (lam₀ mu₀ nu : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ v, 0 ≤ f₀ v) ∧ Integrable f₀ volume ∧ ContDiff ℝ ∞ f₀ ∧ (∫ v, f₀ v) = 1 ∧
    Integrable (fun v ↦ (1 + ‖v‖ ^ 2) ^ 2 * f₀ v) volume ∧
    Integrable (fun v ↦ ‖v‖ ^ (2 * (d / 4 + 1)) * f₀ v) volume ∧
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 (fun v ↦ (f₀ v : ℂ)) η‖ ^ 2 * Real.exp (2 * lam₀ * ‖η‖ ^ nu) *
        (1 + ‖η‖ ^ 2) ^ mu₀) volume ∧
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * (d / 4 + 1)) * f₀ v : ℝ) : ℂ)) η‖ ^ 2 *
        Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀) volume ∧
    PenroseLinearlyStable f₀
/-- Admissible smooth velocity-weighted Gevrey-$(\lambda_0, \mu_0; \nu)$ initial perturbation
$h_{\mathrm{in}}$ of size $\le \varepsilon$ around $f^0$ on $\mathbb{T}^d \times \mathbb{R}^d$
with non-negative total initial density, zero net perturbation mass, and finite kinetic energy. -/
def IsMouhotVillaniInitialPerturbation {d : ℕ} (lam₀ mu₀ nu ε : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x v, 0 ≤ f₀ v + hIn x v) ∧
    (∀ x₀, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      hIn (x₀ + toUnitAddTorus p.1) p.2)) ∧
    MemGevreySobolev lam₀ mu₀ nu (fun x v ↦ (hIn x v : ℂ)) ∧
    MemGevreySobolev lam₀ mu₀ nu (fun x v ↦ ((‖v‖ ^ (2 * (d / 4 + 1)) * hIn x v : ℝ) : ℂ)) ∧
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), hIn p.1 p.2) = 0 ∧
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * (f₀ p.2 + hIn p.1 p.2)) (volume.prod volume) ∧
    gevreySobolevNorm lam₀ mu₀ nu (fun x v ↦ (hIn x v : ℂ)) ≤ ε ∧
    gevreySobolevNorm lam₀ mu₀ nu
      (fun x v ↦ ((‖v‖ ^ (2 * (d / 4 + 1)) * hIn x v : ℝ) : ℂ)) ≤ ε
/-- Smooth global classical solution predicate $f \in C^\infty(\mathbb{R} \times \mathbb{T}^d \times
\mathbb{R}^d)$ for the periodic repulsive Vlasov–Poisson system. -/
def IsSmoothVlasovPoissonSolution {d : ℕ}
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsVlasovPoissonSolution f ∧ ∀ x₀, ContDiff ℝ ∞
    (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t (x₀ + toUnitAddTorus u) v)
/-- Nonlinear Landau damping solution outcome predicate for $(f, g_{+\infty}, g_{-\infty})$
associated with $(f^0, h_{\mathrm{in}})$: unique global $C^\infty$ Vlasov–Poisson evolution
conserving total energy, stretched-exponential Gevrey gliding convergence to $g_{\pm\infty}$,
and stretched-exponential Sobolev decay of $\rho[f]$ and $E[f]$. -/
def IsMouhotVillaniSolutionOutcome {d : ℕ} (lam' mu₀ nu ε C : ℝ) (Cr : ℕ → ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (gPlus gMinus : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSmoothVlasovPoissonSolution f ∧ f 0 = (fun x v ↦ f₀ v + hIn x v) ∧
    (∀ f', IsSmoothVlasovPoissonSolution f' → f' 0 = (fun x v ↦ f₀ v + hIn x v) → f' = f) ∧
    (∀ t, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * f t p.1 p.2) (volume.prod volume)) ∧
    (∀ t, landauDampingTotalEnergy f t = landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v)) ∧
    (∀ x v, 0 ≤ gPlus x v) ∧ (∀ x v, 0 ≤ gMinus x v) ∧
    Continuous (Function.uncurry gPlus) ∧ Continuous (Function.uncurry gMinus) ∧
    MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((gPlus x v - f₀ v : ℝ) : ℂ)) ∧
    gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((gPlus x v - f₀ v : ℝ) : ℂ)) ≤ C * ε ∧
    MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((gMinus x v - f₀ v : ℝ) : ℂ)) ∧
    gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((gMinus x v - f₀ v : ℝ) : ℂ)) ≤ C * ε ∧
    (∀ t ≥ 0,
      MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ)) ∧
      gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ)) ≤
        C * ε * Real.exp (-lam' * (1 + |t|) ^ nu)) ∧
    (∀ t ≤ 0,
      MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gMinus x v : ℝ) : ℂ)) ∧
      gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gMinus x v : ℝ) : ℂ)) ≤
        C * ε * Real.exp (-lam' * (1 + |t|) ^ nu)) ∧
    (∀ g', Continuous (Function.uncurry g') →
      (∀ t ≥ 0,
        MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) →
      Tendsto (fun t : ℝ ↦ gevreySobolevNorm lam' mu₀ nu
        (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) atTop (nhds 0) → g' = gPlus) ∧
    (∀ g', Continuous (Function.uncurry g') →
      (∀ t ≤ 0,
        MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) →
      Tendsto (fun t : ℝ ↦ gevreySobolevNorm lam' mu₀ nu
        (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) atBot (nhds 0) → g' = gMinus) ∧
    ∀ (r : ℕ) (t : ℝ),
      LandauDampingMemTorusSobolev (r : ℝ) (vlasovChargeFluctuation f t) ∧
      LandauDampingMemVecSobolev ((r : ℝ) + 1) (vlasovElectricField f t) ∧
      landauDampingTorusSobolevNorm (r : ℝ) (vlasovChargeFluctuation f t) +
          landauDampingVecSobolevNorm ((r : ℝ) + 1) (vlasovElectricField f t) ≤
        Cr r * ε * Real.exp (-lam' * (1 + |t|) ^ nu)
/-- Spatial-mean asymptotic velocity distribution $f_\infty(v) = \int_{\mathbb{T}^d}
g_\infty(x, v) \, dx$. -/
noncomputable def asymptoticVelocityDist {d : ℕ}
    (gInf : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), gInf x v
variable {d : ℕ} {lam₀ lam' mu₀ nu ε C : ℝ} {Cr : ℕ → ℝ}
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {gPlus gMinus : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Definitional characterization of `IsMouhotVillaniEquilibrium` in terms of non-negativity,
integrability, smoothness, unit mass, fourth velocity moment, Gevrey–Fourier integrability, and
Penrose linear stability. -/
@[grind =]
lemma isMouhotVillaniEquilibrium_iff :
    IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀ ↔
      (∀ v, 0 ≤ f₀ v) ∧ Integrable f₀ volume ∧ ContDiff ℝ ∞ f₀ ∧ (∫ v, f₀ v) = 1 ∧
        Integrable (fun v ↦ (1 + ‖v‖ ^ 2) ^ 2 * f₀ v) volume ∧
        Integrable (fun v ↦ ‖v‖ ^ (2 * (d / 4 + 1)) * f₀ v) volume ∧
        Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
          ‖𝓕 (fun v ↦ (f₀ v : ℂ)) η‖ ^ 2 * Real.exp (2 * lam₀ * ‖η‖ ^ nu) *
            (1 + ‖η‖ ^ 2) ^ mu₀) volume ∧
        Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
          ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * (d / 4 + 1)) * f₀ v : ℝ) : ℂ)) η‖ ^ 2 *
            Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀) volume ∧
        PenroseLinearlyStable f₀ := Iff.rfl
/-- Extracts $L^1(\mathbb{R}^d)$ integrability from `IsMouhotVillaniEquilibrium`. -/
lemma IsMouhotVillaniEquilibrium.integrable (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀) :
    Integrable f₀ volume := hf₀.2.1
/-- Extracts weighted Gevrey–Fourier integrability from `IsMouhotVillaniEquilibrium`. -/
lemma IsMouhotVillaniEquilibrium.integrable_gevreyFourier
    (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 (fun v ↦ (f₀ v : ℂ)) η‖ ^ 2 *
      Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀) volume := hf₀.2.2.2.2.2.2.1
/-- Extracts `PenroseLinearlyStable` from `IsMouhotVillaniEquilibrium`. -/
lemma IsMouhotVillaniEquilibrium.penroseLinearlyStable
    (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀) :
    PenroseLinearlyStable f₀ := hf₀.2.2.2.2.2.2.2.2
/-- Definitional characterization of `IsMouhotVillaniInitialPerturbation` in terms of density
non-negativity, Gevrey–Sobolev regularity, zero net mass, finite second velocity moment, and
Gevrey–Sobolev norm bound $\le \varepsilon$. -/
@[grind =]
lemma isMouhotVillaniInitialPerturbation_iff :
    IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε f₀ hIn ↔
      (∀ x v, 0 ≤ f₀ v + hIn x v) ∧
        (∀ x₀, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          hIn (x₀ + toUnitAddTorus p.1) p.2)) ∧
        MemGevreySobolev lam₀ mu₀ nu (fun x v ↦ (hIn x v : ℂ)) ∧
        MemGevreySobolev lam₀ mu₀ nu (fun x v ↦ ((‖v‖ ^ (2 * (d / 4 + 1)) * hIn x v : ℝ) : ℂ)) ∧
        (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), hIn p.1 p.2) = 0 ∧
        Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖p.2‖ ^ 2) * (f₀ p.2 + hIn p.1 p.2)) (volume.prod volume) ∧
        gevreySobolevNorm lam₀ mu₀ nu (fun x v ↦ (hIn x v : ℂ)) ≤ ε ∧
        gevreySobolevNorm lam₀ mu₀ nu
          (fun x v ↦ ((‖v‖ ^ (2 * (d / 4 + 1)) * hIn x v : ℝ) : ℂ)) ≤ ε := Iff.rfl
/-- Extracts `MemGevreySobolev` from `IsMouhotVillaniInitialPerturbation`. -/
lemma IsMouhotVillaniInitialPerturbation.memGevreySobolev
    (hhIn : IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε f₀ hIn) :
    MemGevreySobolev lam₀ mu₀ nu (fun x v ↦ (hIn x v : ℂ)) := hhIn.2.2.1
/-- Extracts $\iint h_{\mathrm{in}} = 0$ from `IsMouhotVillaniInitialPerturbation`. -/
lemma IsMouhotVillaniInitialPerturbation.integral_eq_zero
    (hhIn : IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε f₀ hIn) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), hIn p.1 p.2) = 0 := hhIn.2.2.2.2.1
/-- Definitional characterization of `IsSmoothVlasovPoissonSolution` as a Vlasov–Poisson solution
whose spatial lifts to $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d$ are $C^\infty$. -/
@[grind =]
lemma isSmoothVlasovPoissonSolution_iff :
    IsSmoothVlasovPoissonSolution f ↔ IsVlasovPoissonSolution f ∧ ∀ x₀, ContDiff ℝ ∞
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f t (x₀ + toUnitAddTorus u) v) := Iff.rfl
/-- Extracts the underlying `IsVlasovPoissonSolution` from `IsSmoothVlasovPoissonSolution`. -/
lemma IsSmoothVlasovPoissonSolution.isVlasovPoissonSolution
    (hf : IsSmoothVlasovPoissonSolution f) : IsVlasovPoissonSolution f := hf.1
/-- Extracts $C^\infty$ lifted regularity from `IsSmoothVlasovPoissonSolution`. -/
lemma IsSmoothVlasovPoissonSolution.contDiff (hf : IsSmoothVlasovPoissonSolution f) :
    ∀ x₀, ContDiff ℝ ∞
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f t (x₀ + toUnitAddTorus u) v) := hf.2
/-- Definitional characterization of `IsMouhotVillaniSolutionOutcome` expanding global smooth
existence and uniqueness, total energy conservation, Gevrey gliding convergence to
$g_{\pm\infty}$, and stretched-exponential Sobolev decay of $\rho[f]$ and $E[f]$. -/
@[grind =]
lemma isMouhotVillaniSolutionOutcome_iff :
    IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus ↔
      IsSmoothVlasovPoissonSolution f ∧ f 0 = (fun x v ↦ f₀ v + hIn x v) ∧
        (∀ f', IsSmoothVlasovPoissonSolution f' → f' 0 = (fun x v ↦ f₀ v + hIn x v) → f' = f) ∧
        (∀ t, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖p.2‖ ^ 2 * f t p.1 p.2) (volume.prod volume)) ∧
        (∀ t, landauDampingTotalEnergy f t =
          landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v)) ∧
        (∀ x v, 0 ≤ gPlus x v) ∧ (∀ x v, 0 ≤ gMinus x v) ∧
        Continuous (Function.uncurry gPlus) ∧ Continuous (Function.uncurry gMinus) ∧
        MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((gPlus x v - f₀ v : ℝ) : ℂ)) ∧
        gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((gPlus x v - f₀ v : ℝ) : ℂ)) ≤ C * ε ∧
        MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((gMinus x v - f₀ v : ℝ) : ℂ)) ∧
        gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((gMinus x v - f₀ v : ℝ) : ℂ)) ≤ C * ε ∧
        (∀ t ≥ 0,
          MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ)) ∧
          gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ))
            ≤ C * ε * Real.exp (-lam' * (1 + |t|) ^ nu)) ∧
        (∀ t ≤ 0,
          MemGevreySobolev lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gMinus x v : ℝ) : ℂ)) ∧
          gevreySobolevNorm lam' mu₀ nu (fun x v ↦ ((glidingProfile f t x v - gMinus x v : ℝ) : ℂ))
            ≤ C * ε * Real.exp (-lam' * (1 + |t|) ^ nu)) ∧
        (∀ g', Continuous (Function.uncurry g') →
          (∀ t ≥ 0, MemGevreySobolev lam' mu₀ nu
            (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) →
          Tendsto (fun t : ℝ ↦ gevreySobolevNorm lam' mu₀ nu
            (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) atTop (nhds 0) →
          g' = gPlus) ∧
        (∀ g', Continuous (Function.uncurry g') →
          (∀ t ≤ 0, MemGevreySobolev lam' mu₀ nu
            (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) →
          Tendsto (fun t : ℝ ↦ gevreySobolevNorm lam' mu₀ nu
            (fun x v ↦ ((glidingProfile f t x v - g' x v : ℝ) : ℂ))) atBot (nhds 0) →
          g' = gMinus) ∧
        ∀ (r : ℕ) (t : ℝ),
          LandauDampingMemTorusSobolev (r : ℝ) (vlasovChargeFluctuation f t) ∧
          LandauDampingMemVecSobolev ((r : ℝ) + 1) (vlasovElectricField f t) ∧
          landauDampingTorusSobolevNorm (r : ℝ) (vlasovChargeFluctuation f t) +
              landauDampingVecSobolevNorm ((r : ℝ) + 1) (vlasovElectricField f t) ≤
            Cr r * ε * Real.exp (-lam' * (1 + |t|) ^ nu) := Iff.rfl
/-- Extracts `IsSmoothVlasovPoissonSolution` from `IsMouhotVillaniSolutionOutcome`. -/
lemma IsMouhotVillaniSolutionOutcome.smoothSol :
    IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus →
      IsSmoothVlasovPoissonSolution f := fun ⟨h, _⟩ ↦ h
/-- Extracts $f(0) = f^0 + h_{\mathrm{in}}$ from `IsMouhotVillaniSolutionOutcome`. -/
lemma IsMouhotVillaniSolutionOutcome.sol_zero :
    IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus →
      f 0 = fun x v ↦ f₀ v + hIn x v := fun ⟨_, h, _⟩ ↦ h
/-- Extracts total energy conservation from `IsMouhotVillaniSolutionOutcome`. -/
lemma IsMouhotVillaniSolutionOutcome.totalEnergy_eq :
    IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus → ∀ t,
      landauDampingTotalEnergy f t = landauDampingInitialEnergy fun x v ↦ f₀ v + hIn x v :=
  fun ⟨_, _, _, _, h, _⟩ ↦ h
/-- Extracts Sobolev decay of $\rho[f]$ and $E[f]$ from `IsMouhotVillaniSolutionOutcome`. -/
lemma IsMouhotVillaniSolutionOutcome.density_field_decay :
    IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus →
      ∀ (r : ℕ) (t : ℝ),
        landauDampingTorusSobolevNorm (r : ℝ) (vlasovChargeFluctuation f t) +
            landauDampingVecSobolevNorm ((r : ℝ) + 1) (vlasovElectricField f t) ≤
          Cr r * ε * Real.exp (-lam' * (1 + |t|) ^ nu)
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩, r, t => (h r t).2.2
/-- Pointwise spatial-mean evaluation formula for `asymptoticVelocityDist`. -/
@[simp, grind =]
lemma asymptoticVelocityDist_apply (gInf : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    asymptoticVelocityDist gInf v = ∫ x : UnitAddTorus (Fin d), gInf x v := rfl
end MouhotVillaniPredicates

/-! ### Section 3: standard Lean axioms Conditional Reductions for Landau Damping and
Hypocoercivity -/

section StandardAxiomsReductions
variable {d : ℕ} {lam₀ lam' mu₀ nu ε C : ℝ} {Cr : ℕ → ℝ}
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {gPlus gMinus : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Parseval Fourier-series identity for the electrostatic energy of any
`IsMouhotVillaniSolutionOutcome`. -/
theorem electricEnergy_eq_tsum_of_isMouhotVillaniSolutionOutcome
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus) (t : ℝ) :
    electricEnergy f t = (8 * Real.pi ^ 2)⁻¹ * ∑' k : Fin d → ℤ,
      if k = 0 then 0
      else ‖torusSpatialMode (vlasovChargeFluctuation f t) k‖ ^ 2 / ‖intModeToEuclid k‖ ^ 2 :=
  electricEnergy_eq_tsum_of_isVlasovPoissonSolution hO.smoothSol.isVlasovPoissonSolution t

/-- Stretched-exponential electrostatic energy bound
$\mathcal{E}_{\mathrm{elec}}(t) \le \frac{1}{2} C_0^2 \varepsilon^2 e^{-2\lambda' (1 + |t|)^\nu}$
for any `IsMouhotVillaniSolutionOutcome`. -/
theorem electricEnergy_le_of_isMouhotVillaniSolutionOutcome
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus) (t : ℝ) :
    electricEnergy f t ≤
      (1 / 2) * Cr 0 ^ 2 * ε ^ 2 * Real.exp (-2 * lam' * (1 + |t|) ^ nu) := by
  obtain ⟨hsmooth, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfield⟩ := hO
  have h1 := electricEnergy_le_half_sq_vecSobolevNorm hsmooth.isVlasovPoissonSolution
    (r := (0 : ℕ) + 1) (by positivity) t (hfield 0 t).2.1
  have hdec := (hfield 0 t).2.2
  have hρ : 0 ≤ landauDampingTorusSobolevNorm (0 : ℕ) (vlasovChargeFluctuation f t) :=
    ENNReal.toReal_nonneg
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg
    (by linarith : landauDampingVecSobolevNorm ((0 : ℕ) + 1) (vlasovElectricField f t) ≤
      Cr 0 * ε * Real.exp (-lam' * (1 + |t|) ^ nu)) 2
  rw [show (Cr 0 * ε * Real.exp (-lam' * (1 + |t|) ^ nu)) ^ 2 =
      Cr 0 ^ 2 * ε ^ 2 * Real.exp (-2 * lam' * (1 + |t|) ^ nu) by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring] at hsq
  exact h1.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))

/-- Stretched-exponential kinetic energy convergence
$\bigl\lvert \frac{1}{2} \iint \lVert v \rVert^2 f(t) \, dx \, dv - \mathcal{H}[f_{\mathrm{in}}]
\bigr\rvert \le \frac{1}{2} C_0^2 \varepsilon^2 e^{-2\lambda' (1 + |t|)^\nu}$ for any
`IsMouhotVillaniSolutionOutcome`. -/
theorem kineticEnergy_sub_initialEnergy_le_of_isMouhotVillaniSolutionOutcome
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus) (t : ℝ) :
    |landauDampingKineticEnergy f t - landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v)| ≤
      (1 / 2) * Cr 0 ^ 2 * ε ^ 2 * Real.exp (-2 * lam' * (1 + |t|) ^ nu) := by
  have htot : landauDampingKineticEnergy f t + electricEnergy f t =
      landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v) := by
    simpa [landauDampingTotalEnergy_apply] using hO.totalEnergy_eq t
  have hnn : 0 ≤ electricEnergy f t :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [show landauDampingKineticEnergy f t -
      landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v) = -electricEnergy f t by linarith,
    abs_neg, abs_of_nonneg hnn]
  exact electricEnergy_le_of_isMouhotVillaniSolutionOutcome hO t

private lemma memGevreySobolev_equilibrium (hlam' : lam' ≤ lam₀)
    (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀) :
    MemGevreySobolev lam' mu₀ nu (fun (_x : UnitAddTorus (Fin d)) v ↦ (f₀ v : ℂ)) := by
  have hint : Integrable (Function.uncurry fun (_x : UnitAddTorus (Fin d)) v ↦ (f₀ v : ℂ))
      (volume.prod volume) :=
    ((hf₀.integrable.ofReal).comp_snd volume).congr (.of_forall fun _ ↦ rfl)
  refine ⟨hint, ?_⟩
  have hmode : ∀ k η, phaseFourierTransform (fun (_x : UnitAddTorus (Fin d)) v ↦ (f₀ v : ℂ)) k η =
      if k = 0 then 𝓕 (fun v ↦ (f₀ v : ℂ)) η else 0 := fun k η ↦ by
    rw [congr_fun (phaseFourierTransform_eq_fourier hint k) η]
    by_cases hk : k = 0
    · subst hk; simp [UnitAddTorus.mFourier_zero]
    · simp only [hk, ↓reduceIte]
      rw [show (fun v ↦ ∫ x : UnitAddTorus (Fin d), (f₀ v : ℂ) * UnitAddTorus.mFourier (-k) x) = 0
        by ext v; simp [integral_const_mul, integral_mFourier_eq, hk], Real.fourier_eq]; simp
  rw [gevreySobolevENorm_def]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hterm : ∀ k : Fin d → ℤ,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
        (‖phaseFourierTransform (fun _x v ↦ (f₀ v : ℂ)) k η‖ ^ 2 *
          Real.exp (2 * lam' * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
          (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu₀)) =
      if k = 0 then ∫⁻ η, ENNReal.ofReal (‖𝓕 (fun v ↦ (f₀ v : ℂ)) η‖ ^ 2 *
        Real.exp (2 * lam' * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀) else 0 := fun k ↦ by
    simp_rw [hmode k]; by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  simp_rw [hterm]; rw [tsum_ite_eq]
  have hfin := hf₀.integrable_gevreyFourier.2
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)] at hfin
  refine (lt_of_le_of_lt (lintegral_mono fun η ↦ ENNReal.ofReal_le_ofReal ?_) hfin).ne
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg η) nu)))
    (sq_nonneg _)) (by positivity)

private lemma surjective_toUnitAddTorus (d : ℕ) : Function.Surjective (@toUnitAddTorus d) :=
  fun x ↦ by
    choose y hy using fun i ↦ QuotientAddGroup.mk_surjective (x i)
    exact ⟨(PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm y, funext hy⟩

private lemma continuous_uncurry_smoothSol (hf : IsSmoothVlasovPoissonSolution f) :
    Continuous fun (⟨t, x, v⟩ : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t x v := by
  let q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun ⟨t, u, v⟩ ↦ (t, toUnitAddTorus u, v)
  have hoT : IsOpenMap (@toUnitAddTorus d) :=
    (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (by simp [QuotientAddGroup.mk_surjective])).comp
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toHomeomorph.isOpenMap
  have hq : Topology.IsQuotientMap q :=
    (IsOpenMap.id.prodMap (hoT.prodMap IsOpenMap.id)).isQuotientMap
      (continuous_fst.prodMk ((continuous_toUnitAddTorus.comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))
      (Function.surjective_id.prodMap
        ((surjective_toUnitAddTorus d).prodMap Function.surjective_id))
  rw [hq.continuous_iff]; simpa [Function.comp_def, q] using (hf.contDiff 0).continuous

private lemma continuous_freeStreaming_of_continuous {α : Type*} [TopologicalSpace α]
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → α}
    (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (Function.uncurry (freeStreaming g t)) :=
  hg.comp ((continuous_fst.sub (continuous_toUnitAddTorus.comp
    ((continuous_const (y := t)).smul continuous_snd))).prodMk continuous_snd)

private lemma integral_spatial_mean_mul_conj {lam : ℝ} (hlam : 0 ≤ lam)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcg : Continuous (Function.uncurry g)) (hcφ : Continuous (Function.uncurry φ))
    (hg : MemGevreySobolev lam 0 nu (fun x v ↦ (g x v : ℂ)))
    (hφ : MemGevreySobolev lam 0 nu φ) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫ y : UnitAddTorus (Fin d), (g y p.2 : ℂ)) * starRingEnd ℂ (φ p.1 p.2)
          ∂(volume.prod volume)) =
      ∫ v : EuclideanSpace ℝ (Fin d), (asymptoticVelocityDist g v : ℂ) *
        ∫ x : UnitAddTorus (Fin d), starRingEnd ℂ (φ x v) := by
  have hm_mean : MemLp (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∫ x : UnitAddTorus (Fin d), (g x p.2 : ℂ)) 2 (volume.prod volume) :=
    (memLp_torusMode_of_memGevrey le_rfl zero_lt_one (memGevreySobolev_zero_one hlam hg) 0).comp_snd
      volume |>.ae_eq (.of_forall fun _ ↦ by simp [UnitAddTorus.mFourier_zero])
  have hm_φ := (Complex.conjCLE.toContinuousLinearMap).comp_memLp'
    (memLp_uncurry_of_memGevrey le_rfl zero_lt_one hcφ (memGevreySobolev_zero_one hlam hφ))
  have hint_m : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (∫ y : UnitAddTorus (Fin d), (g y p.2 : ℂ)) * starRingEnd ℂ (φ p.1 p.2))
      (volume.prod volume) := (hm_φ.integrable_mul hm_mean).congr (.of_forall fun _ ↦ mul_comm _ _)
  rw [integral_prod_symm _ hint_m]; refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only; rw [integral_const_mul, asymptoticVelocityDist_apply]; congr 1
  simpa using Complex.ofRealCLM.integral_comp_comm (Continuous.integrable_of_hasCompactSupport
    (μ := volume) (hcg.comp (Continuous.prodMk_left v)) (HasCompactSupport.of_compactSpace _))

/-- Quantitative weak phase-space relaxation for any `IsMouhotVillaniSolutionOutcome` against
every continuous Gevrey observable $\varphi \in \mathcal{F}^{\lambda', 0; \nu}$ ($t \ge 0$). -/
theorem weakPhaseSpaceRelaxation_of_isMouhotVillaniSolutionOutcome
    (hlam'₁ : 0 ≤ lam') (hlam'₂ : lam' ≤ lam₀) (hmu₀ : 0 ≤ mu₀) (hnu₁ : 0 < nu) (hnu₂ : nu ≤ 1)
    (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀)
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcφ : Continuous (Function.uncurry φ)) (hφ : MemGevreySobolev lam' 0 nu φ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (f t p.1 p.2 : ℂ) * starRingEnd ℂ (φ p.1 p.2) ∂(volume.prod volume)) -
      ∫ v : EuclideanSpace ℝ (Fin d), (asymptoticVelocityDist gPlus v : ℂ) *
        ∫ x : UnitAddTorus (Fin d), starRingEnd ℂ (φ x v)‖ ≤
      (C * ε + gevreySobolevNorm lam' 0 nu (fun x v ↦ (gPlus x v : ℂ))) *
        gevreySobolevNorm lam' 0 nu φ * Real.exp (-lam' * (1 + t) ^ nu) := by
  obtain ⟨hsmooth, _, _, _, _, _, _, hcgP, _, hgevP, _, _, _, hpos_dec, _⟩ := hO
  have hc_gl : Continuous (Function.uncurry (glidingProfile f t)) :=
    (continuous_uncurry_smoothSol hsmooth).comp (continuous_const.prodMk
      ((continuous_fst.add (continuous_toUnitAddTorus.comp
        ((continuous_const (y := t)).smul continuous_snd))).prodMk continuous_snd))
  have hcδ : Continuous (Function.uncurry fun x v ↦
      ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hc_gl.sub hcgP)
  have hcposC : Continuous (Function.uncurry fun x v ↦ (gPlus x v : ℂ)) :=
    Complex.continuous_ofReal.comp hcgP
  have hδ := memGevreySobolev_mono_mu hmu₀ (hpos_dec t ht).1
  have hδ_le : gevreySobolevNorm lam' 0 nu
      (fun x v ↦ ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ)) ≤
        C * ε * Real.exp (-lam' * (1 + t) ^ nu) :=
    (gevreySobolevNorm_mono_mu hmu₀ (hpos_dec t ht).1).trans
      (by simpa [abs_of_nonneg ht] using (hpos_dec t ht).2)
  have hpos : MemGevreySobolev lam' 0 nu (fun x v ↦ (gPlus x v : ℂ)) :=
    (show (fun x v ↦ (gPlus x v : ℂ)) = fun x v ↦ ((gPlus x v - f₀ v : ℝ) : ℂ) + (f₀ v : ℂ) by
      ext x v; push_cast; ring) ▸ memGevreySobolev_zero_add hnu₁
        (memGevreySobolev_mono_mu hmu₀ hgevP)
        (memGevreySobolev_mono_mu hmu₀ (memGevreySobolev_equilibrium hlam'₂ hf₀))
  have hi1 := integrable_phaseSpace_mul_conj_of_memGevrey le_rfl hlam'₁ hnu₁
    (continuous_freeStreaming_of_continuous hcδ t) hcφ
    (memGevreySobolev_zero_freeStreaming hlam'₁ hδ t) hφ
  have hi2 := integrable_phaseSpace_mul_conj_of_memGevrey le_rfl hlam'₁ hnu₁
    (continuous_freeStreaming_of_continuous hcposC t) hcφ
    (memGevreySobolev_zero_freeStreaming hlam'₁ hpos t) hφ
  have hdecomp : (∫ p, (f t p.1 p.2 : ℂ) * starRingEnd ℂ (φ p.1 p.2) ∂(volume.prod volume)) =
      (∫ p, freeStreaming (fun x v ↦ ((glidingProfile f t x v - gPlus x v : ℝ) : ℂ)) t p.1 p.2 *
          starRingEnd ℂ (φ p.1 p.2) ∂(volume.prod volume)) +
        ∫ p, freeStreaming (fun x v ↦ (gPlus x v : ℂ)) t p.1 p.2 *
          starRingEnd ℂ (φ p.1 p.2) ∂(volume.prod volume) := by
    rw [← integral_add hi1 hi2]; refine integral_congr_ae (.of_forall fun ⟨_, _⟩ ↦ ?_)
    simp only [freeStreaming_apply, glidingProfile_apply, sub_add_cancel]; push_cast; ring
  rw [hdecomp, ← integral_spatial_mean_mul_conj hlam'₁ hcgP hcφ hpos hφ, add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_integral_freeStreaming_mul_conj_le hlam'₁ hnu₁ hcδ hcφ hδ hφ t).trans
      (mul_le_mul_of_nonneg_right hδ_le ENNReal.toReal_nonneg))
    (norm_integral_freeStreaming_sub_mean_le hlam'₁ hnu₁ hnu₂ hcposC hcφ hpos hφ ht)).trans_eq
    (by ring))

private lemma lintegral_comp_vlasov_eq (hf : IsVlasovPoissonSolution f)
    (hcont : Continuous fun (⟨t, x, v⟩ : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f t x v)
    (hcontE : Continuous fun q : ℝ × UnitAddTorus (Fin d) ↦ vlasovElectricField f q.1 q.2)
    {M K : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hEnorm : ∀ t x, ‖vlasovElectricField f t x‖ ≤ M)
    (hElip : ∀ t x₀ u w,
      ‖vlasovElectricField f t (x₀ + toUnitAddTorus u) -
        vlasovElectricField f t (x₀ + toUnitAddTorus w)‖ ≤ K * ‖u - w‖)
    {Φ : ℝ → ℝ≥0∞} (hΦ : Continuous Φ) (t : ℝ) :
    (∫⁻ p, Φ (f t p.1 p.2) ∂(volume.prod volume)) =
      ∫⁻ p, Φ (f 0 p.1 p.2) ∂(volume.prod volume) := by
  have hle : ∀ a b : ℝ, |b - a| ≤ 1 / 2 →
      (∫⁻ p, Φ (f a p.1 p.2) ∂(volume.prod volume)) ≤
        ∫⁻ p, Φ (f b p.1 p.2) ∂(volume.prod volume) := fun a b hab ↦ by
    let fb : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q ↦ Φ (f b q.1 q.2)
    have hfb_meas : Measurable fb :=
      hΦ.measurable.comp (hcont.comp (continuous_const.prodMk continuous_id)).measurable
    have hmp := fun n : ℕ ↦ measurePreserving_symplecticEulerIter hcontE a ((b - a) / (n : ℝ)) n
    calc (∫⁻ p, Φ (f a p.1 p.2) ∂(volume.prod volume))
        = ∫⁻ p, liminf (fun n : ℕ ↦
            fb (symplecticEulerIter (vlasovElectricField f) a ((b - a) / (n : ℝ)) n p)) atTop
              ∂(volume.prod volume) := by
          congr with p
          exact (hΦ.continuousAt.tendsto.comp (tendsto_vlasov_symplecticEulerIter
            hf hcont hcontE hM0 hK0 hEnorm hElip hab p)).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ p,
            fb (symplecticEulerIter (vlasovElectricField f) a ((b - a) / (n : ℝ)) n p)
              ∂(volume.prod volume)) atTop :=
          lintegral_liminf_le fun n ↦ hfb_meas.comp (hmp n).measurable
      _ = ∫⁻ p, fb p ∂(volume.prod volume) := by
          simp_rw [fun n ↦ (hmp n).lintegral_comp hfb_meas]; exact liminf_const _
  have hshort : ∀ a b : ℝ, |b - a| ≤ 1 / 2 →
      (∫⁻ p, Φ (f a p.1 p.2) ∂(volume.prod volume)) =
        ∫⁻ p, Φ (f b p.1 p.2) ∂(volume.prod volume) := fun a b hab ↦
    le_antisymm (hle a b hab) (hle b a (by rwa [abs_sub_comm]))
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * |t|)
  have hm_pos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hstep : |t / m| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]; linarith only [hm]
  have hind : ∀ k : ℕ, (∫⁻ p, Φ (f (k * (t / m)) p.1 p.2) ∂(volume.prod volume)) =
      ∫⁻ p, Φ (f 0 p.1 p.2) ∂(volume.prod volume) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← hshort (k * (t / m)) ((k + 1 : ℕ) * (t / m))]
      convert hstep using 2; push_cast; ring
  rw [← mul_div_cancel₀ t hm_pos.ne', hind m]

private lemma lintegral_comp_outcome_eq (hlam' : 0 ≤ lam') (hε : 0 ≤ ε) (hCr : 0 ≤ Cr (2 * d + 1))
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus)
    {Φ : ℝ → ℝ≥0∞} (hΦ : Continuous Φ) (t : ℝ) :
    (∫⁻ p, Φ (f t p.1 p.2) ∂(volume.prod volume)) =
      ∫⁻ p, Φ (f 0 p.1 p.2) ∂(volume.prod volume) := by
  obtain ⟨hsmooth, _, _, hkin_int, htot_eq, _, _, _, _, _, _, _, _, _, _, _, _, hfield⟩ := hO
  have hf := hsmooth.isVlasovPoissonSolution
  have hcont := continuous_uncurry_smoothSol hsmooth
  have hmom_le : ∀ s, (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * f s p.1 p.2 ∂(volume.prod volume)) ≤
        max 0 (2 * landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v)) := fun s ↦ by
    have htot := htot_eq s; rw [landauDampingTotalEnergy_apply] at htot
    have hnn : 0 ≤ electricEnergy f s :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hkin : (∫ p, ‖p.2‖ ^ 2 * f s p.1 p.2 ∂(volume.prod volume)) =
        2 * landauDampingKineticEnergy f s := by
      rw [landauDampingKineticEnergy_apply, ← Measure.volume_eq_prod]; ring
    exact (by linarith : _ ≤ 2 * landauDampingInitialEnergy (fun x v ↦ f₀ v + hIn x v)).trans
      (le_max_right 0 _)
  have hBE0 : 0 ≤ Cr (2 * d + 1) * ε := mul_nonneg hCr hε
  have hr : ((2 * d + 1 : ℕ) : ℝ) + 1 = 2 * (d : ℝ) + 2 := by push_cast; ring
  have hmemE : ∀ s, LandauDampingMemVecSobolev (2 * (d : ℝ) + 2) (vlasovElectricField f s) :=
    fun s ↦ hr ▸ (hfield (2 * d + 1) s).2.1
  have hBE_le : ∀ s, landauDampingVecSobolevNorm (2 * (d : ℝ) + 2)
      (vlasovElectricField f s) ≤ Cr (2 * d + 1) * ε := fun s ↦ by
    have hdec := (hfield (2 * d + 1) s).2.2
    have hρ0 : 0 ≤ landauDampingTorusSobolevNorm (2 * d + 1 : ℕ)
        (vlasovChargeFluctuation f s) := ENNReal.toReal_nonneg
    have hexp : Real.exp (-lam' * (1 + |s|) ^ nu) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + |s|) nu])
    rw [← hr]; exact (by linarith : _ ≤ _ * Real.exp _).trans (mul_le_of_le_one_right hBE0 hexp)
  exact lintegral_comp_vlasov_eq hf hcont
    (continuous_vlasovElectricField_uncurry hf hcont (le_max_left 0 _) hBE0
      hkin_int hmom_le hmemE hBE_le) (by positivity) (by positivity)
    (fun s x ↦ norm_vlasovElectricField_le hf hBE0 s (hmemE s) (hBE_le s) x)
    (fun s x₀ u w ↦ norm_vlasovElectricField_sub_le hf hBE0 s (hmemE s) (hBE_le s) x₀ u w) hΦ t

/-- Quadratic-growth Liouville Casimir conservation along any `IsMouhotVillaniSolutionOutcome`
for every continuous $\Psi : [0, \infty) \to \mathbb{R}$ with $|\Psi(s)| \le A (s + s^2)$. -/
theorem casimir_conservation_sq_of_isMouhotVillaniSolutionOutcome
    (hlam₀ : 0 ≤ lam₀) (hlam' : 0 ≤ lam') (hmu₀ : 0 ≤ mu₀) (hnu : 0 < nu) (hε : 0 ≤ ε)
    (hCr : 0 ≤ Cr (2 * d + 1)) (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀)
    (hhIn : IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε f₀ hIn)
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus)
    {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Ici 0)) {A : ℝ}
    (hΨ_le : ∀ s ≥ 0, |Ψ s| ≤ A * (s + s ^ 2)) (t : ℝ) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), Ψ (f t p.1 p.2)) =
      ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), Ψ (f₀ p.2 + hIn p.1 p.2) := by
  have hl : ∀ Φ : ℝ → ℝ≥0∞, Continuous Φ →
      (∫⁻ p, Φ (f t p.1 p.2) ∂(volume.prod volume)) =
        ∫⁻ p, Φ (f 0 p.1 p.2) ∂(volume.prod volume) :=
    fun Φ hΦ ↦ lintegral_comp_outcome_eq hlam' hε hCr hO hΦ t
  have hsq₀ : (∫⁻ p, ENNReal.ofReal (f 0 p.1 p.2 ^ 2) ∂(volume.prod volume)) < ⊤ := by
    have hc0 : Continuous (Function.uncurry fun x v ↦ (f 0 x v : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_uncurry_smoothSol hO.smoothSol).comp
        (continuous_const.prodMk continuous_id))
    have hmem0 : MemGevreySobolev lam₀ 0 nu (fun x v ↦ (f 0 x v : ℂ)) :=
      (show (fun x v ↦ (f 0 x v : ℂ)) = fun x v ↦ (f₀ v : ℂ) + (hIn x v : ℂ) by
        ext x v; rw [hO.sol_zero]; push_cast; rfl) ▸ memGevreySobolev_zero_add hnu
          (memGevreySobolev_mono_mu hmu₀ (memGevreySobolev_equilibrium le_rfl hf₀))
          (memGevreySobolev_mono_mu hmu₀ hhIn.memGevreySobolev)
    simp_rw [show ∀ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (f 0 p.1 p.2 ^ 2) = ENNReal.ofReal (‖(f 0 p.1 p.2 : ℂ)‖ ^ 2) from
      fun _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    exact lt_of_le_of_lt (lintegral_sq_uncurry_le_gevrey hlam₀ hnu hc0 hmem0)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hmem0.gevreySobolevENorm_lt_top.ne)
  have hsq_t : (∫⁻ p, ENNReal.ofReal (f t p.1 p.2 ^ 2) ∂(volume.prod volume)) < ⊤ := by
    rwa [hl (fun s ↦ ENNReal.ofReal (s ^ 2)) (ENNReal.continuous_ofReal.comp (continuous_pow 2))]
  have hf := hO.smoothSol.isVlasovPoissonSolution
  have heq := integral_casimir_of_lintegral_eq (μ := volume.prod volume)
    (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hf.nonneg 0 p.1 p.2)
    (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hf.nonneg t p.1 p.2) hl hΨ
    (integrable_casimir_of_lintegral_sq (μ := volume.prod volume)
      (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hf.nonneg 0 p.1 p.2)
      (hf.integrable_uncurry 0) hsq₀ hΨ hΨ_le)
    (integrable_casimir_of_lintegral_sq (μ := volume.prod volume)
      (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hf.nonneg t p.1 p.2)
      (hf.integrable_uncurry t) hsq_t hΨ hΨ_le)
  rw [hO.sol_zero, ← Measure.volume_eq_prod] at heq; exact heq

/-- Linear-growth Liouville Casimir conservation along any `IsMouhotVillaniSolutionOutcome` for
every continuous $\Psi : [0, \infty) \to \mathbb{R}$ with $|\Psi(s)| \le A s$. -/
theorem casimir_conservation_of_isMouhotVillaniSolutionOutcome
    (hlam₀ : 0 ≤ lam₀) (hlam' : 0 ≤ lam') (hmu₀ : 0 ≤ mu₀) (hnu : 0 < nu) (hε : 0 ≤ ε)
    (hCr : 0 ≤ Cr (2 * d + 1)) (hf₀ : IsMouhotVillaniEquilibrium lam₀ mu₀ nu f₀)
    (hhIn : IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε f₀ hIn)
    (hO : IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn f gPlus gMinus)
    {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Ici 0)) {A : ℝ}
    (hΨ_le : ∀ s ≥ 0, |Ψ s| ≤ A * s) (t : ℝ) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), Ψ (f t p.1 p.2)) =
      ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), Ψ (f₀ p.2 + hIn p.1 p.2) :=
  casimir_conservation_sq_of_isMouhotVillaniSolutionOutcome hlam₀ hlam' hmu₀ hnu hε hCr hf₀ hhIn
    hO hΨ (A := max A 0) (fun s hs ↦ (hΨ_le s hs).trans <| by
      nlinarith [le_max_left A 0, le_max_right A 0, sq_nonneg s]) t

/-- The $L^2(\mathbb{T}^d \times \mathbb{R}^d)$ distance between `maxwellianPerturbation h` and
`standardMaxwellian d` is bounded by $(2\pi)^{-d/4} \lVert h \rVert_{L^2}$. -/
theorem eLpNorm_maxwellianPerturbation_sub_le
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (Function.uncurry fun x v ↦ maxwellianPerturbation h x v - standardMaxwellian d v)
        2 (volume.prod volume) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 4)) *
        eLpNorm (Function.uncurry h) 2 (volume.prod volume) := by
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 4)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  by_cases hh : AEStronglyMeasurable (Function.uncurry h) (volume.prod volume)
  · have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x v ↦ maxwellianPerturbation h x v - standardMaxwellian d v)
        (volume.prod volume) :=
      (show (Function.uncurry fun x v ↦ maxwellianPerturbation h x v - standardMaxwellian d v) =
          fun p ↦ Real.sqrt (standardMaxwellian d p.2) * Function.uncurry h p by
        ext ⟨_, _⟩; simp [maxwellianPerturbation_apply]) ▸
        ((contDiff_sqrt_standardMaxwellian d).continuous.comp
          continuous_snd).aestronglyMeasurable.mul hh
    have hle : eLpNorm
        (Function.uncurry fun x v ↦ maxwellianPerturbation h x v - standardMaxwellian d v)
        2 (volume.prod volume) ≤ eLpNorm (c • Function.uncurry h) 2 (volume.prod volume) := by
      refine eLpNorm_mono_eNorm hmeas fun ⟨_, v⟩ ↦ ?_
      simp only [Function.uncurry_apply_pair, maxwellianPerturbation_apply, add_sub_cancel_left,
        Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc_pos.le,
        sqrt_standardMaxwellian_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc_pos.le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))) (abs_nonneg _)
    exact hle.trans_eq
      (by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc_pos.le])
  · have htop : eLpNorm (Function.uncurry h) 2 (volume.prod volume) = ⊤ :=
      by_contra fun hne ↦ hh (aestronglyMeasurable_of_eLpNorm_ne_top hne)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']; exact le_top

/-- The $L^2(\mathbb{T}^d \times \mathbb{R}^d)$ distance from `maxwellianPerturbation h` to
`standardMaxwellian d` is bounded by $(2\pi)^{-d/4}$ times `phaseSobolevENorm N h`. -/
theorem eLpNorm_maxwellianPerturbation_sub_le_phaseSobolevENorm (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (Function.uncurry fun x v ↦ maxwellianPerturbation h x v - standardMaxwellian d v)
        2 (volume.prod volume) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 4)) * phaseSobolevENorm N h :=
  (eLpNorm_maxwellianPerturbation_sub_le h).trans <| by
    gcongr; exact eLpNorm_le_phaseSobolevENorm N h

/-- Any trajectory whose phase-space $H^M$ norm decays exponentially against initial $H^N$ data
satisfies $\lim_{t \to \infty} \lVert h(t) \rVert_{H^M} = 0$. -/
theorem tendsto_phaseSobolevNorm_zero_of_exp_decay {M N : ℕ} {lamStar : ℝ}
    (hlam : 0 < lamStar) {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdec : ∀ t ≥ 0, phaseSobolevNorm M (h t) ≤
      C * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀) :
    Tendsto (fun t : ℝ ↦ phaseSobolevNorm M (h t)) atTop (nhds 0) := by
  have htop : Tendsto (fun t : ℝ ↦ C * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀)
      atTop (nhds 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)).const_mul C).mul_const
      (phaseSobolevNorm N h₀)
  exact squeeze_zero' (.of_forall fun t ↦ phaseSobolevNorm_nonneg M (h t))
    (eventually_atTop.mpr ⟨0, hdec⟩) htop

/-- Any Boltzmann perturbation trajectory with finite initial $H^N$ norm and exponential $H^N$
decay relaxes exponentially to `standardMaxwellian d` in $L^2(\mathbb{T}^d \times \mathbb{R}^d)$. -/
theorem tendsto_l2_maxwellianPerturbation_sub_zero_of_exp_decay {N : ℕ} {lamStar : ℝ}
    (hC : 0 ≤ C) (hlam : 0 < lamStar)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfin : phaseSobolevENorm N h₀ < ⊤)
    (hdec : ∀ t ≥ 0, phaseSobolevENorm N (h t) ≤
      ENNReal.ofReal (C * Real.exp (-lamStar * t)) * phaseSobolevENorm N h₀) :
    Tendsto (fun t : ℝ ↦ (eLpNorm (Function.uncurry fun x v ↦
        maxwellianPerturbation (h t) x v - standardMaxwellian d v)
        2 (volume.prod volume)).toReal) atTop (nhds 0) := by
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 4)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have htop : Tendsto (fun t : ℝ ↦ c * (C * Real.exp (-lamStar * t)) * phaseSobolevNorm N h₀)
      atTop (nhds 0) := by
    simpa using (((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)).const_mul
        C).const_mul c).mul_const (phaseSobolevNorm N h₀)
  refine squeeze_zero' (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) htop
  have hb : eLpNorm (Function.uncurry fun x v ↦
      maxwellianPerturbation (h t) x v - standardMaxwellian d v) 2 (volume.prod volume) ≤
      ENNReal.ofReal (c * (C * Real.exp (-lamStar * t))) * phaseSobolevENorm N h₀ := by
    refine (eLpNorm_maxwellianPerturbation_sub_le_phaseSobolevENorm N (h t)).trans ?_
    rw [ENNReal.ofReal_mul hc, mul_assoc]; gcongr; exact hdec t ht
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hb
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← phaseSobolevNorm_def] at hreal
end StandardAxiomsReductions

/-! ### Section 4: Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness
Counterexamples -/

section StandardAxiomsWitnessesAndSharpness
private lemma integral_prod_snd_unitAddTorus {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), g p.2 ∂(volume.prod volume)) =
      ∫ v : EuclideanSpace ℝ (Fin d), g v := by
  have heq : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.2) =
      fun p ↦ (1 : ℝ) * g p.2 := by ext p; ring
  rw [heq, integral_prod_mul (μ := volume) (ν := volume)
    (f := fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) (g := g),
    integral_const, probReal_univ, smul_eq_mul, one_mul, one_mul]

private lemma maxwellianPerturbation_neg_shift_lt_zero (d : ℕ) :
    maxwellianPerturbation
      (fun (_ : UnitAddTorus (Fin d)) v ↦ -Real.sqrt (standardMaxwellian d v) - 1) 0 0 < 0 := by
  have hM0 : 0 < standardMaxwellian d 0 := globalMaxwellian_pos (u := 0) one_pos one_pos 0
  rw [maxwellianPerturbation_apply]; nlinarith [Real.sqrt_pos.mpr hM0, Real.mul_self_sqrt hM0.le]

private lemma isPeriodicBoltzmannSolution_of_globalMaxwellian {d N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : ∀ t x, maxwellianPerturbation (h t) x = globalMaxwellian ρ 0 1)
    (hdiff : ∀ x₀, DifferentiableOn ℝ
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hcd : ∀ t ≥ 0, ∀ x₀, ContDiff ℝ N
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h t (x₀ + toUnitAddTorus p.1) p.2)) :
    IsPeriodicBoltzmannSolution N (gradCutoffKernel (d := d) 0 (fun _ ↦ 1)) h := by
  have hρM : Integrable (globalMaxwellian (d := d) ρ 0 1) volume :=
    ((integrable_standardMaxwellian d).const_mul ρ).congr (.of_forall fun v ↦ by
      simp only [standardMaxwellian_apply, globalMaxwellian_apply]; ring)
  have hbdd : ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v, |h t x v| ≤ M :=
    fun _ _ ↦ ⟨|ρ - 1| * (2 * Real.pi) ^ (-(d : ℝ) / 4), fun t _ x v ↦ by
      have hMv : maxwellianPerturbation (h t) x v = globalMaxwellian ρ 0 1 v :=
        congrFun (hM t x) v
      have hspos : 0 < Real.sqrt (standardMaxwellian d v) := sqrt_standardMaxwellian_pos v
      have hsq : Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v) =
          standardMaxwellian d v :=
        Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
      have hhv : h t x v = (ρ - 1) * Real.sqrt (standardMaxwellian d v) := by
        rw [maxwellianPerturbation_apply] at hMv
        have hgm : globalMaxwellian ρ 0 1 v = ρ * standardMaxwellian d v := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply]; ring
        exact mul_left_cancel₀ hspos.ne' (by nlinarith [hMv, hgm, hsq])
      rw [hhv, abs_mul, abs_of_pos hspos, sqrt_standardMaxwellian_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))) (abs_nonneg _)⟩
  refine ⟨fun t _ x v ↦ by rw [hM t x]; exact (globalMaxwellian_pos (u := 0) hρ one_pos v).le,
    hbdd, hdiff, hcd, fun t _ x v ↦ ⟨?_, ?_⟩, fun t ht x v ↦ ?_⟩
  · rw [hM t x]
    refine (hρM.mul_prod (integrable_const (globalMaxwellian (d := d) ρ 0 1 v))).congr ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with p hp
    simp only [boltzmannGainInnerIntegrand_apply, gradCutoffKernel_apply, Real.rpow_zero,
      one_mul, globalMaxwellian_mul_elasticPostVel ρ 0 1 v p.1 hp]; ring
  · rw [hM t x]
    exact (hρM.const_mul (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂sphereSurfaceMeasure d)).congr
      (.of_forall fun _ ↦ by
        simp [boltzmannLossInnerIntegrand_apply, boltzmannAngularIntegral_apply,
          gradCutoffKernel_apply])
  · simp_rw [hM _ x]
    rw [boltzmannCollisionOp_globalMaxwellian,
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) _).derivWithin (uniqueDiffOn_Ici 0 t ht),
      show torusFDeriv (fun y ↦ maxwellianPerturbation (h t) y v) x v = 0 by
        obtain ⟨y, rfl⟩ := surjective_toUnitAddTorus d x
        simp_rw [hM t _]; rw [landauDamping_torusFDeriv_toUnitAddTorus]; simp, add_zero]

/-- Base-case witness: `standardMaxwellian d` is an admissible Penrose-stable Gevrey equilibrium
in every dimension $d \in \mathbb{N}$ for every $\nu \in [0, 1]$. -/
theorem isMouhotVillaniEquilibrium_standardMaxwellian_of_nu (d : ℕ) (lam₀ mu₀ : ℝ) {nu : ℝ}
    (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) :
    IsMouhotVillaniEquilibrium lam₀ mu₀ nu (standardMaxwellian d) :=
  ⟨fun v ↦ (globalMaxwellian_pos (u := 0) one_pos one_pos v).le, integrable_standardMaxwellian d,
    contDiff_standardMaxwellian d, integral_standardMaxwellian d,
    (integrable_rpow_norm_standardMaxwellian d 2).congr
      (.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_two]),
    integrable_norm_pow_standardMaxwellian d (d / 4 + 1),
    by simpa only [mul_zero, pow_zero, one_mul] using
      integrable_fourier_norm_pow_gevrey_standardMaxwellian d 0 lam₀ mu₀ hnu₀ hnu₁,
    integrable_fourier_norm_pow_gevrey_standardMaxwellian d (d / 4 + 1) lam₀ mu₀ hnu₀ hnu₁,
    penroseLinearlyStable_standardMaxwellian d⟩

/-- Base-case witness: `standardMaxwellian d` is an admissible Penrose-stable Gevrey equilibrium
in every dimension $d \in \mathbb{N}$ at $\nu = 1$. -/
theorem isMouhotVillaniEquilibrium_standardMaxwellian (d : ℕ) (lam₀ mu₀ : ℝ) :
    IsMouhotVillaniEquilibrium lam₀ mu₀ 1 (standardMaxwellian d) :=
  isMouhotVillaniEquilibrium_standardMaxwellian_of_nu d lam₀ mu₀ zero_le_one le_rfl

/-- Base-case witness: the zero perturbation around `standardMaxwellian d` is admissible for every
$\varepsilon \ge 0$ and every $d \in \mathbb{N}$. -/
theorem isMouhotVillaniInitialPerturbation_zero_standardMaxwellian (d : ℕ) (lam₀ mu₀ nu : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε (standardMaxwellian d) 0 := by
  have hen0 : gevreySobolevENorm lam₀ mu₀ nu
      (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℂ)) = 0 := by
    rw [gevreySobolevENorm_def]; simp [phaseFourierTransform_def]
  have hmem0 : MemGevreySobolev lam₀ mu₀ nu
      (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℂ)) :=
    ⟨(integrable_zero (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ℂ
      (volume.prod volume)).congr (.of_forall fun _ ↦ rfl), by simp [hen0]⟩
  refine ⟨fun _ v ↦ by simpa using (globalMaxwellian_pos (u := 0) one_pos one_pos v).le,
    fun _ ↦ contDiff_const, hmem0, by simpa using hmem0, by simp, ?_, ?_, ?_⟩
  · have hv : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * standardMaxwellian d v) volume := by
      simpa [Real.rpow_one] using integrable_rpow_norm_standardMaxwellian d 1
    exact ((integrable_const (1 : ℝ)).mul_prod hv).congr (.of_forall fun _ ↦ by simp)
  · rw [gevreySobolevNorm_def]; simpa [hen0] using hε
  · rw [gevreySobolevNorm_def]; simpa [hen0] using hε

/-- Base-case witness: the genuinely non-zero spatial cosine perturbation `mvCosPerturbation c`
on $\mathbb{T}^2 \times \mathbb{R}^2$ (see `not_ae_eq_zero_mvCosPerturbation`). -/
theorem isMouhotVillaniInitialPerturbation_mvCosPerturbation (lam₀ mu₀ : ℝ) {nu : ℝ}
    (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) {c ε : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hcε : c * gevreySobolevNorm lam₀ mu₀ nu (fun x v ↦ (mvCosPerturbation 1 x v : ℂ)) ≤ ε)
    (hcwε : c * gevreySobolevNorm lam₀ mu₀ nu
      (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) ≤ ε) :
    IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε (standardMaxwellian 2)
      (mvCosPerturbation c) := by
  have hc_abs : |c| ≤ 1 := by rwa [abs_of_nonneg hc₀]
  refine ⟨fun x v ↦ standardMaxwellian_add_mvCosPerturbation_nonneg hc_abs x v,
    contDiff_mvCosPerturbation_add c, memGevreySobolev_mvCosPerturbation c hnu₀ hnu₁,
    memGevreySobolev_norm_sq_mvCosPerturbation c hnu₀ hnu₁, integral_mvCosPerturbation c, ?_,
    by rw [gevreySobolevNorm_mvCosPerturbation, abs_of_nonneg hc₀]; exact hcε,
    by rw [gevreySobolevNorm_norm_sq_mvCosPerturbation, abs_of_nonneg hc₀]; exact hcwε⟩
  have hv : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * standardMaxwellian 2 v) volume := by
    simpa [Real.rpow_one] using integrable_rpow_norm_standardMaxwellian 2 1
  exact (((integrable_const (1 : ℝ)).add (integrable_torusCosMode.const_mul c)).mul_prod hv).congr
    (.of_forall fun p ↦ by dsimp [mvCosPerturbation_apply]; ring)

/-- Base-case witness: stationary `standardMaxwellian d` is a smooth Vlasov–Poisson solution. -/
theorem isSmoothVlasovPoissonSolution_standardMaxwellian (d : ℕ) :
    IsSmoothVlasovPoissonSolution (fun _ _ v ↦ standardMaxwellian d v) :=
  ⟨isVlasovPoissonSolution_standardMaxwellian d,
    fun _ ↦ (contDiff_standardMaxwellian d).comp contDiff_snd.snd⟩

/-- Base-case witness: stationary `standardMaxwellian d` has zero electrostatic energy. -/
theorem electricEnergy_standardMaxwellian_eq_zero (d : ℕ) (t : ℝ) :
    electricEnergy (fun _ (_ : UnitAddTorus (Fin d)) v ↦ standardMaxwellian d v) t = 0 := by
  rw [electricEnergy_eq_tsum_of_isVlasovPoissonSolution
    (isVlasovPoissonSolution_standardMaxwellian d) t]
  have hfluc : vlasovChargeFluctuation
      (fun _ (_ : UnitAddTorus (Fin d)) v ↦ standardMaxwellian d v) t = 0 := by
    ext x; rw [vlasovChargeFluctuation_def, vlasovSpatialDensity_def, integral_standardMaxwellian]
    simp
  have hmode : ∀ k : Fin d → ℤ, torusSpatialMode (0 : UnitAddTorus (Fin d) → ℝ) k = 0 := fun k ↦ by
    rw [torusSpatialMode_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  rw [hfluc]; simp [hmode]

/-- Hypothesis-sharpness counterexample: the smooth unit-mass non-negative two-stream profile
`penroseTwoStreamEquilibrium` violates Penrose linear stability. -/
theorem not_isMouhotVillaniEquilibrium_twoStream (lam₀ mu₀ : ℝ) :
    ¬ IsMouhotVillaniEquilibrium lam₀ mu₀ 1 penroseTwoStreamEquilibrium :=
  fun h ↦ penrose_not_linearlyStable_twoStream h.penroseLinearlyStable

/-- Hypothesis-sharpness counterexample: a Lebesgue-null point indicator perturbation violates
the $C^\infty$ smoothness requirement of `IsMouhotVillaniInitialPerturbation`. -/
theorem not_isMouhotVillaniInitialPerturbation_indicator_zero (lam₀ mu₀ nu ε : ℝ) :
    ¬ IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε (standardMaxwellian 1)
      (fun _ v ↦ Set.indicator {(0 : EuclideanSpace ℝ (Fin 1))} (fun _ ↦ (1 : ℝ)) v) :=
  fun hhIn ↦ not_contDiff_indicator_zero (hhIn.2.1 0)

/-- Hypothesis-sharpness counterexample: violating non-negativity of the perturbed density. -/
theorem not_isMouhotVillaniInitialPerturbation_neg_one (d : ℕ) (lam₀ mu₀ nu ε : ℝ) :
    ¬ IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) (fun _ _ ↦ -1) :=
  fun ⟨h0, _⟩ ↦ by have hc := h0 0 0; norm_num at hc

/-- Hypothesis-sharpness counterexample: a unit-mass perturbation around `standardMaxwellian d`
fails zero net mass $\iint h_{\mathrm{in}} = 0$. -/
theorem not_isMouhotVillaniInitialPerturbation_nonzero_mass (d : ℕ) (lam₀ mu₀ nu ε : ℝ) :
    ¬ IsMouhotVillaniInitialPerturbation lam₀ mu₀ nu ε (standardMaxwellian d)
      (fun _ v ↦ standardMaxwellian d v) := fun hhIn ↦ by
  have hmass := hhIn.integral_eq_zero
  rw [Measure.volume_eq_prod, integral_prod_snd_unitAddTorus,
    integral_standardMaxwellian d] at hmass
  exact one_ne_zero hmass

/-- Negative non-tautology witness for `IsSmoothVlasovPoissonSolution`. -/
theorem not_isSmoothVlasovPoissonSolution_neg_one (d : ℕ) :
    ¬ IsSmoothVlasovPoissonSolution (fun _ (_ : UnitAddTorus (Fin d)) _ ↦ (-1 : ℝ)) :=
  fun hf ↦ by have h0 := hf.isVlasovPoissonSolution.nonneg 0 0 0; norm_num at h0

/-- Negative non-tautology witness for `IsMouhotVillaniSolutionOutcome`. -/
theorem not_isMouhotVillaniSolutionOutcome_neg_one {d : ℕ} (lam' mu₀ nu ε C : ℝ) (Cr : ℕ → ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsMouhotVillaniSolutionOutcome lam' mu₀ nu ε C Cr f₀ hIn (fun _ _ _ ↦ -1) 0 0 :=
  fun h ↦ by have h0 := h.smoothSol.isVlasovPoissonSolution.nonneg 0 0 0; norm_num at h0

/-- Base-case witness: $b \equiv 1$ satisfies `IsGradCutoffProfile 3`. -/
theorem isGradCutoffProfile_const_one : IsGradCutoffProfile 3 (fun _ ↦ 1) :=
  ⟨(integrableOn_const (hs := by simp) (C := (1 : ℝ))).congr_fun (fun _ _ ↦ by norm_num)
    measurableSet_Icc, .of_forall fun _ ↦ one_pos⟩

/-- Base-case witness: the zero perturbation $h_0 \equiv 0$ satisfies
`IsVillaniGuoInitialPerturbation N δN 0` for all $d, N, \delta_N$. -/
theorem isVillaniGuoInitialPerturbation_zero (d N : ℕ) (δN : ℝ) :
    IsVillaniGuoInitialPerturbation (d := d) N δN 0 := by
  have hmp0 : maxwellianPerturbation (0 : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun _ v ↦ standardMaxwellian d v := by ext x v; simp [maxwellianPerturbation_apply]
  rw [isVillaniGuoInitialPerturbation_iff]
  refine ⟨fun _ v ↦ by rw [hmp0]; exact (globalMaxwellian_pos (u := 0) one_pos one_pos v).le,
    fun _ ↦ contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ by simp, by simp⟩
  · rw [hmp0]
    exact ((integrable_const (1 : ℝ)).mul_prod (integrable_standardMaxwellian d)).congr
      (.of_forall fun ⟨_, _⟩ ↦ by simp)
  · simp_rw [hmp0, Measure.volume_eq_prod]
    rw [integral_prod_snd_unitAddTorus, integral_standardMaxwellian d]
  · simp_rw [hmp0]
    exact ((integrable_const (1 : ℝ)).smul_prod (integrable_smul_standardMaxwellian d)).congr
      (.of_forall fun _ ↦ by simp)
  · simp_rw [hmp0, Measure.volume_eq_prod]
    rw [show (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          standardMaxwellian d p.2 • p.2) = fun p ↦ (1 : ℝ) • (standardMaxwellian d p.2 • p.2) by
        ext p; simp,
      integral_prod_smul (μ := volume) (ν := volume)
        (f := fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) (g := fun v ↦ standardMaxwellian d v • v),
      integral_smul_standardMaxwellian d, smul_zero]
  · simp_rw [hmp0]
    exact ((integrable_const (1 : ℝ)).mul_prod (integrable_norm_sq_standardMaxwellian d)).congr
      (.of_forall fun _ ↦ by simp)
  · simp_rw [hmp0, Measure.volume_eq_prod]
    rw [integral_prod_snd_unitAddTorus (fun v ↦ ‖v‖ ^ 2 * standardMaxwellian d v),
      integral_norm_sq_standardMaxwellian d]; ring

/-- Base-case witness: the genuinely non-zero cosine perturbation `vgCosPerturbation c` on
$\mathbb{T}^2 \times \mathbb{R}^2$ (see `not_ae_eq_zero_vgCosPerturbation`). -/
theorem isVillaniGuoInitialPerturbation_vgCosPerturbation (N : ℕ) {c δN : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hcδ : c * phaseSobolevNorm N (vgCosPerturbation 1) ≤ δN) :
    IsVillaniGuoInitialPerturbation N δN (vgCosPerturbation c) := by
  have hc_abs : |c| ≤ 1 := by rwa [abs_of_nonneg hc₀]
  refine ⟨fun x v ↦ maxwellianPerturbation_vgCosPerturbation_nonneg hc_abs x v,
    contDiff_vgCosPerturbation_add c,
    integrable_maxwellianPerturbation_vgCosPerturbation c,
    integral_maxwellianPerturbation_vgCosPerturbation c,
    integrable_smul_maxwellianPerturbation_vgCosPerturbation c,
    integral_smul_maxwellianPerturbation_vgCosPerturbation c,
    integrable_norm_sq_maxwellianPerturbation_vgCosPerturbation c,
    by rw [integral_norm_sq_maxwellianPerturbation_vgCosPerturbation c]; norm_num,
    fun k ↦ phaseSobolevENorm_vgCosPerturbation_lt_top k c, ?_⟩
  rw [show vgCosPerturbation c = c • vgCosPerturbation 1 by rw [smul_vgCosPerturbation, mul_one],
    phaseSobolevENorm_const_mul, abs_of_nonneg hc₀,
    ← ENNReal.ofReal_toReal (phaseSobolevENorm_vgCosPerturbation_one_lt_top N).ne,
    ← ENNReal.ofReal_mul hc₀, ← phaseSobolevNorm_def]
  exact ENNReal.ofReal_le_ofReal hcδ

/-- Base-case witness: $h \equiv 0$ ($f \equiv \mathcal{M}$) solves the periodic Maxwell-molecule
Boltzmann equation globally. -/
theorem isPeriodicBoltzmannSolution_zero (d N : ℕ) :
    IsPeriodicBoltzmannSolution N (gradCutoffKernel (d := d) 0 (fun _ ↦ 1)) 0 :=
  isPeriodicBoltzmannSolution_of_globalMaxwellian one_pos
    (fun _ _ ↦ by ext v; simp [maxwellianPerturbation_apply, standardMaxwellian_apply])
    (fun _ ↦ differentiableOn_const 0) (fun _ _ _ ↦ contDiff_const)

/-- Base-case witness: the non-zero stationary perturbation `boltzmannScaledMaxwellianPerturbation`
($f \equiv 2\mathcal{M}$) solves the periodic Maxwell-molecule Boltzmann equation globally. -/
theorem isPeriodicBoltzmannSolution_boltzmannScaledMaxwellian (d N : ℕ) :
    IsPeriodicBoltzmannSolution N (gradCutoffKernel (d := d) 0 (fun _ ↦ 1))
      (boltzmannScaledMaxwellianPerturbation d) :=
  isPeriodicBoltzmannSolution_of_globalMaxwellian two_pos
    (maxwellianPerturbation_boltzmannScaledMaxwellian d)
    (fun _ ↦ (((contDiff_sqrt_standardMaxwellian d).comp contDiff_snd.snd).differentiable
      (by simp)).differentiableOn)
    (fun _ _ _ ↦ ((contDiff_sqrt_standardMaxwellian d).comp contDiff_snd).of_le (by simp))

/-- Hypothesis-sharpness counterexample: $b \equiv 0$ fails strict positivity a.e. on $[-1, 1]$. -/
theorem not_isGradCutoffProfile_zero : ¬ IsGradCutoffProfile 3 0 := fun ⟨_, hpos⟩ ↦ by
  have hf : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), False := hpos.mono fun _ hs ↦ by simp at hs
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hf
  have h0 : volume.restrict (Set.Icc (-1 : ℝ) 1) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  exact h0 (by simp [hf])

/-- Hypothesis-sharpness counterexample: violating density non-negativity. -/
theorem not_isVillaniGuoInitialPerturbation_neg_shift (d N : ℕ) (δN : ℝ) :
    ¬ IsVillaniGuoInitialPerturbation (d := d) N δN
      (fun _ v ↦ -Real.sqrt (standardMaxwellian d v) - 1) :=
  fun ⟨h0, _⟩ ↦ (maxwellianPerturbation_neg_shift_lt_zero d).not_ge (h0 0 0)

/-- Hypothesis-sharpness counterexample: the global positive Boltzmann solution
`boltzmannScaledMaxwellianPerturbation d 0` violates unit-mass conservation ($\iint f_0 = 2$). -/
theorem not_isVillaniGuoInitialPerturbation_boltzmannScaledMaxwellian (d N : ℕ) (δN : ℝ) :
    ¬ IsVillaniGuoInitialPerturbation N δN (boltzmannScaledMaxwellianPerturbation d 0) := by
  intro hh₀; have hmass := hh₀.2.2.2.1
  have h2M : ∀ x v, maxwellianPerturbation (boltzmannScaledMaxwellianPerturbation d 0) x v =
      2 * standardMaxwellian d v := fun x v ↦ by
    rw [maxwellianPerturbation_boltzmannScaledMaxwellian]
    simp [standardMaxwellian_apply, globalMaxwellian_apply]; ring
  simp_rw [h2M, Measure.volume_eq_prod] at hmass
  rw [integral_prod_snd_unitAddTorus (fun v ↦ 2 * standardMaxwellian d v), integral_const_mul,
    integral_standardMaxwellian d, mul_one] at hmass
  norm_num at hmass

/-- Hypothesis-sharpness counterexample for exponential relaxation: without unit-mass conservation,
`boltzmannScaledMaxwellianPerturbation 2` has Sobolev norm $\ge 1$ for all $t$ and never tends to
$0$. -/
theorem not_tendsto_phaseSobolevNorm_boltzmannScaledMaxwellian (N : ℕ) :
    ¬ Tendsto (fun t : ℝ ↦ phaseSobolevNorm N (boltzmannScaledMaxwellianPerturbation 2 t))
        atTop (nhds 0) := by
  have h1 : ∀ t : ℝ, (1 : ℝ) ≤ phaseSobolevNorm N (boltzmannScaledMaxwellianPerturbation 2 t) := by
    intro t
    have hcont : Continuous (Function.uncurry (boltzmannScaledMaxwellianPerturbation 2 t)) :=
      (contDiff_sqrt_standardMaxwellian 2).continuous.comp continuous_snd
    have hl2 : eLpNorm (Function.uncurry (boltzmannScaledMaxwellianPerturbation 2 t))
        2 (volume.prod volume) = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hcont.aestronglyMeasurable, ENNReal.toReal_ofNat]
      have hsq : ∀ p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖Function.uncurry (boltzmannScaledMaxwellianPerturbation 2 t) p‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (standardMaxwellian 2 p.2) := fun ⟨_, v⟩ ↦ by
        rw [Function.uncurry_apply_pair, boltzmannScaledMaxwellianPerturbation_apply,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two,
          Real.sq_sqrt (show 0 ≤ standardMaxwellian 2 v from
            (globalMaxwellian_pos (u := 0) one_pos one_pos v).le)]
      simp_rw [hsq]
      have hintM : Integrable (fun p : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          standardMaxwellian 2 p.2) (volume.prod volume) :=
        ((integrable_const (1 : ℝ)).mul_prod (integrable_standardMaxwellian 2)).congr
          (.of_forall fun _ ↦ by simp)
      rw [← ofReal_integral_eq_lintegral_ofReal hintM
        (.of_forall fun p ↦ (globalMaxwellian_pos (u := 0) one_pos one_pos p.2).le),
        integral_prod_snd_unitAddTorus, integral_standardMaxwellian 2, ENNReal.ofReal_one,
        ENNReal.one_rpow]
    simpa [phaseSobolevNorm_def] using ENNReal.toReal_mono
      (phaseSobolevENorm_boltzmannScaledMaxwellian_lt_top N t).ne
      (hl2.symm.le.trans <| eLpNorm_le_phaseSobolevENorm N
        (boltzmannScaledMaxwellianPerturbation 2 t))
  exact fun htend ↦ by
    have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (.of_forall h1); norm_num at hge

/-- Negative non-tautology witness for `IsPeriodicBoltzmannSolution` violating non-negativity. -/
theorem not_isPeriodicBoltzmannSolution_neg_shift (d N : ℕ) :
    ¬ IsPeriodicBoltzmannSolution N (gradCutoffKernel (d := d) 0 (fun _ ↦ 1))
      (fun _ _ v ↦ -Real.sqrt (standardMaxwellian d v) - 1) :=
  fun ⟨h0, _⟩ ↦ (maxwellianPerturbation_neg_shift_lt_zero d).not_ge (h0 0 le_rfl 0 0)
end StandardAxiomsWitnessesAndSharpness

/-! ### Section 5: Canonical Megatheorems and Standard `@[megatheorem_corollary]` Consequences -/

section MegatheoremsAndCorollaries

section MouhotVillaniCorollaries
variable {d : ℕ} {nu lam₀ mu₀ lam' : ℝ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}

end MouhotVillaniCorollaries

/-- **Villani–Guo collisional hypocoercivity and global stability near global Maxwellians**
(Y. Guo, *Indiana Univ. Math. J.* 53 (2004), 1081–1094;
C. Villani, *Mem. Amer. Math. Soc.* 202 (2009), no. 950):
for $d \ge 2$, hard-potential Grad angular-cutoff kernel with $\gamma \in [0, 1]$ and
`IsGradCutoffProfile d b`, and $N \ge d + 2$, there exist $\delta_N > 0$, $C_N \ge 1$, and
$\lambda_\star > 0$ such that every admissible smooth ($H^\infty$) conserved-moment perturbation
$h_0$ with $\lVert h_0 \rVert_{H^N} \le \delta_N$ generates a unique locally uniformly bounded
global classical periodic Boltzmann solution decaying exponentially in
$H^N(\mathbb{T}^d \times \mathbb{R}^d)$ at rate $C_N e^{-\lambda_\star t}$. -/
theorem villaniGuo_boltzmann_hypocoercivity {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {N : ℕ} (hN : d + 2 ≤ N) :
    ∃ (δN CN lamStar : ℝ), 0 < δN ∧ 1 ≤ CN ∧ 0 < lamStar ∧
      ∀ (h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsVillaniGuoInitialPerturbation N δN h₀ →
          ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
            IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h ∧ h 0 = h₀ ∧
              (∀ h', IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h' → h' 0 = h₀ →
                ∀ t ≥ 0, h' t = h t) ∧
              ∀ t ≥ 0,
                phaseSobolevENorm N (h t) ≤
                  ENNReal.ofReal (CN * Real.exp (-lamStar * t)) * phaseSobolevENorm N h₀ ∧
                phaseSobolevNorm N (h t) ≤
                  CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀ :=
  exists_unique_villaniGuo_solution hd hγ₀ hγ₁ hb hN

section VillaniGuoCorollaries
variable {d M N : ℕ} {γ : ℝ} {b : ℝ → ℝ}

/-- Global existence and exponential $L^2(\mathbb{T}^d \times \mathbb{R}^d)$ relaxation of the
periodic Boltzmann distribution $f(t) = \mathcal{M} + \sqrt{\mathcal{M}} h(t)$ toward
`standardMaxwellian d`, deduced from `villaniGuo_boltzmann_hypocoercivity`. -/
theorem villaniGuo_boltzmann_l2_relaxation_to_maxwellian (hd : 2 ≤ d)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hb : IsGradCutoffProfile d b) (hN : d + 2 ≤ N) :
    ∃ (δN CN lamStar : ℝ), 0 < δN ∧ 1 ≤ CN ∧ 0 < lamStar ∧
      ∀ (h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsVillaniGuoInitialPerturbation N δN h₀ →
          ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
            IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h ∧ h 0 = h₀ ∧
              (∀ t ≥ 0,
                eLpNorm (Function.uncurry fun x v ↦
                    maxwellianPerturbation (h t) x v - standardMaxwellian d v)
                    2 (volume.prod volume) ≤
                  ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 4) *
                    (CN * Real.exp (-lamStar * t))) * phaseSobolevENorm N h₀) ∧
              Tendsto (fun t : ℝ ↦ (eLpNorm (Function.uncurry fun x v ↦
                  maxwellianPerturbation (h t) x v - standardMaxwellian d v)
                  2 (volume.prod volume)).toReal) atTop (nhds 0) := by
  obtain ⟨δN, CN, lamStar, hδ, hCN, hlam, hVG⟩ :=
    villaniGuo_boltzmann_hypocoercivity hd hγ₀ hγ₁ hb hN
  have hc : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  refine ⟨δN, CN, lamStar, hδ, hCN, hlam, fun h₀ hh₀ ↦ ?_⟩
  obtain ⟨h, hsol, h0, _, hdec⟩ := hVG h₀ hh₀
  refine ⟨h, hsol, h0, fun t ht ↦ ?_,
    tendsto_l2_maxwellianPerturbation_sub_zero_of_exp_decay (zero_le_one.trans hCN) hlam
      hh₀.phaseSobolevENorm_lt_top (fun t ht ↦ (hdec t ht).1)⟩
  refine (eLpNorm_maxwellianPerturbation_sub_le_phaseSobolevENorm N (h t)).trans ?_
  rw [ENNReal.ofReal_mul hc, mul_assoc]; gcongr; exact (hdec t ht).1

/-- Exponential Sobolev decay and asymptotic convergence $\lVert h(t) \rVert_{H^M} \to 0$ for every
lower Sobolev order $M \le N$, deduced from `villaniGuo_boltzmann_hypocoercivity`. -/
theorem villaniGuo_boltzmann_sobolev_decay_to_zero (hd : 2 ≤ d)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hb : IsGradCutoffProfile d b) (hMN : M ≤ N) (hN : d + 2 ≤ N) :
    ∃ (δN CN lamStar : ℝ), 0 < δN ∧ 1 ≤ CN ∧ 0 < lamStar ∧
      ∀ (h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsVillaniGuoInitialPerturbation N δN h₀ →
          ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
            IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h ∧ h 0 = h₀ ∧
              (∀ t ≥ 0,
                phaseSobolevENorm M (h t) ≤
                  ENNReal.ofReal (CN * Real.exp (-lamStar * t)) * phaseSobolevENorm N h₀ ∧
                phaseSobolevNorm M (h t) ≤
                  CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀) ∧
              Tendsto (fun t : ℝ ↦ phaseSobolevNorm M (h t)) atTop (nhds 0) := by
  obtain ⟨δN, CN, lamStar, hδ, hCN, hlam, hVG⟩ :=
    villaniGuo_boltzmann_hypocoercivity hd hγ₀ hγ₁ hb hN
  refine ⟨δN, CN, lamStar, hδ, hCN, hlam, fun h₀ hh₀ ↦ ?_⟩
  obtain ⟨h, hsol, h0, _, hdec⟩ := hVG h₀ hh₀
  have hM_le : ∀ t ≥ 0, phaseSobolevNorm M (h t) ≤
      CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀ := fun t ht ↦
    (ENNReal.toReal_mono (lt_of_le_of_lt (hdec t ht).1
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh₀.phaseSobolevENorm_lt_top)).ne
      (phaseSobolevENorm_mono hMN (h t))).trans (hdec t ht).2
  exact ⟨h, hsol, h0,
    fun t ht ↦ ⟨(phaseSobolevENorm_mono hMN (h t)).trans (hdec t ht).1, hM_le t ht⟩,
    tendsto_phaseSobolevNorm_zero_of_exp_decay hlam hM_le⟩
end VillaniGuoCorollaries
end MegatheoremsAndCorollaries
end MeasureTheory
