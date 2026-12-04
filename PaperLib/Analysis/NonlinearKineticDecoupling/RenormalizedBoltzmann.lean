module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannMildLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# DiPerna–Lions Renormalized Boltzmann Solutions and Global Existence
DiPerna–Lions renormalized weak formulation of $\partial_t f + v \cdot \nabla_x f = Q(f, f)$ on
$(0, \infty) \times \mathbb{R}^d_x \times \mathbb{R}^d_v$, global Boltzmann trajectories, (Lean with
standard axioms)
uniform dispersive $L \log L$ confinement and finite total entropy production, Darrozès detailed
balance, dispersing Gaussian base cases, hypothesis-sharpness counterexamples, and the unconditional
(under standard Lean axioms) DiPerna–Lions global existence theorem (DiPerna–Lions 1989, *Ann. of
Math.* 130, 321–366) with its dispersive confinement and conservation corollaries.

## Main declarations
- Weak formulation: `IsPhaseSpaceTest`, `phaseSpaceBumpTest`, `renormalizedBoltzmannTestIntegrand`,
  `SatisfiesRenormalizedBoltzmannEq`, `IsRenormalizedBoltzmannSolution`.
- Trajectories and dispersive confinement (under standard Lean axioms):
  `boltzmannDissipationIntegrand`,
  `IsBoltzmannTrajectory`, `boltzmannDispersiveProfile`, `boltzmannDispersiveEntropyConst`,
  `galileanShearEquiv`, `integral_boltzmannDispersiveProfile_moment_eq`,
  `integral_boltzmannDispersiveProfile_moment_le`, `integrable_boltzmannDispersiveProfile_full`,
  `integral_boltzmannDispersiveProfile_llogl_add_dissipation_le`,
  `integrableOn_phaseBoltzmannEntropyDissipation_Ioi`,
  `integral_phaseBoltzmannEntropyDissipation_Ioi_le`.
- Detailed balance, base cases, and sharpness (under standard Lean axioms):
  `boltzmannEntropyDissipation_globalMaxwellian`, `phaseBoltzmannEntropyDissipation_eq_zero_iff`,
  `dispersingGaussian`, `satisfiesRenormalizedBoltzmannEq_dispersingGaussian`,
  `isRenormalizedBoltzmannSolution_dispersingGaussian`, `isBoltzmannTrajectory_dispersingGaussian`,
  `exists_not_satisfiesRenormalizedBoltzmannEq`, `exists_not_isRenormalizedBoltzmannSolution`,
  `exists_not_isBoltzmannTrajectory`, `not_exists_isBoltzmannTrajectory_of_neg_initial`,
  `not_exists_isBoltzmannTrajectory_of_unbounded_initial`.
- Global existence and unconditional corollaries (under standard Lean axioms):
  `diPernaLions_global_renormalized_boltzmann`, `diPernaLions_boltzmann_uniform_llogl_bound`,
  `diPernaLions_boltzmann_total_entropy_production_le`,
  `diPernaLions_boltzmann_exists_conserving_mass_momentum_energy`.
-/

@[expose] public section

open scoped ContDiff ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Phase-Space Test Functions and Renormalized Boltzmann Weak Formulation -/

section RenormalizedWeakFormulation

/-- Smooth compactly supported space-time-velocity test function
$\varphi \in C_c^\infty((0, \infty) \times \mathbb{R}^d_x \times \mathbb{R}^d_v)$. -/
def IsPhaseSpaceTest (d : ℕ)
    (φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ

section PhaseSpaceTestProps
variable {d : ℕ} {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
/-- Definitional characterization of `IsPhaseSpaceTest`. -/
@[simp, grind =]
lemma isPhaseSpaceTest_iff :
    IsPhaseSpaceTest d φ ↔
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := Iff.rfl
/-- Smoothness projection for `IsPhaseSpaceTest`. -/
lemma IsPhaseSpaceTest.contDiff (hφ : IsPhaseSpaceTest d φ) : ContDiff ℝ ∞ φ := hφ.1
/-- Compact-support projection for `IsPhaseSpaceTest`. -/
lemma IsPhaseSpaceTest.hasCompactSupport (hφ : IsPhaseSpaceTest d φ) :
    HasCompactSupport φ := hφ.2.1
/-- Positive-time support inclusion for `IsPhaseSpaceTest`. -/
lemma IsPhaseSpaceTest.tsupport_subset (hφ : IsPhaseSpaceTest d φ) :
    tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := hφ.2.2
end PhaseSpaceTestProps

/-- Smooth compactly supported unit bump test function centered at $(2, 0, 0)$ inside
$(0, \infty) \times \mathbb{R}^d_x \times \mathbb{R}^d_v$. -/
noncomputable def phaseSpaceBumpTest (d : ℕ) :
    ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
  (⟨1, 3 / 2, zero_lt_one, by norm_num⟩ :
    ContDiffBump ((2 : ℝ), ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d)))))

/-- `phaseSpaceBumpTest` evaluates to $1$ at its center $(2, 0, 0)$. -/
@[simp]
lemma phaseSpaceBumpTest_center (d : ℕ) : phaseSpaceBumpTest d (2, (0, 0)) = 1 :=
  (⟨1, 3 / 2, zero_lt_one, by norm_num⟩ :
    ContDiffBump ((2 : ℝ), ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))))
  ).one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

/-- The bump function `phaseSpaceBumpTest` is a valid phase-space test function. -/
lemma isPhaseSpaceTest_phaseSpaceBumpTest (d : ℕ) : IsPhaseSpaceTest d (phaseSpaceBumpTest d) := by
  let b : ContDiffBump
      ((2 : ℝ), ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d)))) :=
    ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  refine ⟨b.contDiff, b.hasCompactSupport, ?_⟩
  rw [show tsupport (phaseSpaceBumpTest d) = tsupport b from rfl, b.tsupport_eq]
  intro q hq
  have hdist : |q.1 - 2| ≤ 3 / 2 :=
    (Real.dist_eq q.1 2).symm.le.trans ((le_max_left _ _).trans (Metric.mem_closedBall.mp hq))
  exact ⟨Set.mem_Ioi.mpr (by linarith [(abs_le.mp hdist).1]), trivial⟩

/-- Non-vacuity witness: existence of a non-vanishing phase-space test function in dimension $2$. -/
theorem exists_isPhaseSpaceTest :
    ∃ φ : {φ : ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ //
        φ (2, (0, 0)) ≠ 0},
      IsPhaseSpaceTest 2 φ.1 :=
  ⟨⟨phaseSpaceBumpTest 2, by simp⟩, isPhaseSpaceTest_phaseSpaceBumpTest 2⟩

/-- Non-tautology witness: the constant function $1$ is not a phase-space test function. -/
theorem exists_not_isPhaseSpaceTest :
    ∃ φ : ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ,
      ¬ IsPhaseSpaceTest 2 φ :=
  ⟨fun _ ↦ 1, fun h ↦ (Set.mem_Ioi.mp (h.tsupport_subset
    (subset_tsupport (fun _ ↦ (1 : ℝ)) (a := (0, (0, 0))) one_ne_zero)).1).false⟩

/-- Pointwise space-time-velocity test integrand in the DiPerna–Lions renormalized Boltzmann weak
formulation for kernel $B$, renormalizer $\beta$, density $f$, and test function $\varphi$. -/
noncomputable def renormalizedBoltzmannTestIntegrand {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  β (f q.1 q.2.1 q.2.2) *
      (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2) +
    derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
      boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q

/-- Evaluation formula for `renormalizedBoltzmannTestIntegrand`. -/
@[simp, grind =]
lemma renormalizedBoltzmannTestIntegrand_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    renormalizedBoltzmannTestIntegrand B β f φ q =
      β (f q.1 q.2.1 q.2.2) *
          (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2) +
        derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
          boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q := rfl

/-- Distributional DiPerna–Lions renormalized Boltzmann equation
$\partial_t \beta(f) + v \cdot \nabla_x \beta(f) = \beta'(f) Q(f, f)$ on
$(0, \infty) \times \mathbb{R}^d_x \times \mathbb{R}^d_v$ for all admissible renormalizers
$\beta$. -/
def SatisfiesRenormalizedBoltzmannEq {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ β : ℝ → ℝ, IsAdmissibleRenormalizer β →
    ∀ φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ, IsPhaseSpaceTest d φ →
      Integrable (renormalizedBoltzmannTestIntegrand B β f φ) volume ∧
        ∫ q, renormalizedBoltzmannTestIntegrand B β f φ q = 0

/-- DiPerna–Lions global renormalized solution
$f \in C([0, \infty); L^1(\mathbb{R}^d_x \times \mathbb{R}^d_v))$ of the nonlinear Boltzmann
equation $\partial_t f + v \cdot \nabla_x f = Q(f, f)$ with kernel $B$. -/
def IsRenormalizedBoltzmannSolution {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ f t x v) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (fun p : _ × _ ↦ f t p.1 p.2) volume) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
      eLpNorm (fun p : _ × _ ↦ f t p.1 p.2 - f t₀ p.1 p.2) 1 volume < ENNReal.ofReal ε) ∧
    (∀ᵐ (q : ℝ × (_ × _)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2)
        (volume.prod (sphereSurfaceMeasure d))) ∧
    (∀ᵐ (q : ℝ × (_ × _)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume) ∧
    LocallyIntegrableOn (fun q : ℝ × (_ × _) ↦
        boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    LocallyIntegrableOn (fun q : ℝ × (_ × _) ↦
        boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    SatisfiesRenormalizedBoltzmannEq B f

section SolutionProps
variable {d : ℕ} {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Definitional characterization of `SatisfiesRenormalizedBoltzmannEq`. -/
@[grind =]
lemma satisfiesRenormalizedBoltzmannEq_iff :
    SatisfiesRenormalizedBoltzmannEq B f ↔
      ∀ β : ℝ → ℝ, IsAdmissibleRenormalizer β →
        ∀ φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ,
          IsPhaseSpaceTest d φ →
          Integrable (renormalizedBoltzmannTestIntegrand B β f φ) volume ∧
            ∫ q, renormalizedBoltzmannTestIntegrand B β f φ q = 0 := Iff.rfl

/-- Integrability of the renormalized test integrand for `SatisfiesRenormalizedBoltzmannEq`. -/
lemma SatisfiesRenormalizedBoltzmannEq.integrable (hf : SatisfiesRenormalizedBoltzmannEq B f)
    {β : ℝ → ℝ} (hβ : IsAdmissibleRenormalizer β)
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ : IsPhaseSpaceTest d φ) :
    Integrable (renormalizedBoltzmannTestIntegrand B β f φ) volume := (hf β hβ φ hφ).1

/-- Vanishing of the renormalized weak pairing for `SatisfiesRenormalizedBoltzmannEq`. -/
lemma SatisfiesRenormalizedBoltzmannEq.integral_eq_zero (hf : SatisfiesRenormalizedBoltzmannEq B f)
    {β : ℝ → ℝ} (hβ : IsAdmissibleRenormalizer β)
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ : IsPhaseSpaceTest d φ) :
    ∫ q, renormalizedBoltzmannTestIntegrand B β f φ q = 0 := (hf β hβ φ hφ).2

/-- Definitional characterization of `IsRenormalizedBoltzmannSolution`. -/
@[grind =]
lemma isRenormalizedBoltzmannSolution_iff :
    IsRenormalizedBoltzmannSolution B f ↔
      (∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ f t x v) ∧
        (∀ t : ℝ, 0 ≤ t → Integrable (fun p : _ × _ ↦ f t p.1 p.2) volume) ∧
        (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
          eLpNorm (fun p : _ × _ ↦ f t p.1 p.2 - f t₀ p.1 p.2) 1 volume < ENNReal.ofReal ε) ∧
        (∀ᵐ (q : ℝ × (_ × _)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
          Integrable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2)
            (volume.prod (sphereSurfaceMeasure d))) ∧
        (∀ᵐ (q : ℝ × (_ × _)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
          Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume) ∧
        LocallyIntegrableOn (fun q : ℝ × (_ × _) ↦
            boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
        LocallyIntegrableOn (fun q : ℝ × (_ × _) ↦
            boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
        SatisfiesRenormalizedBoltzmannEq B f := Iff.rfl

/-- Non-negativity projection for `IsRenormalizedBoltzmannSolution`. -/
lemma IsRenormalizedBoltzmannSolution.nonneg (hf : IsRenormalizedBoltzmannSolution B f) :
    ∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ f t x v := hf.1
/-- Phase-space $L^1$ integrability projection for `IsRenormalizedBoltzmannSolution`. -/
lemma IsRenormalizedBoltzmannSolution.integrable (hf : IsRenormalizedBoltzmannSolution B f) :
    ∀ t : ℝ, 0 ≤ t → Integrable (fun p : _ × _ ↦ f t p.1 p.2) volume := hf.2.1
/-- Time continuity in $L^1$ for `IsRenormalizedBoltzmannSolution`. -/
lemma IsRenormalizedBoltzmannSolution.continuous_l1 (hf : IsRenormalizedBoltzmannSolution B f) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
      eLpNorm (fun p : _ × _ ↦ f t p.1 p.2 - f t₀ p.1 p.2) 1 volume < ENNReal.ofReal ε := hf.2.2.1
/-- Almost-everywhere integrability of the gain inner integrand for a renormalized solution. -/
lemma IsRenormalizedBoltzmannSolution.ae_integrable_gainInner
    (hf : IsRenormalizedBoltzmannSolution B f) :
    ∀ᵐ (q : ℝ × (_ × _)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2)
        (volume.prod (sphereSurfaceMeasure d)) := hf.2.2.2.1
/-- Almost-everywhere integrability of the loss inner integrand for a renormalized solution. -/
lemma IsRenormalizedBoltzmannSolution.ae_integrable_lossInner
    (hf : IsRenormalizedBoltzmannSolution B f) :
    ∀ᵐ (q : ℝ × (_ × _)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume := hf.2.2.2.2.1
/-- Local integrability of the renormalized gain operator $Q^+(f, f)/(1 + f)$. -/
lemma IsRenormalizedBoltzmannSolution.locallyIntegrableOn_gain
    (hf : IsRenormalizedBoltzmannSolution B f) :
    LocallyIntegrableOn (fun q : ℝ × (_ × _) ↦
        boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := hf.2.2.2.2.2.1
/-- Local integrability of the renormalized loss operator $Q^-(f, f)/(1 + f)$. -/
lemma IsRenormalizedBoltzmannSolution.locallyIntegrableOn_loss
    (hf : IsRenormalizedBoltzmannSolution B f) :
    LocallyIntegrableOn (fun q : ℝ × (_ × _) ↦
        boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := hf.2.2.2.2.2.2.1
/-- Weak renormalized Boltzmann equation projection for `IsRenormalizedBoltzmannSolution`. -/
lemma IsRenormalizedBoltzmannSolution.satisfiesRenormalizedBoltzmannEq
    (hf : IsRenormalizedBoltzmannSolution B f) :
    SatisfiesRenormalizedBoltzmannEq B f := hf.2.2.2.2.2.2.2

end SolutionProps

end RenormalizedWeakFormulation

/-! ### Section 2: Global Boltzmann Trajectories and Dispersive $L \log L$ Confinement -/

section BoltzmannTrajectoryAndConfinement

/-- Pointwise two-particle collisional entropy dissipation integrand
$B(v - v_*, \omega)(g(v') g(v_*') - g(v) g(v_*)) \log\frac{g(v') g(v_*')}{g(v) g(v_*)}$ on
$(\mathbb{R}^d \times \mathbb{R}^d) \times \mathbb{S}^{d-1}$. -/
noncomputable def boltzmannDissipationIntegrand {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  B (q.1.1 - q.1.2) q.2 *
    (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
      g q.1.1 * g q.1.2) *
    Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) *
      g (elasticPostVelStar q.1.1 q.1.2 q.2)) / (g q.1.1 * g q.1.2))

/-- Evaluation formula for `boltzmannDissipationIntegrand`. -/
@[simp, grind =]
lemma boltzmannDissipationIntegrand_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    boltzmannDissipationIntegrand B g q = B (q.1.1 - q.1.2) q.2 *
      (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
        g q.1.1 * g q.1.2) *
      Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) *
        g (elasticPostVelStar q.1.1 q.1.2 q.2)) / (g q.1.1 * g q.1.2)) := rfl

/-- Trajectory predicate for a global DiPerna–Lions renormalized Boltzmann Cauchy solution
$f \in C([0, \infty); L^1(\mathbb{R}^d_x \times \mathbb{R}^d_v))$ starting from $f(0) = f_0$,
satisfying mass and momentum conservation, Galilean dispersion confinement, spatial and collisional
dissipation integrability and zero-product detailed-balance compatibility, and the global Boltzmann
entropy production inequality for all $t \ge 0$. -/
def IsBoltzmannTrajectory {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsRenormalizedBoltzmannSolution B f ∧ f 0 = f₀ ∧
    (∀ t : ℝ, 0 ≤ t → (∫ p : _ × _, f t p.1 p.2) = ∫ p : _ × _, f₀ p.1 p.2) ∧
    (∀ t : ℝ, 0 ≤ t →
      Integrable (fun p : _ × _ ↦ f t p.1 p.2 • p.2) volume ∧
      (∫ p : _ × _, f t p.1 p.2 • p.2) = ∫ p : _ × _, f₀ p.1 p.2 • p.2) ∧
    (∀ t : ℝ, 0 ≤ t →
      Integrable (fun p : _ × _ ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
      (∫ p : _ × _, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤
        ∫ p : _ × _, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi 0),
      Integrable (fun x ↦ boltzmannEntropyDissipation B (f s x)) volume) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
      Integrable (boltzmannDissipationIntegrand B (f s x))
        ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) * f s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            f s x q.1.1 * f s x q.1.2 = 0)) ∧
    ∀ t : ℝ, 0 ≤ t →
      Integrable (fun p : _ × _ ↦ f t p.1 p.2 * |Real.log (f t p.1 p.2)|) volume ∧
      0 ≤ phaseBoltzmannEntropyDissipation B (f t) ∧
      IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) (Set.Ioc 0 t) volume ∧
      phaseBoltzmannHFunctional (f t) +
          (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
        phaseBoltzmannHFunctional f₀

/-- Galilean free-streaming dispersive profile $g(t, y, v) = f(t, y + t v, v)$. -/
def boltzmannDispersiveProfile {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f t (y + t • v) v

/-- Evaluation formula for `boltzmannDispersiveProfile`. -/
@[simp, grind =]
lemma boltzmannDispersiveProfile_apply {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    boltzmannDispersiveProfile f t y v = f t (y + t • v) v := rfl

/-- Universal dimensional Carleman–Grad entropy constant $K_d = 4 e^{-1} (4 \pi)^d > 0$. -/
noncomputable def boltzmannDispersiveEntropyConst (d : ℕ) : ℝ :=
  4 * Real.exp (-1) * (4 * Real.pi) ^ d

/-- Evaluation formula for `boltzmannDispersiveEntropyConst`. -/
@[simp, grind =]
lemma boltzmannDispersiveEntropyConst_apply (d : ℕ) :
    boltzmannDispersiveEntropyConst d = 4 * Real.exp (-1) * (4 * Real.pi) ^ d := rfl

/-- Galilean free-streaming phase-space shear $(y, v) \mapsto (y + t v, v)$ as a measurable
automorphism of $\mathbb{R}^d_y \times \mathbb{R}^d_v$. -/
def galileanShearEquiv {d : ℕ} (t : ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (p.1 + t • p.2, p.2)
  invFun p := (p.1 - t • p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

section TrajectoryProps
variable {d : ℕ} {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Definitional characterization of `IsBoltzmannTrajectory`. -/
@[grind =]
lemma isBoltzmannTrajectory_iff :
    IsBoltzmannTrajectory B f₀ f ↔
      IsRenormalizedBoltzmannSolution B f ∧ f 0 = f₀ ∧
        (∀ t : ℝ, 0 ≤ t → (∫ p : _ × _, f t p.1 p.2) = ∫ p : _ × _, f₀ p.1 p.2) ∧
        (∀ t : ℝ, 0 ≤ t →
          Integrable (fun p : _ × _ ↦ f t p.1 p.2 • p.2) volume ∧
          (∫ p : _ × _, f t p.1 p.2 • p.2) = ∫ p : _ × _, f₀ p.1 p.2 • p.2) ∧
        (∀ t : ℝ, 0 ≤ t →
          Integrable (fun p : _ × _ ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
          (∫ p : _ × _, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤
            ∫ p : _ × _, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) ∧
        (∀ᵐ s ∂volume.restrict (Set.Ioi 0),
          Integrable (fun x ↦ boltzmannEntropyDissipation B (f s x)) volume) ∧
        (∀ᵐ s ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
          Integrable (boltzmannDissipationIntegrand B (f s x))
            ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
        (∀ᵐ s ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
          ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
            0 < B (q.1.1 - q.1.2) q.2 →
              (f s x (elasticPostVel q.1.1 q.1.2 q.2) *
                f s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
                f s x q.1.1 * f s x q.1.2 = 0)) ∧
        ∀ t : ℝ, 0 ≤ t →
          Integrable (fun p : _ × _ ↦ f t p.1 p.2 * |Real.log (f t p.1 p.2)|) volume ∧
          0 ≤ phaseBoltzmannEntropyDissipation B (f t) ∧
          IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) (Set.Ioc 0 t) volume ∧
          phaseBoltzmannHFunctional (f t) +
              (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
            phaseBoltzmannHFunctional f₀ := Iff.rfl

/-- Underlying `IsRenormalizedBoltzmannSolution` projection for `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.isRenormalizedBoltzmannSolution (hf : IsBoltzmannTrajectory B f₀ f) :
    IsRenormalizedBoltzmannSolution B f := hf.1
/-- Initial-datum agreement $f(0) = f_0$ for `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.initial_eq (hf : IsBoltzmannTrajectory B f₀ f) : f 0 = f₀ := hf.2.1
/-- Total mass conservation along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.integral_mass_eq (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) : (∫ p : _ × _, f t p.1 p.2) = ∫ p : _ × _, f₀ p.1 p.2 := hf.2.2.1 t ht
/-- Momentum integrability along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.integrable_momentum (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun p : _ × _ ↦ f t p.1 p.2 • p.2) volume := (hf.2.2.2.1 t ht).1
/-- Total momentum conservation along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.integral_momentum_eq (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ p : _ × _, f t p.1 p.2 • p.2) = ∫ p : _ × _, f₀ p.1 p.2 • p.2 := (hf.2.2.2.1 t ht).2
/-- Galilean second-moment integrability along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.integrable_galilean (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun p : _ × _ ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume :=
  (hf.2.2.2.2.1 t ht).1
/-- Galilean dispersion second-moment confinement bound along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.integral_galilean_le (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ p : _ × _, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤
      ∫ p : _ × _, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2 := (hf.2.2.2.2.1 t ht).2
/-- Almost-everywhere integrability of spatial entropy dissipation along a trajectory. -/
lemma IsBoltzmannTrajectory.ae_integrable_spatial_dissipation
    (hf : IsBoltzmannTrajectory B f₀ f) :
    ∀ᵐ s ∂volume.restrict (Set.Ioi 0),
      Integrable (fun x ↦ boltzmannEntropyDissipation B (f s x)) volume := hf.2.2.2.2.2.1
/-- Almost-everywhere integrability of the two-particle dissipation integrand. -/
lemma IsBoltzmannTrajectory.ae_integrable_dissipationIntegrand
    (hf : IsBoltzmannTrajectory B f₀ f) :
    ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
      Integrable (boltzmannDissipationIntegrand B (f s x))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) := hf.2.2.2.2.2.2.1
/-- Zero-product detailed-balance compatibility along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.ae_mul_postVel_eq_zero_iff (hf : IsBoltzmannTrajectory B f₀ f) :
    ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) * f s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            f s x q.1.1 * f s x q.1.2 = 0) := hf.2.2.2.2.2.2.2.1
/-- Phase-space $L \log L$ integrability along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.integrable_mul_abs_log (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun p : _ × _ ↦ f t p.1 p.2 * |Real.log (f t p.1 p.2)|) volume :=
  (hf.2.2.2.2.2.2.2.2 t ht).1
/-- Non-negativity of phase-space entropy dissipation along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.dissipation_nonneg (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ phaseBoltzmannEntropyDissipation B (f t) := (hf.2.2.2.2.2.2.2.2 t ht).2.1
/-- Integrability of phase-space entropy dissipation on $(0, t]$ along a trajectory. -/
lemma IsBoltzmannTrajectory.integrableOn_dissipation (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) (Set.Ioc 0 t) volume :=
  (hf.2.2.2.2.2.2.2.2 t ht).2.2.1
/-- Global Boltzmann $H$-inequality along `IsBoltzmannTrajectory`. -/
lemma IsBoltzmannTrajectory.global_h_inequality (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    phaseBoltzmannHFunctional (f t) +
        (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
      phaseBoltzmannHFunctional f₀ := (hf.2.2.2.2.2.2.2.2 t ht).2.2.2

/-- Forward evaluation formula for `galileanShearEquiv`. -/
@[simp, grind =]
lemma galileanShearEquiv_apply (t : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    galileanShearEquiv t p = (p.1 + t • p.2, p.2) := rfl
/-- Inverse evaluation formula for `galileanShearEquiv`. -/
@[simp, grind =]
lemma galileanShearEquiv_symm_apply (t : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (galileanShearEquiv t).symm p = (p.1 - t • p.2, p.2) := rfl

private lemma measurePreserving_galileanShear_fun (t : ℝ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (p.1 + t • p.2, p.2)) volume volume := by
  have hsk : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2 + t • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun v x ↦ x + t • v) (by fun_prop)
      (Filter.Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (t • v)).map_eq)
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.comp (hsk.comp Measure.measurePreserving_swap)

/-- Volume preservation of `galileanShearEquiv` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
lemma measurePreserving_galileanShearEquiv (t : ℝ) :
    MeasurePreserving (galileanShearEquiv (d := d) t) volume volume :=
  measurePreserving_galileanShear_fun t

/-- Bochner integral invariance under the Galilean shear $(y, v) \mapsto (y + t v, v)$. -/
lemma integral_galileanShear_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E) :
    (∫ p : _ × _, g (p.1 + t • p.2, p.2)) = ∫ p : _ × _, g p :=
  (measurePreserving_galileanShearEquiv t).integral_comp' g

/-- Integrability invariance under the Galilean shear $(y, v) \mapsto (y + t v, v)$. -/
lemma integrable_galileanShear_comp_iff {E : Type*} [NormedAddCommGroup E] (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E) :
    Integrable (fun p : _ × _ ↦ g (p.1 + t • p.2, p.2)) volume ↔ Integrable g volume :=
  (measurePreserving_galileanShearEquiv t).integrable_comp_emb
    (galileanShearEquiv t).measurableEmbedding

/-- Galilean free-streaming invariance
$\mathcal{H}_{\mathrm{Boltz}}(g(t)) = \mathcal{H}_{\mathrm{Boltz}}(f(t))$. -/
lemma phaseBoltzmannHFunctional_boltzmannDispersiveProfile (t : ℝ) :
    phaseBoltzmannHFunctional (boltzmannDispersiveProfile f t) =
      phaseBoltzmannHFunctional (f t) := by
  rw [phaseBoltzmannHFunctional_def, phaseBoltzmannHFunctional_def]
  exact integral_galileanShear_comp t (fun p ↦ f t p.1 p.2 * Real.log (f t p.1 p.2))

private lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖v‖ ^ 2)) volume :=
  (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := (c : ℂ)) (by simpa using hc) 0 0).norm.congr
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
      have hre : (-(c : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-c * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.ofReal_re])

private lemma integral_exp_neg_quarter_norm_sq :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) = (4 * Real.pi) ^ d := by
  have h1 : (∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) =
      (4 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 4),
      finrank_euclideanSpace, Fintype.card_fin]; congr 1; ring
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) = fun p ↦
      Real.exp (-(1 / 4 : ℝ) * ‖p.1‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖p.2‖ ^ 2) by
    funext p; rw [← Real.exp_add]; congr 1; ring, Measure.volume_eq_prod, integral_prod_mul
    (f := fun x ↦ Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2))
    (g := fun v ↦ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)), h1, ← Real.rpow_add (by positivity),
    add_halves, Real.rpow_natCast]

private lemma integrable_exp_neg_quarter_galilean (t : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) volume := by
  rw [← integrable_galileanShear_comp_iff t, show (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖(p.1 + t • p.2) - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) =
      fun p ↦ Real.exp (-(1 / 4 : ℝ) * ‖p.1‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖p.2‖ ^ 2) by
    funext p; simp [← Real.exp_add]; ring_nf, Measure.volume_eq_prod]
  exact (integrable_exp_neg_mul_norm_sq (by positivity)).mul_prod
    (integrable_exp_neg_mul_norm_sq (by positivity))

private lemma mul_abs_log_le_mul_log_add {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    s * |Real.log s| ≤ s * Real.log s + r * s + 4 * Real.exp (-1) * Real.exp (-r / 4) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [Real.log_zero, abs_zero, mul_zero, add_zero, zero_add]; positivity
  · rcases le_or_gt 1 s with hs1 | hs1
    · rw [abs_of_nonneg (Real.log_nonneg hs1)]
      nlinarith [mul_nonneg hr hs, Real.exp_pos (-1), Real.exp_pos (-r / 4)]
    · rw [abs_of_neg (Real.log_neg hs_pos hs1)]
      by_cases hlog : -Real.log s ≤ r / 2
      · nlinarith [Real.exp_pos (-1), Real.exp_pos (-r / 4)]
      · push Not at hlog
        have hexp_le := Real.exp_le_exp.mpr (show Real.log s / 2 ≤ -r / 4 by linarith)
        have h1 := Real.add_one_le_exp (-Real.log s / 2 - 1)
        have hexp_prod : Real.exp (Real.log s) * Real.exp (-Real.log s / 2 - 1) =
            Real.exp (-1) * Real.exp (Real.log s / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [Real.exp_log hs_pos] at hexp_prod
        nlinarith [mul_nonneg hr hs, Real.exp_pos (-1)]

/-- Additive split of `(boltzmannInitialBound f₀).toReal` along a Boltzmann trajectory. -/
lemma boltzmannInitialBound_toReal_split (hf : IsBoltzmannTrajectory B f₀ f) :
    (boltzmannInitialBound f₀).toReal =
      (∫ p : _ × _, f₀ p.1 p.2) + (∫ p : _ × _, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) +
        ∫ p : _ × _, f₀ p.1 p.2 * |Real.log (f₀ p.1 p.2)| := by
  have heq := hf.initial_eq
  have hnn : ∀ p : _ × _, 0 ≤ f₀ p.1 p.2 :=
    fun p ↦ heq ▸ hf.isRenormalizedBoltzmannSolution.nonneg 0 le_rfl p.1 p.2
  have hm := heq ▸ hf.isRenormalizedBoltzmannSolution.integrable 0 le_rfl
  have hg : Integrable (fun p : _ × _ ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) volume := by
    simpa [heq] using hf.integrable_galilean (le_rfl : (0 : ℝ) ≤ 0)
  have hl := heq ▸ hf.integrable_mul_abs_log (le_rfl : (0 : ℝ) ≤ 0)
  have h12 : Integrable (fun p : _ × _ ↦ f₀ p.1 p.2 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2)
      volume := hm.add hg
  have hsum : Integrable (fun p : _ × _ ↦
      f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) volume :=
    (h12.add hl).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp [Pi.add_apply]; ring)
  rw [boltzmannInitialBound_def, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p ↦ mul_nonneg (hnn p) (by positivity))
    hsum.aestronglyMeasurable, integral_congr_ae (Filter.Eventually.of_forall fun p : _ × _ ↦
      show f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|) =
        (f₀ p.1 p.2 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) +
          f₀ p.1 p.2 * |Real.log (f₀ p.1 p.2)| by ring),
    integral_add h12 hl, integral_add hm hg]

/-- Exact mass-and-Galilean-moment change-of-variables identity for `boltzmannDispersiveProfile`. -/
theorem integral_boltzmannDispersiveProfile_moment_eq (t : ℝ) :
    (∫ p : _ × _, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannDispersiveProfile f t p.1 p.2) =
      ∫ p : _ × _, (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2 := by
  simpa only [boltzmannDispersiveProfile_apply, add_sub_cancel_right] using
    integral_galileanShear_comp t (fun p ↦ (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2)

/-- Uniform mass and second-moment confinement for the dispersive profile
$g(t, y, v) = f(t, y + t v, v)$ along any Boltzmann trajectory. -/
theorem integral_boltzmannDispersiveProfile_moment_le (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ p : _ × _, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannDispersiveProfile f t p.1 p.2) ≤
      (boltzmannInitialBound f₀).toReal := by
  rw [integral_boltzmannDispersiveProfile_moment_eq, boltzmannInitialBound_toReal_split hf]
  have hsplit : (∫ p : _ × _, (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) =
      (∫ p : _ × _, f t p.1 p.2) + ∫ p : _ × _, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2 :=
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)).trans
      (integral_add (hf.isRenormalizedBoltzmannSolution.integrable t ht)
        (hf.integrable_galilean ht))
  have hl_nn : 0 ≤ ∫ p : _ × _, f₀ p.1 p.2 * |Real.log (f₀ p.1 p.2)| := integral_nonneg fun p ↦
    mul_nonneg (hf.initial_eq ▸ hf.isRenormalizedBoltzmannSolution.nonneg 0 le_rfl p.1 p.2)
      (abs_nonneg _)
  linarith [hsplit, hf.integral_mass_eq ht, hf.integral_galilean_le ht, hl_nn]

private lemma integrable_mul_log_of_trajectory (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun p : _ × _ ↦ f t p.1 p.2 * Real.log (f t p.1 p.2)) volume := by
  have hm := (hf.isRenormalizedBoltzmannSolution.integrable t ht).aestronglyMeasurable
  exact (hf.integrable_mul_abs_log ht).mono'
    (hm.mul (Real.measurable_log.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hf.isRenormalizedBoltzmannSolution.nonneg t ht p.1 p.2)])

private lemma integrable_boltzmannDispersiveProfile_moment (hf : IsBoltzmannTrajectory B f₀ f)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : _ × _ ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannDispersiveProfile f t p.1 p.2) volume :=
  ((integrable_galileanShear_comp_iff t
      (fun q : _ × _ ↦ f t q.1 q.2 + (‖q.1 - t • q.2‖ ^ 2 + ‖q.2‖ ^ 2) * f t q.1 q.2)).mpr
    ((hf.isRenormalizedBoltzmannSolution.integrable t ht).add (hf.integrable_galilean ht))).congr
    (Filter.Eventually.of_forall fun _ ↦ by
      simp only [boltzmannDispersiveProfile_apply, add_sub_cancel_right]; ring)

private lemma integrable_boltzmannDispersiveProfile_mul_abs_log (hf : IsBoltzmannTrajectory B f₀ f)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : _ × _ ↦ boltzmannDispersiveProfile f t p.1 p.2 *
        |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|) volume :=
  (integrable_galileanShear_comp_iff t
    (fun q ↦ f t q.1 q.2 * |Real.log (f t q.1 q.2)|)).mpr (hf.integrable_mul_abs_log ht)

/-- Integrability of the full dispersive moment-and-$L \log L$ integrand along any trajectory. -/
theorem integrable_boltzmannDispersiveProfile_full (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun p : _ × _ ↦ boltzmannDispersiveProfile f t p.1 p.2 *
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|)) volume :=
  ((integrable_boltzmannDispersiveProfile_moment hf ht).add
    (integrable_boltzmannDispersiveProfile_mul_abs_log hf ht)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Under standard Lean axioms, uniform dispersive moment-and-$L \log L$ confinement and
finite-horizon entropy
production bound along any Boltzmann trajectory: for every $t \ge 0$,
$\iint g(t, y, v) (1 + \lVert y \rVert^2 + \lVert v \rVert^2 + \lvert \log g(t, y, v) \rvert)
\, dy \, dv + \int_0^t D(f)(s) \, ds \le 3 \mathcal{E}_0(f_0) + K_d$. -/
theorem integral_boltzmannDispersiveProfile_llogl_add_dissipation_le
    (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : _ × _, boltzmannDispersiveProfile f t p.1 p.2 *
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|)) +
      (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
      3 * (boltzmannInitialBound f₀).toReal + boltzmannDispersiveEntropyConst d := by
  have hfull_split : (∫ p : _ × _, boltzmannDispersiveProfile f t p.1 p.2 *
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|)) =
      (∫ p : _ × _, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannDispersiveProfile f t p.1 p.2) +
      ∫ p : _ × _, boltzmannDispersiveProfile f t p.1 p.2 *
        |Real.log (boltzmannDispersiveProfile f t p.1 p.2)| :=
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)).trans
      (integral_add (integrable_boltzmannDispersiveProfile_moment hf ht)
        (integrable_boltzmannDispersiveProfile_mul_abs_log hf ht))
  have hg_sh : (∫ p : _ × _, boltzmannDispersiveProfile f t p.1 p.2 *
        |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|) =
      ∫ p : _ × _, f t p.1 p.2 * |Real.log (f t p.1 p.2)| := by
    simpa only [boltzmannDispersiveProfile_apply] using
      integral_galileanShear_comp t (fun p ↦ f t p.1 p.2 * |Real.log (f t p.1 p.2)|)
  have hexp_int := integrable_exp_neg_quarter_galilean (d := d) t
  have hexp_val : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      4 * Real.exp (-1) * Real.exp (-(‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) =
      boltzmannDispersiveEntropyConst d := by
    rw [integral_const_mul, ← integral_galileanShear_comp t]
    simp only [add_sub_cancel_right, integral_exp_neg_quarter_norm_sq,
      boltzmannDispersiveEntropyConst_apply]
  have hlog_t := integrable_mul_log_of_trajectory hf ht
  have h12 : Integrable (fun p : _ × _ ↦ f t p.1 p.2 * Real.log (f t p.1 p.2) +
      (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume :=
    hlog_t.add (hf.integrable_galilean ht)
  have hpt : (∫ p : _ × _, f t p.1 p.2 * |Real.log (f t p.1 p.2)|) ≤ phaseBoltzmannHFunctional (f t)
      + (∫ p : _ × _, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) +
      boltzmannDispersiveEntropyConst d := by
    refine (integral_mono (hf.integrable_mul_abs_log ht) (h12.add (hexp_int.const_mul _)) fun p ↦
      mul_abs_log_le_mul_log_add (hf.isRenormalizedBoltzmannSolution.nonneg t ht p.1 p.2)
        (by positivity)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add h12 (hexp_int.const_mul _), integral_add hlog_t (hf.integrable_galilean ht),
      hexp_val, phaseBoltzmannHFunctional_def]
  have hf0_nn : ∀ p : _ × _, 0 ≤ f₀ p.1 p.2 :=
    fun p ↦ hf.initial_eq ▸ hf.isRenormalizedBoltzmannSolution.nonneg 0 le_rfl p.1 p.2
  have hf0_h : phaseBoltzmannHFunctional f₀ ≤ ∫ p : _ × _, f₀ p.1 p.2 * |Real.log (f₀ p.1 p.2)| :=
    phaseBoltzmannHFunctional_def f₀ ▸ integral_mono
      (hf.initial_eq ▸ integrable_mul_log_of_trajectory hf le_rfl)
      (hf.initial_eq ▸ hf.integrable_mul_abs_log le_rfl)
      fun p ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hf0_nn p)
  have hm_nn := integral_nonneg (μ := volume) (f := fun p : _ × _ ↦ f₀ p.1 p.2) hf0_nn
  have hg_nn := integral_nonneg (μ := volume)
    (f := fun p : _ × _ ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2)
    fun p ↦ mul_nonneg (by positivity) (hf0_nn p)
  have hl_nn := integral_nonneg (μ := volume)
    (f := fun p : _ × _ ↦ f₀ p.1 p.2 * |Real.log (f₀ p.1 p.2)|)
    fun p ↦ mul_nonneg (hf0_nn p) (abs_nonneg _)
  linarith [hfull_split, integral_boltzmannDispersiveProfile_moment_le hf ht, hg_sh, hpt,
    hf.global_h_inequality ht, hf.integral_galilean_le ht, hf0_h,
    boltzmannInitialBound_toReal_split hf, hm_nn, hg_nn, hl_nn]

private lemma iUnion_Ioc_nat_eq_Ioi : (⋃ n : ℕ, Set.Ioc (0 : ℝ) n) = Set.Ioi 0 := by
  ext s; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  exact ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨⌈s⌉₊, hs, Nat.le_ceil s⟩⟩

private lemma integrableOn_Ioi_of_integrableOn_Ioc_le {D : ℝ → ℝ} (C : ℝ)
    (hnn : ∀ s : ℝ, 0 < s → 0 ≤ D s) (hint : ∀ t : ℝ, 0 ≤ t → IntegrableOn D (Set.Ioc 0 t) volume)
    (hle : ∀ t : ℝ, 0 ≤ t → (∫ s in Set.Ioc 0 t, D s) ≤ C) :
    IntegrableOn D (Set.Ioi 0) volume := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ Set.indicator (Set.Ioc 0 (n : ℝ)) (fun r ↦ ‖D r‖ₑ) s
  refine ⟨iUnion_Ioc_nat_eq_Ioi ▸ aestronglyMeasurable_iUnion_iff.mpr fun n ↦
    (hint n (Nat.cast_nonneg n)).aestronglyMeasurable, ?_⟩
  have hsup : ∀ s ∈ Set.Ioi (0 : ℝ), (⨆ n : ℕ, F n s) = ‖D s‖ₑ := fun s hs ↦
    le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ s) (le_iSup_of_le ⌈s⌉₊ (by
      dsimp only [F]; rw [Set.indicator_of_mem (s := Set.Ioc 0 (⌈s⌉₊ : ℝ)) ⟨hs, Nat.le_ceil s⟩]))
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_congr_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hsup)),
    lintegral_iSup' (fun n ↦ ((aemeasurable_indicator_iff measurableSet_Ioc).mpr
      (hint n (Nat.cast_nonneg n)).aestronglyMeasurable.eNorm).mono_measure
        Measure.restrict_le_self)
      (Filter.Eventually.of_forall fun s _ _ hmn ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)) (fun _ ↦ zero_le) s)]
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioi, max_self,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hint n (Nat.cast_nonneg n))]
  exact ENNReal.ofReal_le_ofReal ((integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun s hs ↦ Real.norm_of_nonneg (hnn s hs.1)))).trans_le
    (hle n (Nat.cast_nonneg n)))

/-- Finite-horizon entropy bound $\int_0^t D(f)(s) \, ds \le 3 \mathcal{E}_0(f_0) + K_d$. -/
lemma integral_phaseBoltzmannEntropyDissipation_Ioc_le (hf : IsBoltzmannTrajectory B f₀ f) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
      3 * (boltzmannInitialBound f₀).toReal + boltzmannDispersiveEntropyConst d := by
  have hnn : 0 ≤ ∫ p : _ × _, boltzmannDispersiveProfile f t p.1 p.2 *
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|) :=
    integral_nonneg fun _ ↦ mul_nonneg (hf.isRenormalizedBoltzmannSolution.nonneg t ht _ _)
      (add_nonneg (by positivity) (abs_nonneg _))
  linarith [integral_boltzmannDispersiveProfile_llogl_add_dissipation_le hf ht, hnn]

/-- Under standard Lean axioms, integrability of phase-space entropy production $D(f)$ over $(0,
\infty)$. -/
theorem integrableOn_phaseBoltzmannEntropyDissipation_Ioi (hf : IsBoltzmannTrajectory B f₀ f) :
    IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) (Set.Ioi 0) volume :=
  integrableOn_Ioi_of_integrableOn_Ioc_le
    (3 * (boltzmannInitialBound f₀).toReal + boltzmannDispersiveEntropyConst d)
    (fun _ hs ↦ hf.dissipation_nonneg hs.le) (fun _ ht ↦ hf.integrableOn_dissipation ht)
    (fun _ ht ↦ integral_phaseBoltzmannEntropyDissipation_Ioc_le hf ht)

/-- Under standard Lean axioms, finite total entropy production bound
$\int_0^\infty D(f)(s) \, ds \le 3 \mathcal{E}_0(f_0) + K_d$ along any Boltzmann trajectory. -/
theorem integral_phaseBoltzmannEntropyDissipation_Ioi_le (hf : IsBoltzmannTrajectory B f₀ f) :
    (∫ s in Set.Ioi 0, phaseBoltzmannEntropyDissipation B (f s)) ≤
      3 * (boltzmannInitialBound f₀).toReal + boltzmannDispersiveEntropyConst d := by
  have htend := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
    (fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn))
    (iUnion_Ioc_nat_eq_Ioi.symm ▸ integrableOn_phaseBoltzmannEntropyDissipation_Ioi hf)
  rw [iUnion_Ioc_nat_eq_Ioi] at htend
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    integral_phaseBoltzmannEntropyDissipation_Ioc_le hf (Nat.cast_nonneg n))

end TrajectoryProps

end BoltzmannTrajectoryAndConfinement

/-! ### Section 3: Darrozès Detailed Balance and Entropy Dissipation Equilibria -/

section DetailedBalance
variable {d : ℕ} {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Phase-space Darrozès detailed-balance characterization: for a strictly positive profile
$g(x, v) > 0$ with integrable spatial dissipation and two-particle entropy integrand, vanishing
phase-space entropy production $D(g) = 0$ is equivalent to almost-everywhere collisional detailed
balance $g(x, v') g(x, v_*') = g(x, v) g(x, v_*)$ on $\{B(v - v_*, \omega) > 0\}$. -/
theorem phaseBoltzmannEntropyDissipation_eq_zero_iff
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ z w, 0 ≤ B z w) (hg : ∀ x v, 0 < g x v)
    (hint_x : Integrable (fun x ↦ boltzmannEntropyDissipation B (g x)) volume)
    (hint_v : ∀ᵐ x ∂volume, Integrable (boltzmannDissipationIntegrand B (g x))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    phaseBoltzmannEntropyDissipation B g = 0 ↔ ∀ᵐ x ∂volume,
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          g x (elasticPostVel q.1.1 q.1.2 q.2) * g x (elasticPostVelStar q.1.1 q.1.2 q.2) =
            g x q.1.1 * g x q.1.2 := by
  rw [phaseBoltzmannEntropyDissipation_def, integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ boltzmannEntropyDissipation_nonneg hB (hg x)) hint_x]
  exact Filter.eventually_congr (hint_v.mono fun x hx ↦
    boltzmannEntropyDissipation_eq_zero_iff hB (hg x) hx)

private lemma boltzmannEntropyDissipation_eq_zero_of_mul_elasticPostVel
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ v vStar : EuclideanSpace ℝ (Fin d), ∀ {w : EuclideanSpace ℝ (Fin d)},
      ‖w‖ = 1 → g (elasticPostVel v vStar w) * g (elasticPostVelStar v vStar w) = g v * g vStar) :
    boltzmannEntropyDissipation B g = 0 := by
  rw [boltzmannEntropyDissipation_def]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ w, B (p.1 - p.2) w *
        (g (elasticPostVel p.1 p.2 w) * g (elasticPostVelStar p.1 p.2 w) - g p.1 * g p.2) *
        Real.log ((g (elasticPostVel p.1 p.2 w) * g (elasticPostVelStar p.1 p.2 w)) /
          (g p.1 * g p.2)) ∂sphereSurfaceMeasure d) = 0 := fun p ↦
    integral_eq_zero_of_ae (ae_norm_eq_one_sphereSurfaceMeasure.mono fun w hw ↦ by
      dsimp only [Pi.zero_apply]; rw [hg p.1 p.2 hw, sub_self, mul_zero, zero_mul])
  exact (congrArg ((1 / 4 : ℝ) * ·)
    (integral_eq_zero_of_ae (Filter.Eventually.of_forall hinner))).trans (mul_zero _)

/-- Base case (under standard Lean axioms): every stationary global Maxwellian equilibrium has zero
Boltzmann entropy
production rate $D_{\mathrm{vel}}(M_{\rho, u, T}) = 0$ for every collision kernel $B$ and
parameters $\rho, u, T$. -/
theorem boltzmannEntropyDissipation_globalMaxwellian
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    boltzmannEntropyDissipation B (globalMaxwellian ρ u T) = 0 :=
  boltzmannEntropyDissipation_eq_zero_of_mul_elasticPostVel B
    (globalMaxwellian_mul_elasticPostVel ρ u T)

end DetailedBalance

/-! ### Section 4: Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section StandardAxiomsBaseCasesAndSharpness

private lemma phaseSpace_transport_eq_fderiv {d : ℕ}
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (h1 : ContDiff ℝ 1 φ) (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2 =
      fderiv ℝ φ q (1, (q.2.2, 0)) := by
  have hd := (h1.differentiable one_ne_zero q).hasFDerivAt
  have ht : deriv (fun s ↦ φ (s, q.2)) q.1 = fderiv ℝ φ q (1, (0, 0)) :=
    (hd.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hx_in : HasFDerivAt (fun x ↦ (q.1, (x, q.2.2)))
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] _))) q.2.1 :=
    (hasFDerivAt_const q.1 q.2.1).prodMk
      ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const q.2.2 q.2.1))
  have hx : fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2 = fderiv ℝ φ q (0, (q.2.2, 0)) :=
    DFunLike.congr_fun (hd.comp q.2.1 hx_in).fderiv q.2.2
  rw [ht, hx, show ((1, (q.2.2, (0 : EuclideanSpace ℝ (Fin d)))) : ℝ × (_ × _)) =
    (1, (0, 0)) + (0, (q.2.2, 0)) by ext <;> simp, ContinuousLinearMap.map_add]

private lemma instFiniteCompactsSpacetime (d : ℕ) : IsFiniteMeasureOnCompacts
    (volume : Measure (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasureOnCompacts
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance

/-- Non-stationary dispersing Gaussian free-streaming local Maxwellian
$f(t, x, v) = \exp(-\lVert x - t v \rVert^2 / 2 - \lVert v \rVert^2 / 2)$ on
$\mathbb{R} \times \mathbb{R}^d_x \times \mathbb{R}^d_v$, whose collisional gain and loss operators
cancel pointwise at every $(t, x, v)$ while evolving genuinely in space and time. -/
noncomputable def dispersingGaussian (d : ℕ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - t • v‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2)

/-- Evaluation formula for `dispersingGaussian`. -/
@[grind =]
lemma dispersingGaussian_apply (d : ℕ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    dispersingGaussian d t x v = Real.exp (-‖x - t • v‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2) := rfl
/-- Value of `dispersingGaussian` at $(x, v) = (0, 0)$. -/
@[simp]
lemma dispersingGaussian_zero (d : ℕ) (t : ℝ) : dispersingGaussian d t 0 0 = 1 := by
  simp [dispersingGaussian_apply]
/-- Strict positivity of `dispersingGaussian`. -/
lemma dispersingGaussian_pos {d : ℕ} (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    0 < dispersingGaussian d t x v := Real.exp_pos _
/-- Non-negativity of `dispersingGaussian`. -/
lemma dispersingGaussian_nonneg {d : ℕ} (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dispersingGaussian d t x v := (dispersingGaussian_pos t x v).le

/-- Continuity of compositions with `dispersingGaussian`. -/
@[fun_prop]
lemma continuous_dispersingGaussian {X : Type*} [TopologicalSpace X] {d : ℕ}
    {t : X → ℝ} {x v : X → EuclideanSpace ℝ (Fin d)}
    (ht : Continuous t) (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun q ↦ dispersingGaussian d (t q) (x q) (v q)) := by
  simp_rw [dispersingGaussian_apply]; fun_prop

/-- Pointwise collisional detailed balance for `dispersingGaussian` on $\lVert w \rVert = 1$. -/
lemma dispersingGaussian_mul_elasticPostVel {d : ℕ} (t : ℝ)
    (x v vStar : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    dispersingGaussian d t x (elasticPostVel v vStar w) *
        dispersingGaussian d t x (elasticPostVelStar v vStar w) =
      dispersingGaussian d t x v * dispersingGaussian d t x vStar := by
  simp_rw [dispersingGaussian_apply, ← Real.exp_add]; congr 1
  have hsq := norm_sq_elasticPostVel_add_norm_sq v vStar hw
  have hin : ⟪x, elasticPostVel v vStar w⟫ + ⟪x, elasticPostVelStar v vStar w⟫ =
      ⟪x, v⟫ + ⟪x, vStar⟫ := by
    rw [← inner_add_right, ← inner_add_right, elasticPostVel_add_elasticPostVelStar]
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  linear_combination t * hin - (1 + t ^ 2) / 2 * hsq

private lemma dispersingGaussian_le_gaussian {d : ℕ} {t M : ℝ} (ht : |t| ≤ M) (hM : 0 ≤ M)
    (x v : EuclideanSpace ℝ (Fin d)) :
    dispersingGaussian d t x v ≤
      Real.exp (-(4 * (1 + M ^ 2))⁻¹ * ‖x‖ ^ 2) * Real.exp (-(4 * (1 + M ^ 2))⁻¹ * ‖v‖ ^ 2) := by
  have hc_pos : 0 < 4 * (1 + M ^ 2) := by positivity
  have h1 : ‖x‖ ^ 2 ≤ 2 * ‖x - t • v‖ ^ 2 + 2 * (t ^ 2 * ‖v‖ ^ 2) := by
    have h0 : 0 ≤ ‖(x - t • v) - t • v‖ ^ 2 := sq_nonneg _
    conv_lhs => rw [← sub_add_cancel x (t • v), norm_add_sq_real]
    rw [norm_sub_sq_real] at h0
    have htv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  have ht2 : t ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  have h2 : ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ 2 * (1 + M ^ 2) * (‖x - t • v‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg ‖x - t • v‖, sq_nonneg ‖v‖]
  rw [dispersingGaussian_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h3 : (4 * (1 + M ^ 2))⁻¹ * (‖x‖ ^ 2 + ‖v‖ ^ 2) ≤ (‖x - t • v‖ ^ 2 + ‖v‖ ^ 2) / 2 :=
    (inv_mul_le_iff₀ hc_pos).mpr (by linarith)
  linarith

private lemma integrable_dispersingGaussian {d : ℕ} (t : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dispersingGaussian d t p.1 p.2) volume := by
  have hc : 0 < (4 * (1 + |t| ^ 2))⁻¹ := by positivity
  rw [Measure.volume_eq_prod]
  exact ((integrable_exp_neg_mul_norm_sq hc).mul_prod (integrable_exp_neg_mul_norm_sq hc)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun ⟨x, v⟩ ↦ by
      rw [Real.norm_of_nonneg (dispersingGaussian_nonneg t x v)]
      exact dispersingGaussian_le_gaussian le_rfl (abs_nonneg t) x v)

private lemma integrable_dispersingGaussian_vel {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (dispersingGaussian d t x) volume :=
  (integrable_exp_neg_mul_norm_sq (d := d) (c := 1 / 2) (by positivity)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (dispersingGaussian_nonneg t x v), dispersingGaussian_apply]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x - t • v‖]))

private lemma boltzmannGainOp_constKernel_dispersingGaussian {d : ℕ} (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    boltzmannGainOp (constBoltzmannKernel d) (dispersingGaussian d t x) v =
      boltzmannLossOp (constBoltzmannKernel d) (dispersingGaussian d t x) v := by
  simp only [boltzmannGainOp_apply, boltzmannLossOp_apply, boltzmannAngularIntegral_apply,
    constBoltzmannKernel_apply]
  have hcongr : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ w, 1 * dispersingGaussian d t x (elasticPostVel v vStar w) *
          dispersingGaussian d t x (elasticPostVelStar v vStar w) ∂sphereSurfaceMeasure d) =
        dispersingGaussian d t x v *
          ((∫ _, (1 : ℝ) ∂sphereSurfaceMeasure d) * dispersingGaussian d t x vStar) := fun vStar ↦
    (integral_congr_ae (g := fun _ ↦ dispersingGaussian d t x v * dispersingGaussian d t x vStar)
      (ae_norm_eq_one_sphereSurfaceMeasure.mono fun w hw ↦ by
        dsimp only; rw [one_mul, dispersingGaussian_mul_elasticPostVel t x v vStar hw])).trans
      (by rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul]; ring)
  simp_rw [hcongr]; rw [integral_const_mul]

/-- Zero velocity-space entropy production for `dispersingGaussian` under any kernel $B$. -/
lemma boltzmannEntropyDissipation_dispersingGaussian (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boltzmannEntropyDissipation B (dispersingGaussian d t x) = 0 :=
  boltzmannEntropyDissipation_eq_zero_of_mul_elasticPostVel B
    (dispersingGaussian_mul_elasticPostVel t x)

/-- Zero phase-space entropy production for `dispersingGaussian` under any kernel $B$. -/
lemma phaseBoltzmannEntropyDissipation_dispersingGaussian (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    phaseBoltzmannEntropyDissipation B (dispersingGaussian d t) = 0 := by
  rw [phaseBoltzmannEntropyDissipation_def]
  exact integral_eq_zero_of_ae
    (Filter.Eventually.of_forall (boltzmannEntropyDissipation_dispersingGaussian d B t))

private lemma measurePreserving_spacetimeShear (d : ℕ) :
    MeasurePreserving
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (q.1, (q.2.1 + q.1 • q.2.2, q.2.2))) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product
    (g := fun t (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1 + t • p.2, p.2))
    (((continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)).prodMk
      continuous_snd.snd).measurable)
    (Filter.Eventually.of_forall fun t ↦ (measurePreserving_galileanShear_fun t).map_eq)

private lemma integral_fderiv_test_along_line {d : ℕ}
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} (hφ : IsPhaseSpaceTest d φ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (∫ t : ℝ, fderiv ℝ φ (t, (x + t • v, v)) (1, (v, 0))) = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  let g : ℝ → ℝ := fun t ↦ φ (t, (x + t • v, v))
  have hg : ContDiff ℝ 1 g := h1.comp
    (contDiff_id.prodMk ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
      contDiff_const))
  have hdg : ∀ t : ℝ, fderiv ℝ φ (t, (x + t • v, v)) (1, (v, 0)) = deriv g t := fun t ↦ by
    have hd := (h1.differentiable one_ne_zero (t, (x + t • v, v))).hasFDerivAt
    have hin : HasDerivAt (fun s : ℝ ↦ (s, (x + s • v, v))) (1, (v, 0)) t := by
      simpa using (hasDerivAt_id t).prodMk (((hasDerivAt_const t x).add
        ((hasDerivAt_id t).smul_const v)).prodMk (hasDerivAt_const t v))
    exact (hd.comp_hasDerivAt t hin).deriv.symm
  simp_rw [hdg]
  obtain ⟨R, hR⟩ :=
    (hφ.hasCompactSupport.isCompact.image continuous_fst).isBounded.subset_closedBall 0
  set M : ℝ := max 1 R + 1
  have hvan : ∀ t : ℝ, R < |t| → g t = 0 := fun t ht ↦ by
    by_contra hne
    have hb : |t| ≤ R := by
      simpa [Real.dist_eq] using hR ⟨(t, (x + t • v, v)), subset_tsupport φ hne, rfl⟩
    linarith
  have hout : ∀ t : ℝ, t ∉ Set.Ioc (-M) M → deriv g t = 0 := fun t ht ↦ by
    have htR : R < |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h <;> dsimp only [M] at h <;>
        linarith [le_max_right 1 R, neg_le_abs t, le_abs_self t]
    have hgt : g =ᶠ[nhds t] 0 :=
      Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_abs).mem_nhds htR) fun s hs ↦
        hvan s hs
    simpa using hgt.deriv_eq
  have hM0 : 0 ≤ M := by dsimp only [M]; linarith [le_max_left 1 R]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hg.differentiable one_ne_zero s)
      ((hg.continuous_deriv le_rfl).intervalIntegrable _ _),
    hvan M (by rw [abs_of_nonneg hM0]; dsimp only [M]; linarith [le_max_right 1 R]),
    hvan (-M) (by rw [abs_neg, abs_of_nonneg hM0]; dsimp only [M]; linarith [le_max_right 1 R]),
    sub_self]

/-- Base case (under standard Lean axioms): under `constBoltzmannKernel`, the free-streaming
  Gaussian
wave
`dispersingGaussian` satisfies `SatisfiesRenormalizedBoltzmannEq` in every dimension $d$. -/
theorem satisfiesRenormalizedBoltzmannEq_dispersingGaussian (d : ℕ) :
    SatisfiesRenormalizedBoltzmannEq (constBoltzmannKernel d) (dispersingGaussian d) := by
  have := instFiniteCompactsSpacetime d
  intro β hβ φ hφ
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  let H : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ β (dispersingGaussian d q.1 q.2.1 q.2.2) * fderiv ℝ φ q (1, (q.2.2, 0))
  rw [show renormalizedBoltzmannTestIntegrand (constBoltzmannKernel d) β (dispersingGaussian d) φ =
      H by ext q; rw [renormalizedBoltzmannTestIntegrand_apply, boltzmannCollisionOp_apply,
        boltzmannGainOp_constKernel_dispersingGaussian, sub_self, mul_zero, zero_mul, add_zero,
        phaseSpace_transport_eq_fderiv h1 q]]
  have hH_cont : Continuous H :=
    (hβ.contDiffOn.continuousOn.comp_continuous
      (continuous_dispersingGaussian continuous_fst continuous_snd.fst continuous_snd.snd)
      fun q ↦ dispersingGaussian_nonneg q.1 q.2.1 q.2.2).mul
    ((h1.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const.prodMk (continuous_snd.snd.prodMk continuous_const)))
  have hH_supp : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact fun q hq ↦ by
      by_contra hnot
      have hzero : φ =ᶠ[nhds q] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun r hr ↦ by
          by_contra hne; exact hr (subset_tsupport φ hne)
      have hf0 : fderiv ℝ φ q = 0 := by simpa using hzero.fderiv_eq
      exact Function.mem_support.mp hq (by simp [H, hf0])
  have hint : Integrable H volume := hH_cont.integrable_of_hasCompactSupport hH_supp
  refine ⟨hint, ?_⟩
  let sh : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ (q.1, (q.2.1 + q.1 • q.2.2, q.2.2))
  have hmp : MeasurePreserving sh volume volume := measurePreserving_spacetimeShear d
  have hc1 : Continuous sh := continuous_fst.prodMk
    ((continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)).prodMk continuous_snd.snd)
  have hc2 : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (q.1, (q.2.1 - q.1 • q.2.2, q.2.2))) := continuous_fst.prodMk
    ((continuous_snd.fst.sub (continuous_fst.smul continuous_snd.snd)).prodMk continuous_snd.snd)
  have hemb : MeasurableEmbedding sh :=
    (Homeomorph.mk ⟨sh, _, fun q ↦ by simp [sh], fun q ↦ by simp [sh]⟩ hc1 hc2).measurableEmbedding
  have hint_sh : Integrable (fun q ↦ H (sh q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb hemb).mpr hint
  rw [← hmp.integral_comp hemb, Measure.volume_eq_prod,
    integral_prod_symm (fun q ↦ H (sh q)) hint_sh]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ⟨x, v⟩ ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hcomp : ∀ t : ℝ, H (sh (t, (x, v))) =
      β (Real.exp (-‖x‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2)) *
        fderiv ℝ φ (t, (x + t • v, v)) (1, (v, 0)) := fun t ↦ by
    simp only [H, sh, dispersingGaussian_apply, add_sub_cancel_right]
  simp_rw [hcomp, integral_const_mul, integral_fderiv_test_along_line hφ x v, mul_zero]

/-- Base case (under standard Lean axioms): the free-streaming Maxwellian profile
`dispersingGaussian` is a global
renormalized Boltzmann solution on $\mathbb{R}^d \times \mathbb{R}^d$ for `constBoltzmannKernel`. -/
theorem isRenormalizedBoltzmannSolution_dispersingGaussian (d : ℕ) :
    IsRenormalizedBoltzmannSolution (constBoltzmannKernel d) (dispersingGaussian d) := by
  have := instFiniteCompactsSpacetime d
  have hA : ∀ z : EuclideanSpace ℝ (Fin d),
      boltzmannAngularIntegral (constBoltzmannKernel d) z =
        (sphereSurfaceMeasure d).real Set.univ := fun _ ↦ by simp [constBoltzmannKernel_apply]
  have hloss_cont : Continuous
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannLossOp (constBoltzmannKernel d) (dispersingGaussian d q.1 q.2.1) q.2.2 /
          (1 + dispersingGaussian d q.1 q.2.1 q.2.2)) := by
    have hnum : Continuous
        (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          boltzmannLossOp (constBoltzmannKernel d) (dispersingGaussian d q.1 q.2.1) q.2.2) := by
      rw [show (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          boltzmannLossOp (constBoltzmannKernel d) (dispersingGaussian d q.1 q.2.1) q.2.2) =
          fun q ↦ dispersingGaussian d q.1 q.2.1 q.2.2 *
            ((sphereSurfaceMeasure d).real Set.univ *
              ∫ vStar, dispersingGaussian d q.1 q.2.1 vStar) by
        ext q; rw [boltzmannLossOp_apply]; simp_rw [hA]; rw [integral_const_mul]]
      exact (by fun_prop : Continuous _).mul
        (continuous_const.mul (continuous_iff_continuousAt.mpr fun _ ↦
          continuousAt_of_dominated (bound := fun v ↦ Real.exp (-(1 / 2) * ‖v‖ ^ 2))
            (Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun q ↦ Filter.Eventually.of_forall fun v ↦ by
              rw [Real.norm_of_nonneg (dispersingGaussian_nonneg q.1 q.2.1 v),
                dispersingGaussian_apply]
              exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖q.2.1 - q.1 • v‖]))
            (integrable_exp_neg_mul_norm_sq (d := d) (by positivity))
            (Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).continuousAt)))
    exact hnum.div (continuous_const.add (by fun_prop)) fun q ↦ by
      linarith [dispersingGaussian_pos q.1 q.2.1 q.2.2]
  refine ⟨fun t _ x v ↦ dispersingGaussian_nonneg t x v,
    fun t _ ↦ integrable_dispersingGaussian t, ?_, ?_,
    Filter.Eventually.of_forall fun q ↦ ((integrable_dispersingGaussian_vel q.1 q.2.1).const_mul
      ((sphereSurfaceMeasure d).real Set.univ)).congr
      (Filter.Eventually.of_forall fun _ ↦ by rw [boltzmannLossInnerIntegrand_apply, hA]), ?_,
    hloss_cont.locallyIntegrable.locallyIntegrableOn _,
    satisfiesRenormalizedBoltzmannEq_dispersingGaussian d⟩
  · intro t₀ _ ε hε
    set M : ℝ := |t₀| + 1
    have hc : 0 < (4 * (1 + M ^ 2))⁻¹ := by positivity
    let bnd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      2 * (Real.exp (-(4 * (1 + M ^ 2))⁻¹ * ‖p.1‖ ^ 2) *
        Real.exp (-(4 * (1 + M ^ 2))⁻¹ * ‖p.2‖ ^ 2))
    have htend : Filter.Tendsto (fun t : ℝ ↦
        ∫ p : _ × _, ‖dispersingGaussian d t p.1 p.2 - dispersingGaussian d t₀ p.1 p.2‖
          ∂volume.prod volume) (nhds t₀) (nhds 0) := by
      rw [← show ∫ p : _ × _,
          ‖dispersingGaussian d t₀ p.1 p.2 - dispersingGaussian d t₀ p.1 p.2‖
            ∂volume.prod volume = 0 by simp]
      refine tendsto_integral_filter_of_dominated_convergence bnd
        (Filter.Eventually.of_forall fun _ ↦
          (Continuous.norm ((by fun_prop : Continuous _).sub (by fun_prop))).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦
          Filter.Eventually.of_forall fun ⟨x, v⟩ ↦ ?_)
        (((integrable_exp_neg_mul_norm_sq hc).mul_prod
          (integrable_exp_neg_mul_norm_sq hc)).const_mul 2)
        (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦
          ((Continuous.sub (by fun_prop) continuous_const).norm).tendsto t₀)
      have htM : |t| ≤ M := by
        have h1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t t₀]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      dsimp only [bnd]
      rw [Real.norm_of_nonneg (dispersingGaussian_nonneg t x v),
        Real.norm_of_nonneg (dispersingGaussian_nonneg t₀ x v)]
      linarith [dispersingGaussian_le_gaussian htM (by positivity) x v,
        dispersingGaussian_le_gaussian (by linarith : |t₀| ≤ M) (by positivity) x v]
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨δ, hδ, fun t _ htt₀ ↦ ?_⟩
    have hint : Integrable (fun p : _ × _ ↦
        dispersingGaussian d t p.1 p.2 - dispersingGaussian d t₀ p.1 p.2) volume :=
      (integrable_dispersingGaussian (d := d) t).sub (integrable_dispersingGaussian t₀)
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
    have hd := hball (by simpa [Real.dist_eq] using htt₀)
    rwa [← Measure.volume_eq_prod, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hd
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    have hae : boltzmannGainInnerIntegrand (constBoltzmannKernel d)
        (dispersingGaussian d q.1 q.2.1) q.2.2 =ᵐ[volume.prod (sphereSurfaceMeasure d)]
        fun p ↦ dispersingGaussian d q.1 q.2.1 q.2.2 * dispersingGaussian d q.1 q.2.1 p.1 := by
      filter_upwards [QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))))
        (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with ⟨vStar, w⟩ hw
      simp only [boltzmannGainInnerIntegrand_apply, constBoltzmannKernel_apply, one_mul]
      exact dispersingGaussian_mul_elasticPostVel q.1 q.2.1 q.2.2 vStar hw
    exact (((integrable_dispersingGaussian_vel q.1 q.2.1).mul_prod (integrable_const 1)).const_mul
      (dispersingGaussian d q.1 q.2.1 q.2.2)).congr
        (hae.mono fun _ hp ↦ by dsimp only; rw [mul_one]; exact hp.symm)
  · exact (hloss_cont.locallyIntegrable.locallyIntegrableOn _).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [boltzmannGainOp_constKernel_dispersingGaussian])

private lemma integrable_dispersingGaussian_galilean (d : ℕ) (t : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dispersingGaussian d t p.1 p.2) volume :=
  ((integrable_exp_neg_quarter_galilean (d := d) t).const_mul 4).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (dispersingGaussian_pos t p.1 p.2).le),
        dispersingGaussian_apply]
      have hle := Real.add_one_le_exp ((‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) / 4)
      have hexp : Real.exp ((‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) / 4) *
          Real.exp (-‖p.1 - t • p.2‖ ^ 2 / 2 - ‖p.2‖ ^ 2 / 2) =
          Real.exp (-(‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-‖p.1 - t • p.2‖ ^ 2 / 2 - ‖p.2‖ ^ 2 / 2)])

/-- Base case (under standard Lean axioms): the non-stationary dispersing Gaussian free-streaming
local Maxwellian
$f(t, x, v) = \exp(-\lVert x - t v \rVert^2 / 2 - \lVert v \rVert^2 / 2)$ forms a genuine global
Boltzmann trajectory under `constBoltzmannKernel` in every dimension $d$. -/
theorem isBoltzmannTrajectory_dispersingGaussian (d : ℕ) :
    IsBoltzmannTrajectory (constBoltzmannKernel d) (dispersingGaussian d 0)
      (dispersingGaussian d) := by
  have hprof : ∀ t : ℝ, boltzmannDispersiveProfile (dispersingGaussian d) t =
      dispersingGaussian d 0 := fun t ↦ by
    ext y v; simp [boltzmannDispersiveProfile_apply, dispersingGaussian_apply]
  have hsh : ∀ t : ℝ, ∀ p : _ × _,
      dispersingGaussian d t (p.1 + t • p.2) p.2 = dispersingGaussian d 0 p.1 p.2 := fun t p ↦
    congrFun₂ (hprof t) p.1 p.2
  have hmom0 : Integrable (fun p : _ × _ ↦ dispersingGaussian d 0 p.1 p.2 • p.2) volume :=
    ((integrable_dispersingGaussian (d := d) 0).add
      (integrable_dispersingGaussian_galilean d 0)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ by
        have hpos := (dispersingGaussian_pos 0 p.1 p.2).le
        simp only [Pi.add_apply, zero_smul, sub_zero, norm_smul, Real.norm_of_nonneg hpos]
        nlinarith [sq_nonneg (‖p.2‖ - 1), sq_nonneg ‖p.1‖, hpos])
  have hlog : ∀ t : ℝ, Integrable (fun p : _ × _ ↦
      dispersingGaussian d t p.1 p.2 * |Real.log (dispersingGaussian d t p.1 p.2)|) volume :=
    fun t ↦ ((integrable_dispersingGaussian_galilean d t).const_mul (1 / 2 : ℝ)).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [dispersingGaussian_apply, Real.log_exp, abs_of_nonpos
          (by nlinarith [sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg ‖p.2‖])]; ring)
  have hae_sph : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
    (Measure.ae_prod_iff_ae_ae (p := fun q ↦ ‖q.2‖ = 1)
      (measurableSet_eq_fun continuous_snd.norm.measurable measurable_const)).mpr
      (Filter.Eventually.of_forall fun _ ↦ ae_norm_eq_one_sphereSurfaceMeasure)
  refine ⟨isRenormalizedBoltzmannSolution_dispersingGaussian d, rfl, fun t _ ↦ ?_,
    fun t _ ↦ ⟨?_, ?_⟩, fun t _ ↦ ⟨integrable_dispersingGaussian_galilean d t, ?_⟩,
    Filter.Eventually.of_forall fun _ ↦ by simp [boltzmannEntropyDissipation_dispersingGaussian],
    Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun x ↦
      (integrable_zero _ _ _).congr (hae_sph.mono fun q hq ↦ by
        dsimp only [Pi.zero_apply, boltzmannDissipationIntegrand_apply]
        rw [dispersingGaussian_mul_elasticPostVel s x q.1.1 q.1.2 hq, sub_self, mul_zero,
          zero_mul]),
    Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun x ↦
      Filter.Eventually.of_forall fun _ _ ↦ by
        simp [(mul_pos (dispersingGaussian_pos s x _) (dispersingGaussian_pos s x _)).ne'],
    fun t _ ↦ ⟨hlog t, by simp [phaseBoltzmannEntropyDissipation_dispersingGaussian],
      by simp [phaseBoltzmannEntropyDissipation_dispersingGaussian], ?_⟩⟩
  · rw [← integral_galileanShear_comp t]; simp_rw [hsh t]
  · rw [← integrable_galileanShear_comp_iff t]; simpa only [hsh t] using hmom0
  · rw [← integral_galileanShear_comp t]; simp_rw [hsh t]
  · rw [← integral_galileanShear_comp t
      (fun p ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dispersingGaussian d t p.1 p.2)]
    dsimp only; simp_rw [add_sub_cancel_right, hsh t]; exact le_rfl
  · simp only [phaseBoltzmannEntropyDissipation_dispersingGaussian, integral_zero, add_zero]
    rw [← phaseBoltzmannHFunctional_boltzmannDispersiveProfile t, hprof t]

/-- Non-vacuity witness: non-zero density satisfying `SatisfiesRenormalizedBoltzmannEq`. -/
theorem exists_satisfiesRenormalizedBoltzmannEq (d : ℕ) :
    ∃ (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (f : {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ // f 0 0 0 ≠ 0}),
      SatisfiesRenormalizedBoltzmannEq B f.1 :=
  ⟨constBoltzmannKernel d, ⟨dispersingGaussian d, by simp⟩,
    satisfiesRenormalizedBoltzmannEq_dispersingGaussian d⟩

/-- Non-vacuity witness: admissible kernel and non-zero `IsRenormalizedBoltzmannSolution`. -/
theorem exists_isRenormalizedBoltzmannSolution (d : ℕ) :
    ∃ (B : {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ //
        IsBoltzmannCollisionKernel B})
      (f : {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ // f 0 0 0 ≠ 0}),
      IsRenormalizedBoltzmannSolution B.1 f.1 :=
  ⟨⟨constBoltzmannKernel d, isBoltzmannCollisionKernel_constBoltzmannKernel d⟩,
    ⟨dispersingGaussian d, by simp⟩, isRenormalizedBoltzmannSolution_dispersingGaussian d⟩

/-- Non-vacuity witness: genuinely time-varying `IsBoltzmannTrajectory` in dimension $n + 1$. -/
theorem exists_isBoltzmannTrajectory (n : ℕ) :
    ∃ (B : {B : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ //
        IsBoltzmannCollisionKernel B})
      (f₀ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (f : {f : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ //
        f 1 0 (EuclideanSpace.single 0 1) ≠ f 0 0 (EuclideanSpace.single 0 1)}),
      IsBoltzmannTrajectory B.1 f₀ f.1 :=
  ⟨⟨constBoltzmannKernel (n + 1), isBoltzmannCollisionKernel_constBoltzmannKernel _⟩,
    dispersingGaussian (n + 1) 0,
    ⟨dispersingGaussian (n + 1), by simp [dispersingGaussian_apply]⟩,
    isBoltzmannTrajectory_dispersingGaussian (n + 1)⟩

/-- Sharpness witness: there exist a kernel and non-negative density failing
`SatisfiesRenormalizedBoltzmannEq`. -/
theorem exists_not_satisfiesRenormalizedBoltzmannEq (d : ℕ) :
    ∃ (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ SatisfiesRenormalizedBoltzmannEq B f := by
  let φ := phaseSpaceBumpTest d
  have hφ := isPhaseSpaceTest_phaseSpaceBumpTest d
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  let D : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ fderiv ℝ φ q (1, (q.2.2, 0))
  have hD_cont : Continuous D := (h1.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const.prodMk (continuous_snd.snd.prodMk continuous_const))
  refine ⟨0, fun t x v ↦ max 0 (D (t, (x, v))), fun h ↦ ?_⟩
  obtain ⟨hint, hzero⟩ := h (dipernaLionsCutoff 1)
    (isAdmissibleRenormalizer_dipernaLionsCutoff zero_lt_one) φ hφ
  let G : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ max 0 (D q) / (1 + max 0 (D q)) * D q
  have heq : renormalizedBoltzmannTestIntegrand 0 (dipernaLionsCutoff 1)
      (fun t x v ↦ max 0 (D (t, (x, v)))) φ = G := by
    ext q
    rw [renormalizedBoltzmannTestIntegrand_apply, show boltzmannCollisionOp (d := d) 0
        (fun v ↦ max 0 (D (q.1, (q.2.1, v)))) q.2.2 = 0 by simp [boltzmannCollisionOp_apply,
        boltzmannGainOp_apply, boltzmannLossOp_apply, boltzmannAngularIntegral_apply],
      mul_zero, zero_mul, add_zero, dipernaLionsCutoff_apply, one_mul,
      phaseSpace_transport_eq_fderiv h1 q]
  rw [heq] at hint hzero
  have hφ0 : φ (0, (0, 0)) = 0 := by
    by_contra hne; exact (Set.mem_Ioi.mp (hφ.tsupport_subset (subset_tsupport φ hne)).1).false
  have hφ2 : 0 < φ (2, (0, 0)) := by simp [φ]
  have hd_line : Differentiable ℝ (fun s : ℝ ↦ φ (s, (0, 0))) :=
    (h1.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const _))
  obtain ⟨t₀, _, ht₀⟩ := exists_deriv_eq_slope (fun s ↦ φ (s, (0, 0))) zero_lt_two
    hd_line.continuous.continuousOn hd_line.differentiableOn
  have hDt₀ : 0 < D (t₀, (0, 0)) := by
    dsimp only [D]
    rw [← phaseSpace_transport_eq_fderiv h1 (t₀, (0, 0)), map_zero, add_zero, ht₀, hφ0, sub_zero,
      sub_zero]; positivity
  have hG_cont : Continuous G := (((continuous_const.max hD_cont).div
    (continuous_const.add (continuous_const.max hD_cont))
    fun q ↦ by dsimp; linarith [le_max_left (0 : ℝ) (D q)]).mul hD_cont)
  have hG_nn : ∀ q, 0 ≤ G q := fun q ↦ by
    rcases le_or_gt (D q) 0 with hle | hgt
    · simp [G, max_eq_left hle]
    · dsimp only [G]; rw [max_eq_right hgt.le]; positivity
  have hG_pos : G (t₀, (0, 0)) ≠ 0 := by dsimp only [G]; rw [max_eq_right hDt₀.le]; positivity
  let E := EuclideanSpace ℝ (Fin d)
  have : (volume : Measure (E × E)).IsOpenPosMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : SFinite (volume : Measure (E × E)) := by rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (ℝ × (E × E))).IsOpenPosMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact (integral_pos_of_integrable_nonneg_ne_zero hG_cont hint hG_nn hG_pos).ne' hzero

/-- Negative witness: there exists a function failing `IsRenormalizedBoltzmannSolution`. -/
theorem exists_not_isRenormalizedBoltzmannSolution (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      ¬ IsRenormalizedBoltzmannSolution B f :=
  ⟨fun _ _ _ ↦ -1, fun h ↦ by linarith [h.nonneg 0 le_rfl 0 0]⟩

/-- Negative witness: there exists a phase-space function failing `IsBoltzmannTrajectory`. -/
theorem exists_not_isBoltzmannTrajectory {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      ¬ IsBoltzmannTrajectory B f₀ f :=
  ⟨fun _ _ _ ↦ -1, fun h ↦ by linarith [h.isRenormalizedBoltzmannSolution.nonneg 0 le_rfl 0 0]⟩

/-- Hypothesis-sharpness counterexample (non-negativity of $f_0$): dropping `∀ x v, 0 ≤ f₀ x v`
admits a measurable datum with `boltzmannInitialBound f₀ < ⊤` and no `IsBoltzmannTrajectory`. -/
theorem not_exists_isBoltzmannTrajectory_of_neg_initial (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry f₀) ∧ boltzmannInitialBound f₀ < ⊤ ∧
        ¬ ∃ f, IsBoltzmannTrajectory B f₀ f := by
  refine ⟨fun x v ↦ -dispersingGaussian d 0 x v,
    (by fun_prop : Continuous fun p : _ × _ ↦ -dispersingGaussian d 0 p.1 p.2).measurable, ?_, ?_⟩
  · rw [boltzmannInitialBound_def]
    simp_rw [show ∀ p : _ × _, ENNReal.ofReal (-dispersingGaussian d 0 p.1 p.2 *
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (-dispersingGaussian d 0 p.1 p.2)|)) = 0 from
      fun p ↦ ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (dispersingGaussian_nonneg 0 p.1 p.2)) (by positivity))]; simp
  · rintro ⟨f, hf⟩
    have hnn := hf.isRenormalizedBoltzmannSolution.nonneg 0 le_rfl 0 0
    rw [hf.initial_eq] at hnn; linarith [dispersingGaussian_zero d 0]

/-- Hypothesis-sharpness counterexample (finite initial bound $\mathcal{E}_0(f_0) < \infty$): in
dimension $d \ge 1$, $f_0 \equiv 1$ has $\mathcal{E}_0(f_0) = \infty$ and admits no trajectory. -/
theorem not_exists_isBoltzmannTrajectory_of_unbounded_initial {d : ℕ} (hd : 1 ≤ d)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry f₀) ∧ (∀ x v, 0 ≤ f₀ x v) ∧
        boltzmannInitialBound f₀ = ⊤ ∧ ¬ ∃ f, IsBoltzmannTrajectory B f₀ f := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hvol_univ : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      Set.univ = ⊤ := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ENNReal.top_mul_top]
  refine ⟨fun _ _ ↦ 1, measurable_const, fun _ _ ↦ zero_le_one, ?_, ?_⟩
  · rw [boltzmannInitialBound_def, eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), 1 := by
          simp [hvol_univ]
      _ ≤ _ := lintegral_mono fun p ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by
          rw [one_mul, Real.log_one, abs_zero, add_zero]
          linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
  · rintro ⟨f, hf⟩
    have hint := hf.isRenormalizedBoltzmannSolution.integrable 0 le_rfl
    rw [hf.initial_eq] at hint
    exact ((integrable_const_iff (c := (1 : ℝ))).mp hint).elim (by norm_num)
      (fun h ↦ h.measure_univ_lt_top.ne hvol_univ)

end StandardAxiomsBaseCasesAndSharpness

/-! ### Section 5: DiPerna–Lions Global Existence Theorem and Unconditional Corollaries -/

section DiPernaLionsBoltzmannExistence

/-- **DiPerna–Lions global existence of renormalized Boltzmann solutions** (DiPerna–Lions 1989,
*Ann. of Math.* 130, 321–366): for $d \ge 2$, any `IsBoltzmannCollisionKernel B`, and any
non-negative measurable initial datum $f_0$ with $\mathcal{E}_0(f_0) < \infty$, there exists a
global Boltzmann trajectory `IsBoltzmannTrajectory B f₀ f`. -/
theorem diPernaLions_global_renormalized_boltzmann {d : ℕ} (hd : 2 ≤ d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsBoltzmannTrajectory B f₀ f := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    exists_boltzmann_global_mild_limit (by omega : 1 ≤ d) hB hf₀_meas hf₀_nn hf₀_fin
  exact ⟨f, ⟨h1, h2, h3, h4, h5, h6, h7, fun β hβ φ hφ ↦ h8 β hβ φ hφ.1 hφ.2.1 hφ.2.2⟩,
    h9, h10, h11, h12, h13, h14, h15, h16⟩

variable {d : ℕ} {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unconditional uniform dispersive $L \log L$ confinement and finite-horizon entropy production
bound $\le 3 \mathcal{E}_0(f_0) + 4 e^{-1}(4\pi)^d$ for all $t \ge 0$. -/
theorem diPernaLions_boltzmann_uniform_llogl_bound (hd : 2 ≤ d)
    (hB : IsBoltzmannCollisionKernel B) (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsBoltzmannTrajectory B f₀ f ∧
        ∀ t : ℝ, 0 ≤ t →
          (∫ p : _ × _, boltzmannDispersiveProfile f t p.1 p.2 *
              (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (boltzmannDispersiveProfile f t p.1 p.2)|)) +
            (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
            3 * (boltzmannInitialBound f₀).toReal + boltzmannDispersiveEntropyConst d := by
  obtain ⟨f, hf⟩ := diPernaLions_global_renormalized_boltzmann hd hB hf₀_meas hf₀_nn hf₀_fin
  exact ⟨f, hf, fun _ ht ↦ integral_boltzmannDispersiveProfile_llogl_add_dissipation_le hf ht⟩

/-- Unconditional finite total entropy production $\int_0^\infty D(f)(s) \, ds \le
3 \mathcal{E}_0(f_0) + 4 e^{-1}(4\pi)^d$. -/
theorem diPernaLions_boltzmann_total_entropy_production_le (hd : 2 ≤ d)
    (hB : IsBoltzmannCollisionKernel B) (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsBoltzmannTrajectory B f₀ f ∧
        IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) (Set.Ioi 0) volume ∧
        (∫ s in Set.Ioi 0, phaseBoltzmannEntropyDissipation B (f s)) ≤
          3 * (boltzmannInitialBound f₀).toReal + boltzmannDispersiveEntropyConst d := by
  obtain ⟨f, hf⟩ := diPernaLions_global_renormalized_boltzmann hd hB hf₀_meas hf₀_nn hf₀_fin
  exact ⟨f, hf, integrableOn_phaseBoltzmannEntropyDissipation_Ioi hf,
    integral_phaseBoltzmannEntropyDissipation_Ioi_le hf⟩

/-- Global renormalized Boltzmann solution conserving mass and momentum and obeying Galilean
dispersion confinement and the global $H$-inequality for all $t \ge 0$. -/
theorem diPernaLions_boltzmann_exists_conserving_mass_momentum_energy (hd : 2 ≤ d)
    (hB : IsBoltzmannCollisionKernel B) (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsRenormalizedBoltzmannSolution B f ∧ f 0 = f₀ ∧
        ∀ t : ℝ, 0 ≤ t →
          (∫ p : _ × _, f t p.1 p.2) = (∫ p : _ × _, f₀ p.1 p.2) ∧
          (∫ p : _ × _, f t p.1 p.2 • p.2) = (∫ p : _ × _, f₀ p.1 p.2 • p.2) ∧
          (∫ p : _ × _, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤
            (∫ p : _ × _, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) ∧
          phaseBoltzmannHFunctional (f t) +
            (∫ s in Set.Ioc 0 t, phaseBoltzmannEntropyDissipation B (f s)) ≤
            phaseBoltzmannHFunctional f₀ := by
  obtain ⟨f, hf⟩ := diPernaLions_global_renormalized_boltzmann hd hB hf₀_meas hf₀_nn hf₀_fin
  exact ⟨f, hf.isRenormalizedBoltzmannSolution, hf.initial_eq, fun _ ht ↦
    ⟨hf.integral_mass_eq ht, hf.integral_momentum_eq ht, hf.integral_galilean_le ht,
      hf.global_h_inequality ht⟩⟩

end DiPernaLionsBoltzmannExistence

end MeasureTheory
