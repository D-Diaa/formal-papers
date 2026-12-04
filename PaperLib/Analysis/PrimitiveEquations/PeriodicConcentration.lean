module

public import PaperLib.Analysis.PrimitiveEquations.WeakOperators

import PaperLib.Analysis.PrimitiveEquations.PeriodicContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Partially Diffusive Concentration Regularization and Continuation

Local parabolic $\mu$-regularization, uniform $\mu \to 0^+$ strong local well-posedness, and
maximal-interval $H^2(\Omega)$ global continuation for the periodic parity-symmetric hydrostatic
shifted concentration equation missing downwind horizontal diffusion (Cao–Li–Titi 2014).

## Main declarations

* `TauCeti.PDE.hydrostaticShiftedConcResidual`, `TauCeti.PDE.muRegShiftedConcResidual`:
  pointwise hydrostatic and $\mu$-regularized shifted concentration PDE residuals.
* `TauCeti.PDE.IsPeriodicMuRegularizedLocalSolution`,
  `TauCeti.PDE.IsLocalPeriodicConcentrationSolution`,
  `TauCeti.PDE.IsGlobalPeriodicConcentrationSolution`:
  local $\mu$-regularized parabolic strong solutions and local/global hydrostatic concentration
  strong solutions on symmetric periodic boxes $(0, L_1) \times (0, L_2) \times (-h, h)$.
* `TauCeti.PDE.exists_isPeriodicMuRegularizedLocalSolution_nonzero`,
  `TauCeti.PDE.not_isPeriodicMuRegularizedLocalSolution_even_const`,
  `TauCeti.PDE.not_isPeriodicMuRegularizedLocalSolution_of_nonpos_mu`,
  `TauCeti.PDE.exists_isGlobalPeriodicConcentrationSolution_nonzero`,
  `TauCeti.PDE.exists_isLocalPeriodicConcentrationSolution_nonzero`,
  `TauCeti.PDE.not_isLocalPeriodicConcentrationSolution_even_const`,
  `TauCeti.PDE.not_isGlobalPeriodicConcentrationSolution_even_const`,
  `TauCeti.PDE.not_isLocalPeriodicConcentrationSolution_of_nonpos_horizon`: proved in Lean with
  standard axioms, stationary odd sinusoidal witnesses and parity/positivity sharpness
  counterexamples.
* `TauCeti.PDE.caoLiTiti_periodicConcentration_localAndContinuation`:
  proved Cao–Li–Titi (2014) local $\mu$-regularization, zero-viscosity limit, and global
  continuation theorem.
* `TauCeti.PDE.exists_isPeriodicMuRegularizedLocalSolution`,
  `TauCeti.PDE.exists_localPeriodicConcentrationSolution`,
  `TauCeti.PDE.exists_globalPeriodicConcentrationSolution_of_apriori_bound`,
  `TauCeti.PDE.isGlobalPeriodicConcentrationSolution_unique_of_apriori_bound`,
  `TauCeti.PDE.exists_globalPeriodicConcentrationSolution_of_const_bound`:
  unconditional consequences under standard Lean axioms of the Cao–Li–Titi theorem.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PrimitiveEquations PaperLib.Analysis.PDE.PrimitiveEquations
open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Concentration residuals and periodic strong solution predicates -/

section ConcentrationSolutions

/-- Hydrostatic shifted concentration PDE residual
$\partial_t c + (\mathbf{u} \cdot \nabla)c - \frac{1}{h} u_3 - \Delta_d c - s$, where
$\Delta_d c = K_2 \partial_{22}^2 c + K_3 \partial_{33}^2 c$. -/
def hydrostaticShiftedConcResidual (K₂ K₃ h : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 s c dtC : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dtC x + weakConvect3D Ω uh u3 c x - (1 / h) * u3 x -
    (K₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 c) x +
      K₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 c) x) - s x

/-- $\mu$-regularized shifted concentration PDE residual with artificial downwind diffusion
$-\mu \partial_{11}^2 c$, diagnostic vertical velocity $\mathcal{W}_{-h}(\mathbf{u}_h)$, and
source $s$. -/
def muRegShiftedConcResidual (K₂ K₃ h μ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (s c dtC : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dtC x + weakConvect3D Ω uh (weakBaroclinicVertVel Ω (-h) uh) c x -
    (1 / h) * weakBaroclinicVertVel Ω (-h) uh x -
    (K₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 c) x +
      K₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 c) x) -
    μ * weakPartialDeriv Ω 0 (weakPartialDeriv Ω 0 c) x - s x

section
variable (K₂ K₃ h μ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
  (u3 s c dtC : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))

/-- Pointwise evaluation of `hydrostaticShiftedConcResidual` at `x`. -/
@[simp, grind =] theorem hydrostaticShiftedConcResidual_apply :
    hydrostaticShiftedConcResidual K₂ K₃ h Ω uh u3 s c dtC x =
      dtC x + weakConvect3D Ω uh u3 c x - (1 / h) * u3 x -
        (K₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 c) x +
          K₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 c) x) - s x := rfl

/-- Pointwise evaluation of `muRegShiftedConcResidual` at `x`. -/
@[simp, grind =] theorem muRegShiftedConcResidual_apply :
    muRegShiftedConcResidual K₂ K₃ h μ Ω uh s c dtC x =
      dtC x + weakConvect3D Ω uh (weakBaroclinicVertVel Ω (-h) uh) c x -
        (1 / h) * weakBaroclinicVertVel Ω (-h) uh x -
        (K₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 c) x +
          K₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 c) x) -
        μ * weakPartialDeriv Ω 0 (weakPartialDeriv Ω 0 c) x - s x := rfl

end

/-- Local strong solution on $[0, t_\mu]$ of the $\mu$-regularized parabolic primitive-equation
and shifted concentration system on $\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$. -/
def IsPeriodicMuRegularizedLocalSolution (ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu : ℝ)
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (ps c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < μ ∧ 0 < tMu ∧ uh 0 = uh₀ ∧ c 0 = c₀ ∧
  (∀ t ∈ Icc 0 tMu, IsBoxPeriodic L₁ L₂ h (uh t) ∧ IsEvenInZ (uh t)) ∧
  (∀ t ∈ Icc 0 tMu, IsBoxPeriodic L₁ L₂ h (ps t) ∧ IsEvenInZ (ps t)) ∧
  (∀ t ∈ Icc 0 tMu, IsBoxPeriodic L₁ L₂ h (c t) ∧ IsOddInZ (c t)) ∧
  (∀ t ∈ Icc 0 tMu, MemPeriodicHorizHk L₁ L₂ h 2 (uh t) ∧
    MemPeriodicDomainHk L₁ L₂ h 2 (c t)) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 tMu),
    MemPeriodicHorizHk L₁ L₂ h 3 (uh t) ∧
    MemPeriodicDomainHk L₁ L₂ h 3 (c t) ∧
    MemPeriodicDomainHk L₁ L₂ h 1 (ps t) ∧
    MemPeriodicHorizHk L₁ L₂ h 1 (dtUh t) ∧
    MemPeriodicDomainHk L₁ L₂ h 1 (dtC t)) ∧
  IntegrableOn (fun t : ℝ ↦ horizHkNormSq (periodicBox L₁ L₂ h) 3 (uh t) +
    domainHkNormSq (periodicBox L₁ L₂ h) 3 (c t)) (Icc 0 tMu) volume ∧
  IntegrableOn (fun t : ℝ ↦ horizHkNormSq (periodicBox L₁ L₂ h) 1 (dtUh t) +
    domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC t)) (Icc 0 tMu) volume ∧
  HasHorizWeakTimeDerivOn (periodicBox L₁ L₂ h) tMu uh dtUh ∧
  HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) tMu c dtC ∧
  (∀ t ∈ Icc 0 tMu, ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
    weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t) (slabJoin y h) = 0) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 tMu),
    weakPartialDeriv (periodicBox L₁ L₂ h) 2 (ps t)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
    (∀ i : Fin 2,
      peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) (uh t) (dtUh t)
        (weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) (ps t) i
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) ∧
    muRegShiftedConcResidual K₂ K₃ h μ (periodicBox L₁ L₂ h) (uh t) s (c t) (dtC t)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0

/-- Local strong solution on $[0, T]$ of the periodic parity-symmetric hydrostatic shifted
concentration equation driven by velocity $(\mathbf{u}_h, u_3)$ and source $s$, with
$L^\infty(0, T; H^2_{\mathrm{per}}(\Omega))$ regularity and crosswind-vertical diffusive
smoothing $\nabla_d c \in L^2(0, T; H^2_{\mathrm{per}}(\Omega)^2)$. -/
def IsLocalPeriodicConcentrationSolution (K₂ K₃ L₁ L₂ h T : ℝ)
    (uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < T ∧ c 0 = c₀ ∧
  (∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (c t) ∧ IsOddInZ (c t)) ∧
  (∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (c t)) ∧
  (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (c t) ≤ Mc) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T),
    MemDomainHk (periodicBox L₁ L₂ h) 2 (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c t)) ∧
    MemDomainHk (extPeriodicBox L₁ L₂ h) 2 (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (c t)) ∧
    MemDomainHk (periodicBox L₁ L₂ h) 2 (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c t)) ∧
    MemDomainHk (extPeriodicBox L₁ L₂ h) 2 (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (c t))) ∧
  IntegrableOn (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (c t))
    (Icc 0 T) volume ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 1 (dtC t)) ∧
  IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC t)) (Icc 0 T) volume ∧
  HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c dtC ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T),
    hydrostaticShiftedConcResidual K₂ K₃ h (periodicBox L₁ L₂ h) (uh t) (u3 t) s (c t) (dtC t)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0

/-- Global strong solution on $[0, \infty)$ of the periodic parity-symmetric hydrostatic shifted
concentration equation, i.e., a local strong concentration solution on $[0, T]$ for all $T > 0$. -/
def IsGlobalPeriodicConcentrationSolution (K₂ K₃ L₁ L₂ h : ℝ)
    (uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC

section
variable {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu T : ℝ}
  {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 ps c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Explicit logical unfolding of `IsPeriodicMuRegularizedLocalSolution`. -/
@[simp, grind =] theorem isPeriodicMuRegularizedLocalSolution_iff :
    IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu uh₀ c₀ s
      uh dtUh ps c dtC ↔
      0 < μ ∧ 0 < tMu ∧ uh 0 = uh₀ ∧ c 0 = c₀ ∧
      (∀ t ∈ Icc 0 tMu, IsBoxPeriodic L₁ L₂ h (uh t) ∧ IsEvenInZ (uh t)) ∧
      (∀ t ∈ Icc 0 tMu, IsBoxPeriodic L₁ L₂ h (ps t) ∧ IsEvenInZ (ps t)) ∧
      (∀ t ∈ Icc 0 tMu, IsBoxPeriodic L₁ L₂ h (c t) ∧ IsOddInZ (c t)) ∧
      (∀ t ∈ Icc 0 tMu, MemPeriodicHorizHk L₁ L₂ h 2 (uh t) ∧
        MemPeriodicDomainHk L₁ L₂ h 2 (c t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tMu),
        MemPeriodicHorizHk L₁ L₂ h 3 (uh t) ∧
        MemPeriodicDomainHk L₁ L₂ h 3 (c t) ∧
        MemPeriodicDomainHk L₁ L₂ h 1 (ps t) ∧
        MemPeriodicHorizHk L₁ L₂ h 1 (dtUh t) ∧
        MemPeriodicDomainHk L₁ L₂ h 1 (dtC t)) ∧
      IntegrableOn (fun t : ℝ ↦ horizHkNormSq (periodicBox L₁ L₂ h) 3 (uh t) +
        domainHkNormSq (periodicBox L₁ L₂ h) 3 (c t)) (Icc 0 tMu) volume ∧
      IntegrableOn (fun t : ℝ ↦ horizHkNormSq (periodicBox L₁ L₂ h) 1 (dtUh t) +
        domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC t)) (Icc 0 tMu) volume ∧
      HasHorizWeakTimeDerivOn (periodicBox L₁ L₂ h) tMu uh dtUh ∧
      HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) tMu c dtC ∧
      (∀ t ∈ Icc 0 tMu, ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t) (slabJoin y h) = 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tMu),
        weakPartialDeriv (periodicBox L₁ L₂ h) 2 (ps t)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
        (∀ i : Fin 2,
          peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) (uh t) (dtUh t)
            (weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) (ps t) i
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) ∧
        muRegShiftedConcResidual K₂ K₃ h μ (periodicBox L₁ L₂ h) (uh t) s (c t) (dtC t)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := Iff.rfl

/-- Explicit logical unfolding of `IsLocalPeriodicConcentrationSolution`. -/
@[simp, grind =] theorem isLocalPeriodicConcentrationSolution_iff :
    IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC ↔
      0 < T ∧ c 0 = c₀ ∧
      (∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (c t) ∧ IsOddInZ (c t)) ∧
      (∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (c t)) ∧
      (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (c t) ≤ Mc) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        MemDomainHk (periodicBox L₁ L₂ h) 2 (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c t)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (c t)) ∧
        MemDomainHk (periodicBox L₁ L₂ h) 2 (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c t)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (c t))) ∧
      IntegrableOn (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (c t))
        (Icc 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 1 (dtC t)) ∧
      IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC t)) (Icc 0 T) volume ∧
      HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c dtC ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        hydrostaticShiftedConcResidual K₂ K₃ h (periodicBox L₁ L₂ h) (uh t) (u3 t) s (c t) (dtC t)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := Iff.rfl

/-- Explicit logical unfolding of `IsGlobalPeriodicConcentrationSolution`. -/
@[simp, grind =] theorem isGlobalPeriodicConcentrationSolution_iff :
    IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s c dtC ↔
      ∀ T : ℝ, 0 < T → IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC :=
  Iff.rfl

/-- Every local periodic concentration solution has a strictly positive time horizon $T > 0$. -/
theorem IsLocalPeriodicConcentrationSolution.pos_horizon
    (hsol : IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC) : 0 < T :=
  hsol.1

/-- Every local periodic concentration solution attains the initial value $c(0) = c_0$. -/
theorem IsLocalPeriodicConcentrationSolution.c_zero
    (hsol : IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC) : c 0 = c₀ :=
  hsol.2.1

/-- Restriction of a global periodic concentration solution to any positive horizon $[0, T]$. -/
theorem IsGlobalPeriodicConcentrationSolution.local_on
    (hsol : IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s c dtC)
    (hT : 0 < T) :
    IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC :=
  hsol T hT

/-- Every global periodic concentration solution attains the initial value $c(0) = c_0$. -/
theorem IsGlobalPeriodicConcentrationSolution.c_zero
    (hsol : IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s c dtC) : c 0 = c₀ :=
  (hsol.local_on zero_lt_one).c_zero

end

end ConcentrationSolutions

/-! ### 2. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

section ConcentrationWitnesses

private def oddSinConc (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (Real.pi * slabVert x)

private def oddCosDeriv (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.pi * Real.cos (Real.pi * slabVert x)

private lemma oddSinConc_eval_half_ne_zero : oddSinConc (slabJoin 0 (1 / 2)) ≠ 0 := by
  dsimp [oddSinConc]
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact one_ne_zero

private lemma contDiff_oddSinConc : ContDiff ℝ ∞ oddSinConc :=
  Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

private lemma contDiff_oddCosDeriv : ContDiff ℝ ∞ oddCosDeriv :=
  contDiff_const.mul
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

private lemma isBoxPeriodic_oddSinConc : IsBoxPeriodic 1 1 1 oddSinConc := by
  simpa [oddSinConc] using isBoxPeriodic_sin_vert (L₁ := 1) (L₂ := 1) (h := 1) one_ne_zero

private lemma isOddInZ_oddSinConc : IsOddInZ oddSinConc := by
  simp [oddSinConc]

private lemma hasFDerivAt_oddSinConc (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt oddSinConc
      (Real.cos (Real.pi * y 2) • (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) y := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 z)
      (Real.pi • proj2) y := by
    simpa using proj2.hasFDerivAt.const_mul Real.pi
  exact (Real.hasDerivAt_sin (Real.pi * proj2 y)).comp_hasFDerivAt y h1

private lemma weakPartialDeriv_zero_oddSinConc :
    weakPartialDeriv (periodicBox 1 1 1) 0 oddSinConc
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
  refine (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
    (isBounded_periodicBox 1 1 1) 0 contDiff_oddSinConc).trans (Filter.Eventually.of_forall ?_)
  intro y
  simp [(hasFDerivAt_oddSinConc y).fderiv]

private lemma weakPartialDeriv_one_oddSinConc {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    weakPartialDeriv Ω 1 oddSinConc =ᵐ[volume.restrict Ω] 0 := by
  refine (weakPartialDeriv_eq_fderiv_ae_of_contDiff hΩ hbdd 1 contDiff_oddSinConc).trans
    (Filter.Eventually.of_forall ?_)
  intro y
  simp [(hasFDerivAt_oddSinConc y).fderiv]

private lemma weakPartialDeriv_two_oddSinConc {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    weakPartialDeriv Ω 2 oddSinConc =ᵐ[volume.restrict Ω] oddCosDeriv := by
  refine (weakPartialDeriv_eq_fderiv_ae_of_contDiff hΩ hbdd 2 contDiff_oddSinConc).trans
    (Filter.Eventually.of_forall ?_)
  intro y
  simp [(hasFDerivAt_oddSinConc y).fderiv, oddCosDeriv, slabVert_apply, mul_comm]

private lemma weakSecondPartial_zero_oddSinConc :
    weakPartialDeriv (periodicBox 1 1 1) 0
      (weakPartialDeriv (periodicBox 1 1 1) 0 oddSinConc)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
  rw [weakPartialDeriv_congr_ae 0 weakPartialDeriv_zero_oddSinConc]
  exact weakPartialDeriv_zero_ae (periodicBox 1 1 1) 0

private lemma weakSecondPartial_one_oddSinConc :
    weakPartialDeriv (periodicBox 1 1 1) 1
      (weakPartialDeriv (periodicBox 1 1 1) 1 oddSinConc)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
  rw [weakPartialDeriv_congr_ae 1
    (weakPartialDeriv_one_oddSinConc (isOpen_periodicBox 1 1 1) (isBounded_periodicBox 1 1 1))]
  exact weakPartialDeriv_zero_ae (periodicBox 1 1 1) 1

private lemma weakSecondPartial_two_oddSinConc :
    weakPartialDeriv (periodicBox 1 1 1) 2
      (weakPartialDeriv (periodicBox 1 1 1) 2 oddSinConc)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] fun x ↦ -Real.pi ^ 2 * oddSinConc x := by
  rw [weakPartialDeriv_congr_ae 2
    (weakPartialDeriv_two_oddSinConc (isOpen_periodicBox 1 1 1) (isBounded_periodicBox 1 1 1))]
  refine (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
    (isBounded_periodicBox 1 1 1) 2 contDiff_oddCosDeriv).trans (Filter.Eventually.of_forall ?_)
  intro y
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 z)
      (Real.pi • proj2) y := by
    simpa using proj2.hasFDerivAt.const_mul Real.pi
  have hd : HasFDerivAt oddCosDeriv
      (Real.pi • ((-Real.sin (Real.pi * proj2 y)) • (Real.pi • proj2))) y := by
    have hcos := (Real.hasDerivAt_cos (Real.pi * proj2 y)).comp_hasFDerivAt y h1
    exact hcos.const_mul Real.pi
  simp [hd.fderiv, proj2, oddSinConc, slabVert_apply]
  ring

/-- Non-vacuity witness for `IsPeriodicMuRegularizedLocalSolution`: on `periodicBox 1 1 1` at
$\mu = 1$ and $t_\mu = 1$, the stationary odd sinusoidal concentration $c^\mu(t, x) = \sin(\pi x_2)$
with zero velocity/pressure and source $s(x) = K_3 \pi^2 \sin(\pi x_2)$ is a valid local
$\mu$-regularized strong solution. -/
theorem exists_isPeriodicMuRegularizedLocalSolution_nonzero (ν₁ ν₂ ν₃ K₂ K₃ γ : ℝ) :
    ∃ (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ)
      (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (ps c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      c 0 (slabJoin 0 (1 / 2)) ≠ 0 ∧
      IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ 1 1 1 1 1 0 c₀ s
        uh dtUh ps c dtC := by
  have hΩ : IsOpen (periodicBox 1 1 1) := isOpen_periodicBox 1 1 1
  have hbdd : Bornology.IsBounded (periodicBox 1 1 1) := isBounded_periodicBox 1 1 1
  let s : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ K₃ * Real.pi ^ 2 * oddSinConc x
  have hbaro_zero :
      weakBaroclinicVertVel (periodicBox 1 1 1) (-1)
        (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 :=
    weakBaroclinicVertVel_ae_eq_zero_of_weakHorizDiv_ae_eq_zero
      (weakHorizDiv_zero_ae (periodicBox 1 1 1))
  refine ⟨oddSinConc, s, 0, 0, 0, fun _ ↦ oddSinConc, 0, oddSinConc_eval_half_ne_zero,
    zero_lt_one, zero_lt_one, rfl, rfl,
    fun _ _ ↦ ⟨isBoxPeriodic_const 1 1 1 0, isEvenInZ_zero⟩,
    fun _ _ ↦ ⟨isBoxPeriodic_const 1 1 1 0, isEvenInZ_zero⟩,
    fun _ _ ↦ ⟨isBoxPeriodic_oddSinConc, isOddInZ_oddSinConc⟩,
    fun _ _ ↦ ⟨memPeriodicHorizHk_zero_fun 1 1 1 2,
      memPeriodicDomainHk_of_contDiff 1 1 1 2 contDiff_oddSinConc⟩,
    ae_of_all _ fun _ ↦ ⟨memPeriodicHorizHk_zero_fun 1 1 1 3,
      memPeriodicDomainHk_of_contDiff 1 1 1 3 contDiff_oddSinConc,
      memPeriodicDomainHk_zero_fun 1 1 1 1,
      memPeriodicHorizHk_zero_fun 1 1 1 1,
      memPeriodicDomainHk_zero_fun 1 1 1 1⟩,
    by
      change IntegrableOn (fun _ : ℝ ↦ horizHkNormSq (periodicBox 1 1 1) 3 0 +
          domainHkNormSq (periodicBox 1 1 1) 3 oddSinConc) (Icc 0 1) volume
      exact continuous_const.continuousOn.integrableOn_Icc,
    by
      change IntegrableOn (fun _ : ℝ ↦ horizHkNormSq (periodicBox 1 1 1) 1 0 +
          domainHkNormSq (periodicBox 1 1 1) 1 0) (Icc 0 1) volume
      exact continuous_const.continuousOn.integrableOn_Icc,
    hasHorizWeakTimeDerivOn_const _ 1 0,
    hasScalarWeakTimeDerivOn_const _ 1 oddSinConc,
    fun _ _ ↦ weakBaroclinicVertVel_top_ae_eq_zero_of_weakHorizDiv_ae_eq_zero (by norm_num)
      (weakHorizDiv_zero_ae (periodicBox 1 1 1)),
    ae_of_all _ fun _ ↦ ⟨weakPartialDeriv_zero_ae (periodicBox 1 1 1) 2, ?_, ?_⟩⟩
  · intro i
    exact peHorizMomentumResidual_zero_const_ae ν₁ ν₂ ν₃ γ hΩ hbdd
      (weakBaroclinicVertVel (periodicBox 1 1 1) (-1) 0) 0 i
  · filter_upwards [weakConvect3D_zero_left_ae hbaro_zero oddSinConc, hbaro_zero,
      weakSecondPartial_zero_oddSinConc, weakSecondPartial_one_oddSinConc,
      weakSecondPartial_two_oddSinConc] with x hconv hbx hxx0 hxx1 hxx2
    rw [muRegShiftedConcResidual_apply]
    dsimp only [s, Pi.zero_apply]
    rw [hconv, hbx, hxx0, hxx1, hxx2]
    simp only [Pi.zero_apply]
    ring

/-- Vertical oddness sharpness: the constant profile $c^\mu \equiv 1$ fails
`IsPeriodicMuRegularizedLocalSolution` on $[0, 1]$ because it is not vertically odd. -/
theorem not_isPeriodicMuRegularizedLocalSolution_even_const (ν₁ ν₂ ν₃ K₂ K₃ γ : ℝ) :
    ¬ IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ 1 1 1 1 1 0 (fun _ ↦ 1) 0
      0 0 0 (fun _ _ ↦ 1) 0 :=
  fun h ↦ not_isOddInZ_const_of_ne_zero one_ne_zero
    (h.2.2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2

/-- Regularization positivity sharpness: no local $\mu$-regularized solution exists for
$\mu \le 0$. -/
theorem not_isPeriodicMuRegularizedLocalSolution_of_nonpos_mu
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu : ℝ} (hμ : μ ≤ 0)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {ps c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} :
    ¬ IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu uh₀ c₀ s
      uh dtUh ps c dtC :=
  fun hsol ↦ hμ.not_gt hsol.1

/-- Non-vacuity witness for `IsGlobalPeriodicConcentrationSolution`: on `periodicBox 1 1 1`
driven by zero velocity, $c(t, x) = \sin(\pi x_2)$ with source $s(x) = K_3 \pi^2 \sin(\pi x_2)$
is a nonzero global strong concentration solution. -/
theorem exists_isGlobalPeriodicConcentrationSolution_nonzero (K₂ K₃ : ℝ) :
    ∃ (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ) (c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      c 0 (slabJoin 0 (1 / 2)) ≠ 0 ∧
      IsGlobalPeriodicConcentrationSolution K₂ K₃ 1 1 1 0 0 c₀ s c dtC := by
  have hΩ : IsOpen (periodicBox 1 1 1) := isOpen_periodicBox 1 1 1
  have hbdd : Bornology.IsBounded (periodicBox 1 1 1) := isBounded_periodicBox 1 1 1
  have hΩ_ext : IsOpen (extPeriodicBox 1 1 1) := isOpen_extPeriodicBox 1 1 1
  have hbdd_ext : Bornology.IsBounded (extPeriodicBox 1 1 1) := isBounded_extPeriodicBox 1 1 1
  let s : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ K₃ * Real.pi ^ 2 * oddSinConc x
  refine ⟨oddSinConc, s, fun _ ↦ oddSinConc, 0, oddSinConc_eval_half_ne_zero, fun T hT ↦
    ⟨hT, rfl, fun _ _ ↦ ⟨isBoxPeriodic_oddSinConc, isOddInZ_oddSinConc⟩,
     fun _ _ ↦ memPeriodicDomainHk_of_contDiff 1 1 1 2 contDiff_oddSinConc,
     ⟨domainHkNormSq (periodicBox 1 1 1) 2 oddSinConc, domainHkNormSq_nonneg _ _ _,
       fun _ _ ↦ le_rfl⟩,
     ae_of_all _ fun _ ↦
       ⟨(memDomainHk_zero_fun hΩ 2).congr_ae
          (weakPartialDeriv_one_oddSinConc hΩ hbdd).symm,
        (memDomainHk_zero_fun hΩ_ext 2).congr_ae
          (weakPartialDeriv_one_oddSinConc hΩ_ext hbdd_ext).symm,
        (memDomainHk_of_contDiff_of_isBounded hΩ hbdd 2 contDiff_oddCosDeriv).congr_ae
          (weakPartialDeriv_two_oddSinConc hΩ hbdd).symm,
        (memDomainHk_of_contDiff_of_isBounded hΩ_ext hbdd_ext 2 contDiff_oddCosDeriv).congr_ae
          (weakPartialDeriv_two_oddSinConc hΩ_ext hbdd_ext).symm⟩,
     by
       change IntegrableOn (fun _ : ℝ ↦ diffusiveGradHkNormSq (periodicBox 1 1 1) 2 oddSinConc)
         (Icc 0 T) volume
       exact continuous_const.continuousOn.integrableOn_Icc,
     ae_of_all _ fun _ ↦ memPeriodicDomainHk_zero_fun 1 1 1 1,
     by
       change IntegrableOn (fun _ : ℝ ↦ domainHkNormSq (periodicBox 1 1 1) 1 0) (Icc 0 T) volume
       exact continuous_const.continuousOn.integrableOn_Icc,
     hasScalarWeakTimeDerivOn_const _ T oddSinConc,
     ae_of_all _ fun _ ↦ ?_⟩⟩
  filter_upwards [weakConvect3D_zero_left_ae (Filter.EventuallyEq.rfl :
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (periodicBox 1 1 1)] 0) oddSinConc,
    weakSecondPartial_one_oddSinConc, weakSecondPartial_two_oddSinConc] with x hconv hxx1 hxx2
  rw [hydrostaticShiftedConcResidual_apply]
  dsimp only [s, Pi.zero_apply]
  rw [hconv, hxx1, hxx2]
  simp only [Pi.zero_apply]
  ring

/-- Non-vacuity witness for `IsLocalPeriodicConcentrationSolution` on $[0, 1]$. -/
theorem exists_isLocalPeriodicConcentrationSolution_nonzero (K₂ K₃ : ℝ) :
    ∃ (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ) (c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      c 0 (slabJoin 0 (1 / 2)) ≠ 0 ∧
      IsLocalPeriodicConcentrationSolution K₂ K₃ 1 1 1 1 0 0 c₀ s c dtC := by
  obtain ⟨c₀, s, c, dtC, hne, hglob⟩ := exists_isGlobalPeriodicConcentrationSolution_nonzero K₂ K₃
  exact ⟨c₀, s, c, dtC, hne, hglob.local_on zero_lt_one⟩

/-- Vertical oddness sharpness: the constant profile $c \equiv 1$ fails
`IsLocalPeriodicConcentrationSolution` on $[0, 1]$. -/
theorem not_isLocalPeriodicConcentrationSolution_even_const (K₂ K₃ : ℝ) :
    ¬ IsLocalPeriodicConcentrationSolution K₂ K₃ 1 1 1 1 0 0 (fun _ ↦ 1) 0 (fun _ _ ↦ 1) 0 :=
  fun h ↦ not_isOddInZ_const_of_ne_zero one_ne_zero (h.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2

/-- Vertical oddness sharpness: the constant profile $c \equiv 1$ fails
`IsGlobalPeriodicConcentrationSolution`. -/
theorem not_isGlobalPeriodicConcentrationSolution_even_const (K₂ K₃ : ℝ) :
    ¬ IsGlobalPeriodicConcentrationSolution K₂ K₃ 1 1 1 0 0 (fun _ ↦ 1) 0 (fun _ _ ↦ 1) 0 :=
  fun h ↦ not_isLocalPeriodicConcentrationSolution_even_const K₂ K₃ (h.local_on zero_lt_one)

/-- Horizon positivity sharpness: no local periodic concentration solution exists on $[0, T]$
when $T \le 0$. -/
theorem not_isLocalPeriodicConcentrationSolution_of_nonpos_horizon
    {K₂ K₃ L₁ L₂ h T : ℝ} (hT : T ≤ 0)
    {uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} :
    ¬ IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s c dtC :=
  fun hsol ↦ hT.not_gt hsol.pos_horizon

end ConcentrationWitnesses

/-! ### 3. Cao–Li–Titi (2014) local regularization, zero-viscosity limit, and continuation -/

section CaoLiTitiTheorem

/-- Almost-everywhere congruence of `peHorizMomentumResidual` in the vertical velocity argument. -/
private lemma peHorizMomentumResidual_congr_u3_ae
    {ν₁ ν₂ ν₃ γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 u3' p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu3 : u3 =ᵐ[volume.restrict Ω] u3') (i : Fin 2) :
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ Ω uh dtUh u3 p i
      =ᵐ[volume.restrict Ω]
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ Ω uh dtUh u3' p i := by
  filter_upwards [hu3] with x hx
  rw [peHorizMomentumResidual_apply, peHorizMomentumResidual_apply,
    weakConvect3D_apply, weakConvect3D_apply, hx]

/-- Assemble an `IsPeriodicMuRegularizedLocalSolution` witness on $[0, T]$ from a global periodic
strong velocity solution and a modal $\mu$-regularized concentration solution `MuRegModalSol`. -/
private lemma isPeriodicMuRegularizedLocalSolution_of_muRegModalSol
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ T : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hμ : 0 < μ) (hT : 0 < T)
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd) :
    IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ T uh₀ c₀ s
      uh dtUh ps sol.cPhys sol.dtCPhys := by
  obtain ⟨huh3_int, hdtUh1_int⟩ := integrableOn_horizHkNormSq_velocity hinit hV hT.le
  obtain ⟨huh0, huh_per, hu3_per, hps_per, huh3, -, -, -, hdtUh2, -, hwt_uh, hu3_2, -, -,
    hbaro, hps1, hps_z, hmom⟩ := hV
  obtain ⟨hc_per, hc2, hc3_dt1, hc3_int, hdtC1_int, hwt_c, hpde_c⟩ := sol.physical_clauses
  have hsub_Ici : Icc 0 T ⊆ Ici 0 := fun _ ht ↦ ht.1
  refine ⟨hμ, hT, huh0, sol.cPhys_zero,
    fun t ht ↦ huh_per t ht.1,
    fun t ht ↦ hps_per t ht.1,
    hc_per,
    fun t ht ↦ ⟨(huh3 t ht.1).mono (by omega : 2 ≤ 3), hc2 t ht⟩,
    ?_,
    huh3_int.add hc3_int,
    hdtUh1_int.add hdtC1_int,
    hwt_uh.on T,
    hwt_c,
    fun t ht ↦ weakBaroclinicVertVel_top_ae_eq_zero_of_odd_periodic hinit.1 hinit.2.1 hinit.2.2.1
      ((huh3 t ht.1).mono (by omega : 1 ≤ 3)) (hu3_2 t ht.1)
      (hu3_per t ht.1).1 (hu3_per t ht.1).2 (hbaro t ht.1),
    ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hc3_dt1,
      ae_restrict_of_ae_restrict_of_subset hsub_Ici hps1,
      ae_restrict_of_ae_restrict_of_subset hsub_Ici hdtUh2]
      with t ht ⟨hc3, hdt1⟩ hp1 hdu2
    exact ⟨huh3 t ht.1, hc3, hp1, hdu2.mono (by omega : 1 ≤ 2), hdt1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub_Ici hps_z,
      ae_restrict_of_ae_restrict_of_subset hsub_Ici hmom, hpde_c]
      with t ht hpz hm hpde
    refine ⟨hpz,
      fun i ↦ (peHorizMomentumResidual_congr_u3_ae (hbaro t ht.1) i).symm.trans (hm i), hpde⟩

/-- **Cao–Li–Titi parabolic $\mu$-regularization, uniform local strong well-posedness, and
maximal-interval $H^2(\Omega)$ continuation criterion** (Cao–Li–Titi 2014,
*Arch. Ration. Mech. Anal.* 214, 35–76): for positive viscosities $\nu_1, \nu_2, \nu_3 > 0$,
crosswind/vertical diffusivities $K_2, K_3 > 0$, any Coriolis parameter $\gamma \in \mathbb{R}$,
admissible periodic initial velocity data $(\mathbf{u}_{h,0}, u_{3,0})$ on
$\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$, any global periodic strong velocity solution
$(\mathbf{u}_h, \partial_t \mathbf{u}_h, u_3, p_s)$, and any $(L_1, L_2, 2h)$-periodic odd-in-$z$
initial concentration and source $c_0, s \in H^2_{\mathrm{per}}(\Omega)$:
1. every $\mu > 0$ admits a local $\mu$-regularized parabolic strong solution on some $[0, t_\mu]$;
2. there exist a $\mu$-independent time $t_0 > 0$, a unique local strong concentration solution on
   $[0, t_0]$, and a sequence $\mu_j \to 0^+$ of local $\mu_j$-regularized strong solutions on
   $[0, t_0]$ converging to $(\mathbf{u}_h, c_{\mathrm{loc}})$ pointwise in $H^1(\Omega)^3$ and in
   $L^2(0, t_0; H^2(\Omega)^2) \times L^2(0, t_0; \nabla_d H^1(\Omega))$;
3. any finite a priori bound $B(T) \ge 0$ controlling both $\sup_{t \in [0, T]} \|c(t)\|_{H^2}^2$
   and $\int_0^T \|\nabla_d c(t)\|_{H^2}^2\,dt$ for all local strong solutions yields a unique
   global strong concentration solution obeying the same bounds. -/
theorem caoLiTiti_periodicConcentration_localAndContinuation
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    (∀ μ : ℝ, 0 < μ →
      ∃ (tMu : ℝ) (uhM dtUhM : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        (psM cM dtCM : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu uh₀ c₀ s
          uhM dtUhM psM cM dtCM) ∧
    (∃ (t₀ : ℝ) (cLoc dtCLoc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (μSeq : ℕ → ℝ)
        (uhSeq dtUhSeq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        (psSeq cSeq dtCSeq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < t₀ ∧
      IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h t₀ uh u3 c₀ s cLoc dtCLoc ∧
      (∀ c' dtC' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
        IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h t₀ uh u3 c₀ s c' dtC' →
        ∀ t ∈ Icc 0 t₀, c' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] cLoc t) ∧
      Tendsto μSeq atTop (𝓝 0) ∧
      (∀ j : ℕ, IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h (μSeq j) t₀
        uh₀ c₀ s (uhSeq j) (dtUhSeq j) (psSeq j) (cSeq j) (dtCSeq j)) ∧
      (∀ t ∈ Icc 0 t₀, Tendsto (fun j : ℕ ↦
          horizHkNormSq (periodicBox L₁ L₂ h) 1 (uhSeq j t - uh t) +
            domainHkNormSq (periodicBox L₁ L₂ h) 1 (cSeq j t - cLoc t))
        atTop (𝓝 0)) ∧
      (∀ j : ℕ, IntegrableOn
        (fun t : ℝ ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (uhSeq j t - uh t))
        (Icc 0 t₀) volume) ∧
      (∀ j : ℕ, IntegrableOn
        (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 (cSeq j t - cLoc t))
        (Icc 0 t₀) volume) ∧
      Tendsto (fun j : ℕ ↦
          (∫ t in Icc 0 t₀, horizHkNormSq (periodicBox L₁ L₂ h) 2 (uhSeq j t - uh t)) +
            ∫ t in Icc 0 t₀,
              diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 (cSeq j t - cLoc t))
        atTop (𝓝 0)) ∧
    (∀ B : ℝ → ℝ, (∀ T : ℝ, 0 < T → 0 ≤ B T) →
      (∀ (T : ℝ) (cT dtCT : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s cT dtCT →
        (∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ B T) ∧
          ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ B T) →
      ∃ cGlob dtCGlob : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
        IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s cGlob dtCGlob ∧
        (∀ T : ℝ, 0 < T →
          (∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ B T) ∧
            ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ B T) ∧
        ∀ c' dtC' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
          IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s c' dtC' →
          ∀ t : ℝ, 0 ≤ t → c' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] cGlob t) := by
  obtain ⟨_, _, _⟩ : 0 < ν₁ ∧ 0 < ν₂ ∧ 0 < ν₃ := ⟨hν₁, hν₂, hν₃⟩
  refine ⟨?_, ?_, ?_⟩
  -- Part 1: local $\mu$-regularized parabolic strong existence for every $\mu > 0$.
  · intro μ hμ
    obtain ⟨_, _, _, _, hex⟩ :=
      exists_muRegModalSol_uniform hinit hV hK₂ hK₃ zero_lt_one
        hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
    let sol := (hex μ hμ).choose
    exact ⟨1, uh, dtUh, ps, sol.cPhys, sol.dtCPhys,
      isPeriodicMuRegularizedLocalSolution_of_muRegModalSol hinit hV hμ zero_lt_one sol⟩
  -- Part 2: $\mu$-independent local well-posedness and $\mu_j \to 0^+$ strong convergence.
  · obtain ⟨cLoc, dtCLoc, _, solSeq, hc0, _, hc_per, hc_mem, hMc, hgrad, hgrad_int,
      hdt_mem, hdt_int, hwt, hpde, hconv_h1, hdiff_int, hconv_grad⟩ :=
      exists_zeroViscosityLimit_local hinit hV hK₂ hK₃ zero_lt_one
        hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
    refine ⟨1, cLoc, dtCLoc, muRegSeq, fun _ ↦ uh, fun _ ↦ dtUh, fun _ ↦ ps,
      fun j ↦ (solSeq j).cPhys, fun j ↦ (solSeq j).dtCPhys, zero_lt_one,
      ⟨zero_lt_one, hc0, hc_per, hc_mem, hMc, hgrad, hgrad_int, hdt_mem, hdt_int, hwt, hpde⟩,
      ?_, tendsto_muRegSeq,
      fun j ↦ isPeriodicMuRegularizedLocalSolution_of_muRegModalSol hinit hV
        (muRegSeq_pos j) zero_lt_one (solSeq j),
      fun t ht ↦ by simpa only [sub_self, horizHkNormSq_zero, zero_add] using hconv_h1 t ht,
      fun _ ↦ by
        simpa only [sub_self, horizHkNormSq_zero] using
          (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) volume),
      hdiff_int,
      by simpa only [sub_self, horizHkNormSq_zero, integral_zero, zero_add] using hconv_grad⟩
    intro c' dtC' hc'
    exact localConcentration_unique_ae hinit hV hK₂ hK₃ zero_lt_one
      hc'.2.1 hc0 hc'.2.2.1 hc_per hc'.2.2.2.1 hc_mem hc'.2.2.2.2.2.1 hgrad
      hc'.2.2.2.2.2.2.2.1 hdt_mem hc'.2.2.2.2.2.2.2.2.1 hdt_int
      hc'.2.2.2.2.2.2.2.2.2.1 hwt hc'.2.2.2.2.2.2.2.2.2.2 hpde
  -- Part 3: global strong continuation, a priori bounds, and global a.e. uniqueness.
  · intro B _ hapriori
    obtain ⟨cGlob, dtCGlob, hglob_fam⟩ :=
      exists_globalConcentration_local_family hinit hV hK₂ hK₃
        hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
    have hglob : IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s cGlob dtCGlob :=
      fun T hT ↦
        let ⟨h0, hper, hmem, hMc, hgrad, hgi, hdm, hdi, hwt, hpde⟩ := hglob_fam T hT
        ⟨hT, h0, hper, hmem, hMc, hgrad, hgi, hdm, hdi, hwt, hpde⟩
    refine ⟨cGlob, dtCGlob, hglob, fun T hT ↦ hapriori T cGlob dtCGlob (hglob T hT), ?_⟩
    intro c' dtC' hc' t ht
    have hT : 0 < t + 1 := by linarith
    have h1 := hc' (t + 1) hT
    have h2 := hglob (t + 1) hT
    exact localConcentration_unique_ae hinit hV hK₂ hK₃ hT
      h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2.1 h2.2.2.2.1 h1.2.2.2.2.2.1 h2.2.2.2.2.2.1
      h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1
      h1.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1
      h1.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2 t ⟨ht, by linarith⟩

/-- Unconditional local $\mu$-regularized parabolic strong existence for every $\mu > 0$. -/
theorem exists_isPeriodicMuRegularizedLocalSolution
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hμ : 0 < μ)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ (tMu : ℝ) (uhM dtUhM : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (psM cM dtCM : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsPeriodicMuRegularizedLocalSolution ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h μ tMu uh₀ c₀ s
        uhM dtUhM psM cM dtCM :=
  (caoLiTiti_periodicConcentration_localAndContinuation hν₁ hν₂ hν₃ hK₂ hK₃
    hinit hV hc₀ hc₀_per hc₀_odd hs hs_per hs_odd).1 μ hμ

/-- Unconditional local strong existence and uniqueness on a positive horizon $[0, t_0]$ for the
periodic hydrostatic shifted concentration equation. -/
theorem exists_localPeriodicConcentrationSolution
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ (t₀ : ℝ) (cLoc dtCLoc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < t₀ ∧
      IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h t₀ uh u3 c₀ s cLoc dtCLoc ∧
      ∀ c' dtC' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
        IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h t₀ uh u3 c₀ s c' dtC' →
        ∀ t ∈ Icc 0 t₀, c' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] cLoc t := by
  obtain ⟨t₀, cLoc, dtCLoc, _, _, _, _, _, _, ht₀, hloc, huniq, -⟩ :=
    (caoLiTiti_periodicConcentration_localAndContinuation hν₁ hν₂ hν₃ hK₂ hK₃
      hinit hV hc₀ hc₀_per hc₀_odd hs hs_per hs_odd).2.1
  exact ⟨t₀, cLoc, dtCLoc, ht₀, hloc, huniq⟩

/-- Global strong concentration existence from any finite a priori $H^2(\Omega)$ bound $B(T)$. -/
theorem exists_globalPeriodicConcentrationSolution_of_apriori_bound
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s)
    {B : ℝ → ℝ} (hB : ∀ T : ℝ, 0 < T → 0 ≤ B T)
    (hapriori : ∀ (T : ℝ) (cT dtCT : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s cT dtCT →
      (∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ B T) ∧
        ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ B T) :
    ∃ cGlob dtCGlob : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s cGlob dtCGlob ∧
      ∀ T : ℝ, 0 < T →
        (∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ B T) ∧
          ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ B T := by
  obtain ⟨cGlob, dtCGlob, hglob, hbd, -⟩ :=
    (caoLiTiti_periodicConcentration_localAndContinuation hν₁ hν₂ hν₃ hK₂ hK₃
      hinit hV hc₀ hc₀_per hc₀_odd hs hs_per hs_odd).2.2 B hB hapriori
  exact ⟨cGlob, dtCGlob, hglob, hbd⟩

/-- Global almost-everywhere uniqueness of periodic strong concentration solutions under any
finite a priori $H^2(\Omega)$ bound $B(T)$. -/
theorem isGlobalPeriodicConcentrationSolution_unique_of_apriori_bound
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s)
    {B : ℝ → ℝ} (hB : ∀ T : ℝ, 0 < T → 0 ≤ B T)
    (hapriori : ∀ (T : ℝ) (cT dtCT : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s cT dtCT →
      (∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ B T) ∧
        ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ B T)
    {c₁ dtC₁ c₂ dtC₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₁ : IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s c₁ dtC₁)
    (hc₂ : IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s c₂ dtC₂)
    {t : ℝ} (ht : 0 ≤ t) :
    c₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] c₂ t := by
  obtain ⟨cGlob, dtCGlob, -, -, huniq⟩ :=
    (caoLiTiti_periodicConcentration_localAndContinuation hν₁ hν₂ hν₃ hK₂ hK₃
      hinit hV hc₀ hc₀_per hc₀_odd hs hs_per hs_odd).2.2 B hB hapriori
  exact (huniq c₁ dtC₁ hc₁ t ht).trans (huniq c₂ dtC₂ hc₂ t ht).symm

/-- Global strong concentration existence from a uniform time-independent a priori $H^2(\Omega)$
bound $M \ge 0$. -/
theorem exists_globalPeriodicConcentrationSolution_of_const_bound
    {ν₁ ν₂ ν₃ K₂ K₃ γ L₁ L₂ h M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hM : 0 ≤ M)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s)
    (hapriori : ∀ (T : ℝ) (cT dtCT : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsLocalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h T uh u3 c₀ s cT dtCT →
      (∀ t ∈ Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ M) ∧
        ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cT t) ≤ M) :
    ∃ cGlob dtCGlob : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      IsGlobalPeriodicConcentrationSolution K₂ K₃ L₁ L₂ h uh u3 c₀ s cGlob dtCGlob ∧
      (∀ t : ℝ, 0 ≤ t → domainHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ M) ∧
      ∀ T : ℝ, 0 < T →
        ∫ t in Icc 0 T, diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ M := by
  obtain ⟨cGlob, dtCGlob, hglob, hbd⟩ :=
    exists_globalPeriodicConcentrationSolution_of_apriori_bound hν₁ hν₂ hν₃ hK₂ hK₃
      hinit hV hc₀ hc₀_per hc₀_odd hs hs_per hs_odd (B := fun _ ↦ M) (fun _ _ ↦ hM) hapriori
  exact ⟨cGlob, dtCGlob, hglob,
    fun t ht ↦ (hbd (t + 1) (by linarith)).1 t ⟨ht, by linarith⟩,
    fun T hT ↦ (hbd T hT).2⟩

end CaoLiTitiTheorem

end TauCeti.PDE
