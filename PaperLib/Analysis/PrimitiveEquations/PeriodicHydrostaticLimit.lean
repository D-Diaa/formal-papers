module

public import PaperLib.Analysis.PrimitiveEquations.WeakOperators

import PaperLib.Analysis.PrimitiveEquations.AnisotropicConcentration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Hydrostatic Velocity Limit of the Rescaled 3D Anisotropic Navier–Stokes System

This module formulates the periodic parity-symmetric $\varepsilon$-anisotropic three-dimensional
Navier–Stokes system and the decoupled shifted anisotropic advection-diffusion equation on symmetric
periodic boxes $\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$, proves all six
$O(\varepsilon^2)$ strong velocity convergence rates and $\varepsilon \to 0^+$ filter limits under
minimal Sobolev regularity hypotheses, constructs explicit non-zero witnesses and
hypothesis-sharpness counterexamples (including failure of vertical reflection invariance when
$\beta \ne 0$), and proves the Petcu–Wirosoetisno (2005) & Li–Titi (2019) hydrostatic velocity
limit theorem together with its existence, uniqueness, convergence, and decoupled
passive-concentration corollaries.

## Main declarations

* Pointwise weak PDE residuals: `anisotropicHorizMomentumResidual1`,
  `anisotropicHorizMomentumResidual2`, `anisotropicVertMomentumResidual`,
  `anisotropicShiftedConcResidual`.
* Strong solution structures and global velocity difference bound:
  `IsPeriodicAnisotropicStrongSolution`, `IsPeriodicAnisotropicConcStrongSolution`,
  `SatisfiesPeriodicVelocityDiffBound`.
* Strong velocity convergence rates and filter limits:
  `strong_conv_horizVel_linfty_h2_rate`, `tendsto_strong_conv_horizVel_linfty_h2`,
  `strong_conv_scaledVertVel_linfty_h2_rate`, `tendsto_strong_conv_scaledVertVel_linfty_h2`,
  `strong_conv_horizGrad_l2_h2_rate`, `tendsto_strong_conv_horizGrad_l2_h2`,
  `strong_conv_vertVel_l2_h2_rate`, `tendsto_strong_conv_vertVel_l2_h2`,
  `strong_conv_scaledVertGrad_l2_h2_rate`, `tendsto_strong_conv_scaledVertGrad_l2_h2`,
  `strong_conv_vertVel_linfty_h1_rate`, `tendsto_strong_conv_vertVel_linfty_h1`.
* Witnesses and sharpness counterexamples:
  `exists_isPeriodicAnisotropicStrongSolution_nonzero`,
  `not_isPeriodicAnisotropicStrongSolution_odd_const`,
  `exists_isPeriodicAnisotropicConcStrongSolution_nonzero`,
  `not_isPeriodicAnisotropicConcStrongSolution_even_const`,
  `exists_satisfiesPeriodicVelocityDiffBound_nonzero`,
  `not_satisfiesPeriodicVelocityDiffBound_eps_zero_nonzero`,
  `anisotropicVertMomentumResidual_cosShear_ae_eq`,
  `anisotropicVertMomentumResidual_cosShear_ne_zero`.
* Petcu–Wirosoetisno (2005) & Li–Titi (2019) hydrostatic limit and corollaries:
  `liTiti_periodicPE_hydrostaticVelocityLimit`, `exists_isPeriodicPEVelocityStrongSolution`,
  `isPeriodicPEVelocityStrongSolution_unique_uh`, `isPeriodicPEVelocityStrongSolution_unique_u3`,
  `exists_periodicAnisotropic_hydrostaticLimit`, `isPeriodicAnisotropicStrongSolution_unique`,
  `exists_periodicHydrostatic_tendsto_horizVel_h2`, `exists_periodicHydrostatic_tendsto_vertVel_h1`,
  `exists_unique_periodicAnisotropicConc_of_hydrostaticLimit`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PrimitiveEquations

open Filter MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Anisotropic PDE residuals, periodic strong solutions, and velocity difference bounds -/

section AnisotropicResidualsAndSolutions

/-- First horizontal momentum residual of the $\varepsilon$-rescaled anisotropic Navier–Stokes
system: $\partial_t u_1^\varepsilon + (\mathbf{u}^\varepsilon \cdot \nabla) u_1^\varepsilon -
\Delta_\nu u_1^\varepsilon - \gamma u_2^\varepsilon + \varepsilon \beta u_3^\varepsilon +
\partial_1 p^\varepsilon$. -/
@[expose] def anisotropicHorizMomentumResidual1 (ν₁ ν₂ ν₃ β γ ε : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dtUh x 0 + weakConvect3D Ω uh u3 (fun y ↦ uh y 0) x -
    weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (fun y ↦ uh y 0) x - γ * uh x 1 +
    ε * β * u3 x + weakPartialDeriv Ω 0 p x

/-- Second horizontal momentum residual of the $\varepsilon$-rescaled anisotropic Navier–Stokes
system: $\partial_t u_2^\varepsilon + (\mathbf{u}^\varepsilon \cdot \nabla) u_2^\varepsilon -
\Delta_\nu u_2^\varepsilon + \gamma u_1^\varepsilon - \alpha \varepsilon u_3^\varepsilon +
\partial_2 p^\varepsilon$. -/
@[expose] def anisotropicHorizMomentumResidual2 (ν₁ ν₂ ν₃ α γ ε : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dtUh x 1 + weakConvect3D Ω uh u3 (fun y ↦ uh y 1) x -
    weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (fun y ↦ uh y 1) x + γ * uh x 0 -
    α * ε * u3 x + weakPartialDeriv Ω 1 p x

/-- Rescaled vertical momentum residual of the $\varepsilon$-rescaled anisotropic Navier–Stokes
system: $\varepsilon^2 (\partial_t u_3^\varepsilon + (\mathbf{u}^\varepsilon \cdot \nabla)
u_3^\varepsilon - \Delta_\nu u_3^\varepsilon) + \varepsilon \alpha u_2^\varepsilon -
\varepsilon \beta u_1^\varepsilon + \partial_3 p^\varepsilon$. -/
@[expose] def anisotropicVertMomentumResidual (ν₁ ν₂ ν₃ α β ε : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 dtU3 p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε ^ 2 * (dtU3 x + weakConvect3D Ω uh u3 u3 x - weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω u3 x) +
    ε * α * uh x 1 - ε * β * uh x 0 + weakPartialDeriv Ω 2 p x

/-- Shifted anisotropic advection-diffusion residual on a slab of half-depth $h$:
$\partial_t c^\varepsilon + (\mathbf{u}^\varepsilon \cdot \nabla) c^\varepsilon -
\frac{1}{h} u_3^\varepsilon - \varepsilon K_1 \partial_{11}^2 c^\varepsilon -
(K_2 \partial_{22}^2 c^\varepsilon + K_3 \partial_{33}^2 c^\varepsilon) - s$. -/
@[expose] def anisotropicShiftedConcResidual (K₁ K₂ K₃ h ε : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 c dtC s : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dtC x + weakConvect3D Ω uh u3 c x - (1 / h) * u3 x -
    ε * K₁ * weakPartialDeriv Ω 0 (weakPartialDeriv Ω 0 c) x -
    (K₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 c) x +
      K₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 c) x) - s x

section
variable (ν₁ ν₂ ν₃ K₁ K₂ K₃ α β γ h ε : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  (uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
  (u3 dtU3 p c dtC s : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))

/-- Pointwise evaluation of `anisotropicHorizMomentumResidual1` at `x`. -/
@[simp, grind =] theorem anisotropicHorizMomentumResidual1_apply :
    anisotropicHorizMomentumResidual1 ν₁ ν₂ ν₃ β γ ε Ω uh dtUh u3 p x =
      dtUh x 0 + weakConvect3D Ω uh u3 (fun y ↦ uh y 0) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (fun y ↦ uh y 0) x - γ * uh x 1 +
        ε * β * u3 x + weakPartialDeriv Ω 0 p x := rfl

/-- Pointwise evaluation of `anisotropicHorizMomentumResidual2` at `x`. -/
@[simp, grind =] theorem anisotropicHorizMomentumResidual2_apply :
    anisotropicHorizMomentumResidual2 ν₁ ν₂ ν₃ α γ ε Ω uh dtUh u3 p x =
      dtUh x 1 + weakConvect3D Ω uh u3 (fun y ↦ uh y 1) x -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω (fun y ↦ uh y 1) x + γ * uh x 0 -
        α * ε * u3 x + weakPartialDeriv Ω 1 p x := rfl

/-- Pointwise evaluation of `anisotropicVertMomentumResidual` at `x`. -/
@[simp, grind =] theorem anisotropicVertMomentumResidual_apply :
    anisotropicVertMomentumResidual ν₁ ν₂ ν₃ α β ε Ω uh u3 dtU3 p x =
      ε ^ 2 * (dtU3 x + weakConvect3D Ω uh u3 u3 x - weakAnisotropicLaplacian ν₁ ν₂ ν₃ Ω u3 x) +
        ε * α * uh x 1 - ε * β * uh x 0 + weakPartialDeriv Ω 2 p x := rfl

/-- Pointwise evaluation of `anisotropicShiftedConcResidual` at `x`. -/
@[simp, grind =] theorem anisotropicShiftedConcResidual_apply :
    anisotropicShiftedConcResidual K₁ K₂ K₃ h ε Ω uh u3 c dtC s x =
      dtC x + weakConvect3D Ω uh u3 c x - (1 / h) * u3 x -
        ε * K₁ * weakPartialDeriv Ω 0 (weakPartialDeriv Ω 0 c) x -
        (K₂ * weakPartialDeriv Ω 1 (weakPartialDeriv Ω 1 c) x +
          K₃ * weakPartialDeriv Ω 2 (weakPartialDeriv Ω 2 c) x) - s x := rfl
end

/-- Global parity-symmetric periodic strong velocity/pressure solution of the
$\varepsilon$-rescaled 3D anisotropic Navier–Stokes system on
$\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$. -/
structure IsPeriodicAnisotropicStrongSolution (ν₁ ν₂ ν₃ α β γ L₁ L₂ h ε : ℝ)
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 dtU3 p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  pos_L₁ : 0 < L₁
  pos_L₂ : 0 < L₂
  pos_h : 0 < h
  pos_ν₁ : 0 < ν₁
  pos_ν₂ : 0 < ν₂
  pos_ν₃ : 0 < ν₃
  init_uh : uh 0 = uh₀
  init_u3 : u3 0 = u3₀
  periodic_uh : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uh t)
  even_uh : ∀ t, 0 ≤ t → IsEvenInZ (uh t)
  periodic_u3 : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3 t)
  odd_u3 : ∀ t, 0 ≤ t → IsOddInZ (u3 t)
  periodic_p : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (p t)
  even_p : ∀ t, 0 ≤ t → IsEvenInZ (p t)
  mem_uh_h3 : ∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uh t)
  mem_u3_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3 t)
  mem_u3_h3_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (u3 t)
  integrable_grad_eps_u3 : ∀ T, 0 ≤ T → IntegrableOn
    (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3 t)) (Icc 0 T)
  mem_p_h1_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (p t)
  mem_dtUh_h1_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 1 (dtUh t)
  mem_dtU3_h1_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (dtU3 t)
  weakTimeDeriv_uh : HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uh dtUh
  weakTimeDeriv_u3 : HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) u3 dtU3
  baroclinic_u3 : ∀ t, 0 ≤ t → u3 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)
  horizMomentum1_ae : ∀ᵐ t ∂volume.restrict (Ici 0),
    anisotropicHorizMomentumResidual1 ν₁ ν₂ ν₃ β γ ε (periodicBox L₁ L₂ h)
      (uh t) (dtUh t) (u3 t) (p t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0
  horizMomentum2_ae : ∀ᵐ t ∂volume.restrict (Ici 0),
    anisotropicHorizMomentumResidual2 ν₁ ν₂ ν₃ α γ ε (periodicBox L₁ L₂ h)
      (uh t) (dtUh t) (u3 t) (p t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0
  vertMomentum_ae : ∀ᵐ t ∂volume.restrict (Ici 0),
    anisotropicVertMomentumResidual ν₁ ν₂ ν₃ α β ε (periodicBox L₁ L₂ h)
      (uh t) (u3 t) (dtU3 t) (p t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0

/-- Global parity-symmetric periodic strong solution of the passive shifted anisotropic
advection-diffusion equation driven by a velocity field $(\mathbf{u}_h, u_3)$ and time-dependent
source $s$ on $\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$. -/
structure IsPeriodicAnisotropicConcStrongSolution (K₁ K₂ K₃ L₁ L₂ h ε : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  pos_L₁ : 0 < L₁
  pos_L₂ : 0 < L₂
  pos_h : 0 < h
  pos_K₁ : 0 < K₁
  pos_K₂ : 0 < K₂
  pos_K₃ : 0 < K₃
  init_c : c 0 = c₀
  periodic_c : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (c t)
  odd_c : ∀ t, 0 ≤ t → IsOddInZ (c t)
  mem_c_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (c t)
  mem_c_h3_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (c t)
  integrable_c_h3 : ∀ T, 0 ≤ T → IntegrableOn
    (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (c t)) (Icc 0 T)
  mem_dtC_h1_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (dtC t)
  weakTimeDeriv_c : HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) c dtC
  conc_ae : ∀ᵐ t ∂volume.restrict (Ici 0),
    anisotropicShiftedConcResidual K₁ K₂ K₃ h ε (periodicBox L₁ L₂ h)
      (uh t) (u3 t) (c t) (dtC t) (s t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0

/-- Global $O(\varepsilon^2)$ velocity difference estimate between the $\varepsilon$-anisotropic
velocity $(\mathbf{u}_h^\varepsilon, u_3^\varepsilon)$ and the hydrostatic primitive velocity
$(\mathbf{u}_h, u_3)$, together with the baroclinic vertical-difference bounds on
$U_3^\varepsilon = u_3^\varepsilon - u_3 = -\int_{-h}^z \nabla_h \cdot (\mathbf{u}_h^\varepsilon -
\mathbf{u}_h)\,d\xi$. -/
structure SatisfiesPeriodicVelocityDiffBound (L₁ L₂ h ε κ : ℝ)
    (uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  pos_L₁ : 0 < L₁
  pos_L₂ : 0 < L₂
  pos_h : 0 < h
  kappa_nonneg : 0 ≤ κ
  integrable_horizGrad_h2 : ∀ T, 0 ≤ T → IntegrableOn
    (fun t ↦ horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) (Icc 0 T)
  integrable_scaledVelGrad_h2 : ∀ T, 0 ≤ T → IntegrableOn
    (fun t ↦ scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA t - uhPE t) (u3A t - u3PE t))
    (Icc 0 T)
  energy_diff_le : ∀ T, 0 ≤ T →
    scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA T - uhPE T) (u3A T - u3PE T) +
      (∫ t in Icc 0 T, scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
        (uhA t - uhPE t) (u3A t - u3PE t)) ≤ κ * ε ^ 2
  vertVel_h1_le : ∀ t, 0 ≤ t →
    domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A t - u3PE t) ≤
      (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA t - uhPE t)
  integrable_vertVel_h2 : ∀ T, 0 ≤ T → IntegrableOn
    (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t)) (Icc 0 T)
  vertVel_h2_le : ∀ t, 0 ≤ t →
    domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t) ≤
      (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)

end AnisotropicResidualsAndSolutions

/-! ### 2. $O(\varepsilon^2)$ strong velocity convergence rates and filter limits -/

section StrongVelocityConvergenceRates

private lemma tendsto_nhdsWithin_zero_of_le_mul_sq (C : ℝ) {f : ℝ → ℝ}
    (hf_nn : ∀ ε > 0, 0 ≤ f ε) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hf_le : ∀ ε, 0 < ε → ε < ε₀ → f ε ≤ C * ε ^ 2) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ C * ε ^ 2) := continuous_const.mul (continuous_pow 2)
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hf_nn ε hε
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hf_le ε hε.1 hε.2

private lemma scaledVelHkNormSq_diff_le {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {t : ℝ} (ht : 0 ≤ t) :
    scaledVelHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA t - uhPE t) (u3A t - u3PE t) ≤ κ * ε ^ 2 := by
  have hmain := hdiff.energy_diff_le t ht
  have hint_nn : 0 ≤ ∫ s in Icc 0 t,
      scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε (uhA s - uhPE s) (u3A s - u3PE s) :=
    integral_nonneg fun _ ↦ scaledVelGradHkNormSq_nonneg _ _ _ _ _
  linarith

private lemma integral_scaledVelGradHkNormSq_diff_le {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Icc 0 T, scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
      (uhA t - uhPE t) (u3A t - u3PE t)) ≤ κ * ε ^ 2 := by
  have hmain := hdiff.energy_diff_le T hT
  have hval_nn := scaledVelHkNormSq_nonneg (periodicBox L₁ L₂ h) 2 ε
    (u3A T - u3PE T) (uhA T - uhPE T)
  linarith

/-- Horizontal $L^\infty([0, \infty); H^2(\Omega)^2)$ convergence rate
$\|\mathbf{u}_h^\varepsilon(t) - \mathbf{u}_h(t)\|_{H^2(\Omega)}^2 \le \kappa \varepsilon^2$. -/
theorem strong_conv_horizVel_linfty_h2_rate {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {t : ℝ} (ht : 0 ≤ t) :
    horizHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t) ≤ κ * ε ^ 2 := by
  have hscaled := scaledVelHkNormSq_diff_le hdiff ht
  rw [scaledVelHkNormSq_def] at hscaled
  linarith [domainHkNormSq_nonneg (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t))]

/-- Scaled vertical $L^\infty([0, \infty); H^2(\Omega))$ convergence rate
$\|\varepsilon u_3^\varepsilon(t)\|_{H^2(\Omega)}^2 \le (2\kappa +
2\|u_3(t)\|_{H^2(\Omega)}^2)\varepsilon^2$, requiring only $H^2(\Omega)$ membership of
$u_3(t)$ and $u_3^\varepsilon(t)$. -/
theorem strong_conv_scaledVertVel_linfty_h2_rate {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {t : ℝ} (ht : 0 ≤ t)
    (hu3PE : MemDomainHk (periodicBox L₁ L₂ h) 2 (u3PE t))
    (hu3A : MemDomainHk (periodicBox L₁ L₂ h) 2 (u3A t)) :
    domainHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t) ≤
      (2 * κ + 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) * ε ^ 2 := by
  have hscaled := scaledVelHkNormSq_diff_le hdiff ht
  rw [scaledVelHkNormSq_def] at hscaled
  have huh_nn := horizHkNormSq_nonneg (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)
  have hsplit : ε • u3A t = ε • (u3A t - u3PE t) + ε • u3PE t := by
    ext x; simp [Pi.smul_apply, smul_sub]
  rw [hsplit]
  calc domainHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t) + ε • u3PE t)
    _ ≤ 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t)) +
          2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3PE t) :=
        domainHkNormSq_add_le ((hu3A.sub hu3PE).smul ε) (hu3PE.smul ε)
    _ = 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t)) +
          2 * (ε ^ 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) := by
        rw [domainHkNormSq_smul ε (u := u3PE t)]
    _ ≤ (2 * κ + 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) * ε ^ 2 := by linarith

/-- Horizontal gradient $L^2(0, T; H^2(\Omega)^6)$ convergence rate
$\int_0^T \|\nabla(\mathbf{u}_h^\varepsilon(t) - \mathbf{u}_h(t))\|_{H^2(\Omega)}^2\,dt \le
\kappa \varepsilon^2$. -/
theorem strong_conv_horizGrad_l2_h2_rate {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Icc 0 T, horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) ≤ κ * ε ^ 2 := by
  refine (setIntegral_mono_on (hdiff.integrable_horizGrad_h2 T hT)
    (hdiff.integrable_scaledVelGrad_h2 T hT) measurableSet_Icc
    fun t _ ↦ ?_).trans (integral_scaledVelGradHkNormSq_diff_le hdiff hT)
  rw [scaledVelGradHkNormSq_def]
  exact le_add_of_nonneg_right (scalarGradHkNormSq_nonneg _ _ _)

/-- Vertical velocity $L^2(0, T; H^2(\Omega))$ convergence rate
$\int_0^T \|u_3^\varepsilon(t) - u_3(t)\|_{H^2(\Omega)}^2\,dt \le (4h^2 + 1)\kappa \varepsilon^2$.
-/
theorem strong_conv_vertVel_l2_h2_rate {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A t - u3PE t)) ≤
      (4 * h ^ 2 + 1) * κ * ε ^ 2 := by
  have h1 := strong_conv_horizGrad_l2_h2_rate hdiff hT
  have hm := setIntegral_mono_on (hdiff.integrable_vertVel_h2 T hT)
    ((hdiff.integrable_horizGrad_h2 T hT).const_mul (4 * h ^ 2 + 1)) measurableSet_Icc fun t ht ↦
    hdiff.vertVel_h2_le t ht.1
  rw [integral_const_mul] at hm
  exact hm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity))

/-- Scaled vertical gradient $L^2(0, T; H^2(\Omega)^3)$ convergence rate
$\int_0^T \|\nabla(\varepsilon u_3^\varepsilon(t))\|_{H^2(\Omega)}^2\,dt \le
(2\kappa + 2\int_0^T \|\nabla u_3(t)\|_{H^2(\Omega)}^2\,dt)\varepsilon^2$, requiring only
almost-everywhere $H^3(\Omega)$ regularity and $L^2(0, T; H^2(\Omega)^3)$ gradient integrability
of $u_3$ and $\varepsilon u_3^\varepsilon$. -/
theorem strong_conv_scaledVertGrad_l2_h2_rate {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {T : ℝ} (hT : 0 ≤ T)
    (hu3PE_int : IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) (Icc 0 T))
    (hu3A_int : IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t)) (Icc 0 T))
    (hu3PE_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemDomainHk (periodicBox L₁ L₂ h) 3 (u3PE t))
    (hu3A_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemDomainHk (periodicBox L₁ L₂ h) 3 (u3A t)) :
    (∫ t in Icc 0 T, scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t)) ≤
      (2 * κ + 2 * ∫ t in Icc 0 T, scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) *
        ε ^ 2 := by
  have hint_scaled_le := integral_scaledVelGradHkNormSq_diff_le hdiff hT
  have h_grad_uh_int := hdiff.integrable_horizGrad_h2 T hT
  have hscaled_int := hdiff.integrable_scaledVelGrad_h2 T hT
  have h_epsU3_int : IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t))) (Icc 0 T) := by
    have heq : (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t))) =
        fun t ↦ scaledVelGradHkNormSq (periodicBox L₁ L₂ h) 2 ε
          (uhA t - uhPE t) (u3A t - u3PE t) -
          horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t) := by
      ext t; rw [scaledVelGradHkNormSq_def]; ring
    rw [heq]; exact hscaled_int.sub h_grad_uh_int
  have h_epsU3_le : (∫ t in Icc 0 T,
      scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t))) ≤ κ * ε ^ 2 := by
    refine (setIntegral_mono_on h_epsU3_int hscaled_int measurableSet_Icc fun t _ ↦ ?_).trans
      hint_scaled_le
    rw [scaledVelGradHkNormSq_def]
    exact le_add_of_nonneg_left (horizGradHkNormSq_nonneg _ _ _)
  have hpw : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t) ≤
        2 * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t)) +
          (2 * ε ^ 2) * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t) := by
    filter_upwards [hu3A_ae, hu3PE_ae] with t hAu3_3 hVu3_3
    have hU3_3 : MemDomainHk (periodicBox L₁ L₂ h) 3 (u3A t - u3PE t) := hAu3_3.sub hVu3_3
    have hcoord : ∀ j : Fin 3,
        domainHkNormSq (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • u3A t)) ≤
          2 * domainHkNormSq (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • (u3A t - u3PE t))) +
          (2 * ε ^ 2) * domainHkNormSq (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) j (u3PE t)) := fun j ↦ by
      have hsplit : ε • u3A t = ε • (u3A t - u3PE t) + ε • u3PE t := by
        ext x; simp [Pi.smul_apply, smul_sub]
      have hae1 := weakPartialDeriv_add_ae j ((hU3_3.mono (by omega)).smul ε)
        ((hVu3_3.mono (by omega)).smul ε)
      have hae2 := weakPartialDeriv_smul_ae j ε (hVu3_3.mono (by omega))
      rw [hsplit, domainHkNormSq_congr_ae hae1]
      have hm1 : MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • (u3A t - u3PE t))) :=
        (hU3_3.smul ε).weakPartialDeriv_mem j
      have hm2 : MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • u3PE t)) :=
        (hVu3_3.smul ε).weakPartialDeriv_mem j
      calc domainHkNormSq (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • (u3A t - u3PE t)) +
              weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • u3PE t))
        _ ≤ 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • (u3A t - u3PE t))) +
            2 * domainHkNormSq (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • u3PE t)) :=
            domainHkNormSq_add_le hm1 hm2
        _ = 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) j (ε • (u3A t - u3PE t))) +
            (2 * ε ^ 2) * domainHkNormSq (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) j (u3PE t)) := by
            rw [domainHkNormSq_congr_ae hae2, domainHkNormSq_smul ε]; ring
    simp only [scalarGradHkNormSq_apply]
    linarith [hcoord 0, hcoord 1, hcoord 2]
  have hm : (∫ t in Icc 0 T, scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A t)) ≤
      ∫ t in Icc 0 T, (2 * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • (u3A t - u3PE t)) +
        (2 * ε ^ 2) * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) :=
    integral_mono_ae hu3A_int
      ((h_epsU3_int.const_mul 2).add (hu3PE_int.const_mul (2 * ε ^ 2))) hpw
  rw [integral_add (h_epsU3_int.const_mul 2) (hu3PE_int.const_mul (2 * ε ^ 2)),
    integral_const_mul, integral_const_mul] at hm
  nlinarith [hm, h_epsU3_le]

/-- Strong $O(\varepsilon^2)$ convergence rate for $u_3^\varepsilon \to u_3$ in
$L^\infty([0, \infty); H^1(\Omega))$: for every $t \ge 0$, $\|u_3^\varepsilon(t) -
u_3(t)\|_{H^1(\Omega)}^2 \le 3(4h^2 + 1) \kappa \varepsilon^2$, requiring only $H^2(\Omega)^2$
regularity of $\mathbf{u}_h^\varepsilon(t) - \mathbf{u}_h(t)$. -/
theorem strong_conv_vertVel_linfty_h1_rate {L₁ L₂ h ε κ : ℝ}
    {uhPE uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A)
    {t : ℝ} (ht : 0 ≤ t)
    (hUh : MemHorizHk (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t)) :
    domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A t - u3PE t) ≤
      3 * (4 * h ^ 2 + 1) * κ * ε ^ 2 := by
  have huh_le := strong_conv_horizVel_linfty_h2_rate hdiff ht
  have hgrad_le : horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA t - uhPE t) ≤
      3 * horizHkNormSq (periodicBox L₁ L₂ h) 2 (uhA t - uhPE t) := by
    simp only [horizGradHkNormSq_apply, scalarGradHkNormSq_apply, horizHkNormSq_apply]
    linarith [domainHkNormSq_weakPartialDeriv_le (k := 1) 0 (hUh 0),
      domainHkNormSq_weakPartialDeriv_le (k := 1) 1 (hUh 0),
      domainHkNormSq_weakPartialDeriv_le (k := 1) 2 (hUh 0),
      domainHkNormSq_weakPartialDeriv_le (k := 1) 0 (hUh 1),
      domainHkNormSq_weakPartialDeriv_le (k := 1) 1 (hUh 1),
      domainHkNormSq_weakPartialDeriv_le (k := 1) 2 (hUh 1)]
  calc domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A t - u3PE t)
    _ ≤ (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 (uhA t - uhPE t) :=
        hdiff.vertVel_h1_le t ht
    _ ≤ (4 * h ^ 2 + 1) * (3 * (κ * ε ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 3 * (4 * h ^ 2 + 1) * κ * ε ^ 2 := by ring

/-- Filter limit $\mathbf{u}_h^\varepsilon(t) \to \mathbf{u}_h(t)$ in $H^2(\Omega)^2$ as
$\varepsilon \to 0^+$ at $t \ge 0$. -/
theorem tendsto_strong_conv_horizVel_linfty_h2 {L₁ L₂ h ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    {uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ ε, 0 < ε → ε < ε₀ →
      SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE (uhA ε) (u3A ε))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (uhA ε t - uhPE t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_zero_of_le_mul_sq κ (fun _ _ ↦ horizHkNormSq_nonneg _ _ _) hε₀
    fun ε h1 h2 ↦ strong_conv_horizVel_linfty_h2_rate (hdiff ε h1 h2) ht

/-- Filter limit $\varepsilon u_3^\varepsilon(t) \to 0$ in $H^2(\Omega)$ as $\varepsilon \to 0^+$
at $t \ge 0$. -/
theorem tendsto_strong_conv_scaledVertVel_linfty_h2 {L₁ L₂ h ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    {uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ ε, 0 < ε → ε < ε₀ →
      SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE (uhA ε) (u3A ε))
    {t : ℝ} (ht : 0 ≤ t)
    (hu3PE : MemDomainHk (periodicBox L₁ L₂ h) 2 (u3PE t))
    (hu3A : ∀ ε, 0 < ε → ε < ε₀ → MemDomainHk (periodicBox L₁ L₂ h) 2 (u3A ε t)) :
    Tendsto (fun ε ↦ domainHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A ε t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_zero_of_le_mul_sq
    (2 * κ + 2 * domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t))
    (fun _ _ ↦ domainHkNormSq_nonneg _ _ _) hε₀
    fun ε h1 h2 ↦
      strong_conv_scaledVertVel_linfty_h2_rate (hdiff ε h1 h2) ht hu3PE (hu3A ε h1 h2)

/-- Filter limit $\nabla \mathbf{u}_h^\varepsilon \to \nabla \mathbf{u}_h$ in
$L^2(0, T; H^2(\Omega)^6)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_strong_conv_horizGrad_l2_h2 {L₁ L₂ h ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    {uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ ε, 0 < ε → ε < ε₀ →
      SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE (uhA ε) (u3A ε))
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun ε ↦ ∫ t in Icc 0 T, horizGradHkNormSq (periodicBox L₁ L₂ h) 2 (uhA ε t - uhPE t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_zero_of_le_mul_sq κ
    (fun _ _ ↦ integral_nonneg fun _ ↦ horizGradHkNormSq_nonneg _ _ _) hε₀
    fun ε h1 h2 ↦ strong_conv_horizGrad_l2_h2_rate (hdiff ε h1 h2) hT

/-- Filter limit $u_3^\varepsilon \to u_3$ in $L^2(0, T; H^2(\Omega))$ as $\varepsilon \to 0^+$. -/
theorem tendsto_strong_conv_vertVel_l2_h2 {L₁ L₂ h ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    {uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ ε, 0 < ε → ε < ε₀ →
      SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE (uhA ε) (u3A ε))
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun ε ↦ ∫ t in Icc 0 T, domainHkNormSq (periodicBox L₁ L₂ h) 2 (u3A ε t - u3PE t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_zero_of_le_mul_sq ((4 * h ^ 2 + 1) * κ)
    (fun _ _ ↦ integral_nonneg fun _ ↦ domainHkNormSq_nonneg _ _ _) hε₀
    fun ε h1 h2 ↦ strong_conv_vertVel_l2_h2_rate (hdiff ε h1 h2) hT

/-- Filter limit $\varepsilon \nabla u_3^\varepsilon \to 0$ in $L^2(0, T; H^2(\Omega)^3)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_strong_conv_scaledVertGrad_l2_h2 {L₁ L₂ h ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    {uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ ε, 0 < ε → ε < ε₀ →
      SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE (uhA ε) (u3A ε))
    {T : ℝ} (hT : 0 ≤ T)
    (hu3PE_int : IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t)) (Icc 0 T))
    (hu3A_int : ∀ ε, 0 < ε → ε < ε₀ → IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A ε t)) (Icc 0 T))
    (hu3PE_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemDomainHk (periodicBox L₁ L₂ h) 3 (u3PE t))
    (hu3A_ae : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), MemDomainHk (periodicBox L₁ L₂ h) 3 (u3A ε t)) :
    Tendsto (fun ε ↦ ∫ t in Icc 0 T, scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3A ε t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_zero_of_le_mul_sq
    (2 * κ + 2 * ∫ t in Icc 0 T, scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (u3PE t))
    (fun _ _ ↦ integral_nonneg fun _ ↦ scalarGradHkNormSq_nonneg _ _ _) hε₀
    fun ε h1 h2 ↦ strong_conv_scaledVertGrad_l2_h2_rate (hdiff ε h1 h2) hT hu3PE_int
      (hu3A_int ε h1 h2) hu3PE_ae (hu3A_ae ε h1 h2)

/-- Filter limit $u_3^\varepsilon \to u_3$ in $H^1(\Omega)$ as $\varepsilon \to 0^+$ at any
$t \ge 0$. -/
theorem tendsto_strong_conv_vertVel_linfty_h1 {L₁ L₂ h ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    {uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ ε, 0 < ε → ε < ε₀ →
      SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE (uhA ε) (u3A ε))
    {t : ℝ} (ht : 0 ≤ t)
    (hUh : ∀ ε, 0 < ε → ε < ε₀ →
      MemHorizHk (periodicBox L₁ L₂ h) 2 (uhA ε t - uhPE t)) :
    Tendsto (fun ε ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A ε t - u3PE t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_zero_of_le_mul_sq (3 * (4 * h ^ 2 + 1) * κ)
    (fun _ _ ↦ domainHkNormSq_nonneg _ _ _) hε₀
    fun ε h1 h2 ↦ strong_conv_vertVel_linfty_h1_rate (hdiff ε h1 h2) ht (hUh ε h1 h2)

end StrongVelocityConvergenceRates

/-! ### 3. Base-case witnesses and hypothesis-sharpness counterexamples -/

section PeriodicWitnesses

private def oddSinMode (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) x)
private def oddCosDerivMode (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.pi * Real.cos (Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) x)
private def evenCosMode (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cos (Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) x)
private def evenCosShearMode (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![evenCosMode x, 0]

private lemma contDiff_oddSinMode : ContDiff ℝ ∞ oddSinMode :=
  Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
private lemma contDiff_oddCosDerivMode : ContDiff ℝ ∞ oddCosDerivMode :=
  contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
private lemma contDiff_evenCosMode : ContDiff ℝ ∞ evenCosMode :=
  Real.contDiff_cos.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

private lemma hasFDerivAt_oddSinMode (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt oddSinMode
      (Real.cos (Real.pi * y 2) • (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) y := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 z)
      (Real.pi • proj2) y := by
    simpa using proj2.hasFDerivAt.const_mul Real.pi
  exact (Real.hasDerivAt_sin (Real.pi * proj2 y)).comp_hasFDerivAt y h1

private lemma hasFDerivAt_evenCosMode (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt evenCosMode
      ((-Real.sin (Real.pi * y 2)) • (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) y := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 z)
      (Real.pi • proj2) y := by
    simpa using proj2.hasFDerivAt.const_mul Real.pi
  exact (Real.hasDerivAt_cos (Real.pi * proj2 y)).comp_hasFDerivAt y h1

private lemma weakPartial_horiz_evenCosMode {j : Fin 3} (hj : j ≠ 2) :
    weakPartialDeriv (periodicBox 1 1 1) j evenCosMode
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 :=
  (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
    (isBounded_periodicBox 1 1 1) j contDiff_evenCosMode).trans
    (Filter.Eventually.of_forall fun y ↦ by simp [(hasFDerivAt_evenCosMode y).fderiv, hj])

private lemma weakSecondPartial_horiz_evenCosMode {j : Fin 3} (hj : j ≠ 2) :
    weakPartialDeriv (periodicBox 1 1 1) j
      (weakPartialDeriv (periodicBox 1 1 1) j evenCosMode)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
  rw [weakPartialDeriv_congr_ae j (weakPartial_horiz_evenCosMode hj)]
  exact weakPartialDeriv_zero_ae (periodicBox 1 1 1) j

private lemma weakSecondPartial_two_evenCosMode :
    weakPartialDeriv (periodicBox 1 1 1) 2
      (weakPartialDeriv (periodicBox 1 1 1) 2 evenCosMode)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] fun x ↦ -Real.pi ^ 2 * evenCosMode x := by
  have h1 : weakPartialDeriv (periodicBox 1 1 1) 2 evenCosMode
      =ᵐ[volume.restrict (periodicBox 1 1 1)] fun x ↦ -Real.pi * oddSinMode x :=
    (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
      (isBounded_periodicBox 1 1 1) 2 contDiff_evenCosMode).trans
      (Filter.Eventually.of_forall fun y ↦ by
        simp [(hasFDerivAt_evenCosMode y).fderiv, oddSinMode]; ring)
  rw [weakPartialDeriv_congr_ae 2 h1]
  refine (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
    (isBounded_periodicBox 1 1 1) 2 (contDiff_const.mul contDiff_oddSinMode)).trans
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [((hasFDerivAt_oddSinMode y).const_mul (-Real.pi)).fderiv]; simp [evenCosMode]; ring

private lemma weakSecondPartial_horiz_oddSinMode {j : Fin 3} (hj : j ≠ 2) :
    weakPartialDeriv (periodicBox 1 1 1) j
      (weakPartialDeriv (periodicBox 1 1 1) j oddSinMode)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
  have h1 : weakPartialDeriv (periodicBox 1 1 1) j oddSinMode
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 :=
    (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
      (isBounded_periodicBox 1 1 1) j contDiff_oddSinMode).trans
      (Filter.Eventually.of_forall fun y ↦ by simp [(hasFDerivAt_oddSinMode y).fderiv, hj])
  rw [weakPartialDeriv_congr_ae j h1]
  exact weakPartialDeriv_zero_ae (periodicBox 1 1 1) j

private lemma weakSecondPartial_two_oddSinMode :
    weakPartialDeriv (periodicBox 1 1 1) 2
      (weakPartialDeriv (periodicBox 1 1 1) 2 oddSinMode)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] fun x ↦ -Real.pi ^ 2 * oddSinMode x := by
  have h1 : weakPartialDeriv (periodicBox 1 1 1) 2 oddSinMode
      =ᵐ[volume.restrict (periodicBox 1 1 1)] oddCosDerivMode :=
    (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
      (isBounded_periodicBox 1 1 1) 2 contDiff_oddSinMode).trans
      (Filter.Eventually.of_forall fun y ↦ by
        simp [(hasFDerivAt_oddSinMode y).fderiv, oddCosDerivMode, mul_comm])
  rw [weakPartialDeriv_congr_ae 2 h1]
  refine (weakPartialDeriv_eq_fderiv_ae_of_contDiff (isOpen_periodicBox 1 1 1)
    (isBounded_periodicBox 1 1 1) 2 contDiff_oddCosDerivMode).trans
    (Filter.Eventually.of_forall fun y ↦ ?_)
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * proj2 z)
      (Real.pi • proj2) y := by simpa using proj2.hasFDerivAt.const_mul Real.pi
  have hd := ((Real.hasDerivAt_cos (Real.pi * proj2 y)).comp_hasFDerivAt y hlin).const_mul Real.pi
  dsimp only
  rw [show oddCosDerivMode = fun z ↦ Real.pi * (Real.cos ∘ fun w ↦ Real.pi * proj2 w) z from rfl,
    hd.fderiv]
  simp [proj2, oddSinMode]; ring

private lemma weakAnisotropicLaplacian_smul_evenCosMode (ν₁ ν₂ ν₃ c : ℝ) :
    weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox 1 1 1) (c • evenCosMode)
      =ᵐ[volume.restrict (periodicBox 1 1 1)]
        fun x ↦ -(ν₃ * Real.pi ^ 2) * (c * evenCosMode x) := by
  have hmem2 : MemDomainHk (periodicBox 1 1 1) 2 evenCosMode :=
    (memPeriodicDomainHk_of_contDiff 1 1 1 2 contDiff_evenCosMode).1
  have hmem1 : MemDomainHk (periodicBox 1 1 1) 1 evenCosMode := hmem2.mono (by omega)
  have hhoriz : ∀ {j : Fin 3}, j ≠ 2 →
      weakPartialDeriv (periodicBox 1 1 1) j
        (weakPartialDeriv (periodicBox 1 1 1) j (c • evenCosMode))
        =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := fun {j} hj ↦ by
    rw [weakPartialDeriv_congr_ae j (weakPartialDeriv_smul_ae j c hmem1)]
    refine (weakPartialDeriv_smul_ae j c (hmem2.weakPartialDeriv_mem j)).trans ?_
    filter_upwards [weakSecondPartial_horiz_evenCosMode hj] with x hx
    simp [Pi.smul_apply, hx]
  have h2 : weakPartialDeriv (periodicBox 1 1 1) 2
      (weakPartialDeriv (periodicBox 1 1 1) 2 (c • evenCosMode))
      =ᵐ[volume.restrict (periodicBox 1 1 1)] fun x ↦ -Real.pi ^ 2 * (c * evenCosMode x) := by
    rw [weakPartialDeriv_congr_ae 2 (weakPartialDeriv_smul_ae 2 c hmem1)]
    refine (weakPartialDeriv_smul_ae 2 c (hmem2.weakPartialDeriv_mem 2)).trans ?_
    filter_upwards [weakSecondPartial_two_evenCosMode] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]; ring
  filter_upwards [hhoriz (j := 0) (by decide), hhoriz (j := 1) (by decide), h2] with x hx0 hx1 hx2
  rw [weakAnisotropicLaplacian_apply, hx0, hx1, hx2]; simp only [Pi.zero_apply]; ring

/-- Non-vacuity witness for `IsPeriodicAnisotropicStrongSolution`: on `periodicBox 1 1 1`, the
decaying rotating shear wave
$\mathbf{u}_h(t, x) = e^{-\nu_3 \pi^2 t} (\cos(\gamma t), -\sin(\gamma t)) \cos(\pi x_2)$
with $u_3 = 0$ and $p = 0$ is a non-zero global periodic strong solution of the
$\varepsilon$-anisotropic Navier–Stokes system under purely vertical Coriolis rotation
($\alpha = \beta = 0$) for all $\nu_1, \nu_2, \nu_3 > 0$ and $\gamma, \varepsilon \in \mathbb{R}$.
-/
theorem exists_isPeriodicAnisotropicStrongSolution_nonzero
    {ν₁ ν₂ ν₃ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (γ ε : ℝ) :
    ∃ (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 dtU3 p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      uh 0 0 ≠ 0 ∧
      IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ 1 1 1 ε
        uh₀ 0 uh dtUh u3 dtU3 p := by
  let μ : ℝ := ν₃ * Real.pi ^ 2
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-μ * t) * Real.cos (γ * t)
  let f₂ : ℝ → ℝ := fun t ↦ -(Real.exp (-μ * t) * Real.sin (γ * t))
  let f₁' : ℝ → ℝ := fun t ↦ -μ * f₁ t + γ * f₂ t
  let f₂' : ℝ → ℝ := fun t ↦ -μ * f₂ t - γ * f₁ t
  let uh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ WithLp.toLp 2 ![f₁ t * evenCosMode x, f₂ t * evenCosMode x]
  let dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ WithLp.toLp 2 ![f₁' t * evenCosMode x, f₂' t * evenCosMode x]
  have hne : uh 0 0 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [uh, f₁, evenCosMode] at hv
  have hcos_per : IsBoxPeriodic 1 1 1 evenCosMode := by
    simpa [evenCosMode, slabVert_apply] using
      isBoxPeriodic_cos_vert (L₁ := 1) (L₂ := 1) (h := 1) one_ne_zero
  have hcos_even : IsEvenInZ evenCosMode := by simp [evenCosMode]
  have hcos_mem1 : MemDomainHk (periodicBox 1 1 1) 1 evenCosMode :=
    (memPeriodicDomainHk_of_contDiff 1 1 1 1 contDiff_evenCosMode).1
  have hcos_lp2 : MemLp evenCosMode 2 (volume.restrict (periodicBox 1 1 1)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox 1 1 1)).mp (hcos_mem1.mono (Nat.zero_le 1))
  have hf₁_deriv : ∀ s : ℝ, HasDerivAt f₁ (f₁' s) s := fun s ↦ by
    have ha : HasDerivAt (fun τ : ℝ ↦ -μ * τ) (-μ) s := by
      simpa using (hasDerivAt_id s).const_mul (-μ)
    have hb : HasDerivAt (fun τ : ℝ ↦ γ * τ) γ s := by
      simpa using (hasDerivAt_id s).const_mul γ
    exact (((Real.hasDerivAt_exp (-μ * s)).comp s ha).mul
      ((Real.hasDerivAt_cos (γ * s)).comp s hb)).congr_deriv
        (by simp only [f₁', f₁, f₂, Function.comp_apply]; ring)
  have hf₂_deriv : ∀ s : ℝ, HasDerivAt f₂ (f₂' s) s := fun s ↦ by
    have ha : HasDerivAt (fun τ : ℝ ↦ -μ * τ) (-μ) s := by
      simpa using (hasDerivAt_id s).const_mul (-μ)
    have hb : HasDerivAt (fun τ : ℝ ↦ γ * τ) γ s := by
      simpa using (hasDerivAt_id s).const_mul γ
    exact ((((Real.hasDerivAt_exp (-μ * s)).comp s ha).mul
      ((Real.hasDerivAt_sin (γ * s)).comp s hb)).neg).congr_deriv
        (by simp only [f₂', f₁, f₂, Function.comp_apply]; ring)
  have hf₁_cont : Continuous f₁ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf₂_cont : Continuous f₂ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hwt_uh : HasHorizWeakTimeDerivGlobal (periodicBox 1 1 1) uh dtUh := by
    intro t ht φ hφ
    have hint0 := hcos_lp2.integrable_mul (hφ 0)
    have hint1 := hcos_lp2.integrable_mul (hφ 1)
    let I₀ : ℝ := ∫ x in periodicBox 1 1 1, evenCosMode x * φ x 0
    let I₁ : ℝ := ∫ x in periodicBox 1 1 1, evenCosMode x * φ x 1
    have hinner_dt : ∀ s : ℝ, (∫ x in periodicBox 1 1 1, ⟪dtUh s x, φ x⟫) =
        f₁' s * I₀ + f₂' s * I₁ := fun s ↦ by
      have hpw : (fun x ↦ ⟪dtUh s x, φ x⟫) =
          fun x ↦ f₁' s * (evenCosMode x * φ x 0) + f₂' s * (evenCosMode x * φ x 1) := by
        ext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, dtUh]
        ring
      have h0 : IntegrableOn (fun x ↦ f₁' s * (evenCosMode x * φ x 0)) (periodicBox 1 1 1) :=
        hint0.const_mul (f₁' s)
      have h1 : IntegrableOn (fun x ↦ f₂' s * (evenCosMode x * φ x 1)) (periodicBox 1 1 1) :=
        hint1.const_mul (f₂' s)
      rw [hpw, integral_add h0 h1, integral_const_mul (f₁' s), integral_const_mul (f₂' s)]
    have hinner_diff : (∫ x in periodicBox 1 1 1, ⟪uh t x - uh 0 x, φ x⟫) =
        (f₁ t - f₁ 0) * I₀ + (f₂ t - f₂ 0) * I₁ := by
      have hpw : (fun x ↦ ⟪uh t x - uh 0 x, φ x⟫) = fun x ↦
          (f₁ t - f₁ 0) * (evenCosMode x * φ x 0) + (f₂ t - f₂ 0) * (evenCosMode x * φ x 1) := by
        ext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, uh]
        ring
      have h0 : IntegrableOn (fun x ↦ (f₁ t - f₁ 0) * (evenCosMode x * φ x 0))
          (periodicBox 1 1 1) := hint0.const_mul _
      have h1 : IntegrableOn (fun x ↦ (f₂ t - f₂ 0) * (evenCosMode x * φ x 1))
          (periodicBox 1 1 1) := hint1.const_mul _
      rw [hpw, integral_add h0 h1, integral_const_mul (f₁ t - f₁ 0),
        integral_const_mul (f₂ t - f₂ 0)]
    have hcont_sum : Continuous (fun s ↦ f₁' s * I₀ + f₂' s * I₁) :=
      (((continuous_const.mul hf₁_cont).add (continuous_const.mul hf₂_cont)).mul
        continuous_const).add
      (((continuous_const.mul hf₂_cont).sub (continuous_const.mul hf₁_cont)).mul
        continuous_const)
    refine ⟨by simp_rw [hinner_dt]; exact hcont_sum.continuousOn.integrableOn_Icc, ?_⟩
    simp_rw [hinner_dt, hinner_diff]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ ((hf₁_deriv s).mul_const I₀).add ((hf₂_deriv s).mul_const I₁))
        (hcont_sum.intervalIntegrable 0 t)]
    simp only [Pi.add_apply]; ring
  have hsmul_d : ∀ (j : Fin 3), j ≠ 2 → ∀ (c : ℝ),
      weakPartialDeriv (periodicBox 1 1 1) j (c • evenCosMode)
        =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := fun j hj c ↦
    (weakPartialDeriv_smul_ae j c hcos_mem1).trans
      ((weakPartial_horiz_evenCosMode hj).mono fun _ hx ↦ by simp [Pi.smul_apply, hx])
  have hconv : ∀ (t c : ℝ), weakConvect3D (periodicBox 1 1 1) (uh t) 0 (c • evenCosMode)
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := fun t c ↦ by
    filter_upwards [hsmul_d 0 (by decide) c, hsmul_d 1 (by decide) c] with x hx0 hx1
    rw [weakConvect3D_apply, hx0, hx1]; simp
  refine ⟨uh 0, uh, dtUh, 0, 0, 0, hne,
    { pos_L₁ := zero_lt_one, pos_L₂ := zero_lt_one, pos_h := zero_lt_one,
      pos_ν₁ := hν₁, pos_ν₂ := hν₂, pos_ν₃ := hν₃, init_uh := rfl, init_u3 := rfl,
      periodic_uh := fun t _ ↦
        ⟨fun x ↦ by ext i; fin_cases i <;> simp [uh, hcos_per.1 x],
         fun x ↦ by ext i; fin_cases i <;> simp [uh, hcos_per.2.1 x],
         fun x ↦ by
           have h2 : evenCosMode (x + EuclideanSpace.single 2 2) = evenCosMode x := by
             simpa using hcos_per.2.2 x
           ext i; fin_cases i <;> simp [uh, h2]⟩,
      even_uh := fun t _ x ↦ by ext i; fin_cases i <;> simp [uh, hcos_even x],
      periodic_u3 := fun _ _ ↦ isBoxPeriodic_const 1 1 1 0, odd_u3 := fun _ _ ↦ isOddInZ_zero,
      periodic_p := fun _ _ ↦ isBoxPeriodic_const 1 1 1 0, even_p := fun _ _ ↦ isEvenInZ_zero,
      mem_uh_h3 := fun _ _ ↦ memPeriodicHorizHk_of_contDiff 1 1 1 3 fun i ↦ by
        fin_cases i <;> exact contDiff_const.mul contDiff_evenCosMode,
      mem_u3_h2 := fun _ _ ↦ memPeriodicDomainHk_zero_fun 1 1 1 2,
      mem_u3_h3_ae := ae_of_all _ fun _ ↦ memPeriodicDomainHk_zero_fun 1 1 1 3,
      integrable_grad_eps_u3 := fun _ _ ↦ by
        simp only [Pi.zero_apply, smul_zero, scalarGradHkNormSq_zero]
        exact continuous_const.continuousOn.integrableOn_Icc,
      mem_p_h1_ae := ae_of_all _ fun _ ↦ memPeriodicDomainHk_zero_fun 1 1 1 1,
      mem_dtUh_h1_ae := ae_of_all _ fun _ ↦ memPeriodicHorizHk_of_contDiff 1 1 1 1 fun i ↦ by
        fin_cases i <;> exact contDiff_const.mul contDiff_evenCosMode,
      mem_dtU3_h1_ae := ae_of_all _ fun _ ↦ memPeriodicDomainHk_zero_fun 1 1 1 1,
      weakTimeDeriv_uh := hwt_uh, weakTimeDeriv_u3 := hasScalarWeakTimeDerivGlobal_const _ 0,
      baroclinic_u3 := fun t _ ↦ by
        have hdiv : weakHorizDiv (periodicBox 1 1 1) (uh t)
            =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 := by
          filter_upwards [hsmul_d 0 (by decide) (f₁ t),
            hsmul_d 1 (by decide) (f₂ t)] with x hx0 hx1
          rw [weakHorizDiv_apply]
          change weakPartialDeriv (periodicBox 1 1 1) 0 (f₁ t • evenCosMode) x +
            weakPartialDeriv (periodicBox 1 1 1) 1 (f₂ t • evenCosMode) x = 0
          rw [hx0, hx1]; simp
        exact (weakBaroclinicVertVel_ae_eq_zero_of_weakHorizDiv_ae_eq_zero hdiv).symm,
      horizMomentum1_ae := ae_of_all _ fun t ↦ by
        filter_upwards [hconv t (f₁ t), weakAnisotropicLaplacian_smul_evenCosMode ν₁ ν₂ ν₃ (f₁ t),
          weakPartialDeriv_zero_ae (periodicBox 1 1 1) 0] with x hc hl hp
        rw [anisotropicHorizMomentumResidual1_apply]
        change dtUh t x 0 + weakConvect3D (periodicBox 1 1 1) (uh t) 0 (f₁ t • evenCosMode) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox 1 1 1) (f₁ t • evenCosMode) x -
          γ * uh t x 1 + ε * 0 * 0 + weakPartialDeriv (periodicBox 1 1 1) 0 0 x = 0
        rw [hc, hl, hp]
        simp only [Pi.zero_apply, dtUh, uh, Matrix.cons_val_zero, Matrix.cons_val_one, f₁']; ring,
      horizMomentum2_ae := ae_of_all _ fun t ↦ by
        filter_upwards [hconv t (f₂ t), weakAnisotropicLaplacian_smul_evenCosMode ν₁ ν₂ ν₃ (f₂ t),
          weakPartialDeriv_zero_ae (periodicBox 1 1 1) 1] with x hc hl hp
        rw [anisotropicHorizMomentumResidual2_apply]
        change dtUh t x 1 + weakConvect3D (periodicBox 1 1 1) (uh t) 0 (f₂ t • evenCosMode) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox 1 1 1) (f₂ t • evenCosMode) x +
          γ * uh t x 0 - 0 * ε * 0 + weakPartialDeriv (periodicBox 1 1 1) 1 0 x = 0
        rw [hc, hl, hp]
        simp only [Pi.zero_apply, dtUh, uh, Matrix.cons_val_zero, Matrix.cons_val_one, f₂']; ring,
      vertMomentum_ae := ae_of_all _ fun t ↦ by
        filter_upwards [weakConvect3D_zero_right_ae (periodicBox 1 1 1) (uh t) 0,
          weakAnisotropicLaplacian_zero_ae ν₁ ν₂ ν₃ (periodicBox 1 1 1),
          weakPartialDeriv_zero_ae (periodicBox 1 1 1) 2] with x hc hl hp
        rw [anisotropicVertMomentumResidual_apply]
        change ε ^ 2 * ((0 : ℝ) + weakConvect3D (periodicBox 1 1 1) (uh t) 0 0 x -
            weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox 1 1 1) 0 x) +
          ε * 0 * uh t x 1 - ε * 0 * uh t x 0 + weakPartialDeriv (periodicBox 1 1 1) 2 0 x = 0
        rw [hc, hl, hp]; simp }⟩

/-- Parity sharpness witness for `IsPeriodicAnisotropicStrongSolution`: the constant vertical
velocity profile $u_3 \equiv 1$ violates vertical oddness `IsOddInZ`. -/
theorem not_isPeriodicAnisotropicStrongSolution_odd_const
    (ν₁ ν₂ ν₃ α β γ ε : ℝ) :
    ¬ IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ α β γ 1 1 1 ε
        0 (fun _ ↦ 1) 0 0 (fun _ _ ↦ 1) 0 0 :=
  fun h ↦ not_isOddInZ_const_of_ne_zero one_ne_zero (h.odd_u3 0 le_rfl)

/-- Non-vacuity witness for `IsPeriodicAnisotropicConcStrongSolution`: on `periodicBox 1 1 1`, the
stationary odd sinusoidal concentration $c(t, x) = \sin(\pi x_2)$ with vanishing velocity and
source $s(t, x) = K_3 \pi^2 \sin(\pi x_2)$ solves the shifted anisotropic advection-diffusion
equation for all $K_1, K_2, K_3 > 0$ and $\varepsilon \in \mathbb{R}$. -/
theorem exists_isPeriodicAnisotropicConcStrongSolution_nonzero
    {K₁ K₂ K₃ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (ε : ℝ) :
    ∃ (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (s c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      c 0 (slabJoin 0 (1 / 2)) ≠ 0 ∧
      IsPeriodicAnisotropicConcStrongSolution K₁ K₂ K₃ 1 1 1 ε c₀ s 0 0 c dtC := by
  let s : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ x ↦ K₃ * Real.pi ^ 2 * oddSinMode x
  have hne : oddSinMode (slabJoin 0 (1 / 2)) ≠ 0 := by
    dsimp [oddSinMode]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero
  have hper : IsBoxPeriodic 1 1 1 oddSinMode := by
    simpa [oddSinMode, slabVert_apply] using
      isBoxPeriodic_sin_vert (L₁ := 1) (L₂ := 1) (h := 1) one_ne_zero
  refine ⟨oddSinMode, s, fun _ ↦ oddSinMode, 0, hne,
    { pos_L₁ := zero_lt_one, pos_L₂ := zero_lt_one, pos_h := zero_lt_one,
      pos_K₁ := hK₁, pos_K₂ := hK₂, pos_K₃ := hK₃, init_c := rfl,
      periodic_c := fun _ _ ↦ hper, odd_c := fun _ _ ↦ by simp [oddSinMode],
      mem_c_h2 := fun _ _ ↦ memPeriodicDomainHk_of_contDiff 1 1 1 2 contDiff_oddSinMode,
      mem_c_h3_ae := ae_of_all _ fun _ ↦
        memPeriodicDomainHk_of_contDiff 1 1 1 3 contDiff_oddSinMode,
      integrable_c_h3 := fun _ _ ↦ continuous_const.continuousOn.integrableOn_Icc,
      mem_dtC_h1_ae := ae_of_all _ fun _ ↦ memPeriodicDomainHk_zero_fun 1 1 1 1,
      weakTimeDeriv_c := hasScalarWeakTimeDerivGlobal_const _ oddSinMode,
      conc_ae := ae_of_all _ fun _ ↦ by
        filter_upwards [weakConvect3D_zero_left_ae
            (Filter.EventuallyEq.rfl : (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
              =ᵐ[volume.restrict (periodicBox 1 1 1)] 0) oddSinMode,
          weakSecondPartial_horiz_oddSinMode (j := 0) (by decide),
          weakSecondPartial_horiz_oddSinMode (j := 1) (by decide),
          weakSecondPartial_two_oddSinMode] with x hconv hxx0 hxx1 hxx2
        rw [anisotropicShiftedConcResidual_apply]
        dsimp only [s, Pi.zero_apply]
        rw [hconv, hxx0, hxx1, hxx2]; simp only [Pi.zero_apply]; ring }⟩

/-- Parity sharpness witness for `IsPeriodicAnisotropicConcStrongSolution`: the constant
concentration profile $c \equiv 1$ violates vertical oddness `IsOddInZ`. -/
theorem not_isPeriodicAnisotropicConcStrongSolution_even_const
    (K₁ K₂ K₃ ε : ℝ) :
    ¬ IsPeriodicAnisotropicConcStrongSolution K₁ K₂ K₃ 1 1 1 ε
        (fun _ ↦ 1) 0 0 0 (fun _ _ ↦ 1) 0 :=
  fun h ↦ not_isOddInZ_const_of_ne_zero one_ne_zero (h.odd_c 0 le_rfl)

/-- Non-vacuity witness for `SatisfiesPeriodicVelocityDiffBound`: the exponentially decaying
shear perturbation $e^{-t}(\cos(\pi x_2), 0)$ against the zero primitive velocity trajectory
satisfies the global $H^2 / \nabla H^2$ velocity difference bound on `periodicBox 1 1 1` at
$\varepsilon = 1$ with non-zero velocity difference. -/
theorem exists_satisfiesPeriodicVelocityDiffBound_nonzero :
    ∃ (κ : ℝ)
      (uhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      uhA 0 0 ≠ uhPE 0 0 ∧
      SatisfiesPeriodicVelocityDiffBound 1 1 1 1 κ uhPE u3PE uhA u3A := by
  let uSh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := evenCosShearMode
  have hush_h1 : ∀ i : Fin 2, MemDomainHk (periodicBox 1 1 1) 1 (fun x ↦ uSh x i) := fun i ↦ by
    fin_cases i
    · exact (memPeriodicDomainHk_of_contDiff 1 1 1 1 contDiff_evenCosMode).1
    · exact memDomainHk_zero_fun (isOpen_periodicBox 1 1 1) 1
  let E₀ : ℝ := horizHkNormSq (periodicBox 1 1 1) 2 uSh
  let G₀ : ℝ := horizGradHkNormSq (periodicBox 1 1 1) 2 uSh
  have hE₀_nn : 0 ≤ E₀ := horizHkNormSq_nonneg _ _ _
  have hG₀_nn : 0 ≤ G₀ := horizGradHkNormSq_nonneg _ _ _
  let uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ Real.exp (-t) • uSh x
  have hne : uhA 0 0 ≠ (0 : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) 0 0 := by
    intro h0
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [uhA, uSh, evenCosShearMode, evenCosMode] at hv
  have hdiff_uh : ∀ t : ℝ, uhA t - 0 = Real.exp (-t) • uSh := fun t ↦ by
    ext x i; simp [uhA]
  have hnorm_eq : ∀ t : ℝ, horizHkNormSq (periodicBox 1 1 1) 2 (Real.exp (-t) • uSh) =
      Real.exp (-t) ^ 2 * E₀ := fun t ↦ by
    simp only [E₀, horizHkNormSq_apply]
    rw [show (fun x ↦ (Real.exp (-t) • uSh) x 0) = Real.exp (-t) • fun x ↦ uSh x 0 from rfl,
      show (fun x ↦ (Real.exp (-t) • uSh) x 1) = Real.exp (-t) • fun x ↦ uSh x 1 from rfl,
      domainHkNormSq_smul (Real.exp (-t)), domainHkNormSq_smul (Real.exp (-t))]; ring
  have hgrad_eq : ∀ t : ℝ, horizGradHkNormSq (periodicBox 1 1 1) 2 (Real.exp (-t) • uSh) =
      Real.exp (-t) ^ 2 * G₀ := fun t ↦ by
    have hcoord : ∀ (i : Fin 2) (j : Fin 3), domainHkNormSq (periodicBox 1 1 1) 2
          (weakPartialDeriv (periodicBox 1 1 1) j (fun x ↦ (Real.exp (-t) • uSh) x i)) =
          Real.exp (-t) ^ 2 * domainHkNormSq (periodicBox 1 1 1) 2
            (weakPartialDeriv (periodicBox 1 1 1) j (fun x ↦ uSh x i)) := fun i j ↦ by
      rw [show (fun x ↦ (Real.exp (-t) • uSh) x i) = Real.exp (-t) • fun x ↦ uSh x i from rfl,
        domainHkNormSq_congr_ae (weakPartialDeriv_smul_ae j (Real.exp (-t)) (hush_h1 i)),
        domainHkNormSq_smul (Real.exp (-t))]
    simp only [G₀, horizGradHkNormSq_apply, scalarGradHkNormSq_apply, hcoord]; ring
  have hscaled_grad_eq : ∀ t : ℝ, scaledVelGradHkNormSq (periodicBox 1 1 1) 2 1
      (Real.exp (-t) • uSh) 0 = Real.exp (-t) ^ 2 * G₀ := fun t ↦ by
    rw [scaledVelGradHkNormSq_def, smul_zero, scalarGradHkNormSq_zero, add_zero, hgrad_eq]
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-t) ^ 2 * G₀) :=
    ((Real.continuous_exp.comp continuous_neg).pow 2).mul continuous_const
  refine ⟨E₀ + G₀, 0, 0, uhA, 0, hne,
    { pos_L₁ := zero_lt_one, pos_L₂ := zero_lt_one, pos_h := zero_lt_one,
      kappa_nonneg := add_nonneg hE₀_nn hG₀_nn,
      integrable_horizGrad_h2 := fun _ _ ↦ by
        simp_rw [Pi.zero_apply, hdiff_uh, hgrad_eq]; exact hexp_cont.continuousOn.integrableOn_Icc,
      integrable_scaledVelGrad_h2 := fun _ _ ↦ by
        simp_rw [Pi.zero_apply, hdiff_uh, sub_zero, hscaled_grad_eq]
        exact hexp_cont.continuousOn.integrableOn_Icc,
      energy_diff_le := fun T hT ↦ by
        simp_rw [Pi.zero_apply, hdiff_uh, sub_zero, hscaled_grad_eq]
        rw [scaledVelHkNormSq_def, smul_zero, domainHkNormSq_zero_fun, add_zero, hnorm_eq,
          one_pow, mul_one, integral_mul_const]
        have hexp_sq_le : Real.exp (-T) ^ 2 ≤ 1 := by
          nlinarith [Real.exp_pos (-T), Real.exp_le_one_iff.mpr (by linarith : -T ≤ 0)]
        have h_antideriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * τ))
            (Real.exp (-s) ^ 2) s := fun s ↦ by
          have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) s := by
            simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
          have hd := ((Real.hasDerivAt_exp (-2 * s)).comp s hlin).const_mul (-(1 / 2 : ℝ))
          rwa [show -(1 / 2 : ℝ) * (Real.exp (-2 * s) * -2) = Real.exp (-s) ^ 2 by
            rw [sq, ← Real.exp_add]; ring_nf] at hd
        have hint_val : (∫ t in Icc 0 T, Real.exp (-t) ^ 2) = (1 - Real.exp (-2 * T)) / 2 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h_antideriv s)
              (((Real.continuous_exp.comp continuous_neg).pow 2).intervalIntegrable 0 T)]
          simp only [mul_zero, Real.exp_zero]; ring
        rw [hint_val]
        exact add_le_add (mul_le_of_le_one_left hE₀_nn hexp_sq_le)
          (mul_le_of_le_one_left hG₀_nn (by linarith [Real.exp_pos (-2 * T)])),
      vertVel_h1_le := fun _ _ ↦ by
        simpa [domainHkNormSq_zero_fun] using mul_nonneg (by positivity : 0 ≤ 4 * (1 : ℝ) ^ 2 + 1)
          (horizGradHkNormSq_nonneg (periodicBox 1 1 1) 1 (uhA _)),
      integrable_vertVel_h2 := fun _ _ ↦ by simp [domainHkNormSq_zero_fun],
      vertVel_h2_le := fun _ _ ↦ by
        simpa [domainHkNormSq_zero_fun] using mul_nonneg (by positivity : 0 ≤ 4 * (1 : ℝ) ^ 2 + 1)
          (horizGradHkNormSq_nonneg (periodicBox 1 1 1) 2 (uhA _)) }⟩

/-- Sharpness witness at $\varepsilon = 0$: the constant horizontal velocity perturbation
$\mathbf{u}_h \equiv (1, 0)$ violates `SatisfiesPeriodicVelocityDiffBound` on
`periodicBox 1 1 1`. -/
theorem not_satisfiesPeriodicVelocityDiffBound_eps_zero_nonzero :
    ¬ SatisfiesPeriodicVelocityDiffBound 1 1 1 0 1 0 0
        (fun _ _ ↦ WithLp.toLp 2 ![1, 0]) 0 := by
  intro h
  have hΩ := isOpen_periodicBox 1 1 1
  have h0 := h.energy_diff_le 0 le_rfl
  have h_le_zero : domainHkNormSq (periodicBox 1 1 1) 2 (fun _ ↦ (1 : ℝ)) ≤ 0 := by
    simp only [Pi.zero_apply, sub_zero, zero_pow two_ne_zero, mul_zero,
      scaledVelHkNormSq_apply, horizHkNormSq_apply] at h0
    have hcomp0 : (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0) = fun _ ↦ (1 : ℝ) := rfl
    rw [hcomp0] at h0
    have hint_nn : 0 ≤ ∫ _ in Icc (0 : ℝ) 0, scaledVelGradHkNormSq (periodicBox 1 1 1) 2 0
        (fun _ ↦ WithLp.toLp 2 ![1, 0]) 0 :=
      integral_nonneg fun _ ↦ scaledVelGradHkNormSq_nonneg _ _ _ _ _
    linarith [domainHkNormSq_nonneg (periodicBox 1 1 1) 2 (fun _ ↦ (WithLp.toLp 2 ![1, 0] :
        EuclideanSpace ℝ (Fin 2)) 1),
      domainHkNormSq_nonneg (periodicBox 1 1 1) 2 ((0 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3) → ℝ)),
      hint_nn]
  have hm2 : MemDomainHk (periodicBox 1 1 1) 2 (fun _ ↦ (1 : ℝ)) :=
    memDomainHk_of_contDiff_of_isBounded hΩ (isBounded_periodicBox 1 1 1) 2 contDiff_const
  have hm0 := (memDomainHk_zero_iff_memLp hΩ).mp (hm2.mono (Nat.zero_le 2))
  have h_zero_le : domainHkNormSq (periodicBox 1 1 1) 0 (fun _ ↦ (1 : ℝ)) ≤ 0 :=
    (domainHkNormSq_mono (Nat.zero_le 2) hm2).trans h_le_zero
  rw [domainHkNormSq_zero_eq_setIntegral_sq hΩ hm0] at h_zero_le
  simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h_zero_le
  have hpos := hΩ.measure_pos volume (nonempty_periodicBox zero_lt_one zero_lt_one zero_lt_one)
  linarith [ENNReal.toReal_pos hpos.ne' (volume_periodicBox_lt_top 1 1 1).ne]

/-- Exact almost-everywhere evaluation of the vertical momentum residual on the even horizontal
shear $(\cos(\pi x_2), 0)$ with $u_3 = \partial_t u_3 = p = 0$: it equals
$-\varepsilon \beta \cos(\pi x_2)$ a.e. on `periodicBox 1 1 1`, which is vertically even and
equals $-\varepsilon \beta$ on the midplane $x_2 = 0$. -/
theorem anisotropicVertMomentumResidual_cosShear_ae_eq (ν₁ ν₂ ν₃ α β ε : ℝ) :
    anisotropicVertMomentumResidual ν₁ ν₂ ν₃ α β ε (periodicBox 1 1 1)
      (fun x ↦ WithLp.toLp 2 ![Real.cos (Real.pi * slabVert x), 0]) 0 0 0
      =ᵐ[volume.restrict (periodicBox 1 1 1)]
        fun x ↦ -(ε * β) * Real.cos (Real.pi * slabVert x) := by
  let uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![Real.cos (Real.pi * slabVert x), 0]
  filter_upwards [weakConvect3D_zero_right_ae (periodicBox 1 1 1) uh 0,
    weakAnisotropicLaplacian_zero_ae ν₁ ν₂ ν₃ (periodicBox 1 1 1),
    weakPartialDeriv_zero_ae (periodicBox 1 1 1) 2] with x hc hl hp
  rw [anisotropicVertMomentumResidual_apply]
  change ε ^ 2 * ((0 : ℝ) + weakConvect3D (periodicBox 1 1 1) uh 0 0 x -
      weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox 1 1 1) 0 x) +
    ε * α * 0 - ε * β * Real.cos (Real.pi * slabVert x) +
    weakPartialDeriv (periodicBox 1 1 1) 2 0 x = -(ε * β) * Real.cos (Real.pi * slabVert x)
  rw [hc, hl, hp]; simp only [Pi.zero_apply]; ring

/-- Sharpness of $\alpha = \beta = 0$: for the even horizontal shear $(\cos(\pi x_2), 0)$ with
$u_3 = \partial_t u_3 = p = 0$, whenever $\varepsilon \ne 0$ and $\beta \ne 0$ the vertical
momentum residual equals $-\varepsilon \beta \cos(\pi x_2)$ a.e. on `periodicBox 1 1 1` (nonzero
at $x = 0$ and failing vertical oddness), so it cannot vanish almost everywhere on
`periodicBox 1 1 1`. -/
theorem anisotropicVertMomentumResidual_cosShear_ne_zero (ν₁ ν₂ ν₃ α β ε : ℝ)
    (hε : ε ≠ 0) (hβ : β ≠ 0) :
    ¬ (anisotropicVertMomentumResidual ν₁ ν₂ ν₃ α β ε (periodicBox 1 1 1)
        (fun x ↦ WithLp.toLp 2 ![Real.cos (Real.pi * slabVert x), 0]) 0 0 0
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0) := by
  intro h0
  have hae : (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(ε * β) * Real.cos (Real.pi * slabVert x))
      =ᵐ[volume.restrict (periodicBox 1 1 1)] 0 :=
    (anisotropicVertMomentumResidual_cosShear_ae_eq ν₁ ν₂ ν₃ α β ε).symm.trans h0
  have hsub : periodicBox 1 1 (1 / 4) ⊆ periodicBox 1 1 1 := fun x hx ↦ by
    simp only [mem_periodicBox] at hx ⊢
    exact ⟨hx.1, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hae_sub : (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(ε * β) * Real.cos (Real.pi * slabVert x))
      =ᵐ[volume.restrict (periodicBox 1 1 (1 / 4))] 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hae
  have hpos := (isOpen_periodicBox 1 1 (1 / 4)).measure_pos volume
    (nonempty_periodicBox zero_lt_one zero_lt_one (by norm_num))
  have : Filter.NeBot (ae (volume.restrict (periodicBox 1 1 (1 / 4)))) :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hpos.ne')
  obtain ⟨x, hx_eq, hx_mem⟩ :=
    (hae_sub.and (ae_restrict_mem (isOpen_periodicBox 1 1 (1 / 4)).measurableSet)).exists
  have hcos_pos : 0 < Real.cos (Real.pi * slabVert x) := by
    apply Real.cos_pos_of_mem_Ioo
    have hx2 := (mem_periodicBox.mp hx_mem).2; have hpi := Real.pi_pos
    constructor <;> rw [slabVert_apply] <;> nlinarith
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hε hβ)) hcos_pos.ne' hx_eq

end PeriodicWitnesses

/-! ### 4. Petcu–Wirosoetisno (2005) & Li–Titi (2019) hydrostatic velocity limit and corollaries -/

section LiTitiPeriodicHydrostaticLimit

private lemma periodicAnisoVel_coupled {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (ε₀ κ : ℝ),
      0 < ε₀ ∧ 0 ≤ κ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      (∀ (uhPE' dtUhPE' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
         (u3PE' psPE' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE' dtUhPE' u3PE' psPE' →
        ∀ t : ℝ, 0 ≤ t →
          uhPE' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhPE t ∧
          u3PE' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3PE t) ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∃ (uhA dtUhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (u3A dtU3A pA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
          (aA : ℝ → Fin 3 → Mode3 → ℂ),
          ε ≤ 1 ∧
          (∀ T, 0 ≤ T → IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T
            (peToAniso3 L₁ L₂ h (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i))) aA) ∧
          (∀ t, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
            perFourierCoeff L₁ L₂ h (fun x ↦ uhA t x i) k = aA t i.castSucc k) ∧
          (∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3A t) k = aA t 2 k) ∧
          IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
            uh₀ u3₀ uhA dtUhA u3A dtU3A pA ∧
          SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A ∧
          ∀ (uhA' dtUhA' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
            (u3A' dtU3A' pA' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
            IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
              uh₀ u3₀ uhA' dtUhA' u3A' dtU3A' pA' →
            ∀ t : ℝ, 0 ≤ t →
              uhA' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhA t ∧
              u3A' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3A t := by
  have hL₁ := hinit.1; have hL₂ := hinit.2.1; have hh := hinit.2.2.1
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀_pos, hε₀_le1, hκ_nn, hPE, hAniso⟩ :=
    exists_periodicAnisoVel_with_diffBound (γ := γ) hν₁ hν₂ hν₃ hinit
  refine ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀_pos, hκ_nn, hPE,
    fun _ _ _ _ hPE' ↦ isPeriodicPEVelocityStrongSolution_unique hν₁ hν₂ hν₃ hL₁ hL₂ hh hPE' hPE,
    fun ε hε0 hε_lt ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans hε₀_le1
  obtain ⟨uhA, dtUhA, u3A, dtU3A, pA, aA, haA, huhA_fc, hu3A_fc, h0_uh, h0_u3,
    huhA_pe, hu3A_pe, hpA_pe, huhA_h3, hu3A_h2, hu3A_h3_ae, hu3A_grad_int, hpA_h1_ae,
    hdtUhA_ae, hdtU3A_ae, hwt_uhA, hwt_u3A, hbarA, hresA_vel,
    hd1, hd2, hd3, hd4, hd5, hd6⟩ := hAniso ε hε0 hε_lt
  refine ⟨uhA, dtUhA, u3A, dtU3A, pA, aA, hε1, haA, huhA_fc, hu3A_fc,
    { pos_L₁ := hL₁, pos_L₂ := hL₂, pos_h := hh, pos_ν₁ := hν₁, pos_ν₂ := hν₂, pos_ν₃ := hν₃,
      init_uh := h0_uh, init_u3 := h0_u3,
      periodic_uh := fun t ht ↦ (huhA_pe t ht).1, even_uh := fun t ht ↦ (huhA_pe t ht).2,
      periodic_u3 := fun t ht ↦ (hu3A_pe t ht).1, odd_u3 := fun t ht ↦ (hu3A_pe t ht).2,
      periodic_p := fun t ht ↦ (hpA_pe t ht).1, even_p := fun t ht ↦ (hpA_pe t ht).2,
      mem_uh_h3 := huhA_h3, mem_u3_h2 := hu3A_h2, mem_u3_h3_ae := hu3A_h3_ae,
      integrable_grad_eps_u3 := hu3A_grad_int, mem_p_h1_ae := hpA_h1_ae,
      mem_dtUh_h1_ae := hdtUhA_ae, mem_dtU3_h1_ae := hdtU3A_ae,
      weakTimeDeriv_uh := hwt_uhA, weakTimeDeriv_u3 := hwt_u3A, baroclinic_u3 := hbarA,
      horizMomentum1_ae := hresA_vel.mono fun _ hv ↦ EventuallyEq.trans (Eventually.of_forall
        fun _ ↦ by simp only [anisotropicHorizMomentumResidual1_apply, mul_zero, zero_mul,
          add_zero]) hv.1,
      horizMomentum2_ae := hresA_vel.mono fun _ hv ↦ EventuallyEq.trans (Eventually.of_forall
        fun _ ↦ by simp only [anisotropicHorizMomentumResidual2_apply, zero_mul, sub_zero]) hv.2.1,
      vertMomentum_ae := hresA_vel.mono fun _ hv ↦ EventuallyEq.trans (Eventually.of_forall
        fun _ ↦ by simp only [anisotropicVertMomentumResidual_apply, mul_zero, zero_mul, add_zero,
          sub_zero]) hv.2.2 },
    ⟨hL₁, hL₂, hh, hκ_nn, hd1, hd2, hd3, hd4, hd5, hd6⟩, fun uhA' dtUhA' u3A' dtU3A' pA' hA' ↦ ?_⟩
  refine anisotropic_velocity_unique hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
    haA huhA_fc hu3A_fc huhA_h3 hu3A_h2 hA'.init_uh
    (fun t ht ↦ ⟨hA'.periodic_uh t ht, hA'.even_uh t ht⟩)
    (fun t ht ↦ ⟨hA'.periodic_u3 t ht, hA'.odd_u3 t ht⟩)
    (fun t ht ↦ ⟨hA'.periodic_p t ht, hA'.even_p t ht⟩)
    hA'.mem_uh_h3 hA'.mem_u3_h2 hA'.mem_u3_h3_ae hA'.integrable_grad_eps_u3 hA'.mem_p_h1_ae
    hA'.mem_dtUh_h1_ae hA'.mem_dtU3_h1_ae hA'.weakTimeDeriv_uh hA'.weakTimeDeriv_u3
    hA'.baroclinic_u3 ?_
  filter_upwards [hA'.horizMomentum1_ae, hA'.horizMomentum2_ae, hA'.vertMomentum_ae]
    with t h1 h2 h3
  exact ⟨EventuallyEq.trans (Eventually.of_forall fun _ ↦ by
      simp only [anisotropicHorizMomentumResidual1_apply, mul_zero, zero_mul, add_zero]) h1,
    EventuallyEq.trans (Eventually.of_forall fun _ ↦ by
      simp only [anisotropicHorizMomentumResidual2_apply, zero_mul, sub_zero]) h2,
    EventuallyEq.trans (Eventually.of_forall fun _ ↦ by
      simp only [anisotropicVertMomentumResidual_apply, mul_zero, zero_mul, add_zero,
        sub_zero]) h3⟩

/-- **Petcu–Wirosoetisno (2005) & Li–Titi (2019) periodic strong well-posedness and hydrostatic
velocity limit** (Petcu–Wirosoetisno 2005, *Appl. Anal.* 84, 769–788; Li–Titi 2019,
*J. Math. Pures Appl.* 124, 30–58): for all positive viscosities $\nu_1, \nu_2, \nu_3 > 0$,
vertical Coriolis parameter $\gamma \in \mathbb{R}$, and admissible parity-symmetric periodic
initial velocity $(\mathbf{u}_{h,0}, u_{3,0})$ on $\Omega = (0, L_1) \times (0, L_2) \times
(-h, h)$, the 3D viscous primitive equations admit a global periodic $H^3 / H^4$ strong velocity
solution unique a.e. in $(\mathbf{u}_h, u_3)$, and there exist $\varepsilon_0 > 0$ and
$\kappa \ge 0$ such that under purely vertical Coriolis rotation ($\alpha = \beta = 0$) every
aspect ratio $0 < \varepsilon < \varepsilon_0$ admits a global periodic strong solution of the
$\varepsilon$-anisotropic Navier–Stokes system, unique a.e. in $(\mathbf{u}_h^\varepsilon,
u_3^\varepsilon)$, satisfying the global $O(\varepsilon^2)$ velocity difference estimate. -/
theorem liTiti_periodicPE_hydrostaticVelocityLimit
    {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ε₀ κ : ℝ),
      0 < ε₀ ∧ 0 ≤ κ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      (∀ (uhPE' dtUhPE' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
         (u3PE' psPE' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE' dtUhPE' u3PE' psPE' →
        ∀ t : ℝ, 0 ≤ t →
          uhPE' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhPE t ∧
          u3PE' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3PE t) ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∃ (uhA dtUhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (u3A dtU3A pA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
          IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
            uh₀ u3₀ uhA dtUhA u3A dtU3A pA ∧
          SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A ∧
          ∀ (uhA' dtUhA' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
            (u3A' dtU3A' pA' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
            IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
              uh₀ u3₀ uhA' dtUhA' u3A' dtU3A' pA' →
            ∀ t : ℝ, 0 ≤ t →
              uhA' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhA t ∧
              u3A' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3A t := by
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, hκ, hV, huniqV, hAniso⟩ :=
    periodicAnisoVel_coupled hν₁ hν₂ hν₃ hinit
  refine ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, hκ, hV, huniqV, fun ε hε₁ hε₂ ↦ ?_⟩
  obtain ⟨uhA, dtUhA, u3A, dtU3A, pA, -, -, -, -, -, hA, hdiff, huniqA⟩ := hAniso ε hε₁ hε₂
  exact ⟨uhA, dtUhA, u3A, dtU3A, pA, hA, hdiff, huniqA⟩

/-- Global existence of a parity-symmetric periodic $H^3 / H^4$ strong velocity solution of the
3D viscous primitive equations for any positive viscosities and admissible periodic initial
velocity data. -/
theorem exists_isPeriodicPEVelocityStrongSolution {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps :=
  let ⟨uh, dtUh, u3, ps, _, _, _, _, hV, _, _⟩ :=
    liTiti_periodicPE_hydrostaticVelocityLimit hν₁ hν₂ hν₃ hinit
  ⟨uh, dtUh, u3, ps, hV⟩

/-- Almost-everywhere uniqueness of the horizontal velocity $\mathbf{u}_h(t)$ across global
periodic strong velocity solutions of the 3D viscous primitive equations. -/
theorem isPeriodicPEVelocityStrongSolution_unique_uh {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    {uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₁ ps₁ u3₂ ps₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV₁ : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh₁ dtUh₁ u3₁ ps₁)
    (hV₂ : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh₂ dtUh₂ u3₂ ps₂)
    {t : ℝ} (ht : 0 ≤ t) :
    uh₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uh₂ t :=
  let ⟨_, _, _, _, _, _, _, _, _, huniq, _⟩ :=
    liTiti_periodicPE_hydrostaticVelocityLimit hν₁ hν₂ hν₃ hinit
  (huniq uh₁ dtUh₁ u3₁ ps₁ hV₁ t ht).1.trans (huniq uh₂ dtUh₂ u3₂ ps₂ hV₂ t ht).1.symm

/-- Almost-everywhere uniqueness of the diagnostic vertical velocity $u_3(t)$ across global
periodic strong velocity solutions of the 3D viscous primitive equations. -/
theorem isPeriodicPEVelocityStrongSolution_unique_u3 {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    {uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₁ ps₁ u3₂ ps₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV₁ : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh₁ dtUh₁ u3₁ ps₁)
    (hV₂ : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh₂ dtUh₂ u3₂ ps₂)
    {t : ℝ} (ht : 0 ≤ t) :
    u3₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3₂ t :=
  let ⟨_, _, _, _, _, _, _, _, _, huniq, _⟩ :=
    liTiti_periodicPE_hydrostaticVelocityLimit hν₁ hν₂ hν₃ hinit
  (huniq uh₁ dtUh₁ u3₁ ps₁ hV₁ t ht).2.trans (huniq uh₂ dtUh₂ u3₂ ps₂ hV₂ t ht).2.symm

/-- Existence of a small-aspect-ratio threshold $\varepsilon_0 > 0$ and uniform constant
$\kappa \ge 0$ yielding global periodic $\varepsilon$-anisotropic strong velocity/pressure
solutions obeying the $O(\varepsilon^2)$ hydrostatic velocity difference bound under purely
vertical rotation ($\alpha = \beta = 0$). -/
theorem exists_periodicAnisotropic_hydrostaticLimit {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ε₀ κ : ℝ),
      0 < ε₀ ∧ 0 ≤ κ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∃ (uhA dtUhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (u3A dtU3A pA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
          IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
            uh₀ u3₀ uhA dtUhA u3A dtU3A pA ∧
          SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A := by
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, hκ, hV, -, hex⟩ :=
    liTiti_periodicPE_hydrostaticVelocityLimit hν₁ hν₂ hν₃ hinit
  refine ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, hκ, hV, fun ε hε₁ hε₂ ↦ ?_⟩
  obtain ⟨uhA, dtUhA, u3A, dtU3A, pA, hA, hdiff, -⟩ := hex ε hε₁ hε₂
  exact ⟨uhA, dtUhA, u3A, dtU3A, pA, hA, hdiff⟩

/-- Almost-everywhere uniqueness of $(\mathbf{u}_h^\varepsilon(t), u_3^\varepsilon(t))$ for
periodic $\varepsilon$-anisotropic strong velocity/pressure solutions below the Li–Titi
aspect-ratio threshold $\varepsilon_0 > 0$. -/
theorem isPeriodicAnisotropicStrongSolution_unique {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∀ (uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (u3₁ dtU3₁ p₁ u3₂ dtU3₂ p₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
          IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
            uh₀ u3₀ uh₁ dtUh₁ u3₁ dtU3₁ p₁ →
          IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
            uh₀ u3₀ uh₂ dtUh₂ u3₂ dtU3₂ p₂ →
          ∀ t : ℝ, 0 ≤ t →
            uh₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uh₂ t ∧
            u3₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3₂ t := by
  obtain ⟨_, _, _, _, ε₀, _, hε₀, -, -, -, hex⟩ :=
    liTiti_periodicPE_hydrostaticVelocityLimit hν₁ hν₂ hν₃ hinit
  refine ⟨ε₀, hε₀, fun ε hε₁ hε₂ uh₁ dtUh₁ uh₂ dtUh₂ u3₁ dtU3₁ p₁ u3₂ dtU3₂ p₂ hA₁ hA₂ t ht ↦ ?_⟩
  obtain ⟨_, _, _, _, _, -, -, huniq⟩ := hex ε hε₁ hε₂
  have h1 := huniq uh₁ dtUh₁ u3₁ dtU3₁ p₁ hA₁ t ht
  have h2 := huniq uh₂ dtUh₂ u3₂ dtU3₂ p₂ hA₂ t ht
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

private lemma exists_choice_family_five {α₁ α₂ α₃ α₄ α₅ : Type*}
    [Inhabited α₁] [Inhabited α₂] [Inhabited α₃] [Inhabited α₄] [Inhabited α₅]
    {ε₀ : ℝ} {P : ℝ → α₁ → α₂ → α₃ → α₄ → α₅ → Prop}
    (h : ∀ ε, 0 < ε → ε < ε₀ → ∃ a₁ a₂ a₃ a₄ a₅, P ε a₁ a₂ a₃ a₄ a₅) :
    ∃ (f₁ : ℝ → α₁) (f₂ : ℝ → α₂) (f₃ : ℝ → α₃) (f₄ : ℝ → α₄) (f₅ : ℝ → α₅),
      ∀ ε, 0 < ε → ε < ε₀ → P ε (f₁ ε) (f₂ ε) (f₃ ε) (f₄ ε) (f₅ ε) := by
  classical
  choose p hp using fun ε : ℝ ↦ show ∃ p : α₁ × α₂ × α₃ × α₄ × α₅,
      0 < ε → ε < ε₀ → P ε p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 from
    if hε : 0 < ε ∧ ε < ε₀ then
      let ⟨a₁, a₂, a₃, a₄, a₅, hP⟩ := h ε hε.1 hε.2
      ⟨(a₁, a₂, a₃, a₄, a₅), fun _ _ ↦ hP⟩
    else ⟨default, fun h1 h2 ↦ (hε ⟨h1, h2⟩).elim⟩
  exact ⟨fun ε ↦ (p ε).1, fun ε ↦ (p ε).2.1, fun ε ↦ (p ε).2.2.1, fun ε ↦ (p ε).2.2.2.1,
    fun ε ↦ (p ε).2.2.2.2, hp⟩

/-- Existence of a family of periodic $\varepsilon$-anisotropic strong velocity solutions
converging strongly in $H^2(\Omega)^2$ to the periodic primitive horizontal velocity
$\mathbf{u}_h(t)$ as $\varepsilon \to 0^+$ at every $t \ge 0$. -/
theorem exists_periodicHydrostatic_tendsto_horizVel_h2 {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ε₀ : ℝ)
      (uhA dtUhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3A dtU3A pA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < ε₀ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      (∀ ε, 0 < ε → ε < ε₀ →
        IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
          uh₀ u3₀ (uhA ε) (dtUhA ε) (u3A ε) (dtU3A ε) (pA ε)) ∧
      ∀ t, 0 ≤ t →
        Tendsto (fun ε ↦ horizHkNormSq (periodicBox L₁ L₂ h) 2 (uhA ε t - uhPE t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, -, hV, hex⟩ :=
    exists_periodicAnisotropic_hydrostaticLimit hν₁ hν₂ hν₃ hinit
  obtain ⟨uhA, dtUhA, u3A, dtU3A, pA, hfam⟩ := exists_choice_family_five hex
  exact ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, uhA, dtUhA, u3A, dtU3A, pA, hε₀, hV,
    fun ε h1 h2 ↦ (hfam ε h1 h2).1,
    fun _ ht ↦ tendsto_strong_conv_horizVel_linfty_h2 hε₀ (fun ε h1 h2 ↦ (hfam ε h1 h2).2) ht⟩

/-- Existence of a family of periodic $\varepsilon$-anisotropic strong velocity solutions
whose vertical velocity converges strongly in $H^1(\Omega)$ to the periodic primitive vertical
velocity $u_3(t)$ as $\varepsilon \to 0^+$ at every $t \ge 0$. -/
theorem exists_periodicHydrostatic_tendsto_vertVel_h1 {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ε₀ : ℝ)
      (uhA dtUhA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3A dtU3A pA : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < ε₀ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      (∀ ε, 0 < ε → ε < ε₀ →
        IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
          uh₀ u3₀ (uhA ε) (dtUhA ε) (u3A ε) (dtU3A ε) (pA ε)) ∧
      ∀ t, 0 ≤ t →
        Tendsto (fun ε ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (u3A ε t - u3PE t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, -, hV, hex⟩ :=
    exists_periodicAnisotropic_hydrostaticLimit hν₁ hν₂ hν₃ hinit
  obtain ⟨uhA, dtUhA, u3A, dtU3A, pA, hfam⟩ := exists_choice_family_five hex
  exact ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, uhA, dtUhA, u3A, dtU3A, pA, hε₀, hV,
    fun ε h1 h2 ↦ (hfam ε h1 h2).1,
    fun t ht ↦ tendsto_strong_conv_vertVel_linfty_h1 hε₀ (fun ε h1 h2 ↦ (hfam ε h1 h2).2) ht
      fun ε h1 h2 ↦ (((hfam ε h1 h2).1.mem_uh_h3 t ht).1.sub
        ((hV.2.2.2.2.1 t ht).1)).mono (by omega)⟩

/-- Decoupled passive shifted-concentration well-posedness along the Li–Titi hydrostatic limit:
for positive viscosities $\nu_1, \nu_2, \nu_3 > 0$, positive diffusivities $K_1, K_2, K_3 > 0$,
and admissible periodic initial velocity $(\mathbf{u}_{h,0}, u_{3,0})$, each
$\varepsilon$-anisotropic velocity solution below $\varepsilon_0 > 0$ drives a unique global
periodic strong solution of the shifted anisotropic advection-diffusion equation for every
admissible odd initial concentration $c_0 \in H^2_{\mathrm{per}}(\Omega)$ and steady odd source
$s^\varepsilon \in H^2_{\mathrm{per}}(\Omega)$. -/
theorem exists_unique_periodicAnisotropicConc_of_hydrostaticLimit
    {ν₁ ν₂ ν₃ K₁ K₂ K₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀) :
    ∃ (uhPE dtUhPE : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3PE psPE : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ε₀ κ : ℝ),
      0 < ε₀ ∧ 0 ≤ κ ∧
      IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uhPE dtUhPE u3PE psPE ∧
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
        ∃ (uhA dtUhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (u3A dtU3A pA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
          IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
            uh₀ u3₀ uhA dtUhA u3A dtU3A pA ∧
          SatisfiesPeriodicVelocityDiffBound L₁ L₂ h ε κ uhPE u3PE uhA u3A ∧
          ∀ (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ),
            MemPeriodicDomainHk L₁ L₂ h 2 c₀ →
            IsBoxPeriodic L₁ L₂ h c₀ → IsOddInZ c₀ →
            ∀ (sEps : EuclideanSpace ℝ (Fin 3) → ℝ),
              MemPeriodicDomainHk L₁ L₂ h 2 sEps →
              IsBoxPeriodic L₁ L₂ h sEps → IsOddInZ sEps →
              ∃ (cA dtCA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
                IsPeriodicAnisotropicConcStrongSolution K₁ K₂ K₃ L₁ L₂ h ε
                  c₀ (fun _ ↦ sEps) uhA u3A cA dtCA ∧
                ∀ (uhA' dtUhA' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
                  (u3A' dtU3A' pA' cA' dtCA' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
                  IsPeriodicAnisotropicStrongSolution ν₁ ν₂ ν₃ 0 0 γ L₁ L₂ h ε
                    uh₀ u3₀ uhA' dtUhA' u3A' dtU3A' pA' →
                  IsPeriodicAnisotropicConcStrongSolution K₁ K₂ K₃ L₁ L₂ h ε
                    c₀ (fun _ ↦ sEps) uhA' u3A' cA' dtCA' →
                  ∀ t : ℝ, 0 ≤ t →
                    cA' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] cA t := by
  have hL₁ := hinit.1; have hL₂ := hinit.2.1; have hh := hinit.2.2.1
  obtain ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, hκ, hPE, -, hAniso⟩ :=
    periodicAnisoVel_coupled hν₁ hν₂ hν₃ hinit
  refine ⟨uhPE, dtUhPE, u3PE, psPE, ε₀, κ, hε₀, hκ, hPE, fun ε hε0 hε_lt ↦ ?_⟩
  obtain ⟨uhA, dtUhA, u3A, dtU3A, pA, aA, hε1, haA, huhA_fc, hu3A_fc, hA, hdiff, huniqA⟩ :=
    hAniso ε hε0 hε_lt
  refine ⟨uhA, dtUhA, u3A, dtU3A, pA, hA, hdiff, fun c₀ hc₀_mem hc₀_per hc₀_odd sEps hs_mem
    hs_per hs_odd ↦ ?_⟩
  obtain ⟨cA, dtCA, cSpec, hcSpec, hcA_fc, h0_c, hcA_pe, hcA_h2, hcA_h3_ae, hcA_h3_int,
    hdtCA_ae, hwt_cA, hresA_c⟩ :=
    exists_periodicAnisoConc hν₁ hν₂ hν₃ hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hε1 haA
      hA.mem_uh_h3 hA.periodic_uh hA.mem_u3_h2 hA.periodic_u3
      huhA_fc hu3A_fc hc₀_mem hc₀_per hc₀_odd hs_mem hs_per hs_odd
  refine ⟨cA, dtCA,
    ⟨hL₁, hL₂, hh, hK₁, hK₂, hK₃, h0_c, fun t ht ↦ (hcA_pe t ht).1,
      fun t ht ↦ (hcA_pe t ht).2, hcA_h2, hcA_h3_ae, hcA_h3_int, hdtCA_ae, hwt_cA, hresA_c⟩,
    fun uhA' dtUhA' u3A' dtU3A' pA' cA' dtCA' hA' hC' ↦ ?_⟩
  exact anisotropic_conc_unique hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hε1
    haA hcSpec huhA_fc hu3A_fc hcA_fc hcA_h2 hs_mem (huniqA uhA' dtUhA' u3A' dtU3A' pA' hA')
    hA'.mem_uh_h3 hA'.periodic_uh hA'.mem_u3_h2 hA'.periodic_u3 hC'.init_c
    hC'.periodic_c hC'.mem_c_h2 hC'.mem_c_h3_ae hC'.integrable_c_h3 hC'.mem_dtC_h1_ae
    hC'.weakTimeDeriv_c hC'.conc_ae

end LiTitiPeriodicHydrostaticLimit

end PaperLib.Analysis.PrimitiveEquations
