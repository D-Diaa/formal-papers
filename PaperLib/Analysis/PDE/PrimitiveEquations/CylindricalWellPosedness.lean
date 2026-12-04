/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import PaperLib.Analysis.PrimitiveEquations.WeakOperators
public import PaperLib.Meta.Megatheorem

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Cao–Titi Global Strong Well-Posedness of the 3D Viscous Primitive Equations on Cylindrical Domains

This module formalizes strong solutions of the three-dimensional viscous primitive equations on
bounded cylindrical slab domains $\Omega = \Gamma \times (a, b) \subseteq \mathbb{R}^3$ over a
horizontal base $\Gamma \subseteq \mathbb{R}^2$, unconditional (under standard Lean axioms) solution
estimates, explicit base-case and hypothesis-sharpness witnesses, and the canonical Cao–Titi (2007,
*Annals of Mathematics* 166, 245–267) global strong well-posedness megatheorem together with its
standard corollaries.

## Main declarations

* `PaperLib.Analysis.PDE.PrimitiveEquations.IsCylindricalPEStrongSolution`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.isCylindricalPEStrongSolution_iff`: global strong
  solution predicate on $\Omega = \Gamma \times (a, b)$ and its logical unfolding, with component
  projections (`uh_zero`, `memHorizH01`, `memHorizHk_two_ae`, `hasHorizWeakTimeDerivGlobal`,
  `u3_ae_eq_weakBaroclinicVertVel`, `weakBaroclinicVertVel_top_ae_eq_zero`, `kappa_nonneg`).
* `IsCylindricalPEStrongSolution.global_uniform_h1_and_grad_h1_bound`,
  `IsCylindricalPEStrongSolution.horizHkNormSq_one_le`,
  `IsCylindricalPEStrongSolution.integral_horizGradHkNormSq_one_le`,
  `IsCylindricalPEStrongSolution.vertVel_l2_le_of_le`,
  `IsCylindricalPEStrongSolution.vertVel_h1_integral_le_of_le`,
  `IsCylindricalPEStrongSolution.kinetic_energy_identity`,
  `IsCylindricalPEStrongSolution.kinetic_energy_le_init` (in
  `PaperLib.Analysis.PDE.PrimitiveEquations`): unconditional (Lean with standard axioms)
  dissipation, vertical-velocity, and kinetic-energy estimates for cylindrical strong solutions.
* `PaperLib.Analysis.PDE.PrimitiveEquations.exists_hasCkHolderBoundary_ball2`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.isCylindricalPEStrongSolution_constPressure`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.isCylindricalPEStrongSolution_zero`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_isCylindricalPEStrongSolution_nonzero_pressure`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_isCylindricalPEStrongSolution_ball`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.not_isCylindricalPEStrongSolution_mismatch_init`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.not_isCylindricalPEStrongSolution_of_neg_kappa`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.not_isCylindricalPEStrongSolution_const_init_ball`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_distinct_pressure_cylindricalPEStrongSolution`:
  proved in Lean with standard axioms, base-case witnesses and hypothesis-sharpness
  counterexamples.
* `PaperLib.Analysis.PDE.PrimitiveEquations.caoTiti_cylindricalPE_globalWellPosedness`: canonical
  Cao–Titi (2007) global strong well-posedness `megatheorem` pillar on bounded $C^2$ cylindrical
  domains.
* `PaperLib.Analysis.PDE.PrimitiveEquations.exists_isCylindricalPEStrongSolution`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.isCylindricalPEStrongSolution_unique_uh`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.isCylindricalPEStrongSolution_unique_u3`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_cylindricalPE_global_uniform_bound`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_cylindricalPE_vertVel_l2_bound`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_cylindricalPE_kinetic_energy_identity`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_cylindricalPE_isotropic_wellPosedness`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_cylindricalPE_nonrotating_wellPosedness`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.exists_cylindricalPE_ball_wellPosedness`:
  `@[megatheorem_corollary]` corollaries and specializations of the Cao–Titi pillar.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.PrimitiveEquations

open MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Cylindrical strong solution predicate and unconditional estimates -/

section CylindricalStrongSolution

/-- Global strong solution predicate for the 3D viscous primitive equations with anisotropic
viscosities $(\nu_1, \nu_2, \nu_3)$ and Coriolis parameter $\gamma$ on the cylindrical slab
$\Omega = \Gamma \times (a, b) \subseteq \mathbb{R}^3$, with initial horizontal velocity
$\mathbf{u}_{h,0}$ and global $H^1 / H^2$ dissipation bound $\kappa \ge 0$. -/
@[expose]
def IsCylindricalPEStrongSolution (ν₁ ν₂ ν₃ γ : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a b : ℝ) (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  -- (1) Initial trace at t = 0
  uh 0 = uh₀ ∧
  -- (2) Continuous-in-time H_0^1(Ω)^2 regularity on [0, ∞) and a.e.-in-time H^2(Ω)^2 smoothing
  (∀ t : ℝ, 0 ≤ t → MemHorizH01 (slabCyl Γ a b) (uh t)) ∧
  (∀ t : ℝ, 0 ≤ t →
    ContinuousWithinAt (fun s : ℝ ↦ horizHkNormSq (slabCyl Γ a b) 1 (uh s - uh t)) (Ici 0) t) ∧
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemHorizHk (slabCyl Γ a b) 2 (uh t)) ∧
  -- (3) Weak L^2(Ω)^2 temporal derivative and L^2 norm FTC identity
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemHorizHk (slabCyl Γ a b) 0 (dtUh t)) ∧
  HasHorizWeakTimeDerivGlobal (slabCyl Γ a b) uh dtUh ∧
  (∀ T : ℝ, 0 ≤ T → IntegrableOn
    (fun t : ℝ ↦ ∫ x in slabCyl Γ a b, ⟪dtUh t x, uh t x⟫) (Icc 0 T) volume) ∧
  (∀ T : ℝ, 0 ≤ T →
    horizHkNormSq (slabCyl Γ a b) 0 (uh T) - horizHkNormSq (slabCyl Γ a b) 0 (uh 0) =
      2 * ∫ t in Icc 0 T, ∫ x in slabCyl Γ a b, ⟪dtUh t x, uh t x⟫) ∧
  -- (4) Baroclinic vertical velocity and rigid-lid zero top/bottom flux
  (∀ t : ℝ, 0 ≤ t → u3 t =ᵐ[volume.restrict (slabCyl Γ a b)]
    weakBaroclinicVertVel (slabCyl Γ a b) a (uh t)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ y ∈ Γ, u3 t (slabJoin y b) = 0) ∧
  (a ≤ b → ∀ t : ℝ, 0 ≤ t → ∀ᵐ y ∂volume.restrict Γ,
    weakBaroclinicVertVel (slabCyl Γ a b) a (uh t) (slabJoin y b) = 0) ∧
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemDomainHk (slabCyl Γ a b) 1 (u3 t)) ∧
  (∀ t : ℝ, 0 ≤ t →
    domainHkNormSq (slabCyl Γ a b) 0 (u3 t) ≤
      (b - a) ^ 2 * horizGradHkNormSq (slabCyl Γ a b) 0 (uh t)) ∧
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
    domainHkNormSq (slabCyl Γ a b) 1 (u3 t) ≤
      ((b - a) ^ 2 + 1) * horizGradHkNormSq (slabCyl Γ a b) 1 (uh t)) ∧
  -- (5) Hydrostatic pressure ∂_3 p_s = 0 and strong horizontal momentum equations a.e. on [0, ∞)
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemDomainHk (slabCyl Γ a b) 1 (ps t)) ∧
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
    weakPartialDeriv (slabCyl Γ a b) 2 (ps t) =ᵐ[volume.restrict (slabCyl Γ a b)] 0) ∧
  (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ i : Fin 2,
    peHorizMomentumResidual ν₁ ν₂ ν₃ γ (slabCyl Γ a b) (uh t) (dtUh t) (u3 t) (ps t) i
      =ᵐ[volume.restrict (slabCyl Γ a b)] 0) ∧
  -- (6) Integrated anisotropic dissipation balance
  (∀ T : ℝ, 0 ≤ T → IntegrableOn
    (fun t : ℝ ↦ horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t)) (Icc 0 T) volume) ∧
  (∀ T : ℝ, 0 ≤ T →
    (∫ t in Icc 0 T, ∫ x in slabCyl Γ a b, ⟪dtUh t x, uh t x⟫) +
      (∫ t in Icc 0 T, horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t)) = 0) ∧
  -- (7) Global Cao–Titi H^1 / H^2 dissipation bound
  0 ≤ κ ∧
  (∀ T : ℝ, 0 ≤ T → IntegrableOn
    (fun t : ℝ ↦ horizGradHkNormSq (slabCyl Γ a b) 1 (uh t)) (Icc 0 T) volume) ∧
  (∀ T : ℝ, 0 ≤ T → IntegrableOn
    (fun t : ℝ ↦ horizHkNormSq (slabCyl Γ a b) 0 (dtUh t)) (Icc 0 T) volume) ∧
  ∀ T : ℝ, 0 ≤ T →
    horizHkNormSq (slabCyl Γ a b) 1 (uh T) +
      (∫ t in Icc 0 T, horizGradHkNormSq (slabCyl Γ a b) 1 (uh t)) +
      (∫ t in Icc 0 T, horizHkNormSq (slabCyl Γ a b) 0 (dtUh t)) ≤ κ

section
variable {ν₁ ν₂ ν₃ γ : ℝ} {Γ : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ}
  {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)} {κ : ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Explicit logical unfolding of `IsCylindricalPEStrongSolution`. -/
@[grind =] theorem isCylindricalPEStrongSolution_iff :
    IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps ↔
      uh 0 = uh₀ ∧
      (∀ t : ℝ, 0 ≤ t → MemHorizH01 (slabCyl Γ a b) (uh t)) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt
        (fun s : ℝ ↦ horizHkNormSq (slabCyl Γ a b) 1 (uh s - uh t)) (Ici 0) t) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemHorizHk (slabCyl Γ a b) 2 (uh t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemHorizHk (slabCyl Γ a b) 0 (dtUh t)) ∧
      HasHorizWeakTimeDerivGlobal (slabCyl Γ a b) uh dtUh ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn
        (fun t : ℝ ↦ ∫ x in slabCyl Γ a b, ⟪dtUh t x, uh t x⟫) (Icc 0 T) volume) ∧
      (∀ T : ℝ, 0 ≤ T →
        horizHkNormSq (slabCyl Γ a b) 0 (uh T) - horizHkNormSq (slabCyl Γ a b) 0 (uh 0) =
          2 * ∫ t in Icc 0 T, ∫ x in slabCyl Γ a b, ⟪dtUh t x, uh t x⟫) ∧
      (∀ t : ℝ, 0 ≤ t → u3 t =ᵐ[volume.restrict (slabCyl Γ a b)]
        weakBaroclinicVertVel (slabCyl Γ a b) a (uh t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ y ∈ Γ, u3 t (slabJoin y b) = 0) ∧
      (a ≤ b → ∀ t : ℝ, 0 ≤ t → ∀ᵐ y ∂volume.restrict Γ,
        weakBaroclinicVertVel (slabCyl Γ a b) a (uh t) (slabJoin y b) = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemDomainHk (slabCyl Γ a b) 1 (u3 t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        domainHkNormSq (slabCyl Γ a b) 0 (u3 t) ≤
          (b - a) ^ 2 * horizGradHkNormSq (slabCyl Γ a b) 0 (uh t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
        domainHkNormSq (slabCyl Γ a b) 1 (u3 t) ≤
          ((b - a) ^ 2 + 1) * horizGradHkNormSq (slabCyl Γ a b) 1 (uh t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemDomainHk (slabCyl Γ a b) 1 (ps t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
        weakPartialDeriv (slabCyl Γ a b) 2 (ps t) =ᵐ[volume.restrict (slabCyl Γ a b)] 0) ∧
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ i : Fin 2,
        peHorizMomentumResidual ν₁ ν₂ ν₃ γ (slabCyl Γ a b) (uh t) (dtUh t) (u3 t) (ps t) i
          =ᵐ[volume.restrict (slabCyl Γ a b)] 0) ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn
        (fun t : ℝ ↦ horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t)) (Icc 0 T) volume) ∧
      (∀ T : ℝ, 0 ≤ T →
        (∫ t in Icc 0 T, ∫ x in slabCyl Γ a b, ⟪dtUh t x, uh t x⟫) +
          (∫ t in Icc 0 T, horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t)) = 0) ∧
      0 ≤ κ ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn
        (fun t : ℝ ↦ horizGradHkNormSq (slabCyl Γ a b) 1 (uh t)) (Icc 0 T) volume) ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn
        (fun t : ℝ ↦ horizHkNormSq (slabCyl Γ a b) 0 (dtUh t)) (Icc 0 T) volume) ∧
      ∀ T : ℝ, 0 ≤ T →
        horizHkNormSq (slabCyl Γ a b) 1 (uh T) +
          (∫ t in Icc 0 T, horizGradHkNormSq (slabCyl Γ a b) 1 (uh t)) +
          (∫ t in Icc 0 T, horizHkNormSq (slabCyl Γ a b) 0 (dtUh t)) ≤ κ := Iff.rfl

/-- Initial trace projection $\mathbf{u}_h(0) = \mathbf{u}_{h,0}$. -/
theorem IsCylindricalPEStrongSolution.uh_zero
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps) :
    uh 0 = uh₀ := hS.1

/-- Zero-boundary $H_0^1(\Omega)^2$ regularity of $\mathbf{u}_h(t)$ for every $t \ge 0$. -/
theorem IsCylindricalPEStrongSolution.memHorizH01
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) : MemHorizH01 (slabCyl Γ a b) (uh t) := hS.2.1 t ht

/-- Almost-everywhere parabolic $H^2(\Omega)^2$ regularity of $\mathbf{u}_h$ on $[0, \infty)$. -/
theorem IsCylindricalPEStrongSolution.memHorizHk_two_ae
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), MemHorizHk (slabCyl Γ a b) 2 (uh t) := hS.2.2.2.1

/-- Global weak $L^2(\Omega)^2$ temporal derivative relation for $(\mathbf{u}_h,
\partial_t \mathbf{u}_h)$. -/
theorem IsCylindricalPEStrongSolution.hasHorizWeakTimeDerivGlobal
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps) :
    HasHorizWeakTimeDerivGlobal (slabCyl Γ a b) uh dtUh := hS.2.2.2.2.2.1

/-- Almost-everywhere baroclinic vertical velocity reconstruction
$u_3(t) = -\int_a^z \nabla_h \cdot \mathbf{u}_h(t)\,d\xi$ for every $t \ge 0$. -/
theorem IsCylindricalPEStrongSolution.u3_ae_eq_weakBaroclinicVertVel
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) :
    u3 t =ᵐ[volume.restrict (slabCyl Γ a b)] weakBaroclinicVertVel (slabCyl Γ a b) a (uh t) :=
  hS.2.2.2.2.2.2.2.2.1 t ht

/-- Rigid-lid zero vertical flux at $z = b$ for almost every $y \in \Gamma$ when $a \le b$. -/
theorem IsCylindricalPEStrongSolution.weakBaroclinicVertVel_top_ae_eq_zero
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    (hab : a ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a (uh t) (slabJoin y b) = 0 :=
  hS.2.2.2.2.2.2.2.2.2.2.1 hab t ht

/-- Nonnegativity $\kappa \ge 0$ of the global dissipation bound. -/
theorem IsCylindricalPEStrongSolution.kappa_nonneg
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps) : 0 ≤ κ :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Global uniform horizontal $H^1$ and gradient $H^1$ bound: for every $T \ge 0$,
$\|\mathbf{u}_h(T)\|_{H^1(\Omega)}^2 + \int_0^T \|\nabla \mathbf{u}_h(s)\|_{H^1(\Omega)}^2\,ds
\le \kappa$. -/
theorem IsCylindricalPEStrongSolution.global_uniform_h1_and_grad_h1_bound
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {T : ℝ} (hT : 0 ≤ T) :
    horizHkNormSq (slabCyl Γ a b) 1 (uh T) +
      ∫ s in Icc 0 T, horizGradHkNormSq (slabCyl Γ a b) 1 (uh s) ≤ κ := by
  have hdiss := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T hT
  have hdt_nn : 0 ≤ ∫ s in Icc 0 T, horizHkNormSq (slabCyl Γ a b) 0 (dtUh s) :=
    integral_nonneg fun s ↦ horizHkNormSq_nonneg (slabCyl Γ a b) 0 (dtUh s)
  linarith

/-- Uniform $L^\infty([0, \infty); H^1(\Omega)^2)$ bound
$\|\mathbf{u}_h(t)\|_{H^1(\Omega)}^2 \le \kappa$ for every $t \ge 0$. -/
theorem IsCylindricalPEStrongSolution.horizHkNormSq_one_le
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) : horizHkNormSq (slabCyl Γ a b) 1 (uh t) ≤ κ := by
  have h := hS.global_uniform_h1_and_grad_h1_bound ht
  have hgrad_nn : 0 ≤ ∫ s in Icc 0 t, horizGradHkNormSq (slabCyl Γ a b) 1 (uh s) :=
    integral_nonneg fun s ↦ horizGradHkNormSq_nonneg (slabCyl Γ a b) 1 (uh s)
  linarith

/-- Uniform $L^2(0, T; H^1(\Omega)^6)$ gradient dissipation bound
$\int_0^T \|\nabla \mathbf{u}_h(s)\|_{H^1(\Omega)}^2\,ds \le \kappa$ for every $T \ge 0$. -/
theorem IsCylindricalPEStrongSolution.integral_horizGradHkNormSq_one_le
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in Icc 0 T, horizGradHkNormSq (slabCyl Γ a b) 1 (uh s) ≤ κ := by
  have h := hS.global_uniform_h1_and_grad_h1_bound hT
  have huh_nn : 0 ≤ horizHkNormSq (slabCyl Γ a b) 1 (uh T) :=
    horizHkNormSq_nonneg (slabCyl Γ a b) 1 (uh T)
  linarith

/-- Uniform $L^\infty([0, \infty); L^2(\Omega))$ bound on the baroclinic vertical velocity
$u_3$: $\|u_3(t)\|_{L^2(\Omega)}^2 \le (b - a)^2 (3\kappa)$ for every $t \ge 0$. -/
theorem IsCylindricalPEStrongSolution.vertVel_l2_le_of_le
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) :
    domainHkNormSq (slabCyl Γ a b) 0 (u3 t) ≤ (b - a) ^ 2 * (3 * κ) := by
  have hu3_l2 := hS.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  have huh_h1 : ∀ i : Fin 2, MemDomainHk (slabCyl Γ a b) 1 (fun x ↦ uh t x i) :=
    (hS.memHorizH01 ht).memHorizHk
  have hgrad_le : horizGradHkNormSq (slabCyl Γ a b) 0 (uh t) ≤
      3 * horizHkNormSq (slabCyl Γ a b) 1 (uh t) := by
    simp only [horizGradHkNormSq_apply, scalarGradHkNormSq_apply, horizHkNormSq_apply]
    have h00 := domainHkNormSq_weakPartialDeriv_le (k := 0) 0 (huh_h1 0)
    have h01 := domainHkNormSq_weakPartialDeriv_le (k := 0) 1 (huh_h1 0)
    have h02 := domainHkNormSq_weakPartialDeriv_le (k := 0) 2 (huh_h1 0)
    have h10 := domainHkNormSq_weakPartialDeriv_le (k := 0) 0 (huh_h1 1)
    have h11 := domainHkNormSq_weakPartialDeriv_le (k := 0) 1 (huh_h1 1)
    have h12 := domainHkNormSq_weakPartialDeriv_le (k := 0) 2 (huh_h1 1)
    linarith
  have huh_le := hS.horizHkNormSq_one_le ht
  exact hu3_l2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (b - a)))

/-- Uniform $L^2(0, T; H^1(\Omega))$ bound on the baroclinic vertical velocity $u_3$:
$\int_0^T \|u_3(t)\|_{H^1(\Omega)}^2\,dt \le ((b - a)^2 + 1)\kappa$. -/
theorem IsCylindricalPEStrongSolution.vertVel_h1_integral_le_of_le
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {T : ℝ} (hT : 0 ≤ T)
    (hu3_int : IntegrableOn
      (fun t : ℝ ↦ domainHkNormSq (slabCyl Γ a b) 1 (u3 t)) (Icc 0 T) volume) :
    ∫ t in Icc 0 T, domainHkNormSq (slabCyl Γ a b) 1 (u3 t) ≤ ((b - a) ^ 2 + 1) * κ := by
  have hgrad_int := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T hT
  have hu3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      domainHkNormSq (slabCyl Γ a b) 1 (u3 t) ≤
        ((b - a) ^ 2 + 1) * horizGradHkNormSq (slabCyl Γ a b) 1 (uh t) :=
    ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmono : ∫ t in Icc 0 T, domainHkNormSq (slabCyl Γ a b) 1 (u3 t) ≤
      ∫ t in Icc 0 T, ((b - a) ^ 2 + 1) * horizGradHkNormSq (slabCyl Γ a b) 1 (uh t) :=
    integral_mono_ae hu3_int (hgrad_int.const_mul _) hu3_ae
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (hS.integral_horizGradHkNormSq_one_le hT)
    (by positivity))

/-- Exact $L^2(\Omega)$ kinetic energy identity: for every $t_0 \ge 0$,
$\frac{1}{2}\|\mathbf{u}_h(t_0)\|_{L^2(\Omega)}^2 + \int_0^{t_0} \int_\Omega
|\nabla_\nu \mathbf{u}_h|^2\,dx\,dt = \frac{1}{2}\|\mathbf{u}_{h,0}\|_{L^2(\Omega)}^2$. -/
theorem IsCylindricalPEStrongSolution.kinetic_energy_identity
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    (1 / 2 : ℝ) * horizHkNormSq (slabCyl Γ a b) 0 (uh t₀) +
      (∫ t in Icc 0 t₀, horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t)) =
      (1 / 2 : ℝ) * horizHkNormSq (slabCyl Γ a b) 0 uh₀ := by
  have hftc := hS.2.2.2.2.2.2.2.1 t₀ ht₀
  have hpair := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t₀ ht₀
  rw [hS.uh_zero] at hftc
  linarith

/-- Non-increasing $L^2(\Omega)$ kinetic energy inequality
$\|\mathbf{u}_h(t_0)\|_{L^2(\Omega)}^2 \le \|\mathbf{u}_{h,0}\|_{L^2(\Omega)}^2$
whenever the directional viscosities satisfy $\nu_1, \nu_2, \nu_3 \ge 0$. -/
theorem IsCylindricalPEStrongSolution.kinetic_energy_le_init
    (hS : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps)
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    horizHkNormSq (slabCyl Γ a b) 0 (uh t₀) ≤ horizHkNormSq (slabCyl Γ a b) 0 uh₀ := by
  have hid := hS.kinetic_energy_identity ht₀
  have hdiss_nn :
      0 ≤ ∫ t in Icc 0 t₀, horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t) :=
    integral_nonneg fun t ↦ horizAnisotropicGradSq_nonneg hν₁ hν₂ hν₃ (slabCyl Γ a b) (uh t)
  linarith

end

end CylindricalStrongSolution

/-! ### 2. Base-case witnesses and hypothesis-sharpness counterexamples -/

section CylindricalWitnesses

private lemma exists_ckHolder_bound_ball2 {k : ℕ} {γ R : ℝ} (hγ₁ : γ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin 1), R ≤ ‖x‖ → ψ x = 0) :
    ∃ M : ℝ, 0 < M ∧
      (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin 1), ‖iteratedFDeriv ℝ m ψ x‖ ≤ M) ∧
      (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin 1),
        ‖iteratedFDeriv ℝ k ψ a - iteratedFDeriv ℝ k ψ b‖ ≤ M * ‖a - b‖ ^ γ) := by
  have hcs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; by_contra! hgt; exact hx (hzero x hgt.le)
  obtain ⟨C₁, _, hC₁⟩ := hcs.exists_bound_iteratedFDeriv hψ k
  have hψ_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k ψ) := hψ.iteratedFDeriv_right (by simp)
  obtain ⟨C₂, hH, _⟩ := hψ_k.exists_holderWith_and_norm_le_of_hasCompactSupport
    (hcs.iteratedFDeriv k) (Real.toNNReal_le_iff_le_coe.mpr hγ₁)
  refine ⟨max C₁ C₂ + 1, by positivity, fun m hm x ↦
    (hC₁ m hm x).trans ((le_max_left _ _).trans (by linarith)), fun hγ₀ a b ↦ ?_⟩
  have hdist := hH.dist_le a b
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ₀.le] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right
    ((le_max_right C₁ C₂).trans (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _))

private lemma exists_ball2_hemisphere_profile {R : ℝ} (hR : 0 < R) :
    ∃ ψ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ (∀ y', R ≤ ‖y'‖ → ψ y' = 0) ∧
      ∀ y', ‖y'‖ < R / 2 → ψ y' = R - Real.sqrt (R ^ 2 - ‖y'‖ ^ 2) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 9 / 16, by norm_num, by norm_num⟩
  let τ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y' ↦ R⁻¹ ^ 2 * ‖y'‖ ^ 2
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (contDiff_norm_sq ℝ)
  let rad : EuclideanSpace ℝ (Fin 1) → ℝ := fun y' ↦ R ^ 2 - β (τ y') * ‖y'‖ ^ 2
  have hrad_diff : ContDiff ℝ ∞ rad :=
    contDiff_const.sub ((β.contDiff.comp hτ).mul (contDiff_norm_sq ℝ))
  have hrad_pos : ∀ y', 0 < rad y' := fun y' ↦ by
    dsimp only [rad]
    by_cases hlt : τ y' < 9 / 16
    · have hy' : ‖y'‖ ^ 2 < 9 / 16 * R ^ 2 := by
        dsimp only [τ] at hlt
        have hm := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hR)
        have hc : R⁻¹ ^ 2 * ‖y'‖ ^ 2 * R ^ 2 = ‖y'‖ ^ 2 := by field_simp
        linarith
      have hmul : β (τ y') * ‖y'‖ ^ 2 ≤ 1 * (9 / 16 * R ^ 2) :=
        mul_le_mul β.le_one hy'.le (sq_nonneg _) zero_le_one
      have hR2 : (9 / 16 : ℝ) * R ^ 2 < R ^ 2 := by
        simpa using mul_lt_mul_of_pos_right (by norm_num : (9 / 16 : ℝ) < 1) (sq_pos_of_pos hR)
      linarith
    · have h0 : β (τ y') = 0 := β.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [τ]; positivity)]
        exact not_lt.mp hlt)
      rw [h0, zero_mul, sub_zero]; exact sq_pos_of_pos hR
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y' ↦ R - Real.sqrt (rad y')
  refine ⟨ψ, contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y' ↦
    hrad_diff.contDiffAt.sqrt (hrad_pos y').ne'), ?_, ?_, ?_⟩
  · have hb0 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simp [ψ, rad, τ, hb0, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hge : β.rOut ≤ dist (τ y') 0 := by
      rw [Real.dist_eq, sub_zero]
      have h1 : 1 ≤ τ y' := by
        dsimp only [τ]
        have hsq : R ^ 2 ≤ ‖y'‖ ^ 2 := (sq_le_sq₀ hR.le (norm_nonneg _)).mpr hy'
        have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg R⁻¹)
        have hc : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp
        linarith
      rw [abs_of_nonneg (by linarith)]; change (9 / 16 : ℝ) ≤ _; linarith
    simp [ψ, rad, β.zero_of_le_dist hge, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hmem : τ y' ∈ closedBall 0 β.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [τ]; positivity)]
      have hsq : ‖y'‖ ^ 2 < (R / 2) ^ 2 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hy'
      have hm := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (inv_pos.mpr hR))
      have hc : R⁻¹ ^ 2 * (R / 2) ^ 2 = 1 / 4 := by field_simp; ring
      change τ y' ≤ 1 / 4; dsimp only [τ]; linarith
    simp [ψ, rad, β.one_of_mem_closedBall hmem]

/-- Every open Euclidean disk $B(x_0, R) \subset \mathbb{R}^2$ ($R > 0$) has a uniformly
$C^{k,\gamma}$ boundary for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem exists_hasCkHolderBoundary_ball2 {k : ℕ} {γ R : ℝ}
    (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (ball x₀ R) := by
  obtain ⟨ψ, hψ_smooth, hψ0, hψ_zero, hψ_cap⟩ := exists_ball2_hemisphere_profile hR
  obtain ⟨M, hM_pos, hbd_M, hhold_M⟩ :=
    exists_ckHolder_bound_ball2 (k := k) (γ := γ) hγ₁ hψ_smooth hψ_zero
  let r₀ : ℝ := R / (4 * (2 * M + 2))
  have hr₀_pos : 0 < r₀ := div_pos hR (by positivity)
  have hr₀_half : r₀ ≤ R / 2 := div_le_div_of_nonneg_left hR.le zero_lt_two (by linarith)
  have hcyl_vert : (2 * M + 2) * r₀ = R / 4 := by
    have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
    dsimp [r₀]; field_simp
  let e : EuclideanSpace ℝ (Fin 2) := @euclideanSplitJoin 2 0 (-1)
  have he_norm : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, norm_sq_euclideanSplitJoin (by omega : 0 < 2)]
    simp
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨by omega, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, isOpen_ball, fun z hz ↦ ?_⟩⟩
  rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hz
  let u : EuclideanSpace ℝ (Fin 2) := R⁻¹ • (z - x₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hz, inv_mul_cancel₀ hR.ne']
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := (ℝ ∙ (u - e))ᗮ.reflection
  have hQz : Q (z - x₀) = R • e := by
    have hzu : z - x₀ = R • u := by simp [u, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [hzu, map_smul, Submodule.reflection_sub (hu_norm.trans he_norm.symm)]
  let C : BoundaryGraphChart 2 := { center := z, rotation := Q, profile := ψ }
  refine ⟨C, rfl, hψ0, hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top), hbd_M, hhold_M, ?_⟩
  have hfrom_sq : ∀ y : EuclideanSpace ℝ (Fin 2),
      dist (C.fromCoord y) x₀ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (R - verticalCoord y) ^ 2 := by
    intro y
    have hsub : C.fromCoord y - x₀ = Q.symm (y + R • e) := by
      simp only [BoundaryGraphChart.fromCoord_apply, C, map_add, Q.symm_apply_eq.mpr hQz.symm]; abel
    have hsplit : y + R • e = @euclideanSplitJoin 2 (tangentialCoord y) (verticalCoord y - R) := by
      have hRe_t : tangentialCoord (R • e) = 0 := by ext i; simp [e]
      have hRe_v : verticalCoord (R • e) = -R := by simp [e]
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (y + R • e), tangentialCoord_add,
        verticalCoord_add, hRe_t, hRe_v, add_zero, sub_eq_add_neg]
    rw [dist_eq_norm, hsub, Q.symm.norm_map, hsplit, norm_sq_euclideanSplitJoin (by omega : 0 < 2)]
    ring
  have hcyl_iff : ∀ y ∈ boundaryCylinder 2 r₀ M,
      (dist (C.fromCoord y) x₀ < R ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
      (dist (C.fromCoord y) x₀ = R ↔ verticalCoord y = ψ (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hty_half : ‖tangentialCoord y‖ < R / 2 := hty.trans_le hr₀_half
    have hvy_qtr : |verticalCoord y| < R / 4 := by rwa [hcyl_vert] at hvy
    have hvR_pos : 0 < R - verticalCoord y := by rw [abs_lt] at hvy_qtr; linarith
    have hrad_y : 0 < R ^ 2 - ‖tangentialCoord y‖ ^ 2 := by
      have hlt_sq : ‖tangentialCoord y‖ ^ 2 < (R / 2) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hty_half
      have hqtr : (R / 2) ^ 2 < R ^ 2 := by
        have : (1 / 4 : ℝ) * R ^ 2 < 1 * R ^ 2 :=
          mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hR)
        linarith
      linarith
    set S : ℝ := Real.sqrt (R ^ 2 - ‖tangentialCoord y‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_y
    have hS_sq : S ^ 2 = R ^ 2 - ‖tangentialCoord y‖ ^ 2 := Real.sq_sqrt hrad_y.le
    have hψ_eq : ψ (tangentialCoord y) = R - S := hψ_cap _ hty_half
    have hd_sq := hfrom_sq y
    refine ⟨?_, ?_⟩
    · rw [← sq_lt_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · have hAS : (R - verticalCoord y) ^ 2 < S ^ 2 := by linarith
        have := (sq_lt_sq₀ hvR_pos.le hS_pos.le).mp hAS; linarith
      · have := (sq_lt_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith : R - verticalCoord y < S)
        linarith
    · rw [← sq_eq_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hAS : (R - verticalCoord y) ^ 2 = S ^ 2 := by linarith
        have := (sq_eq_sq₀ hvR_pos.le hS_pos.le).mp hAS; linarith
      · have := (sq_eq_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith : R - verticalCoord y = S)
        linarith
  rw [BoundaryGraphChart.matchesCylinder_iff, frontier_ball x₀ hR.ne']
  exact ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).1.mpr hp), hy⟩⟩,
    Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).2.mpr hp), hy⟩⟩⟩

/-- Stationary constant-pressure equilibrium solution $(0, 0, 0, c)$ with $\kappa = 0$ on any
cylindrical slab $\Omega = \Gamma \times (a, b)$ over an open bounded base $\Gamma$. -/
theorem isCylindricalPEStrongSolution_constPressure (ν₁ ν₂ ν₃ γ : ℝ)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_open : IsOpen Γ) (hΓ_bdd : Bornology.IsBounded Γ)
    (a b c : ℝ) :
    IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b 0 0 0 0 0 (fun _ _ ↦ c) := by
  have hΩ : IsOpen (slabCyl Γ a b) := isOpen_cylSlab hΓ_open a b
  have hΩ_bdd : Bornology.IsBounded (slabCyl Γ a b) := isBounded_cylSlab hΓ_bdd a b
  have hci : ∀ T : ℝ, IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T) volume :=
    fun _ ↦ continuous_const.continuousOn.integrableOn_Icc
  have hdiv : weakHorizDiv (slabCyl Γ a b) (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (slabCyl Γ a b)] 0 := weakHorizDiv_zero_ae (slabCyl Γ a b)
  refine ⟨rfl, fun _ _ ↦ memHorizH01_zero_fun hΩ, fun _ _ ↦ ?_,
    ae_of_all _ fun _ ↦ memHorizHk_zero_fun hΩ 2,
    ae_of_all _ fun _ ↦ memHorizHk_zero_fun hΩ 0,
    hasHorizWeakTimeDerivGlobal_const (slabCyl Γ a b) 0,
    fun T _ ↦ by simpa only [Pi.zero_apply, inner_zero_left, integral_zero] using hci T,
    fun _ _ ↦ by simp only [Pi.zero_apply, sub_self, inner_zero_left, integral_zero, mul_zero],
    fun _ _ ↦ (weakBaroclinicVertVel_ae_eq_zero_of_weakHorizDiv_ae_eq_zero hdiv).symm,
    fun _ _ _ _ ↦ rfl,
    fun hab _ _ ↦ weakBaroclinicVertVel_top_ae_eq_zero_of_weakHorizDiv_ae_eq_zero hab hdiv,
    ae_of_all _ fun _ ↦ memDomainHk_zero_fun hΩ 1,
    fun _ _ ↦ by simp only [Pi.zero_apply, domainHkNormSq_zero_fun, horizGradHkNormSq_zero,
      mul_zero, le_rfl],
    ae_of_all _ fun _ ↦ by simp only [Pi.zero_apply, domainHkNormSq_zero_fun,
      horizGradHkNormSq_zero, mul_zero, le_rfl],
    ae_of_all _ fun _ ↦ memDomainHk_of_contDiff_of_isBounded hΩ hΩ_bdd 1 contDiff_const,
    ae_of_all _ fun _ ↦ weakPartialDeriv_const_ae_zero hΩ hΩ_bdd 2 c,
    ae_of_all _ fun _ i ↦ peHorizMomentumResidual_zero_const_ae ν₁ ν₂ ν₃ γ hΩ hΩ_bdd 0 c i,
    fun T _ ↦ by simpa only [Pi.zero_apply, horizAnisotropicGradSq_zero] using hci T,
    fun _ _ ↦ by simp only [Pi.zero_apply, inner_zero_left, horizAnisotropicGradSq_zero,
      integral_zero, add_zero],
    le_rfl,
    fun T _ ↦ by simpa only [Pi.zero_apply, horizGradHkNormSq_zero] using hci T,
    fun T _ ↦ by simpa only [Pi.zero_apply, horizHkNormSq_zero] using hci T,
    fun _ _ ↦ by simp only [Pi.zero_apply, horizHkNormSq_zero, horizGradHkNormSq_zero,
      integral_zero, add_zero, le_rfl]⟩
  have hcongr : (fun _ : ℝ ↦ horizHkNormSq (slabCyl Γ a b) 1
      ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) - 0)) = fun _ ↦ 0 := by
    ext _; rw [sub_self, horizHkNormSq_zero]
  simpa only [Pi.zero_apply, hcongr] using (continuousWithinAt_const :
    ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) _)

/-- Zero equilibrium strong solution $(0, 0, 0, 0)$ with $\kappa = 0$ on any cylindrical slab over
an open bounded base $\Gamma$. -/
theorem isCylindricalPEStrongSolution_zero (ν₁ ν₂ ν₃ γ : ℝ)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_open : IsOpen Γ) (hΓ_bdd : Bornology.IsBounded Γ)
    (a b : ℝ) :
    IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b 0 0 0 0 0 0 :=
  isCylindricalPEStrongSolution_constPressure ν₁ ν₂ ν₃ γ hΓ_open hΓ_bdd a b 0

/-- Non-vacuity witness: existence of a cylindrical strong solution with nonzero surface pressure
$p_s \equiv 1$ on `periodicRect 1 1 × (-1, 1)`. -/
theorem exists_isCylindricalPEStrongSolution_nonzero_pressure (ν₁ ν₂ ν₃ γ : ℝ) :
    ∃ (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      ps 0 0 ≠ 0 ∧
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ (periodicRect 1 1) (-1) 1 0 0 uh dtUh u3 ps :=
  ⟨0, 0, 0, fun _ _ ↦ 1, one_ne_zero,
    isCylindricalPEStrongSolution_constPressure ν₁ ν₂ ν₃ γ (isOpen_periodicRect 1 1)
      (isBounded_periodicRect 1 1) (-1) 1 1⟩

/-- Concrete $C^2$ cylindrical domain witness: the unit disk $B(0, 1) \subset \mathbb{R}^2$ has a
uniformly $C^2$ boundary and admits a global strong solution on $B(0, 1) \times (-1, 1)$. -/
theorem exists_isCylindricalPEStrongSolution_ball (ν₁ ν₂ ν₃ γ : ℝ) :
    (∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (-1) 1 0
        κ uh dtUh u3 ps :=
  ⟨exists_hasCkHolderBoundary_ball2 (k := 2) (γ := 0) (by omega) le_rfl zero_le_one zero_lt_one 0,
   ⟨0, 0, 0, 0, 0, isCylindricalPEStrongSolution_zero ν₁ ν₂ ν₃ γ isOpen_ball isBounded_ball (-1) 1⟩⟩

/-- Non-tautology witness: the zero trajectory fails `IsCylindricalPEStrongSolution` whenever the
prescribed initial horizontal velocity is the nonzero constant $(1, 0)$. -/
theorem not_isCylindricalPEStrongSolution_mismatch_init (ν₁ ν₂ ν₃ γ : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (a b κ : ℝ) :
    ¬ IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b
      (fun _ ↦ WithLp.toLp 2 ![1, 0]) κ 0 0 0 0 := fun h ↦ by
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) ↦ f 0 0)
    h.uh_zero
  simp at h0

/-- Hypothesis-sharpness witness: no cylindrical strong solution can have a negative dissipation
bound $\kappa < 0$. -/
theorem not_isCylindricalPEStrongSolution_of_neg_kappa (ν₁ ν₂ ν₃ γ : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ)
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) {κ : ℝ} (hκ : κ < 0)
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ¬ IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps :=
  fun h ↦ not_le_of_gt hκ h.kappa_nonneg

/-- Sharpness of the $H_0^1(\Omega)^2$ hypothesis: on $B(0, 1) \times (-1, 1)$, the nonzero
constant horizontal velocity $\mathbf{u}_{h,0} \equiv (1, 0)$ satisfies the top-lid zero-flux
compatibility condition almost everywhere on $B(0, 1)$, yet admits no cylindrical strong solution
for any $(\kappa, \mathbf{u}_h, \partial_t \mathbf{u}_h, u_3, p_s)$. -/
theorem not_isCylindricalPEStrongSolution_const_init_ball (ν₁ ν₂ ν₃ γ : ℝ) :
    (∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      weakBaroclinicVertVel (slabCyl (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (-1) 1) (-1)
        (fun _ ↦ WithLp.toLp 2 ![1, 0]) (slabJoin y 1) = 0) ∧
    ∀ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      ¬ IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (-1) 1
        (fun _ ↦ WithLp.toLp 2 ![1, 0]) κ uh dtUh u3 ps := by
  let Ω := slabCyl (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (-1) 1
  have hΩ : IsOpen Ω := isOpen_cylSlab isOpen_ball (-1) 1
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_cylSlab isBounded_ball (-1) 1
  have hΩ_ne : Ω.Nonempty := nonempty_cylSlab (nonempty_ball.mpr zero_lt_one) (by norm_num)
  have hdiv : weakHorizDiv Ω (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [weakPartialDeriv_const_ae_zero hΩ hΩ_bdd 0 1,
      weakPartialDeriv_const_ae_zero hΩ hΩ_bdd 1 0] with x h0 h1
    change weakPartialDeriv Ω 0 (fun _ ↦ (1 : ℝ)) x + weakPartialDeriv Ω 1 (fun _ ↦ (0 : ℝ)) x = 0
    rw [h0, h1, Pi.zero_apply, add_zero]
  refine ⟨weakBaroclinicVertVel_top_ae_eq_zero_of_weakHorizDiv_ae_eq_zero (by norm_num) hdiv,
    fun κ uh dtUh u3 ps hS ↦ ?_⟩
  have hc : (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at this
  have h01 : MemHorizH01 Ω (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]) := by
    rw [← hS.uh_zero]; exact hS.memHorizH01 le_rfl
  exact not_memHorizH01_const_of_isBounded_nonempty hΩ hΩ_bdd hΩ_ne hc h01

/-- Sharpness of velocity-only uniqueness: for every open bounded base $\Gamma$ and vertical
interval $(a, b)$, there exist two global strong solutions for the same initial data $\mathbf{0}$
having distinct surface pressures $p_{s,1}(0, 0) \ne p_{s,2}(0, 0)$. -/
theorem exists_distinct_pressure_cylindricalPEStrongSolution (ν₁ ν₂ ν₃ γ : ℝ)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_open : IsOpen Γ) (hΓ_bdd : Bornology.IsBounded Γ)
    (a b : ℝ) :
    ∃ (κ₁ κ₂ : ℝ)
      (uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3₁ ps₁ u3₂ ps₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b 0 κ₁ uh₁ dtUh₁ u3₁ ps₁ ∧
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b 0 κ₂ uh₂ dtUh₂ u3₂ ps₂ ∧
      ps₁ 0 0 ≠ ps₂ 0 0 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ _ ↦ 1,
    isCylindricalPEStrongSolution_zero ν₁ ν₂ ν₃ γ hΓ_open hΓ_bdd a b,
    isCylindricalPEStrongSolution_constPressure ν₁ ν₂ ν₃ γ hΓ_open hΓ_bdd a b 1, zero_ne_one⟩

end CylindricalWitnesses

/-! ### 3. Canonical Cao–Titi (2007) megatheorem pillar and corollaries -/

section CaoTitiMegatheorem

/-- **Cao–Titi / Kukavica–Ziane global strong well-posedness for the 3D viscous primitive equations
on bounded cylindrical domains** (Cao–Titi 2007, *Annals of Mathematics* 166, 245–267;
Kukavica–Ziane 2007, *Nonlinearity* 20, 2739–2753, for homogeneous Dirichlet boundary conditions on
$\partial(\Gamma \times (a, b))$): for any positive anisotropic viscosities $\nu_1, \nu_2, \nu_3 >
0$, Coriolis parameter $\gamma \in \mathbb{R}$,
bounded horizontal base $\Gamma \subseteq \mathbb{R}^2$ with uniformly $C^2$ boundary, vertical
interval $(a, b)$ with $a < b$, and initial horizontal velocity $\mathbf{u}_{h,0} \in
H_0^1(\Gamma \times (a, b))^2$ satisfying the zero-vertical-flux compatibility condition
$\int_a^b (\nabla_h \cdot \mathbf{u}_{h,0})(y, \xi)\,d\xi = 0$ for almost every $y \in \Gamma$,
there exists a global strong solution $(\mathbf{u}_h, \partial_t \mathbf{u}_h, u_3, p_s)$ with
global $H^1 / H^2$ bound $\kappa \ge 0$, and the velocity pair $(\mathbf{u}_h(t), u_3(t))$ is
almost-everywhere unique on $\Gamma \times (a, b)$ at every time $t \ge 0$. -/
megatheorem caoTiti_cylindricalPE_globalWellPosedness
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps ∧
      ∀ (κ' : ℝ) (uh' dtUh' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        (u3' ps' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ' uh' dtUh' u3' ps' →
        ∀ t : ℝ, 0 ≤ t →
          uh' t =ᵐ[volume.restrict (slabCyl Γ a b)] uh t ∧
          u3' t =ᵐ[volume.restrict (slabCyl Γ a b)] u3 t

/-- Direct global strong existence corollary of `caoTiti_cylindricalPE_globalWellPosedness`. -/
@[megatheorem_corollary]
theorem exists_isCylindricalPEStrongSolution
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps := by
  obtain ⟨κ, uh, dtUh, u3, ps, hS, -⟩ :=
    caoTiti_cylindricalPE_globalWellPosedness hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux
  exact ⟨κ, uh, dtUh, u3, ps, hS⟩

/-- Horizontal velocity uniqueness corollary: any two global strong solutions for the same initial
data agree almost everywhere on $\Gamma \times (a, b)$ at every time $t \ge 0$. -/
@[megatheorem_corollary]
theorem isCylindricalPEStrongSolution_unique_uh
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0)
    {κ₁ κ₂ : ℝ}
    {uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₁ ps₁ u3₂ ps₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS₁ : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ₁ uh₁ dtUh₁ u3₁ ps₁)
    (hS₂ : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ₂ uh₂ dtUh₂ u3₂ ps₂)
    {t : ℝ} (ht : 0 ≤ t) :
    uh₁ t =ᵐ[volume.restrict (slabCyl Γ a b)] uh₂ t := by
  obtain ⟨_, _, _, _, _, -, huniq⟩ :=
    caoTiti_cylindricalPE_globalWellPosedness hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux
  exact (huniq κ₁ uh₁ dtUh₁ u3₁ ps₁ hS₁ t ht).1.trans
    (huniq κ₂ uh₂ dtUh₂ u3₂ ps₂ hS₂ t ht).1.symm

/-- Vertical velocity uniqueness corollary: any two global strong solutions for the same initial
data have almost-everywhere equal vertical velocities on $\Gamma \times (a, b)$ at every
$t \ge 0$. -/
@[megatheorem_corollary]
theorem isCylindricalPEStrongSolution_unique_u3
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0)
    {κ₁ κ₂ : ℝ}
    {uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₁ ps₁ u3₂ ps₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS₁ : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ₁ uh₁ dtUh₁ u3₁ ps₁)
    (hS₂ : IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ₂ uh₂ dtUh₂ u3₂ ps₂)
    {t : ℝ} (ht : 0 ≤ t) :
    u3₁ t =ᵐ[volume.restrict (slabCyl Γ a b)] u3₂ t := by
  obtain ⟨_, _, _, _, _, -, huniq⟩ :=
    caoTiti_cylindricalPE_globalWellPosedness hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux
  exact (huniq κ₁ uh₁ dtUh₁ u3₁ ps₁ hS₁ t ht).2.trans
    (huniq κ₂ uh₂ dtUh₂ u3₂ ps₂ hS₂ t ht).2.symm

/-- Global uniform $L^\infty([0, \infty); H^1(\Omega)^2) \cap L^2([0, \infty); H^2(\Omega)^2)$
boundedness corollary of the Cao–Titi pillar. -/
@[megatheorem_corollary]
theorem exists_cylindricalPE_global_uniform_bound
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps ∧ 0 ≤ κ ∧
      ∀ T : ℝ, 0 ≤ T →
        horizHkNormSq (slabCyl Γ a b) 1 (uh T) +
          ∫ t in Icc 0 T, horizGradHkNormSq (slabCyl Γ a b) 1 (uh t) ≤ κ := by
  obtain ⟨κ, uh, dtUh, u3, ps, hS⟩ :=
    exists_isCylindricalPEStrongSolution hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux
  exact ⟨κ, uh, dtUh, u3, ps, hS, hS.kappa_nonneg,
    fun _ hT ↦ hS.global_uniform_h1_and_grad_h1_bound hT⟩

/-- Uniform $L^\infty([0, \infty); L^2(\Omega))$ vertical velocity bound corollary of the
Cao–Titi pillar. -/
@[megatheorem_corollary]
theorem exists_cylindricalPE_vertVel_l2_bound
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps ∧ 0 ≤ κ ∧
      ∀ t : ℝ, 0 ≤ t → domainHkNormSq (slabCyl Γ a b) 0 (u3 t) ≤ (b - a) ^ 2 * (3 * κ) := by
  obtain ⟨κ, uh, dtUh, u3, ps, hS⟩ :=
    exists_isCylindricalPEStrongSolution hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux
  exact ⟨κ, uh, dtUh, u3, ps, hS, hS.kappa_nonneg, fun _ ht ↦ hS.vertVel_l2_le_of_le ht⟩

/-- Exact $L^2(\Omega)$ kinetic energy identity corollary for the Cao–Titi global strong
solution. -/
@[megatheorem_corollary]
theorem exists_cylindricalPE_kinetic_energy_identity
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ Γ a b uh₀ κ uh dtUh u3 ps ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ →
        (1 / 2 : ℝ) * horizHkNormSq (slabCyl Γ a b) 0 (uh t₀) +
          (∫ t in Icc 0 t₀, horizAnisotropicGradSq ν₁ ν₂ ν₃ (slabCyl Γ a b) (uh t)) =
          (1 / 2 : ℝ) * horizHkNormSq (slabCyl Γ a b) 0 uh₀ := by
  obtain ⟨κ, uh, dtUh, u3, ps, hS⟩ :=
    exists_isCylindricalPEStrongSolution hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux
  exact ⟨κ, uh, dtUh, u3, ps, hS, fun _ ht₀ ↦ hS.kinetic_energy_identity ht₀⟩

/-- Isotropic-viscosity specialization ($\nu_1 = \nu_2 = \nu_3 = \nu > 0$) of the Cao–Titi global
strong well-posedness theorem. -/
@[megatheorem_corollary]
theorem exists_cylindricalPE_isotropic_wellPosedness
    {ν γ : ℝ} (hν : 0 < ν)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν ν ν γ Γ a b uh₀ κ uh dtUh u3 ps ∧
      ∀ (κ' : ℝ) (uh' dtUh' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        (u3' ps' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsCylindricalPEStrongSolution ν ν ν γ Γ a b uh₀ κ' uh' dtUh' u3' ps' →
        ∀ t : ℝ, 0 ≤ t →
          uh' t =ᵐ[volume.restrict (slabCyl Γ a b)] uh t ∧
          u3' t =ᵐ[volume.restrict (slabCyl Γ a b)] u3 t :=
  caoTiti_cylindricalPE_globalWellPosedness hν hν hν hΓ_bdd hC2 hab hu0 hflux

/-- Non-rotating specialization ($\gamma = 0$) of the Cao–Titi global strong well-posedness
theorem. -/
@[megatheorem_corollary]
theorem exists_cylindricalPE_nonrotating_wellPosedness
    {ν₁ ν₂ ν₃ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_bdd : Bornology.IsBounded Γ)
    (hC2 : ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Γ)
    {a b : ℝ} (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl Γ a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict Γ,
      weakBaroclinicVertVel (slabCyl Γ a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ 0 Γ a b uh₀ κ uh dtUh u3 ps ∧
      ∀ (κ' : ℝ) (uh' dtUh' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        (u3' ps' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ 0 Γ a b uh₀ κ' uh' dtUh' u3' ps' →
        ∀ t : ℝ, 0 ≤ t →
          uh' t =ᵐ[volume.restrict (slabCyl Γ a b)] uh t ∧
          u3' t =ᵐ[volume.restrict (slabCyl Γ a b)] u3 t :=
  caoTiti_cylindricalPE_globalWellPosedness (γ := 0) hν₁ hν₂ hν₃ hΓ_bdd hC2 hab hu0 hflux

/-- Circular cylinder specialization: global strong well-posedness on any circular cylinder
$B(x_0, R) \times (a, b)$ ($R > 0$, $a < b$) obtained by discharging boundedness and uniform $C^2$
boundary regularity via `exists_hasCkHolderBoundary_ball2`. -/
@[megatheorem_corollary]
theorem exists_cylindricalPE_ball_wellPosedness
    {ν₁ ν₂ ν₃ γ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : MemHorizH01 (slabCyl (ball x₀ R) a b) uh₀)
    (hflux : ∀ᵐ y ∂volume.restrict (ball x₀ R),
      weakBaroclinicVertVel (slabCyl (ball x₀ R) a b) a uh₀ (slabJoin y b) = 0) :
    ∃ (κ : ℝ) (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ (ball x₀ R) a b uh₀ κ uh dtUh u3 ps ∧
      ∀ (κ' : ℝ) (uh' dtUh' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
        (u3' ps' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsCylindricalPEStrongSolution ν₁ ν₂ ν₃ γ (ball x₀ R) a b uh₀ κ' uh' dtUh' u3' ps' →
        ∀ t : ℝ, 0 ≤ t →
          uh' t =ᵐ[volume.restrict (slabCyl (ball x₀ R) a b)] uh t ∧
          u3' t =ᵐ[volume.restrict (slabCyl (ball x₀ R) a b)] u3 t :=
  caoTiti_cylindricalPE_globalWellPosedness hν₁ hν₂ hν₃ isBounded_ball
    (exists_hasCkHolderBoundary_ball2 (k := 2) (γ := 0) (by omega) le_rfl zero_le_one hR x₀)
    hab hu0 hflux

end CaoTitiMegatheorem

end PaperLib.Analysis.PDE.PrimitiveEquations
