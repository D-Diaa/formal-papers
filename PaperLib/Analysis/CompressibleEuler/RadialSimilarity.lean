module

public import PaperLib.Analysis.CompressibleEuler.PhasePlane
public import PaperLib.Analysis.CompressibleEuler.RadialEquations

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar Compressible Euler Ansatz, ODE Reduction, and Entropy Integral

Foundational theory of the Guderley–Lazarus self-similar ansatz for radially symmetric
compressible Euler flows of an ideal polytropic gas in real dimension parameter $n$, adiabatic
exponent $\gamma$, and similarity exponents $(\lambda, \kappa)$:

1. **Self-similar ansatz variables and exact partial derivatives**: similarity coordinate
   $x(t, r) = t / r^\lambda$, density $\rho(t, r) = r^\kappa R(x)$, radial velocity
   $u(t, r) = -\frac{r^{1 - \lambda}}{\lambda}\frac{V(x)}{x}$, sound speed
   $c(t, r) = -\frac{r^{1 - \lambda}}{\lambda}\frac{C(x)}{x}$, coupled similarity vector fields,
   reflection identities, and exact `HasDerivAt` time and radial partial derivatives.
2. **Coupled similarity ODEs, autonomous phase-plane ODE, and radial Euler reduction**:
   solution predicates `IsSimilarityODESolutionOn` and `IsAutonomousPhaseTrajectoryOn` with
   reflection symmetry across $(x, C) \mapsto (-x, -C)$, direct algebraic and `deriv`-level
   substitution of the self-similar ansatz into `radialMassResidual`, `radialSoundSpeedResidual`,
   and `radialMomentumResidual`, reduction to `IsRadialEulerSolution`, forward elimination and
   backward lifting between the coupled similarity ODEs and the autonomous phase-plane ODE, and
   critical-line crossing admissibility.
3. **Exact entropy first integral, constancy on convex sets, and isentropic reduction**:
   the entropy integral factor $(C / x)^2 R^{1 - \gamma} (R |1 + V|)^q$, positivity, exact
   `HasDerivAt ... 0` constancy along solutions of the similarity mass and sound-speed ODEs,
   global constancy on any convex subset of $\mathbb{R}$, specialization to the isentropic
   exponent $\kappa = \hat\kappa = 2(1 - \lambda) / (\gamma - 1)$, and exact spacetime invariance
   of `specificEntropyFactor`.

## Main declarations

- `CompressibleEuler.simVarX`, `CompressibleEuler.simDensity`, `CompressibleEuler.simVelocity`,
  `CompressibleEuler.simSoundSpeed`, `CompressibleEuler.simVectorFieldV`,
  `CompressibleEuler.simVectorFieldC`, `CompressibleEuler.simVelocity_simVarX_eq`,
  `CompressibleEuler.simSoundSpeed_simVarX_eq`, `CompressibleEuler.simVectorFieldV_neg_x_neg_C`,
  `CompressibleEuler.simVectorFieldC_neg_x_neg_C`, `CompressibleEuler.hasDerivAt_simVarX_time`,
  `CompressibleEuler.hasDerivAt_simVarX_radius`, `CompressibleEuler.hasDerivAt_simDensity_time`,
  `CompressibleEuler.hasDerivAt_simDensity_radius`, `CompressibleEuler.hasDerivAt_simVelocity_time`,
  `CompressibleEuler.hasDerivAt_simVelocity_radius`,
  `CompressibleEuler.hasDerivAt_simSoundSpeed_time`,
  `CompressibleEuler.hasDerivAt_simSoundSpeed_radius`
- `CompressibleEuler.IsSimilarityODESolutionOn`,
  `CompressibleEuler.IsAutonomousPhaseTrajectoryOn`,
  `CompressibleEuler.isSimilarityODESolutionOn_reflect`,
  `CompressibleEuler.simMassODE_reflect`,
  `CompressibleEuler.radialMassResidual_simAnsatz`,
  `CompressibleEuler.radialSoundSpeedResidual_simAnsatz`,
  `CompressibleEuler.radialMomentumResidual_simAnsatz`,
  `CompressibleEuler.radialMassResidual_deriv_simAnsatz`,
  `CompressibleEuler.radialSoundSpeedResidual_deriv_simAnsatz`,
  `CompressibleEuler.radialMomentumResidual_deriv_simAnsatz`,
  `CompressibleEuler.simODE_of_isRadialEulerSolution_simAnsatz`,
  `CompressibleEuler.simODE_of_isRadialEulerSolution_deriv_simAnsatz`,
  `CompressibleEuler.isRadialEulerSolution_simAnsatz_of_isSimilarityODESolutionOn`,
  `CompressibleEuler.isRadialEulerSolution_deriv_simAnsatz_of_isSimilarityODESolutionOn`,
  `CompressibleEuler.simG_mul_deriv_C_eq_simF_mul_deriv_V_of_isSimilarityODESolutionOn`,
  `CompressibleEuler.isSimilarityODESolutionOn_of_isAutonomousPhaseTrajectoryOn`,
  `CompressibleEuler.isSimEquilibrium_of_simD_eq_zero`
- `CompressibleEuler.entropyIntegralFactor`, `CompressibleEuler.isentropicEntropyFactor`,
  `CompressibleEuler.entropyIntegralFactor_pos`,
  `CompressibleEuler.entropyIntegralFactor_isentropicKappa`,
  `CompressibleEuler.hasDerivAt_entropyIntegralFactor_zero`,
  `CompressibleEuler.entropyIntegralFactor_const_of_convex`,
  `CompressibleEuler.hasDerivAt_isentropicEntropyFactor_zero`,
  `CompressibleEuler.isentropicEntropyFactor_const_of_convex`,
  `CompressibleEuler.specificEntropyFactor_simDensity_simSoundSpeed_isentropicKappa`
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### Self-Similar Ansatz Variables and Exact Partial Derivatives -/

section SelfSimilarAnsatz

/-- The self-similar coordinate $x(t, r) = t / r^\lambda$. -/
def simVarX (lam t r : ℝ) : ℝ := t / r ^ lam

theorem simVarX_def (lam t r : ℝ) : simVarX lam t r = t / r ^ lam := rfl

/-- The self-similar density $\rho(t, r) = r^\kappa R(x)$. -/
def simDensity (κ r rx : ℝ) : ℝ := r ^ κ * rx

theorem simDensity_def (κ r rx : ℝ) : simDensity κ r rx = r ^ κ * rx := rfl

/-- The self-similar radial velocity $u(t, r) = -\frac{r^{1 - \lambda}}{\lambda}\frac{V(x)}{x}$. -/
def simVelocity (lam r x vx : ℝ) : ℝ := -(r ^ (1 - lam) / lam) * (vx / x)

theorem simVelocity_def (lam r x vx : ℝ) :
    simVelocity lam r x vx = -(r ^ (1 - lam) / lam) * (vx / x) := rfl

/-- The self-similar sound speed $c(t, r) = -\frac{r^{1 - \lambda}}{\lambda}\frac{C(x)}{x}$. -/
def simSoundSpeed (lam r x cx : ℝ) : ℝ := -(r ^ (1 - lam) / lam) * (cx / x)

theorem simSoundSpeed_def (lam r x cx : ℝ) :
    simSoundSpeed lam r x cx = -(r ^ (1 - lam) / lam) * (cx / x) := rfl

/-- Right-hand side $-\frac{1}{\lambda x}\frac{G(V, C)}{D(V, C)}$ of the similarity $V$-ODE. -/
def simVectorFieldV (n γ lam κ x V C : ℝ) : ℝ :=
  -(1 / (lam * x)) * (simG n γ lam κ V C / simD V C)

theorem simVectorFieldV_def (n γ lam κ x V C : ℝ) :
    simVectorFieldV n γ lam κ x V C =
      -(1 / (lam * x)) * (simG n γ lam κ V C / simD V C) := rfl

/-- Right-hand side $-\frac{1}{\lambda x}\frac{F(V, C)}{D(V, C)}$ of the similarity $C$-ODE. -/
def simVectorFieldC (n γ lam κ x V C : ℝ) : ℝ :=
  -(1 / (lam * x)) * (simF n γ lam κ V C / simD V C)

theorem simVectorFieldC_def (n γ lam κ x V C : ℝ) :
    simVectorFieldC n γ lam κ x V C =
      -(1 / (lam * x)) * (simF n γ lam κ V C / simD V C) := rfl

/-- For $r > 0$ and $t \ne 0$, evaluating `simVelocity` at $x = t / r^\lambda$ simplifies to
$-\frac{1}{\lambda t} V r$. -/
theorem simVelocity_simVarX_eq (lam : ℝ) {t r : ℝ} (hr : 0 < r) (ht : t ≠ 0) (vx : ℝ) :
    simVelocity lam r (simVarX lam t r) vx = -(1 / (lam * t)) * vx * r := by
  rw [simVelocity_def, simVarX_def]
  have hpow : r ^ (1 - lam) = r / r ^ lam := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le, div_eq_mul_inv]
  have hrlam : r ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr lam).ne'
  rw [hpow]
  field_simp [ht, hrlam]

/-- For $r > 0$ and $t \ne 0$, evaluating `simSoundSpeed` at $x = t / r^\lambda$ simplifies to
$-\frac{1}{\lambda t} C r$. -/
theorem simSoundSpeed_simVarX_eq (lam : ℝ) {t r : ℝ} (hr : 0 < r) (ht : t ≠ 0) (cx : ℝ) :
    simSoundSpeed lam r (simVarX lam t r) cx = -(1 / (lam * t)) * cx * r := by
  rw [simSoundSpeed_def, ← simVelocity_def]
  exact simVelocity_simVarX_eq lam hr ht cx

/-- Under reflection $(x, C) \mapsto (-x, -C)$, the $V$-component vector field changes sign. -/
theorem simVectorFieldV_neg_x_neg_C (n γ lam κ x V C : ℝ) :
    simVectorFieldV n γ lam κ (-x) V (-C) = -simVectorFieldV n γ lam κ x V C := by
  rw [simVectorFieldV_def, simVectorFieldV_def, simG_neg_right, simD_neg_right]
  ring

/-- Under reflection $(x, C) \mapsto (-x, -C)$, the $C$-component vector field is invariant. -/
theorem simVectorFieldC_neg_x_neg_C (n γ lam κ x V C : ℝ) :
    simVectorFieldC n γ lam κ (-x) V (-C) = simVectorFieldC n γ lam κ x V C := by
  rw [simVectorFieldC_def, simVectorFieldC_def, simF_neg_right, simD_neg_right]
  ring

/-- For $r > 0$, the similarity coordinate $s \mapsto x(s, r) = s / r^\lambda$ has time derivative
$r^{-\lambda}$ at $t$. -/
theorem hasDerivAt_simVarX_time (lam t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ simVarX lam s r) (r ^ (-lam)) t := by
  simp only [simVarX_def]
  rw [Real.rpow_neg hr.le]
  simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (r ^ lam)

/-- For $r > 0$, the similarity coordinate $s \mapsto x(t, s) = t / s^\lambda$ has radial
derivative $-\lambda x(t, r) / r$ at $r$. -/
theorem hasDerivAt_simVarX_radius (lam t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ simVarX lam t s) (-lam * simVarX lam t r / r) r := by
  simp only [simVarX_def]
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ lam) (lam * r ^ (lam - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hrlam : r ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr lam).ne'
  refine ((hasDerivAt_const r t).div hpow hrlam).congr_deriv ?_
  have hrlam1 : r ^ (lam - 1) = r ^ lam / r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrlam1]
  field_simp [hr.ne', hrlam]
  ring

/-- For $r > 0$, the self-similar density $\rho(s, r) = r^\kappa R(x(s, r))$ has time derivative
$r^{\kappa - \lambda} R'(x(t, r))$ at $t$. -/
theorem hasDerivAt_simDensity_time (lam κ t : ℝ) {r rDeriv : ℝ} {R : ℝ → ℝ} (hr : 0 < r)
    (hR : HasDerivAt R rDeriv (simVarX lam t r)) :
    HasDerivAt (fun s ↦ simDensity κ r (R (simVarX lam s r)))
      (r ^ (κ - lam) * rDeriv) t := by
  simp only [simDensity_def]
  have hcomp : HasDerivAt (fun s ↦ R (simVarX lam s r)) (rDeriv * r ^ (-lam)) t :=
    hR.comp t (hasDerivAt_simVarX_time lam t hr)
  refine (hcomp.const_mul (r ^ κ)).congr_deriv ?_
  rw [sub_eq_add_neg, Real.rpow_add hr]
  ring

/-- For $r > 0$, the self-similar density $\rho(t, s) = s^\kappa R(x(t, s))$ has radial derivative
$r^{\kappa - 1}(\kappa R(x) - \lambda x R'(x))$ at $r$. -/
theorem hasDerivAt_simDensity_radius (lam κ t : ℝ) {r rDeriv : ℝ} {R : ℝ → ℝ} (hr : 0 < r)
    (hR : HasDerivAt R rDeriv (simVarX lam t r)) :
    HasDerivAt (fun s ↦ simDensity κ s (R (simVarX lam t s)))
      (r ^ (κ - 1) * (κ * R (simVarX lam t r) - lam * simVarX lam t r * rDeriv)) r := by
  simp only [simDensity_def]
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ κ) (κ * r ^ (κ - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hcomp : HasDerivAt (fun s ↦ R (simVarX lam t s))
      (rDeriv * (-lam * simVarX lam t r / r)) r :=
    hR.comp r (hasDerivAt_simVarX_radius lam t hr)
  refine (hpow.mul hcomp).congr_deriv ?_
  have hrκ : r ^ κ = r ^ (κ - 1) * r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, inv_mul_cancel_right₀ hr.ne']
  rw [hrκ]
  field_simp [hr.ne']
  ring

/-- For $r > 0$ and $t \ne 0$, the self-similar velocity
$u(s, r) = -\frac{r^{1 - \lambda}}{\lambda}\frac{V(x(s, r))}{x(s, r)}$ has time derivative
$\frac{r}{\lambda t^2}(V(x) - x V'(x))$ at $t$. -/
theorem hasDerivAt_simVelocity_time (lam : ℝ) {t r vDeriv : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r) (ht : t ≠ 0) (hV : HasDerivAt V vDeriv (simVarX lam t r)) :
    HasDerivAt (fun s ↦ simVelocity lam r (simVarX lam s r) (V (simVarX lam s r)))
      (r / (lam * t ^ 2) * (V (simVarX lam t r) - simVarX lam t r * vDeriv)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / (lam * s)) * r) (r / (lam * t ^ 2)) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
    refine ((hinv.const_mul (-(r / lam))).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [eventually_ne_nhds ht] with s _
    ring
  have h2 : HasDerivAt (fun s ↦ V (simVarX lam s r)) (vDeriv * r ^ (-lam)) t :=
    hV.comp t (hasDerivAt_simVarX_time lam t hr)
  refine ((h1.mul h2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds ht] with s hs
    dsimp only [Pi.mul_apply]
    rw [simVelocity_simVarX_eq lam hr hs]
    ring
  · rw [simVarX_def, Real.rpow_neg hr.le]
    field_simp [ht]
    ring

/-- For $r > 0$ and $t \ne 0$, the self-similar velocity
$u(t, s) = -\frac{s^{1 - \lambda}}{\lambda}\frac{V(x(t, s))}{x(t, s)}$ has radial derivative
$\frac{1}{\lambda t}(\lambda x V'(x) - V(x))$ at $r$. -/
theorem hasDerivAt_simVelocity_radius (lam : ℝ) {t r vDeriv : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r) (ht : t ≠ 0) (hV : HasDerivAt V vDeriv (simVarX lam t r)) :
    HasDerivAt (fun s ↦ simVelocity lam s (simVarX lam t s) (V (simVarX lam t s)))
      ((lam * simVarX lam t r * vDeriv - V (simVarX lam t r)) / (lam * t)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / (lam * t)) * s) (-(1 / (lam * t))) r := by
    simpa using (hasDerivAt_id r).const_mul (-(1 / (lam * t)))
  have h2 : HasDerivAt (fun s ↦ V (simVarX lam t s))
      (vDeriv * (-lam * simVarX lam t r / r)) r :=
    hV.comp r (hasDerivAt_simVarX_radius lam t hr)
  refine ((h1.mul h2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hr] with s hs
    dsimp only [Pi.mul_apply]
    rw [simVelocity_simVarX_eq lam hs ht]
    ring
  · field_simp [hr.ne', ht]
    ring

/-- For $r > 0$ and $t \ne 0$, the self-similar sound speed
$c(s, r) = -\frac{r^{1 - \lambda}}{\lambda}\frac{C(x(s, r))}{x(s, r)}$ has time derivative
$\frac{r}{\lambda t^2}(C(x) - x C'(x))$ at $t$. -/
theorem hasDerivAt_simSoundSpeed_time (lam : ℝ) {t r cDeriv : ℝ} {C : ℝ → ℝ}
    (hr : 0 < r) (ht : t ≠ 0) (hC : HasDerivAt C cDeriv (simVarX lam t r)) :
    HasDerivAt (fun s ↦ simSoundSpeed lam r (simVarX lam s r) (C (simVarX lam s r)))
      (r / (lam * t ^ 2) * (C (simVarX lam t r) - simVarX lam t r * cDeriv)) t := by
  have hfun : (fun s ↦ simSoundSpeed lam r (simVarX lam s r) (C (simVarX lam s r))) =
      (fun s ↦ simVelocity lam r (simVarX lam s r) (C (simVarX lam s r))) := by
    funext s
    rw [simSoundSpeed_def, simVelocity_def]
  rw [hfun]
  exact hasDerivAt_simVelocity_time lam hr ht hC

/-- For $r > 0$ and $t \ne 0$, the self-similar sound speed
$c(t, s) = -\frac{s^{1 - \lambda}}{\lambda}\frac{C(x(t, s))}{x(t, s)}$ has radial derivative
$\frac{1}{\lambda t}(\lambda x C'(x) - C(x))$ at $r$. -/
theorem hasDerivAt_simSoundSpeed_radius (lam : ℝ) {t r cDeriv : ℝ} {C : ℝ → ℝ}
    (hr : 0 < r) (ht : t ≠ 0) (hC : HasDerivAt C cDeriv (simVarX lam t r)) :
    HasDerivAt (fun s ↦ simSoundSpeed lam s (simVarX lam t s) (C (simVarX lam t s)))
      ((lam * simVarX lam t r * cDeriv - C (simVarX lam t r)) / (lam * t)) r := by
  have hfun : (fun s ↦ simSoundSpeed lam s (simVarX lam t s) (C (simVarX lam t s))) =
      (fun s ↦ simVelocity lam s (simVarX lam t s) (C (simVarX lam t s))) := by
    funext s
    rw [simSoundSpeed_def, simVelocity_def]
  rw [hfun]
  exact hasDerivAt_simVelocity_radius lam hr ht hC

end SelfSimilarAnsatz

/-! ### Coupled Similarity ODEs, Autonomous Phase-Plane ODE, and Radial Euler Reduction -/

section SimilarityODEReduction

/-- Predicate asserting that $(V(x), C(x))$ satisfies the coupled non-autonomous Guderley–Lazarus
similarity ODE system with non-vanishing sonic denominator $D(V(x), C(x)) \ne 0$ on
$S \subseteq \mathbb{R}$. -/
def IsSimilarityODESolutionOn (n γ lam κ : ℝ) (S : Set ℝ) (V C : ℝ → ℝ) : Prop :=
  ∀ x ∈ S,
    simD (V x) (C x) ≠ 0 ∧
      HasDerivAt V (simVectorFieldV n γ lam κ x (V x) (C x)) x ∧
      HasDerivAt C (simVectorFieldC n γ lam κ x (V x) (C x)) x

@[simp, grind =]
theorem isSimilarityODESolutionOn_iff {n γ lam κ : ℝ} {S : Set ℝ} {V C : ℝ → ℝ} :
    IsSimilarityODESolutionOn n γ lam κ S V C ↔
      ∀ x ∈ S,
        simD (V x) (C x) ≠ 0 ∧
          HasDerivAt V (simVectorFieldV n γ lam κ x (V x) (C x)) x ∧
          HasDerivAt C (simVectorFieldC n γ lam κ x (V x) (C x)) x := Iff.rfl

/-- Predicate asserting that $C(v)$ is a trajectory of the reduced autonomous phase-plane ODE
$\frac{dC}{dv} = \frac{F(v, C(v))}{G(v, C(v))}$ with non-vanishing denominator $G(v, C(v)) \ne 0$
on $S \subseteq \mathbb{R}$. -/
def IsAutonomousPhaseTrajectoryOn (n γ lam κ : ℝ) (S : Set ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ v ∈ S,
    simG n γ lam κ v (C v) ≠ 0 ∧
      HasDerivAt C (simF n γ lam κ v (C v) / simG n γ lam κ v (C v)) v

@[simp, grind =]
theorem isAutonomousPhaseTrajectoryOn_iff {n γ lam κ : ℝ} {S : Set ℝ} {C : ℝ → ℝ} :
    IsAutonomousPhaseTrajectoryOn n γ lam κ S C ↔
      ∀ v ∈ S,
        simG n γ lam κ v (C v) ≠ 0 ∧
          HasDerivAt C (simF n γ lam κ v (C v) / simG n γ lam κ v (C v)) v := Iff.rfl

/-- Positive non-vacuity witness for `IsSimilarityODESolutionOn` on $(2, \infty) \subset \mathbb{R}$
with non-constant profiles $V(x) = x$ and $C(x) = 2x$. -/
theorem exists_isSimilarityODESolutionOn :
    ∃ (n γ lam κ : ℝ) (S : Set ℝ) (V C : ℝ → ℝ),
      S.Nonempty ∧ IsSimilarityODESolutionOn n γ lam κ S V C := by
  refine ⟨1, 2, 1, 0, Set.Ioi 2, id, fun x ↦ 2 * x, ⟨3, by norm_num⟩, ?_⟩
  rw [isSimilarityODESolutionOn_iff]
  intro x (hx : 2 < x)
  have hx_ne : x ≠ 0 := by linarith
  have hx1_ne : 1 + x ≠ 0 := by linarith
  have hD : simD x (2 * x) ≠ 0 := by
    rw [simD_def]
    nlinarith
  have hG_eq : simG 1 2 1 0 x (2 * x) = -x * simD x (2 * x) := by
    rw [simG_def, simVStar_def, simD_def]
    ring
  have hF_eq : simF 1 2 1 0 x (2 * x) = -2 * x * simD x (2 * x) := by
    rw [simF_def, simAlpha_def, simK1_def, simK2_def, simK3_def, simD_def]
    field_simp [hx1_ne]
    ring
  have hV_deriv : simVectorFieldV 1 2 1 0 x x (2 * x) = 1 := by
    rw [simVectorFieldV_def, hG_eq, mul_div_cancel_right₀ _ hD]
    field_simp [hx_ne]
  have hC_deriv : simVectorFieldC 1 2 1 0 x x (2 * x) = 2 := by
    rw [simVectorFieldC_def, hF_eq, mul_div_cancel_right₀ _ hD]
    field_simp [hx_ne]
  refine ⟨hD, ?_, ?_⟩
  · dsimp only [id]
    rw [hV_deriv]
    exact hasDerivAt_id x
  · dsimp only [id]
    rw [hC_deriv]
    simpa using (hasDerivAt_id x).const_mul 2

/-- Negative non-tautology witness for `IsSimilarityODESolutionOn` on $\mathbb{R}$. -/
theorem exists_not_isSimilarityODESolutionOn :
    ∃ (n γ lam κ : ℝ) (S : Set ℝ) (V C : ℝ → ℝ),
      ¬ IsSimilarityODESolutionOn n γ lam κ S V C := by
  refine ⟨3, 2, 1, 0, Set.Ioi 0, fun _ ↦ 1, fun _ ↦ 0, ?_⟩
  rw [isSimilarityODESolutionOn_iff]
  intro h
  have h1 := (h 1 (Set.mem_Ioi.mpr zero_lt_one)).2.1
  have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (1 : ℝ) := hasDerivAt_const 1 1
  have heq := hconst.unique h1
  rw [simVectorFieldV_def, simG_def, simD_def, simVStar_def] at heq
  norm_num at heq

/-- Positive non-vacuity witness for `IsAutonomousPhaseTrajectoryOn` on
$(2, \infty) \subset \mathbb{R}$ with non-constant profile $C(v) = 2v$. -/
theorem exists_isAutonomousPhaseTrajectoryOn :
    ∃ (n γ lam κ : ℝ) (S : Set ℝ) (C : ℝ → ℝ),
      S.Nonempty ∧ IsAutonomousPhaseTrajectoryOn n γ lam κ S C := by
  refine ⟨1, 2, 1, 0, Set.Ioi 2, fun v ↦ 2 * v, ⟨3, by norm_num⟩, ?_⟩
  rw [isAutonomousPhaseTrajectoryOn_iff]
  intro v (hv : 2 < v)
  have hv_ne : v ≠ 0 := by linarith
  have hv1_ne : 1 + v ≠ 0 := by linarith
  have hD : simD v (2 * v) ≠ 0 := by
    rw [simD_def]
    nlinarith
  have hG : simG 1 2 1 0 v (2 * v) ≠ 0 := by
    have hG_eq : simG 1 2 1 0 v (2 * v) = -v * simD v (2 * v) := by
      rw [simG_def, simVStar_def, simD_def]
      ring
    rw [hG_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hv_ne) hD
  have hFG : simF 1 2 1 0 v (2 * v) / simG 1 2 1 0 v (2 * v) = 2 := by
    have hF_eq : simF 1 2 1 0 v (2 * v) = 2 * simG 1 2 1 0 v (2 * v) := by
      rw [simF_def, simG_def, simAlpha_def, simVStar_def, simK1_def, simK2_def, simK3_def]
      field_simp [hv1_ne]
      ring
    rw [hF_eq, mul_div_cancel_right₀ 2 hG]
  refine ⟨hG, ?_⟩
  rw [hFG]
  simpa using (hasDerivAt_id v).const_mul 2

/-- Negative non-tautology witness for `IsAutonomousPhaseTrajectoryOn` on $\mathbb{R}$. -/
theorem exists_not_isAutonomousPhaseTrajectoryOn :
    ∃ (n γ lam κ : ℝ) (S : Set ℝ) (C : ℝ → ℝ),
      ¬ IsAutonomousPhaseTrajectoryOn n γ lam κ S C := by
  refine ⟨3, 2, 1, 0, Set.Ioi 0, id, ?_⟩
  rw [isAutonomousPhaseTrajectoryOn_iff]
  intro h
  have h1 := (h 1 (Set.mem_Ioi.mpr zero_lt_one)).2
  have hid : HasDerivAt id 1 (1 : ℝ) := hasDerivAt_id 1
  have heq := hid.unique h1
  rw [simF_def, simG_def, simVStar_def, simAlpha_def, simK1_def, simK2_def, simK3_def] at heq
  norm_num [id] at heq

/-- Reflection symmetry of the coupled similarity ODE system across $x = 0$ and $C = 0$: if
$(V, C)$ solves the similarity ODE system on $S$, then $(x \mapsto V(-x), x \mapsto -C(-x))$ solves
the similarity ODE system on $-S$. -/
theorem isSimilarityODESolutionOn_reflect {n γ lam κ : ℝ} {S : Set ℝ} {V C : ℝ → ℝ}
    (hODE : IsSimilarityODESolutionOn n γ lam κ S V C) :
    IsSimilarityODESolutionOn n γ lam κ (Neg.neg '' S) (fun x ↦ V (-x)) (fun x ↦ -C (-x)) := by
  rw [isSimilarityODESolutionOn_iff] at hODE ⊢
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hD, hV, hC⟩ := hODE y hy
  have hneg : HasDerivAt (fun z : ℝ ↦ -z) (-1) (-y) := (hasDerivAt_id (-y)).neg
  have hV_comp : HasDerivAt (fun z ↦ V (-z))
      (simVectorFieldV n γ lam κ y (V y) (C y) * (-1)) (-y) := by
    have hV' : HasDerivAt V (simVectorFieldV n γ lam κ y (V y) (C y)) (-(-y)) := by
      simpa only [neg_neg] using hV
    exact hV'.comp (-y) hneg
  have hC_comp : HasDerivAt (fun z ↦ -C (-z))
      (-(simVectorFieldC n γ lam κ y (V y) (C y) * (-1))) (-y) := by
    have hC' : HasDerivAt C (simVectorFieldC n γ lam κ y (V y) (C y)) (-(-y)) := by
      simpa only [neg_neg] using hC
    exact (hC'.comp (-y) hneg).neg
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neg_neg, simD_neg_right] using hD
  · refine hV_comp.congr_deriv ?_
    rw [neg_neg, simVectorFieldV_neg_x_neg_C]
    ring
  · refine hC_comp.congr_deriv ?_
    rw [neg_neg, simVectorFieldC_neg_x_neg_C]
    ring

/-- Reflection symmetry of the similarity mass ODE across $x = 0$: if $(R, V)$ satisfies
$\lambda y (1 + V(y)) R'(y) + R(y)(\lambda y V'(y) - (\kappa + n) V(y)) = 0$ at $y = -x$, then
$(\widetilde{R}(s), \widetilde{V}(s)) = (R(-s), V(-s))$ satisfies the identical mass ODE at $x$. -/
theorem simMassODE_reflect {n lam κ x rDeriv vDeriv : ℝ} {R V : ℝ → ℝ}
    (hR : HasDerivAt R rDeriv (-x)) (hV : HasDerivAt V vDeriv (-x))
    (hmass : lam * (-x) * (1 + V (-x)) * rDeriv +
      R (-x) * (lam * (-x) * vDeriv - (κ + n) * V (-x)) = 0) :
    HasDerivAt (fun s ↦ R (-s)) (-rDeriv) x ∧ HasDerivAt (fun s ↦ V (-s)) (-vDeriv) x ∧
      lam * x * (1 + V (-x)) * (-rDeriv) +
        R (-x) * (lam * x * (-vDeriv) - (κ + n) * V (-x)) = 0 := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) x := (hasDerivAt_id x).neg
  refine ⟨(hR.comp x hneg).congr_deriv (by ring), (hV.comp x hneg).congr_deriv (by ring), ?_⟩
  linear_combination hmass

/-- Evaluating `radialMassResidual` on the self-similar ansatz jets at $x = t / r^\lambda$ yields
$\frac{r^\kappa}{\lambda t}\bigl(\lambda x (1 + V) R' + R(\lambda x V' - (\kappa + n)V)\bigr)$. -/
theorem radialMassResidual_simAnsatz {n lam κ t r rx vx rDeriv vDeriv : ℝ}
    (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r) :
    radialMassResidual (simM n) r (simDensity κ r rx)
      (simVelocity lam r (simVarX lam t r) vx)
      (r ^ (κ - lam) * rDeriv)
      (r ^ (κ - 1) * (κ * rx - lam * simVarX lam t r * rDeriv))
      ((lam * simVarX lam t r * vDeriv - vx) / (lam * t)) =
      (r ^ κ / (lam * t)) *
        (lam * simVarX lam t r * (1 + vx) * rDeriv +
          rx * (lam * simVarX lam t r * vDeriv - (κ + n) * vx)) := by
  rw [simVelocity_simVarX_eq lam hr ht, radialMassResidual_def, simDensity_def, simM_def,
    simVarX_def]
  have hrκlam : r ^ (κ - lam) = r ^ κ / r ^ lam := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le, div_eq_mul_inv]
  have hrκ1 : r ^ (κ - 1) = r ^ κ / r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, div_eq_mul_inv]
  have hrlam : r ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr lam).ne'
  rw [hrκlam, hrκ1]
  field_simp [hlam, ht, hr.ne', hrlam]
  ring

/-- Evaluating `radialSoundSpeedResidual` on the self-similar ansatz jets at $x = t / r^\lambda$
yields
$\frac{r}{\lambda^2 t^2}\bigl(-\lambda x(1 + V) C' - \frac{\gamma - 1}{2} C \lambda x V' +
C(\lambda + (1 + \frac{n(\gamma - 1)}{2})V)\bigr)$. -/
theorem radialSoundSpeedResidual_simAnsatz {n γ lam t r vx cx vDeriv cDeriv : ℝ}
    (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r) :
    radialSoundSpeedResidual (simM n) γ r
      (simVelocity lam r (simVarX lam t r) vx)
      (simSoundSpeed lam r (simVarX lam t r) cx)
      (r / (lam * t ^ 2) * (cx - simVarX lam t r * cDeriv))
      ((lam * simVarX lam t r * cDeriv - cx) / (lam * t))
      ((lam * simVarX lam t r * vDeriv - vx) / (lam * t)) =
      (r / (lam ^ 2 * t ^ 2)) *
        (-lam * simVarX lam t r * (1 + vx) * cDeriv -
          (γ - 1) / 2 * cx * (lam * simVarX lam t r * vDeriv) +
          cx * (lam + (1 + n * (γ - 1) / 2) * vx)) := by
  rw [simVelocity_simVarX_eq lam hr ht, simSoundSpeed_simVarX_eq lam hr ht,
    radialSoundSpeedResidual_def, simM_def]
  field_simp [hlam, ht, hr.ne']
  ring

/-- Evaluating `radialMomentumResidual` on the self-similar ansatz jets at $x = t / r^\lambda$
yields
$\frac{r}{\gamma \lambda^2 t^2 R}\bigl(R \gamma (-\lambda x(1 + V) V' + V(\lambda + V)) +
C^2(\kappa R - \lambda x R') - 2 R C (\lambda x C' - C)\bigr)$. -/
theorem radialMomentumResidual_simAnsatz {γ lam κ t r rx vx cx rDeriv vDeriv cDeriv : ℝ}
    (hγ : γ ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r) (hrx : rx ≠ 0) :
    radialMomentumResidual γ (simDensity κ r rx)
      (simVelocity lam r (simVarX lam t r) vx)
      (simSoundSpeed lam r (simVarX lam t r) cx)
      (r / (lam * t ^ 2) * (vx - simVarX lam t r * vDeriv))
      ((lam * simVarX lam t r * vDeriv - vx) / (lam * t))
      (r ^ (κ - 1) * (κ * rx - lam * simVarX lam t r * rDeriv))
      ((lam * simVarX lam t r * cDeriv - cx) / (lam * t)) =
      (r / (γ * lam ^ 2 * t ^ 2 * rx)) *
        (rx * γ * (-lam * simVarX lam t r * (1 + vx) * vDeriv + vx * (lam + vx)) +
          cx ^ 2 * (κ * rx - lam * simVarX lam t r * rDeriv) -
          2 * rx * cx * (lam * simVarX lam t r * cDeriv - cx)) := by
  rw [simVelocity_simVarX_eq lam hr ht, simSoundSpeed_simVarX_eq lam hr ht,
    radialMomentumResidual_def, simDensity_def]
  have hrκ1 : r ^ (κ - 1) = r ^ κ / r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, div_eq_mul_inv]
  have hrκ : r ^ κ ≠ 0 := (Real.rpow_pos_of_pos hr κ).ne'
  rw [hrκ1]
  field_simp [hγ, hlam, ht, hr.ne', hrκ, hrx]
  ring

/-- Evaluating `radialMassResidual` on the actual `deriv` partial derivatives of the self-similar
ansatz at $(t, r)$ ($t \ne 0$, $r > 0$, $\lambda \ne 0$) yields the similarity mass ODE
expression. -/
theorem radialMassResidual_deriv_simAnsatz {n lam κ t r rDeriv vDeriv : ℝ} {R V : ℝ → ℝ}
    (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hR : HasDerivAt R rDeriv (simVarX lam t r))
    (hV : HasDerivAt V vDeriv (simVarX lam t r)) :
    radialMassResidual (simM n) r
      (simDensity κ r (R (simVarX lam t r)))
      (simVelocity lam r (simVarX lam t r) (V (simVarX lam t r)))
      (deriv (fun s ↦ simDensity κ r (R (simVarX lam s r))) t)
      (deriv (fun s ↦ simDensity κ s (R (simVarX lam t s))) r)
      (deriv (fun s ↦ simVelocity lam s (simVarX lam t s) (V (simVarX lam t s))) r) =
      (r ^ κ / (lam * t)) *
        (lam * simVarX lam t r * (1 + V (simVarX lam t r)) * rDeriv +
          R (simVarX lam t r) * (lam * simVarX lam t r * vDeriv -
            (κ + n) * V (simVarX lam t r))) := by
  rw [(hasDerivAt_simDensity_time lam κ t hr hR).deriv,
    (hasDerivAt_simDensity_radius lam κ t hr hR).deriv,
    (hasDerivAt_simVelocity_radius lam hr ht hV).deriv]
  exact radialMassResidual_simAnsatz hlam ht hr

/-- Evaluating `radialSoundSpeedResidual` on the actual `deriv` partial derivatives of the
self-similar ansatz at $(t, r)$ ($t \ne 0$, $r > 0$, $\lambda \ne 0$) yields the similarity
sound-speed ODE expression. -/
theorem radialSoundSpeedResidual_deriv_simAnsatz {n γ lam t r vDeriv cDeriv : ℝ} {V C : ℝ → ℝ}
    (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hV : HasDerivAt V vDeriv (simVarX lam t r))
    (hC : HasDerivAt C cDeriv (simVarX lam t r)) :
    radialSoundSpeedResidual (simM n) γ r
      (simVelocity lam r (simVarX lam t r) (V (simVarX lam t r)))
      (simSoundSpeed lam r (simVarX lam t r) (C (simVarX lam t r)))
      (deriv (fun s ↦ simSoundSpeed lam r (simVarX lam s r) (C (simVarX lam s r))) t)
      (deriv (fun s ↦ simSoundSpeed lam s (simVarX lam t s) (C (simVarX lam t s))) r)
      (deriv (fun s ↦ simVelocity lam s (simVarX lam t s) (V (simVarX lam t s))) r) =
      (r / (lam ^ 2 * t ^ 2)) *
        (-lam * simVarX lam t r * (1 + V (simVarX lam t r)) * cDeriv -
          (γ - 1) / 2 * C (simVarX lam t r) * (lam * simVarX lam t r * vDeriv) +
          C (simVarX lam t r) * (lam + (1 + n * (γ - 1) / 2) * V (simVarX lam t r))) := by
  rw [(hasDerivAt_simSoundSpeed_time lam hr ht hC).deriv,
    (hasDerivAt_simSoundSpeed_radius lam hr ht hC).deriv,
    (hasDerivAt_simVelocity_radius lam hr ht hV).deriv]
  exact radialSoundSpeedResidual_simAnsatz hlam ht hr

/-- Evaluating `radialMomentumResidual` on the actual `deriv` partial derivatives of the
self-similar ansatz at $(t, r)$ ($t \ne 0$, $r > 0$, $\lambda \ne 0$, $\gamma \ne 0$, $R(x) \ne 0$)
yields the similarity momentum ODE expression. -/
theorem radialMomentumResidual_deriv_simAnsatz
    {γ lam κ t r rDeriv vDeriv cDeriv : ℝ} {R V C : ℝ → ℝ}
    (hγ : γ ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hrx : R (simVarX lam t r) ≠ 0)
    (hR : HasDerivAt R rDeriv (simVarX lam t r))
    (hV : HasDerivAt V vDeriv (simVarX lam t r))
    (hC : HasDerivAt C cDeriv (simVarX lam t r)) :
    radialMomentumResidual γ
      (simDensity κ r (R (simVarX lam t r)))
      (simVelocity lam r (simVarX lam t r) (V (simVarX lam t r)))
      (simSoundSpeed lam r (simVarX lam t r) (C (simVarX lam t r)))
      (deriv (fun s ↦ simVelocity lam r (simVarX lam s r) (V (simVarX lam s r))) t)
      (deriv (fun s ↦ simVelocity lam s (simVarX lam t s) (V (simVarX lam t s))) r)
      (deriv (fun s ↦ simDensity κ s (R (simVarX lam t s))) r)
      (deriv (fun s ↦ simSoundSpeed lam s (simVarX lam t s) (C (simVarX lam t s))) r) =
      (r / (γ * lam ^ 2 * t ^ 2 * R (simVarX lam t r))) *
        (R (simVarX lam t r) * γ *
          (-lam * simVarX lam t r * (1 + V (simVarX lam t r)) * vDeriv +
            V (simVarX lam t r) * (lam + V (simVarX lam t r))) +
          C (simVarX lam t r) ^ 2 *
            (κ * R (simVarX lam t r) - lam * simVarX lam t r * rDeriv) -
          2 * R (simVarX lam t r) * C (simVarX lam t r) *
            (lam * simVarX lam t r * cDeriv - C (simVarX lam t r))) := by
  rw [(hasDerivAt_simVelocity_time lam hr ht hV).deriv,
    (hasDerivAt_simVelocity_radius lam hr ht hV).deriv,
    (hasDerivAt_simDensity_radius lam κ t hr hR).deriv,
    (hasDerivAt_simSoundSpeed_radius lam hr ht hC).deriv]
  exact radialMomentumResidual_simAnsatz hγ hlam ht hr hrx

/-- Forward PDE-to-ODE elimination (jet level): if the self-similar ansatz jets solve
`IsRadialEulerSolution` at $(t, r)$ with $n \ne 0$, $\gamma \ne 0$, $\lambda \ne 0$, $t \ne 0$,
$r > 0$, $R \ne 0$, and $1 + V \ne 0$, then $(R, V, C)$ and $(R', V', C')$ satisfy the coupled
similarity mass, velocity, and sound-speed ODEs at $x = t / r^\lambda$. -/
theorem simODE_of_isRadialEulerSolution_simAnsatz
    {n γ lam κ t r rx vx cx rDeriv vDeriv cDeriv : ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hrx : rx ≠ 0) (hV1 : 1 + vx ≠ 0)
    (hEuler : IsRadialEulerSolution (simM n) γ r (simDensity κ r rx)
      (simVelocity lam r (simVarX lam t r) vx) (simSoundSpeed lam r (simVarX lam t r) cx)
      (r ^ (κ - lam) * rDeriv) (r ^ (κ - 1) * (κ * rx - lam * simVarX lam t r * rDeriv))
      (r / (lam * t ^ 2) * (vx - simVarX lam t r * vDeriv))
      ((lam * simVarX lam t r * vDeriv - vx) / (lam * t))
      (r / (lam * t ^ 2) * (cx - simVarX lam t r * cDeriv))
      ((lam * simVarX lam t r * cDeriv - cx) / (lam * t))) :
    lam * simVarX lam t r * (1 + vx) * rDeriv +
        rx * (lam * simVarX lam t r * vDeriv - (κ + n) * vx) = 0 ∧
      lam * simVarX lam t r * simD vx cx * vDeriv = -simG n γ lam κ vx cx ∧
      lam * simVarX lam t r * simD vx cx * cDeriv = -simF n γ lam κ vx cx := by
  obtain ⟨hm, hp, hc⟩ := (isRadialEulerSolution_iff ..).mp hEuler
  rw [radialMassResidual_simAnsatz hlam ht hr] at hm
  rw [radialMomentumResidual_simAnsatz hγ hlam ht hr hrx] at hp
  rw [radialSoundSpeedResidual_simAnsatz hlam ht hr] at hc
  have hbm : lam * simVarX lam t r * (1 + vx) * rDeriv +
      rx * (lam * simVarX lam t r * vDeriv - (κ + n) * vx) = 0 :=
    (mul_eq_zero.mp hm).resolve_left
      (div_ne_zero (Real.rpow_pos_of_pos hr κ).ne' (mul_ne_zero hlam ht))
  have hbp : rx * γ * (-lam * simVarX lam t r * (1 + vx) * vDeriv + vx * (lam + vx)) +
      cx ^ 2 * (κ * rx - lam * simVarX lam t r * rDeriv) -
      2 * rx * cx * (lam * simVarX lam t r * cDeriv - cx) = 0 :=
    (mul_eq_zero.mp hp).resolve_left
      (div_ne_zero hr.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero hγ (pow_ne_zero 2 hlam))
        (pow_ne_zero 2 ht)) hrx))
  have hbc : -lam * simVarX lam t r * (1 + vx) * cDeriv -
      (γ - 1) / 2 * cx * (lam * simVarX lam t r * vDeriv) +
      cx * (lam + (1 + n * (γ - 1) / 2) * vx) = 0 :=
    (mul_eq_zero.mp hc).resolve_left
      (div_ne_zero hr.ne' (mul_ne_zero (pow_ne_zero 2 hlam) (pow_ne_zero 2 ht)))
  have hv_elim : lam * simVarX lam t r * simD vx cx * vDeriv + simG n γ lam κ vx cx = 0 := by
    have hid : rx * γ * (lam * simVarX lam t r * simD vx cx * vDeriv + simG n γ lam κ vx cx) =
        -(1 + vx) * (rx * γ * (-lam * simVarX lam t r * (1 + vx) * vDeriv + vx * (lam + vx)) +
          cx ^ 2 * (κ * rx - lam * simVarX lam t r * rDeriv) -
          2 * rx * cx * (lam * simVarX lam t r * cDeriv - cx)) +
        2 * rx * cx * (-lam * simVarX lam t r * (1 + vx) * cDeriv -
          (γ - 1) / 2 * cx * (lam * simVarX lam t r * vDeriv) +
          cx * (lam + (1 + n * (γ - 1) / 2) * vx)) -
        cx ^ 2 * (lam * simVarX lam t r * (1 + vx) * rDeriv +
          rx * (lam * simVarX lam t r * vDeriv - (κ + n) * vx)) := by
      rw [simD_def, simG_def, simVStar_def]; field_simp [hn, hγ]; ring
    rw [hbp, hbc, hbm] at hid
    exact (mul_eq_zero.mp (by linear_combination hid)).resolve_left (mul_ne_zero hrx hγ)
  have hc_elim : lam * simVarX lam t r * simD vx cx * cDeriv + simF n γ lam κ vx cx = 0 := by
    have hid : (1 + vx) * (lam * simVarX lam t r * simD vx cx * cDeriv + simF n γ lam κ vx cx) =
        -simD vx cx * (-lam * simVarX lam t r * (1 + vx) * cDeriv -
          (γ - 1) / 2 * cx * (lam * simVarX lam t r * vDeriv) +
          cx * (lam + (1 + n * (γ - 1) / 2) * vx)) -
        (γ - 1) / 2 * cx *
          (lam * simVarX lam t r * simD vx cx * vDeriv + simG n γ lam κ vx cx) := by
      rw [simF_eq_linear_comb_simG_simD hn hγ hV1]; field_simp [hV1]; ring
    rw [hbc, hv_elim] at hid
    exact (mul_eq_zero.mp (by linear_combination hid)).resolve_left hV1
  exact ⟨hbm, by linarith, by linarith⟩

/-- Forward PDE-to-ODE elimination (`deriv` level): if the self-similar fields with their actual
`deriv` time and radial partial derivatives solve `IsRadialEulerSolution` at $(t, r)$, then
$(R, V, C)$ satisfy the coupled similarity mass, velocity, and sound-speed ODEs at
$x = t / r^\lambda$. -/
theorem simODE_of_isRadialEulerSolution_deriv_simAnsatz
    {n γ lam κ t r rDeriv vDeriv cDeriv : ℝ} {R V C : ℝ → ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hrx : R (simVarX lam t r) ≠ 0) (hV1 : 1 + V (simVarX lam t r) ≠ 0)
    (hR : HasDerivAt R rDeriv (simVarX lam t r))
    (hV : HasDerivAt V vDeriv (simVarX lam t r))
    (hC : HasDerivAt C cDeriv (simVarX lam t r))
    (hEuler : IsRadialEulerSolution (simM n) γ r
      (simDensity κ r (R (simVarX lam t r)))
      (simVelocity lam r (simVarX lam t r) (V (simVarX lam t r)))
      (simSoundSpeed lam r (simVarX lam t r) (C (simVarX lam t r)))
      (deriv (fun s ↦ simDensity κ r (R (simVarX lam s r))) t)
      (deriv (fun s ↦ simDensity κ s (R (simVarX lam t s))) r)
      (deriv (fun s ↦ simVelocity lam r (simVarX lam s r) (V (simVarX lam s r))) t)
      (deriv (fun s ↦ simVelocity lam s (simVarX lam t s) (V (simVarX lam t s))) r)
      (deriv (fun s ↦ simSoundSpeed lam r (simVarX lam s r) (C (simVarX lam s r))) t)
      (deriv (fun s ↦ simSoundSpeed lam s (simVarX lam t s) (C (simVarX lam t s))) r)) :
    lam * simVarX lam t r * (1 + V (simVarX lam t r)) * rDeriv +
        R (simVarX lam t r) * (lam * simVarX lam t r * vDeriv -
          (κ + n) * V (simVarX lam t r)) = 0 ∧
      lam * simVarX lam t r * simD (V (simVarX lam t r)) (C (simVarX lam t r)) * vDeriv =
        -simG n γ lam κ (V (simVarX lam t r)) (C (simVarX lam t r)) ∧
      lam * simVarX lam t r * simD (V (simVarX lam t r)) (C (simVarX lam t r)) * cDeriv =
        -simF n γ lam κ (V (simVarX lam t r)) (C (simVarX lam t r)) := by
  rw [(hasDerivAt_simDensity_time lam κ t hr hR).deriv,
    (hasDerivAt_simDensity_radius lam κ t hr hR).deriv,
    (hasDerivAt_simVelocity_time lam hr ht hV).deriv,
    (hasDerivAt_simVelocity_radius lam hr ht hV).deriv,
    (hasDerivAt_simSoundSpeed_time lam hr ht hC).deriv,
    (hasDerivAt_simSoundSpeed_radius lam hr ht hC).deriv] at hEuler
  exact simODE_of_isRadialEulerSolution_simAnsatz hn hγ hlam ht hr hrx hV1 hEuler

/-- If $(V, C)$ solves `IsSimilarityODESolutionOn` at $x = t / r^\lambda$ with $1 + V(x) \ne 0$,
and $(R, R')$ satisfies the similarity mass ODE
$\lambda x (1 + V) R' + R(\lambda x V' - (\kappa + n)V) = 0$, then the self-similar ansatz jets
satisfy `IsRadialEulerSolution`. -/
theorem isRadialEulerSolution_simAnsatz_of_isSimilarityODESolutionOn
    {n γ lam κ t r rx rDeriv vDeriv cDeriv : ℝ} {S : Set ℝ} {V C : ℝ → ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hrx : rx ≠ 0) (hx : simVarX lam t r ∈ S)
    (hODE : IsSimilarityODESolutionOn n γ lam κ S V C)
    (hV : HasDerivAt V vDeriv (simVarX lam t r))
    (hC : HasDerivAt C cDeriv (simVarX lam t r))
    (hV1 : 1 + V (simVarX lam t r) ≠ 0)
    (hmass_ode : lam * simVarX lam t r * (1 + V (simVarX lam t r)) * rDeriv +
      rx * (lam * simVarX lam t r * vDeriv - (κ + n) * V (simVarX lam t r)) = 0) :
    IsRadialEulerSolution (simM n) γ r (simDensity κ r rx)
      (simVelocity lam r (simVarX lam t r) (V (simVarX lam t r)))
      (simSoundSpeed lam r (simVarX lam t r) (C (simVarX lam t r)))
      (r ^ (κ - lam) * rDeriv)
      (r ^ (κ - 1) * (κ * rx - lam * simVarX lam t r * rDeriv))
      (r / (lam * t ^ 2) * (V (simVarX lam t r) - simVarX lam t r * vDeriv))
      ((lam * simVarX lam t r * vDeriv - V (simVarX lam t r)) / (lam * t))
      (r / (lam * t ^ 2) * (C (simVarX lam t r) - simVarX lam t r * cDeriv))
      ((lam * simVarX lam t r * cDeriv - C (simVarX lam t r)) / (lam * t)) := by
  obtain ⟨hD, hV_ode, hC_ode⟩ := hODE (simVarX lam t r) hx
  have hv_eq : vDeriv = simVectorFieldV n γ lam κ (simVarX lam t r)
      (V (simVarX lam t r)) (C (simVarX lam t r)) := hV.unique hV_ode
  have hc_eq : cDeriv = simVectorFieldC n γ lam κ (simVarX lam t r)
      (V (simVarX lam t r)) (C (simVarX lam t r)) := hC.unique hC_ode
  have hx_ne : simVarX lam t r ≠ 0 := by
    rw [simVarX_def]
    exact div_ne_zero ht (Real.rpow_pos_of_pos hr lam).ne'
  rw [isRadialEulerSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [radialMassResidual_simAnsatz hlam ht hr, hmass_ode, mul_zero]
  · rw [radialMomentumResidual_simAnsatz hγ hlam ht hr hrx]
    have hrDeriv : lam * simVarX lam t r * rDeriv =
        -rx * (lam * simVarX lam t r * vDeriv - (κ + n) * V (simVarX lam t r)) /
          (1 + V (simVarX lam t r)) :=
      eq_div_of_mul_eq hV1 (by linear_combination hmass_ode)
    rw [hrDeriv, hv_eq, hc_eq, simVectorFieldV_def, simVectorFieldC_def,
      simF_eq_linear_comb_simG_simD hn hγ hV1]
    set x := simVarX lam t r
    set vx := V x
    set cx := C x
    have hstep : (r / (γ * lam ^ 2 * t ^ 2 * rx)) *
        (rx * γ * (-lam * x * (1 + vx) *
          (-(1 / (lam * x)) * (simG n γ lam κ vx cx / simD vx cx)) + vx * (lam + vx)) +
        cx ^ 2 * (κ * rx - -rx * (lam * x *
          (-(1 / (lam * x)) * (simG n γ lam κ vx cx / simD vx cx)) - (κ + n) * vx) / (1 + vx)) -
        2 * rx * cx * (lam * x *
          (-(1 / (lam * x)) *
            ((-((γ - 1) / 2) * (cx / (1 + vx)) * simG n γ lam κ vx cx -
              (cx / (1 + vx)) * ((1 + n / 2 * (γ - 1)) * vx + lam) * simD vx cx) /
              simD vx cx)) - cx)) =
        (r / (lam ^ 2 * t ^ 2 * (1 + vx) * simD vx cx)) *
          (simG n γ lam κ vx cx * ((1 + vx) ^ 2 - cx ^ 2 - simD vx cx) +
            simD vx cx * (simG n γ lam κ vx cx -
              (n * cx ^ 2 * (vx - (κ - 2 * (lam - 1)) / (n * γ)) -
                vx * (1 + vx) * (lam + vx)))) := by
      field_simp [hn, hγ, hlam, ht, hx_ne, hD, hV1, hrx]
      ring
    rw [hstep, simD_def, simG_def, simVStar_def]
    ring
  · rw [radialSoundSpeedResidual_simAnsatz hlam ht hr, hv_eq, hc_eq,
      simVectorFieldV_def, simVectorFieldC_def, simF_eq_linear_comb_simG_simD hn hγ hV1]
    field_simp [hlam, hx_ne, hD, hV1]
    ring

/-- If $(V, C)$ solves `IsSimilarityODESolutionOn` at $x = t / r^\lambda$ with $1 + V(x) \ne 0$,
and $R$ has derivative $R'(x)$ satisfying the similarity mass ODE, then the spacetime self-similar
fields with their actual `deriv` time and radial partial derivatives satisfy
`IsRadialEulerSolution`. -/
theorem isRadialEulerSolution_deriv_simAnsatz_of_isSimilarityODESolutionOn
    {n γ lam κ t r rDeriv vDeriv cDeriv : ℝ} {S : Set ℝ} {R V C : ℝ → ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (hr : 0 < r)
    (hrx : R (simVarX lam t r) ≠ 0) (hx : simVarX lam t r ∈ S)
    (hODE : IsSimilarityODESolutionOn n γ lam κ S V C)
    (hR : HasDerivAt R rDeriv (simVarX lam t r))
    (hV : HasDerivAt V vDeriv (simVarX lam t r))
    (hC : HasDerivAt C cDeriv (simVarX lam t r))
    (hV1 : 1 + V (simVarX lam t r) ≠ 0)
    (hmass_ode : lam * simVarX lam t r * (1 + V (simVarX lam t r)) * rDeriv +
      R (simVarX lam t r) * (lam * simVarX lam t r * vDeriv -
        (κ + n) * V (simVarX lam t r)) = 0) :
    IsRadialEulerSolution (simM n) γ r
      (simDensity κ r (R (simVarX lam t r)))
      (simVelocity lam r (simVarX lam t r) (V (simVarX lam t r)))
      (simSoundSpeed lam r (simVarX lam t r) (C (simVarX lam t r)))
      (deriv (fun s ↦ simDensity κ r (R (simVarX lam s r))) t)
      (deriv (fun s ↦ simDensity κ s (R (simVarX lam t s))) r)
      (deriv (fun s ↦ simVelocity lam r (simVarX lam s r) (V (simVarX lam s r))) t)
      (deriv (fun s ↦ simVelocity lam s (simVarX lam t s) (V (simVarX lam t s))) r)
      (deriv (fun s ↦ simSoundSpeed lam r (simVarX lam s r) (C (simVarX lam s r))) t)
      (deriv (fun s ↦ simSoundSpeed lam s (simVarX lam t s) (C (simVarX lam t s))) r) := by
  rw [(hasDerivAt_simDensity_time lam κ t hr hR).deriv,
    (hasDerivAt_simDensity_radius lam κ t hr hR).deriv,
    (hasDerivAt_simVelocity_time lam hr ht hV).deriv,
    (hasDerivAt_simVelocity_radius lam hr ht hV).deriv,
    (hasDerivAt_simSoundSpeed_time lam hr ht hC).deriv,
    (hasDerivAt_simSoundSpeed_radius lam hr ht hC).deriv]
  exact isRadialEulerSolution_simAnsatz_of_isSimilarityODESolutionOn
    hn hγ hlam ht hr hrx hx hODE hV hC hV1 hmass_ode

/-- Forward elimination: along any solution $(V, C)$ of `IsSimilarityODESolutionOn` on $S$, the
derivatives $V'(x)$ and $C'(x)$ satisfy $G(V(x), C(x)) C'(x) = F(V(x), C(x)) V'(x)$. -/
theorem simG_mul_deriv_C_eq_simF_mul_deriv_V_of_isSimilarityODESolutionOn
    {n γ lam κ x vDeriv cDeriv : ℝ} {S : Set ℝ} {V C : ℝ → ℝ}
    (hODE : IsSimilarityODESolutionOn n γ lam κ S V C) (hx : x ∈ S)
    (hV : HasDerivAt V vDeriv x) (hC : HasDerivAt C cDeriv x) :
    simG n γ lam κ (V x) (C x) * cDeriv = simF n γ lam κ (V x) (C x) * vDeriv := by
  obtain ⟨-, hV', hC'⟩ := hODE x hx
  rw [hV.unique hV', hC.unique hC', simVectorFieldV_def, simVectorFieldC_def]
  ring

/-- Backward lifting: given an autonomous phase-plane trajectory $C_{\mathrm{phase}}$ on $V '' S$
and a velocity profile $V$ solving the $V$-ODE with $D(V(x), C_{\mathrm{phase}}(V(x))) \ne 0$ on
$S$, the pair $(V, C_{\mathrm{phase}} \circ V)$ solves `IsSimilarityODESolutionOn` on $S$. -/
theorem isSimilarityODESolutionOn_of_isAutonomousPhaseTrajectoryOn
    {n γ lam κ : ℝ} {S : Set ℝ} {V CPhase : ℝ → ℝ}
    (hPhase : IsAutonomousPhaseTrajectoryOn n γ lam κ (V '' S) CPhase)
    (hD : ∀ x ∈ S, simD (V x) (CPhase (V x)) ≠ 0)
    (hV : ∀ x ∈ S, HasDerivAt V (simVectorFieldV n γ lam κ x (V x) (CPhase (V x))) x) :
    IsSimilarityODESolutionOn n γ lam κ S V (fun x ↦ CPhase (V x)) := by
  intro x hx
  obtain ⟨hG_ne, hC_phase⟩ := hPhase (V x) (Set.mem_image_of_mem V hx)
  refine ⟨hD x hx, hV x hx, ?_⟩
  refine (hC_phase.comp x (hV x hx)).congr_deriv ?_
  rw [simVectorFieldV_def, simVectorFieldC_def]
  field_simp [hG_ne]

/-- Critical-line crossing admissibility: whenever the similarity ODE relations
$\lambda x D(V, C) V' = -G(V, C)$ and $\lambda x D(V, C) C' = -F(V, C)$ hold at a point on a
critical line $D(V, C) = 0$, the point $(V, C)$ must be an equilibrium `IsSimEquilibrium`. -/
theorem isSimEquilibrium_of_simD_eq_zero {n γ lam κ x V C vDeriv cDeriv : ℝ}
    (hD : simD V C = 0)
    (hV : lam * x * simD V C * vDeriv = -simG n γ lam κ V C)
    (hC : lam * x * simD V C * cDeriv = -simF n γ lam κ V C) :
    IsSimEquilibrium n γ lam κ V C := by
  rw [hD, mul_zero, zero_mul, eq_comm, neg_eq_zero] at hV hC
  rw [isSimEquilibrium_iff]
  exact ⟨hC, hV⟩

end SimilarityODEReduction

/-! ### Exact Entropy First Integral and Isentropic Reduction -/

section EntropyIntegral

/-- The self-similar entropy first-integral factor
$(C / x)^2 R^{1 - \gamma} (R |1 + V|)^q$, where
$q = \frac{\kappa(\gamma - 1) + 2(\lambda - 1)}{\kappa + n}$. -/
def entropyIntegralFactor (n γ lam κ x V C R : ℝ) : ℝ :=
  (C / x) ^ 2 * R ^ (1 - γ) * (R * |1 + V|) ^ simQExp n γ lam κ

theorem entropyIntegralFactor_def (n γ lam κ x V C R : ℝ) :
    entropyIntegralFactor n γ lam κ x V C R =
      (C / x) ^ 2 * R ^ (1 - γ) * (R * |1 + V|) ^ simQExp n γ lam κ := rfl

/-- The reduced isentropic entropy factor $(C / x)^2 R^{1 - \gamma}$. -/
def isentropicEntropyFactor (γ x C R : ℝ) : ℝ :=
  (C / x) ^ 2 * R ^ (1 - γ)

theorem isentropicEntropyFactor_def (γ x C R : ℝ) :
    isentropicEntropyFactor γ x C R = (C / x) ^ 2 * R ^ (1 - γ) := rfl

/-- Whenever $x \ne 0$, $C \ne 0$, $R > 0$, and $1 + V \ne 0$, the entropy integral factor is
strictly positive. -/
theorem entropyIntegralFactor_pos {n γ lam κ x V C R : ℝ}
    (hx : x ≠ 0) (hC : C ≠ 0) (hR : 0 < R) (hV : 1 + V ≠ 0) :
    0 < entropyIntegralFactor n γ lam κ x V C R := by
  rw [entropyIntegralFactor_def]
  have h1 : 0 < (C / x) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hC hx)
  have h2 : 0 < R ^ (1 - γ) := Real.rpow_pos_of_pos hR (1 - γ)
  have h3 : 0 < (R * |1 + V|) ^ simQExp n γ lam κ :=
    Real.rpow_pos_of_pos (mul_pos hR (abs_pos.mpr hV)) (simQExp n γ lam κ)
  positivity

/-- At the isentropic density exponent $\kappa = \hat\kappa$ (with $\gamma \ne 1$),
`entropyIntegralFactor` reduces to `isentropicEntropyFactor`. -/
@[simp]
theorem entropyIntegralFactor_isentropicKappa {n γ lam x V C R : ℝ} (hγ1 : γ ≠ 1) :
    entropyIntegralFactor n γ lam (isentropicKappa γ lam) x V C R =
      isentropicEntropyFactor γ x C R := by
  rw [entropyIntegralFactor_def, isentropicEntropyFactor_def,
    simQExp_isentropicKappa n γ lam hγ1, Real.rpow_zero, mul_one]

/-- Exact derivative vanishing of the entropy first integral: if $R, V, C$ have derivatives at
$x \ne 0$ with $R(x) > 0$, $C(x) \ne 0$, $1 + V(x) \ne 0$, $\lambda \ne 0$, and $\kappa + n \ne 0$
satisfying the similarity mass and sound-speed ODEs, then
$y \mapsto (C(y) / y)^2 R(y)^{1 - \gamma} (R(y) |1 + V(y)|)^q$ has zero derivative at $x$. -/
theorem hasDerivAt_entropyIntegralFactor_zero
    {n γ lam κ x rDeriv vDeriv cDeriv : ℝ} {R V C : ℝ → ℝ}
    (hlam : lam ≠ 0) (hκn : κ + n ≠ 0) (hx : x ≠ 0)
    (hRx : 0 < R x) (hCx : C x ≠ 0) (hVx : 1 + V x ≠ 0)
    (hR : HasDerivAt R rDeriv x) (hV : HasDerivAt V vDeriv x) (hC : HasDerivAt C cDeriv x)
    (hmass_ode : lam * x * (1 + V x) * rDeriv +
      R x * (lam * x * vDeriv - (κ + n) * V x) = 0)
    (hsound_ode : -lam * x * (1 + V x) * cDeriv -
      (γ - 1) / 2 * C x * (lam * x * vDeriv) +
      C x * (lam + (1 + n * (γ - 1) / 2) * V x) = 0) :
    HasDerivAt (fun y ↦ entropyIntegralFactor n γ lam κ y (V y) (C y) (R y)) 0 x := by
  simp only [entropyIntegralFactor_def]
  have hf1 : HasDerivAt (fun y ↦ (C y / y) ^ 2)
      ((C x / x) ^ 2 * (2 * (x * cDeriv - C x) / (x * C x))) x := by
    refine ((hC.div (hasDerivAt_id' x) hx).pow 2).congr_deriv ?_
    dsimp only [Pi.div_apply]
    push_cast
    field_simp [hx, hCx]
  have hf2 : HasDerivAt (fun y ↦ R y ^ (1 - γ))
      (R x ^ (1 - γ) * ((1 - γ) * rDeriv / R x)) x := by
    refine (hR.rpow_const (p := 1 - γ) (Or.inl hRx.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hRx.ne']
    ring
  have h1V : HasDerivAt (fun y ↦ 1 + V y) vDeriv x := by
    simpa using hV.const_add 1
  have habs : HasDerivAt (fun y ↦ |1 + V y|) (|1 + V x| * (vDeriv / (1 + V x))) x := by
    rcases lt_or_gt_of_ne hVx with hneg | hpos
    · have h_ev : ∀ᶠ y in nhds x, 1 + V y < 0 := h1V.continuousAt.tendsto (gt_mem_nhds hneg)
      have h_congr : Filter.EventuallyEq (nhds x) (fun y ↦ |1 + V y|) (fun y ↦ -(1 + V y)) := by
        filter_upwards [h_ev] with y hy
        exact abs_of_neg hy
      refine (h1V.neg.congr_of_eventuallyEq h_congr).congr_deriv ?_
      rw [abs_of_neg hneg]
      field_simp [hVx]
    · have h_ev : ∀ᶠ y in nhds x, 0 < 1 + V y := h1V.continuousAt.tendsto (lt_mem_nhds hpos)
      have h_congr : Filter.EventuallyEq (nhds x) (fun y ↦ |1 + V y|) (fun y ↦ 1 + V y) := by
        filter_upwards [h_ev] with y hy
        exact abs_of_pos hy
      refine (h1V.congr_of_eventuallyEq h_congr).congr_deriv ?_
      rw [abs_of_pos hpos]
      field_simp [hVx]
  have hprod_inner : HasDerivAt (fun y ↦ R y * |1 + V y|)
      ((R x * |1 + V x|) * (rDeriv / R x + vDeriv / (1 + V x))) x := by
    refine (hR.mul habs).congr_deriv ?_
    field_simp [hRx.ne', hVx]
  have hprod_pos : 0 < R x * |1 + V x| := mul_pos hRx (abs_pos.mpr hVx)
  have hf3 : HasDerivAt (fun y ↦ (R y * |1 + V y|) ^ simQExp n γ lam κ)
      ((R x * |1 + V x|) ^ simQExp n γ lam κ *
        (simQExp n γ lam κ * (rDeriv / R x + vDeriv / (1 + V x)))) x := by
    refine (hprod_inner.rpow_const (p := simQExp n γ lam κ) (Or.inl hprod_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hprod_pos.ne']
    field_simp [hprod_pos.ne']
  refine ((hf1.mul hf2).mul hf3).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hcoef : lam * x * (1 + V x) ≠ 0 := mul_ne_zero (mul_ne_zero hlam hx) hVx
  have hrDeriv : rDeriv = -R x * (lam * x * vDeriv - (κ + n) * V x) / (lam * x * (1 + V x)) :=
    eq_div_of_mul_eq hcoef (by linear_combination hmass_ode)
  have hcDeriv : cDeriv =
      (-(γ - 1) / 2 * C x * (lam * x * vDeriv) +
        C x * (lam + (1 + n * (γ - 1) / 2) * V x)) / (lam * x * (1 + V x)) :=
    eq_div_of_mul_eq hcoef (by linear_combination -hsound_ode)
  rw [hrDeriv, hcDeriv, simQExp_def]
  field_simp [hlam, hκn, hx, hRx.ne', hCx, hVx]
  ring

private theorem is_const_on_convex_of_hasDerivAt_zero {S : Set ℝ} {f : ℝ → ℝ}
    (hS : Convex ℝ S) (hf : ∀ x ∈ S, HasDerivAt f 0 x) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  intro x hx y hy
  have hbound : ∀ z ∈ S, ‖ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)‖ ≤ (0 : ℝ) := fun _ _ ↦ by
    simp
  have hdist := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hf z hz).hasFDerivAt.hasFDerivWithinAt) hbound hS hy hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist
  exact hdist

/-- Global constancy of `entropyIntegralFactor` on any convex set $S \subseteq \mathbb{R}$ where
$(R, V, C)$ is differentiable with $x \ne 0$, $R(x) > 0$, $C(x) \ne 0$, $1 + V(x) \ne 0$, and
satisfies the similarity mass and sound-speed ODEs everywhere on $S$. -/
theorem entropyIntegralFactor_const_of_convex
    {n γ lam κ : ℝ} {S : Set ℝ} {R V C : ℝ → ℝ}
    (hS : Convex ℝ S) (hlam : lam ≠ 0) (hκn : κ + n ≠ 0)
    (hpoint : ∀ x ∈ S, x ≠ 0 ∧ 0 < R x ∧ C x ≠ 0 ∧ 1 + V x ≠ 0 ∧
      ∃ rDeriv vDeriv cDeriv : ℝ,
        HasDerivAt R rDeriv x ∧ HasDerivAt V vDeriv x ∧ HasDerivAt C cDeriv x ∧
        lam * x * (1 + V x) * rDeriv + R x * (lam * x * vDeriv - (κ + n) * V x) = 0 ∧
        -lam * x * (1 + V x) * cDeriv - (γ - 1) / 2 * C x * (lam * x * vDeriv) +
          C x * (lam + (1 + n * (γ - 1) / 2) * V x) = 0) :
    ∀ x ∈ S, ∀ y ∈ S,
      entropyIntegralFactor n γ lam κ x (V x) (C x) (R x) =
        entropyIntegralFactor n γ lam κ y (V y) (C y) (R y) := by
  refine is_const_on_convex_of_hasDerivAt_zero hS fun z hz ↦ ?_
  obtain ⟨hz0, hRz, hCz, hVz, rDeriv, vDeriv, cDeriv, hR, hV, hC, hmass, hsound⟩ := hpoint z hz
  exact hasDerivAt_entropyIntegralFactor_zero hlam hκn hz0 hRz hCz hVz hR hV hC hmass hsound

/-- At the isentropic density exponent $\kappa = \hat\kappa$ ($\gamma \ne 1$), if $R, V, C$ satisfy
the similarity mass and sound-speed ODEs at $x \ne 0$ with $R(x) > 0$, $C(x) \ne 0$,
$1 + V(x) \ne 0$, $\lambda \ne 0$, and $\hat\kappa + n \ne 0$, then
$y \mapsto (C(y) / y)^2 R(y)^{1 - \gamma}$ has zero derivative at $x$. -/
theorem hasDerivAt_isentropicEntropyFactor_zero
    {n γ lam x rDeriv vDeriv cDeriv : ℝ} {R V C : ℝ → ℝ}
    (hγ1 : γ ≠ 1) (hlam : lam ≠ 0) (hκn : isentropicKappa γ lam + n ≠ 0) (hx : x ≠ 0)
    (hRx : 0 < R x) (hCx : C x ≠ 0) (hVx : 1 + V x ≠ 0)
    (hR : HasDerivAt R rDeriv x) (hV : HasDerivAt V vDeriv x) (hC : HasDerivAt C cDeriv x)
    (hmass_ode : lam * x * (1 + V x) * rDeriv +
      R x * (lam * x * vDeriv - (isentropicKappa γ lam + n) * V x) = 0)
    (hsound_ode : -lam * x * (1 + V x) * cDeriv -
      (γ - 1) / 2 * C x * (lam * x * vDeriv) +
      C x * (lam + (1 + n * (γ - 1) / 2) * V x) = 0) :
    HasDerivAt (fun y ↦ isentropicEntropyFactor γ y (C y) (R y)) 0 x := by
  simpa only [entropyIntegralFactor_isentropicKappa hγ1] using
    hasDerivAt_entropyIntegralFactor_zero hlam hκn hx hRx hCx hVx hR hV hC hmass_ode hsound_ode

/-- Global constancy of `isentropicEntropyFactor` on any convex set $S \subseteq \mathbb{R}$ at the
isentropic exponent $\kappa = \hat\kappa$ ($\gamma \ne 1$). -/
theorem isentropicEntropyFactor_const_of_convex
    {n γ lam : ℝ} {S : Set ℝ} {R V C : ℝ → ℝ}
    (hS : Convex ℝ S) (hγ1 : γ ≠ 1) (hlam : lam ≠ 0) (hκn : isentropicKappa γ lam + n ≠ 0)
    (hpoint : ∀ x ∈ S, x ≠ 0 ∧ 0 < R x ∧ C x ≠ 0 ∧ 1 + V x ≠ 0 ∧
      ∃ rDeriv vDeriv cDeriv : ℝ,
        HasDerivAt R rDeriv x ∧ HasDerivAt V vDeriv x ∧ HasDerivAt C cDeriv x ∧
        lam * x * (1 + V x) * rDeriv +
          R x * (lam * x * vDeriv - (isentropicKappa γ lam + n) * V x) = 0 ∧
        -lam * x * (1 + V x) * cDeriv - (γ - 1) / 2 * C x * (lam * x * vDeriv) +
          C x * (lam + (1 + n * (γ - 1) / 2) * V x) = 0) :
    ∀ x ∈ S, ∀ y ∈ S,
      isentropicEntropyFactor γ x (C x) (R x) = isentropicEntropyFactor γ y (C y) (R y) := by
  intro x hx y hy
  have h := entropyIntegralFactor_const_of_convex hS hlam hκn hpoint x hx y hy
  simpa only [entropyIntegralFactor_isentropicKappa hγ1] using h

/-- At the isentropic density exponent $\kappa = \hat\kappa$ ($\gamma \ne 1$, $r > 0$, $R \ge 0$),
the physical specific entropy factor $c^2 \rho^{1 - \gamma}$ of the self-similar flow depends only
on the similarity variable $x$ and equals $\lambda^{-2}$ times `isentropicEntropyFactor`. -/
theorem specificEntropyFactor_simDensity_simSoundSpeed_isentropicKappa
    {γ lam r x cx rx : ℝ} (hγ1 : γ ≠ 1) (hr : 0 < r) (hrx : 0 ≤ rx) :
    specificEntropyFactor γ (simDensity (isentropicKappa γ lam) r rx)
        (simSoundSpeed lam r x cx) =
      (1 / lam ^ 2) * isentropicEntropyFactor γ x cx rx := by
  rw [specificEntropyFactor_def, simDensity_def, simSoundSpeed_def, isentropicEntropyFactor_def]
  have hrpow_nonneg : 0 ≤ r ^ isentropicKappa γ lam := (Real.rpow_pos_of_pos hr _).le
  rw [Real.mul_rpow hrpow_nonneg hrx, ← Real.rpow_mul hr.le]
  have hsq : (-(r ^ (1 - lam) / lam) * (cx / x)) ^ 2 =
      r ^ (2 * (1 - lam)) * (1 / lam ^ 2) * (cx / x) ^ 2 := by
    have hr2 : (r ^ (1 - lam)) ^ 2 = r ^ (2 * (1 - lam)) := by
      rw [← Real.rpow_natCast (r ^ (1 - lam)) 2, ← Real.rpow_mul hr.le]
      ring_nf
    calc (-(r ^ (1 - lam) / lam) * (cx / x)) ^ 2
        = (r ^ (1 - lam)) ^ 2 * (1 / lam ^ 2) * (cx / x) ^ 2 := by ring
      _ = r ^ (2 * (1 - lam)) * (1 / lam ^ 2) * (cx / x) ^ 2 := by rw [hr2]
  have hexp : 2 * (1 - lam) + isentropicKappa γ lam * (1 - γ) = 0 := by
    rw [isentropicKappa_def]
    have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
    field_simp [hγ1']
    ring
  have hcancel : r ^ (2 * (1 - lam)) * r ^ (isentropicKappa γ lam * (1 - γ)) = 1 := by
    rw [← Real.rpow_add hr, hexp, Real.rpow_zero]
  rw [hsq]
  calc r ^ (2 * (1 - lam)) * (1 / lam ^ 2) * (cx / x) ^ 2 *
        (r ^ (isentropicKappa γ lam * (1 - γ)) * rx ^ (1 - γ))
      = (r ^ (2 * (1 - lam)) * r ^ (isentropicKappa γ lam * (1 - γ))) *
        ((1 / lam ^ 2) * ((cx / x) ^ 2 * rx ^ (1 - γ))) := by ring
    _ = (1 / lam ^ 2) * ((cx / x) ^ 2 * rx ^ (1 - γ)) := by rw [hcancel, one_mul]

end EntropyIntegral

end CompressibleEuler

end

end
