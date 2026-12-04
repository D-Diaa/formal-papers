module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Parabolic Free-Boundary Continuation and Obstacle Equations

This module formalizes space-time partial and one-sided directional spatial derivatives,
one-dimensional parabolic diffusion operators, homogeneous value and inhomogeneous
excess-over-payoff free-boundary continuation PDEs, their equivalence under continuation-region
payoff regularity, and the off-boundary parabolic obstacle system:

1. **Space-time partial and directional spatial derivatives**:
   `ProbabilityTheory.timeDeriv`, `ProbabilityTheory.spaceDeriv`,
   `ProbabilityTheory.upperSpaceDeriv`, `ProbabilityTheory.lowerSpaceDeriv`, and
   `ProbabilityTheory.spaceSecondDeriv`, together with consistency of one-sided and two-sided
   spatial derivatives (`ProbabilityTheory.upperSpaceDeriv_eq_spaceDeriv`,
   `ProbabilityTheory.lowerSpaceDeriv_eq_spaceDeriv`).
2. **Excess-over-payoff transform and parabolic operators**:
   `ProbabilityTheory.excessOverPayoff`, `ProbabilityTheory.oneDimDiffusionGenerator`,
   `ProbabilityTheory.parabolicOperator`, and `ProbabilityTheory.payoffSource`, with coordinatewise
   differentiation rules on continuation half-lines.
3. **Value, excess, and off-boundary obstacle formulations**:
   `ProbabilityTheory.SolvesValueFreeBoundaryPDE`,
   `ProbabilityTheory.SolvesExcessFreeBoundaryPDE`,
   `ProbabilityTheory.SolvesParabolicObstacleOffBoundary`, the bidirectional equivalence
   `ProbabilityTheory.solvesExcessFreeBoundaryPDE_iff_solvesValueFreeBoundaryPDE`, the off-boundary
   obstacle bridge
   `ProbabilityTheory.SolvesValueFreeBoundaryPDE.solvesParabolicObstacleOffBoundary`,
   and explicit examples and counterexamples.

## Main declarations

* `ProbabilityTheory.timeDeriv`, `ProbabilityTheory.spaceDeriv`,
  `ProbabilityTheory.upperSpaceDeriv`, `ProbabilityTheory.lowerSpaceDeriv`,
  `ProbabilityTheory.spaceSecondDeriv`: partial time, partial spatial, right-hand spatial,
  left-hand spatial, and second-order spatial derivatives of space-time functions on `ℝ × ℝ`.
* `ProbabilityTheory.excessOverPayoff`, `ProbabilityTheory.oneDimDiffusionGenerator`,
  `ProbabilityTheory.parabolicOperator`, `ProbabilityTheory.payoffSource`: excess-over-payoff
  transform `V - G`, one-dimensional spatial diffusion generator, parabolic continuation operator,
  and inhomogeneous payoff source `-parabolicOperator mu a G`.
* `ProbabilityTheory.SolvesValueFreeBoundaryPDE`,
  `ProbabilityTheory.SolvesExcessFreeBoundaryPDE`,
  `ProbabilityTheory.SolvesParabolicObstacleOffBoundary`: homogeneous value free-boundary PDE,
  inhomogeneous excess free-boundary PDE, and complementary parabolic obstacle system off the free
  boundary `x = b(t)`.
* `ProbabilityTheory.solvesExcessFreeBoundaryPDE_iff_solvesValueFreeBoundaryPDE`: equivalence
  between the excess and value free-boundary PDEs under continuation-region regularity of `G`.
* `ProbabilityTheory.SolvesValueFreeBoundaryPDE.solvesParabolicObstacleOffBoundary`: derivation of
  the off-boundary parabolic obstacle system from a value free-boundary solution along a continuous
  boundary curve `b`.
-/

namespace ProbabilityTheory

open Filter Set

@[expose] public section

section DerivativesAndOperators

/-- The partial time derivative $\partial_t F(t, x) = \frac{\mathrm{d}}{\mathrm{d}s}\big|_{s=t}
F(s, x)$ of a space-time function $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def timeDeriv (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ F (s, x)) t

/-- Slice definition of `timeDeriv`. -/
lemma timeDeriv_def (F : ℝ × ℝ → ℝ) (t : ℝ) :
    timeDeriv F t = fun x ↦ deriv (fun s ↦ F (s, x)) t := rfl

/-- Pointwise evaluation of `timeDeriv`. -/
@[simp, grind =]
theorem timeDeriv_apply (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    timeDeriv F t x = deriv (fun s ↦ F (s, x)) t := rfl

/-- The partial spatial derivative $\partial_x F(t, x) = \frac{\mathrm{d}}{\mathrm{d}y}\big|_{y=x}
F(t, y)$ of a space-time function $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def spaceDeriv (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun y ↦ F (t, y)) x

/-- Slice definition of `spaceDeriv`. -/
lemma spaceDeriv_def (F : ℝ × ℝ → ℝ) (t : ℝ) :
    spaceDeriv F t = fun x ↦ deriv (fun y ↦ F (t, y)) x := rfl

/-- Pointwise evaluation of `spaceDeriv`. -/
@[simp, grind =]
theorem spaceDeriv_apply (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    spaceDeriv F t x = deriv (fun y ↦ F (t, y)) x := rfl

/-- The right-hand (upper) partial spatial derivative $\partial_x^+ F(t, x)$ of
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ within $(x, \infty)$ at $x$. -/
noncomputable def upperSpaceDeriv (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun y ↦ F (t, y)) (Ioi x) x

/-- Slice definition of `upperSpaceDeriv`. -/
lemma upperSpaceDeriv_def (F : ℝ × ℝ → ℝ) (t : ℝ) :
    upperSpaceDeriv F t = fun x ↦ derivWithin (fun y ↦ F (t, y)) (Ioi x) x := rfl

/-- Pointwise evaluation of `upperSpaceDeriv`. -/
@[simp, grind =]
theorem upperSpaceDeriv_apply (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    upperSpaceDeriv F t x = derivWithin (fun y ↦ F (t, y)) (Ioi x) x := rfl

/-- If $y \mapsto F(t, y)$ is differentiable at $x \in \mathbb{R}$, then its right-hand spatial
derivative $\partial_x^+ F(t, x)$ coincides with $\partial_x F(t, x)$. -/
theorem upperSpaceDeriv_eq_spaceDeriv {F : ℝ × ℝ → ℝ} {t x : ℝ}
    (h : DifferentiableAt ℝ (fun y ↦ F (t, y)) x) : upperSpaceDeriv F t x = spaceDeriv F t x :=
  h.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- The left-hand (lower) partial spatial derivative $\partial_x^- F(t, x)$ of
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ within $(-\infty, x)$ at $x$. -/
noncomputable def lowerSpaceDeriv (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun y ↦ F (t, y)) (Iio x) x

/-- Slice definition of `lowerSpaceDeriv`. -/
lemma lowerSpaceDeriv_def (F : ℝ × ℝ → ℝ) (t : ℝ) :
    lowerSpaceDeriv F t = fun x ↦ derivWithin (fun y ↦ F (t, y)) (Iio x) x := rfl

/-- Pointwise evaluation of `lowerSpaceDeriv`. -/
@[simp, grind =]
theorem lowerSpaceDeriv_apply (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    lowerSpaceDeriv F t x = derivWithin (fun y ↦ F (t, y)) (Iio x) x := rfl

/-- If $y \mapsto F(t, y)$ is differentiable at $x \in \mathbb{R}$, then its left-hand spatial
derivative $\partial_x^- F(t, x)$ coincides with $\partial_x F(t, x)$. -/
theorem lowerSpaceDeriv_eq_spaceDeriv {F : ℝ × ℝ → ℝ} {t x : ℝ}
    (h : DifferentiableAt ℝ (fun y ↦ F (t, y)) x) : lowerSpaceDeriv F t x = spaceDeriv F t x :=
  h.derivWithin (uniqueDiffWithinAt_Iio x)

/-- The second-order partial spatial derivative $\partial_{xx} F(t, x) =
\frac{\mathrm{d}}{\mathrm{d}y}\big|_{y=x} \partial_x F(t, y)$ of a space-time function
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def spaceSecondDeriv (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y ↦ spaceDeriv F t y) x

/-- Slice definition of `spaceSecondDeriv`. -/
lemma spaceSecondDeriv_def (F : ℝ × ℝ → ℝ) (t : ℝ) :
    spaceSecondDeriv F t = fun x ↦ deriv (fun y ↦ spaceDeriv F t y) x := rfl

/-- Pointwise evaluation of `spaceSecondDeriv`. -/
@[simp, grind =]
theorem spaceSecondDeriv_apply (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    spaceSecondDeriv F t x = deriv (fun y ↦ spaceDeriv F t y) x := rfl

/-- The excess-over-payoff function $u(p) = V(p) - G(p)$ associated with a value function $V$ and
stopping payoff $G$ on $\mathbb{R} \times \mathbb{R}$. -/
def excessOverPayoff (V G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := V p - G p

/-- Function-level definition of `excessOverPayoff`. -/
lemma excessOverPayoff_def (V G : ℝ × ℝ → ℝ) : excessOverPayoff V G = fun p ↦ V p - G p := rfl

/-- Pointwise evaluation of `excessOverPayoff`. -/
@[simp, grind =]
theorem excessOverPayoff_apply (V G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    excessOverPayoff V G p = V p - G p := rfl

/-- If $V, G : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are Fréchet differentiable at
$p \in \mathbb{R}^2$, then `excessOverPayoff V G` is Fréchet differentiable at $p$. -/
theorem differentiableAt_excessOverPayoff {V G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : DifferentiableAt ℝ V p) (hG : DifferentiableAt ℝ G p) :
    DifferentiableAt ℝ (excessOverPayoff V G) p :=
  hV.sub hG

/-- If $s \mapsto V(s, x)$ and $s \mapsto G(s, x)$ are differentiable at $t \in \mathbb{R}$, then
the partial time derivative of `excessOverPayoff V G` at $(t, x)$ equals
$\partial_t V(t, x) - \partial_t G(t, x)$. -/
theorem timeDeriv_excessOverPayoff {V G : ℝ × ℝ → ℝ} {t x : ℝ}
    (hV : DifferentiableAt ℝ (fun s ↦ V (s, x)) t)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, x)) t) :
    timeDeriv (excessOverPayoff V G) t x = timeDeriv V t x - timeDeriv G t x :=
  deriv_sub hV hG

/-- If $y \mapsto V(t, y)$ and $y \mapsto G(t, y)$ are differentiable at $x \in \mathbb{R}$, then
the partial spatial derivative of `excessOverPayoff V G` at $(t, x)$ equals
$\partial_x V(t, x) - \partial_x G(t, x)$. -/
theorem spaceDeriv_excessOverPayoff {V G : ℝ × ℝ → ℝ} {t x : ℝ}
    (hV : DifferentiableAt ℝ (fun y ↦ V (t, y)) x)
    (hG : DifferentiableAt ℝ (fun y ↦ G (t, y)) x) :
    spaceDeriv (excessOverPayoff V G) t x = spaceDeriv V t x - spaceDeriv G t x :=
  deriv_sub hV hG

/-- If $z \mapsto V(t, z)$ and $z \mapsto G(t, z)$ are differentiable at every $y > b$ and
$y \mapsto \partial_x V(t, y)$ and $y \mapsto \partial_x G(t, y)$ are differentiable at $x > b$,
then $\partial_{xx}(V - G)(t, x) = \partial_{xx} V(t, x) - \partial_{xx} G(t, x)$. -/
theorem spaceSecondDeriv_excessOverPayoff {V G : ℝ × ℝ → ℝ} {t b x : ℝ} (hbx : b < x)
    (hVx1 : ∀ y, b < y → DifferentiableAt ℝ (fun z ↦ V (t, z)) y)
    (hGx1 : ∀ y, b < y → DifferentiableAt ℝ (fun z ↦ G (t, z)) y)
    (hVx2 : DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x)
    (hGx2 : DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x) :
    spaceSecondDeriv (excessOverPayoff V G) t x =
      spaceSecondDeriv V t x - spaceSecondDeriv G t x := by
  have h_ev : (fun y ↦ spaceDeriv (excessOverPayoff V G) t y) =ᶠ[nhds x]
      fun y ↦ spaceDeriv V t y - spaceDeriv G t y := by
    filter_upwards [eventually_gt_nhds hbx] with y hy
    exact spaceDeriv_excessOverPayoff (hVx1 y hy) (hGx1 y hy)
  rw [spaceSecondDeriv_apply, h_ev.deriv_eq]
  exact deriv_sub hVx2 hGx2

/-- The one-dimensional spatial diffusion generator
$(\mathbb{L}_X F)(t, x) = \mu(t, x)\,\partial_x F(t, x) + a(t, x)\,\partial_{xx} F(t, x)$ for
space-time drift $\mu$ and diffusion coefficient $a$. -/
noncomputable def oneDimDiffusionGenerator (mu a F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  mu (t, x) * spaceDeriv F t x + a (t, x) * spaceSecondDeriv F t x

/-- Slice definition of `oneDimDiffusionGenerator`. -/
lemma oneDimDiffusionGenerator_def (mu a F : ℝ × ℝ → ℝ) (t : ℝ) :
    oneDimDiffusionGenerator mu a F t =
      fun x ↦ mu (t, x) * spaceDeriv F t x + a (t, x) * spaceSecondDeriv F t x := rfl

/-- Pointwise evaluation of `oneDimDiffusionGenerator`. -/
@[simp, grind =]
theorem oneDimDiffusionGenerator_apply (mu a F : ℝ × ℝ → ℝ) (t x : ℝ) :
    oneDimDiffusionGenerator mu a F t x =
      mu (t, x) * spaceDeriv F t x + a (t, x) * spaceSecondDeriv F t x := rfl

/-- The one-dimensional parabolic continuation operator
$(\mathcal{P}_{\mu, a} F)(t, x) = \partial_t F(t, x) + (\mathbb{L}_X F)(t, x)$ for space-time
drift $\mu$ and diffusion coefficient $a$. -/
noncomputable def parabolicOperator (mu a F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  timeDeriv F t x + oneDimDiffusionGenerator mu a F t x

/-- Slice definition of `parabolicOperator`. -/
lemma parabolicOperator_def (mu a F : ℝ × ℝ → ℝ) (t : ℝ) :
    parabolicOperator mu a F t =
      fun x ↦ timeDeriv F t x + oneDimDiffusionGenerator mu a F t x := rfl

/-- Pointwise evaluation of `parabolicOperator`. -/
@[simp, grind =]
theorem parabolicOperator_apply (mu a F : ℝ × ℝ → ℝ) (t x : ℝ) :
    parabolicOperator mu a F t x =
      timeDeriv F t x + oneDimDiffusionGenerator mu a F t x := rfl

/-- On $\{y > b\}$, if $V$ and $G$ are coordinatewise once differentiable in time at $(t, x)$,
once differentiable in space throughout $(b, \infty)$, and twice differentiable in space at
$(t, x)$ with $x > b$, then $(\mathcal{P}_{\mu, a}(V - G))(t, x) =
(\mathcal{P}_{\mu, a} V)(t, x) - (\mathcal{P}_{\mu, a} G)(t, x)$. -/
theorem parabolicOperator_excessOverPayoff {mu a V G : ℝ × ℝ → ℝ} {t b x : ℝ} (hbx : b < x)
    (hVt : DifferentiableAt ℝ (fun s ↦ V (s, x)) t)
    (hGt : DifferentiableAt ℝ (fun s ↦ G (s, x)) t)
    (hVx1 : ∀ y, b < y → DifferentiableAt ℝ (fun z ↦ V (t, z)) y)
    (hGx1 : ∀ y, b < y → DifferentiableAt ℝ (fun z ↦ G (t, z)) y)
    (hVx2 : DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x)
    (hGx2 : DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x) :
    parabolicOperator mu a (excessOverPayoff V G) t x =
      parabolicOperator mu a V t x - parabolicOperator mu a G t x := by
  rw [parabolicOperator_apply, parabolicOperator_apply, parabolicOperator_apply,
    oneDimDiffusionGenerator_apply, oneDimDiffusionGenerator_apply, oneDimDiffusionGenerator_apply,
    timeDeriv_excessOverPayoff hVt hGt, spaceDeriv_excessOverPayoff (hVx1 x hbx) (hGx1 x hbx),
    spaceSecondDeriv_excessOverPayoff hbx hVx1 hGx1 hVx2 hGx2]
  ring

/-- The inhomogeneous payoff source term $H_{\mu, a, G}(t, x) = -(\mathcal{P}_{\mu, a} G)(t, x)$
for a stopping payoff $G : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def payoffSource (mu a G : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := -parabolicOperator mu a G t x

/-- Slice definition of `payoffSource`. -/
lemma payoffSource_def (mu a G : ℝ × ℝ → ℝ) (t : ℝ) :
    payoffSource mu a G t = fun x ↦ -parabolicOperator mu a G t x := rfl

/-- Pointwise evaluation of `payoffSource`. -/
@[simp, grind =]
theorem payoffSource_apply (mu a G : ℝ × ℝ → ℝ) (t x : ℝ) :
    payoffSource mu a G t x = -parabolicOperator mu a G t x := rfl

end DerivativesAndOperators

section FreeBoundaryAndObstaclePDE

/-- Predicate asserting that at every $(t, x) \in \mathbb{R}^2$ in the continuation region
$\{x > b(t)\}$, $V$ is coordinatewise differentiable once in time and twice in space and solves
$(\mathcal{P}_{\mu, a} V)(t, x) = 0$, while $V(t, x) = G(t, x)$ on $\{x \le b(t)\}$. -/
def SolvesValueFreeBoundaryPDE (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ V (s, x)) t) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ V (t, y)) x) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x) ∧
    (∀ t x, b t < x → parabolicOperator mu a V t x = 0) ∧
    (∀ t x, x ≤ b t → V (t, x) = G (t, x))

/-- Propositional unfolding of `SolvesValueFreeBoundaryPDE`. -/
lemma solvesValueFreeBoundaryPDE_def (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :
    SolvesValueFreeBoundaryPDE mu a V G b =
      ((∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ V (s, x)) t) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ V (t, y)) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x) ∧
        (∀ t x, b t < x → parabolicOperator mu a V t x = 0) ∧
        (∀ t x, x ≤ b t → V (t, x) = G (t, x))) := rfl

/-- Logical characterization of `SolvesValueFreeBoundaryPDE`. -/
theorem solvesValueFreeBoundaryPDE_iff (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :
    SolvesValueFreeBoundaryPDE mu a V G b ↔
      (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ V (s, x)) t) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ V (t, y)) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x) ∧
        (∀ t x, b t < x → parabolicOperator mu a V t x = 0) ∧
        (∀ t x, x ≤ b t → V (t, x) = G (t, x)) := Iff.rfl

/-- Predicate asserting that at every $(t, x) \in \mathbb{R}^2$ in the continuation region
$\{x > b(t)\}$, both $u$ and $G$ are coordinatewise differentiable once in time and twice in space
and satisfy $(\mathcal{P}_{\mu, a} u)(t, x) = H_{\mu, a, G}(t, x)$, while $u(t, x) = 0$ on
$\{x \le b(t)\}$. -/
def SolvesExcessFreeBoundaryPDE (mu a u G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ u (s, x)) t) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ u (t, y)) x) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv u t y) x) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ G (s, x)) t) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ G (t, y)) x) ∧
    (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x) ∧
    (∀ t x, b t < x → parabolicOperator mu a u t x = payoffSource mu a G t x) ∧
    (∀ t x, x ≤ b t → u (t, x) = 0)

/-- Propositional unfolding of `SolvesExcessFreeBoundaryPDE`. -/
lemma solvesExcessFreeBoundaryPDE_def (mu a u G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :
    SolvesExcessFreeBoundaryPDE mu a u G b =
      ((∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ u (s, x)) t) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ u (t, y)) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv u t y) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ G (s, x)) t) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ G (t, y)) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x) ∧
        (∀ t x, b t < x → parabolicOperator mu a u t x = payoffSource mu a G t x) ∧
        (∀ t x, x ≤ b t → u (t, x) = 0)) := rfl

/-- Logical characterization of `SolvesExcessFreeBoundaryPDE`. -/
theorem solvesExcessFreeBoundaryPDE_iff (mu a u G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :
    SolvesExcessFreeBoundaryPDE mu a u G b ↔
      (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ u (s, x)) t) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ u (t, y)) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv u t y) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ G (s, x)) t) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ G (t, y)) x) ∧
        (∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x) ∧
        (∀ t x, b t < x → parabolicOperator mu a u t x = payoffSource mu a G t x) ∧
        (∀ t x, x ≤ b t → u (t, x) = 0) := Iff.rfl

/-- Predicate asserting that $V$ dominates the stopping payoff $G$ everywhere, is coordinatewise
once differentiable in time and twice differentiable in space at every point $(t, x) \in
\mathbb{R}^2$ off the free boundary $x = b(t)$, and satisfies the parabolic variational inequality
$(\mathcal{P}_{\mu, a} V)(t, x) \le 0$ together with complementarity
$(V(t, x) - G(t, x))\,(\mathcal{P}_{\mu, a} V)(t, x) = 0$ for all $x \ne b(t)$. -/
def SolvesParabolicObstacleOffBoundary (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  (∀ t x, G (t, x) ≤ V (t, x)) ∧
    (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun s ↦ V (s, x)) t) ∧
    (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun y ↦ V (t, y)) x) ∧
    (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x) ∧
    (∀ t x, x ≠ b t → parabolicOperator mu a V t x ≤ 0) ∧
    (∀ t x, x ≠ b t → excessOverPayoff V G (t, x) * parabolicOperator mu a V t x = 0)

/-- Propositional unfolding of `SolvesParabolicObstacleOffBoundary`. -/
lemma solvesParabolicObstacleOffBoundary_def (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :
    SolvesParabolicObstacleOffBoundary mu a V G b =
      ((∀ t x, G (t, x) ≤ V (t, x)) ∧
        (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun s ↦ V (s, x)) t) ∧
        (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun y ↦ V (t, y)) x) ∧
        (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x) ∧
        (∀ t x, x ≠ b t → parabolicOperator mu a V t x ≤ 0) ∧
        (∀ t x, x ≠ b t →
          excessOverPayoff V G (t, x) * parabolicOperator mu a V t x = 0)) := rfl

/-- Logical characterization of `SolvesParabolicObstacleOffBoundary`. -/
theorem solvesParabolicObstacleOffBoundary_iff (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :
    SolvesParabolicObstacleOffBoundary mu a V G b ↔
      (∀ t x, G (t, x) ≤ V (t, x)) ∧
        (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun s ↦ V (s, x)) t) ∧
        (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun y ↦ V (t, y)) x) ∧
        (∀ t x, x ≠ b t → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x) ∧
        (∀ t x, x ≠ b t → parabolicOperator mu a V t x ≤ 0) ∧
        (∀ t x, x ≠ b t →
          excessOverPayoff V G (t, x) * parabolicOperator mu a V t x = 0) := Iff.rfl

/-- Given continuation-region regularity of the payoff $G$, the excess $u_V = V - G$ solves the
inhomogeneous excess free-boundary PDE if and only if $V$ solves the homogeneous value
free-boundary PDE. -/
theorem solvesExcessFreeBoundaryPDE_iff_solvesValueFreeBoundaryPDE
    {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    (hGt : ∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ G (s, x)) t)
    (hGx1 : ∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ G (t, y)) x)
    (hGx2 : ∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x) :
    SolvesExcessFreeBoundaryPDE mu a (excessOverPayoff V G) G b ↔
      SolvesValueFreeBoundaryPDE mu a V G b := by
  constructor
  · rintro ⟨hut, hux1, hux2, -, -, -, hpde, hstop⟩
    have hVt : ∀ t x, b t < x → DifferentiableAt ℝ (fun s ↦ V (s, x)) t := fun t x hbx ↦ by
      simpa only [excessOverPayoff_apply, sub_add_cancel] using (hut t x hbx).fun_add (hGt t x hbx)
    have hVx1 : ∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ V (t, y)) x := fun t x hbx ↦ by
      simpa only [excessOverPayoff_apply, sub_add_cancel] using
        (hux1 t x hbx).fun_add (hGx1 t x hbx)
    have hVx2 : ∀ t x, b t < x → DifferentiableAt ℝ (fun y ↦ spaceDeriv V t y) x :=
      fun t x hbx ↦ by
        have h_ev : (fun y ↦ spaceDeriv V t y) =ᶠ[nhds x]
            fun y ↦ spaceDeriv (excessOverPayoff V G) t y + spaceDeriv G t y := by
          filter_upwards [eventually_gt_nhds hbx] with y hy
          rw [spaceDeriv_excessOverPayoff (hVx1 t y hy) (hGx1 t y hy), sub_add_cancel]
        exact ((hux2 t x hbx).fun_add (hGx2 t x hbx)).congr_of_eventuallyEq h_ev
    refine ⟨hVt, hVx1, hVx2, fun t x hbx ↦ ?_, fun t x hxb ↦ sub_eq_zero.mp (hstop t x hxb)⟩
    have hu := hpde t x hbx
    rw [parabolicOperator_excessOverPayoff hbx (hVt t x hbx) (hGt t x hbx) (hVx1 t) (hGx1 t)
      (hVx2 t x hbx) (hGx2 t x hbx), payoffSource_apply] at hu
    linarith
  · rintro ⟨hVt, hVx1, hVx2, hpde, hstop⟩
    have hux2 : ∀ t x, b t < x →
        DifferentiableAt ℝ (fun y ↦ spaceDeriv (excessOverPayoff V G) t y) x := fun t x hbx ↦ by
      have h_ev : (fun y ↦ spaceDeriv (excessOverPayoff V G) t y) =ᶠ[nhds x]
          fun y ↦ spaceDeriv V t y - spaceDeriv G t y := by
        filter_upwards [eventually_gt_nhds hbx] with y hy
        exact spaceDeriv_excessOverPayoff (hVx1 t y hy) (hGx1 t y hy)
      exact ((hVx2 t x hbx).sub (hGx2 t x hbx)).congr_of_eventuallyEq h_ev
    refine ⟨fun t x hbx ↦ (hVt t x hbx).sub (hGt t x hbx),
      fun t x hbx ↦ (hVx1 t x hbx).sub (hGx1 t x hbx), hux2, hGt, hGx1, hGx2,
      fun t x hbx ↦ ?_, fun t x hxb ↦ sub_eq_zero.mpr (hstop t x hxb)⟩
    rw [parabolicOperator_excessOverPayoff hbx (hVt t x hbx) (hGt t x hbx) (hVx1 t) (hGx1 t)
      (hVx2 t x hbx) (hGx2 t x hbx), hpde t x hbx, zero_sub, payoffSource_apply]

/-- If $V$ solves the value free-boundary PDE along a continuous boundary curve $b$, dominates the
payoff $G$ in the continuation region $\{x > b(t)\}$, and in the strict stopping interior
$\{x < b(t)\}$ the payoff $G$ is coordinatewise once differentiable in time and twice
differentiable in space and parabolically superharmonic ($\mathcal{P}_{\mu, a} G \le 0$), then $V$
solves the complementary parabolic obstacle system off the free boundary $x = b(t)$. -/
theorem SolvesValueFreeBoundaryPDE.solvesParabolicObstacleOffBoundary
    {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    (h : SolvesValueFreeBoundaryPDE mu a V G b) (hb : Continuous b)
    (hdom : ∀ t x, b t < x → G (t, x) ≤ V (t, x))
    (hGt : ∀ t x, x < b t → DifferentiableAt ℝ (fun s ↦ G (s, x)) t)
    (hGx1 : ∀ t x, x < b t → DifferentiableAt ℝ (fun y ↦ G (t, y)) x)
    (hGx2 : ∀ t x, x < b t → DifferentiableAt ℝ (fun y ↦ spaceDeriv G t y) x)
    (hsub : ∀ t x, x < b t → parabolicOperator mu a G t x ≤ 0) :
    SolvesParabolicObstacleOffBoundary mu a V G b := by
  rcases h with ⟨hVt, hVx1, hVx2, hpde, hstop⟩
  have h_ev_time : ∀ t x, x < b t → (fun s ↦ V (s, x)) =ᶠ[nhds t] fun s ↦ G (s, x) := by
    intro t x hxb
    filter_upwards [(hb.tendsto t).eventually (eventually_gt_nhds hxb)] with s hs
    exact hstop s x hs.le
  have h_ev_space : ∀ t y, y < b t → (fun z ↦ V (t, z)) =ᶠ[nhds y] fun z ↦ G (t, z) := by
    intro t y hy
    filter_upwards [eventually_lt_nhds hy] with z hz
    exact hstop t z hz.le
  have h_space_eq : ∀ t y, y < b t → spaceDeriv V t y = spaceDeriv G t y :=
    fun t y hy ↦ (h_ev_space t y hy).deriv_eq
  have h_ev_xx :
      ∀ t x, x < b t → (fun y ↦ spaceDeriv V t y) =ᶠ[nhds x] fun y ↦ spaceDeriv G t y := by
    intro t x hxb
    filter_upwards [eventually_lt_nhds hxb] with y hy
    exact h_space_eq t y hy
  have hpar_lt : ∀ t x, x < b t → parabolicOperator mu a V t x = parabolicOperator mu a G t x := by
    intro t x hxb
    simp only [parabolicOperator_apply, oneDimDiffusionGenerator_apply, timeDeriv_apply,
      spaceSecondDeriv_apply, (h_ev_time t x hxb).deriv_eq, h_space_eq t x hxb,
      (h_ev_xx t x hxb).deriv_eq]
  refine ⟨fun t x ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_,
    fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · rcases lt_or_ge (b t) x with hbx | hxb
    · exact hdom t x hbx
    · exact (hstop t x hxb).symm.le
  · rcases hx.lt_or_gt with hxb | hbx
    · exact (hGt t x hxb).congr_of_eventuallyEq (h_ev_time t x hxb)
    · exact hVt t x hbx
  · rcases hx.lt_or_gt with hxb | hbx
    · exact (hGx1 t x hxb).congr_of_eventuallyEq (h_ev_space t x hxb)
    · exact hVx1 t x hbx
  · rcases hx.lt_or_gt with hxb | hbx
    · exact (hGx2 t x hxb).congr_of_eventuallyEq (h_ev_xx t x hxb)
    · exact hVx2 t x hbx
  · rcases hx.lt_or_gt with hxb | hbx
    · rw [hpar_lt t x hxb]
      exact hsub t x hxb
    · exact (hpde t x hbx).le
  · rcases hx.lt_or_gt with hxb | hbx
    · rw [excessOverPayoff_apply, hstop t x hxb.le, sub_self, zero_mul]
    · rw [hpde t x hbx, mul_zero]

end FreeBoundaryAndObstaclePDE

end

private def freeBoundaryHeatValue (p : ℝ × ℝ) : ℝ := max p.2 0 ^ 2 - 2 * p.1

private def freeBoundaryHeatPayoff (p : ℝ × ℝ) : ℝ := -2 * p.1

private lemma hasDerivAt_time_freeBoundaryHeatValue (t x : ℝ) :
    HasDerivAt (fun s ↦ freeBoundaryHeatValue (s, x)) (-2) t :=
  ((hasDerivAt_const t (max x 0 ^ 2)).fun_sub ((hasDerivAt_id t).const_mul 2)).congr_deriv
    (by ring)

private lemma hasDerivAt_time_freeBoundaryHeatPayoff (t x : ℝ) :
    HasDerivAt (fun s ↦ freeBoundaryHeatPayoff (s, x)) (-2) t :=
  ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (by ring)

private lemma hasDerivAt_space_freeBoundaryHeatValue (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ freeBoundaryHeatValue (t, y)) (2 * x) x := by
  have h_ev : (fun y ↦ freeBoundaryHeatValue (t, y)) =ᶠ[nhds x] fun y ↦ y ^ 2 - 2 * t := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [freeBoundaryHeatValue, max_eq_left hy.le]
  exact (((hasDerivAt_pow 2 x).sub_const (2 * t)).congr_deriv (by ring)).congr_of_eventuallyEq h_ev

private lemma hasDerivAt_spaceDeriv_freeBoundaryHeatValue (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ spaceDeriv freeBoundaryHeatValue t y) 2 x := by
  have h_ev : (fun y ↦ spaceDeriv freeBoundaryHeatValue t y) =ᶠ[nhds x] fun y ↦ 2 * y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [spaceDeriv_apply, (hasDerivAt_space_freeBoundaryHeatValue t hy).deriv]
  exact (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)).congr_of_eventuallyEq h_ev

private lemma parabolicOperator_freeBoundaryHeatPayoff (t x : ℝ) :
    parabolicOperator 0 1 freeBoundaryHeatPayoff t x = -2 := by
  rw [parabolicOperator_apply, oneDimDiffusionGenerator_apply, timeDeriv_apply,
    (hasDerivAt_time_freeBoundaryHeatPayoff t x).deriv]
  simp [spaceSecondDeriv_apply, spaceDeriv_apply, freeBoundaryHeatPayoff]

private lemma solvesValueFreeBoundaryPDE_freeBoundaryHeat :
    SolvesValueFreeBoundaryPDE 0 1 freeBoundaryHeatValue freeBoundaryHeatPayoff 0 := by
  refine ⟨fun t x _ ↦ (hasDerivAt_time_freeBoundaryHeatValue t x).differentiableAt,
    fun t _ hx ↦ (hasDerivAt_space_freeBoundaryHeatValue t hx).differentiableAt,
    fun t _ hx ↦ (hasDerivAt_spaceDeriv_freeBoundaryHeatValue t hx).differentiableAt,
    fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · rw [parabolicOperator_apply, oneDimDiffusionGenerator_apply, timeDeriv_apply,
      (hasDerivAt_time_freeBoundaryHeatValue t x).deriv, spaceSecondDeriv_apply,
      (hasDerivAt_spaceDeriv_freeBoundaryHeatValue t hx).deriv]
    simp
  · have hx0 : x ≤ 0 := hx
    simp [freeBoundaryHeatValue, freeBoundaryHeatPayoff, max_eq_right hx0]

public section

/-- There exist nondegenerate coefficients ($a \ne 0$) and functions $V \ne G$ solving
`SolvesValueFreeBoundaryPDE` with active continuation and stopping regions and nonvanishing time
and second spatial derivatives in the continuation region. -/
theorem exists_solvesValueFreeBoundaryPDE :
    ∃ (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ),
      a ≠ 0 ∧ V ≠ G ∧ timeDeriv V 0 1 ≠ 0 ∧ spaceSecondDeriv V 0 1 ≠ 0 ∧
        (∃ t x, b t < x) ∧ (∃ t x, x ≤ b t) ∧ SolvesValueFreeBoundaryPDE mu a V G b := by
  have ht : timeDeriv freeBoundaryHeatValue 0 1 = -2 := by
    rw [timeDeriv_apply, (hasDerivAt_time_freeBoundaryHeatValue 0 1).deriv]
  have hxx : spaceSecondDeriv freeBoundaryHeatValue 0 1 = 2 := by
    rw [spaceSecondDeriv_apply,
      (hasDerivAt_spaceDeriv_freeBoundaryHeatValue 0 zero_lt_one).deriv]
  refine ⟨0, 1, freeBoundaryHeatValue, freeBoundaryHeatPayoff, 0, one_ne_zero, ?_,
    by rw [ht]; norm_num, by rw [hxx]; norm_num, ⟨0, 1, zero_lt_one⟩, ⟨0, 0, le_rfl⟩,
    solvesValueFreeBoundaryPDE_freeBoundaryHeat⟩
  intro h
  have h1 := congr_fun h (0, 1)
  norm_num [freeBoundaryHeatValue, freeBoundaryHeatPayoff] at h1

/-- There exist coefficients and functions that do not satisfy `SolvesValueFreeBoundaryPDE`. -/
theorem exists_not_solvesValueFreeBoundaryPDE :
    ∃ (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ), ¬ SolvesValueFreeBoundaryPDE mu a V G b := by
  refine ⟨0, 0, 1, 0, 0, ?_⟩
  rintro ⟨-, -, -, -, hstop⟩
  exact one_ne_zero (hstop 0 0 le_rfl)

/-- There exist nondegenerate coefficients ($a \ne 0$), $u \ne 0$, and $G$ with nonvanishing
payoff source $H_{\mu, a, G}$ solving `SolvesExcessFreeBoundaryPDE` with active continuation and
stopping regions. -/
theorem exists_solvesExcessFreeBoundaryPDE :
    ∃ (mu a u G : ℝ × ℝ → ℝ) (b : ℝ → ℝ),
      a ≠ 0 ∧ u ≠ 0 ∧ payoffSource mu a G 0 1 ≠ 0 ∧
        (∃ t x, b t < x) ∧ (∃ t x, x ≤ b t) ∧ SolvesExcessFreeBoundaryPDE mu a u G b := by
  have hGt : ∀ t x : ℝ, (0 : ℝ → ℝ) t < x →
      DifferentiableAt ℝ (fun s ↦ freeBoundaryHeatPayoff (s, x)) t :=
    fun t x _ ↦ (hasDerivAt_time_freeBoundaryHeatPayoff t x).differentiableAt
  have hGx1 : ∀ t x : ℝ, (0 : ℝ → ℝ) t < x →
      DifferentiableAt ℝ (fun y ↦ freeBoundaryHeatPayoff (t, y)) x :=
    fun t _ _ ↦ differentiableAt_const (-2 * t)
  have hGx2 : ∀ t x : ℝ, (0 : ℝ → ℝ) t < x →
      DifferentiableAt ℝ (fun y ↦ spaceDeriv freeBoundaryHeatPayoff t y) x := fun _ _ _ ↦ by
    simp [spaceDeriv_apply, freeBoundaryHeatPayoff]
  have hsol_ex := (solvesExcessFreeBoundaryPDE_iff_solvesValueFreeBoundaryPDE
    (b := 0) hGt hGx1 hGx2).mpr solvesValueFreeBoundaryPDE_freeBoundaryHeat
  refine ⟨0, 1, excessOverPayoff freeBoundaryHeatValue freeBoundaryHeatPayoff,
    freeBoundaryHeatPayoff, 0, one_ne_zero, ?_, ?_, ⟨0, 1, zero_lt_one⟩, ⟨0, 0, le_rfl⟩,
    hsol_ex⟩
  · intro h
    have h1 := congr_fun h (0, 1)
    norm_num [excessOverPayoff, freeBoundaryHeatValue, freeBoundaryHeatPayoff] at h1
  · rw [payoffSource_apply, parabolicOperator_freeBoundaryHeatPayoff]
    norm_num

/-- There exist coefficients and functions that do not satisfy `SolvesExcessFreeBoundaryPDE`. -/
theorem exists_not_solvesExcessFreeBoundaryPDE :
    ∃ (mu a u G : ℝ × ℝ → ℝ) (b : ℝ → ℝ), ¬ SolvesExcessFreeBoundaryPDE mu a u G b := by
  refine ⟨0, 0, 1, 0, 0, ?_⟩
  rintro ⟨-, -, -, -, -, -, -, hstop⟩
  exact one_ne_zero (hstop 0 0 le_rfl)

/-- There exist nondegenerate coefficients ($a \ne 0$) and functions $V \ne G$ solving
`SolvesParabolicObstacleOffBoundary` with both a strict superharmonic stopping interior point and
a strict continuation-excess point. -/
theorem exists_solvesParabolicObstacleOffBoundary :
    ∃ (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ),
      a ≠ 0 ∧ V ≠ G ∧
        (∃ t x, x < b t ∧ parabolicOperator mu a V t x < 0) ∧
        (∃ t x, b t < x ∧ 0 < excessOverPayoff V G (t, x)) ∧
        SolvesParabolicObstacleOffBoundary mu a V G b := by
  have hobs : SolvesParabolicObstacleOffBoundary 0 1 freeBoundaryHeatValue
      freeBoundaryHeatPayoff 0 := by
    refine solvesValueFreeBoundaryPDE_freeBoundaryHeat.solvesParabolicObstacleOffBoundary
      continuous_const (fun t x _ ↦ ?_)
      (fun t x _ ↦ (hasDerivAt_time_freeBoundaryHeatPayoff t x).differentiableAt)
      (fun t _ _ ↦ differentiableAt_const (-2 * t))
      (fun _ _ _ ↦ by simp [spaceDeriv_apply, freeBoundaryHeatPayoff])
      (fun t x _ ↦ ?_)
    · simp only [freeBoundaryHeatValue, freeBoundaryHeatPayoff]
      linarith [sq_nonneg (max x 0)]
    · rw [parabolicOperator_freeBoundaryHeatPayoff]
      norm_num
  have hpar_neg : parabolicOperator 0 1 freeBoundaryHeatValue 0 (-1) = -2 := by
    have h_ev_t :
        (fun s ↦ freeBoundaryHeatValue (s, -1)) = fun s ↦ freeBoundaryHeatPayoff (s, -1) := by
      ext s
      norm_num [freeBoundaryHeatValue, freeBoundaryHeatPayoff]
    have h_ev_x : (fun z ↦ freeBoundaryHeatValue (0, z)) =ᶠ[nhds (-1)] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0)] with z hz
      simp [freeBoundaryHeatValue, max_eq_right hz.le]
    have h_ev_xx : (fun y ↦ spaceDeriv freeBoundaryHeatValue 0 y) =ᶠ[nhds (-1)] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy
      have h_z : (fun z ↦ freeBoundaryHeatValue (0, z)) =ᶠ[nhds y] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hy] with z hz
        simp [freeBoundaryHeatValue, max_eq_right hz.le]
      rw [spaceDeriv_apply, h_z.deriv_eq, deriv_const]
    rw [parabolicOperator_apply, oneDimDiffusionGenerator_apply, timeDeriv_apply, h_ev_t,
      (hasDerivAt_time_freeBoundaryHeatPayoff 0 (-1)).deriv, spaceDeriv_apply, h_ev_x.deriv_eq,
      spaceSecondDeriv_apply, h_ev_xx.deriv_eq]
    norm_num
  refine ⟨0, 1, freeBoundaryHeatValue, freeBoundaryHeatPayoff, 0, one_ne_zero, ?_,
    ⟨0, -1, by norm_num, by rw [hpar_neg]; norm_num⟩,
    ⟨0, 1, by norm_num, by norm_num [excessOverPayoff, freeBoundaryHeatValue,
      freeBoundaryHeatPayoff]⟩, hobs⟩
  intro h
  have h1 := congr_fun h (0, 1)
  norm_num [freeBoundaryHeatValue, freeBoundaryHeatPayoff] at h1

/-- There exist coefficients and functions that do not satisfy
`SolvesParabolicObstacleOffBoundary`. -/
theorem exists_not_solvesParabolicObstacleOffBoundary :
    ∃ (mu a V G : ℝ × ℝ → ℝ) (b : ℝ → ℝ), ¬ SolvesParabolicObstacleOffBoundary mu a V G b := by
  refine ⟨0, 0, 0, 1, 0, ?_⟩
  rintro ⟨hdom, -, -, -, -, -⟩
  have h0 := hdom 0 0
  norm_num at h0

end

end ProbabilityTheory
