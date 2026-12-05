module

public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.FrameRotation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Oblate-Primary $J_2$-Perturbed Circular Restricted Three-Body Problem

Autonomous rotating-frame dynamics, nondimensionalization scaling, exact potential smoothness and
gradients, inertial-to-synodic equivalence, Jacobi integral conservation, Hill zero-velocity
regions, and $xz$-plane time-reversal symmetry for the spatial Circular Restricted Three-Body
Problem (CR3BP) with two aligned oblate spheroidal primaries ($J_2$ zonal harmonics), verified
using standard Lean axioms:

1. **Dimensional and normalized $J_2$-CR3BP potentials and vector field**
   (`PaperLib.Dynamics.primaryOne`, `PaperLib.Dynamics.primaryTwo`,
   `PaperLib.Dynamics.collisionFreeDomain`, `PaperLib.Dynamics.oblateMeanMotion`,
   `PaperLib.Dynamics.dimMeanMotion`, `PaperLib.Dynamics.dimJ2Potential`,
   `PaperLib.Dynamics.gravPotential`, `PaperLib.Dynamics.effPotential`,
   `PaperLib.Dynamics.radialForceCoeff`, `PaperLib.Dynamics.verticalForceCoeff`,
   `PaperLib.Dynamics.cr3bpField`, `PaperLib.Dynamics.jacobiConstant`,
   `PaperLib.Dynamics.hillRegion`, `PaperLib.Dynamics.xzSymmetryPos`,
   `PaperLib.Dynamics.xzSymmetry`):
   normalized primaries at $\mathbf{r}_1 = (\mu, 0, 0)^\top$ and
   $\mathbf{r}_2 = (\mu - 1, 0, 0)^\top$ on the collision-free Euclidean space $\mathcal{D}_\mu$,
   perturbed mean motion $n = \sqrt{1 + \frac{3}{2}(A_1 + A_2)}$, potentials $U$ and $\Omega$,
   autonomous phase-space field $X$, Jacobi integral $C_J$, Hill region $\mathcal{H}(C)$, and
   $xz$-plane time-reversal involutions.
2. **Nondimensionalization scaling law, gradient formula, and inertial–synodic equivalence**:
   exact length/mass/time scaling between dimensional and normalized potentials and inertial ODEs,
   converse uniqueness of $A_i = J_2^i R_i^2 / d^2$ via the near-primary asymptotic limit,
   $C^\infty$ regularity and explicit gradient $\nabla \Omega$ on $\mathcal{D}_\mu$, component ODE
   equivalence, and equivalence with the rotating inertial problem via
   `PaperLib.Dynamics.hasDerivAt_deriv_inertialPos_of_synodic`.
3. **Jacobi conservation, Hill zero-velocity constraint, and time-reversal symmetry**:
   vanishing time derivative $\frac{\mathrm{d}}{\mathrm{d}t} C_J = 0$ and constancy along
   trajectories on connected intervals, Hill region confinement and zero-velocity characterization,
   and linear-isometric $xz$-plane time-reversal invariance of trajectories and Jacobi constants.

## Main definitions

- `PaperLib.Dynamics.primaryOne`, `PaperLib.Dynamics.primaryTwo`,
  `PaperLib.Dynamics.collisionFreeDomain`, `PaperLib.Dynamics.oblatenessParam`,
  `PaperLib.Dynamics.oblateMeanMotion`, `PaperLib.Dynamics.dimMeanMotion`,
  `PaperLib.Dynamics.singleOblateTerm`, `PaperLib.Dynamics.dimJ2Potential`,
  `PaperLib.Dynamics.dimInertialJ2Potential`, `PaperLib.Dynamics.gravPotential`,
  `PaperLib.Dynamics.inertialGravPotential`, `PaperLib.Dynamics.inertialPrimaryOne`,
  `PaperLib.Dynamics.inertialPrimaryTwo`, `PaperLib.Dynamics.effPotential`,
  `PaperLib.Dynamics.radialForceCoeff`, `PaperLib.Dynamics.verticalForceCoeff`,
  `PaperLib.Dynamics.gravPotentialGrad`, `PaperLib.Dynamics.effPotentialGrad`,
  `PaperLib.Dynamics.cr3bpField`, `PaperLib.Dynamics.jacobiConstant`,
  `PaperLib.Dynamics.hillRegion`, `PaperLib.Dynamics.xzSymmetryPos`,
  `PaperLib.Dynamics.xzSymmetry`.

## Main results

- `PaperLib.Dynamics.isOpen_collisionFreeDomain`,
  `PaperLib.Dynamics.effPotential_eq_barycentric`,
  `PaperLib.Dynamics.dimMeanMotion_mul_timeUnit`, `PaperLib.Dynamics.dimJ2Potential_smul`,
  `PaperLib.Dynamics.hasGradientAt_dimJ2Potential_smul`,
  `PaperLib.Dynamics.dimInertialJ2Potential_smul`,
  `PaperLib.Dynamics.oblatenessParam_eq_of_dimJ2Potential_smul`,
  `PaperLib.Dynamics.hasDerivAt_dimInertial_iff_normInertial`,
  `PaperLib.Dynamics.inertialAvoidsCollision_iff_synodic`,
  `PaperLib.Dynamics.contDiffOn_gravPotential`, `PaperLib.Dynamics.contDiffOn_effPotential`,
  `PaperLib.Dynamics.hasGradientAt_gravPotential`,
  `PaperLib.Dynamics.hasGradientAt_effPotential`,
  `PaperLib.Dynamics.hasDerivWithinAt_cr3bpField_iff_components`,
  `PaperLib.Dynamics.hasDerivAt_inertial_cr3bp_iff_synodic`,
  `PaperLib.Dynamics.hasDerivWithinAt_jacobiConstant_eq_zero`,
  `PaperLib.Dynamics.jacobiConstant_eq_const_of_isPreconnected`,
  `PaperLib.Dynamics.mem_hillRegion_of_jacobiConstant`,
  `PaperLib.Dynamics.two_mul_effPotential_eq_iff_vel_eq_zero`,
  `PaperLib.Dynamics.effPotential_xzSymmetryPos`, `PaperLib.Dynamics.jacobiConstant_xzSymmetry`,
  `PaperLib.Dynamics.cr3bpField_xzSymmetry`,
  `PaperLib.Dynamics.hasDerivWithinAt_cr3bp_xzSymmetry_neg_iff`.

## References

- Kenneth R. Meyer and Daniel C. Offin, *Introduction to Hamiltonian Dynamical Systems and the
  N-Body Problem*, 3rd ed., Applied Mathematical Sciences 90, Springer, Cham, 2017,
  ISBN 978-3-319-53690-3, DOI `10.1007/978-3-319-53691-0`.
- Carl Ludwig Siegel and Jürgen K. Moser, *Lectures on Celestial Mechanics*, Die Grundlehren der
  mathematischen Wissenschaften 187, Springer-Verlag, Berlin, 1971,
  ISBN 978-3-540-58656-2, DOI `10.1007/978-3-642-87284-6`.
- Ram Krishan Sharma and P. V. Subba Rao, *Collinear equilibria and their characteristic
  exponents in the restricted three-body problem when the primaries are oblate spheroids*,
  Celestial Mechanics (1975), DOI `10.1007/bf01230211`.

## Tags

restricted three-body problem, CR3BP, oblate primaries, J2 perturbation, Jacobi integral
-/

public section

namespace PaperLib.Dynamics

open Filter InnerProductSpace Set Topology

open scoped Matrix Pointwise

/-! ### 1. Potentials, mean motion, vector field, and symmetries -/

section Definitions

/-- Normalized synodic position $\mathbf{r}_1 = (\mu, 0, 0)^\top$ of the first primary. -/
@[expose] def primaryOne (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ, 0, 0]

/-- Normalized synodic position $\mathbf{r}_2 = (\mu - 1, 0, 0)^\top$ of the second primary. -/
@[expose] def primaryTwo (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ - 1, 0, 0]

lemma primaryOne_def (μ : ℝ) : primaryOne μ = WithLp.toLp 2 ![μ, 0, 0] := rfl

lemma primaryTwo_def (μ : ℝ) : primaryTwo μ = WithLp.toLp 2 ![μ - 1, 0, 0] := rfl

@[simp, grind =] lemma primaryOne_zero (μ : ℝ) : primaryOne μ 0 = μ := rfl

@[simp, grind =] lemma primaryOne_one (μ : ℝ) : primaryOne μ 1 = 0 := rfl

@[simp, grind =] lemma primaryOne_two (μ : ℝ) : primaryOne μ 2 = 0 := rfl

@[simp, grind =] lemma primaryTwo_zero (μ : ℝ) : primaryTwo μ 0 = μ - 1 := rfl

@[simp, grind =] lemma primaryTwo_one (μ : ℝ) : primaryTwo μ 1 = 0 := rfl

@[simp, grind =] lemma primaryTwo_two (μ : ℝ) : primaryTwo μ 2 = 0 := rfl

/-- Distinctness of the two normalized primaries for every $\mu \in \mathbb{R}$. -/
theorem primaryOne_ne_primaryTwo (μ : ℝ) : primaryOne μ ≠ primaryTwo μ := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [primaryOne_zero, primaryTwo_zero] at h0
  linarith

/-- Collision-free domain $\mathcal{D}_\mu = \mathbb{R}^3 \setminus \{\mathbf{r}_1, \mathbf{r}_2\}$
in $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$. -/
@[expose] def collisionFreeDomain (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ({primaryOne μ, primaryTwo μ} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ

lemma collisionFreeDomain_def (μ : ℝ) :
    collisionFreeDomain μ = ({primaryOne μ, primaryTwo μ} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ :=
  rfl

@[grind =]
theorem mem_collisionFreeDomain_iff {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ collisionFreeDomain μ ↔ r ≠ primaryOne μ ∧ r ≠ primaryTwo μ := by
  simp [collisionFreeDomain_def, not_or]

/-- The collision-free domain $\mathcal{D}_\mu$ is open in $\mathbb{R}^3$. -/
theorem isOpen_collisionFreeDomain (μ : ℝ) : IsOpen (collisionFreeDomain μ) :=
  (Set.Finite.isClosed (Set.toFinite {primaryOne μ, primaryTwo μ})).isOpen_compl

/-- Positivity of $\Vert \mathbf{r} - \mathbf{r}_1 \Vert$ on $\mathcal{D}_\mu$. -/
theorem norm_sub_primaryOne_pos {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain μ) : 0 < ‖r - primaryOne μ‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (mem_collisionFreeDomain_iff.mp hr).1)

/-- Positivity of $\Vert \mathbf{r} - \mathbf{r}_2 \Vert$ on $\mathcal{D}_\mu$. -/
theorem norm_sub_primaryTwo_pos {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain μ) : 0 < ‖r - primaryTwo μ‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (mem_collisionFreeDomain_iff.mp hr).2)

/-- Dimensionless oblateness parameter $A = J_2 R^2 / d^2$ of a primary body. -/
@[expose] noncomputable def oblatenessParam (J₂ R d : ℝ) : ℝ :=
  J₂ * R ^ 2 / d ^ 2

lemma oblatenessParam_def (J₂ R d : ℝ) : oblatenessParam J₂ R d = J₂ * R ^ 2 / d ^ 2 := rfl

lemma oblatenessParam_nonneg {J₂ d : ℝ} (hJ : 0 ≤ J₂) (R : ℝ) :
    0 ≤ oblatenessParam J₂ R d := by
  rw [oblatenessParam_def]
  positivity

/-- Normalized perturbed mean motion $n = \sqrt{1 + \frac{3}{2}(A_1 + A_2)}$. -/
@[expose] noncomputable def oblateMeanMotion (A₁ A₂ : ℝ) : ℝ :=
  Real.sqrt (1 + (3 / 2 : ℝ) * (A₁ + A₂))

lemma oblateMeanMotion_def (A₁ A₂ : ℝ) :
    oblateMeanMotion A₁ A₂ = Real.sqrt (1 + (3 / 2 : ℝ) * (A₁ + A₂)) := rfl

@[simp, grind =]
lemma oblateMeanMotion_zero : oblateMeanMotion 0 0 = 1 := by
  simp [oblateMeanMotion_def]

/-- For $A_1, A_2 \ge 0$, the normalized mean motion satisfies $1 \le n$. -/
theorem one_le_oblateMeanMotion {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    1 ≤ oblateMeanMotion A₁ A₂ := by
  rw [oblateMeanMotion_def]
  exact Real.one_le_sqrt.mpr (by linarith)

/-- For $A_1, A_2 \ge 0$, the squared normalized mean motion equals
$n^2 = 1 + \frac{3}{2}(A_1 + A_2)$. -/
theorem oblateMeanMotion_sq {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    oblateMeanMotion A₁ A₂ ^ 2 = 1 + (3 / 2 : ℝ) * (A₁ + A₂) :=
  Real.sq_sqrt (by linarith)

/-- Dimensional perturbed mean motion
$n_{\mathrm{dim}} = \sqrt{\frac{G(M_1 + M_2)}{d^3}(1 + \frac{3}{2}(A_1 + A_2))}$. -/
@[expose] noncomputable def dimMeanMotion (G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ : ℝ) : ℝ :=
  Real.sqrt ((G * (M₁ + M₂) / d ^ 3) *
    (1 + (3 / 2 : ℝ) * (oblatenessParam J₂₁ R₁ d + oblatenessParam J₂₂ R₂ d)))

lemma dimMeanMotion_def (G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ : ℝ) :
    dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ =
      Real.sqrt ((G * (M₁ + M₂) / d ^ 3) *
        (1 + (3 / 2 : ℝ) * (oblatenessParam J₂₁ R₁ d + oblatenessParam J₂₂ R₂ d))) := rfl

/-- Single-primary $J_2$-perturbed gravitational potential contribution at primary position
$\mathbf{p} \in \mathbb{R}^3$ with oblateness factor $A$. -/
@[expose] noncomputable def singleOblateTerm (A : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / ‖r - p‖ + (A / (2 * ‖r - p‖ ^ 3)) * (1 - 3 * r 2 ^ 2 / ‖r - p‖ ^ 2)

lemma singleOblateTerm_def (A : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    singleOblateTerm A p r =
      1 / ‖r - p‖ + (A / (2 * ‖r - p‖ ^ 3)) * (1 - 3 * r 2 ^ 2 / ‖r - p‖ ^ 2) := rfl

/-- Dimensional $J_2$-perturbed gravitational potential $U_{\mathrm{dim}}(\mathbf{R})$ in synodic
coordinates. -/
@[expose] noncomputable def dimJ2Potential (G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let μ := M₂ / (M₁ + M₂)
  let r₁ := ‖R - d • primaryOne μ‖
  let r₂ := ‖R - d • primaryTwo μ‖
  G * M₁ * (1 / r₁ + (J₂₁ * R₁ ^ 2 / (2 * r₁ ^ 3)) * (1 - 3 * R 2 ^ 2 / r₁ ^ 2)) +
    G * M₂ * (1 / r₂ + (J₂₂ * R₂ ^ 2 / (2 * r₂ ^ 3)) * (1 - 3 * R 2 ^ 2 / r₂ ^ 2))

lemma dimJ2Potential_def (G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ R =
      let μ := M₂ / (M₁ + M₂)
      let r₁ := ‖R - d • primaryOne μ‖
      let r₂ := ‖R - d • primaryTwo μ‖
      G * M₁ * (1 / r₁ + (J₂₁ * R₁ ^ 2 / (2 * r₁ ^ 3)) * (1 - 3 * R 2 ^ 2 / r₁ ^ 2)) +
        G * M₂ * (1 / r₂ + (J₂₂ * R₂ ^ 2 / (2 * r₂ ^ 3)) * (1 - 3 * R 2 ^ 2 / r₂ ^ 2)) := rfl

/-- Dimensional $J_2$-perturbed gravitational potential in barycentric inertial coordinates at time
$T$, evaluated by rotating via `PaperLib.Dynamics.synodicRot`. -/
@[expose] noncomputable def dimInertialJ2Potential (G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ T₀ : ℝ)
    (R_inert : EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂
    (WithLp.toLp 2 (synodicRot (dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂) T₀ T *ᵥ R_inert.ofLp))

lemma dimInertialJ2Potential_def (G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ T₀ : ℝ)
    (R_inert : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    dimInertialJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ T₀ R_inert T =
      dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂
        (WithLp.toLp 2
          (synodicRot (dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂) T₀ T *ᵥ R_inert.ofLp)) := rfl

/-- Normalized $J_2$-perturbed gravitational potential $U(\mathbf{r})$ on $\mathbb{R}^3$. -/
@[expose] noncomputable def gravPotential (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - μ) * singleOblateTerm A₁ (primaryOne μ) r + μ * singleOblateTerm A₂ (primaryTwo μ) r

lemma gravPotential_def (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravPotential μ A₁ A₂ r =
      (1 - μ) * singleOblateTerm A₁ (primaryOne μ) r +
        μ * singleOblateTerm A₂ (primaryTwo μ) r := rfl

/-- Normalized gravitational potential $U_{\mathrm{inert}}(\mathbf{r}_{\mathrm{inert}}, t)$ in
barycentric inertial coordinates at time $t$. -/
@[expose] noncomputable def inertialGravPotential (μ A₁ A₂ t₀ : ℝ)
    (r_inert : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  gravPotential μ A₁ A₂
    (WithLp.toLp 2 (synodicRot (oblateMeanMotion A₁ A₂) t₀ t *ᵥ r_inert.ofLp))

lemma inertialGravPotential_def (μ A₁ A₂ t₀ : ℝ) (r_inert : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    inertialGravPotential μ A₁ A₂ t₀ r_inert t =
      gravPotential μ A₁ A₂
        (WithLp.toLp 2 (synodicRot (oblateMeanMotion A₁ A₂) t₀ t *ᵥ r_inert.ofLp)) := rfl

/-- Inertial position of the first normalized primary at time $t$. -/
@[expose] noncomputable def inertialPrimaryOne (μ A₁ A₂ t₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((synodicRot (oblateMeanMotion A₁ A₂) t₀ t)ᵀ *ᵥ (primaryOne μ).ofLp)

/-- Inertial position of the second normalized primary at time $t$. -/
@[expose] noncomputable def inertialPrimaryTwo (μ A₁ A₂ t₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((synodicRot (oblateMeanMotion A₁ A₂) t₀ t)ᵀ *ᵥ (primaryTwo μ).ofLp)

lemma inertialPrimaryOne_def (μ A₁ A₂ t₀ t : ℝ) :
    inertialPrimaryOne μ A₁ A₂ t₀ t =
      WithLp.toLp 2 ((synodicRot (oblateMeanMotion A₁ A₂) t₀ t)ᵀ *ᵥ (primaryOne μ).ofLp) := rfl

lemma inertialPrimaryTwo_def (μ A₁ A₂ t₀ t : ℝ) :
    inertialPrimaryTwo μ A₁ A₂ t₀ t =
      WithLp.toLp 2 ((synodicRot (oblateMeanMotion A₁ A₂) t₀ t)ᵀ *ᵥ (primaryTwo μ).ofLp) := rfl

/-- Normalized effective potential $\Omega(\mathbf{r}) = \frac{n^2}{2}(x^2 + y^2) + U(\mathbf{r})$.
-/
@[expose] noncomputable def effPotential (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  oblateMeanMotion A₁ A₂ ^ 2 / 2 * (r 0 ^ 2 + r 1 ^ 2) + gravPotential μ A₁ A₂ r

lemma effPotential_def (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotential μ A₁ A₂ r =
      oblateMeanMotion A₁ A₂ ^ 2 / 2 * (r 0 ^ 2 + r 1 ^ 2) + gravPotential μ A₁ A₂ r := rfl

/-- Alternative barycentric identity for the effective potential:
$\Omega(\mathbf{r}) = U(\mathbf{r}) + \frac{n^2}{2}\bigl((1 - \mu)r_1^2 + \mu r_2^2 - z^2 -
\mu(1 - \mu)\bigr)$. -/
theorem effPotential_eq_barycentric (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotential μ A₁ A₂ r =
      gravPotential μ A₁ A₂ r +
        oblateMeanMotion A₁ A₂ ^ 2 / 2 *
          ((1 - μ) * ‖r - primaryOne μ‖ ^ 2 + μ * ‖r - primaryTwo μ‖ ^ 2 - r 2 ^ 2 -
            μ * (1 - μ)) := by
  have h1 : ‖r - primaryOne μ‖ ^ 2 = (r 0 - μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [primaryOne_zero, primaryOne_one, primaryOne_two]
  have h2 : ‖r - primaryTwo μ‖ ^ 2 = (r 0 - (μ - 1)) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [primaryTwo_zero, primaryTwo_one, primaryTwo_two]
  rw [effPotential_def, h1, h2]
  ring

/-- Horizontal radial force coefficient
$C(A, \mathbf{p}, \mathbf{r}) = \frac{1}{\Vert \mathbf{r} - \mathbf{p}\Vert^3} +
\frac{3 A}{2 \Vert \mathbf{r} - \mathbf{p}\Vert^5}\bigl(1 -
\frac{5 z^2}{\Vert \mathbf{r} - \mathbf{p}\Vert^2}\bigr)$. -/
@[expose] noncomputable def radialForceCoeff (A : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / ‖r - p‖ ^ 3 + (3 * A / (2 * ‖r - p‖ ^ 5)) * (1 - 5 * r 2 ^ 2 / ‖r - p‖ ^ 2)

lemma radialForceCoeff_def (A : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    radialForceCoeff A p r =
      1 / ‖r - p‖ ^ 3 + (3 * A / (2 * ‖r - p‖ ^ 5)) * (1 - 5 * r 2 ^ 2 / ‖r - p‖ ^ 2) := rfl

/-- Vertical force coefficient $\tilde{C}(A, \mathbf{p}, \mathbf{r}) =
C(A, \mathbf{p}, \mathbf{r}) + \frac{3A}{\Vert \mathbf{r} - \mathbf{p}\Vert^5}$. -/
@[expose] noncomputable def verticalForceCoeff (A : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  radialForceCoeff A p r + 3 * A / ‖r - p‖ ^ 5

lemma verticalForceCoeff_def (A : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    verticalForceCoeff A p r = radialForceCoeff A p r + 3 * A / ‖r - p‖ ^ 5 := rfl

lemma verticalForceCoeff_eq (A : ℝ) {p r : EuclideanSpace ℝ (Fin 3)} (hrp : r ≠ p) :
    verticalForceCoeff A p r =
      1 / ‖r - p‖ ^ 3 + (3 * A / (2 * ‖r - p‖ ^ 5)) * (3 - 5 * r 2 ^ 2 / ‖r - p‖ ^ 2) := by
  have hd : ‖r - p‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hrp)).ne'
  rw [verticalForceCoeff_def, radialForceCoeff_def]
  field_simp [hd]
  ring

/-- Gradient vector $\nabla U(\mathbf{r})$ of the normalized gravitational potential. -/
@[expose] noncomputable def gravPotentialGrad (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let c₁ := radialForceCoeff A₁ (primaryOne μ) r
  let c₂ := radialForceCoeff A₂ (primaryTwo μ) r
  let tc₁ := verticalForceCoeff A₁ (primaryOne μ) r
  let tc₂ := verticalForceCoeff A₂ (primaryTwo μ) r
  WithLp.toLp 2
    ![-((1 - μ) * (r 0 - μ) * c₁ + μ * (r 0 - μ + 1) * c₂),
      -((1 - μ) * c₁ + μ * c₂) * r 1,
      -((1 - μ) * tc₁ + μ * tc₂) * r 2]

lemma gravPotentialGrad_def (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravPotentialGrad μ A₁ A₂ r =
      let c₁ := radialForceCoeff A₁ (primaryOne μ) r
      let c₂ := radialForceCoeff A₂ (primaryTwo μ) r
      let tc₁ := verticalForceCoeff A₁ (primaryOne μ) r
      let tc₂ := verticalForceCoeff A₂ (primaryTwo μ) r
      WithLp.toLp 2
        ![-((1 - μ) * (r 0 - μ) * c₁ + μ * (r 0 - μ + 1) * c₂),
          -((1 - μ) * c₁ + μ * c₂) * r 1,
          -((1 - μ) * tc₁ + μ * tc₂) * r 2] := rfl

/-- Gradient vector $\nabla \Omega(\mathbf{r})$ of the normalized effective potential. -/
@[expose] noncomputable def effPotentialGrad (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let nSq := oblateMeanMotion A₁ A₂ ^ 2
  WithLp.toLp 2 ![nSq * r 0, nSq * r 1, 0] + gravPotentialGrad μ A₁ A₂ r

lemma effPotentialGrad_def (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotentialGrad μ A₁ A₂ r =
      WithLp.toLp 2 ![oblateMeanMotion A₁ A₂ ^ 2 * r 0, oblateMeanMotion A₁ A₂ ^ 2 * r 1, 0] +
        gravPotentialGrad μ A₁ A₂ r := rfl

@[simp, grind =]
lemma effPotentialGrad_zero (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotentialGrad μ A₁ A₂ r 0 =
      oblateMeanMotion A₁ A₂ ^ 2 * r 0 -
        (1 - μ) * (r 0 - μ) * radialForceCoeff A₁ (primaryOne μ) r -
        μ * (r 0 - μ + 1) * radialForceCoeff A₂ (primaryTwo μ) r := by
  simp only [effPotentialGrad_def, gravPotentialGrad_def, PiLp.add_apply]
  change oblateMeanMotion A₁ A₂ ^ 2 * r 0 +
      (-((1 - μ) * (r 0 - μ) * radialForceCoeff A₁ (primaryOne μ) r +
        μ * (r 0 - μ + 1) * radialForceCoeff A₂ (primaryTwo μ) r)) = _
  ring

@[simp, grind =]
lemma effPotentialGrad_one (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotentialGrad μ A₁ A₂ r 1 =
      (oblateMeanMotion A₁ A₂ ^ 2 -
        ((1 - μ) * radialForceCoeff A₁ (primaryOne μ) r +
          μ * radialForceCoeff A₂ (primaryTwo μ) r)) * r 1 := by
  simp only [effPotentialGrad_def, gravPotentialGrad_def, PiLp.add_apply]
  change oblateMeanMotion A₁ A₂ ^ 2 * r 1 +
      (-((1 - μ) * radialForceCoeff A₁ (primaryOne μ) r +
        μ * radialForceCoeff A₂ (primaryTwo μ) r) * r 1) = _
  ring

@[simp, grind =]
lemma effPotentialGrad_two (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotentialGrad μ A₁ A₂ r 2 =
      -((1 - μ) * verticalForceCoeff A₁ (primaryOne μ) r +
        μ * verticalForceCoeff A₂ (primaryTwo μ) r) * r 2 := by
  simp only [effPotentialGrad_def, gravPotentialGrad_def, PiLp.add_apply]
  change 0 + (-((1 - μ) * verticalForceCoeff A₁ (primaryOne μ) r +
      μ * verticalForceCoeff A₂ (primaryTwo μ) r) * r 2) = _
  ring

/-- Autonomous synodic phase-space vector field $X(\mathbf{r}, \mathbf{v}) =
(\mathbf{v}, \nabla\Omega(\mathbf{r}) - 2\boldsymbol{\omega} \times \mathbf{v})$ of the
$J_2$-perturbed CR3BP. -/
@[expose] noncomputable def cr3bpField (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let n := oblateMeanMotion A₁ A₂
  let g := effPotentialGrad μ A₁ A₂ z.1
  (z.2, WithLp.toLp 2 ![2 * n * z.2 1 + g 0, -2 * n * z.2 0 + g 1, g 2])

lemma cr3bpField_def (μ A₁ A₂ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpField μ A₁ A₂ z =
      (z.2, WithLp.toLp 2 ![2 * oblateMeanMotion A₁ A₂ * z.2 1 + effPotentialGrad μ A₁ A₂ z.1 0,
        -2 * oblateMeanMotion A₁ A₂ * z.2 0 + effPotentialGrad μ A₁ A₂ z.1 1,
        effPotentialGrad μ A₁ A₂ z.1 2]) := rfl

@[simp, grind =]
lemma cr3bpField_fst (μ A₁ A₂ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (cr3bpField μ A₁ A₂ z).1 = z.2 := rfl

lemma cr3bpField_snd_eq_sub_cross (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (cr3bpField μ A₁ A₂ z).2 =
      effPotentialGrad μ A₁ A₂ z.1 -
        WithLp.toLp 2 (((2 * oblateMeanMotion A₁ A₂) • Pi.single 2 1) ⨯₃ z.2.ofLp) := by
  ext i
  fin_cases i <;>
    simp [cr3bpField_def, cross_apply] <;>
    ring

/-- Jacobi integral $C_J(\mathbf{r}, \mathbf{v}) = 2\Omega(\mathbf{r}) - \Vert \mathbf{v} \Vert^2$.
-/
@[expose] noncomputable def jacobiConstant (μ A₁ A₂ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * effPotential μ A₁ A₂ r - ‖v‖ ^ 2

lemma jacobiConstant_def (μ A₁ A₂ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    jacobiConstant μ A₁ A₂ r v = 2 * effPotential μ A₁ A₂ r - ‖v‖ ^ 2 := rfl

/-- Hill zero-velocity region $\mathcal{H}(C) = \{\mathbf{r} \in \mathcal{D}_\mu \mid
2\Omega(\mathbf{r}) \ge C\}$. -/
@[expose] def hillRegion (μ A₁ A₂ C : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r ∈ collisionFreeDomain μ | C ≤ 2 * effPotential μ A₁ A₂ r}

lemma hillRegion_def (μ A₁ A₂ C : ℝ) :
    hillRegion μ A₁ A₂ C = {r ∈ collisionFreeDomain μ | C ≤ 2 * effPotential μ A₁ A₂ r} := rfl

@[grind =]
theorem mem_hillRegion_iff {μ A₁ A₂ C : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ hillRegion μ A₁ A₂ C ↔ r ∈ collisionFreeDomain μ ∧ C ≤ 2 * effPotential μ A₁ A₂ r :=
  Iff.rfl

/-- Spatial $xz$-plane reflection $\mathcal{S}_{\mathrm{pos}}(x, y, z) = (x, -y, z)$ as a linear
isometry equivalence on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$. -/
@[expose] def xzSymmetryPos : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun r := WithLp.toLp 2 ![r 0, -r 1, r 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c u := by ext i; fin_cases i <;> simp
  invFun r := WithLp.toLp 2 ![r 0, -r 1, r 2]
  left_inv r := by ext i; fin_cases i <;> simp
  right_inv r := by ext i; fin_cases i <;> simp
  norm_map' r := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]

lemma xzSymmetryPos_apply (r : EuclideanSpace ℝ (Fin 3)) :
    xzSymmetryPos r = WithLp.toLp 2 ![r 0, -r 1, r 2] := rfl

@[simp, grind =] lemma xzSymmetryPos_zero (r : EuclideanSpace ℝ (Fin 3)) :
    xzSymmetryPos r 0 = r 0 := rfl

@[simp, grind =] lemma xzSymmetryPos_one (r : EuclideanSpace ℝ (Fin 3)) :
    xzSymmetryPos r 1 = -r 1 := rfl

@[simp, grind =] lemma xzSymmetryPos_two (r : EuclideanSpace ℝ (Fin 3)) :
    xzSymmetryPos r 2 = r 2 := rfl

@[simp, grind =] lemma xzSymmetryPos_involutive (r : EuclideanSpace ℝ (Fin 3)) :
    xzSymmetryPos (xzSymmetryPos r) = r := by
  ext i; fin_cases i <;> simp

/-- Phase-space time-reversal involution
$\mathcal{S}(x, y, z, v_x, v_y, v_z) = (x, -y, z, -v_x, v_y, -v_z)$ as a linear isometry
equivalence on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
@[expose] def xzSymmetry :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun z := (xzSymmetryPos z.1, -xzSymmetryPos z.2)
  map_add' u v := Prod.ext (map_add xzSymmetryPos u.1 v.1)
    (by dsimp only; rw [Prod.snd_add, map_add, neg_add, Prod.snd_add])
  map_smul' c u := Prod.ext (map_smul xzSymmetryPos c u.1)
    (by
      change -xzSymmetryPos (c • u.2) = c • (-xzSymmetryPos u.2)
      rw [map_smul, smul_neg])
  invFun z := (xzSymmetryPos z.1, -xzSymmetryPos z.2)
  left_inv z := Prod.ext (xzSymmetryPos_involutive z.1)
    (by dsimp only; rw [map_neg, xzSymmetryPos_involutive, neg_neg])
  right_inv z := Prod.ext (xzSymmetryPos_involutive z.1)
    (by dsimp only; rw [map_neg, xzSymmetryPos_involutive, neg_neg])
  norm_map' z := by
    change ‖(xzSymmetryPos z.1, -xzSymmetryPos z.2)‖ = ‖z‖
    rw [Prod.norm_def, Prod.norm_def, norm_neg, xzSymmetryPos.norm_map, xzSymmetryPos.norm_map]

lemma xzSymmetry_apply (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    xzSymmetry z = (xzSymmetryPos z.1, -xzSymmetryPos z.2) := rfl

@[simp, grind =]
lemma xzSymmetry_fst (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (xzSymmetry z).1 = xzSymmetryPos z.1 := rfl

@[simp, grind =]
lemma xzSymmetry_snd (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (xzSymmetry z).2 = -xzSymmetryPos z.2 := rfl

@[simp, grind =]
lemma xzSymmetry_involutive (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    xzSymmetry (xzSymmetry z) = z := by
  ext <;> simp

end Definitions

/-! ### 2. Smoothness, explicit gradients, and component equations -/

section SmoothnessAndGradient

private lemma hasGradientAt_norm_sub {p r : EuclideanSpace ℝ (Fin 3)} (hrp : r ≠ p) :
    HasGradientAt (fun q ↦ ‖q - p‖) ((1 / ‖r - p‖) • (r - p)) r := by
  have hd_pos : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrp)
  have hsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖q - p‖ ^ 2)
      ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin 3)) (r - p)) r := by
    refine (((hasFDerivAt_id r).sub_const p).norm_sq).congr_fderiv ?_
    ext x
    simp [innerSL_apply_apply, toDual_apply_apply]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖r - p‖ ^ 2))) (‖r - p‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_pos hd_pos 2).ne'
  have hcomp := hsqrt.comp_hasFDerivAt r hsq
  have hfun : (Real.sqrt ∘ fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖q - p‖ ^ 2) =
      fun q ↦ ‖q - p‖ := funext fun q ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hcomp
  have hg := hcomp.hasGradientAt
  have hs : Real.sqrt (‖r - p‖ ^ 2) = ‖r - p‖ := Real.sqrt_sq hd_pos.le
  have hgrad : (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      ((1 / (2 * Real.sqrt (‖r - p‖ ^ 2))) •
        ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin 3)) (r - p))) =
      (1 / ‖r - p‖) • (r - p) := by
    rw [hs, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply, ← smul_assoc, smul_eq_mul]
    congr 1
    field_simp [hd_pos.ne']
  rwa [hgrad] at hg

private lemma hasGradientAt_coord (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i) (EuclideanSpace.single i 1) r := by
  have hproj : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
  have hg := hproj.hasGradientAt
  have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) = EuclideanSpace.single i 1 := by
    apply (toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    ext x
    simp [EuclideanSpace.inner_single_left]
  rwa [hdual] at hg

private lemma contDiffAt_singleOblateTerm {A : ℝ} {p r : EuclideanSpace ℝ (Fin 3)}
    (hrp : r ≠ p) (m : WithTop ℕ∞) : ContDiffAt ℝ m (singleOblateTerm A p) r := by
  have hd : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖q - p‖) r :=
    ((contDiffAt_id (𝕜 := ℝ)).sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hrp)
  have hd_ne : ‖r - p‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hrp)).ne'
  have hz : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ m (fun q ↦ 1 / ‖q - p‖) r := contDiffAt_const.div hd hd_ne
  have h2 : ContDiffAt ℝ m (fun q ↦ A / (2 * ‖q - p‖ ^ 3)) r :=
    contDiffAt_const.div (contDiffAt_const.mul (hd.pow 3))
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hd_ne))
  have h3 : ContDiffAt ℝ m
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ 1 - 3 * q 2 ^ 2 / ‖q - p‖ ^ 2) r :=
    contDiffAt_const.sub ((contDiffAt_const.mul (hz.pow 2)).div (hd.pow 2) (pow_ne_zero 2 hd_ne))
  exact (h1.add (h2.mul h3)).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (singleOblateTerm_def A p q).symm)

private lemma hasGradientAt_singleOblateTerm {A : ℝ} {p r : EuclideanSpace ℝ (Fin 3)}
    (hp1 : p 1 = 0) (hp2 : p 2 = 0) (hrp : r ≠ p) :
    HasGradientAt (singleOblateTerm A p)
      (WithLp.toLp 2
        ![-(r 0 - p 0) * radialForceCoeff A p r,
          -r 1 * radialForceCoeff A p r,
          -r 2 * verticalForceCoeff A p r]) r := by
  have hd_pos : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrp)
  have hd_ne : ‖r - p‖ ≠ 0 := hd_pos.ne'
  have hd := hasGradientAt_norm_sub hrp
  have hz := hasGradientAt_coord 2 r
  have hzpow : ∀ k : ℤ, HasFDerivAt (fun q ↦ ‖q - p‖ ^ k)
      (((k : ℝ) * ‖r - p‖ ^ (k - 1)) •
        toDual ℝ (EuclideanSpace ℝ (Fin 3)) ((1 / ‖r - p‖) • (r - p))) r := fun k ↦ by
    simpa only [Function.comp_def] using
      (hasDerivAt_zpow k ‖r - p‖ (Or.inl hd_ne)).comp_hasFDerivAt r hd.hasFDerivAt
  have hz2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 ^ 2)
      ((2 * r 2) • toDual ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 2 1)) r := by
    simpa [mul_one] using (hz.hasFDerivAt.pow 2)
  have hz2r5 := hz2.mul (hzpow (-5))
  have hcomb := ((hzpow (-1)).add ((hzpow (-3)).const_mul (A / 2))).sub
    (hz2r5.const_mul (3 * A / 2))
  have hfun : (((fun q ↦ ‖q - p‖ ^ (-1 : ℤ)) + fun y ↦ A / 2 * ‖y - p‖ ^ (-3 : ℤ)) -
      fun y ↦ 3 * A / 2 * ((fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 ^ 2) *
        fun q ↦ ‖q - p‖ ^ (-5 : ℤ)) y) = singleOblateTerm A p := by
    funext q
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    rw [singleOblateTerm_def]
    rcases eq_or_ne ‖q - p‖ 0 with hq0 | hq_ne
    · simp [hq0]
    · simp only [zpow_neg, zpow_ofNat]
      field_simp [hq_ne]
      ring
  have hg := hcomb.hasGradientAt
  rw [hfun] at hg
  have hvec : (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (((↑(-1 : ℤ) * ‖r - p‖ ^ (-1 - 1 : ℤ)) •
            (toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((1 / ‖r - p‖) • (r - p)) +
          (A / 2) • (↑(-3 : ℤ) * ‖r - p‖ ^ (-3 - 1 : ℤ)) •
            (toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((1 / ‖r - p‖) • (r - p))) -
        (3 * A / 2) • (r 2 ^ 2 • ((↑(-5 : ℤ) * ‖r - p‖ ^ (-5 - 1 : ℤ)) •
            (toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((1 / ‖r - p‖) • (r - p))) +
          ‖r - p‖ ^ (-5 : ℤ) • (2 * r 2) •
            (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 2 1))) =
      WithLp.toLp 2
        ![-(r 0 - p 0) * radialForceCoeff A p r,
          -r 1 * radialForceCoeff A p r,
          -r 2 * verticalForceCoeff A p r] := by
    simp only [map_sub, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
    ext i
    fin_cases i
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        zpow_neg, radialForceCoeff_def]
      norm_num [mul_zero]
      field_simp [hd_ne]
      ring
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        zpow_neg, radialForceCoeff_def]
      norm_num [mul_zero]
      field_simp [hd_ne]
      rw [hp1]
      ring
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        zpow_neg, verticalForceCoeff_eq A hrp]
      norm_num [mul_one]
      field_simp [hd_ne]
      rw [hp2]
      ring
  rwa [hvec] at hg

/-- The normalized gravitational potential $U$ is $C^\infty$ on the collision-free domain
$\mathcal{D}_\mu$. -/
theorem contDiffOn_gravPotential (μ A₁ A₂ : ℝ) :
    ContDiffOn ℝ ⊤ (gravPotential μ A₁ A₂) (collisionFreeDomain μ) := by
  intro r hr
  have h1 := (contDiffAt_const (c := 1 - μ)).mul
    (contDiffAt_singleOblateTerm (A := A₁) (mem_collisionFreeDomain_iff.mp hr).1 ⊤)
  have h2 := (contDiffAt_const (c := μ)).mul
    (contDiffAt_singleOblateTerm (A := A₂) (mem_collisionFreeDomain_iff.mp hr).2 ⊤)
  have hfun : (fun q ↦ (1 - μ) * singleOblateTerm A₁ (primaryOne μ) q +
      μ * singleOblateTerm A₂ (primaryTwo μ) q) = gravPotential μ A₁ A₂ :=
    funext fun q ↦ (gravPotential_def μ A₁ A₂ q).symm
  exact ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ congrFun hfun q)).contDiffWithinAt

/-- The normalized effective potential $\Omega$ is $C^\infty$ on the collision-free domain
$\mathcal{D}_\mu$. -/
theorem contDiffOn_effPotential (μ A₁ A₂ : ℝ) :
    ContDiffOn ℝ ⊤ (effPotential μ A₁ A₂) (collisionFreeDomain μ) := by
  have hx : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 0 : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  have hy : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 1 : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  have hcent : ContDiffOn ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 3) ↦
        oblateMeanMotion A₁ A₂ ^ 2 / 2 * (q 0 ^ 2 + q 1 ^ 2)) (collisionFreeDomain μ) :=
    (contDiff_const.mul ((hx.pow 2).add (hy.pow 2))).contDiffOn
  exact (hcent.add (contDiffOn_gravPotential μ A₁ A₂)).congr
    (fun q _ ↦ (effPotential_def μ A₁ A₂ q).symm)

/-- Explicit gradient formula $\nabla U(\mathbf{r})$ for the normalized gravitational potential
on $\mathcal{D}_\mu$. -/
theorem hasGradientAt_gravPotential {μ A₁ A₂ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain μ) :
    HasGradientAt (gravPotential μ A₁ A₂) (gravPotentialGrad μ A₁ A₂ r) r := by
  have hr12 := mem_collisionFreeDomain_iff.mp hr
  have h1 := (hasGradientAt_singleOblateTerm (A := A₁) (primaryOne_one μ) (primaryOne_two μ)
    hr12.1).hasFDerivAt.const_mul (1 - μ)
  have h2 := (hasGradientAt_singleOblateTerm (A := A₂) (primaryTwo_one μ) (primaryTwo_two μ)
    hr12.2).hasFDerivAt.const_mul μ
  have hg := (h1.add h2).hasGradientAt
  have heq_f : ((fun y ↦ (1 - μ) * singleOblateTerm A₁ (primaryOne μ) y) +
      fun y ↦ μ * singleOblateTerm A₂ (primaryTwo μ) y) = gravPotential μ A₁ A₂ := rfl
  rw [heq_f] at hg
  have hvec : (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      ((1 - μ) • (toDual ℝ (EuclideanSpace ℝ (Fin 3)))
          (WithLp.toLp 2 ![-(r 0 - primaryOne μ 0) * radialForceCoeff A₁ (primaryOne μ) r,
            -r 1 * radialForceCoeff A₁ (primaryOne μ) r,
            -r 2 * verticalForceCoeff A₁ (primaryOne μ) r]) +
        μ • (toDual ℝ (EuclideanSpace ℝ (Fin 3)))
          (WithLp.toLp 2 ![-(r 0 - primaryTwo μ 0) * radialForceCoeff A₂ (primaryTwo μ) r,
            -r 1 * radialForceCoeff A₂ (primaryTwo μ) r,
            -r 2 * verticalForceCoeff A₂ (primaryTwo μ) r])) =
      gravPotentialGrad μ A₁ A₂ r := by
    simp only [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
    ext i
    fin_cases i <;>
      simp [gravPotentialGrad_def] <;>
      ring
  rwa [hvec] at hg

/-- Explicit gradient formula $\nabla \Omega(\mathbf{r})$ for the normalized effective potential
on $\mathcal{D}_\mu$. -/
theorem hasGradientAt_effPotential {μ A₁ A₂ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain μ) :
    HasGradientAt (effPotential μ A₁ A₂) (effPotentialGrad μ A₁ A₂ r) r := by
  have hx0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 0 : ℝ))
      ((toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 0 (1 : ℝ))) r :=
    (hasGradientAt_coord 0 r).hasFDerivAt
  have hy0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 1 : ℝ))
      ((toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 1 (1 : ℝ))) r :=
    (hasGradientAt_coord 1 r).hasFDerivAt
  have hx := hx0.mul hx0
  have hy := hy0.mul hy0
  have hcent := ((hx.add hy).const_mul (oblateMeanMotion A₁ A₂ ^ 2 / 2)).add
    (hasGradientAt_gravPotential (A₁ := A₁) (A₂ := A₂) hr).hasFDerivAt
  have hfun : ((fun y : EuclideanSpace ℝ (Fin 3) ↦
      oblateMeanMotion A₁ A₂ ^ 2 / 2 *
        (((fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 0 : ℝ)) *
            fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 0 : ℝ)) +
          (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 1 : ℝ)) *
            fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 1 : ℝ)) y) +
      gravPotential μ A₁ A₂) = effPotential μ A₁ A₂ := by
    funext q
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [effPotential_def]
    ring
  have hg := hcent.hasGradientAt
  rw [hfun] at hg
  have hvec : (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      ((oblateMeanMotion A₁ A₂ ^ 2 / 2) •
          ((r 0 • (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 0 (1 : ℝ)) +
              r 0 • (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 0 (1 : ℝ))) +
            (r 1 • (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 1 (1 : ℝ)) +
              r 1 • (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 1 (1 : ℝ)))) +
        (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (gravPotentialGrad μ A₁ A₂ r)) =
      effPotentialGrad μ A₁ A₂ r := by
    simp only [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
    ext i
    fin_cases i <;>
      simp [effPotentialGrad_def, PiLp.add_apply] <;>
      ring
  rwa [hvec] at hg

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-- Component equivalence between $(\dot{\mathbf{r}}, \dot{\mathbf{v}}) = X(\mathbf{r}, \mathbf{v})$
and the explicit three-component $J_2$-CR3BP equations of motion. -/
theorem hasDerivWithinAt_cr3bpField_iff_components {μ A₁ A₂ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ (r s, v s)) (cr3bpField μ A₁ A₂ (r t, v t)) I t ↔
      HasDerivWithinAt (fun s ↦ r s 0) (v t 0) I t ∧
      HasDerivWithinAt (fun s ↦ r s 1) (v t 1) I t ∧
      HasDerivWithinAt (fun s ↦ r s 2) (v t 2) I t ∧
      HasDerivWithinAt (fun s ↦ v s 0)
        (2 * oblateMeanMotion A₁ A₂ * v t 1 + effPotentialGrad μ A₁ A₂ (r t) 0) I t ∧
      HasDerivWithinAt (fun s ↦ v s 1)
        (-2 * oblateMeanMotion A₁ A₂ * v t 0 + effPotentialGrad μ A₁ A₂ (r t) 1) I t ∧
      HasDerivWithinAt (fun s ↦ v s 2) (effPotentialGrad μ A₁ A₂ (r t) 2) I t := by
  have hcomp : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3)),
      HasDerivWithinAt f g I t ↔
        HasDerivWithinAt (fun s ↦ f s 0) (g 0) I t ∧
        HasDerivWithinAt (fun s ↦ f s 1) (g 1) I t ∧
        HasDerivWithinAt (fun s ↦ f s 2) (g 2) I t := fun f g ↦ by
    constructor
    · intro h
      exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp_hasDerivWithinAt t h,
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivWithinAt t h,
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp_hasDerivWithinAt t h⟩
    · rintro ⟨h0, h1, h2⟩
      have hpi : HasDerivWithinAt (fun s ↦ (f s).ofLp) g.ofLp I t :=
        hasDerivWithinAt_pi.mpr ((forall_fin_three _).mpr ⟨h0, h1, h2⟩)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivWithinAt t hpi
  constructor
  · intro h
    have h1 : HasDerivWithinAt r (cr3bpField μ A₁ A₂ (r t, v t)).1 I t :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t h
    have h2 : HasDerivWithinAt v (cr3bpField μ A₁ A₂ (r t, v t)).2 I t :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t h
    rw [cr3bpField_def] at h1 h2
    obtain ⟨hr0, hr1, hr2⟩ := (hcomp r (v t)).mp h1
    obtain ⟨hv0, hv1, hv2⟩ := (hcomp v _).mp h2
    exact ⟨hr0, hr1, hr2, hv0, hv1, hv2⟩
  · rintro ⟨hr0, hr1, hr2, hv0, hv1, hv2⟩
    refine ((hcomp r (v t)).mpr ⟨hr0, hr1, hr2⟩).prodMk ((hcomp v _).mpr ?_)
    exact ⟨hv0, hv1, hv2⟩

end SmoothnessAndGradient

/-! ### 3. Nondimensionalization scaling law and inertial–synodic equivalence -/

section ScalingAndEquivalence

/-- Exact time-scale and phase scaling identities:
$T_* n_{\mathrm{dim}} = n$ and $n_{\mathrm{dim}}(T_* t - T_0) = n(t - T_0 / T_*)$. -/
theorem dimMeanMotion_mul_timeUnit {G M₁ M₂ d : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ : ℝ) :
    let Tstar := Real.sqrt (d ^ 3 / (G * (M₁ + M₂)))
    let A₁ := oblatenessParam J₂₁ R₁ d
    let A₂ := oblatenessParam J₂₂ R₂ d
    Tstar * dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ = oblateMeanMotion A₁ A₂ ∧
      ∀ T₀ t : ℝ,
        dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ * (Tstar * t - T₀) =
          oblateMeanMotion A₁ A₂ * (t - T₀ / Tstar) := by
  intro Tstar A₁ A₂
  have hTstar : 0 < Tstar := Real.sqrt_pos.mpr (by positivity)
  have hprod : Tstar * dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ = oblateMeanMotion A₁ A₂ := by
    rw [dimMeanMotion_def, oblateMeanMotion_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [Tstar, A₁, A₂]
    field_simp [hd.ne', (by positivity : G * (M₁ + M₂) ≠ 0)]
  refine ⟨hprod, fun T₀ t ↦ ?_⟩
  calc
    dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ * (Tstar * t - T₀)
        = (Tstar * dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂) * (t - T₀ / Tstar) := by
          field_simp [hTstar.ne']
    _ = oblateMeanMotion A₁ A₂ * (t - T₀ / Tstar) := by rw [hprod]

/-- Exact dimensional-to-normalized gravitational potential scaling law:
$U_{\mathrm{dim}}(d\mathbf{r}) = \frac{d^2}{T_*^2} U(\mathbf{r})$. -/
theorem dimJ2Potential_smul {G M₁ M₂ d : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    let Tstar := Real.sqrt (d ^ 3 / (G * (M₁ + M₂)))
    let μ := M₂ / (M₁ + M₂)
    let A₁ := oblatenessParam J₂₁ R₁ d
    let A₂ := oblatenessParam J₂₂ R₂ d
    dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ (d • r) =
      (d ^ 2 / Tstar ^ 2) * gravPotential μ A₁ A₂ r := by
  intro Tstar μ A₁ A₂
  have hTstar_sq : Tstar ^ 2 = d ^ 3 / (G * (M₁ + M₂)) := Real.sq_sqrt (by positivity)
  have hMsum : M₁ + M₂ ≠ 0 := (add_pos hM₁ hM₂).ne'
  have hscale₁ : ‖d • r - d • primaryOne μ‖ = d * ‖r - primaryOne μ‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  have hscale₂ : ‖d • r - d • primaryTwo μ‖ = d * ‖r - primaryTwo μ‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  have hz : (d • r) 2 = d * r 2 := rfl
  have hcoeff₁ : G * M₁ = (d ^ 3 / Tstar ^ 2) * (1 - μ) := by
    rw [hTstar_sq]; dsimp only [μ]; field_simp [hd.ne', hMsum]; ring
  have hcoeff₂ : G * M₂ = (d ^ 3 / Tstar ^ 2) * μ := by
    rw [hTstar_sq]; dsimp only [μ]; field_simp [hd.ne', hMsum]
  rw [dimJ2Potential_def, gravPotential_def, singleOblateTerm_def, singleOblateTerm_def]
  dsimp only
  rw [hscale₁, hscale₂, hz, hcoeff₁, hcoeff₂]
  dsimp only [A₁, A₂, oblatenessParam]
  rcases eq_or_ne ‖r - primaryOne μ‖ 0 with h1 | h1 <;>
    rcases eq_or_ne ‖r - primaryTwo μ‖ 0 with h2 | h2
  · simp [h1, h2]
  · simp [h1]; field_simp [hd.ne', h2]
  · simp [h2]; field_simp [hd.ne', h1]
  · field_simp [hd.ne', h1, h2]

/-- Gradient scaling law for the dimensional gravitational potential:
$\nabla_{\mathbf{R}} U_{\mathrm{dim}}(d\mathbf{r}) = \frac{d}{T_*^2}\nabla U(\mathbf{r})$. -/
theorem hasGradientAt_dimJ2Potential_smul {G M₁ M₂ d : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ : ℝ) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain (M₂ / (M₁ + M₂))) :
    let Tstar := Real.sqrt (d ^ 3 / (G * (M₁ + M₂)))
    let μ := M₂ / (M₁ + M₂)
    let A₁ := oblatenessParam J₂₁ R₁ d
    let A₂ := oblatenessParam J₂₂ R₂ d
    HasGradientAt (dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂)
      ((d / Tstar ^ 2) • gravPotentialGrad μ A₁ A₂ r) (d • r) := by
  intro Tstar μ A₁ A₂
  have hg := hasGradientAt_gravPotential (A₁ := A₁) (A₂ := A₂) hr
  have hsm : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 3) ↦ d⁻¹ • R)
      (d⁻¹ • ContinuousLinearMap.id ℝ _) (d • r) :=
    (hasFDerivAt_id (d • r)).const_smul d⁻¹
  have heval : d⁻¹ • (d • r) = r := by rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  have hg' : HasFDerivAt (gravPotential μ A₁ A₂)
      (toDual ℝ (EuclideanSpace ℝ (Fin 3)) (gravPotentialGrad μ A₁ A₂ r)) (d⁻¹ • (d • r)) := by
    simpa only [heval] using hg.hasFDerivAt
  have hc := (hg'.comp (d • r) hsm).const_mul (d ^ 2 / Tstar ^ 2)
  have hfun : (fun R : EuclideanSpace ℝ (Fin 3) ↦
      (d ^ 2 / Tstar ^ 2) * gravPotential μ A₁ A₂ (d⁻¹ • R)) =
      dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ := by
    funext R
    have hdim := dimJ2Potential_smul hG hM₁ hM₂ hd R₁ R₂ J₂₁ J₂₂ (d⁻¹ • R)
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul] at hdim
    exact hdim.symm
  have hgrad := hc.hasGradientAt
  have heq_f : (fun R : EuclideanSpace ℝ (Fin 3) ↦
      (d ^ 2 / Tstar ^ 2) * (gravPotential μ A₁ A₂ ∘ fun R ↦ d⁻¹ • R) R) =
      dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ := hfun
  rw [heq_f] at hgrad
  have hvec : (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      ((d ^ 2 / Tstar ^ 2) • ((toDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (gravPotentialGrad μ A₁ A₂ r)).comp (d⁻¹ • ContinuousLinearMap.id ℝ _)) =
      (d / Tstar ^ 2) • gravPotentialGrad μ A₁ A₂ r := by
    apply (toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    ext x
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      LinearIsometryEquiv.apply_symm_apply, toDual_apply_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    have hmul : d ^ 2 / Tstar ^ 2 * d⁻¹ = d / Tstar ^ 2 := by field_simp [hd.ne']
    rw [← mul_assoc, hmul]
  rwa [hvec] at hgrad

/-- Scaling law for the dimensional inertial potential:
$U_{\mathrm{dim},\mathrm{inert}}(d\mathbf{r}_{\mathrm{inert}}, T_* t) =
\frac{d^2}{T_*^2} U_{\mathrm{inert}}(\mathbf{r}_{\mathrm{inert}}, t)$. -/
theorem dimInertialJ2Potential_smul {G M₁ M₂ d : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ T₀ : ℝ) (r_inert : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let Tstar := Real.sqrt (d ^ 3 / (G * (M₁ + M₂)))
    let μ := M₂ / (M₁ + M₂)
    let A₁ := oblatenessParam J₂₁ R₁ d
    let A₂ := oblatenessParam J₂₂ R₂ d
    dimInertialJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ T₀ (d • r_inert) (Tstar * t) =
      (d ^ 2 / Tstar ^ 2) * inertialGravPotential μ A₁ A₂ (T₀ / Tstar) r_inert t := by
  intro Tstar μ A₁ A₂
  obtain ⟨_, hphase⟩ := dimMeanMotion_mul_timeUnit hG hM₁ hM₂ hd R₁ R₂ J₂₁ J₂₂
  rw [dimInertialJ2Potential_def, inertialGravPotential_def]
  have hrot : synodicRot (dimMeanMotion G M₁ M₂ d R₁ R₂ J₂₁ J₂₂) T₀ (Tstar * t) =
      synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t := by
    rw [synodicRot_def, synodicRot_def, hphase T₀ t]
  have hvec : WithLp.toLp 2
      (synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t *ᵥ (d • r_inert).ofLp) =
      d • WithLp.toLp 2
        (synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t *ᵥ r_inert.ofLp) := by
    ext i
    simp [Matrix.mulVec_smul]
  rw [hrot, hvec]
  exact dimJ2Potential_smul hG hM₁ hM₂ hd R₁ R₂ J₂₁ J₂₂ _

private lemma oblate_param_eq_of_limit {w₁ w₂ δ₁ δ₂ : ℝ} (hw₁ : w₁ ≠ 0)
    (hlim : ∀ s > 0, w₁ * (δ₁ / (2 * s ^ 3)) + w₂ * (δ₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) = 0) :
    δ₁ = 0 := by
  have hcont : ContinuousAt (fun s : ℝ ↦
      w₁ * δ₁ / 2 + w₂ * (δ₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) * s ^ 3) 0 := by
    fun_prop (disch := positivity)
  have h_tendsto : Tendsto (fun s : ℝ ↦
      w₁ * δ₁ / 2 + w₂ * (δ₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) * s ^ 3)
      (𝓝[>] 0) (𝓝 (w₁ * δ₁ / 2)) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] using hcont.continuousWithinAt.tendsto
  have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      w₁ * δ₁ / 2 + w₂ * (δ₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) * s ^ 3 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    calc w₁ * δ₁ / 2 + w₂ * (δ₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) * s ^ 3
        = s ^ 3 * (w₁ * (δ₁ / (2 * s ^ 3)) + w₂ * (δ₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3))) := by
          field_simp [hs.ne']
      _ = 0 := by rw [hlim s hs, mul_zero]
  have heq := tendsto_nhds_unique h_tendsto (tendsto_const_nhds.congr'
    (by filter_upwards [hzero] with s hs; exact hs.symm))
  have hmul : w₁ * δ₁ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hw₁

/-- **Converse uniqueness of the oblateness parameters** $A_i = J_2^i R_i^2 / d^2$: if
$(A_1, A_2)$ satisfy $U_{\mathrm{dim}}(d\mathbf{r}) = \frac{d^2}{T_*^2} U(\mathbf{r})$ on all
of $\mathcal{D}_\mu$, then necessarily $A_1 = J_2^1 R_1^2 / d^2$ and
$A_2 = J_2^2 R_2^2 / d^2$. -/
theorem oblatenessParam_eq_of_dimJ2Potential_smul {G M₁ M₂ d : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ A₁ A₂ : ℝ)
    (hscale : ∀ r ∈ collisionFreeDomain (M₂ / (M₁ + M₂)),
      dimJ2Potential G M₁ M₂ d R₁ R₂ J₂₁ J₂₂ (d • r) =
        (d ^ 2 / Real.sqrt (d ^ 3 / (G * (M₁ + M₂))) ^ 2) *
          gravPotential (M₂ / (M₁ + M₂)) A₁ A₂ r) :
    A₁ = oblatenessParam J₂₁ R₁ d ∧ A₂ = oblatenessParam J₂₂ R₂ d := by
  set μ := M₂ / (M₁ + M₂)
  set Tstar := Real.sqrt (d ^ 3 / (G * (M₁ + M₂)))
  set A₁' := oblatenessParam J₂₁ R₁ d
  set A₂' := oblatenessParam J₂₂ R₂ d
  have h1_sub_μ : 0 < 1 - μ := by
    dsimp only [μ]; rw [sub_pos, div_lt_one (add_pos hM₁ hM₂)]; linarith
  have hμ_pos : 0 < μ := div_pos hM₂ (add_pos hM₁ hM₂)
  have hdT : 0 < d ^ 2 / Tstar ^ 2 :=
    div_pos (sq_pos_of_pos hd) (sq_pos_of_pos (Real.sqrt_pos.mpr (by positivity)))
  have hgrav : ∀ r ∈ collisionFreeDomain μ,
      gravPotential μ A₁' A₂' r = gravPotential μ A₁ A₂ r := fun r hr ↦ by
    have h0 := hscale r hr
    rw [dimJ2Potential_smul hG hM₁ hM₂ hd R₁ R₂ J₂₁ J₂₂ r] at h0
    exact mul_left_cancel₀ hdT.ne' h0
  have hdist_probe : ∀ (p q : EuclideanSpace ℝ (Fin 3)) (s : ℝ), 0 < s →
      p 0 - q 0 = 1 ∨ p 0 - q 0 = -1 → p 1 = 0 → q 1 = 0 → p 2 = 0 → q 2 = 0 →
      let r : EuclideanSpace ℝ (Fin 3) := p + WithLp.toLp 2 ![0, s, 0]
      ‖r - p‖ = s ∧ ‖r - q‖ = Real.sqrt (1 + s ^ 2) ∧ r 2 = 0 ∧ r ≠ p ∧ r ≠ q := by
    intro p q s hs hdx hp1 hq1 hp2 hq2 r
    have hr0 : r 0 = p 0 := by simp [r]
    have hr1 : r 1 = p 1 + s := by simp [r]
    have hr2 : r 2 = p 2 := by simp [r]
    have hr_sq : ‖r - p‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [hr0, hr1, hr2]
    have hd1 : ‖r - p‖ = s := by
      rw [← Real.sqrt_sq (norm_nonneg (r - p)), hr_sq, Real.sqrt_sq hs.le]
    have hq_sq : ‖r - q‖ ^ 2 = 1 + s ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, hr0, hr1, hr2, hp1, hq1, hp2, hq2, zero_add, sub_zero]
      rcases hdx with hdx | hdx <;> nlinarith [hdx]
    have hd2 : ‖r - q‖ = Real.sqrt (1 + s ^ 2) := by
      rw [← hq_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnp : r ≠ p := fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      linarith
    have hnq : r ≠ q := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      rcases hdx with hdx | hdx <;> linarith
    have hz : r 2 = 0 := by simp [hr2, hp2]
    exact ⟨hd1, hd2, hz, hnp, hnq⟩
  have h1 : A₁' - A₁ = 0 := by
    refine oblate_param_eq_of_limit (w₁ := 1 - μ) (w₂ := μ) (δ₂ := A₂' - A₂) h1_sub_μ.ne'
      fun s hs ↦ ?_
    obtain ⟨hd1, hd2, hz, hnp1, hnp2⟩ := hdist_probe (primaryOne μ) (primaryTwo μ) s hs
      (Or.inl (by simp)) (primaryOne_one μ) (primaryTwo_one μ) (primaryOne_two μ)
      (primaryTwo_two μ)
    have hr := hgrav _ (mem_collisionFreeDomain_iff.mpr ⟨hnp1, hnp2⟩)
    have hsub := sub_eq_zero.mpr hr
    simp only [gravPotential_def, singleOblateTerm_def, hd1, hd2, hz, one_div] at hsub
    norm_num at hsub
    calc (1 - μ) * ((A₁' - A₁) / (2 * s ^ 3)) + μ * ((A₂' - A₂) / (2 * Real.sqrt (1 + s ^ 2) ^ 3))
        = (1 - μ) * (s⁻¹ + A₁' / (2 * s ^ 3)) +
            μ * ((Real.sqrt (1 + s ^ 2))⁻¹ + A₂' / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) -
          ((1 - μ) * (s⁻¹ + A₁ / (2 * s ^ 3)) +
            μ * ((Real.sqrt (1 + s ^ 2))⁻¹ + A₂ / (2 * Real.sqrt (1 + s ^ 2) ^ 3))) := by ring
      _ = 0 := hsub
  have h2 : A₂' - A₂ = 0 := by
    refine oblate_param_eq_of_limit (w₁ := μ) (w₂ := 1 - μ) (δ₂ := A₁' - A₁) hμ_pos.ne'
      fun s hs ↦ ?_
    obtain ⟨hd2, hd1, hz, hnp2, hnp1⟩ := hdist_probe (primaryTwo μ) (primaryOne μ) s hs
      (Or.inr (by simp)) (primaryTwo_one μ) (primaryOne_one μ) (primaryTwo_two μ)
      (primaryOne_two μ)
    have hr := hgrav _ (mem_collisionFreeDomain_iff.mpr ⟨hnp1, hnp2⟩)
    have hsub := sub_eq_zero.mpr hr
    simp only [gravPotential_def, singleOblateTerm_def, hd1, hd2, hz, one_div] at hsub
    norm_num at hsub
    calc μ * ((A₂' - A₂) / (2 * s ^ 3)) + (1 - μ) * ((A₁' - A₁) / (2 * Real.sqrt (1 + s ^ 2) ^ 3))
        = (1 - μ) * ((Real.sqrt (1 + s ^ 2))⁻¹ + A₁' / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) +
            μ * (s⁻¹ + A₂' / (2 * s ^ 3)) -
          ((1 - μ) * ((Real.sqrt (1 + s ^ 2))⁻¹ + A₁ / (2 * Real.sqrt (1 + s ^ 2) ^ 3)) +
            μ * (s⁻¹ + A₂ / (2 * s ^ 3))) := by ring
      _ = 0 := hsub
  exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm⟩

/-- Dimensional-to-normalized inertial ODE equivalence under $A_i = J_2^i R_i^2 / d^2$ and
$(\mathbf{R}_{\mathrm{inert}}(T), T) = (d\mathbf{r}_{\mathrm{inert}}(T / T_*), T_* t)$. -/
theorem hasDerivAt_dimInertial_iff_normInertial {G M₁ M₂ d : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ T₀ : ℝ)
    {r_inert v_inert : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : ∀ s : ℝ, HasDerivAt r_inert (v_inert s) s) :
    let Tstar := Real.sqrt (d ^ 3 / (G * (M₁ + M₂)))
    let μ := M₂ / (M₁ + M₂)
    let A₁ := oblatenessParam J₂₁ R₁ d
    let A₂ := oblatenessParam J₂₂ R₂ d
    let V_dim : ℝ → EuclideanSpace ℝ (Fin 3) := fun T ↦ (d / Tstar) • v_inert (T / Tstar)
    let G_dim : EuclideanSpace ℝ (Fin 3) :=
      (d / Tstar ^ 2) •
        WithLp.toLp 2 ((synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t)ᵀ *ᵥ
          (gravPotentialGrad μ A₁ A₂
            (WithLp.toLp 2 (synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t *ᵥ
              (r_inert t).ofLp))).ofLp)
    let g_norm : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ((synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t)ᵀ *ᵥ
        (gravPotentialGrad μ A₁ A₂
          (WithLp.toLp 2 (synodicRot (oblateMeanMotion A₁ A₂) (T₀ / Tstar) t *ᵥ
            (r_inert t).ofLp))).ofLp)
    (∀ T : ℝ, HasDerivAt (fun S ↦ d • r_inert (S / Tstar)) (V_dim T) T) ∧
      (HasDerivAt V_dim G_dim (Tstar * t) ↔ HasDerivAt v_inert g_norm t) := by
  intro Tstar μ A₁ A₂ V_dim G_dim g_norm
  have hTstar : 0 < Tstar := Real.sqrt_pos.mpr (by positivity)
  have hTdiv : Tstar * t / Tstar = t := by field_simp [hTstar.ne']
  refine ⟨fun T ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun S : ℝ ↦ S / Tstar) Tstar⁻¹ T := by
      simpa only [div_eq_mul_inv, id_eq, one_mul] using (hasDerivAt_id T).mul_const Tstar⁻¹
    have hsm := (hasDerivAt_const T d).smul ((hr (T / Tstar)).scomp T hlin)
    refine hsm.congr_deriv ?_
    simp only [zero_smul, add_zero, smul_smul, div_eq_mul_inv, V_dim]
  · constructor
    · intro hV
      have hlin : HasDerivAt (fun s : ℝ ↦ Tstar * s) Tstar t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul Tstar
      have hcomp := hV.scomp t hlin
      have hfn : (V_dim ∘ fun s ↦ Tstar * s) = fun s ↦ (d / Tstar) • v_inert s := by
        funext s; simp only [Function.comp_def, V_dim]; congr 2; field_simp [hTstar.ne']
      rw [hfn] at hcomp
      have hsc := hcomp.const_smul (Tstar / d)
      have hfn2 : ((Tstar / d) • fun s ↦ (d / Tstar) • v_inert s) = v_inert := by
        funext s
        simp only [Pi.smul_apply, smul_smul]
        rw [show Tstar / d * (d / Tstar) = 1 from by field_simp [hd.ne', hTstar.ne'], one_smul]
      rw [hfn2] at hsc
      refine hsc.congr_deriv ?_
      simp only [G_dim, g_norm, smul_smul]
      rw [show Tstar / d * (Tstar * (d / Tstar ^ 2)) = 1 from by
        field_simp [hd.ne', hTstar.ne'], one_smul]
    · intro hv
      have hlin : HasDerivAt (fun T : ℝ ↦ T / Tstar) Tstar⁻¹ (Tstar * t) := by
        simpa only [div_eq_mul_inv, id_eq, one_mul] using
          (hasDerivAt_id (Tstar * t)).mul_const Tstar⁻¹
      have hv' : HasDerivAt v_inert g_norm (Tstar * t / Tstar) := by rwa [hTdiv]
      have hcomp := (hv'.scomp (Tstar * t) hlin).const_smul (d / Tstar)
      refine hcomp.congr_deriv ?_
      simp only [G_dim, g_norm, smul_smul]
      congr 1; field_simp [hd.ne', hTstar.ne']

/-- Collision avoidance in inertial coordinates equals membership of the rotated synodic vector in
$\mathcal{D}_\mu$. -/
theorem inertialAvoidsCollision_iff_synodic {μ A₁ A₂ t₀ : ℝ}
    {r_inert : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    (r_inert ≠ inertialPrimaryOne μ A₁ A₂ t₀ t ∧
      r_inert ≠ inertialPrimaryTwo μ A₁ A₂ t₀ t) ↔
      WithLp.toLp 2 (synodicRot (oblateMeanMotion A₁ A₂) t₀ t *ᵥ r_inert.ofLp) ∈
        collisionFreeDomain μ := by
  set M := synodicRot (oblateMeanMotion A₁ A₂) t₀ t
  have hML : Mᵀ * M = 1 := synodicRot_transpose_mul_self _ _ _
  have hMR : M * Mᵀ = 1 := synodicRot_mul_transpose_self _ _ _
  have hprim : ∀ p : EuclideanSpace ℝ (Fin 3),
      r_inert = WithLp.toLp 2 (Mᵀ *ᵥ p.ofLp) ↔ WithLp.toLp 2 (M *ᵥ r_inert.ofLp) = p := by
    intro p
    constructor
    · intro h
      apply_fun (fun v : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)) at h
      simpa only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hMR, Matrix.one_mulVec,
        WithLp.toLp_ofLp] using h
    · intro h
      apply_fun (fun v : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)) at h
      simpa only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hML, Matrix.one_mulVec,
        WithLp.toLp_ofLp] using h
  rw [mem_collisionFreeDomain_iff, inertialPrimaryOne_def, inertialPrimaryTwo_def]
  change (r_inert ≠ WithLp.toLp 2 (Mᵀ *ᵥ (primaryOne μ).ofLp) ∧
      r_inert ≠ WithLp.toLp 2 (Mᵀ *ᵥ (primaryTwo μ).ofLp)) ↔
    WithLp.toLp 2 (M *ᵥ r_inert.ofLp) ≠ primaryOne μ ∧
      WithLp.toLp 2 (M *ᵥ r_inert.ofLp) ≠ primaryTwo μ
  simp only [ne_eq, hprim]

/-- **Inertial-to-synodic ODE equivalence**: along $\mathbf{r}_{\mathrm{inert}}(t) =
\mathbf{R}_3(n(t - t_0))^\top \mathbf{r}_{\mathrm{syn}}(t)$, $\mathbf{r}_{\mathrm{inert}}$ solves
$\ddot{\mathbf{r}}_{\mathrm{inert}} = \nabla_{\mathbf{r}_{\mathrm{inert}}} U_{\mathrm{inert}}$
at time $t$ if and only if $(\mathbf{r}_{\mathrm{syn}}, \dot{\mathbf{r}}_{\mathrm{syn}})$ solves
the autonomous rotating CR3BP system $(\dot{\mathbf{r}}, \dot{\mathbf{v}}) =
X(\mathbf{r}, \mathbf{v})$ at $t$. -/
theorem hasDerivAt_inertial_cr3bp_iff_synodic {μ A₁ A₂ t₀ : ℝ}
    {r_syn v_syn : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : ∀ s : ℝ, HasDerivAt r_syn (v_syn s) s) (hv : DifferentiableAt ℝ v_syn t) :
    let n := oblateMeanMotion A₁ A₂
    let r_inert : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ WithLp.toLp 2 ((synodicRot n t₀ s)ᵀ *ᵥ (r_syn s).ofLp)
    HasDerivAt (deriv r_inert)
      (WithLp.toLp 2 ((synodicRot n t₀ t)ᵀ *ᵥ (gravPotentialGrad μ A₁ A₂ (r_syn t)).ofLp)) t ↔
      HasDerivAt (fun s ↦ (r_syn s, v_syn s)) (cr3bpField μ A₁ A₂ (r_syn t, v_syn t)) t := by
  intro n r_inert
  have hr_lp : ∀ s : ℝ, HasDerivAt (fun u ↦ (r_syn u).ofLp) (v_syn s).ofLp s := fun s ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hr s)
  have hv_lp : HasDerivAt (fun u ↦ (v_syn u).ofLp) (deriv v_syn t).ofLp t :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hv.hasDerivAt
  have hfun_inert : deriv r_inert = fun s ↦
      WithLp.toLp 2 ((synodicRot n t₀ s)ᵀ *ᵥ coriolisVelocity n (r_syn s).ofLp (v_syn s).ofLp) := by
    funext s
    have hds := hasDerivAt_inertialPos_of_synodic n t₀ (hr_lp s)
    have hdr := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt s hds
    exact hdr.deriv
  have hcor := hasDerivAt_inertialVel_of_synodic n t₀ (hr_lp t) hv_lp
  have hcor_lp : HasDerivAt (deriv r_inert)
      (WithLp.toLp 2 ((synodicRot n t₀ t)ᵀ *ᵥ
        coriolisAccel n (r_syn t).ofLp (v_syn t).ofLp (deriv v_syn t).ofLp)) t := by
    have hbase :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hcor
    have hfn : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun s ↦
        (synodicRot n t₀ s)ᵀ *ᵥ coriolisVelocity n (r_syn s).ofLp (v_syn s).ofLp) =
        deriv r_inert := by
      rw [hfun_inert]
      rfl
    exact hfn ▸ hbase
  have hM_inj : Function.Injective (synodicRot n t₀ t)ᵀ.mulVec := by
    intro u₁ u₂ h
    apply_fun (synodicRot n t₀ t).mulVec at h
    simpa only [Matrix.mulVec_mulVec, synodicRot_mul_transpose_self, Matrix.one_mulVec] using h
  constructor
  · intro h_in
    have hacc : coriolisAccel n (r_syn t).ofLp (v_syn t).ofLp (deriv v_syn t).ofLp =
        (gravPotentialGrad μ A₁ A₂ (r_syn t)).ofLp :=
      hM_inj (congrArg WithLp.ofLp (hcor_lp.unique h_in))
    have hv_eq : deriv v_syn t = (cr3bpField μ A₁ A₂ (r_syn t, v_syn t)).2 := by
      refine PiLp.ext ((forall_fin_three _).mpr ⟨?_, ?_, ?_⟩)
      · have hi := congrFun hacc 0
        rw [coriolisAccel_apply_zero] at hi
        simp only [cr3bpField_def, effPotentialGrad_def, PiLp.add_apply, Matrix.cons_val_zero]
        linarith
      · have hi := congrFun hacc 1
        rw [coriolisAccel_apply_one] at hi
        simp only [cr3bpField_def, effPotentialGrad_def, PiLp.add_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        linarith
      · have hi := congrFun hacc 2
        rw [coriolisAccel_apply_two] at hi
        simp only [cr3bpField_def, effPotentialGrad_def, PiLp.add_apply, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_add]
        exact hi
    have hv_has : HasDerivAt v_syn (cr3bpField μ A₁ A₂ (r_syn t, v_syn t)).2 t :=
      hv_eq ▸ hv.hasDerivAt
    exact (hr t).prodMk hv_has
  · intro h_syn
    have hv_s : HasDerivAt v_syn (cr3bpField μ A₁ A₂ (r_syn t, v_syn t)).2 t :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt t h_syn
    have hv_uniq := hv_s.unique hv.hasDerivAt
    have hacc : coriolisAccel n (r_syn t).ofLp (v_syn t).ofLp (deriv v_syn t).ofLp =
        (gravPotentialGrad μ A₁ A₂ (r_syn t)).ofLp := by
      refine funext ((forall_fin_three _).mpr ⟨?_, ?_, ?_⟩)
      · have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hv_uniq
        rw [coriolisAccel_apply_zero]
        simp only [cr3bpField_def, effPotentialGrad_def, PiLp.add_apply,
          Matrix.cons_val_zero] at hi
        linarith
      · have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hv_uniq
        rw [coriolisAccel_apply_one]
        simp only [cr3bpField_def, effPotentialGrad_def, PiLp.add_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero] at hi
        linarith
      · have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hv_uniq
        rw [coriolisAccel_apply_two]
        simp only [cr3bpField_def, effPotentialGrad_def, PiLp.add_apply, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_add] at hi
        exact hi.symm
    simpa only [hacc, WithLp.toLp_ofLp] using hcor_lp

end ScalingAndEquivalence

/-! ### 4. Jacobi conservation, Hill regions, and $xz$-plane time-reversal symmetry -/

section JacobiAndSymmetry

/-- Vanishing of the time derivative of the Jacobi constant along any integral curve of
`PaperLib.Dynamics.cr3bpField` in $\mathcal{D}_\mu$. -/
theorem hasDerivWithinAt_jacobiConstant_eq_zero {μ A₁ A₂ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {t : ℝ}
    (hr : r t ∈ collisionFreeDomain μ)
    (hsol : HasDerivWithinAt (fun s ↦ (r s, v s)) (cr3bpField μ A₁ A₂ (r t, v t)) I t) :
    HasDerivWithinAt (fun s ↦ jacobiConstant μ A₁ A₂ (r s) (v s)) 0 I t := by
  have hr' : HasDerivWithinAt r (v t) I t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hv' : HasDerivWithinAt v (cr3bpField μ A₁ A₂ (r t, v t)).2 I t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hpot : HasDerivWithinAt (fun s ↦ effPotential μ A₁ A₂ (r s))
      (⟪effPotentialGrad μ A₁ A₂ (r t), v t⟫_ℝ) I t := by
    have hg := (hasGradientAt_effPotential (A₁ := A₁) (A₂ := A₂) hr).hasFDerivAt
    simpa only [Function.comp_def, toDual_apply_apply] using hg.comp_hasDerivWithinAt t hr'
  have hkin : HasDerivWithinAt (fun s ↦ ‖v s‖ ^ 2)
      (2 * ⟪v t, (cr3bpField μ A₁ A₂ (r t, v t)).2⟫_ℝ) I t := by
    have hsq := (hasStrictFDerivAt_norm_sq (v t)).hasFDerivAt.comp_hasDerivWithinAt t hv'
    simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat] using hsq
  refine ((hpot.const_mul 2).sub hkin).congr_deriv ?_
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, Fin.isValue, cr3bpField_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Constancy of the Jacobi integral along any trajectory of `PaperLib.Dynamics.cr3bpField` on
a connected subset $I \subseteq \mathbb{R}$. -/
theorem jacobiConstant_eq_const_of_isPreconnected {μ A₁ A₂ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsPreconnected I)
    (hr : ∀ t ∈ I, r t ∈ collisionFreeDomain μ)
    (hsol : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ (r s, v s)) (cr3bpField μ A₁ A₂ (r t, v t)) I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    jacobiConstant μ A₁ A₂ (r t₁) (v t₁) = jacobiConstant μ A₁ A₂ (r t₂) (v t₂) := by
  have hzero : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ jacobiConstant μ A₁ A₂ (r s) (v s)) 0 I t :=
    fun t ht ↦ hasDerivWithinAt_jacobiConstant_eq_zero (hr t ht) (hsol t ht)
  have hdist := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hzero
    (fun _ _ ↦ by simp) ht₂ ht₁
  simp only [zero_mul, Real.norm_eq_abs] at hdist
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hdist)

/-- Energy-speed relation $2\Omega(\mathbf{r}) - C_J(\mathbf{r}, \mathbf{v}) = \Vert \mathbf{v}
\Vert^2$. -/
theorem two_mul_effPotential_sub_jacobiConstant (μ A₁ A₂ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    2 * effPotential μ A₁ A₂ r - jacobiConstant μ A₁ A₂ r v = ‖v‖ ^ 2 := by
  rw [jacobiConstant_def]; ring

/-- Any collision-free state with Jacobi constant $C$ places its position in the Hill region
$\mathcal{H}(C)$. -/
theorem mem_hillRegion_of_jacobiConstant {μ A₁ A₂ C : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain μ) (hCJ : jacobiConstant μ A₁ A₂ r v = C) :
    r ∈ hillRegion μ A₁ A₂ C := by
  refine ⟨hr, ?_⟩
  have hsq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
  rw [← two_mul_effPotential_sub_jacobiConstant μ A₁ A₂ r v, hCJ] at hsq
  linarith

/-- On the zero-velocity boundary $2\Omega(\mathbf{r}) = C_J(\mathbf{r}, \mathbf{v})$, speed
vanishes: $2\Omega(\mathbf{r}) = C$ if and only if $\mathbf{v} = \mathbf{0}$. -/
theorem two_mul_effPotential_eq_iff_vel_eq_zero {μ A₁ A₂ C : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hCJ : jacobiConstant μ A₁ A₂ r v = C) :
    2 * effPotential μ A₁ A₂ r = C ↔ v = 0 := by
  have h := two_mul_effPotential_sub_jacobiConstant μ A₁ A₂ r v
  rw [hCJ] at h
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← h, sub_eq_zero]

private lemma norm_xzSymmetryPos_sub_primary (r p : EuclideanSpace ℝ (Fin 3))
    (hp1 : p 1 = 0) : ‖xzSymmetryPos r - p‖ = ‖r - p‖ := by
  have hsq : ‖xzSymmetryPos r - p‖ ^ 2 = ‖r - p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [PiLp.sub_apply, xzSymmetryPos_zero, xzSymmetryPos_one, xzSymmetryPos_two, hp1]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (xzSymmetryPos r - p)), hsq, Real.sqrt_sq (norm_nonneg (r - p))]

/-- The $xz$-plane spatial reflection preserves the collision-free domain $\mathcal{D}_\mu$. -/
@[grind =]
theorem mem_collisionFreeDomain_xzSymmetryPos_iff {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    xzSymmetryPos r ∈ collisionFreeDomain μ ↔ r ∈ collisionFreeDomain μ := by
  have h1 : xzSymmetryPos (primaryOne μ) = primaryOne μ := by ext i; fin_cases i <;> simp
  have h2 : xzSymmetryPos (primaryTwo μ) = primaryTwo μ := by ext i; fin_cases i <;> simp
  rw [mem_collisionFreeDomain_iff, mem_collisionFreeDomain_iff]
  refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨fun h ↦ hp1 (h ▸ h1), fun h ↦ hp2 (h ▸ h2)⟩,
    fun ⟨hp1, hp2⟩ ↦ ⟨fun h ↦ hp1 ?_, fun h ↦ hp2 ?_⟩⟩
  · have := congrArg xzSymmetryPos h; simpa only [xzSymmetryPos_involutive, h1] using this
  · have := congrArg xzSymmetryPos h; simpa only [xzSymmetryPos_involutive, h2] using this

/-- Spatial $xz$-plane reflection invariance of the gravitational potential. -/
@[simp, grind =]
theorem gravPotential_xzSymmetryPos (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravPotential μ A₁ A₂ (xzSymmetryPos r) = gravPotential μ A₁ A₂ r := by
  have hnorm1 := norm_xzSymmetryPos_sub_primary r (primaryOne μ) (primaryOne_one μ)
  have hnorm2 := norm_xzSymmetryPos_sub_primary r (primaryTwo μ) (primaryTwo_one μ)
  simp only [gravPotential_def, singleOblateTerm_def, hnorm1, hnorm2, xzSymmetryPos_two]

/-- Spatial $xz$-plane reflection invariance of the effective potential. -/
@[simp, grind =]
theorem effPotential_xzSymmetryPos (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effPotential μ A₁ A₂ (xzSymmetryPos r) = effPotential μ A₁ A₂ r := by
  simp only [effPotential_def, xzSymmetryPos_zero, xzSymmetryPos_one,
    gravPotential_xzSymmetryPos, neg_sq]

/-- Spatial $xz$-plane time-reversal invariance of the Jacobi constant. -/
@[simp, grind =]
theorem jacobiConstant_xzSymmetryPos (μ A₁ A₂ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    jacobiConstant μ A₁ A₂ (xzSymmetryPos r) (-xzSymmetryPos v) =
      jacobiConstant μ A₁ A₂ r v := by
  rw [jacobiConstant_def, jacobiConstant_def, norm_neg, xzSymmetryPos.norm_map,
    effPotential_xzSymmetryPos]

/-- Phase-space $xz$-plane involution invariance of the Jacobi constant. -/
@[grind =]
theorem jacobiConstant_xzSymmetry (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    jacobiConstant μ A₁ A₂ (xzSymmetry z).1 (xzSymmetry z).2 =
      jacobiConstant μ A₁ A₂ z.1 z.2 := by
  simp

/-- Time-reversal anti-equivariance of the CR3BP vector field under
`PaperLib.Dynamics.xzSymmetry`: $X(\mathcal{S}(\mathbf{z})) = -\mathcal{S}(X(\mathbf{z}))$. -/
theorem cr3bpField_xzSymmetry (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpField μ A₁ A₂ (xzSymmetry z) = -(xzSymmetry (cr3bpField μ A₁ A₂ z)) := by
  have hr1 := norm_xzSymmetryPos_sub_primary z.1 (primaryOne μ) (primaryOne_one μ)
  have hr2 := norm_xzSymmetryPos_sub_primary z.1 (primaryTwo μ) (primaryTwo_one μ)
  have hc1 : radialForceCoeff A₁ (primaryOne μ) (xzSymmetryPos z.1) =
      radialForceCoeff A₁ (primaryOne μ) z.1 := by
    simp only [radialForceCoeff_def, hr1, xzSymmetryPos_two]
  have hc2 : radialForceCoeff A₂ (primaryTwo μ) (xzSymmetryPos z.1) =
      radialForceCoeff A₂ (primaryTwo μ) z.1 := by
    simp only [radialForceCoeff_def, hr2, xzSymmetryPos_two]
  have htc1 : verticalForceCoeff A₁ (primaryOne μ) (xzSymmetryPos z.1) =
      verticalForceCoeff A₁ (primaryOne μ) z.1 := by
    simp only [verticalForceCoeff_def, hc1, hr1]
  have htc2 : verticalForceCoeff A₂ (primaryTwo μ) (xzSymmetryPos z.1) =
      verticalForceCoeff A₂ (primaryTwo μ) z.1 := by
    simp only [verticalForceCoeff_def, hc2, hr2]
  refine Prod.ext (PiLp.ext ((forall_fin_three _).mpr ?_)) (PiLp.ext ((forall_fin_three _).mpr ?_))
  · simp [cr3bpField_def]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [cr3bpField_def, xzSymmetry_fst, xzSymmetry_snd, PiLp.neg_apply,
        xzSymmetryPos_zero, xzSymmetryPos_one, effPotentialGrad_zero, hc1, hc2,
        Matrix.cons_val_zero, Prod.snd_neg]
      ring
    · simp only [cr3bpField_def, xzSymmetry_fst, xzSymmetry_snd, PiLp.neg_apply,
        xzSymmetryPos_zero, xzSymmetryPos_one, effPotentialGrad_one, hc1, hc2,
        Matrix.cons_val_one, Matrix.cons_val_zero, Prod.snd_neg]
      ring
    · simp only [cr3bpField_def, xzSymmetry_fst, xzSymmetry_snd, PiLp.neg_apply,
        xzSymmetryPos_two, effPotentialGrad_two, htc1, htc2, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Prod.snd_neg]
      ring

/-- **Time-reversal trajectory symmetry**: $\mathbf{z}(t)$ is an integral curve of $X$ on $I$
if and only if $t \mapsto \mathcal{S}(\mathbf{z}(-t))$ is an integral curve of $X$ on $-I$. -/
theorem hasDerivWithinAt_cr3bp_xzSymmetry_neg_iff {μ A₁ A₂ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    (∀ t ∈ I, HasDerivWithinAt z (cr3bpField μ A₁ A₂ (z t)) I t) ↔
      (∀ t ∈ -I, HasDerivWithinAt (fun s ↦ xzSymmetry (z (-s)))
        (cr3bpField μ A₁ A₂ (xzSymmetry (z (-t)))) (-I) t) := by
  have forward : ∀ (w : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (J : Set ℝ),
      (∀ t ∈ J, HasDerivWithinAt w (cr3bpField μ A₁ A₂ (w t)) J t) →
      (∀ t ∈ -J, HasDerivWithinAt (fun s ↦ xzSymmetry (w (-s)))
        (cr3bpField μ A₁ A₂ (xzSymmetry (w (-t)))) (-J) t) := by
    intro w J hw t ht
    have hneg : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (-J) t :=
      (hasDerivAt_neg t).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s ↦ w (-s)) (-(cr3bpField μ A₁ A₂ (w (-t)))) (-J) t := by
      have hm := (hw (-t) (Set.mem_neg.mp ht)).scomp t hneg (fun _ hs ↦ Set.mem_neg.mp hs)
      simpa only [Function.comp_def, neg_smul, one_smul] using hm
    have hlin :=
      xzSymmetry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        t hcomp
    refine hlin.congr_deriv ?_
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_neg, cr3bpField_xzSymmetry]
  refine ⟨forward z I, fun hrev t ht ↦ ?_⟩
  have h1 := forward (fun s ↦ xzSymmetry (z (-s))) (-I) hrev t (by simpa using ht)
  simpa only [neg_neg, xzSymmetry_involutive] using h1

end JacobiAndSymmetry

end PaperLib.Dynamics
