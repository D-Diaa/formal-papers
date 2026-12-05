module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Spatial Circular Restricted Three-Body Problem: Synodic Geometry and Dynamics

Self-contained development of the spatial Circular Restricted Three-Body Problem (CR3BP) in
dimensionless synodic rotating coordinates on Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)`
equipped with its $L^2$ inner product and norm, verified using standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.cr3bpMassRatio`: CR3BP mass parameter $\mu = m_2 / (m_1 + m_2)$.
- `PaperLib.Dynamics.cr3bpPrimary1`, `PaperLib.Dynamics.cr3bpPrimary2`,
  `PaperLib.Dynamics.cr3bpDist1`, `PaperLib.Dynamics.cr3bpDist2`,
  `PaperLib.Dynamics.IsCR3BPCollisionFree`: synodic primary positions, primary distances, and
  collision-free predicate.
- `PaperLib.Dynamics.cr3bpPotential`, `PaperLib.Dynamics.cr3bpGrad`: effective potential and
  explicit synodic gradient vector field.
- `PaperLib.Dynamics.cr3bpCoriolis`, `PaperLib.Dynamics.IsCR3BPSolutionOn`,
  `PaperLib.Dynamics.cr3bpJacobiConstant`: Coriolis operator, synodic ODEs, and Jacobi constant.
- `PaperLib.Dynamics.IsCR3BPEquilibrium`, `PaperLib.Dynamics.cr3bpLagrangeL4`,
  `PaperLib.Dynamics.cr3bpLagrangeL5`: synodic equilibria and triangular Lagrange points.
- `PaperLib.Dynamics.cr3bpCircularOrbit`, `PaperLib.Dynamics.cr3bpPhaseShift`: rotating Kepler
  planar circular orbits and normalized time-phase shifts.

## Main results

- `PaperLib.Dynamics.cr3bpMassRatio_pos`, `PaperLib.Dynamics.cr3bpMassRatio_lt_one`,
  `PaperLib.Dynamics.one_sub_cr3bpMassRatio`: CR3BP mass parameter bounds.
- `PaperLib.Dynamics.cr3bpPrimary1_ne_cr3bpPrimary2`,
  `PaperLib.Dynamics.norm_cr3bpPrimary2_sub_cr3bpPrimary1`,
  `PaperLib.Dynamics.cr3bpDist1_eq_sqrt`, `PaperLib.Dynamics.cr3bpDist2_eq_sqrt`,
  `PaperLib.Dynamics.isOpen_setOf_isCR3BPCollisionFree`: primary separation, distance formulas,
  and openness of the collision-free domain.
- `PaperLib.Dynamics.cr3bpPotential_pos`, `PaperLib.Dynamics.cr3bpGrad_eq_planar_sub`,
  `PaperLib.Dynamics.hasGradientAt_cr3bpPotential`, `PaperLib.Dynamics.continuousAt_cr3bpPotential`,
  `PaperLib.Dynamics.continuousAt_cr3bpGrad`, `PaperLib.Dynamics.hasDerivAt_cr3bpPotential_comp`:
  positivity, Riesz gradient representation, continuity, and curve chain rule.
- `PaperLib.Dynamics.inner_cr3bpCoriolis_self`, `PaperLib.Dynamics.isCR3BPSolutionOn_iff_coords`,
  `PaperLib.Dynamics.hasDerivAt_cr3bpJacobiConstant_of_isCR3BPSolutionOn`,
  `PaperLib.Dynamics.cr3bpJacobiConstant_eq_of_isCR3BPSolutionOn`,
  `PaperLib.Dynamics.cr3bpJacobiConstant_le_two_mul_cr3bpPotential`: Coriolis skew-orthogonality,
  coordinate equivalence, Jacobi conservation, and Hill region bound.
- `PaperLib.Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium`,
  `PaperLib.Dynamics.isCR3BPEquilibrium_iff_isCR3BPSolutionOn_const_univ`,
  `PaperLib.Dynamics.IsCR3BPEquilibrium.apply_two_eq_zero`,
  `PaperLib.Dynamics.isCR3BPEquilibrium_cr3bpLagrangeL4`,
  `PaperLib.Dynamics.isCR3BPEquilibrium_cr3bpLagrangeL5`,
  `PaperLib.Dynamics.cr3bpLagrangeL4_ne_cr3bpLagrangeL5`,
  `PaperLib.Dynamics.norm_cr3bpLagrangeL4_sub_cr3bpLagrangeL5`,
  `PaperLib.Dynamics.existsUnique_collinear_L1`, `PaperLib.Dynamics.existsUnique_collinear_L2`,
  `PaperLib.Dynamics.existsUnique_collinear_L3`: triangular and collinear Euler–Lagrange
  equilibria.
- `PaperLib.Dynamics.continuous_cr3bpCircularOrbit`,
  `PaperLib.Dynamics.periodic_cr3bpCircularOrbit`,
  `PaperLib.Dynamics.isCR3BPSolutionOn_cr3bpCircularOrbit`,
  `PaperLib.Dynamics.cr3bpJacobiConstant_cr3bpCircularOrbit`,
  `PaperLib.Dynamics.isCR3BPSolutionOn_cr3bpCircularOrbit_four`,
  `PaperLib.Dynamics.cr3bpCircularOrbit_four_zero_ne`,
  `PaperLib.Dynamics.IsCR3BPSolutionOn.cr3bpPhaseShift`,
  `PaperLib.Dynamics.periodic_cr3bpPhaseShift`, `PaperLib.Dynamics.cr3bpPhaseShift_zero`,
  `PaperLib.Dynamics.cr3bpPhaseShift_one`, `PaperLib.Dynamics.cr3bpPhaseShift_periodic_left`,
  `PaperLib.Dynamics.continuous_cr3bpPhaseShift_uncurry`: rotating Kepler periodic circular
  orbits and phase shifts.

## References

- Kenneth R. Meyer and Daniel C. Offin, *Introduction to Hamiltonian Dynamical Systems and the
  N-Body Problem*, 3rd ed., Applied Mathematical Sciences 90, Springer, Cham, 2017,
  ISBN 978-3-319-53690-3, DOI `10.1007/978-3-319-53691-0`.
- Carl Ludwig Siegel and Jürgen K. Moser, *Lectures on Celestial Mechanics*, Die Grundlehren der
  mathematischen Wissenschaften 187, Springer-Verlag, Berlin, 1971,
  ISBN 978-3-540-58656-2, DOI `10.1007/978-3-642-87284-6`.
- Vladimir I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer-Verlag, New York, 1989,
  ISBN 978-0-387-96890-2, DOI `10.1007/978-1-4757-2063-1`.
- Gerard Gómez, Wang Sang Koon, Martin W. Lo, Jerrold E. Marsden, Josep J. Masdemont, and
  Shane D. Ross, *Connecting orbits and invariant manifolds in the spatial restricted three-body
  problem*, Nonlinearity 17 (2004), no. 5, DOI `10.1088/0951-7715/17/5/002`.
- Àngel Jorba and Josep J. Masdemont, *Dynamics in the center manifold of the collinear points of
  the restricted three body problem*, Physica D: Nonlinear Phenomena 132 (1999),
  DOI `10.1016/s0167-2789(99)00042-1`.

## Tags

restricted three-body problem, CR3BP, Jacobi integral, Lagrange points, celestial mechanics
-/

public section

namespace PaperLib.Dynamics

open scoped InnerProductSpace

/-! ### Private Euclidean 3-space coordinate helpers -/

private lemma continuous_toLp_three {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun x ↦ (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] : EuclideanSpace ℝ (Fin 3))) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  refine e.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma continuousAt_toLp_three {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ} {x : X}
    (h₀ : ContinuousAt f₀ x) (h₁ : ContinuousAt f₁ x) (h₂ : ContinuousAt f₂ x) :
    ContinuousAt (fun y ↦ (WithLp.toLp 2 ![f₀ y, f₁ y, f₂ y] : EuclideanSpace ℝ (Fin 3))) x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  refine e.continuous.continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma hasDerivAt_toLp_three {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s : ℝ ↦ (![f₀ s, f₁ s, f₂ s] : Fin 3 → ℝ)) ![d₀, d₁, d₂] t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-! ### Mass ratio and synodic primary geometry -/

section Primaries

/-- Dimensionless mass ratio $\mu = m_2 / (m_1 + m_2)$ of the circular restricted three-body
problem associated with primary masses $m_1$ and $m_2$. -/
noncomputable def cr3bpMassRatio (m₁ m₂ : ℝ) : ℝ := m₂ / (m₁ + m₂)

lemma cr3bpMassRatio_def (m₁ m₂ : ℝ) : cr3bpMassRatio m₁ m₂ = m₂ / (m₁ + m₂) := by rfl

@[grind =]
lemma cr3bpMassRatio_apply (m₁ m₂ : ℝ) : cr3bpMassRatio m₁ m₂ = m₂ / (m₁ + m₂) := by rfl

/-- For strictly positive primary masses $m_1, m_2 > 0$, the CR3BP mass ratio is strictly
positive. -/
theorem cr3bpMassRatio_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < cr3bpMassRatio m₁ m₂ :=
  div_pos hm₂ (add_pos hm₁ hm₂)

/-- For strictly positive primary masses $m_1, m_2 > 0$, the CR3BP mass ratio is strictly less than
$1$. -/
theorem cr3bpMassRatio_lt_one {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    cr3bpMassRatio m₁ m₂ < 1 :=
  (div_lt_one (add_pos hm₁ hm₂)).mpr (lt_add_of_pos_left m₂ hm₁)

/-- For strictly positive primary masses $m_1, m_2 > 0$, the complementary primary mass fraction
equals $1 - \mu = m_1 / (m_1 + m_2)$. -/
theorem one_sub_cr3bpMassRatio {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    1 - cr3bpMassRatio m₁ m₂ = m₁ / (m₁ + m₂) := by
  have hsum : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  rw [cr3bpMassRatio_def]
  field_simp [hsum]
  ring

/-- Position $(-\mu, 0, 0)$ of the first primary (of normalized mass $1 - \mu$) in synodic
Euclidean $3$-space. -/
noncomputable def cr3bpPrimary1 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-μ, 0, 0]

lemma cr3bpPrimary1_def (μ : ℝ) : cr3bpPrimary1 μ = WithLp.toLp 2 ![-μ, 0, 0] := by rfl

@[simp, grind =] lemma cr3bpPrimary1_apply_zero (μ : ℝ) : cr3bpPrimary1 μ 0 = -μ := by rfl

@[simp, grind =] lemma cr3bpPrimary1_apply_one (μ : ℝ) : cr3bpPrimary1 μ 1 = 0 := by rfl

@[simp, grind =] lemma cr3bpPrimary1_apply_two (μ : ℝ) : cr3bpPrimary1 μ 2 = 0 := by rfl

/-- Position $(1 - \mu, 0, 0)$ of the second primary (of normalized mass $\mu$) in synodic
Euclidean $3$-space. -/
noncomputable def cr3bpPrimary2 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 - μ, 0, 0]

lemma cr3bpPrimary2_def (μ : ℝ) : cr3bpPrimary2 μ = WithLp.toLp 2 ![1 - μ, 0, 0] := by rfl

@[simp, grind =] lemma cr3bpPrimary2_apply_zero (μ : ℝ) : cr3bpPrimary2 μ 0 = 1 - μ := by rfl

@[simp, grind =] lemma cr3bpPrimary2_apply_one (μ : ℝ) : cr3bpPrimary2 μ 1 = 0 := by rfl

@[simp, grind =] lemma cr3bpPrimary2_apply_two (μ : ℝ) : cr3bpPrimary2 μ 2 = 0 := by rfl

/-- The two synodic primary positions $(-\mu, 0, 0)$ and $(1 - \mu, 0, 0)$ are distinct for every
$\mu \in \mathbb{R}$. -/
theorem cr3bpPrimary1_ne_cr3bpPrimary2 (μ : ℝ) : cr3bpPrimary1 μ ≠ cr3bpPrimary2 μ := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [cr3bpPrimary1_apply_zero, cr3bpPrimary2_apply_zero] at h0
  linarith

/-- The Euclidean separation between `PaperLib.Dynamics.cr3bpPrimary2` and
`PaperLib.Dynamics.cr3bpPrimary1` equals $1$ for every $\mu \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_cr3bpPrimary2_sub_cr3bpPrimary1 (μ : ℝ) :
    ‖cr3bpPrimary2 μ - cr3bpPrimary1 μ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cr3bpPrimary2_apply_zero, cr3bpPrimary1_apply_zero,
    cr3bpPrimary2_apply_one, cr3bpPrimary1_apply_one, cr3bpPrimary2_apply_two,
    cr3bpPrimary1_apply_two, sub_zero, Real.norm_eq_abs, sq_abs]
  have h1 : (1 - μ - -μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 : ℝ) := by ring
  rw [h1, Real.sqrt_one]

/-- Symmetric unit separation `‖cr3bpPrimary1 μ - cr3bpPrimary2 μ‖ = 1`. -/
@[simp, grind =]
theorem norm_cr3bpPrimary1_sub_cr3bpPrimary2 (μ : ℝ) :
    ‖cr3bpPrimary1 μ - cr3bpPrimary2 μ‖ = 1 := by
  rw [norm_sub_rev, norm_cr3bpPrimary2_sub_cr3bpPrimary1]

/-- Euclidean distance $r_1(\mu, q) = \|q - P_1(\mu)\|$ from $q$ to the first primary. -/
noncomputable def cr3bpDist1 (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖q - cr3bpPrimary1 μ‖

lemma cr3bpDist1_def (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpDist1 μ q = ‖q - cr3bpPrimary1 μ‖ := by rfl

/-- Euclidean distance $r_2(\mu, q) = \|q - P_2(\mu)\|$ from $q$ to the second primary. -/
noncomputable def cr3bpDist2 (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖q - cr3bpPrimary2 μ‖

lemma cr3bpDist2_def (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpDist2 μ q = ‖q - cr3bpPrimary2 μ‖ := by rfl

/-- Explicit Cartesian formula $r_1(\mu, q) = \sqrt{(q_0 + \mu)^2 + q_1^2 + q_2^2}$ for the
Euclidean distance to the first primary. -/
theorem cr3bpDist1_eq_sqrt (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpDist1 μ q = Real.sqrt ((q 0 + μ) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  rw [cr3bpDist1_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cr3bpPrimary1_apply_zero, cr3bpPrimary1_apply_one,
    cr3bpPrimary1_apply_two, sub_neg_eq_add, sub_zero, Real.norm_eq_abs, sq_abs]

/-- Explicit Cartesian formula $r_2(\mu, q) = \sqrt{(q_0 - (1 - \mu))^2 + q_1^2 + q_2^2}$ for the
Euclidean distance to the second primary. -/
theorem cr3bpDist2_eq_sqrt (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpDist2 μ q = Real.sqrt ((q 0 - (1 - μ)) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  rw [cr3bpDist2_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cr3bpPrimary2_apply_zero, cr3bpPrimary2_apply_one,
    cr3bpPrimary2_apply_two, sub_zero, Real.norm_eq_abs, sq_abs]

lemma cr3bpDist1_nonneg (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cr3bpDist1 μ q := norm_nonneg _

lemma cr3bpDist2_nonneg (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cr3bpDist2 μ q := norm_nonneg _

@[simp, grind =]
lemma cr3bpDist1_eq_zero_iff {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    cr3bpDist1 μ q = 0 ↔ q = cr3bpPrimary1 μ := by
  rw [cr3bpDist1_def, norm_eq_zero, sub_eq_zero]

@[simp, grind =]
lemma cr3bpDist2_eq_zero_iff {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    cr3bpDist2 μ q = 0 ↔ q = cr3bpPrimary2 μ := by
  rw [cr3bpDist2_def, norm_eq_zero, sub_eq_zero]

@[simp, grind =] lemma cr3bpDist1_cr3bpPrimary1 (μ : ℝ) : cr3bpDist1 μ (cr3bpPrimary1 μ) = 0 := by
  simp

@[simp, grind =] lemma cr3bpDist2_cr3bpPrimary2 (μ : ℝ) : cr3bpDist2 μ (cr3bpPrimary2 μ) = 0 := by
  simp

@[simp, grind =]
lemma cr3bpDist1_cr3bpPrimary2 (μ : ℝ) : cr3bpDist1 μ (cr3bpPrimary2 μ) = 1 :=
  norm_cr3bpPrimary2_sub_cr3bpPrimary1 μ

@[simp, grind =]
lemma cr3bpDist2_cr3bpPrimary1 (μ : ℝ) : cr3bpDist2 μ (cr3bpPrimary1 μ) = 1 :=
  norm_cr3bpPrimary1_sub_cr3bpPrimary2 μ

/-- A point $q \in \mathbb{R}^3$ is **CR3BP collision-free** for mass parameter $\mu$ if it
coincides with neither primary position $P_1(\mu)$ nor $P_2(\mu)$. -/
def IsCR3BPCollisionFree (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  q ≠ cr3bpPrimary1 μ ∧ q ≠ cr3bpPrimary2 μ

lemma isCR3BPCollisionFree_def (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    IsCR3BPCollisionFree μ q = (q ≠ cr3bpPrimary1 μ ∧ q ≠ cr3bpPrimary2 μ) := by rfl

@[grind =]
lemma isCR3BPCollisionFree_iff {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    IsCR3BPCollisionFree μ q ↔ q ≠ cr3bpPrimary1 μ ∧ q ≠ cr3bpPrimary2 μ := by rfl

lemma IsCR3BPCollisionFree.ne_cr3bpPrimary1 {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : q ≠ cr3bpPrimary1 μ := hq.1

lemma IsCR3BPCollisionFree.ne_cr3bpPrimary2 {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : q ≠ cr3bpPrimary2 μ := hq.2

/-- Strict positivity of the distance to the first primary at any collision-free point. -/
theorem IsCR3BPCollisionFree.cr3bpDist1_pos {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : 0 < cr3bpDist1 μ q :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hq.1)

/-- Strict positivity of the distance to the second primary at any collision-free point. -/
theorem IsCR3BPCollisionFree.cr3bpDist2_pos {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : 0 < cr3bpDist2 μ q :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hq.2)

lemma IsCR3BPCollisionFree.cr3bpDist1_ne_zero {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : cr3bpDist1 μ q ≠ 0 := hq.cr3bpDist1_pos.ne'

lemma IsCR3BPCollisionFree.cr3bpDist2_ne_zero {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : cr3bpDist2 μ q ≠ 0 := hq.cr3bpDist2_pos.ne'

/-- The CR3BP collision-free configuration space
$\{q \in \mathbb{R}^3 \mid \mathrm{IsCR3BPCollisionFree}\; \mu\; q\}$ is open in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_setOf_isCR3BPCollisionFree (μ : ℝ) :
    IsOpen {q : EuclideanSpace ℝ (Fin 3) | IsCR3BPCollisionFree μ q} :=
  (isClosed_singleton.isOpen_compl).inter (isClosed_singleton.isOpen_compl)

end Primaries

/-! ### Effective potential and synodic gradient calculus -/

section PotentialAndGradient

/-- Augmented synodic effective potential
$\Omega_\mu(q) = \frac{1}{2}(q_0^2 + q_1^2) + \frac{1 - \mu}{r_1(\mu, q)} + \frac{\mu}{r_2(\mu, q)}$
combining centrifugal and primary Newtonian potentials in the rotating frame. -/
noncomputable def cr3bpPotential (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 0 ^ 2 + q 1 ^ 2) / 2 + (1 - μ) / cr3bpDist1 μ q + μ / cr3bpDist2 μ q

lemma cr3bpPotential_def (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPotential μ q =
      (q 0 ^ 2 + q 1 ^ 2) / 2 + (1 - μ) / cr3bpDist1 μ q + μ / cr3bpDist2 μ q := by rfl

@[grind =]
lemma cr3bpPotential_apply (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPotential μ q =
      (q 0 ^ 2 + q 1 ^ 2) / 2 + (1 - μ) / cr3bpDist1 μ q + μ / cr3bpDist2 μ q := by rfl

/-- For every $\mu \in [0, 1]$ and every collision-free point $q$, the CR3BP effective potential is
strictly positive. -/
theorem cr3bpPotential_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) : 0 < cr3bpPotential μ q := by
  have hr1 : 0 < cr3bpDist1 μ q := hq.cr3bpDist1_pos
  have hr2 : 0 < cr3bpDist2 μ q := hq.cr3bpDist2_pos
  have hcent : 0 ≤ (q 0 ^ 2 + q 1 ^ 2) / 2 := by positivity
  rw [cr3bpPotential_def]
  rcases lt_or_ge μ (1 / 2) with hlt | hge
  · linarith [div_pos (by linarith : 0 < 1 - μ) hr1, div_nonneg hμ0 hr2.le]
  · linarith [div_nonneg (by linarith : 0 ≤ 1 - μ) hr1.le, div_pos (by linarith : 0 < μ) hr2]

/-- Explicit synodic gradient vector field $\nabla \Omega_\mu(q)$ of
`PaperLib.Dynamics.cr3bpPotential` in Cartesian coordinates on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cr3bpGrad (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![q 0 - (1 - μ) * (q 0 + μ) / cr3bpDist1 μ q ^ 3 -
        μ * (q 0 - (1 - μ)) / cr3bpDist2 μ q ^ 3,
      q 1 - (1 - μ) * q 1 / cr3bpDist1 μ q ^ 3 - μ * q 1 / cr3bpDist2 μ q ^ 3,
      -(1 - μ) * q 2 / cr3bpDist1 μ q ^ 3 - μ * q 2 / cr3bpDist2 μ q ^ 3]

lemma cr3bpGrad_def (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGrad μ q =
      WithLp.toLp 2
        ![q 0 - (1 - μ) * (q 0 + μ) / cr3bpDist1 μ q ^ 3 -
            μ * (q 0 - (1 - μ)) / cr3bpDist2 μ q ^ 3,
          q 1 - (1 - μ) * q 1 / cr3bpDist1 μ q ^ 3 - μ * q 1 / cr3bpDist2 μ q ^ 3,
          -(1 - μ) * q 2 / cr3bpDist1 μ q ^ 3 - μ * q 2 / cr3bpDist2 μ q ^ 3] := by rfl

@[simp, grind =]
lemma cr3bpGrad_apply_zero (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGrad μ q 0 =
      q 0 - (1 - μ) * (q 0 + μ) / cr3bpDist1 μ q ^ 3 -
        μ * (q 0 - (1 - μ)) / cr3bpDist2 μ q ^ 3 := by rfl

@[simp, grind =]
lemma cr3bpGrad_apply_one (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGrad μ q 1 =
      q 1 - (1 - μ) * q 1 / cr3bpDist1 μ q ^ 3 - μ * q 1 / cr3bpDist2 μ q ^ 3 := by rfl

@[simp, grind =]
lemma cr3bpGrad_apply_two (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGrad μ q 2 =
      -(1 - μ) * q 2 / cr3bpDist1 μ q ^ 3 - μ * q 2 / cr3bpDist2 μ q ^ 3 := by rfl

/-- Vector decomposition of `PaperLib.Dynamics.cr3bpGrad` into planar centrifugal acceleration
minus the two inverse-cube gravitational attractions toward `PaperLib.Dynamics.cr3bpPrimary1` and
`PaperLib.Dynamics.cr3bpPrimary2`. -/
theorem cr3bpGrad_eq_planar_sub (μ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGrad μ q =
      WithLp.toLp 2 ![q 0, q 1, 0] -
        ((1 - μ) / cr3bpDist1 μ q ^ 3) • (q - cr3bpPrimary1 μ) -
        (μ / cr3bpDist2 μ q ^ 3) • (q - cr3bpPrimary2 μ) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, cr3bpGrad_apply_zero, PiLp.sub_apply, Matrix.cons_val_zero,
      PiLp.smul_apply, smul_eq_mul, cr3bpPrimary1_apply_zero, cr3bpPrimary2_apply_zero]
    ring
  · simp only [Fin.mk_one, cr3bpGrad_apply_one, PiLp.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, cr3bpPrimary1_apply_one,
      cr3bpPrimary2_apply_one]
    ring
  · simp only [Fin.reduceFinMk, cr3bpGrad_apply_two, PiLp.sub_apply, Matrix.cons_val,
      PiLp.smul_apply, smul_eq_mul, cr3bpPrimary1_apply_two, cr3bpPrimary2_apply_two]
    ring

private lemma hasFDerivAt_const_div_norm_sub (c : ℝ) {p q : EuclideanSpace ℝ (Fin 3)}
    (hpq : q ≠ p) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c / ‖y - p‖)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (-((c / ‖q - p‖ ^ 3) • (q - p)))) q := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr hpq
  have hnorm : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
  have htrans : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - p)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q :=
    (hasFDerivAt_id q).sub_const p
  have hinv := ((hasDerivAt_inv hnorm).comp_hasFDerivAt (q - p)
    (TauCeti.hasFDerivAt_norm_of_ne hsub)).comp q htrans
  refine ((hinv.const_mul c).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  field_simp [hnorm]

/-- **Riesz gradient representation**: at every collision-free point $q$, the effective potential
`PaperLib.Dynamics.cr3bpPotential` has Euclidean gradient `PaperLib.Dynamics.cr3bpGrad μ q`. -/
theorem hasGradientAt_cr3bpPotential {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) :
    HasGradientAt (cr3bpPotential μ) (cr3bpGrad μ q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 0
  let π₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 1
  have hsq₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
      (q 0 • π₀ + q 0 • π₀) q := by
    refine ((π₀.hasFDerivAt (x := q)).mul (π₀.hasFDerivAt (x := q))).congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_)
    change y 0 ^ 2 = π₀ y * π₀ y
    rw [sq, PiLp.proj_apply]
  have hsq₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2)
      (q 1 • π₁ + q 1 • π₁) q := by
    refine ((π₁.hasFDerivAt (x := q)).mul (π₁.hasFDerivAt (x := q))).congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_)
    change y 1 ^ 2 = π₁ y * π₁ y
    rw [sq, PiLp.proj_apply]
  have hcent : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 ^ 2 + y 1 ^ 2) / 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![q 0, q 1, 0])) q := by
    refine (((hsq₀.add hsq₁).mul_const (2⁻¹ : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_fderiv ?_
    ext v
    simp only [π₀, π₁, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
      Pi.add_apply, PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hg₁ := hasFDerivAt_const_div_norm_sub (1 - μ) hq.1
  have hg₂ := hasFDerivAt_const_div_norm_sub μ hq.2
  refine (((hcent.add hg₁).add hg₂).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  rw [cr3bpGrad_eq_planar_sub]
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, InnerProductSpace.toDual_apply_apply,
    cr3bpDist1_def, cr3bpDist2_def, inner_sub_left, inner_neg_left]
  ring

/-- Continuity of `PaperLib.Dynamics.cr3bpPotential` at every collision-free point. -/
theorem continuousAt_cr3bpPotential {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) :
    ContinuousAt (cr3bpPotential μ) q :=
  (hasGradientAt_cr3bpPotential hq).differentiableAt.continuousAt

/-- Continuity of `PaperLib.Dynamics.cr3bpGrad` at every collision-free point. -/
theorem continuousAt_cr3bpGrad {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsCR3BPCollisionFree μ q) :
    ContinuousAt (cr3bpGrad μ) q := by
  have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 0).continuous
  have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 1).continuous
  have hc2 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 2).continuous
  have hd1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ cr3bpDist1 μ y ^ 3) :=
    ((continuous_id.sub continuous_const).norm).pow 3
  have hd2 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ cr3bpDist2 μ y ^ 3) :=
    ((continuous_id.sub continuous_const).norm).pow 3
  have hn1 : cr3bpDist1 μ q ^ 3 ≠ 0 := pow_ne_zero 3 hq.cr3bpDist1_ne_zero
  have hn2 : cr3bpDist2 μ q ^ 3 ≠ 0 := pow_ne_zero 3 hq.cr3bpDist2_ne_zero
  refine continuousAt_toLp_three ?_ ?_ ?_
  · exact (hc0.continuousAt.sub
      (((continuous_const.mul (hc0.add continuous_const)).continuousAt).div
        hd1.continuousAt hn1)).sub
      (((continuous_const.mul (hc0.sub continuous_const)).continuousAt).div
        hd2.continuousAt hn2)
  · exact (hc1.continuousAt.sub
      (((continuous_const.mul hc1).continuousAt).div hd1.continuousAt hn1)).sub
      (((continuous_const.mul hc1).continuousAt).div hd2.continuousAt hn2)
  · exact (((continuous_const.mul hc2).continuousAt).div hd1.continuousAt hn1).sub
      (((continuous_const.mul hc2).continuousAt).div hd2.continuousAt hn2)

/-- **Chain rule for the CR3BP effective potential** along any curve differentiable at $t$ and
collision-free at $q(t)$. -/
theorem hasDerivAt_cr3bpPotential_comp {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : IsCR3BPCollisionFree μ (q t))
    (hv : HasDerivAt q v t) :
    HasDerivAt (fun s ↦ cr3bpPotential μ (q s)) (inner ℝ (cr3bpGrad μ (q t)) v) t :=
  ((hasGradientAt_cr3bpPotential hq).hasFDerivAt.comp_hasDerivAt t hv).congr_deriv
    InnerProductSpace.toDual_apply_apply

end PotentialAndGradient

/-! ### Rotating-frame equations of motion and Jacobi integral -/

section EquationsAndJacobi

/-- Synodic Coriolis acceleration operator $v \mapsto (-2 v_1, 2 v_0, 0)$ in the frame rotating
with unit angular velocity about the $q_2$-axis. -/
noncomputable def cr3bpCoriolis (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2 * v 1, 2 * v 0, 0]

lemma cr3bpCoriolis_def (v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoriolis v = WithLp.toLp 2 ![-2 * v 1, 2 * v 0, 0] := by rfl

@[simp, grind =] lemma cr3bpCoriolis_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoriolis v 0 = -2 * v 1 := by rfl

@[simp, grind =] lemma cr3bpCoriolis_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoriolis v 1 = 2 * v 0 := by rfl

@[simp, grind =] lemma cr3bpCoriolis_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoriolis v 2 = 0 := by rfl

@[simp, grind =]
lemma cr3bpCoriolis_zero : cr3bpCoriolis 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Skew-orthogonality $\langle K(v), v \rangle = 0$ of the Coriolis operator, ensuring that the
Coriolis force performs zero instantaneous synodic work. -/
@[simp, grind =]
theorem inner_cr3bpCoriolis_self (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cr3bpCoriolis v) v = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [cr3bpCoriolis_apply_zero, cr3bpCoriolis_apply_one, cr3bpCoriolis_apply_two,
    RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- A curve $q : \mathbb{R} \to \mathbb{R}^3$ is a **CR3BP solution** on $I \subseteq \mathbb{R}$
for mass parameter $\mu$ if at every $t \in I$, $q(t)$ is collision-free, both $q$ and $\dot{q}$
are differentiable at $t$, and $\ddot{q}(t) + K(\dot{q}(t)) = \nabla \Omega_\mu(q(t))$. -/
def IsCR3BPSolutionOn (μ : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, IsCR3BPCollisionFree μ (q t) ∧ DifferentiableAt ℝ q t ∧
    DifferentiableAt ℝ (deriv q) t ∧
    deriv (deriv q) t + cr3bpCoriolis (deriv q t) = cr3bpGrad μ (q t)

lemma isCR3BPSolutionOn_def (μ : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) :
    IsCR3BPSolutionOn μ q I =
      (∀ t ∈ I, IsCR3BPCollisionFree μ (q t) ∧ DifferentiableAt ℝ q t ∧
        DifferentiableAt ℝ (deriv q) t ∧
        deriv (deriv q) t + cr3bpCoriolis (deriv q t) = cr3bpGrad μ (q t)) := by rfl

@[grind =]
lemma isCR3BPSolutionOn_iff {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsCR3BPSolutionOn μ q I ↔
      ∀ t ∈ I, IsCR3BPCollisionFree μ (q t) ∧ DifferentiableAt ℝ q t ∧
        DifferentiableAt ℝ (deriv q) t ∧
        deriv (deriv q) t + cr3bpCoriolis (deriv q t) = cr3bpGrad μ (q t) := by rfl

lemma IsCR3BPSolutionOn.isCR3BPCollisionFree {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hsol : IsCR3BPSolutionOn μ q I) {t : ℝ} (ht : t ∈ I) :
    IsCR3BPCollisionFree μ (q t) := (hsol t ht).1

lemma IsCR3BPSolutionOn.differentiableAt {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hsol : IsCR3BPSolutionOn μ q I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ q t := (hsol t ht).2.1

lemma IsCR3BPSolutionOn.differentiableAt_deriv {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hsol : IsCR3BPSolutionOn μ q I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ (deriv q) t := (hsol t ht).2.2.1

lemma IsCR3BPSolutionOn.deriv_deriv_add_cr3bpCoriolis {μ : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hsol : IsCR3BPSolutionOn μ q I) {t : ℝ}
    (ht : t ∈ I) :
    deriv (deriv q) t + cr3bpCoriolis (deriv q t) = cr3bpGrad μ (q t) := (hsol t ht).2.2.2

lemma IsCR3BPSolutionOn.mono {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)} {I J : Set ℝ}
    (hsol : IsCR3BPSolutionOn μ q I) (hJI : J ⊆ I) : IsCR3BPSolutionOn μ q J :=
  fun t ht ↦ hsol t (hJI ht)

/-- **Scalar coordinate characterization** of `PaperLib.Dynamics.IsCR3BPSolutionOn`: the vector
synodic ODE is equivalent to the classical coupled planar-Coriolis and vertical scalar equations
$\ddot{x} - 2\dot{y} = \partial_x \Omega_\mu$, $\ddot{y} + 2\dot{x} = \partial_y \Omega_\mu$,
and $\ddot{z} = \partial_z \Omega_\mu$. -/
theorem isCR3BPSolutionOn_iff_coords {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsCR3BPSolutionOn μ q I ↔
      ∀ t ∈ I, IsCR3BPCollisionFree μ (q t) ∧ DifferentiableAt ℝ q t ∧
        DifferentiableAt ℝ (deriv q) t ∧
        deriv (deriv q) t 0 - 2 * deriv q t 1 = cr3bpGrad μ (q t) 0 ∧
        deriv (deriv q) t 1 + 2 * deriv q t 0 = cr3bpGrad μ (q t) 1 ∧
        deriv (deriv q) t 2 = cr3bpGrad μ (q t) 2 := by
  rw [isCR3BPSolutionOn_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [PiLp.add_apply, cr3bpCoriolis_apply_zero, cr3bpCoriolis_apply_one,
      cr3bpCoriolis_apply_two, add_zero] at e0 e1 e2
    exact ⟨by linarith, e1, e2⟩
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, cr3bpCoriolis_apply_zero]; linarith [h0]
    · simp only [Fin.mk_one, PiLp.add_apply, cr3bpCoriolis_apply_one]; exact h1
    · simp only [Fin.reduceFinMk, PiLp.add_apply, cr3bpCoriolis_apply_two, add_zero]; exact h2

/-- **Jacobi constant** (Jacobi integral) $C_\mu(q, v) = 2\Omega_\mu(q) - \|v\|^2$ on the synodic
state space. -/
noncomputable def cr3bpJacobiConstant (μ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * cr3bpPotential μ q - ‖v‖ ^ 2

lemma cr3bpJacobiConstant_def (μ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpJacobiConstant μ q v = 2 * cr3bpPotential μ q - ‖v‖ ^ 2 := by rfl

@[grind =]
lemma cr3bpJacobiConstant_apply (μ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpJacobiConstant μ q v = 2 * cr3bpPotential μ q - ‖v‖ ^ 2 := by rfl

/-- Along any CR3BP solution on $I$, the time derivative of the Jacobi constant vanishes at every
point of $I$. -/
theorem hasDerivAt_cr3bpJacobiConstant_of_isCR3BPSolutionOn {μ : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hsol : IsCR3BPSolutionOn μ q I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ cr3bpJacobiConstant μ (q s) (deriv q s)) 0 t := by
  have hpot := (hasDerivAt_cr3bpPotential_comp (hsol.isCR3BPCollisionFree ht)
    (hsol.differentiableAt ht).hasDerivAt).const_mul 2
  have hvel := (hsol.differentiableAt_deriv ht).hasDerivAt.norm_sq
  refine ((hpot.sub hvel).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [← hsol.deriv_deriv_add_cr3bpCoriolis ht, inner_add_left, inner_cr3bpCoriolis_self, add_zero,
    real_inner_comm (deriv q t)]
  ring

/-- **Conservation of the Jacobi integral**: along any CR3BP solution on an order-connected time
set $I \subseteq \mathbb{R}$, `PaperLib.Dynamics.cr3bpJacobiConstant` is constant across $I$. -/
theorem cr3bpJacobiConstant_eq_of_isCR3BPSolutionOn {μ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} [hI : I.OrdConnected] (hsol : IsCR3BPSolutionOn μ q I) {t t₀ : ℝ}
    (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    cr3bpJacobiConstant μ (q t) (deriv q t) = cr3bpJacobiConstant μ (q t₀) (deriv q t₀) := by
  let J : ℝ → ℝ := fun s ↦ cr3bpJacobiConstant μ (q s) (deriv q s)
  have hle_eq : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → J b = J a := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦
        (hasDerivAt_cr3bpJacobiConstant_of_isCR3BPSolutionOn hsol (hsub hτ)).hasDerivWithinAt)
      (fun _ _ ↦ by rw [norm_zero])
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rcases le_total t₀ t with hle | hge
  · exact hle_eq ht₀ ht hle
  · exact (hle_eq ht ht₀ hge).symm

/-- **Hill zero-velocity bound**: $C_\mu(q, v) \le 2\Omega_\mu(q)$ for every state $(q, v)$,
confining synodic trajectories of Jacobi value $C$ to $\{q \mid C \le 2\Omega_\mu(q)\}$. -/
theorem cr3bpJacobiConstant_le_two_mul_cr3bpPotential (μ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpJacobiConstant μ q v ≤ 2 * cr3bpPotential μ q := by
  rw [cr3bpJacobiConstant_def]; linarith [sq_nonneg ‖v‖]

end EquationsAndJacobi

/-! ### Synodic equilibria and triangular & collinear Euler–Lagrange points -/

section EquilibriaAndLagrange

/-- A point $q_0 \in \mathbb{R}^3$ is a **CR3BP equilibrium** for mass parameter $\mu$ if it is
collision-free and is a critical point of the effective potential ($\nabla \Omega_\mu(q_0) = 0$). -/
def IsCR3BPEquilibrium (μ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsCR3BPCollisionFree μ q₀ ∧ cr3bpGrad μ q₀ = 0

lemma isCR3BPEquilibrium_def (μ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) :
    IsCR3BPEquilibrium μ q₀ = (IsCR3BPCollisionFree μ q₀ ∧ cr3bpGrad μ q₀ = 0) := by rfl

@[grind =]
lemma isCR3BPEquilibrium_iff {μ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 3)} :
    IsCR3BPEquilibrium μ q₀ ↔ IsCR3BPCollisionFree μ q₀ ∧ cr3bpGrad μ q₀ = 0 := by rfl

lemma IsCR3BPEquilibrium.isCR3BPCollisionFree {μ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 3)}
    (hq₀ : IsCR3BPEquilibrium μ q₀) : IsCR3BPCollisionFree μ q₀ := hq₀.1

lemma IsCR3BPEquilibrium.cr3bpGrad_eq_zero {μ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 3)}
    (hq₀ : IsCR3BPEquilibrium μ q₀) : cr3bpGrad μ q₀ = 0 := hq₀.2

/-- Every CR3BP equilibrium generates a stationary CR3BP trajectory on any time subset
$I \subseteq \mathbb{R}$. -/
theorem isCR3BPSolutionOn_const_of_isCR3BPEquilibrium {μ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 3)}
    (hq₀ : IsCR3BPEquilibrium μ q₀) (I : Set ℝ) :
    IsCR3BPSolutionOn μ (fun _ ↦ q₀) I := by
  intro t _
  have hd1 : deriv (fun _ : ℝ ↦ q₀) = fun _ ↦ 0 := deriv_const' q₀
  refine ⟨hq₀.1, differentiableAt_const q₀, ?_, ?_⟩
  · rw [hd1]; exact differentiableAt_const 0
  · rw [hd1, deriv_const t (0 : EuclideanSpace ℝ (Fin 3)), cr3bpCoriolis_zero, add_zero, hq₀.2]

/-- A point $q_0$ is a CR3BP equilibrium if and only if the constant curve $t \mapsto q_0$ is a
global CR3BP solution on $\mathbb{R}$. -/
theorem isCR3BPEquilibrium_iff_isCR3BPSolutionOn_const_univ {μ : ℝ}
    {q₀ : EuclideanSpace ℝ (Fin 3)} :
    IsCR3BPEquilibrium μ q₀ ↔ IsCR3BPSolutionOn μ (fun _ ↦ q₀) Set.univ := by
  refine ⟨fun h ↦ isCR3BPSolutionOn_const_of_isCR3BPEquilibrium h Set.univ, fun h ↦ ?_⟩
  obtain ⟨hcf, _, _, heq⟩ := h 0 (Set.mem_univ 0)
  have hd1 : deriv (fun _ : ℝ ↦ q₀) = fun _ ↦ 0 := deriv_const' q₀
  rw [hd1, deriv_const 0 (0 : EuclideanSpace ℝ (Fin 3)), cr3bpCoriolis_zero, add_zero] at heq
  exact ⟨hcf, heq.symm⟩

/-- **Equatorial confinement**: for every $\mu \in [0, 1]$, every CR3BP equilibrium lies in the
orbital plane $q_2 = 0$ of the two primaries. -/
theorem IsCR3BPEquilibrium.apply_two_eq_zero {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : IsCR3BPEquilibrium μ q₀) :
    q₀ 2 = 0 := by
  have hr1 : 0 < cr3bpDist1 μ q₀ ^ 3 := pow_pos hq₀.1.cr3bpDist1_pos 3
  have hr2 : 0 < cr3bpDist2 μ q₀ ^ 3 := pow_pos hq₀.1.cr3bpDist2_pos 3
  have hcoef : 0 < (1 - μ) / cr3bpDist1 μ q₀ ^ 3 + μ / cr3bpDist2 μ q₀ ^ 3 := by
    rcases lt_or_ge μ (1 / 2) with hlt | hge
    · linarith [div_pos (by linarith : 0 < 1 - μ) hr1, div_nonneg hμ0 hr2.le]
    · linarith [div_nonneg (by linarith : 0 ≤ 1 - μ) hr1.le, div_pos (by linarith : 0 < μ) hr2]
  have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hq₀.2
  simp only [cr3bpGrad_apply_two, PiLp.zero_apply] at hz
  have hprod : ((1 - μ) / cr3bpDist1 μ q₀ ^ 3 + μ / cr3bpDist2 μ q₀ ^ 3) * q₀ 2 = 0 := by
    simp only [div_eq_mul_inv] at hz ⊢; linear_combination -hz
  exact (mul_eq_zero.mp hprod).resolve_left hcoef.ne'

/-- Fourth (equilateral triangular) Lagrange point
$L_4(\mu) = (\frac{1}{2} - \mu, \frac{\sqrt{3}}{2}, 0)$. -/
noncomputable def cr3bpLagrangeL4 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2 - μ, Real.sqrt 3 / 2, 0]

lemma cr3bpLagrangeL4_def (μ : ℝ) :
    cr3bpLagrangeL4 μ = WithLp.toLp 2 ![1 / 2 - μ, Real.sqrt 3 / 2, 0] := by rfl

@[simp, grind =] lemma cr3bpLagrangeL4_apply_zero (μ : ℝ) :
    cr3bpLagrangeL4 μ 0 = 1 / 2 - μ := by rfl

@[simp, grind =] lemma cr3bpLagrangeL4_apply_one (μ : ℝ) :
    cr3bpLagrangeL4 μ 1 = Real.sqrt 3 / 2 := by rfl

@[simp, grind =] lemma cr3bpLagrangeL4_apply_two (μ : ℝ) : cr3bpLagrangeL4 μ 2 = 0 := by rfl

/-- Fifth (equilateral triangular) Lagrange point
$L_5(\mu) = (\frac{1}{2} - \mu, -\frac{\sqrt{3}}{2}, 0)$. -/
noncomputable def cr3bpLagrangeL5 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2 - μ, -Real.sqrt 3 / 2, 0]

lemma cr3bpLagrangeL5_def (μ : ℝ) :
    cr3bpLagrangeL5 μ = WithLp.toLp 2 ![1 / 2 - μ, -Real.sqrt 3 / 2, 0] := by rfl

@[simp, grind =] lemma cr3bpLagrangeL5_apply_zero (μ : ℝ) :
    cr3bpLagrangeL5 μ 0 = 1 / 2 - μ := by rfl

@[simp, grind =] lemma cr3bpLagrangeL5_apply_one (μ : ℝ) :
    cr3bpLagrangeL5 μ 1 = -Real.sqrt 3 / 2 := by rfl

@[simp, grind =] lemma cr3bpLagrangeL5_apply_two (μ : ℝ) : cr3bpLagrangeL5 μ 2 = 0 := by rfl

/-- Unit distance from $L_4(\mu)$ to the first primary. -/
@[simp, grind =]
theorem cr3bpDist1_cr3bpLagrangeL4 (μ : ℝ) : cr3bpDist1 μ (cr3bpLagrangeL4 μ) = 1 := by
  rw [cr3bpDist1_eq_sqrt]
  simp only [cr3bpLagrangeL4_apply_zero, cr3bpLagrangeL4_apply_one, cr3bpLagrangeL4_apply_two]
  have h1 : (1 / 2 - μ + μ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
    linear_combination (1 / 4 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  rw [h1, Real.sqrt_one]

/-- Unit distance from $L_4(\mu)$ to the second primary. -/
@[simp, grind =]
theorem cr3bpDist2_cr3bpLagrangeL4 (μ : ℝ) : cr3bpDist2 μ (cr3bpLagrangeL4 μ) = 1 := by
  rw [cr3bpDist2_eq_sqrt]
  simp only [cr3bpLagrangeL4_apply_zero, cr3bpLagrangeL4_apply_one, cr3bpLagrangeL4_apply_two]
  have h1 : (1 / 2 - μ - (1 - μ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
    linear_combination (1 / 4 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  rw [h1, Real.sqrt_one]

/-- Unit distance from $L_5(\mu)$ to the first primary. -/
@[simp, grind =]
theorem cr3bpDist1_cr3bpLagrangeL5 (μ : ℝ) : cr3bpDist1 μ (cr3bpLagrangeL5 μ) = 1 := by
  rw [cr3bpDist1_eq_sqrt]
  simp only [cr3bpLagrangeL5_apply_zero, cr3bpLagrangeL5_apply_one, cr3bpLagrangeL5_apply_two]
  have h1 : (1 / 2 - μ + μ) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
    linear_combination (1 / 4 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  rw [h1, Real.sqrt_one]

/-- Unit distance from $L_5(\mu)$ to the second primary. -/
@[simp, grind =]
theorem cr3bpDist2_cr3bpLagrangeL5 (μ : ℝ) : cr3bpDist2 μ (cr3bpLagrangeL5 μ) = 1 := by
  rw [cr3bpDist2_eq_sqrt]
  simp only [cr3bpLagrangeL5_apply_zero, cr3bpLagrangeL5_apply_one, cr3bpLagrangeL5_apply_two]
  have h1 : (1 / 2 - μ - (1 - μ)) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
    linear_combination (1 / 4 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  rw [h1, Real.sqrt_one]

private lemma isCR3BPEquilibrium_of_dists_eq_one {μ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q 0 = 1 / 2 - μ) (hq2 : q 2 = 0) (hr1 : cr3bpDist1 μ q = 1)
    (hr2 : cr3bpDist2 μ q = 1) : IsCR3BPEquilibrium μ q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, ← cr3bpDist1_eq_zero_iff, hr1]; exact one_ne_zero
  · rw [Ne, ← cr3bpDist2_eq_zero_iff, hr2]; exact one_ne_zero
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, cr3bpGrad_apply_zero, hq0, hr1, hr2, PiLp.zero_apply]; ring
    · simp only [Fin.mk_one, cr3bpGrad_apply_one, hr1, hr2, PiLp.zero_apply]; ring
    · simp only [Fin.reduceFinMk, cr3bpGrad_apply_two, hq2, hr1, hr2, PiLp.zero_apply]; ring

/-- The equilateral triangular point `PaperLib.Dynamics.cr3bpLagrangeL4` is a CR3BP equilibrium
for every $\mu \in \mathbb{R}$. -/
theorem isCR3BPEquilibrium_cr3bpLagrangeL4 (μ : ℝ) :
    IsCR3BPEquilibrium μ (cr3bpLagrangeL4 μ) :=
  isCR3BPEquilibrium_of_dists_eq_one (cr3bpLagrangeL4_apply_zero μ) (cr3bpLagrangeL4_apply_two μ)
    (cr3bpDist1_cr3bpLagrangeL4 μ) (cr3bpDist2_cr3bpLagrangeL4 μ)

/-- The equilateral triangular point `PaperLib.Dynamics.cr3bpLagrangeL5` is a CR3BP equilibrium
for every $\mu \in \mathbb{R}$. -/
theorem isCR3BPEquilibrium_cr3bpLagrangeL5 (μ : ℝ) :
    IsCR3BPEquilibrium μ (cr3bpLagrangeL5 μ) :=
  isCR3BPEquilibrium_of_dists_eq_one (cr3bpLagrangeL5_apply_zero μ) (cr3bpLagrangeL5_apply_two μ)
    (cr3bpDist1_cr3bpLagrangeL5 μ) (cr3bpDist2_cr3bpLagrangeL5 μ)

/-- Exact value $\Omega_\mu(L_4(\mu)) = (3 - \mu + \mu^2) / 2$ of the effective potential at
$L_4(\mu)$. -/
theorem cr3bpPotential_cr3bpLagrangeL4 (μ : ℝ) :
    cr3bpPotential μ (cr3bpLagrangeL4 μ) = (3 - μ + μ ^ 2) / 2 := by
  rw [cr3bpPotential_def, cr3bpDist1_cr3bpLagrangeL4, cr3bpDist2_cr3bpLagrangeL4]
  simp only [cr3bpLagrangeL4_apply_zero, cr3bpLagrangeL4_apply_one]
  linear_combination (1 / 8 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

/-- Exact value $\Omega_\mu(L_5(\mu)) = (3 - \mu + \mu^2) / 2$ of the effective potential at
$L_5(\mu)$. -/
theorem cr3bpPotential_cr3bpLagrangeL5 (μ : ℝ) :
    cr3bpPotential μ (cr3bpLagrangeL5 μ) = (3 - μ + μ ^ 2) / 2 := by
  rw [cr3bpPotential_def, cr3bpDist1_cr3bpLagrangeL5, cr3bpDist2_cr3bpLagrangeL5]
  simp only [cr3bpLagrangeL5_apply_zero, cr3bpLagrangeL5_apply_one]
  linear_combination (1 / 8 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

/-- The two triangular Lagrange points $L_4(\mu)$ and $L_5(\mu)$ are distinct for every
$\mu \in \mathbb{R}$. -/
theorem cr3bpLagrangeL4_ne_cr3bpLagrangeL5 (μ : ℝ) :
    cr3bpLagrangeL4 μ ≠ cr3bpLagrangeL5 μ := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  simp only [cr3bpLagrangeL4_apply_one, cr3bpLagrangeL5_apply_one] at h1
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- The Euclidean separation between the two triangular Lagrange points equals $\sqrt{3}$. -/
@[simp, grind =]
theorem norm_cr3bpLagrangeL4_sub_cr3bpLagrangeL5 (μ : ℝ) :
    ‖cr3bpLagrangeL4 μ - cr3bpLagrangeL5 μ‖ = Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cr3bpLagrangeL4_apply_zero, cr3bpLagrangeL5_apply_zero,
    cr3bpLagrangeL4_apply_one, cr3bpLagrangeL5_apply_one, cr3bpLagrangeL4_apply_two,
    cr3bpLagrangeL5_apply_two, sub_self, Real.norm_eq_abs, sq_abs]
  have h1 : (0 : ℝ) ^ 2 + (Real.sqrt 3 / 2 - -Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 =
      Real.sqrt 3 ^ 2 := by ring
  rw [h1, Real.sqrt_sq (Real.sqrt_nonneg 3)]

/-- Along the synodic $x$-axis $q = (x, 0, 0)$ away from the two primaries $x = -\mu$ and
$x = 1 - \mu$, being a CR3BP equilibrium is equivalent to vanishing of the $0$-th component of
`PaperLib.Dynamics.cr3bpGrad`. -/
theorem isCR3BPEquilibrium_collinear_iff {μ x : ℝ} (hx1 : x ≠ -μ) (hx2 : x ≠ 1 - μ) :
    IsCR3BPEquilibrium μ (WithLp.toLp 2 ![x, 0, 0]) ↔
      cr3bpGrad μ (WithLp.toLp 2 ![x, 0, 0]) 0 = 0 := by
  have hcf : IsCR3BPCollisionFree μ (WithLp.toLp 2 ![x, 0, 0]) :=
    ⟨fun h ↦ hx1 (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h),
      fun h ↦ hx2 (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h)⟩
  rw [isCR3BPEquilibrium_iff, and_iff_right hcf]
  refine ⟨fun h ↦ by rw [h]; rfl, fun h0 ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · simp [cr3bpGrad_apply_one]
  · simp [cr3bpGrad_apply_two]

private lemma cr3bpDist1_collinear (μ x : ℝ) :
    cr3bpDist1 μ (WithLp.toLp 2 ![x, 0, 0]) = |x + μ| := by
  rw [cr3bpDist1_eq_sqrt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]

private lemma cr3bpDist2_collinear (μ x : ℝ) :
    cr3bpDist2 μ (WithLp.toLp 2 ![x, 0, 0]) = |x - (1 - μ)| := by
  rw [cr3bpDist2_eq_sqrt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]

private lemma existsUnique_collinear_of_strictMonoOn {μ a b : ℝ} {S : Set ℝ}
    (hS1 : ∀ x ∈ S, x ≠ -μ) (hS2 : ∀ x ∈ S, x ≠ 1 - μ)
    (hstrict : StrictMonoOn (fun x ↦ cr3bpGrad μ (WithLp.toLp 2 ![x, 0, 0]) 0) S)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ S)
    (hfa : cr3bpGrad μ (WithLp.toLp 2 ![a, 0, 0]) 0 ≤ 0)
    (hfb : 0 ≤ cr3bpGrad μ (WithLp.toLp 2 ![b, 0, 0]) 0) :
    ∃! x : ℝ, x ∈ S ∧ IsCR3BPEquilibrium μ (WithLp.toLp 2 ![x, 0, 0]) := by
  let f : ℝ → ℝ := fun x ↦ cr3bpGrad μ (WithLp.toLp 2 ![x, 0, 0]) 0
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦ by
    have hcf : IsCR3BPCollisionFree μ (WithLp.toLp 2 ![x, 0, 0]) :=
      ⟨fun h ↦ hS1 x (hsub hx) (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h),
        fun h ↦ hS2 x (hsub hx) (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h)⟩
    have hcurve : Continuous (fun y : ℝ ↦ (WithLp.toLp 2 ![y, 0, 0] : EuclideanSpace ℝ (Fin 3))) :=
      continuous_toLp_three continuous_id continuous_const continuous_const
    have hproj0 : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 0).continuous
    exact (hproj0.continuousAt.comp_of_eq
      ((continuousAt_cr3bpGrad hcf).comp_of_eq hcurve.continuousAt rfl) rfl).continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  have hx₀ : x₀ ∈ S := hsub hx₀_mem
  refine ⟨x₀, ⟨hx₀, (isCR3BPEquilibrium_collinear_iff (hS1 x₀ hx₀) (hS2 x₀ hx₀)).mpr hx₀_zero⟩, ?_⟩
  rintro y ⟨hy, hy_eq⟩
  exact hstrict.injOn hy hx₀
    (((isCR3BPEquilibrium_collinear_iff (hS1 y hy) (hS2 y hy)).mp hy_eq).trans hx₀_zero.symm)

/-- **Euler's interior collinear Lagrange point $L_1$**: for every $\mu \in (0, 1)$, there exists a
unique $x \in (-\mu, 1 - \mu)$ such that $(x, 0, 0)$ is a CR3BP equilibrium. -/
theorem existsUnique_collinear_L1 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃! x : ℝ, x ∈ Set.Ioo (-μ) (1 - μ) ∧
      IsCR3BPEquilibrium μ (WithLp.toLp 2 ![x, 0, 0]) := by
  let f : ℝ → ℝ := fun x ↦ cr3bpGrad μ (WithLp.toLp 2 ![x, 0, 0]) 0
  have hf_eq : ∀ {x : ℝ}, x ∈ Set.Ioo (-μ) (1 - μ) →
      f x = x - (1 - μ) / (x + μ) ^ 2 + μ / (1 - μ - x) ^ 2 := fun {x} hx ↦ by
    have h1 : 0 < x + μ := by linarith [hx.1]
    have h2 : 0 < 1 - μ - x := by linarith [hx.2]
    have habs2 : |x - (1 - μ)| = 1 - μ - x := by
      rw [← abs_neg, show -(x - (1 - μ)) = 1 - μ - x by ring, abs_of_pos h2]
    dsimp only [f]
    rw [cr3bpGrad_apply_zero, cr3bpDist1_collinear, cr3bpDist2_collinear, abs_of_pos h1, habs2]
    simp only [Matrix.cons_val_zero]; field_simp [h1.ne', h2.ne']; ring
  let a : ℝ := -μ + (1 - μ) / 3
  let b : ℝ := 1 - μ - μ / 3
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo (-μ) (1 - μ) := fun x hx ↦
    ⟨by dsimp only [a] at hx; linarith [hx.1], by dsimp only [b] at hx; linarith [hx.2]⟩
  refine existsUnique_collinear_of_strictMonoOn (fun _ hx ↦ hx.1.ne') (fun _ hx ↦ hx.2.ne)
    (fun x hx y hy hxy ↦ ?_) hab hsub ?_ ?_
  · change f x < f y; rw [hf_eq hx, hf_eq hy]
    have hx1 : 0 < x + μ := by linarith [hx.1]
    have hy2 : 0 < 1 - μ - y := by linarith [hy.2]
    have hterm1 : (1 - μ) / (y + μ) ^ 2 < (1 - μ) / (x + μ) ^ 2 := by gcongr
    have hterm2 : μ / (1 - μ - x) ^ 2 < μ / (1 - μ - y) ^ 2 := by gcongr
    linarith
  · change f a ≤ 0; rw [hf_eq (hsub (Set.left_mem_Icc.mpr hab))]; dsimp only [a]
    have hden1 : (1 - μ) / (-μ + (1 - μ) / 3 + μ) ^ 2 = 9 / (1 - μ) := by
      field_simp [(by linarith : 1 - μ ≠ 0)]; ring
    have hgt9 : 9 < 9 / (1 - μ) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hbase : 0 < 1 - μ - (-μ + (1 - μ) / 3) := by linarith
    have hlt : μ / (1 - μ - (-μ + (1 - μ) / 3)) ^ 2 < 9 / 4 := by
      rw [div_lt_iff₀ (pow_pos hbase 2)]; nlinarith
    linarith
  · change 0 ≤ f b; rw [hf_eq (hsub (Set.right_mem_Icc.mpr hab))]; dsimp only [b]
    have hden2 : μ / (1 - μ - (1 - μ - μ / 3)) ^ 2 = 9 / μ := by field_simp [hμ0.ne']; ring
    have hgt9 : 9 < 9 / μ := by rw [lt_div_iff₀ hμ0]; nlinarith
    have hbase : 0 < 1 - μ - μ / 3 + μ := by linarith
    have hlt : (1 - μ) / (1 - μ - μ / 3 + μ) ^ 2 < 9 / 4 := by
      rw [div_lt_iff₀ (pow_pos hbase 2)]; nlinarith
    linarith

/-- **Euler's exterior collinear Lagrange point $L_2$**: for every $\mu \in (0, 1)$, there exists a
unique $x \in (1 - \mu, \infty)$ such that $(x, 0, 0)$ is a CR3BP equilibrium. -/
theorem existsUnique_collinear_L2 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃! x : ℝ, x ∈ Set.Ioi (1 - μ) ∧
      IsCR3BPEquilibrium μ (WithLp.toLp 2 ![x, 0, 0]) := by
  let f : ℝ → ℝ := fun x ↦ cr3bpGrad μ (WithLp.toLp 2 ![x, 0, 0]) 0
  have hf_eq : ∀ {x : ℝ}, x ∈ Set.Ioi (1 - μ) →
      f x = x - (1 - μ) / (x + μ) ^ 2 - μ / (x - (1 - μ)) ^ 2 := fun {x} hx ↦ by
    have h1 : 0 < x + μ := by linarith [hx.out]
    have h2 : 0 < x - (1 - μ) := by linarith [hx.out]
    dsimp only [f]
    rw [cr3bpGrad_apply_zero, cr3bpDist1_collinear, cr3bpDist2_collinear, abs_of_pos h1,
      abs_of_pos h2]
    simp only [Matrix.cons_val_zero]; field_simp [h1.ne', h2.ne']
  let a : ℝ := 1 - μ + μ / 2
  let b : ℝ := 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi (1 - μ) := fun x hx ↦ by
    change 1 - μ < x; dsimp only [a] at hx; linarith [hx.1]
  refine existsUnique_collinear_of_strictMonoOn (fun _ hx ↦ by linarith [hx.out])
    (fun _ hx ↦ hx.out.ne') (fun x hx y hy hxy ↦ ?_) hab hsub ?_ ?_
  · change f x < f y; rw [hf_eq hx, hf_eq hy]
    have hx1 : 0 < x + μ := by linarith [hx.out]
    have hx2 : 0 < x - (1 - μ) := by linarith [hx.out]
    have hterm1 : (1 - μ) / (y + μ) ^ 2 < (1 - μ) / (x + μ) ^ 2 := by gcongr
    have hterm2 : μ / (y - (1 - μ)) ^ 2 < μ / (x - (1 - μ)) ^ 2 := by gcongr
    linarith
  · change f a ≤ 0; rw [hf_eq (hsub (Set.left_mem_Icc.mpr hab))]; dsimp only [a]
    have hden2 : μ / (1 - μ + μ / 2 - (1 - μ)) ^ 2 = 4 / μ := by field_simp [hμ0.ne']; ring
    have hgt4 : 4 < 4 / μ := by rw [lt_div_iff₀ hμ0]; nlinarith
    linarith [div_nonneg (by linarith : 0 ≤ 1 - μ) (sq_nonneg (1 - μ + μ / 2 + μ))]
  · change 0 ≤ f b; rw [hf_eq (hsub (Set.right_mem_Icc.mpr hab))]; dsimp only [b]
    linarith [div_le_self (by linarith : 0 ≤ 1 - μ) (by nlinarith : 1 ≤ (2 + μ) ^ 2),
      div_le_self hμ0.le (by nlinarith : 1 ≤ (2 - (1 - μ)) ^ 2)]

/-- **Euler's exterior collinear Lagrange point $L_3$**: for every $\mu \in (0, 1)$, there exists a
unique $x \in (-\infty, -\mu)$ such that $(x, 0, 0)$ is a CR3BP equilibrium. -/
theorem existsUnique_collinear_L3 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃! x : ℝ, x ∈ Set.Iio (-μ) ∧
      IsCR3BPEquilibrium μ (WithLp.toLp 2 ![x, 0, 0]) := by
  let f : ℝ → ℝ := fun x ↦ cr3bpGrad μ (WithLp.toLp 2 ![x, 0, 0]) 0
  have hf_eq : ∀ {x : ℝ}, x ∈ Set.Iio (-μ) →
      f x = x + (1 - μ) / (-x - μ) ^ 2 + μ / (1 - μ - x) ^ 2 := fun {x} hx ↦ by
    have h1 : 0 < -x - μ := by linarith [hx.out]
    have h2 : 0 < 1 - μ - x := by linarith [hx.out]
    have habs1 : |x + μ| = -x - μ := by
      rw [← abs_neg, show -(x + μ) = -x - μ by ring, abs_of_pos h1]
    have habs2 : |x - (1 - μ)| = 1 - μ - x := by
      rw [← abs_neg, show -(x - (1 - μ)) = 1 - μ - x by ring, abs_of_pos h2]
    dsimp only [f]
    rw [cr3bpGrad_apply_zero, cr3bpDist1_collinear, cr3bpDist2_collinear, habs1, habs2]
    simp only [Matrix.cons_val_zero]; field_simp [h1.ne', h2.ne']; ring
  let a : ℝ := -2
  let b : ℝ := -μ - (1 - μ) / 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Iio (-μ) := fun x hx ↦ by
    change x < -μ; dsimp only [b] at hx; linarith [hx.2]
  refine existsUnique_collinear_of_strictMonoOn (fun _ hx ↦ hx.out.ne)
    (fun _ hx ↦ by linarith [hx.out]) (fun x hx y hy hxy ↦ ?_) hab hsub ?_ ?_
  · change f x < f y; rw [hf_eq hx, hf_eq hy]
    have hy1 : 0 < -y - μ := by linarith [hy.out]
    have hy2 : 0 < 1 - μ - y := by linarith [hy.out]
    have hterm1 : (1 - μ) / (-x - μ) ^ 2 < (1 - μ) / (-y - μ) ^ 2 := by gcongr
    have hterm2 : μ / (1 - μ - x) ^ 2 < μ / (1 - μ - y) ^ 2 := by gcongr
    linarith
  · change f a ≤ 0; rw [hf_eq (hsub (Set.left_mem_Icc.mpr hab))]; dsimp only [a]
    linarith [div_le_self (by linarith : 0 ≤ 1 - μ) (by nlinarith : 1 ≤ (-(-2) - μ) ^ 2),
      div_le_self hμ0.le (by nlinarith : 1 ≤ (1 - μ - (-2)) ^ 2)]
  · change 0 ≤ f b; rw [hf_eq (hsub (Set.right_mem_Icc.mpr hab))]; dsimp only [b]
    have hden1 : (1 - μ) / (-(-μ - (1 - μ) / 2) - μ) ^ 2 = 4 / (1 - μ) := by
      field_simp [(by linarith : 1 - μ ≠ 0)]; ring
    have hgt4 : 4 < 4 / (1 - μ) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith [div_nonneg hμ0.le (sq_nonneg (1 - μ - (-μ - (1 - μ) / 2)))]

end EquilibriaAndLagrange

/-! ### Rotating Kepler circular periodic orbits and autonomous phase shifts -/

section CircularOrbitsAndPhaseShifts

/-- Planar circular synodic curve
$\gamma_{R, \omega}(t) = (R \cos(\omega t), R \sin(\omega t), 0)$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cr3bpCircularOrbit (R ω t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![R * Real.cos (ω * t), R * Real.sin (ω * t), 0]

lemma cr3bpCircularOrbit_def (R ω t : ℝ) :
    cr3bpCircularOrbit R ω t =
      WithLp.toLp 2 ![R * Real.cos (ω * t), R * Real.sin (ω * t), 0] := by rfl

@[simp, grind =] lemma cr3bpCircularOrbit_apply_zero (R ω t : ℝ) :
    cr3bpCircularOrbit R ω t 0 = R * Real.cos (ω * t) := by rfl

@[simp, grind =] lemma cr3bpCircularOrbit_apply_one (R ω t : ℝ) :
    cr3bpCircularOrbit R ω t 1 = R * Real.sin (ω * t) := by rfl

@[simp, grind =] lemma cr3bpCircularOrbit_apply_two (R ω t : ℝ) :
    cr3bpCircularOrbit R ω t 2 = 0 := by rfl

/-- Constant Euclidean norm $\|\gamma_{R, \omega}(t)\| = |R|$ along
`PaperLib.Dynamics.cr3bpCircularOrbit`. -/
@[simp, grind =]
theorem norm_cr3bpCircularOrbit (R ω t : ℝ) : ‖cr3bpCircularOrbit R ω t‖ = |R| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [cr3bpCircularOrbit_apply_zero, cr3bpCircularOrbit_apply_one,
    cr3bpCircularOrbit_apply_two, Real.norm_eq_abs, sq_abs]
  have h1 : (R * Real.cos (ω * t)) ^ 2 + (R * Real.sin (ω * t)) ^ 2 + 0 ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  rw [h1, Real.sqrt_sq_eq_abs]

lemma norm_cr3bpCircularOrbit_of_nonneg {R : ℝ} (hR : 0 ≤ R) (ω t : ℝ) :
    ‖cr3bpCircularOrbit R ω t‖ = R := by
  rw [norm_cr3bpCircularOrbit, abs_of_nonneg hR]

/-- Continuity of `PaperLib.Dynamics.cr3bpCircularOrbit R ω` on $\mathbb{R}$. -/
theorem continuous_cr3bpCircularOrbit (R ω : ℝ) : Continuous (cr3bpCircularOrbit R ω) :=
  continuous_toLp_three
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    continuous_const

/-- Periodicity of `PaperLib.Dynamics.cr3bpCircularOrbit R ω` with synodic period $2\pi / \omega$
whenever $\omega \ne 0$. -/
theorem periodic_cr3bpCircularOrbit (R : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (cr3bpCircularOrbit R ω) (2 * Real.pi / ω) := by
  intro t
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hω]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, cr3bpCircularOrbit_apply_zero, harg, Real.cos_add_two_pi]
  · simp only [Fin.mk_one, cr3bpCircularOrbit_apply_one, harg, Real.sin_add_two_pi]
  · rfl

/-- Periodicity of `PaperLib.Dynamics.cr3bpCircularOrbit R ω` with strictly positive period
$2\pi / |\omega|$ whenever $\omega \ne 0$. -/
theorem periodic_cr3bpCircularOrbit_abs (R : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (cr3bpCircularOrbit R ω) (2 * Real.pi / |ω|) := by
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · rw [abs_of_neg hlt, div_neg]; exact (periodic_cr3bpCircularOrbit R hω).neg
  · rw [abs_of_pos hgt]; exact periodic_cr3bpCircularOrbit R hω

/-- Any circular radius $R > 1$ satisfying the synodic Kepler relation $(\omega + 1)^2 R^3 = 1$
necessarily has nonzero synodic frequency $\omega \ne 0$. -/
theorem omega_ne_zero_of_kepler {R ω : ℝ} (hR : 1 < R) (hkepler : (ω + 1) ^ 2 * R ^ 3 = 1) :
    ω ≠ 0 := by
  intro hω0
  rw [hω0, zero_add, one_pow, one_mul] at hkepler
  linarith [one_lt_pow₀ hR (by decide : 3 ≠ 0)]

private lemma hasDerivAt_cr3bpCircularOrbit (R ω t : ℝ) :
    HasDerivAt (cr3bpCircularOrbit R ω)
      (WithLp.toLp 2 ![-R * ω * Real.sin (ω * t), R * ω * Real.cos (ω * t), 0]) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω)
  exact hasDerivAt_toLp_three
    (((hlin.cos).const_mul R).congr_deriv (by ring))
    (((hlin.sin).const_mul R).congr_deriv (by ring))
    (hasDerivAt_const t 0)

private lemma deriv_cr3bpCircularOrbit (R ω : ℝ) :
    deriv (cr3bpCircularOrbit R ω) =
      fun t ↦ WithLp.toLp 2 ![-R * ω * Real.sin (ω * t), R * ω * Real.cos (ω * t), 0] :=
  funext fun t ↦ (hasDerivAt_cr3bpCircularOrbit R ω t).deriv

private lemma hasDerivAt_deriv_cr3bpCircularOrbit (R ω t : ℝ) :
    HasDerivAt (deriv (cr3bpCircularOrbit R ω))
      (WithLp.toLp 2 ![-R * ω ^ 2 * Real.cos (ω * t), -R * ω ^ 2 * Real.sin (ω * t), 0]) t := by
  rw [deriv_cr3bpCircularOrbit]
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω)
  exact hasDerivAt_toLp_three
    (((hlin.sin).const_mul (-R * ω)).congr_deriv (by ring))
    (((hlin.cos).const_mul (R * ω)).congr_deriv (by ring))
    (hasDerivAt_const t 0)

/-- **Rotating Kepler periodic circular solution**: whenever $R > 1$ and $(\omega + 1)^2 R^3 = 1$,
`PaperLib.Dynamics.cr3bpCircularOrbit R ω` is a global CR3BP solution on $\mathbb{R}$ at the
Kepler limit $\mu = 0$. -/
theorem isCR3BPSolutionOn_cr3bpCircularOrbit {R ω : ℝ} (hR : 1 < R)
    (hkepler : (ω + 1) ^ 2 * R ^ 3 = 1) :
    IsCR3BPSolutionOn 0 (cr3bpCircularOrbit R ω) Set.univ := by
  have hR0 : 0 < R := by linarith
  have hinv : (R ^ 3)⁻¹ = (ω + 1) ^ 2 := inv_eq_of_mul_eq_one_left hkepler
  intro t _
  have hnorm : ‖cr3bpCircularOrbit R ω t‖ = R := norm_cr3bpCircularOrbit_of_nonneg hR0.le ω t
  have hp1_zero : cr3bpPrimary1 0 = 0 := by ext i; fin_cases i <;> simp
  have hcf : IsCR3BPCollisionFree 0 (cr3bpCircularOrbit R ω t) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hn := congrArg norm h; rw [hnorm, hp1_zero, norm_zero] at hn; linarith
    · have hn := congrArg norm h
      have hp2 : ‖cr3bpPrimary2 0‖ = 1 := by
        simpa [hp1_zero] using norm_cr3bpPrimary2_sub_cr3bpPrimary1 0
      rw [hnorm, hp2] at hn; linarith
  have hdist1 : cr3bpDist1 0 (cr3bpCircularOrbit R ω t) = R := by
    rw [cr3bpDist1_def, hp1_zero, sub_zero, hnorm]
  have hd1 := hasDerivAt_cr3bpCircularOrbit R ω t
  have hd2 := hasDerivAt_deriv_cr3bpCircularOrbit R ω t
  refine ⟨hcf, hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, hd1.deriv]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, Matrix.cons_val_zero, cr3bpCoriolis_apply_zero,
      Matrix.cons_val_one, cr3bpGrad_apply_zero, cr3bpCircularOrbit_apply_zero, hdist1,
      zero_mul, sub_zero, div_eq_mul_inv, hinv]
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      cr3bpCoriolis_apply_one, cr3bpGrad_apply_one, cr3bpCircularOrbit_apply_one, hdist1,
      zero_mul, sub_zero, div_eq_mul_inv, hinv]
    ring
  · simp [cr3bpGrad_apply_two]

/-- Tisserand Jacobi value $C_0(\gamma_{R, \omega}(t), \dot{\gamma}_{R, \omega}(t)) =
R^2(1 - \omega^2) + 2 / R$ along any rotating circular orbit with $R > 0$. -/
theorem cr3bpJacobiConstant_cr3bpCircularOrbit {R : ℝ} (hR : 0 < R) (ω t : ℝ) :
    cr3bpJacobiConstant 0 (cr3bpCircularOrbit R ω t) (deriv (cr3bpCircularOrbit R ω) t) =
      R ^ 2 * (1 - ω ^ 2) + 2 / R := by
  have hp1_zero : cr3bpPrimary1 0 = 0 := by ext i; fin_cases i <;> simp
  have hdist1 : cr3bpDist1 0 (cr3bpCircularOrbit R ω t) = R := by
    rw [cr3bpDist1_def, hp1_zero, sub_zero, norm_cr3bpCircularOrbit_of_nonneg hR.le]
  rw [cr3bpJacobiConstant_def, cr3bpPotential_def, hdist1, deriv_cr3bpCircularOrbit,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [cr3bpCircularOrbit_apply_zero, cr3bpCircularOrbit_apply_one, zero_div, add_zero,
    sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hR.ne']
  linear_combination R ^ 3 * (1 - ω ^ 2) * Real.cos_sq_add_sin_sq (ω * t)

/-- Concrete $1 : 8$ resonant rotating Kepler CR3BP solution at $R = 4$ and $\omega = -7 / 8$. -/
theorem isCR3BPSolutionOn_cr3bpCircularOrbit_four :
    IsCR3BPSolutionOn 0 (cr3bpCircularOrbit 4 (-7 / 8)) Set.univ :=
  isCR3BPSolutionOn_cr3bpCircularOrbit (by norm_num) (by norm_num)

/-- Continuity of the concrete $R = 4$, $\omega = -7 / 8$ circular orbit. -/
theorem continuous_cr3bpCircularOrbit_four :
    Continuous (cr3bpCircularOrbit 4 (-7 / 8)) :=
  continuous_cr3bpCircularOrbit 4 (-7 / 8)

/-- Periodicity of `cr3bpCircularOrbit 4 (-7 / 8)` with signed period
$2\pi / (-7 / 8) = -16\pi / 7$. -/
theorem periodic_cr3bpCircularOrbit_four :
    Function.Periodic (cr3bpCircularOrbit 4 (-7 / 8)) (2 * Real.pi / (-7 / 8)) :=
  periodic_cr3bpCircularOrbit 4 (by norm_num)

/-- Periodicity of `cr3bpCircularOrbit 4 (-7 / 8)` with positive period $16\pi / 7$. -/
theorem periodic_cr3bpCircularOrbit_four_pos :
    Function.Periodic (cr3bpCircularOrbit 4 (-7 / 8)) (16 * Real.pi / 7) := by
  have h := periodic_cr3bpCircularOrbit_abs 4 (ω := -7 / 8) (by norm_num)
  rwa [abs_of_neg (by norm_num), show 2 * Real.pi / -(-7 / 8 : ℝ) = 16 * Real.pi / 7 by ring] at h

/-- Non-constancy witness for the $R = 4$, $\omega = -7 / 8$ circular CR3BP periodic solution: its
positions at $t = 0$ and half-period $t = 8\pi / 7$ are distinct ($(4, 0, 0) \ne (-4, 0, 0)$). -/
theorem cr3bpCircularOrbit_four_zero_ne :
    cr3bpCircularOrbit 4 (-7 / 8) 0 ≠ cr3bpCircularOrbit 4 (-7 / 8) (8 * Real.pi / 7) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [cr3bpCircularOrbit_apply_zero, mul_zero, Real.cos_zero, mul_one] at h0
  rw [show (-7 / 8 : ℝ) * (8 * Real.pi / 7) = -Real.pi by ring, Real.cos_neg, Real.cos_pi] at h0
  norm_num at h0

/-- Normalized time-phase shift $\Phi_T(\gamma, \alpha)(t) = \gamma(t + \alpha T)$ of a synodic
trajectory $\gamma : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def cr3bpPhaseShift (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (α t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ (t + α * T)

lemma cr3bpPhaseShift_def (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (α t : ℝ) :
    cr3bpPhaseShift T γ α t = γ (t + α * T) := by rfl

@[grind =]
lemma cr3bpPhaseShift_apply (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (α t : ℝ) :
    cr3bpPhaseShift T γ α t = γ (t + α * T) := by rfl

/-- **Phase-shift autonomy**: shifting any global CR3BP solution on $\mathbb{R}$ by $\alpha T$
produces another global CR3BP solution on $\mathbb{R}$. -/
theorem IsCR3BPSolutionOn.cr3bpPhaseShift {μ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsCR3BPSolutionOn μ γ Set.univ) (T α : ℝ) :
    IsCR3BPSolutionOn μ (PaperLib.Dynamics.cr3bpPhaseShift T γ α) Set.univ := by
  have hd1_at : ∀ s : ℝ,
      HasDerivAt (PaperLib.Dynamics.cr3bpPhaseShift T γ α) (deriv γ (s + α * T)) s := fun s ↦
    (((hγ.differentiableAt (Set.mem_univ (s + α * T))).hasDerivAt.scomp s
      ((hasDerivAt_id s).add_const (α * T))).congr_of_eventuallyEq
      (.of_forall fun u ↦ (PaperLib.Dynamics.cr3bpPhaseShift_def T γ α u).symm)).congr_deriv
      (one_smul ℝ (deriv γ (s + α * T)))
  have hd1_eq :
      deriv (PaperLib.Dynamics.cr3bpPhaseShift T γ α) = fun s ↦ deriv γ (s + α * T) :=
    funext fun s ↦ (hd1_at s).deriv
  intro t _
  have hd2_at : HasDerivAt (deriv (PaperLib.Dynamics.cr3bpPhaseShift T γ α))
      (deriv (deriv γ) (t + α * T)) t := by
    rw [hd1_eq]
    exact (((hγ.differentiableAt_deriv (Set.mem_univ (t + α * T))).hasDerivAt.scomp t
      ((hasDerivAt_id t).add_const (α * T))).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ (deriv (deriv γ) (t + α * T)))
  refine ⟨hγ.isCR3BPCollisionFree (Set.mem_univ (t + α * T)), (hd1_at t).differentiableAt,
    hd2_at.differentiableAt, ?_⟩
  rw [hd2_at.deriv, hd1_eq, PaperLib.Dynamics.cr3bpPhaseShift_apply]
  exact hγ.deriv_deriv_add_cr3bpCoriolis (Set.mem_univ (t + α * T))

/-- Phase-shifting a $T$-periodic curve preserves $T$-periodicity. -/
theorem periodic_cr3bpPhaseShift {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Function.Periodic γ T) (α : ℝ) :
    Function.Periodic (cr3bpPhaseShift T γ α) T := fun t ↦ by
  simp only [cr3bpPhaseShift_apply]
  rw [show t + T + α * T = t + α * T + T by ring, hγ (t + α * T)]

/-- Zero phase shift acts as the identity on curves. -/
theorem cr3bpPhaseShift_zero (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    cr3bpPhaseShift T γ 0 = γ :=
  funext fun _ ↦ by simp [cr3bpPhaseShift_apply]

/-- Unit normalized phase shift acts as the identity on any $T$-periodic curve. -/
theorem cr3bpPhaseShift_one {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Function.Periodic γ T) :
    cr3bpPhaseShift T γ 1 = γ :=
  funext fun t ↦ by simpa [cr3bpPhaseShift_apply] using hγ t

/-- For any $T$-periodic curve $\gamma$, the family $\alpha \mapsto \Phi_T(\gamma, \alpha)$ is
$1$-periodic in the phase parameter $\alpha$. -/
theorem cr3bpPhaseShift_periodic_left {T : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Function.Periodic γ T) :
    Function.Periodic (cr3bpPhaseShift T γ) 1 := fun α ↦ by
  ext t i
  simp only [cr3bpPhaseShift_apply]
  rw [show t + (α + 1) * T = t + α * T + T by ring, hγ (t + α * T)]

/-- Joint continuity of $(\alpha, t) \mapsto \Phi_T(\gamma, \alpha)(t)$ on $\mathbb{R} \times
\mathbb{R}$ whenever $\gamma$ is continuous. -/
theorem continuous_cr3bpPhaseShift_uncurry {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Continuous γ) :
    Continuous (fun p : ℝ × ℝ ↦ cr3bpPhaseShift T γ p.1 p.2) :=
  hγ.comp (continuous_snd.add (continuous_fst.mul continuous_const))

end CircularOrbitsAndPhaseShifts

end PaperLib.Dynamics
