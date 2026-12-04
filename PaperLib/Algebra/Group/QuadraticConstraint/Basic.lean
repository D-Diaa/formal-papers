/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Holonomic Constraints and Separable Constrained Hamiltonian Systems

Foundational theory of quadratic holonomic constraint maps $g : \mathbb{R}^m \to \mathbb{R}^\nu$
and separable constrained Hamiltonian systems with Hamiltonian
$H(q, p) = \frac{1}{2} p^\top M^{-1} p - U(q)$ subject to $g(q) = 0$, formalized under standard
Lean axioms.

## Main definitions

* `PaperLib.Dynamics.QuadraticConstraint`: quadratic map $g : \mathbb{R}^m \to \mathbb{R}^\nu$
  with components $g_r(q) = \frac{1}{2} \langle q, Q_r q \rangle + \langle b_r, q \rangle + c_r$,
  together with symmetry predicate `IsSymmQuad`, evaluation `eval`, Jacobian matrix `gradMatrix`,
  and second-derivative bilinear form `hessVec`.
* `PaperLib.Dynamics.QuadraticConstraint.unitSphere`: the unit sphere quadratic constraint
  example.
* `PaperLib.Dynamics.ConstrainedHamiltonian`: separable Hamiltonian system with symmetric
  positive-definite mass matrix $M$, potential $U$ with gradient $\nabla U$, and quadratic
  constraints $g$, together with `IsWellPosed`, `hamiltonian`, `augmentedHamiltonian`,
  `gramMatrix`, `IsRegularAt`, `IsConsistentInitial`, `IsExactSolution`, and
  `lagrangeMultiplier`.

## Main results

* `PaperLib.Dynamics.QuadraticConstraint.hasDerivAt_quad_form`,
  `PaperLib.Dynamics.QuadraticConstraint.hasDerivAt_eval_comp`,
  `PaperLib.Dynamics.QuadraticConstraint.hasDerivAt_gradMatrix_transpose_mulVec`,
  `PaperLib.Dynamics.QuadraticConstraint.contDiff_eval`,
  `PaperLib.Dynamics.QuadraticConstraint.continuous_gradMatrix`: differential and regularity
  properties of quadratic constraints.
* `PaperLib.Dynamics.ConstrainedHamiltonian.hidden_constraint_eq_zero`,
  `PaperLib.Dynamics.ConstrainedHamiltonian.integral_eq_of_isExactSolution`,
  `PaperLib.Dynamics.ConstrainedHamiltonian.second_deriv_constraint_eq`,
  `PaperLib.Dynamics.ConstrainedHamiltonian.existsUnique_lagrangeMultiplier_eq`,
  `PaperLib.Dynamics.ConstrainedHamiltonian.lagrangeMultiplier_eq_of_isExactSolution`: hidden
  velocity constraints, integral multiplier identity, second-derivative constraint dynamics, and
  unique closed-form Lagrange multipliers along exact trajectories.
* `PaperLib.Dynamics.ConstrainedHamiltonian.hamiltonian_eq_of_isExactSolution`,
  `PaperLib.Dynamics.ConstrainedHamiltonian.augmentedHamiltonian_eq_hamiltonian_of_isExactSolution`,
  `PaperLib.Dynamics.ConstrainedHamiltonian.augmentedHamiltonian_eq_of_isExactSolution`: exact
  conservation of the Hamiltonian and augmented Hamiltonian along exact constrained trajectories.

## References

* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics 31,
  Springer-Verlag, Berlin, 2002, `doi:10.1007/978-3-662-05018-7`.
* B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge Monographs on Applied
  and Computational Mathematics 14, Cambridge University Press, 2005,
  `doi:10.1017/cbo9780511614118`.

## Tags

quadratic constraint, holonomic constraint, constrained Hamiltonian, Lagrange multiplier, DAE
-/

public section

namespace PaperLib.Dynamics

open Set MeasureTheory
open scoped InnerProductSpace Matrix ContDiff

/-- A quadratic constraint map $g : \mathbb{R}^m \to \mathbb{R}^\nu$ with components
$g_r(q) = \frac{1}{2} \langle q, Q_r q \rangle + \langle b_r, q \rangle + c_r$. -/
@[ext]
structure QuadraticConstraint (m ν : ℕ) where
  /-- Quadratic Hessian matrices $Q_r \in \mathbb{R}^{m \times m}$ for $r = 1, \dots, \nu$. -/
  quad : Fin ν → Matrix (Fin m) (Fin m) ℝ
  /-- Linear coefficient vectors $b_r \in \mathbb{R}^m$ for $r = 1, \dots, \nu$. -/
  lin : Fin ν → EuclideanSpace ℝ (Fin m)
  /-- Constant offsets $c_r \in \mathbb{R}$ for $r = 1, \dots, \nu$. -/
  const : Fin ν → ℝ

namespace QuadraticConstraint

variable {m ν : ℕ}

/-- Symmetry of the quadratic matrices $Q_r$ defining `g`. -/
@[expose]
def IsSymmQuad (g : QuadraticConstraint m ν) : Prop :=
  ∀ r : Fin ν, (g.quad r).IsSymm

lemma isSymmQuad_iff (g : QuadraticConstraint m ν) :
    g.IsSymmQuad ↔ ∀ r : Fin ν, (g.quad r).IsSymm := Iff.rfl

/-- Evaluation of the quadratic constraint $g(q) \in \mathbb{R}^\nu$. -/
noncomputable def eval (g : QuadraticConstraint m ν) (q : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin ν) :=
  WithLp.toLp 2 fun r : Fin ν ↦
    (1 / 2 : ℝ) * inner ℝ q ((g.quad r).toEuclideanLin q) + inner ℝ (g.lin r) q + g.const r

lemma eval_def (g : QuadraticConstraint m ν) (q : EuclideanSpace ℝ (Fin m)) :
    g.eval q = WithLp.toLp 2 fun r : Fin ν ↦
      (1 / 2 : ℝ) * inner ℝ q ((g.quad r).toEuclideanLin q) + inner ℝ (g.lin r) q + g.const r := by
  rfl

@[simp, grind =]
lemma eval_apply (g : QuadraticConstraint m ν) (q : EuclideanSpace ℝ (Fin m)) (r : Fin ν) :
    g.eval q r =
      (1 / 2 : ℝ) * inner ℝ q ((g.quad r).toEuclideanLin q) + inner ℝ (g.lin r) q + g.const r := by
  rfl

/-- The Jacobian matrix $\nabla g(q) \in \mathbb{R}^{m \times \nu}$ whose $r$-th column is
$\nabla g_r(q) = Q_r q + b_r$. -/
noncomputable def gradMatrix (g : QuadraticConstraint m ν) (q : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin ν) ℝ :=
  Matrix.of fun i r ↦ ((g.quad r).toEuclideanLin q + g.lin r) i

lemma gradMatrix_def (g : QuadraticConstraint m ν) (q : EuclideanSpace ℝ (Fin m)) :
    g.gradMatrix q = Matrix.of fun i r ↦ ((g.quad r).toEuclideanLin q + g.lin r) i := by
  rfl

@[simp, grind =]
lemma gradMatrix_apply (g : QuadraticConstraint m ν) (q : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (r : Fin ν) :
    g.gradMatrix q i r = ((g.quad r).toEuclideanLin q + g.lin r) i := by
  rfl

/-- The second-derivative bilinear vector $\nabla^2 g(q)(v, w) \in \mathbb{R}^\nu$ with $r$-th
component $\langle Q_r v, w \rangle$. -/
noncomputable def hessVec (g : QuadraticConstraint m ν) (v w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin ν) :=
  WithLp.toLp 2 fun r : Fin ν ↦ inner ℝ ((g.quad r).toEuclideanLin v) w

lemma hessVec_def (g : QuadraticConstraint m ν) (v w : EuclideanSpace ℝ (Fin m)) :
    g.hessVec v w = WithLp.toLp 2 fun r : Fin ν ↦ inner ℝ ((g.quad r).toEuclideanLin v) w := by
  rfl

@[simp, grind =]
lemma hessVec_apply (g : QuadraticConstraint m ν) (v w : EuclideanSpace ℝ (Fin m)) (r : Fin ν) :
    g.hessVec v w r = inner ℝ ((g.quad r).toEuclideanLin v) w := by
  rfl

/-- Transpose-Jacobian action $(\nabla g(q)^\top v)_r = \langle Q_r q + b_r, v \rangle$. -/
lemma gradMatrix_transpose_toEuclideanLin_apply (g : QuadraticConstraint m ν)
    (q v : EuclideanSpace ℝ (Fin m)) (r : Fin ν) :
    (g.gradMatrix q)ᵀ.toEuclideanLin v r = inner ℝ ((g.quad r).toEuclideanLin q + g.lin r) v := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, gradMatrix_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Derivative of a symmetric matrix quadratic form along a differentiable curve. -/
theorem hasDerivAt_quad_form {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * inner ℝ (u s) (Q.toEuclideanLin (u s)))
      (inner ℝ (Q.toEuclideanLin (u t)) u') t := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Q.toEuclideanLin.toContinuousLinearMap
  have hL : HasDerivAt (fun s ↦ L (u s)) (L u') t := L.hasFDerivAt.comp_hasDerivAt t hu
  have hinner : HasDerivAt (fun s ↦ inner ℝ (u s) (L (u s)))
      (inner ℝ (u t) (L u') + inner ℝ u' (L (u t))) t :=
    HasDerivAt.inner ℝ hu hL
  have hsymm : inner ℝ (u t) (L u') = inner ℝ (L (u t)) u' := by
    have hadj : Qᵀ.toEuclideanLin = Q.toEuclideanLin.adjoint := by
      simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q
    calc inner ℝ (u t) (L u')
        = inner ℝ (Q.toEuclideanLin.adjoint (u t)) u' :=
          (LinearMap.adjoint_inner_left _ _ _).symm
      _ = inner ℝ (Qᵀ.toEuclideanLin (u t)) u' := by rw [← hadj]
      _ = inner ℝ (L (u t)) u' := by rw [hQ.eq]; rfl
  have hcomm : inner ℝ u' (L (u t)) = inner ℝ (L (u t)) u' := real_inner_comm _ _
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  change (1 / 2 : ℝ) * (inner ℝ (u t) (L u') + inner ℝ u' (L (u t))) = inner ℝ (L (u t)) u'
  rw [hsymm, hcomm]
  ring

/-- Chain rule for $g(u(t))$: $\frac{d}{dt} g(u(t)) = \nabla g(u(t))^\top \dot{u}(t)$. -/
theorem hasDerivAt_eval_comp {g : QuadraticConstraint m ν} (hg : g.IsSymmQuad)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ g.eval (u s)) ((g.gradMatrix (u t))ᵀ.toEuclideanLin u') t := by
  let e := (EuclideanSpace.equiv (Fin ν) ℝ).symm
  have hpi : HasDerivAt
      (fun s (r : Fin ν) ↦
        (1 / 2 : ℝ) * inner ℝ (u s) ((g.quad r).toEuclideanLin (u s)) +
          inner ℝ (g.lin r) (u s) + g.const r)
      (fun r : Fin ν ↦ ((g.gradMatrix (u t))ᵀ.toEuclideanLin u') r) t := by
    refine hasDerivAt_pi.mpr fun r ↦ ?_
    have h1 := hasDerivAt_quad_form (hg r) hu
    have h2 : HasDerivAt (fun s ↦ inner ℝ (g.lin r) (u s)) (inner ℝ (g.lin r) u') t := by
      simpa using HasDerivAt.inner ℝ (hasDerivAt_const t (g.lin r)) hu
    have h3 := hasDerivAt_const t (g.const r)
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [gradMatrix_transpose_toEuclideanLin_apply, inner_add_left, add_zero]
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-- Product-chain rule for $\nabla g(u(t))^\top w(t)$:
$\frac{d}{dt}[\nabla g(u(t))^\top w(t)] = \nabla^2 g(u(t))(\dot{u}(t), w(t)) +
\nabla g(u(t))^\top \dot{w}(t)$. -/
theorem hasDerivAt_gradMatrix_transpose_mulVec (g : QuadraticConstraint m ν)
    {u w : ℝ → EuclideanSpace ℝ (Fin m)} {u' w' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ (g.gradMatrix (u s))ᵀ.toEuclideanLin (w s))
      (g.hessVec u' (w t) + (g.gradMatrix (u t))ᵀ.toEuclideanLin w') t := by
  let e := (EuclideanSpace.equiv (Fin ν) ℝ).symm
  have hpi : HasDerivAt
      (fun s (r : Fin ν) ↦ ((g.gradMatrix (u s))ᵀ.toEuclideanLin (w s)) r)
      (fun r : Fin ν ↦ (g.hessVec u' (w t) + (g.gradMatrix (u t))ᵀ.toEuclideanLin w') r) t := by
    refine hasDerivAt_pi.mpr fun r ↦ ?_
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (g.quad r).toEuclideanLin.toContinuousLinearMap
    have hLu : HasDerivAt (fun s ↦ L (u s) + g.lin r) (L u') t :=
      (L.hasFDerivAt.comp_hasDerivAt t hu).add_const (g.lin r)
    have hprod := HasDerivAt.inner ℝ hLu hw
    have heq : (fun s ↦ ((g.gradMatrix (u s))ᵀ.toEuclideanLin (w s)) r) =
        fun s ↦ inner ℝ (L (u s) + g.lin r) (w s) := by
      ext s
      exact g.gradMatrix_transpose_toEuclideanLin_apply (u s) (w s) r
    rw [heq]
    refine hprod.congr_deriv ?_
    simp only [PiLp.add_apply, hessVec_apply, gradMatrix_transpose_toEuclideanLin_apply, L,
      LinearMap.coe_toContinuousLinearMap', add_comm]
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-- Smoothness (`ContDiff ℝ ⊤`) of the quadratic constraint evaluation map. -/
@[fun_prop]
theorem contDiff_eval (g : QuadraticConstraint m ν) : ContDiff ℝ ⊤ g.eval := by
  let e := (EuclideanSpace.equiv (Fin ν) ℝ).symm
  have hpi : ContDiff ℝ ⊤ fun (q : EuclideanSpace ℝ (Fin m)) (r : Fin ν) ↦
      (1 / 2 : ℝ) * inner ℝ q ((g.quad r).toEuclideanLin q) + inner ℝ (g.lin r) q + g.const r := by
    refine contDiff_pi.mpr fun r ↦ ?_
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (g.quad r).toEuclideanLin.toContinuousLinearMap
    have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin m) ↦ inner ℝ q (L q)) :=
      ContDiff.inner ℝ contDiff_id (L.contDiff.comp contDiff_id)
    have h2 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin m) ↦ inner ℝ (g.lin r) q) :=
      ContDiff.inner ℝ contDiff_const contDiff_id
    exact ((contDiff_const.mul h1).add h2).add contDiff_const
  exact e.contDiff.comp hpi

/-- Continuity of the Jacobian matrix map $q \mapsto \nabla g(q)$. -/
@[fun_prop]
theorem continuous_gradMatrix (g : QuadraticConstraint m ν) : Continuous g.gradMatrix := by
  refine continuous_pi fun i ↦ continuous_pi fun r ↦ ?_
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (g.quad r).toEuclideanLin.toContinuousLinearMap
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin m) ↦ L q i :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp L.continuous
  exact h1.add continuous_const

/-- The unit sphere quadratic constraint $g(q) = \frac{1}{2} \langle q, q \rangle - \frac{1}{2}$
in $\mathbb{R}^m$. -/
noncomputable def unitSphere (m : ℕ) : QuadraticConstraint m 1 where
  quad _ := 1
  lin _ := 0
  const _ := -(1 / 2 : ℝ)

/-- The unit sphere constraint has symmetric quadratic form. -/
lemma unitSphere_isSymmQuad (m : ℕ) : (unitSphere m).IsSymmQuad :=
  fun _ ↦ Matrix.isSymm_one

/-- Component formula for evaluating the unit sphere constraint. -/
lemma unitSphere_eval_apply (m : ℕ) (q : EuclideanSpace ℝ (Fin m)) (r : Fin 1) :
    (unitSphere m).eval q r = (1 / 2 : ℝ) * inner ℝ q q - (1 / 2 : ℝ) := by
  rw [eval_apply]
  change (1 / 2 : ℝ) * inner ℝ q ((1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin q) +
      inner ℝ (0 : EuclideanSpace ℝ (Fin m)) q + -(1 / 2 : ℝ) =
    (1 / 2 : ℝ) * inner ℝ q q - (1 / 2 : ℝ)
  rw [Matrix.toLpLin_one, LinearMap.id_apply, inner_zero_left, add_zero, sub_eq_add_neg]

end QuadraticConstraint

/-- A separable constrained Hamiltonian system with Hamiltonian
$H(q, p) = \frac{1}{2} p^\top M^{-1} p - U(q)$ and quadratic constraints $g(q) = 0$. -/
@[ext]
structure ConstrainedHamiltonian (m ν : ℕ) where
  /-- Symmetric positive-definite mass matrix $M \in \mathbb{R}^{m \times m}$. -/
  mass : Matrix (Fin m) (Fin m) ℝ
  /-- Potential energy function $U : \mathbb{R}^m \to \mathbb{R}$. -/
  potential : EuclideanSpace ℝ (Fin m) → ℝ
  /-- Gradient $\nabla U : \mathbb{R}^m \to \mathbb{R}^m$ of the potential energy. -/
  gradPotential : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Quadratic holonomic constraints $g : \mathbb{R}^m \to \mathbb{R}^\nu$. -/
  constraint : QuadraticConstraint m ν

namespace ConstrainedHamiltonian

variable {m ν : ℕ}

/-- Standing structural assumptions on `P`: $M$ is symmetric positive definite, $g$ has
symmetric quadratic matrices, and $\nabla U$ is the gradient of $U$. -/
@[expose]
def IsWellPosed (P : ConstrainedHamiltonian m ν) : Prop :=
  P.mass.PosDef ∧ P.constraint.IsSymmQuad ∧
    ∀ q : EuclideanSpace ℝ (Fin m), HasGradientAt P.potential (P.gradPotential q) q

lemma isWellPosed_iff (P : ConstrainedHamiltonian m ν) :
    P.IsWellPosed ↔
      P.mass.PosDef ∧ P.constraint.IsSymmQuad ∧
        ∀ q : EuclideanSpace ℝ (Fin m), HasGradientAt P.potential (P.gradPotential q) q :=
  Iff.rfl

/-- The separable Hamiltonian $H(q, p) = \frac{1}{2} p^\top M^{-1} p - U(q)$. -/
noncomputable def hamiltonian (P : ConstrainedHamiltonian m ν)
    (q p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ p (P.mass⁻¹.toEuclideanLin p) - P.potential q

lemma hamiltonian_def (P : ConstrainedHamiltonian m ν) (q p : EuclideanSpace ℝ (Fin m)) :
    P.hamiltonian q p = (1 / 2 : ℝ) * inner ℝ p (P.mass⁻¹.toEuclideanLin p) - P.potential q := by
  rfl

/-- The augmented Hamiltonian $\hat{H}(q, p, \lambda) = H(q, p) + \lambda^\top g(q)$. -/
noncomputable def augmentedHamiltonian (P : ConstrainedHamiltonian m ν)
    (q p : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin ν)) : ℝ :=
  P.hamiltonian q p + inner ℝ lam (P.constraint.eval q)

lemma augmentedHamiltonian_def (P : ConstrainedHamiltonian m ν)
    (q p : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin ν)) :
    P.augmentedHamiltonian q p lam = P.hamiltonian q p + inner ℝ lam (P.constraint.eval q) := by
  rfl

/-- Constraint regularity matrix
$\nabla g(q)^\top M^{-1} \nabla g(q) \in \mathbb{R}^{\nu \times \nu}$. -/
noncomputable def gramMatrix (P : ConstrainedHamiltonian m ν) (q : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin ν) (Fin ν) ℝ :=
  (P.constraint.gradMatrix q)ᵀ * P.mass⁻¹ * P.constraint.gradMatrix q

lemma gramMatrix_def (P : ConstrainedHamiltonian m ν) (q : EuclideanSpace ℝ (Fin m)) :
    P.gramMatrix q = (P.constraint.gradMatrix q)ᵀ * P.mass⁻¹ * P.constraint.gradMatrix q := by
  rfl

/-- Constraint regularity at $q$: $\nabla g(q)^\top M^{-1} \nabla g(q)$ is symmetric positive
definite. -/
@[expose]
def IsRegularAt (P : ConstrainedHamiltonian m ν) (q : EuclideanSpace ℝ (Fin m)) : Prop :=
  (P.gramMatrix q).PosDef

lemma isRegularAt_iff (P : ConstrainedHamiltonian m ν) (q : EuclideanSpace ℝ (Fin m)) :
    P.IsRegularAt q ↔
      ((P.constraint.gradMatrix q)ᵀ * P.mass⁻¹ * P.constraint.gradMatrix q).PosDef := by
  rw [IsRegularAt, gramMatrix_def]

/-- Consistency of initial conditions $(q_0, p_0)$: $g(q_0) = 0$ and
$\nabla g(q_0)^\top M^{-1} p_0 = 0$. -/
@[expose]
def IsConsistentInitial (P : ConstrainedHamiltonian m ν)
    (q₀ p₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.constraint.eval q₀ = 0 ∧
    (P.constraint.gradMatrix q₀)ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin p₀) = 0

lemma isConsistentInitial_iff (P : ConstrainedHamiltonian m ν)
    (q₀ p₀ : EuclideanSpace ℝ (Fin m)) :
    P.IsConsistentInitial q₀ p₀ ↔
      P.constraint.eval q₀ = 0 ∧
        (P.constraint.gradMatrix q₀)ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin p₀) = 0 :=
  Iff.rfl

/-- Exact trajectory $(q, p, \lambda)$ solving the constrained Hamiltonian ODE on a set
$I \subseteq \mathbb{R}$. -/
@[expose]
def IsExactSolution (P : ConstrainedHamiltonian m ν)
    (q p : ℝ → EuclideanSpace ℝ (Fin m)) (lam : ℝ → EuclideanSpace ℝ (Fin ν))
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt q (P.mass⁻¹.toEuclideanLin (p t)) t ∧
    HasDerivAt p
      (P.gradPotential (q t) - (P.constraint.gradMatrix (q t)).toEuclideanLin (lam t)) t ∧
    P.constraint.eval (q t) = 0

lemma isExactSolution_iff (P : ConstrainedHamiltonian m ν)
    (q p : ℝ → EuclideanSpace ℝ (Fin m)) (lam : ℝ → EuclideanSpace ℝ (Fin ν)) (I : Set ℝ) :
    P.IsExactSolution q p lam I ↔
      ∀ t ∈ I,
        HasDerivAt q (P.mass⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p
          (P.gradPotential (q t) - (P.constraint.gradMatrix (q t)).toEuclideanLin (lam t)) t ∧
        P.constraint.eval (q t) = 0 :=
  Iff.rfl

/-- Hidden velocity constraint: along any exact solution on an open interval $(a, b)$,
$\nabla g(q(t))^\top M^{-1} p(t) = 0$. -/
theorem hidden_constraint_eq_zero {P : ConstrainedHamiltonian m ν} (hP : P.IsWellPosed)
    {q p : ℝ → EuclideanSpace ℝ (Fin m)} {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {a b : ℝ}
    (hsol : P.IsExactSolution q p lam (Ioo a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    (P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p t)) = 0 := by
  have hd : HasDerivAt (fun s ↦ P.constraint.eval (q s))
      ((P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p t))) t :=
    P.constraint.hasDerivAt_eval_comp hP.2.1 (hsol t ht).1
  have hconst : (fun s ↦ P.constraint.eval (q s)) =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hsol s hs).2.2
  exact hd.unique ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin ν))).congr_of_eventuallyEq hconst)

/-- Integral multiplier equation along an exact solution on $[a, b]$, assuming continuity of
$\nabla U \circ q$ and $\nabla g(q) \lambda$. -/
theorem integral_eq_of_isExactSolution {P : ConstrainedHamiltonian m ν} (hP : P.IsWellPosed)
    {q p : ℝ → EuclideanSpace ℝ (Fin m)} {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {a b : ℝ}
    (hsol : P.IsExactSolution q p lam (Icc a b))
    (hcontU : ContinuousOn (fun s ↦ P.gradPotential (q s)) (Icc a b))
    (hcontG : ContinuousOn (fun s ↦ (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s))
      (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    (P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin
        (P.mass⁻¹.toEuclideanLin
          (∫ s in a..t, (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s))) =
      (P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin
        (P.mass⁻¹.toEuclideanLin (p a + ∫ s in a..t, P.gradPotential (q s))) := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
  have hcontU_t : ContinuousOn (fun s ↦ P.gradPotential (q s)) (Icc a t) := hcontU.mono hsub
  have hcontG_t :
      ContinuousOn (fun s ↦ (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s)) (Icc a t) :=
    hcontG.mono hsub
  have hint_eq : p t - p a =
      ∫ s in a..t,
        (P.gradPotential (q s) - (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s)) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ (hsol s (hsub (uIcc_of_le ht.1.le ▸ hs))).2.1) ?_).symm
    exact (hcontU_t.sub hcontG_t).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hint_split : p t =
      p a + (∫ s in a..t, P.gradPotential (q s)) -
        (∫ s in a..t, (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s)) := by
    have hsplit := intervalIntegral.integral_sub
      (hcontU_t.intervalIntegrable_of_Icc (μ := volume) ht.1.le)
      (hcontG_t.intervalIntegrable_of_Icc (μ := volume) ht.1.le)
    rw [hsplit] at hint_eq
    calc p t
        = (p t - p a) + p a := (sub_add_cancel _ _).symm
      _ = ((∫ s in a..t, P.gradPotential (q s)) -
            ∫ s in a..t, (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s)) + p a := by
          rw [hint_eq]
      _ = p a + (∫ s in a..t, P.gradPotential (q s)) -
            ∫ s in a..t, (P.constraint.gradMatrix (q s)).toEuclideanLin (lam s) := by
          abel
  have hhid : (P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p t)) = 0 :=
    P.hidden_constraint_eq_zero hP (fun s hs ↦ hsol s (Ioo_subset_Icc_self hs)) ht
  rw [hint_split] at hhid
  simp only [map_sub, sub_eq_zero] at hhid
  exact hhid.symm

/-- Second-derivative identity for $\ddot{g}(q(t))$ along an exact solution. -/
theorem second_deriv_constraint_eq {P : ConstrainedHamiltonian m ν}
    {q p : ℝ → EuclideanSpace ℝ (Fin m)} {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ}
    (hq : HasDerivAt q (P.mass⁻¹.toEuclideanLin (p t)) t)
    (hp : HasDerivAt p
      (P.gradPotential (q t) - (P.constraint.gradMatrix (q t)).toEuclideanLin (lam t)) t) :
    HasDerivAt
      (fun s ↦ (P.constraint.gradMatrix (q s))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p s)))
      (P.constraint.hessVec (P.mass⁻¹.toEuclideanLin (p t)) (P.mass⁻¹.toEuclideanLin (p t)) +
        (P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin
          (P.mass⁻¹.toEuclideanLin (P.gradPotential (q t))) -
        (P.gramMatrix (q t)).toEuclideanLin (lam t)) t := by
  let Minv : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    P.mass⁻¹.toEuclideanLin.toContinuousLinearMap
  have hMinv_p : HasDerivAt (fun s ↦ P.mass⁻¹.toEuclideanLin (p s))
      (P.mass⁻¹.toEuclideanLin
        (P.gradPotential (q t) - (P.constraint.gradMatrix (q t)).toEuclideanLin (lam t))) t :=
    Minv.hasFDerivAt.comp_hasDerivAt t hp
  refine (P.constraint.hasDerivAt_gradMatrix_transpose_mulVec hq hMinv_p).congr_deriv ?_
  simp only [map_sub, gramMatrix_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  abel

/-- Explicit closed-form Lagrange multiplier vector
$\lambda(q, p) = [\nabla g(q)^\top M^{-1} \nabla g(q)]^{-1}
[\nabla^2 g(q)(M^{-1} p, M^{-1} p) + \nabla g(q)^\top M^{-1} \nabla U(q)]$. -/
noncomputable def lagrangeMultiplier (P : ConstrainedHamiltonian m ν)
    (q p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin ν) :=
  (P.gramMatrix q)⁻¹.toEuclideanLin
    (P.constraint.hessVec (P.mass⁻¹.toEuclideanLin p) (P.mass⁻¹.toEuclideanLin p) +
      (P.constraint.gradMatrix q)ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (P.gradPotential q)))

lemma lagrangeMultiplier_def (P : ConstrainedHamiltonian m ν)
    (q p : EuclideanSpace ℝ (Fin m)) :
    P.lagrangeMultiplier q p = (P.gramMatrix q)⁻¹.toEuclideanLin
      (P.constraint.hessVec (P.mass⁻¹.toEuclideanLin p) (P.mass⁻¹.toEuclideanLin p) +
        (P.constraint.gradMatrix q)ᵀ.toEuclideanLin
          (P.mass⁻¹.toEuclideanLin (P.gradPotential q))) := by
  rfl

/-- Unique existence and explicit formula for the Lagrange multiplier: when
$\nabla g(q)^\top M^{-1} \nabla g(q)$ is symmetric positive definite (`IsRegularAt`), there is a
unique $\lambda \in \mathbb{R}^\nu$ solving the algebraic multiplier equation, given by
`P.lagrangeMultiplier q p`. -/
theorem existsUnique_lagrangeMultiplier_eq {P : ConstrainedHamiltonian m ν}
    {q p : EuclideanSpace ℝ (Fin m)} (hreg : P.IsRegularAt q) :
    ∃! lam : EuclideanSpace ℝ (Fin ν),
      (P.gramMatrix q).toEuclideanLin lam =
        P.constraint.hessVec (P.mass⁻¹.toEuclideanLin p) (P.mass⁻¹.toEuclideanLin p) +
          (P.constraint.gradMatrix q)ᵀ.toEuclideanLin
            (P.mass⁻¹.toEuclideanLin (P.gradPotential q)) := by
  have hunit : IsUnit (P.gramMatrix q) := hreg.isUnit
  let hinv : Invertible (P.gramMatrix q) := hunit.invertible
  refine ⟨P.lagrangeMultiplier q p, ?_, fun lam' hlam' ↦ ?_⟩
  · dsimp only
    rw [lagrangeMultiplier_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_inv_of_invertible, Matrix.toLpLin_one, LinearMap.id_apply]
  · calc lam'
        = (1 : Matrix (Fin ν) (Fin ν) ℝ).toEuclideanLin lam' := by
          rw [Matrix.toLpLin_one, LinearMap.id_apply]
      _ = ((P.gramMatrix q)⁻¹ * P.gramMatrix q).toEuclideanLin lam' := by
          rw [Matrix.inv_mul_of_invertible]
      _ = (P.gramMatrix q)⁻¹.toEuclideanLin ((P.gramMatrix q).toEuclideanLin lam') := by
          rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = P.lagrangeMultiplier q p := by rw [hlam', lagrangeMultiplier_def]

/-- Along any exact constrained solution on an open interval $(a, b)$ where constraint regularity
holds, the Lagrange multiplier $\lambda(t)$ coincides pointwise with
`P.lagrangeMultiplier (q t) (p t)`. -/
theorem lagrangeMultiplier_eq_of_isExactSolution {P : ConstrainedHamiltonian m ν}
    (hP : P.IsWellPosed) {q p : ℝ → EuclideanSpace ℝ (Fin m)}
    {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {a b : ℝ}
    (hsol : P.IsExactSolution q p lam (Ioo a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (hreg : P.IsRegularAt (q t)) :
    lam t = P.lagrangeMultiplier (q t) (p t) := by
  have hd := P.second_deriv_constraint_eq (hsol t ht).1 (hsol t ht).2.1
  have hconst :
      (fun s ↦ (P.constraint.gradMatrix (q s))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p s))) =ᶠ[
        nhds t] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact P.hidden_constraint_eq_zero hP hsol hs
  have hzero :=
    hd.unique ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin ν))).congr_of_eventuallyEq hconst)
  have hunit : IsUnit (P.gramMatrix (q t)) := hreg.isUnit
  let hinv : Invertible (P.gramMatrix (q t)) := hunit.invertible
  have heq : (P.gramMatrix (q t)).toEuclideanLin (lam t) =
      P.constraint.hessVec (P.mass⁻¹.toEuclideanLin (p t)) (P.mass⁻¹.toEuclideanLin (p t)) +
        (P.constraint.gradMatrix (q t))ᵀ.toEuclideanLin
          (P.mass⁻¹.toEuclideanLin (P.gradPotential (q t))) :=
    (sub_eq_zero.mp hzero).symm
  calc lam t
      = ((P.gramMatrix (q t))⁻¹ * P.gramMatrix (q t)).toEuclideanLin (lam t) := by
        rw [Matrix.inv_mul_of_invertible, Matrix.toLpLin_one, LinearMap.id_apply]
    _ = P.lagrangeMultiplier (q t) (p t) := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, heq, lagrangeMultiplier_def]

/-- Exact Hamiltonian conservation: along any exact constrained solution on $[a, b]$,
$H(q(b), p(b)) = H(q(a), p(a))$. -/
theorem hamiltonian_eq_of_isExactSolution {P : ConstrainedHamiltonian m ν} (hP : P.IsWellPosed)
    {q p : ℝ → EuclideanSpace ℝ (Fin m)} {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {a b : ℝ}
    (hab : a ≤ b) (hsol : P.IsExactSolution q p lam (Icc a b)) :
    P.hamiltonian (q b) (p b) = P.hamiltonian (q a) (p a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun τ ↦ P.hamiltonian (q τ) (p τ)) 0 s := by
      intro s hs
      rw [uIcc_of_le hlt.le] at hs
      have hq := (hsol s hs).1
      have hp := (hsol s hs).2.1
      -- Step 1: Differentiate kinetic and potential energy along the trajectory.
      have hkin := QuadraticConstraint.hasDerivAt_quad_form
        (Q := P.mass⁻¹) hP.1.inv.isHermitian.isSymm hp
      have hpot : HasDerivAt (fun τ ↦ P.potential (q τ))
          (inner ℝ (P.gradPotential (q s)) (P.mass⁻¹.toEuclideanLin (p s))) s :=
        (hP.2.2 (q s)).hasFDerivAt.comp_hasDerivAt s hq
      -- Step 2: Deduce the hidden velocity constraint on [a, b] and constraint-force orthogonality.
      have h0 :
          (P.constraint.gradMatrix (q s))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p s)) = 0 := by
        have hd_g : HasDerivWithinAt (fun τ ↦ P.constraint.eval (q τ))
            ((P.constraint.gradMatrix (q s))ᵀ.toEuclideanLin (P.mass⁻¹.toEuclideanLin (p s)))
            (Icc a b) s :=
          (P.constraint.hasDerivAt_eval_comp hP.2.1 hq).hasDerivWithinAt
        have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin ν))) 0 (Icc a b) s :=
          hasDerivWithinAt_const s (Icc a b) 0
        have heq_on : EqOn (fun τ ↦ P.constraint.eval (q τ)) (fun _ ↦ 0) (Icc a b) :=
          fun τ hτ ↦ (hsol τ hτ).2.2
        exact (uniqueDiffOn_Icc hlt s hs).eq_deriv (Icc a b) hd_g
          (hconst.congr heq_on (heq_on hs))
      have hgrad_orth :
          inner ℝ (P.mass⁻¹.toEuclideanLin (p s))
            ((P.constraint.gradMatrix (q s)).toEuclideanLin (lam s)) = 0 := by
        have hadj : (P.constraint.gradMatrix (q s))ᵀ.toEuclideanLin =
            (P.constraint.gradMatrix (q s)).toEuclideanLin.adjoint := by
          simpa using
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint (P.constraint.gradMatrix (q s))
        calc inner ℝ (P.mass⁻¹.toEuclideanLin (p s))
              ((P.constraint.gradMatrix (q s)).toEuclideanLin (lam s))
            = inner ℝ ((P.constraint.gradMatrix (q s)).toEuclideanLin.adjoint
                (P.mass⁻¹.toEuclideanLin (p s))) (lam s) :=
              (LinearMap.adjoint_inner_left _ _ _).symm
          _ = inner ℝ ((P.constraint.gradMatrix (q s))ᵀ.toEuclideanLin
                (P.mass⁻¹.toEuclideanLin (p s))) (lam s) := by rw [← hadj]
          _ = 0 := by rw [h0, inner_zero_left]
      -- Step 3: Cancel kinetic and potential derivatives to conclude dH/ds = 0.
      refine (hkin.sub hpot).congr_deriv ?_
      rw [inner_sub_right, hgrad_orth, sub_zero, real_inner_comm (P.mass⁻¹.toEuclideanLin (p s))]
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hint
    exact (sub_eq_zero.mp hint.symm)

/-- Along any exact constrained solution, the augmented Hamiltonian $\hat{H}(q, p, \lambda)$
coincides with $H(q, p)$. -/
theorem augmentedHamiltonian_eq_hamiltonian_of_isExactSolution {P : ConstrainedHamiltonian m ν}
    {q p : ℝ → EuclideanSpace ℝ (Fin m)} {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {I : Set ℝ}
    (hsol : P.IsExactSolution q p lam I) {t : ℝ} (ht : t ∈ I) :
    P.augmentedHamiltonian (q t) (p t) (lam t) = P.hamiltonian (q t) (p t) := by
  rw [augmentedHamiltonian_def, (hsol t ht).2.2, inner_zero_right, add_zero]

/-- Along any exact constrained solution on $[a, b]$, the augmented Hamiltonian is conserved:
$\hat{H}(q(b), p(b), \lambda(b)) = H(q(a), p(a))$. -/
theorem augmentedHamiltonian_eq_of_isExactSolution {P : ConstrainedHamiltonian m ν}
    (hP : P.IsWellPosed) {q p : ℝ → EuclideanSpace ℝ (Fin m)}
    {lam : ℝ → EuclideanSpace ℝ (Fin ν)} {a b : ℝ} (hab : a ≤ b)
    (hsol : P.IsExactSolution q p lam (Icc a b)) :
    P.augmentedHamiltonian (q b) (p b) (lam b) = P.hamiltonian (q a) (p a) := by
  rw [P.augmentedHamiltonian_eq_hamiltonian_of_isExactSolution hsol ⟨hab, le_rfl⟩,
    P.hamiltonian_eq_of_isExactSolution hP hab hsol]

end ConstrainedHamiltonian

end PaperLib.Dynamics
