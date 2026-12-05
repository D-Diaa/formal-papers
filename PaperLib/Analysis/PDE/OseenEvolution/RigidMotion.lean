/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rigid-Body Kinematics, Weighted Hölder Classes, and Derivative Embedding

This module develops three-dimensional Euclidean rigid-body kinematics, the linear radial weight
$x \mapsto 1 + \|x\|$, general normed- and Banach-space Hölder and singular weighted
$C^{1,\vartheta}_\gamma$ spaces on $[0, \infty)$, the fundamental-theorem embedding
$C^{1,\vartheta}_\gamma \hookrightarrow C^{0,1-\gamma}$, and its specialization to
time-dependent rigid motions $(\eta, \omega) \colon [0, \infty) \to \mathbb{R}^3 \times
\mathbb{R}^3$ via the $\ell^1$-product norm $\|(\eta, \omega)\|_{\ell^1} = \|\eta\| + \|\omega\|$.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.OseenEvolution.crossEuclid3`, `PaperLib.OseenEvolution.rigidVelocity`,
  `PaperLib.OseenEvolution.radialLinearWeight`: 3D real cross product, rigid-body velocity field
  $\eta + \omega \times x$, and linear radial weight $1 + \|x\|$.
* `PaperLib.OseenEvolution.timeSupNorm`, `PaperLib.OseenEvolution.timeHolderSeminorm`,
  `PaperLib.OseenEvolution.timeHolderNorm`, `PaperLib.OseenEvolution.IsTimeHolderOn`,
  `PaperLib.OseenEvolution.IsTimeBoundedHolder`: normed-space supremum norm, $\theta$-Hölder
  seminorm and norm on $[0, T]$, and local/global Hölder classes on $[0, \infty)$.
* `PaperLib.OseenEvolution.IsTimeC1HolderOn`, `PaperLib.OseenEvolution.timeDerivWeightedSup`,
  `PaperLib.OseenEvolution.timeDerivHolderSeminorm`, `PaperLib.OseenEvolution.timeC1GammaNorm`,
  `PaperLib.OseenEvolution.timeC1HolderNorm`: singular weighted $C^{1,\vartheta}_\gamma$ class
  and horizon-parameterized norms.
* `PaperLib.OseenEvolution.rigidMotionSupNorm`,
  `PaperLib.OseenEvolution.rigidMotionHolderSeminorm`,
  `PaperLib.OseenEvolution.IsRigidMotionHolderOn`,
  `PaperLib.OseenEvolution.IsRigidMotionBoundedHolder`,
  `PaperLib.OseenEvolution.IsRigidMotionC1HolderOn`,
  `PaperLib.OseenEvolution.rigidMotionDerivWeightedSup`,
  `PaperLib.OseenEvolution.rigidMotionDerivHolderSeminorm`,
  `PaperLib.OseenEvolution.rigidMotionC1HolderNorm`: $\ell^1$-product specialization to
  time-dependent rigid motions $(\eta, \omega)$.

## Main results

* `PaperLib.OseenEvolution.norm_crossEuclid3_le`,
  `PaperLib.OseenEvolution.radialLinearWeight_rpow_le`,
  `PaperLib.OseenEvolution.norm_rigidVelocity_le_mul_radialLinearWeight`.
* `PaperLib.OseenEvolution.IsTimeHolderOn.exists_holderOnWith`,
  `PaperLib.OseenEvolution.IsTimeC1HolderOn.timeHolderSeminorm_le`,
  `PaperLib.OseenEvolution.IsTimeC1HolderOn.isTimeHolderOn`,
  `PaperLib.OseenEvolution.IsTimeC1HolderOn.timeHolderNorm_le_timeC1GammaNorm`,
  `PaperLib.OseenEvolution.IsTimeC1HolderOn.timeHolderNorm_le_timeC1HolderNorm`.
* `PaperLib.OseenEvolution.IsRigidMotionC1HolderOn.rigidMotionHolderSeminorm_le`,
  `PaperLib.OseenEvolution.IsRigidMotionC1HolderOn.isRigidMotionHolderOn`,
  `PaperLib.OseenEvolution.IsRigidMotionC1HolderOn.supNorm_add_holderSeminorm_le`,
  `PaperLib.OseenEvolution.IsRigidMotionC1HolderOn.supNorm_add_holderSeminorm_le_c1HolderNorm`.
* `PaperLib.OseenEvolution.isTimeC1HolderOn_linear`,
  `PaperLib.OseenEvolution.not_isTimeHolderOn_step`,
  `PaperLib.OseenEvolution.not_isTimeHolderOn_theta_two`,
  `PaperLib.OseenEvolution.isRigidMotionC1HolderOn_linear`,
  `PaperLib.OseenEvolution.not_isRigidMotionHolderOn_step`,
  `PaperLib.OseenEvolution.not_isRigidMotionHolderOn_theta_two`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer, 2011, DOI: `10.1007/978-0-387-09620-9`.
* G. P. Galdi and A. L. Silvestre, *Strong Solutions to the Navier-Stokes Equations Around a
  Rotating Obstacle*, Arch. Ration. Mech. Anal. **176** (2004), 331–350,
  DOI: `10.1007/s00205-004-0348-z`.
* T. Hansel and A. Rhandi, *The Oseen–Navier–Stokes flow in the exterior of a rotating obstacle:
  The non-autonomous case*, J. Reine Angew. Math. (Crelles Journal) **2014** (2013), 1–26,
  DOI: `10.1515/crelle-2012-0113`.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, DOI: `10.1007/978-3-0348-9234-6`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Real

public section

namespace PaperLib.OseenEvolution

/-! ### 1. Three-Dimensional Real Cross Product and Rigid-Body Velocity Field -/

section RigidKinematics

/-- Three-dimensional real cross product $a \times b \in \mathbb{R}^3$ on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def crossEuclid3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)

/-- Unfolding formula for `crossEuclid3`. -/
theorem crossEuclid3_def (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a b = WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) := rfl

/-- Zeroth coordinate $(a \times b)_0 = a_1 b_2 - a_2 b_1$ of `crossEuclid3`. -/
@[simp, grind =]
theorem crossEuclid3_apply_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

/-- First coordinate $(a \times b)_1 = a_2 b_0 - a_0 b_2$ of `crossEuclid3`. -/
@[simp, grind =]
theorem crossEuclid3_apply_one (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

/-- Second coordinate $(a \times b)_2 = a_0 b_1 - a_1 b_0$ of `crossEuclid3`. -/
@[simp, grind =]
theorem crossEuclid3_apply_two (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- Left annihilation $0 \times b = 0$ for `crossEuclid3`. -/
@[simp]
theorem crossEuclid3_zero_left (b : EuclideanSpace ℝ (Fin 3)) : crossEuclid3 0 b = 0 := by
  ext j; fin_cases j <;> simp

/-- Right annihilation $a \times 0 = 0$ for `crossEuclid3`. -/
@[simp]
theorem crossEuclid3_zero_right (a : EuclideanSpace ℝ (Fin 3)) : crossEuclid3 a 0 = 0 := by
  ext j; fin_cases j <;> simp

/-- Self-annihilation $a \times a = 0$ for `crossEuclid3`. -/
@[simp]
theorem crossEuclid3_self (a : EuclideanSpace ℝ (Fin 3)) : crossEuclid3 a a = 0 := by
  ext j; fin_cases j <;> simp [mul_comm]

/-- Skew-symmetry $a \times b = -(b \times a)$ of `crossEuclid3`. -/
theorem crossEuclid3_anticomm (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a b = -crossEuclid3 b a := by ext j; fin_cases j <;> simp <;> ring

/-- Additivity in the first argument $(a + b) \times c = a \times c + b \times c$. -/
theorem crossEuclid3_add_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (a + b) c = crossEuclid3 a c + crossEuclid3 b c := by
  ext j; fin_cases j <;> simp <;> ring

/-- Additivity in the second argument $a \times (b + c) = a \times b + a \times c$. -/
theorem crossEuclid3_add_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a (b + c) = crossEuclid3 a b + crossEuclid3 a c := by
  ext j; fin_cases j <;> simp <;> ring

/-- Scalar homogeneity in the first argument $(r a) \times b = r (a \times b)$. -/
theorem crossEuclid3_smul_left (r : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (r • a) b = r • crossEuclid3 a b := by
  ext j; fin_cases j <;> simp <;> ring

/-- Scalar homogeneity in the second argument $a \times (r b) = r (a \times b)$. -/
theorem crossEuclid3_smul_right (r : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 a (r • b) = r • crossEuclid3 a b := by
  ext j; fin_cases j <;> simp <;> ring

/-- Submultiplicative Euclidean norm inequality $\|a \times b\| \le \|a\| \|b\|$. -/
theorem norm_crossEuclid3_le (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖crossEuclid3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossEuclid3_apply_zero, crossEuclid3_apply_one, crossEuclid3_apply_two,
    Real.norm_eq_abs, sq_abs]
  have hlag :
      (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
      (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by ring
  linarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

/-- Orthogonality $\langle a \times b, a \rangle = 0$ to the first factor. -/
@[simp]
theorem inner_crossEuclid3_self_left (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossEuclid3 a b, a⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, crossEuclid3_apply_zero, crossEuclid3_apply_one,
    crossEuclid3_apply_two]
  ring

/-- Orthogonality $\langle a \times b, b \rangle = 0$ to the second factor. -/
@[simp]
theorem inner_crossEuclid3_self_right (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossEuclid3 a b, b⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, crossEuclid3_apply_zero, crossEuclid3_apply_one,
    crossEuclid3_apply_two]
  ring

/-- Continuity of the three-dimensional cross product `(a, b) ↦ a × b`. -/
@[continuity, fun_prop]
theorem continuous_crossEuclid3 :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      crossEuclid3 p.fst p.snd) := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun j ↦ ?_)
  have h1 : ∀ i : Fin 3,
      Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.fst i) :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_fst
  have h2 : ∀ i : Fin 3,
      Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.snd i) :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_snd
  fin_cases j <;> simp only [crossProduct] <;> fun_prop

/-- Rigid-body velocity field $v(x) = \eta + \omega \times x$ with translational velocity $\eta$
and angular velocity $\omega$. -/
@[expose]
def rigidVelocity (η ω x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  η + crossEuclid3 ω x

/-- Evaluation formula for `rigidVelocity`. -/
@[simp, grind =]
theorem rigidVelocity_apply (η ω x : EuclideanSpace ℝ (Fin 3)) :
    rigidVelocity η ω x = η + crossEuclid3 ω x := rfl

/-- Purely rotational rigid velocity when $\eta = 0$. -/
theorem rigidVelocity_zero_left (ω x : EuclideanSpace ℝ (Fin 3)) :
    rigidVelocity 0 ω x = crossEuclid3 ω x := by simp [rigidVelocity_apply]

/-- Pointwise Euclidean norm bound
$\| \eta + \omega \times x \| \le \|\eta\| + \|\omega\| \|x\|$. -/
theorem norm_rigidVelocity_le (η ω x : EuclideanSpace ℝ (Fin 3)) :
    ‖rigidVelocity η ω x‖ ≤ ‖η‖ + ‖ω‖ * ‖x‖ :=
  (norm_add_le η (crossEuclid3 ω x)).trans (add_le_add le_rfl (norm_crossEuclid3_le ω x))

/-- Joint continuity of `(η, ω, x) ↦ rigidVelocity η ω x`. -/
@[continuity, fun_prop]
theorem continuous_rigidVelocity :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) ↦
      rigidVelocity p.fst p.snd.fst p.snd.snd) := by
  simp only [rigidVelocity_apply]
  exact continuous_fst.add
    (continuous_crossEuclid3.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd)))

/-- Linear radial weight $w(x) = 1 + \|x\|$ on $\mathbb{R}^3$. -/
@[expose]
noncomputable def radialLinearWeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + ‖x‖

/-- Evaluation formula for `radialLinearWeight`. -/
@[grind =]
theorem radialLinearWeight_apply (x : EuclideanSpace ℝ (Fin 3)) :
    radialLinearWeight x = 1 + ‖x‖ := rfl

/-- Lower bound $1 \le 1 + \|x\|$. -/
theorem one_le_radialLinearWeight (x : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ radialLinearWeight x := le_add_of_nonneg_right (norm_nonneg x)

/-- Strict positivity $0 < 1 + \|x\|$. -/
theorem radialLinearWeight_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < radialLinearWeight x :=
  lt_of_lt_of_le zero_lt_one (one_le_radialLinearWeight x)

/-- Norm domination $\|x\| \le 1 + \|x\|$. -/
theorem norm_le_radialLinearWeight (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ radialLinearWeight x := le_add_of_nonneg_left zero_le_one

/-- Subadditive triangle inequality $1 + \|x\| \le \|x - y\| + (1 + \|y\|)$. -/
theorem radialLinearWeight_le_add_norm_sub (x y : EuclideanSpace ℝ (Fin 3)) :
    radialLinearWeight x ≤ ‖x - y‖ + radialLinearWeight y := by
  simp only [radialLinearWeight_apply]
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
  linarith

/-- Power quasi-subadditivity $(1 + \|x\|)^\alpha \le \max(2^{\alpha - 1}, 1) (\|x - y\|^\alpha +
(1 + \|y\|)^\alpha)$ for all $\alpha \ge 0$. -/
theorem radialLinearWeight_rpow_le (x y : EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 ≤ α) :
    radialLinearWeight x ^ α ≤
      max (2 ^ (α - 1)) 1 * (‖x - y‖ ^ α + radialLinearWeight y ^ α) := by
  have hxy0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hy0 : 0 ≤ radialLinearWeight y := (radialLinearWeight_pos y).le
  refine (Real.rpow_le_rpow (radialLinearWeight_pos x).le
    (radialLinearWeight_le_add_norm_sub x y) hα).trans ?_
  rcases le_or_gt α 1 with hα1 | hα1
  · have h2 : (2 : ℝ) ^ (α - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonpos.2 hα1)
    rw [max_eq_right h2, one_mul]
    exact Real.rpow_add_le_add_rpow hxy0 hy0 hα hα1
  · have h2 : (1 : ℝ) ≤ 2 ^ (α - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonneg.2 hα1.le)
    rw [max_eq_left h2]
    lift ‖x - y‖ to ℝ≥0 using hxy0 with a
    lift radialLinearWeight y to ℝ≥0 using hy0 with b
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hα1.le

/-- Continuity of `radialLinearWeight`. -/
@[continuity, fun_prop]
theorem continuous_radialLinearWeight : Continuous radialLinearWeight :=
  continuous_const.add continuous_norm

/-- Borel measurability of `radialLinearWeight`. -/
@[fun_prop]
theorem measurable_radialLinearWeight : Measurable radialLinearWeight :=
  continuous_radialLinearWeight.measurable

/-- Weighted pointwise velocity bound $\|\eta + \omega \times x\| \le (\|\eta\| + \|\omega\|)
(1 + \|x\|)$. -/
theorem norm_rigidVelocity_le_mul_radialLinearWeight (η ω x : EuclideanSpace ℝ (Fin 3)) :
    ‖rigidVelocity η ω x‖ ≤ (‖η‖ + ‖ω‖) * radialLinearWeight x := by
  calc ‖rigidVelocity η ω x‖
      ≤ ‖η‖ + ‖ω‖ * ‖x‖ := norm_rigidVelocity_le η ω x
    _ ≤ (‖η‖ + ‖ω‖) * 1 + (‖η‖ + ‖ω‖) * ‖x‖ := by
        nlinarith [norm_nonneg η, norm_nonneg ω, norm_nonneg x]
    _ = (‖η‖ + ‖ω‖) * radialLinearWeight x := by rw [radialLinearWeight_apply]; ring

end RigidKinematics

/-! ### 2. Normed-Space Time-Weighted Hölder and $C^{1,\vartheta}_\gamma$ Classes -/

section TimeSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Supremum norm $\sup_{t \in [0, T]} \|f(t)\|$ of a curve $f \colon \mathbb{R} \to E$ on
$[0, T]$. -/
noncomputable def timeSupNorm (f : ℝ → E) (T : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖f t‖}

/-- Unfolding formula for `timeSupNorm`. -/
theorem timeSupNorm_def (f : ℝ → E) (T : ℝ) :
    timeSupNorm f T = sSup {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖f t‖} := by
  unfold timeSupNorm; rfl

/-- Nonnegativity of `timeSupNorm`. -/
theorem timeSupNorm_nonneg (f : ℝ → E) (T : ℝ) : 0 ≤ timeSupNorm f T :=
  Real.sSup_nonneg (fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _)

/-- Upper bound on `timeSupNorm f T` from a pointwise bound on $[0, T]$. -/
theorem timeSupNorm_le_of_forall_le {f : ℝ → E} {T M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, 0 ≤ t → t ≤ T → ‖f t‖ ≤ M) : timeSupNorm f T ≤ M :=
  Real.sSup_le (fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hbound t ht.1 ht.2) hM

/-- Boundedness above of `{‖f t‖ : t ∈ [0, T]}` when `f` is continuous on $[0, T]$. -/
theorem bddAbove_timeSupSet_of_continuousOn {f : ℝ → E} {T : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖f t‖} := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  exact ⟨M, fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hM ⟨t, ht, rfl⟩⟩

/-- Pointwise domination $\|f(t)\| \le \|f\|_{0, T}$ for continuous curves on $[0, T]$. -/
theorem norm_le_timeSupNorm {f : ℝ → E} {T t : ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖f t‖ ≤ timeSupNorm f T :=
  le_csSup (bddAbove_timeSupSet_of_continuousOn hf) ⟨t, ht, rfl⟩

/-- $\theta$-Hölder seminorm $\sup_{0 \le s < t \le T} \frac{\|f(t) - f(s)\|}{(t - s)^\theta}$
of a curve $f \colon \mathbb{R} \to E$ on $[0, T]$. -/
noncomputable def timeHolderSeminorm (f : ℝ → E) (θ T : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T,
    s < t ∧ r = ‖f t - f s‖ / (t - s) ^ θ}

/-- Unfolding formula for `timeHolderSeminorm`. -/
theorem timeHolderSeminorm_def (f : ℝ → E) (θ T : ℝ) :
    timeHolderSeminorm f θ T =
      sSup {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T,
        s < t ∧ r = ‖f t - f s‖ / (t - s) ^ θ} := by
  unfold timeHolderSeminorm; rfl

/-- Nonnegativity of `timeHolderSeminorm`. -/
theorem timeHolderSeminorm_nonneg (f : ℝ → E) (θ T : ℝ) : 0 ≤ timeHolderSeminorm f θ T :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hst, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.2 hst.le) _)

/-- Upper bound on `timeHolderSeminorm f θ T` from a difference-quotient bound on $[0, T]$. -/
theorem timeHolderSeminorm_le_of_forall_le {f : ℝ → E} {θ T C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ‖f t - f s‖ ≤ C * (t - s) ^ θ) :
    timeHolderSeminorm f θ T ≤ C :=
  Real.sSup_le (fun _ ⟨s, hs, t, ht, hst, hr⟩ ↦ hr ▸
    (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.2 hst) _)).2 (hbound s t hs.1 hst ht.2)) hC

/-- Horizon-parameterized $C^{0,\theta}([0, T]; E)$ norm $\|f\|_{0, T} + [f]_{\theta, T}$. -/
noncomputable def timeHolderNorm (f : ℝ → E) (θ T : ℝ) : ℝ :=
  timeSupNorm f T + timeHolderSeminorm f θ T

/-- Unfolding formula for `timeHolderNorm`. -/
theorem timeHolderNorm_def (f : ℝ → E) (θ T : ℝ) :
    timeHolderNorm f θ T = timeSupNorm f T + timeHolderSeminorm f θ T := by
  unfold timeHolderNorm; rfl

/-- Nonnegativity of `timeHolderNorm`. -/
theorem timeHolderNorm_nonneg (f : ℝ → E) (θ T : ℝ) : 0 ≤ timeHolderNorm f θ T :=
  add_nonneg (timeSupNorm_nonneg f T) (timeHolderSeminorm_nonneg f θ T)

/-- Local $\theta$-Hölder regularity class $C^{0,\theta}_{\mathrm{loc}}([0, \infty); E)$ for
curves $f \colon \mathbb{R} \to E$ with $0 < \theta \le 1$. -/
def IsTimeHolderOn (θ : ℝ) (f : ℝ → E) : Prop :=
  0 < θ ∧ θ ≤ 1 ∧ ∀ T : ℝ, 0 < T →
    ContinuousOn f (Set.Icc 0 T) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
        ‖f t - f s‖ ≤ C * (t - s) ^ θ

/-- Characterization of `IsTimeHolderOn`. -/
theorem isTimeHolderOn_iff (θ : ℝ) (f : ℝ → E) :
    IsTimeHolderOn θ f ↔
      0 < θ ∧ θ ≤ 1 ∧ ∀ T : ℝ, 0 < T →
        ContinuousOn f (Set.Icc 0 T) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
            ‖f t - f s‖ ≤ C * (t - s) ^ θ := by
  unfold IsTimeHolderOn; rfl

/-- Positivity of the Hölder exponent $\theta > 0$ from `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.theta_pos {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) : 0 < θ := h.1

/-- Upper bound $\theta \le 1$ on the Hölder exponent from `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.theta_le_one {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) : θ ≤ 1 := h.2.1

/-- Continuity of `f` on $[0, T]$ for any $T > 0$ from `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.continuousOn {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f)
    {T : ℝ} (hT : 0 < T) : ContinuousOn f (Set.Icc 0 T) := (h.2.2 T hT).1

/-- Boundedness above of the supremum-norm defining set for `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.bddAbove_supSet {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) (T : ℝ) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖f t‖} := by
  have hT1 : 0 < max T 1 := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  exact bddAbove_timeSupSet_of_continuousOn
    ((h.continuousOn hT1).mono (Set.Icc_subset_Icc_right (le_max_left T 1)))

/-- Boundedness above of the Hölder difference-quotient set for `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.bddAbove_holderSet {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) (T : ℝ) :
    BddAbove {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T,
      s < t ∧ r = ‖f t - f s‖ / (t - s) ^ θ} := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun _ ⟨_, hs, _, ht, _⟩ ↦ by linarith [hs.1, ht.2]⟩
  · obtain ⟨C, _, hC⟩ := (h.2.2 T hT).2
    exact ⟨C, fun _ ⟨s, hs, t, ht, hst, hr⟩ ↦ hr ▸
      (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.2 hst) _)).2 (hC s t hs.1 hst ht.2)⟩

/-- Supremum-norm bound $\|f(t)\| \le \mathrm{timeSupNorm}\,f\,T$ for `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.norm_le {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) {T t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖f t‖ ≤ timeSupNorm f T :=
  le_csSup (h.bddAbove_supSet T) ⟨t, ht, rfl⟩

/-- Quantitative Hölder increment bound
$\|f(t) - f(s)\| \le [f]_{\theta, T} (t - s)^\theta$ for `IsTimeHolderOn`. -/
theorem IsTimeHolderOn.norm_sub_le {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) {T s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖f t - f s‖ ≤ timeHolderSeminorm f θ T * (t - s) ^ θ := by
  have hle : ‖f t - f s‖ / (t - s) ^ θ ≤ timeHolderSeminorm f θ T :=
    le_csSup (h.bddAbove_holderSet T)
      ⟨s, ⟨hs, hst.le.trans ht⟩, t, ⟨hs.trans hst.le, ht⟩, hst, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.2 hst) _)).1 hle

private lemma holderOnWith_of_forall_le {f : ℝ → E} {C r : ℝ≥0} {T : ℝ}
    (hbound : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ‖f t - f s‖ ≤ (C : ℝ) * (t - s) ^ (r : ℝ)) :
    HolderOnWith C r f (Set.Icc 0 T) := by
  intro x hx y hy
  have hstep : ∀ (a b : ℝ), dist (f a) (f b) ≤ (C : ℝ) * dist a b ^ (r : ℝ) →
      edist (f a) (f b) ≤ (C : ℝ≥0∞) * edist a b ^ (r : ℝ) := fun a b hbd ↦ by
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (f a) (f b))
        ≤ ENNReal.ofReal ((C : ℝ) * dist a b ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal hbd
      _ = ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (dist a b ^ (r : ℝ)) :=
          ENNReal.ofReal_mul C.coe_nonneg
      _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist a b) ^ (r : ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · refine hstep x y ?_
    rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_neg (sub_neg.2 hxy), neg_sub]
    exact hbound x y hx.1 hxy hy.2
  · simp
  · refine hstep x y ?_
    rw [dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.2 hyx)]
    exact hbound y x hy.1 hyx hx.2

/-- Finite Mathlib `HolderOnWith` certificate on each compact interval $[0, T]$ from
`IsTimeHolderOn`. -/
theorem IsTimeHolderOn.exists_holderOnWith {θ : ℝ} {f : ℝ → E} (h : IsTimeHolderOn θ f) (T : ℝ) :
    ∃ C : ℝ≥0, HolderOnWith C ⟨θ, h.theta_pos.le⟩ f (Set.Icc 0 T) :=
  ⟨⟨timeHolderSeminorm f θ T, timeHolderSeminorm_nonneg f θ T⟩,
    holderOnWith_of_forall_le fun _ _ ↦ h.norm_sub_le⟩

/-- Global bounded $\theta$-Hölder regularity class $C^{0,\theta}([0, \infty); E) \cap
L^\infty(0, \infty; E)$. -/
def IsTimeBoundedHolder (θ : ℝ) (f : ℝ → E) : Prop :=
  0 < θ ∧ θ ≤ 1 ∧ ContinuousOn f (Set.Ici 0) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s < t → ‖f t - f s‖ ≤ C * (t - s) ^ θ)

/-- Characterization of `IsTimeBoundedHolder`. -/
theorem isTimeBoundedHolder_iff (θ : ℝ) (f : ℝ → E) :
    IsTimeBoundedHolder θ f ↔
      0 < θ ∧ θ ≤ 1 ∧ ContinuousOn f (Set.Ici 0) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s < t → ‖f t - f s‖ ≤ C * (t - s) ^ θ) := by
  unfold IsTimeBoundedHolder; rfl

/-- Global bounded Hölder regularity implies local Hölder regularity on every $[0, T]$. -/
theorem IsTimeBoundedHolder.isTimeHolderOn {θ : ℝ} {f : ℝ → E} (h : IsTimeBoundedHolder θ f) :
    IsTimeHolderOn θ f := by
  refine ⟨h.1, h.2.1, fun T _ ↦ ⟨h.2.2.1.mono Set.Icc_subset_Ici_self, ?_⟩⟩
  obtain ⟨C, hC0, hC⟩ := h.2.2.2.2
  exact ⟨C, hC0, fun s t hs hst _ ↦ hC s t hs hst⟩

/-- Uniform supremum bound across all horizons $T$ for `IsTimeBoundedHolder`. -/
theorem IsTimeBoundedHolder.exists_timeSupNorm_le {θ : ℝ} {f : ℝ → E}
    (h : IsTimeBoundedHolder θ f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, timeSupNorm f T ≤ M := by
  obtain ⟨M, hM0, hM⟩ := h.2.2.2.1
  exact ⟨M, hM0, fun T ↦ timeSupNorm_le_of_forall_le hM0 (fun t ht0 _ ↦ hM t ht0)⟩

/-- Uniform Hölder seminorm bound across all horizons $T$ for `IsTimeBoundedHolder`. -/
theorem IsTimeBoundedHolder.exists_timeHolderSeminorm_le {θ : ℝ} {f : ℝ → E}
    (h : IsTimeBoundedHolder θ f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, timeHolderSeminorm f θ T ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.2.2.2.2
  exact ⟨C, hC0, fun T ↦ timeHolderSeminorm_le_of_forall_le hC0 (fun s t hs hst _ ↦ hC s t hs hst)⟩

end TimeSeminormed

section TimeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Singular weighted $C^{1,\vartheta}_\gamma$ regularity class on $[0, \infty)$ for curves into
a real normed space $E$ with $0 < \vartheta \le 1$ and $0 \le \gamma < 1$. -/
def IsTimeC1HolderOn (ϑ γ : ℝ) (f : ℝ → E) : Prop :=
  0 < ϑ ∧ ϑ ≤ 1 ∧ 0 ≤ γ ∧ γ < 1 ∧
    ContinuousOn f (Set.Ici 0) ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t) ∧
    ContinuousOn (deriv f) (Set.Ioi 0) ∧
    (∀ T : ℝ, 0 < T → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      t ^ γ * ‖deriv f t‖ ≤ C₁) ∧
    (∀ T : ℝ, 0 < T → ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ τ t : ℝ, 0 < t → t ≤ T →
      t / 2 < τ → τ < t →
      ‖deriv f t - deriv f τ‖ ≤ C₂ * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ)))

/-- Characterization of `IsTimeC1HolderOn`. -/
theorem isTimeC1HolderOn_iff (ϑ γ : ℝ) (f : ℝ → E) :
    IsTimeC1HolderOn ϑ γ f ↔
      0 < ϑ ∧ ϑ ≤ 1 ∧ 0 ≤ γ ∧ γ < 1 ∧
        ContinuousOn f (Set.Ici 0) ∧
        (∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t) ∧
        ContinuousOn (deriv f) (Set.Ioi 0) ∧
        (∀ T : ℝ, 0 < T → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, 0 < t → t ≤ T →
          t ^ γ * ‖deriv f t‖ ≤ C₁) ∧
        (∀ T : ℝ, 0 < T → ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ τ t : ℝ, 0 < t → t ≤ T →
          t / 2 < τ → τ < t →
          ‖deriv f t - deriv f τ‖ ≤ C₂ * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ))) := by
  unfold IsTimeC1HolderOn; rfl

/-- Positivity $\vartheta > 0$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.vartheta_pos {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : 0 < ϑ := h.1

/-- Upper bound $\vartheta \le 1$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.vartheta_le_one {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : ϑ ≤ 1 := h.2.1

/-- Nonnegativity $\gamma \ge 0$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.gamma_nonneg {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : 0 ≤ γ := h.2.2.1

/-- Strict upper bound $\gamma < 1$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.gamma_lt_one {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : γ < 1 := h.2.2.2.1

/-- Continuity of `f` on $[0, \infty)$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.continuousOn {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : ContinuousOn f (Set.Ici 0) := h.2.2.2.2.1

/-- Pointwise differentiability of `f` on $(0, \infty)$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.differentiableAt {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ f t :=
  h.2.2.2.2.2.1 t ht

/-- Continuity of `deriv f` on $(0, \infty)$ from `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.continuousOn_deriv {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : ContinuousOn (deriv f) (Set.Ioi 0) := h.2.2.2.2.2.2.1

/-- Time-weighted derivative supremum $[f']_{\gamma, T}^{(0)} =
\sup_{t \in (0, T]} t^\gamma \|f'(t)\|$. -/
noncomputable def timeDerivWeightedSup (f : ℝ → E) (γ T : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, r = t ^ γ * ‖deriv f t‖}

/-- Unfolding formula for `timeDerivWeightedSup`. -/
theorem timeDerivWeightedSup_def (f : ℝ → E) (γ T : ℝ) :
    timeDerivWeightedSup f γ T =
      sSup {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, r = t ^ γ * ‖deriv f t‖} := by
  unfold timeDerivWeightedSup; rfl

/-- Nonnegativity of `timeDerivWeightedSup`. -/
theorem timeDerivWeightedSup_nonneg (f : ℝ → E) (γ T : ℝ) :
    0 ≤ timeDerivWeightedSup f γ T :=
  Real.sSup_nonneg fun _ ⟨_, ht, hr⟩ ↦ hr ▸ mul_nonneg (Real.rpow_nonneg ht.1.le γ) (norm_nonneg _)

/-- Boundedness above of the weighted derivative set for `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.bddAbove_derivWeightedSupSet {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) (T : ℝ) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, r = t ^ γ * ‖deriv f t‖} := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun _ ⟨_, ht, _⟩ ↦ by linarith [ht.1, ht.2]⟩
  · obtain ⟨C₁, _, hC₁⟩ := h.2.2.2.2.2.2.2.1 T hT
    exact ⟨C₁, fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hC₁ t ht.1 ht.2⟩

/-- Pointwise weighted derivative bound
$t^\gamma \|f'(t)\| \le [f']_{\gamma, T}^{(0)}$ for `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.rpow_mul_norm_deriv_le {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    t ^ γ * ‖deriv f t‖ ≤ timeDerivWeightedSup f γ T :=
  le_csSup (h.bddAbove_derivWeightedSupSet T) ⟨t, ⟨ht0, htT⟩, rfl⟩

/-- Time-weighted derivative Hölder seminorm $[f']_{\vartheta, \gamma, T} =
\sup_{0 < t \le T,\, t/2 < \tau < t} \tau^{\gamma + \vartheta} \frac{\|f'(t) - f'(\tau)\|}{(t -
\tau)^\vartheta}$. -/
noncomputable def timeDerivHolderSeminorm (f : ℝ → E) (ϑ γ T : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ τ : ℝ, t / 2 < τ ∧ τ < t ∧
    r = τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖ / (t - τ) ^ ϑ}

/-- Unfolding formula for `timeDerivHolderSeminorm`. -/
theorem timeDerivHolderSeminorm_def (f : ℝ → E) (ϑ γ T : ℝ) :
    timeDerivHolderSeminorm f ϑ γ T =
      sSup {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ τ : ℝ, t / 2 < τ ∧ τ < t ∧
        r = τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖ / (t - τ) ^ ϑ} := by
  unfold timeDerivHolderSeminorm; rfl

/-- Nonnegativity of `timeDerivHolderSeminorm`. -/
theorem timeDerivHolderSeminorm_nonneg (f : ℝ → E) (ϑ γ T : ℝ) :
    0 ≤ timeDerivHolderSeminorm f ϑ γ T :=
  Real.sSup_nonneg fun _ ⟨_, ht, _, _, hτ2, hr⟩ ↦
    hr ▸ div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (norm_nonneg _))
      (Real.rpow_nonneg (sub_nonneg.2 hτ2.le) _)

/-- Boundedness above of the weighted derivative Hölder set for `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.bddAbove_derivHolderSet {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) (T : ℝ) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ τ : ℝ, t / 2 < τ ∧ τ < t ∧
      r = τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖ / (t - τ) ^ ϑ} := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun _ ⟨_, ht, _⟩ ↦ by linarith [ht.1, ht.2]⟩
  · obtain ⟨C₂, _, hC₂⟩ := h.2.2.2.2.2.2.2.2 T hT
    refine ⟨C₂, fun _ ⟨t, ht, τ, hτ1, hτ2, hr⟩ ↦ hr ▸ ?_⟩
    have hτpos : 0 < τ := by linarith [ht.1]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.2 hτ2) _)]
    calc τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖
        ≤ τ ^ (γ + ϑ) * (C₂ * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ))) :=
          mul_le_mul_of_nonneg_left (hC₂ τ t ht.1 ht.2 hτ1 hτ2) (Real.rpow_nonneg hτpos.le _)
      _ = C₂ * (t - τ) ^ ϑ * (τ ^ (γ + ϑ) * τ ^ (-(γ + ϑ))) := by ring
      _ = C₂ * (t - τ) ^ ϑ := by
          rw [← Real.rpow_add hτpos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Pointwise weighted derivative Hölder bound for `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.rpow_mul_norm_deriv_sub_le {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) {T τ t : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    (hτ1 : t / 2 < τ) (hτ2 : τ < t) :
    ‖deriv f t - deriv f τ‖ ≤
      timeDerivHolderSeminorm f ϑ γ T * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ)) := by
  have hτpos : 0 < τ := by linarith
  have hle : τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖ / (t - τ) ^ ϑ ≤
      timeDerivHolderSeminorm f ϑ γ T :=
    le_csSup (h.bddAbove_derivHolderSet T) ⟨t, ⟨ht0, htT⟩, τ, hτ1, hτ2, rfl⟩
  have hmul : τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖ ≤
      timeDerivHolderSeminorm f ϑ γ T * (t - τ) ^ ϑ :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.2 hτ2) _)).1 hle
  calc ‖deriv f t - deriv f τ‖
      = τ ^ (-(γ + ϑ)) * (τ ^ (γ + ϑ) * ‖deriv f t - deriv f τ‖) := by
        rw [← mul_assoc, ← Real.rpow_add hτpos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ τ ^ (-(γ + ϑ)) * (timeDerivHolderSeminorm f ϑ γ T * (t - τ) ^ ϑ) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hτpos.le _)
    _ = timeDerivHolderSeminorm f ϑ γ T * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ)) := by ring

/-- Horizon-parameterized $C^1_\gamma([0, T]; E)$ norm
$\|f\|_{C^1_\gamma(0, T)} = \|f\|_{0, T} + [f']_{\gamma, T}^{(0)}$. -/
noncomputable def timeC1GammaNorm (f : ℝ → E) (γ T : ℝ) : ℝ :=
  timeSupNorm f T + timeDerivWeightedSup f γ T

/-- Unfolding formula for `timeC1GammaNorm`. -/
theorem timeC1GammaNorm_def (f : ℝ → E) (γ T : ℝ) :
    timeC1GammaNorm f γ T = timeSupNorm f T + timeDerivWeightedSup f γ T := by
  unfold timeC1GammaNorm; rfl

/-- Nonnegativity of `timeC1GammaNorm`. -/
theorem timeC1GammaNorm_nonneg (f : ℝ → E) (γ T : ℝ) : 0 ≤ timeC1GammaNorm f γ T :=
  add_nonneg (timeSupNorm_nonneg f T) (timeDerivWeightedSup_nonneg f γ T)

/-- Horizon-parameterized $C^{1,\vartheta}_\gamma([0, T]; E)$ norm
$\|f\|_{C^{1,\vartheta}_\gamma(0, T)} = \|f\|_{C^1_\gamma(0, T)} +
[f']_{\vartheta, \gamma, T}$. -/
noncomputable def timeC1HolderNorm (f : ℝ → E) (ϑ γ T : ℝ) : ℝ :=
  timeC1GammaNorm f γ T + timeDerivHolderSeminorm f ϑ γ T

/-- Unfolding formula for `timeC1HolderNorm`. -/
theorem timeC1HolderNorm_def (f : ℝ → E) (ϑ γ T : ℝ) :
    timeC1HolderNorm f ϑ γ T = timeC1GammaNorm f γ T + timeDerivHolderSeminorm f ϑ γ T := by
  unfold timeC1HolderNorm; rfl

/-- Nonnegativity of `timeC1HolderNorm`. -/
theorem timeC1HolderNorm_nonneg (f : ℝ → E) (ϑ γ T : ℝ) : 0 ≤ timeC1HolderNorm f ϑ γ T :=
  add_nonneg (timeC1GammaNorm_nonneg f γ T) (timeDerivHolderSeminorm_nonneg f ϑ γ T)

/-- Monotonicity $\|f\|_{C^1_\gamma(0, T)} \le \|f\|_{C^{1,\vartheta}_\gamma(0, T)}$. -/
theorem timeC1GammaNorm_le_timeC1HolderNorm (f : ℝ → E) (ϑ γ T : ℝ) :
    timeC1GammaNorm f γ T ≤ timeC1HolderNorm f ϑ γ T :=
  le_add_of_nonneg_right (timeDerivHolderSeminorm_nonneg f ϑ γ T)

end TimeNormed

section TimeBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma norm_sub_le_of_pos {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖f b - f a‖ ≤ ((1 - γ)⁻¹ * timeDerivWeightedSup f γ T) * (b - a) ^ (1 - γ) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hdiff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x := by
    rw [uIcc_of_le hab]; exact fun x hx ↦ h.differentiableAt (hsub hx)
  have hint : IntervalIntegrable (deriv f) volume a b :=
    (h.continuousOn_deriv.mono hsub).intervalIntegrable_of_Icc hab
  have hftc : f b - f a = ∫ τ in a..b, deriv f τ :=
    (intervalIntegral.integral_deriv_eq_sub hdiff hint).symm
  set M := timeDerivWeightedSup f γ T
  have hM0 : 0 ≤ M := timeDerivWeightedSup_nonneg f γ T
  have hp_pos : 0 < 1 - γ := sub_pos.2 h.gamma_lt_one
  have hp_le : 1 - γ ≤ 1 := sub_le_self 1 h.gamma_nonneg
  have hrpow_int : IntervalIntegrable (fun τ : ℝ ↦ M * τ ^ (-γ)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)).const_mul M
  have hpoint : ∀ τ ∈ Set.Icc a b, ‖deriv f τ‖ ≤ M * τ ^ (-γ) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := lt_of_lt_of_le ha hτ.1
    calc ‖deriv f τ‖
        = τ ^ (-γ) * (τ ^ γ * ‖deriv f τ‖) := by
          rw [← mul_assoc, ← Real.rpow_add hτ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ τ ^ (-γ) * M := mul_le_mul_of_nonneg_left
          (h.rpow_mul_norm_deriv_le hτ_pos (hτ.2.trans hb)) (Real.rpow_nonneg hτ_pos.le _)
      _ = M * τ ^ (-γ) := mul_comm _ _
  have hint_norm : ‖f b - f a‖ ≤ ((1 - γ)⁻¹ * M) * (b ^ (1 - γ) - a ^ (1 - γ)) := by
    rw [hftc]
    calc ‖∫ τ in a..b, deriv f τ‖
        ≤ ∫ τ in a..b, ‖deriv f τ‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ τ in a..b, M * τ ^ (-γ) :=
          intervalIntegral.integral_mono_on hab hint.norm hrpow_int hpoint
      _ = M * ∫ τ in a..b, τ ^ (-γ) := intervalIntegral.integral_const_mul M _
      _ = M * ((b ^ (-γ + 1) - a ^ (-γ + 1)) / (-γ + 1)) := by
          rw [integral_rpow (Or.inl (by linarith : -1 < -γ))]
      _ = ((1 - γ)⁻¹ * M) * (b ^ (1 - γ) - a ^ (1 - γ)) := by
          have hexp : -γ + 1 = 1 - γ := by ring
          rw [hexp]; ring
  have hrpow_sub : b ^ (1 - γ) - a ^ (1 - γ) ≤ (b - a) ^ (1 - γ) := by
    have hadd : b ^ (1 - γ) ≤ (b - a) ^ (1 - γ) + a ^ (1 - γ) := by
      simpa [sub_add_cancel] using
        Real.rpow_add_le_add_rpow (sub_nonneg.2 hab) ha.le hp_pos.le hp_le
    linarith
  exact hint_norm.trans (mul_le_mul_of_nonneg_left hrpow_sub
    (mul_nonneg (inv_nonneg.2 hp_pos.le) hM0))

private lemma norm_sub_le_derivWeightedSup {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) {T s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖f t - f s‖ ≤ ((1 - γ)⁻¹ * timeDerivWeightedSup f γ T) * (t - s) ^ (1 - γ) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · set C := (1 - γ)⁻¹ * timeDerivWeightedSup f γ T
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖f t - f a‖ ≤ C * (t - a) ^ (1 - γ) := by
      filter_upwards [Ioo_mem_nhdsGT hst] with a ha
      exact norm_sub_le_of_pos h ha.1 ha.2.le ht
    have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (h.continuousOn 0 le_rfl).mono Set.Ioi_subset_Ici_self
    have hrhs_at : ContinuousAt (fun a ↦ C * (t - a) ^ (1 - γ)) 0 :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
        (Or.inl (by simpa using hst.ne')))
    exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hf0).norm)
      (hrhs_at.tendsto.mono_left nhdsWithin_le_nhds) hev
  · exact norm_sub_le_of_pos h hs_pos hst.le ht

/-- Quantitative Hölder seminorm bound
$[f]_{1-\gamma, T} \le \frac{1}{1-\gamma} [f']_{\gamma, T}^{(0)}$ for `IsTimeC1HolderOn`. -/
theorem IsTimeC1HolderOn.timeHolderSeminorm_le {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) (T : ℝ) :
    timeHolderSeminorm f (1 - γ) T ≤ (1 - γ)⁻¹ * timeDerivWeightedSup f γ T :=
  timeHolderSeminorm_le_of_forall_le
    (mul_nonneg (inv_nonneg.2 (sub_pos.2 h.gamma_lt_one).le) (timeDerivWeightedSup_nonneg f γ T))
    (fun _ _ hs hst ht ↦ norm_sub_le_derivWeightedSup h hs hst ht)

/-- Banach-space embedding $C^{1,\vartheta}_\gamma([0, \infty); E) \hookrightarrow
C^{0,1-\gamma}_{\mathrm{loc}}([0, \infty); E)$. -/
theorem IsTimeC1HolderOn.isTimeHolderOn {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) : IsTimeHolderOn (1 - γ) f :=
  ⟨sub_pos.2 h.gamma_lt_one, sub_le_self 1 h.gamma_nonneg, fun T _ ↦
    ⟨h.continuousOn.mono Set.Icc_subset_Ici_self, (1 - γ)⁻¹ * timeDerivWeightedSup f γ T,
      mul_nonneg (inv_nonneg.2 (sub_pos.2 h.gamma_lt_one).le)
        (timeDerivWeightedSup_nonneg f γ T),
      fun _ _ hs hst ht ↦ norm_sub_le_derivWeightedSup h hs hst ht⟩⟩

/-- Horizon-parameterized $C^{0,1-\gamma}$ norm estimate by `timeC1GammaNorm`. -/
theorem IsTimeC1HolderOn.timeHolderNorm_le_timeC1GammaNorm {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) (T : ℝ) :
    timeHolderNorm f (1 - γ) T ≤ (1 + (1 - γ)⁻¹) * timeC1GammaNorm f γ T := by
  have hsem := h.timeHolderSeminorm_le T
  have hsup0 := timeSupNorm_nonneg f T
  have hp_nonneg : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 h.gamma_lt_one.le)
  have hd_nonneg := timeDerivWeightedSup_nonneg f γ T
  rw [timeHolderNorm_def, timeC1GammaNorm_def]; nlinarith

/-- Horizon-parameterized $C^{0,1-\gamma}$ norm estimate by `timeC1HolderNorm`. -/
theorem IsTimeC1HolderOn.timeHolderNorm_le_timeC1HolderNorm {ϑ γ : ℝ} {f : ℝ → E}
    (h : IsTimeC1HolderOn ϑ γ f) (T : ℝ) :
    timeHolderNorm f (1 - γ) T ≤ (1 + (1 - γ)⁻¹) * timeC1HolderNorm f ϑ γ T :=
  (h.timeHolderNorm_le_timeC1GammaNorm T).trans
    (mul_le_mul_of_nonneg_left (timeC1GammaNorm_le_timeC1HolderNorm f ϑ γ T)
      (add_nonneg zero_le_one (inv_nonneg.2 (sub_nonneg.2 h.gamma_lt_one.le))))

end TimeBanach

/-! ### 3. Time-Dependent Rigid Motion Regularity Specialization -/

section RigidMotionSpaces

private noncomputable def rigidFstCLM :=
  WithLp.fstL 1 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))

private noncomputable def rigidSndCLM :=
  WithLp.sndL 1 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))

private noncomputable def rigidPairCLM :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ
    (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap

private noncomputable def rigidInlCLM :=
  rigidPairCLM.comp (ContinuousLinearMap.inl ℝ _ _)

private noncomputable def rigidInrCLM :=
  rigidPairCLM.comp (ContinuousLinearMap.inr ℝ _ _)

private lemma rigidInl_add_rigidInr (a b : EuclideanSpace ℝ (Fin 3)) :
    rigidInlCLM a + rigidInrCLM b = WithLp.toLp 1 (a, b) := by
  apply WithLp.ofLp_injective 1
  simp [rigidInlCLM, rigidInrCLM, rigidPairCLM]

private lemma norm_toLp_pair (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 1 (a, b)‖ = ‖a‖ + ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]

private lemma norm_toLp_pair_sub (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 1 (a₁, b₁) - WithLp.toLp 1 (a₂, b₂)‖ = ‖a₁ - a₂‖ + ‖b₁ - b₂‖ :=
  norm_toLp_pair (a₁ - a₂) (b₁ - b₂)

private lemma continuousOn_toLp_pair_iff {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} :
    ContinuousOn (fun t ↦ WithLp.toLp 1 (η t, ω t)) s ↔
      ContinuousOn η s ∧ ContinuousOn ω s :=
  ⟨fun h ↦ ⟨rigidFstCLM.continuous.comp_continuousOn h,
      rigidSndCLM.continuous.comp_continuousOn h⟩,
    fun ⟨hη, hω⟩ ↦ rigidPairCLM.continuous.comp_continuousOn (hη.prodMk hω)⟩

private lemma differentiableAt_toLp_pair_iff {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    DifferentiableAt ℝ (fun s ↦ WithLp.toLp 1 (η s, ω s)) t ↔
      DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t := by
  refine ⟨fun h ↦ ⟨rigidFstCLM.differentiableAt.comp t h, rigidSndCLM.differentiableAt.comp t h⟩,
    fun ⟨hη, hω⟩ ↦ ?_⟩
  have hfun : (fun s ↦ WithLp.toLp 1 (η s, ω s)) = fun s ↦ rigidInlCLM (η s) + rigidInrCLM (ω s) :=
    funext fun s ↦ (rigidInl_add_rigidInr (η s) (ω s)).symm
  rw [hfun]
  exact (rigidInlCLM.differentiableAt.comp t hη).add (rigidInrCLM.differentiableAt.comp t hω)

private lemma deriv_toLp_pair {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hη : DifferentiableAt ℝ η t) (hω : DifferentiableAt ℝ ω t) :
    deriv (fun s ↦ WithLp.toLp 1 (η s, ω s)) t =
      WithLp.toLp 1 (deriv η t, deriv ω t) := by
  have hfun : (fun s ↦ WithLp.toLp 1 (η s, ω s)) = fun s ↦ rigidInlCLM (η s) + rigidInrCLM (ω s) :=
    funext fun s ↦ (rigidInl_add_rigidInr (η s) (ω s)).symm
  have hd : HasDerivAt (fun s ↦ rigidInlCLM (η s) + rigidInrCLM (ω s))
      (rigidInlCLM (deriv η t) + rigidInrCLM (deriv ω t)) t :=
    (rigidInlCLM.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt).add
      (rigidInrCLM.hasFDerivAt.comp_hasDerivAt t hω.hasDerivAt)
  rw [hfun, hd.deriv, rigidInl_add_rigidInr]

private lemma norm_deriv_toLp_pair {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hη : DifferentiableAt ℝ η t) (hω : DifferentiableAt ℝ ω t) :
    ‖deriv (fun s ↦ WithLp.toLp 1 (η s, ω s)) t‖ = ‖deriv η t‖ + ‖deriv ω t‖ := by
  rw [deriv_toLp_pair hη hω, norm_toLp_pair]

private lemma norm_deriv_sub_toLp_pair {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {t τ : ℝ}
    (ht : DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t)
    (hτ : DifferentiableAt ℝ η τ ∧ DifferentiableAt ℝ ω τ) :
    ‖deriv (fun s ↦ WithLp.toLp 1 (η s, ω s)) t -
        deriv (fun s ↦ WithLp.toLp 1 (η s, ω s)) τ‖ =
      ‖deriv η t - deriv η τ‖ + ‖deriv ω t - deriv ω τ‖ := by
  rw [deriv_toLp_pair ht.1 ht.2, deriv_toLp_pair hτ.1 hτ.2, norm_toLp_pair_sub]

private lemma continuousOn_deriv_toLp_pair_iff {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hdiff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t) :
    ContinuousOn (deriv (fun s ↦ WithLp.toLp 1 (η s, ω s))) (Set.Ioi 0) ↔
      ContinuousOn (deriv η) (Set.Ioi 0) ∧ ContinuousOn (deriv ω) (Set.Ioi 0) :=
  ⟨fun hc ↦ ⟨(rigidFstCLM.continuous.comp_continuousOn hc).congr fun t ht ↦
        (congrArg rigidFstCLM (deriv_toLp_pair (hdiff t ht).1 (hdiff t ht).2)).symm,
      (rigidSndCLM.continuous.comp_continuousOn hc).congr fun t ht ↦
        (congrArg rigidSndCLM (deriv_toLp_pair (hdiff t ht).1 (hdiff t ht).2)).symm⟩,
    fun ⟨hcη, hcω⟩ ↦ (rigidPairCLM.continuous.comp_continuousOn (hcη.prodMk hcω)).congr fun t ht ↦
      deriv_toLp_pair (hdiff t ht).1 (hdiff t ht).2⟩

/-- Supremum norm $\sup_{t \in [0, T]} (\|\eta(t)\| + \|\omega(t)\|)$ of a rigid motion on
$[0, T]$. -/
noncomputable def rigidMotionSupNorm (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  timeSupNorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) T

/-- Specialization unfolding formula for `rigidMotionSupNorm`. -/
theorem rigidMotionSupNorm_def (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    rigidMotionSupNorm η ω T = timeSupNorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) T := by
  unfold rigidMotionSupNorm; rfl

/-- Explicit `sSup` formula for `rigidMotionSupNorm`. -/
theorem rigidMotionSupNorm_eq_sSup (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    rigidMotionSupNorm η ω T =
      sSup {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖η t‖ + ‖ω t‖} := by
  rw [rigidMotionSupNorm_def, timeSupNorm_def]
  congr 1; ext r; simp [norm_toLp_pair]

/-- Hölder seminorm $\sup_{0 \le s < t \le T} \frac{\|\eta(t) - \eta(s)\| + \|\omega(t) -
\omega(s)\|}{(t - s)^\theta}$ of a rigid motion on $[0, T]$. -/
noncomputable def rigidMotionHolderSeminorm (η ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (θ T : ℝ) : ℝ :=
  timeHolderSeminorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) θ T

/-- Specialization unfolding formula for `rigidMotionHolderSeminorm`. -/
theorem rigidMotionHolderSeminorm_def (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (θ T : ℝ) :
    rigidMotionHolderSeminorm η ω θ T =
      timeHolderSeminorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) θ T := by
  unfold rigidMotionHolderSeminorm; rfl

/-- Explicit `sSup` formula for `rigidMotionHolderSeminorm`. -/
theorem rigidMotionHolderSeminorm_eq_sSup (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (θ T : ℝ) :
    rigidMotionHolderSeminorm η ω θ T =
      sSup {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T,
        s < t ∧ r = (‖η t - η s‖ + ‖ω t - ω s‖) / (t - s) ^ θ} := by
  rw [rigidMotionHolderSeminorm_def, timeHolderSeminorm_def]
  congr 1; ext r
  refine exists_congr fun s ↦ and_congr_right fun _ ↦
    exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [norm_toLp_pair_sub]

/-- Local $\theta$-Hölder regularity class $C^{0,\theta}_{\mathrm{loc}}([0, \infty))$ for rigid
motions $(\eta, \omega)$ with $0 < \theta \le 1$. -/
def IsRigidMotionHolderOn (θ : ℝ) (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsTimeHolderOn θ (fun t ↦ WithLp.toLp 1 (η t, ω t))

/-- Componentwise characterization of `IsRigidMotionHolderOn`. -/
theorem isRigidMotionHolderOn_iff (θ : ℝ) (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRigidMotionHolderOn θ η ω ↔
      0 < θ ∧ θ ≤ 1 ∧ ∀ T : ℝ, 0 < T →
        ContinuousOn η (Set.Icc 0 T) ∧ ContinuousOn ω (Set.Icc 0 T) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
            ‖η t - η s‖ + ‖ω t - ω s‖ ≤ C * (t - s) ^ θ := by
  rw [IsRigidMotionHolderOn, isTimeHolderOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun T _ ↦ ?_
  rw [continuousOn_toLp_pair_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun C ↦ and_congr_right fun _ ↦ forall₅_congr fun s t _ _ _ ↦ ?_
  rw [norm_toLp_pair_sub]

/-- Global bounded $\theta$-Hölder regularity class $C^{0,\theta}([0, \infty)) \cap
L^\infty(0, \infty)$ for rigid motions. -/
def IsRigidMotionBoundedHolder (θ : ℝ) (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsTimeBoundedHolder θ (fun t ↦ WithLp.toLp 1 (η t, ω t))

/-- Componentwise characterization of `IsRigidMotionBoundedHolder`. -/
theorem isRigidMotionBoundedHolder_iff (θ : ℝ) (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRigidMotionBoundedHolder θ η ω ↔
      0 < θ ∧ θ ≤ 1 ∧ ContinuousOn η (Set.Ici 0) ∧ ContinuousOn ω (Set.Ici 0) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖η t‖ + ‖ω t‖ ≤ M) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s < t →
          ‖η t - η s‖ + ‖ω t - ω s‖ ≤ C * (t - s) ^ θ) := by
  rw [IsRigidMotionBoundedHolder, isTimeBoundedHolder_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [continuousOn_toLp_pair_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine exists_congr fun M ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
    rw [norm_toLp_pair]
  · refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall₄_congr fun s t _ _ ↦ ?_
    rw [norm_toLp_pair_sub]

/-- Singular weighted $C^{1,\vartheta}_\gamma$ regularity class for rigid motions on
$[0, \infty)$ with $0 < \vartheta \le 1$ and $0 \le \gamma < 1$. -/
def IsRigidMotionC1HolderOn (ϑ γ : ℝ) (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsTimeC1HolderOn ϑ γ (fun t ↦ WithLp.toLp 1 (η t, ω t))

/-- Componentwise characterization of `IsRigidMotionC1HolderOn`. -/
theorem isRigidMotionC1HolderOn_iff (ϑ γ : ℝ) (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRigidMotionC1HolderOn ϑ γ η ω ↔
      0 < ϑ ∧ ϑ ≤ 1 ∧ 0 ≤ γ ∧ γ < 1 ∧
        ContinuousOn η (Set.Ici 0) ∧ ContinuousOn ω (Set.Ici 0) ∧
        (∀ t : ℝ, 0 < t → DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t) ∧
        ContinuousOn (deriv η) (Set.Ioi 0) ∧ ContinuousOn (deriv ω) (Set.Ioi 0) ∧
        (∀ T : ℝ, 0 < T → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, 0 < t → t ≤ T →
          t ^ γ * (‖deriv η t‖ + ‖deriv ω t‖) ≤ C₁) ∧
        (∀ T : ℝ, 0 < T → ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ τ t : ℝ, 0 < t → t ≤ T →
          t / 2 < τ → τ < t →
          ‖deriv η t - deriv η τ‖ + ‖deriv ω t - deriv ω τ‖ ≤
            C₂ * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ))) := by
  rw [IsRigidMotionC1HolderOn, isTimeC1HolderOn_iff]
  constructor
  · rintro ⟨hϑ0, hϑ1, hγ0, hγ1, hcont, hdiff, hcd, hb1, hb2⟩
    have hdiff' : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t :=
      fun t ht ↦ differentiableAt_toLp_pair_iff.1 (hdiff t ht)
    obtain ⟨hcη, hcω⟩ := continuousOn_toLp_pair_iff.1 hcont
    obtain ⟨hcdη, hcdω⟩ := (continuousOn_deriv_toLp_pair_iff hdiff').1 hcd
    refine ⟨hϑ0, hϑ1, hγ0, hγ1, hcη, hcω, hdiff', hcdη, hcdω,
      fun T hT ↦ let ⟨C₁, hC₁0, hC₁⟩ := hb1 T hT; ⟨C₁, hC₁0, fun t ht0 htT ↦ by
        rw [← norm_deriv_toLp_pair (hdiff' t ht0).1 (hdiff' t ht0).2]; exact hC₁ t ht0 htT⟩,
      fun T hT ↦ let ⟨C₂, hC₂0, hC₂⟩ := hb2 T hT; ⟨C₂, hC₂0, fun τ t ht0 htT hτ1 hτ2 ↦ by
        rw [← norm_deriv_sub_toLp_pair (hdiff' t ht0) (hdiff' τ (by linarith))]
        exact hC₂ τ t ht0 htT hτ1 hτ2⟩⟩
  · rintro ⟨hϑ0, hϑ1, hγ0, hγ1, hcη, hcω, hdiff, hcdη, hcdω, hb1, hb2⟩
    refine ⟨hϑ0, hϑ1, hγ0, hγ1, continuousOn_toLp_pair_iff.2 ⟨hcη, hcω⟩,
      fun t ht ↦ differentiableAt_toLp_pair_iff.2 (hdiff t ht),
      (continuousOn_deriv_toLp_pair_iff hdiff).2 ⟨hcdη, hcdω⟩,
      fun T hT ↦ let ⟨C₁, hC₁0, hC₁⟩ := hb1 T hT; ⟨C₁, hC₁0, fun t ht0 htT ↦ by
        rw [norm_deriv_toLp_pair (hdiff t ht0).1 (hdiff t ht0).2]; exact hC₁ t ht0 htT⟩,
      fun T hT ↦ let ⟨C₂, hC₂0, hC₂⟩ := hb2 T hT; ⟨C₂, hC₂0, fun τ t ht0 htT hτ1 hτ2 ↦ by
        rw [norm_deriv_sub_toLp_pair (hdiff t ht0) (hdiff τ (by linarith))]
        exact hC₂ τ t ht0 htT hτ1 hτ2⟩⟩

/-- Time-weighted derivative supremum $\sup_{t \in (0, T]} t^\gamma (\|\eta'(t)\| +
\|\omega'(t)\|)$. -/
noncomputable def rigidMotionDerivWeightedSup (η ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (γ T : ℝ) : ℝ :=
  timeDerivWeightedSup (fun t ↦ WithLp.toLp 1 (η t, ω t)) γ T

/-- Specialization unfolding formula for `rigidMotionDerivWeightedSup`. -/
theorem rigidMotionDerivWeightedSup_def (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (γ T : ℝ) :
    rigidMotionDerivWeightedSup η ω γ T =
      timeDerivWeightedSup (fun t ↦ WithLp.toLp 1 (η t, ω t)) γ T := by
  unfold rigidMotionDerivWeightedSup; rfl

/-- Explicit `sSup` formula for `rigidMotionDerivWeightedSup` when both components are
differentiable on $(0, T]$. -/
theorem rigidMotionDerivWeightedSup_eq_sSup {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {γ T : ℝ}
    (hdiff : ∀ t ∈ Set.Ioc (0 : ℝ) T, DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t) :
    rigidMotionDerivWeightedSup η ω γ T =
      sSup {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, r = t ^ γ * (‖deriv η t‖ + ‖deriv ω t‖)} := by
  rw [rigidMotionDerivWeightedSup_def, timeDerivWeightedSup_def]
  congr 1; ext r
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [norm_deriv_toLp_pair (hdiff t ht).1 (hdiff t ht).2]

/-- Time-weighted derivative Hölder seminorm
$\sup_{0 < t \le T,\, t/2 < \tau < t} \tau^{\gamma + \vartheta} \frac{\|\eta'(t) - \eta'(\tau)\|
+ \|\omega'(t) - \omega'(\tau)\|}{(t - \tau)^\vartheta}$. -/
noncomputable def rigidMotionDerivHolderSeminorm (η ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (ϑ γ T : ℝ) : ℝ :=
  timeDerivHolderSeminorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) ϑ γ T

/-- Specialization unfolding formula for `rigidMotionDerivHolderSeminorm`. -/
theorem rigidMotionDerivHolderSeminorm_def (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (ϑ γ T : ℝ) :
    rigidMotionDerivHolderSeminorm η ω ϑ γ T =
      timeDerivHolderSeminorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) ϑ γ T := by
  unfold rigidMotionDerivHolderSeminorm; rfl

/-- Explicit `sSup` formula for `rigidMotionDerivHolderSeminorm` when both components are
differentiable on $(0, T]$. -/
theorem rigidMotionDerivHolderSeminorm_eq_sSup {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ϑ γ T : ℝ}
    (hdiff : ∀ t ∈ Set.Ioc (0 : ℝ) T, DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ ω t) :
    rigidMotionDerivHolderSeminorm η ω ϑ γ T =
      sSup {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ τ : ℝ, t / 2 < τ ∧ τ < t ∧
        r = τ ^ (γ + ϑ) * (‖deriv η t - deriv η τ‖ + ‖deriv ω t - deriv ω τ‖) /
          (t - τ) ^ ϑ} := by
  rw [rigidMotionDerivHolderSeminorm_def, timeDerivHolderSeminorm_def]
  congr 1; ext r
  refine exists_congr fun t ↦ and_congr_right fun ht ↦
    exists_congr fun τ ↦ and_congr_right fun _ ↦ and_congr_right fun hτ2 ↦ ?_
  have hτ : τ ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], hτ2.le.trans ht.2⟩
  rw [norm_deriv_sub_toLp_pair (hdiff t ht) (hdiff τ hτ)]

/-- Horizon-parameterized $C^{1,\vartheta}_\gamma([0, T])$ norm for time-dependent rigid motions. -/
noncomputable def rigidMotionC1HolderNorm (η ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (ϑ γ T : ℝ) : ℝ :=
  timeC1HolderNorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) ϑ γ T

/-- Specialization unfolding formula for `rigidMotionC1HolderNorm`. -/
theorem rigidMotionC1HolderNorm_def (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (ϑ γ T : ℝ) :
    rigidMotionC1HolderNorm η ω ϑ γ T =
      timeC1HolderNorm (fun t ↦ WithLp.toLp 1 (η t, ω t)) ϑ γ T := by
  unfold rigidMotionC1HolderNorm; rfl

/-- Nonnegativity of `rigidMotionSupNorm`. -/
theorem rigidMotionSupNorm_nonneg (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    0 ≤ rigidMotionSupNorm η ω T := timeSupNorm_nonneg _ T

/-- Pointwise domination
$\|\eta(t)\| + \|\omega(t)\| \le \mathrm{rigidMotionSupNorm}\,\eta\,\omega\,T$
for continuous rigid motions on $[0, T]$. -/
theorem norm_add_norm_le_rigidMotionSupNorm {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} {T t : ℝ}
    (hη : ContinuousOn η (Set.Icc 0 T)) (hω : ContinuousOn ω (Set.Icc 0 T))
    (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖η t‖ + ‖ω t‖ ≤ rigidMotionSupNorm η ω T := by
  rw [← norm_toLp_pair, rigidMotionSupNorm_def]
  exact norm_le_timeSupNorm (continuousOn_toLp_pair_iff.2 ⟨hη, hω⟩) ht

/-- Nonnegativity of `rigidMotionHolderSeminorm`. -/
theorem rigidMotionHolderSeminorm_nonneg (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (θ T : ℝ) :
    0 ≤ rigidMotionHolderSeminorm η ω θ T := timeHolderSeminorm_nonneg _ θ T

/-- Positivity of the Hölder exponent $\theta > 0$ from `IsRigidMotionHolderOn`. -/
theorem IsRigidMotionHolderOn.theta_pos {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) : 0 < θ := IsTimeHolderOn.theta_pos h

/-- Upper bound $\theta \le 1$ on the Hölder exponent from `IsRigidMotionHolderOn`. -/
theorem IsRigidMotionHolderOn.theta_le_one {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) : θ ≤ 1 := IsTimeHolderOn.theta_le_one h

/-- Continuity of the translational velocity $\eta$ on $[0, T]$ for any $T > 0$. -/
theorem IsRigidMotionHolderOn.continuousOn_left {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) {T : ℝ} (hT : 0 < T) :
    ContinuousOn η (Set.Icc 0 T) :=
  (continuousOn_toLp_pair_iff.1 (IsTimeHolderOn.continuousOn h hT)).1

/-- Continuity of the angular velocity $\omega$ on $[0, T]$ for any $T > 0$. -/
theorem IsRigidMotionHolderOn.continuousOn_right {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) {T : ℝ} (hT : 0 < T) :
    ContinuousOn ω (Set.Icc 0 T) :=
  (continuousOn_toLp_pair_iff.1 (IsTimeHolderOn.continuousOn h hT)).2

/-- Boundedness above of the supremum-norm defining set for a local Hölder rigid motion. -/
theorem IsRigidMotionHolderOn.bddAbove_supSet {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) (T : ℝ) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖η t‖ + ‖ω t‖} := by
  convert IsTimeHolderOn.bddAbove_supSet h T using 2 with r; simp [norm_toLp_pair]

/-- Boundedness above of the Hölder difference-quotient set for a local Hölder rigid motion. -/
theorem IsRigidMotionHolderOn.bddAbove_holderSet {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) (T : ℝ) :
    BddAbove {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) T, ∃ t ∈ Set.Icc (0 : ℝ) T,
      s < t ∧ r = (‖η t - η s‖ + ‖ω t - ω s‖) / (t - s) ^ θ} := by
  convert IsTimeHolderOn.bddAbove_holderSet h T using 2
  ext r
  refine exists_congr fun s ↦ and_congr_right fun _ ↦
    exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [norm_toLp_pair_sub]

/-- Supremum-norm bound
$\|\eta(t)\| + \|\omega(t)\| \le \mathrm{rigidMotionSupNorm}\,\eta\,\omega\,T$
for a local Hölder rigid motion. -/
theorem IsRigidMotionHolderOn.norm_add_norm_le {θ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionHolderOn θ η ω) {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖η t‖ + ‖ω t‖ ≤ rigidMotionSupNorm η ω T := by
  rw [← norm_toLp_pair, rigidMotionSupNorm_def]; exact IsTimeHolderOn.norm_le h ht

/-- Quantitative Hölder increment bound $\|\eta(t) - \eta(s)\| + \|\omega(t) - \omega(s)\| \le
\mathrm{rigidMotionHolderSeminorm}\,\eta\,\omega\,\theta\,T \cdot (t - s)^\theta$. -/
theorem IsRigidMotionHolderOn.norm_sub_add_norm_sub_le {θ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionHolderOn θ η ω)
    {T s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖η t - η s‖ + ‖ω t - ω s‖ ≤ rigidMotionHolderSeminorm η ω θ T * (t - s) ^ θ := by
  rw [← norm_toLp_pair_sub, rigidMotionHolderSeminorm_def]
  exact IsTimeHolderOn.norm_sub_le h hs hst ht

/-- Global bounded Hölder regularity implies local Hölder regularity on every $[0, T]$. -/
theorem IsRigidMotionBoundedHolder.isRigidMotionHolderOn {θ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionBoundedHolder θ η ω) :
    IsRigidMotionHolderOn θ η ω := IsTimeBoundedHolder.isTimeHolderOn h

/-- Uniform supremum bound across all horizons $T$ for `IsRigidMotionBoundedHolder`. -/
theorem IsRigidMotionBoundedHolder.exists_supNorm_le {θ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionBoundedHolder θ η ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, rigidMotionSupNorm η ω T ≤ M :=
  IsTimeBoundedHolder.exists_timeSupNorm_le h

/-- Uniform Hölder seminorm bound across all horizons $T$ for `IsRigidMotionBoundedHolder`. -/
theorem IsRigidMotionBoundedHolder.exists_holderSeminorm_le {θ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionBoundedHolder θ η ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, rigidMotionHolderSeminorm η ω θ T ≤ C :=
  IsTimeBoundedHolder.exists_timeHolderSeminorm_le h

/-- Positivity $\vartheta > 0$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.vartheta_pos {ϑ γ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionC1HolderOn ϑ γ η ω) : 0 < ϑ := IsTimeC1HolderOn.vartheta_pos h

/-- Upper bound $\vartheta \le 1$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.vartheta_le_one {ϑ γ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionC1HolderOn ϑ γ η ω) : ϑ ≤ 1 := IsTimeC1HolderOn.vartheta_le_one h

/-- Nonnegativity $\gamma \ge 0$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.gamma_nonneg {ϑ γ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionC1HolderOn ϑ γ η ω) : 0 ≤ γ := IsTimeC1HolderOn.gamma_nonneg h

/-- Strict upper bound $\gamma < 1$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.gamma_lt_one {ϑ γ : ℝ} {η ω : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRigidMotionC1HolderOn ϑ γ η ω) : γ < 1 := IsTimeC1HolderOn.gamma_lt_one h

/-- Continuity of $\eta$ on $[0, \infty)$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.continuousOn_left {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) :
    ContinuousOn η (Set.Ici 0) :=
  (continuousOn_toLp_pair_iff.1 (IsTimeC1HolderOn.continuousOn h)).1

/-- Continuity of $\omega$ on $[0, \infty)$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.continuousOn_right {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) :
    ContinuousOn ω (Set.Ici 0) :=
  (continuousOn_toLp_pair_iff.1 (IsTimeC1HolderOn.continuousOn h)).2

/-- Pointwise differentiability of $\eta$ on $(0, \infty)$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.differentiableAt_left {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ η t :=
  (differentiableAt_toLp_pair_iff.1 (IsTimeC1HolderOn.differentiableAt h ht)).1

/-- Pointwise differentiability of $\omega$ on $(0, \infty)$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.differentiableAt_right {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ ω t :=
  (differentiableAt_toLp_pair_iff.1 (IsTimeC1HolderOn.differentiableAt h ht)).2

/-- Continuity of $\eta'$ on $(0, \infty)$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.continuousOn_deriv_left {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) :
    ContinuousOn (deriv η) (Set.Ioi 0) :=
  ((continuousOn_deriv_toLp_pair_iff
    (fun _ ht ↦ ⟨h.differentiableAt_left ht, h.differentiableAt_right ht⟩)).1
      (IsTimeC1HolderOn.continuousOn_deriv h)).1

/-- Continuity of $\omega'$ on $(0, \infty)$ from `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.continuousOn_deriv_right {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) :
    ContinuousOn (deriv ω) (Set.Ioi 0) :=
  ((continuousOn_deriv_toLp_pair_iff
    (fun _ ht ↦ ⟨h.differentiableAt_left ht, h.differentiableAt_right ht⟩)).1
      (IsTimeC1HolderOn.continuousOn_deriv h)).2

/-- Nonnegativity of `rigidMotionDerivWeightedSup`. -/
theorem rigidMotionDerivWeightedSup_nonneg (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (γ T : ℝ) :
    0 ≤ rigidMotionDerivWeightedSup η ω γ T := timeDerivWeightedSup_nonneg _ γ T

/-- Boundedness above of the weighted derivative set for `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.bddAbove_derivWeightedSupSet {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) (T : ℝ) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, r = t ^ γ * (‖deriv η t‖ + ‖deriv ω t‖)} := by
  convert IsTimeC1HolderOn.bddAbove_derivWeightedSupSet h T using 2
  ext r
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [norm_deriv_toLp_pair (h.differentiableAt_left ht.1) (h.differentiableAt_right ht.1)]

/-- Pointwise weighted derivative bound $t^\gamma (\|\eta'(t)\| + \|\omega'(t)\|) \le
\mathrm{rigidMotionDerivWeightedSup}\,\eta\,\omega\,\gamma\,T$. -/
theorem IsRigidMotionC1HolderOn.rpow_mul_norm_deriv_le {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω)
    {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    t ^ γ * (‖deriv η t‖ + ‖deriv ω t‖) ≤ rigidMotionDerivWeightedSup η ω γ T := by
  rw [← norm_deriv_toLp_pair (h.differentiableAt_left ht0) (h.differentiableAt_right ht0),
    rigidMotionDerivWeightedSup_def]
  exact IsTimeC1HolderOn.rpow_mul_norm_deriv_le h ht0 htT

/-- Nonnegativity of `rigidMotionDerivHolderSeminorm`. -/
theorem rigidMotionDerivHolderSeminorm_nonneg (η ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (ϑ γ T : ℝ) : 0 ≤ rigidMotionDerivHolderSeminorm η ω ϑ γ T :=
  timeDerivHolderSeminorm_nonneg _ ϑ γ T

/-- Boundedness above of the weighted derivative Hölder set for `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.bddAbove_derivHolderSet {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) (T : ℝ) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ τ : ℝ, t / 2 < τ ∧ τ < t ∧
      r = τ ^ (γ + ϑ) * (‖deriv η t - deriv η τ‖ + ‖deriv ω t - deriv ω τ‖) /
        (t - τ) ^ ϑ} := by
  convert IsTimeC1HolderOn.bddAbove_derivHolderSet h T using 2
  ext r
  refine exists_congr fun t ↦ and_congr_right fun ht ↦
    exists_congr fun τ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hτ0 : 0 < τ := by linarith [ht.1]
  rw [norm_deriv_sub_toLp_pair
    ⟨h.differentiableAt_left ht.1, h.differentiableAt_right ht.1⟩
    ⟨h.differentiableAt_left hτ0, h.differentiableAt_right hτ0⟩]

/-- Pointwise weighted derivative Hölder bound for `IsRigidMotionC1HolderOn`. -/
theorem IsRigidMotionC1HolderOn.rpow_mul_norm_deriv_sub_le {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω)
    {T τ t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ1 : t / 2 < τ) (hτ2 : τ < t) :
    ‖deriv η t - deriv η τ‖ + ‖deriv ω t - deriv ω τ‖ ≤
      rigidMotionDerivHolderSeminorm η ω ϑ γ T * (t - τ) ^ ϑ * τ ^ (-(γ + ϑ)) := by
  have hτ0 : 0 < τ := by linarith
  rw [← norm_deriv_sub_toLp_pair
      ⟨h.differentiableAt_left ht0, h.differentiableAt_right ht0⟩
      ⟨h.differentiableAt_left hτ0, h.differentiableAt_right hτ0⟩,
    rigidMotionDerivHolderSeminorm_def]
  exact IsTimeC1HolderOn.rpow_mul_norm_deriv_sub_le h ht0 htT hτ1 hτ2

/-- Nonnegativity of `rigidMotionC1HolderNorm`. -/
theorem rigidMotionC1HolderNorm_nonneg (η ω : ℝ → EuclideanSpace ℝ (Fin 3)) (ϑ γ T : ℝ) :
    0 ≤ rigidMotionC1HolderNorm η ω ϑ γ T := timeC1HolderNorm_nonneg _ ϑ γ T

/-- Quantitative Hölder seminorm bound $[\eta, \omega]_{C^{0,1-\gamma}(0,T)} \le
\frac{1}{1-\gamma} \sup_{t \in (0, T]} t^\gamma (\|\eta'(t)\| + \|\omega'(t)\|)$. -/
theorem IsRigidMotionC1HolderOn.rigidMotionHolderSeminorm_le {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) (T : ℝ) :
    rigidMotionHolderSeminorm η ω (1 - γ) T ≤
      (1 - γ)⁻¹ * rigidMotionDerivWeightedSup η ω γ T :=
  IsTimeC1HolderOn.timeHolderSeminorm_le h T

/-- Continuous embedding $C^{1,\vartheta}_\gamma([0, \infty)) \hookrightarrow
C^{0,1-\gamma}_{\mathrm{loc}}([0, \infty))$ for time-dependent rigid motions. -/
theorem IsRigidMotionC1HolderOn.isRigidMotionHolderOn {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) :
    IsRigidMotionHolderOn (1 - γ) η ω := IsTimeC1HolderOn.isTimeHolderOn h

/-- Horizon-parameterized $C^{0,1-\gamma}$ norm estimate by supremum norm and weighted
derivative supremum. -/
theorem IsRigidMotionC1HolderOn.supNorm_add_holderSeminorm_le {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) (T : ℝ) :
    rigidMotionSupNorm η ω T + rigidMotionHolderSeminorm η ω (1 - γ) T ≤
      (1 + (1 - γ)⁻¹) * (rigidMotionSupNorm η ω T + rigidMotionDerivWeightedSup η ω γ T) :=
  IsTimeC1HolderOn.timeHolderNorm_le_timeC1GammaNorm h T

/-- Horizon-parameterized $C^{0,1-\gamma}$ norm estimate by `rigidMotionC1HolderNorm`. -/
theorem IsRigidMotionC1HolderOn.supNorm_add_holderSeminorm_le_c1HolderNorm {ϑ γ : ℝ}
    {η ω : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRigidMotionC1HolderOn ϑ γ η ω) (T : ℝ) :
    rigidMotionSupNorm η ω T + rigidMotionHolderSeminorm η ω (1 - γ) T ≤
      (1 + (1 - γ)⁻¹) * rigidMotionC1HolderNorm η ω ϑ γ T :=
  IsTimeC1HolderOn.timeHolderNorm_le_timeC1HolderNorm h T

end RigidMotionSpaces

/-! ### 4. Positive and Negative Regularity Witnesses -/

section RegularityWitnesses

/-- Positive witness: the linear trajectory $t \mapsto t v$ in any real normed space lies in
$C^{1,1}_0([0, \infty); E)$. -/
theorem isTimeC1HolderOn_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    IsTimeC1HolderOn 1 0 (fun t : ℝ ↦ t • v) := by
  have hd : deriv (fun t : ℝ ↦ t • v) = fun _ : ℝ ↦ v := by
    funext t; simpa using (hasDerivAt_id t |>.smul_const v).deriv
  refine ⟨zero_lt_one, le_rfl, le_rfl, zero_lt_one,
    (continuous_id.smul continuous_const).continuousOn,
    fun _ _ ↦ differentiableAt_id.smul_const v, ?_, ?_, ?_⟩
  · rw [hd]; exact continuousOn_const
  · intro T _; refine ⟨‖v‖, norm_nonneg _, fun t _ _ ↦ ?_⟩; rw [hd, Real.rpow_zero, one_mul]
  · intro T _; refine ⟨0, le_rfl, fun τ t _ _ _ _ ↦ ?_⟩; rw [hd]; simp

/-- Negative witness: a jump discontinuity at $t = 1$ with nonzero vector $v$ fails
`IsTimeHolderOn θ` for every exponent $\theta$. -/
theorem not_isTimeHolderOn_step {E : Type*} [NormedAddCommGroup E] {v : E} (hv : v ≠ 0)
    {θ : ℝ} : ¬ IsTimeHolderOn θ (fun t : ℝ ↦ if t < 1 then (0 : E) else v) := by
  rintro ⟨hθ0, _, hT⟩
  obtain ⟨_, C, hC0, hC⟩ := hT 2 (by norm_num)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hden_pos : 0 < C / ‖v‖ + 2 := add_pos_of_nonneg_of_pos (div_nonneg hC0 hv_pos.le) two_pos
  set base : ℝ := 1 / (C / ‖v‖ + 2)
  have hbase_pos : 0 < base := div_pos zero_lt_one hden_pos
  have hbase_lt : base < 1 := (div_lt_one hden_pos).2 (by linarith [div_nonneg hC0 hv_pos.le])
  set δ : ℝ := base ^ θ⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hbase_pos _
  have hδ_lt : δ < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt (inv_pos.2 hθ0)
  have h2 := hC (1 - δ) 1 (by linarith) (by linarith) (by norm_num)
  simp only [lt_self_iff_false, ↓reduceIte, sub_lt_self 1 hδ_pos, sub_zero,
    sub_sub_cancel] at h2
  have hδ_rpow : δ ^ θ = base := by
    rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hθ0.ne', Real.rpow_one]
  rw [hδ_rpow] at h2
  have hlt : C * base < ‖v‖ := by
    rw [mul_one_div, div_lt_iff₀ hden_pos]
    have : ‖v‖ * (C / ‖v‖ + 2) = C + 2 * ‖v‖ := by field_simp [hv_pos.ne']
    linarith
  linarith

/-- Negative witness: exponent $\theta = 2 > 1$ is excluded from `IsTimeHolderOn`. -/
theorem not_isTimeHolderOn_theta_two {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) :
    ¬ IsTimeHolderOn 2 f := fun h ↦ by linarith [h.theta_le_one]

/-- Positive witness: the affine rigid motion $t \mapsto (t e_0, t e_1)$ belongs to
$C^{1,1}_0([0, \infty))$ with nonzero velocities. -/
theorem isRigidMotionC1HolderOn_linear :
    IsRigidMotionC1HolderOn 1 0
      (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ)))
      (fun t : ℝ ↦ t • (EuclideanSpace.single 1 (1 : ℝ))) := by
  let v : WithLp 1 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    WithLp.toLp 1 (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)
  exact isTimeC1HolderOn_linear v

/-- Negative witness: a jump discontinuity at $t = 1$ fails `IsRigidMotionHolderOn θ` for every
exponent $\theta$. -/
theorem not_isRigidMotionHolderOn_step {θ : ℝ} :
    ¬ IsRigidMotionHolderOn θ
      (fun t : ℝ ↦ if t < 1 then (0 : EuclideanSpace ℝ (Fin 3)) else EuclideanSpace.single 0 1)
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) := by
  set v : WithLp 1 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    WithLp.toLp 1 (EuclideanSpace.single 0 1, 0)
  have hv : v ≠ 0 := fun hv0 ↦ by
    have hnorm : ‖v‖ = 1 := by simp [v]
    simp [hv0] at hnorm
  have heq : (fun t : ℝ ↦ WithLp.toLp 1
      (if t < 1 then (0 : EuclideanSpace ℝ (Fin 3)) else EuclideanSpace.single 0 1,
        (0 : EuclideanSpace ℝ (Fin 3)))) = fun t : ℝ ↦ if t < 1 then 0 else v := by
    funext t; split_ifs <;> rfl
  simpa [IsRigidMotionHolderOn, heq] using not_isTimeHolderOn_step hv (θ := θ)

/-- Negative witness: exponent $\theta = 2 > 1$ is excluded from `IsRigidMotionHolderOn`. -/
theorem not_isRigidMotionHolderOn_theta_two :
    ¬ IsRigidMotionHolderOn 2
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) :=
  not_isTimeHolderOn_theta_two _

private lemma isTimeBoundedHolder_invLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : IsTimeBoundedHolder 1 (fun t ↦ (1 + max t 0)⁻¹ • v) := by
  refine ⟨zero_lt_one, le_rfl,
    ((Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
      fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right t 0)).ne').smul
      continuous_const).continuousOn,
    ⟨‖v‖, norm_nonneg v, fun t ht ↦ ?_⟩, ⟨‖v‖, norm_nonneg v, fun s t hs hst ↦ ?_⟩⟩
  · dsimp only
    rw [max_eq_left ht, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ (by linarith))
  · dsimp only
    rw [max_eq_left hs, max_eq_left (hs.trans hst.le), ← sub_smul, norm_smul, Real.norm_eq_abs,
      Real.rpow_one, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
    have h1s : 0 < 1 + s := by linarith
    have h1t : 0 < 1 + t := by linarith
    rw [abs_of_neg (sub_neg.2 ((inv_lt_inv₀ h1t h1s).2 (by linarith))), neg_sub,
      inv_sub_inv h1s.ne' h1t.ne', add_sub_add_left_eq_sub]
    exact div_le_self (sub_nonneg.2 hst.le) (by nlinarith)

private lemma isRigidMotionBoundedHolder_witness :
    IsRigidMotionBoundedHolder 1
      (fun t ↦ (1 + max t 0)⁻¹ • EuclideanSpace.single 0 1)
      (fun t ↦ (1 + max t 0)⁻¹ • EuclideanSpace.single 1 1) :=
  isTimeBoundedHolder_invLinear
    (WithLp.toLp 1 (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1))

private lemma isTimeC1HolderOn_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    IsTimeC1HolderOn (1 / 2) (1 / 2) (fun t ↦ Real.sqrt t • v) := by
  have hd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s ↦ Real.sqrt s • v) ((2 * Real.sqrt t)⁻¹ • v) t := fun t ht ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')).smul_const v
    have hcoeff : (1 / 2 : ℝ) * t ^ (1 / 2 - 1 : ℝ) = (2 * Real.sqrt t)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le,
        ← Real.sqrt_eq_rpow]; ring
    rw [show (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) • v) = fun s ↦ Real.sqrt s • v from
        funext fun s ↦ by rw [Real.sqrt_eq_rpow], hcoeff] at h1
    exact h1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    (Real.continuous_sqrt.smul continuous_const).continuousOn,
    fun t ht ↦ (hd t ht).differentiableAt, ?_, ?_, ?_⟩
  · exact ContinuousOn.congr (f := fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹ • v)
      (fun t ht ↦ ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).inv₀
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 ht).ne')).smul
        continuousAt_const |>.continuousWithinAt)
      fun t ht ↦ (hd t ht).deriv
  · refine fun T _ ↦ ⟨‖v‖ / 2, by positivity, fun t ht _ ↦ ?_⟩
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    rw [(hd t ht).deriv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity),
      ← Real.sqrt_eq_rpow, show Real.sqrt t * ((2 * Real.sqrt t)⁻¹ * ‖v‖) = ‖v‖ / 2 by
        field_simp [hs.ne']]
  · refine fun T _ ↦ ⟨‖v‖ / 2, by positivity, fun τ t ht _ _ hτ2 ↦ ?_⟩
    have hτpos : 0 < τ := by linarith
    have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτpos
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hle : τ ≤ Real.sqrt t * Real.sqrt τ := by
      simpa [Real.mul_self_sqrt hτpos.le] using
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ2.le) hsτ.le
    have hsqrt_diff : Real.sqrt t - Real.sqrt τ ≤ (t - τ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by nlinarith [Real.sq_sqrt ht.le, Real.sq_sqrt hτpos.le])
    rw [(hd t ht).deriv, (hd τ hτpos).deriv, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_neg (sub_neg.2 ((inv_lt_inv₀ (mul_pos two_pos hst) (mul_pos two_pos hsτ)).2
        (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hτpos.le hτ2) two_pos))),
      neg_sub, inv_sub_inv (mul_ne_zero two_ne_zero hsτ.ne') (mul_ne_zero two_ne_zero hst.ne'),
      show -(1 / 2 + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hfrac : (2 * Real.sqrt t - 2 * Real.sqrt τ) / (2 * Real.sqrt τ * (2 * Real.sqrt t)) ≤
        (1 / 2) * (t - τ) ^ (1 / 2 : ℝ) * τ⁻¹ := by
      rw [show (2 * Real.sqrt t - 2 * Real.sqrt τ) / (2 * Real.sqrt τ * (2 * Real.sqrt t)) =
          (Real.sqrt t - Real.sqrt τ) / (2 * Real.sqrt τ * Real.sqrt t) by ring,
        show (1 / 2 : ℝ) * (t - τ) ^ (1 / 2 : ℝ) * τ⁻¹ = (t - τ) ^ (1 / 2 : ℝ) / (2 * τ) by ring]
      exact ((div_le_div_iff_of_pos_right (by positivity)).2 hsqrt_diff).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg (sub_nonneg.2 hτ2.le) _) (by positivity)
          (by nlinarith))
    nlinarith [norm_nonneg v]

private lemma isRigidMotionC1HolderOn_sqrt :
    IsRigidMotionC1HolderOn (1 / 2) (1 / 2)
      (fun t ↦ Real.sqrt t • EuclideanSpace.single 0 1)
      (fun t ↦ Real.sqrt t • EuclideanSpace.single 1 1) :=
  isTimeC1HolderOn_sqrt (WithLp.toLp 1 (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1))

end RegularityWitnesses

end PaperLib.OseenEvolution
