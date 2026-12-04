module

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time LTI Reachable Sets, Bang-Bang Control, and Reachability Gramians

This module develops continuous-time linear time-invariant (LTI) reachable sets on Euclidean
space $\mathbb{R}^n$, Pontryagin's exposed-point bang-bang principle under hyperrectangular
box control constraints, and the reachability Gramian ellipsoid characterization of
$\mathcal{L}^2$-energy-bounded reachability:

1. **Continuous-time LTI Duhamel trajectories and reachable sets**:
   `PaperLib.Dynamics.ltiTrajectory`
   $\Phi(A, B, t, x_0, u) = e^{tA} x_0 + \int_0^t e^{(t - \tau)A} B u(\tau)\,d\tau$ built on
   `Matrix.linearVariationOfConstants`, initial-value, zero-control, initial-state shift,
   control-linearity, almost-everywhere invariance, and ODE differentiation identities, together
   with `PaperLib.Dynamics.ltiReachableSet`, initial-state shift
   `PaperLib.Dynamics.ltiReachableSet_shift`, convexity
   `PaperLib.Dynamics.convex_ltiReachableSet`, and compactness
   `PaperLib.Dynamics.isCompact_ltiReachableSet` via weak sequential compactness in
   $L^2([0, T]; \mathbb{R}^m)$.
2. **Box constraints and exposed-point bang-bang principle**: `PaperLib.Dynamics.boxControlSet`,
   convexity, compactness, and nonemptiness characterization, the adjoint switching vector
   `PaperLib.Dynamics.switchingVec` $\psi_i(t; c) = \langle c, e^{(T - t)A} b_i \rangle$ and
   integral pairing identity `PaperLib.Dynamics.inner_ltiTrajectory_zero_eq_integral_switchingVec`,
   the saturated bang-bang control `PaperLib.Dynamics.bangBangControl`, measurability and box
   admissibility, and the unconditional Pontryagin exposed-point bang-bang theorem
   `PaperLib.Dynamics.bangBangControl_achieves_exposedPoint`.
3. **Continuous-time reachability Gramian and $\mathcal{L}^2$-norm ellipsoids**:
   `PaperLib.Dynamics.ltiReachabilityGramian` $W_R(0, T) = \int_0^T e^{(T-\tau)A} B B^\top
   e^{(T-\tau)A^\top}\,d\tau$, bridge to `Matrix.weightedControllabilityGramian`, symmetry,
   positive semidefiniteness, Kalman controllability equivalence for $T > 0$, Pythagorean
   minimum-energy decomposition, and the exact ellipsoid characterization
   `PaperLib.Dynamics.mem_ltiL2ReachableSet_iff_of_posDef`.

## Main definitions

- `PaperLib.Dynamics.ltiTrajectory`: continuous-time LTI Duhamel trajectory.
- `PaperLib.Dynamics.ltiReachableSet`: continuous-time LTI reachable set.
- `PaperLib.Dynamics.boxControlSet`: hyperrectangular box control set.
- `PaperLib.Dynamics.switchingVec`: adjoint switching vector.
- `PaperLib.Dynamics.bangBangControl`: saturated bang-bang control.
- `PaperLib.Dynamics.ltiReachabilityGramian`: continuous-time reachability Gramian.
- `PaperLib.Dynamics.ltiL2ReachableSet`: $\mathcal{L}^2$-energy-bounded reachable set.

## Main results

- `PaperLib.Dynamics.ltiTrajectory_def`, `PaperLib.Dynamics.ltiTrajectory_zero`,
  `PaperLib.Dynamics.ltiTrajectory_zero_control`, `PaperLib.Dynamics.ltiTrajectory_shift`,
  `PaperLib.Dynamics.ltiTrajectory_add_control`, `PaperLib.Dynamics.ltiTrajectory_smul_control`,
  `PaperLib.Dynamics.ltiTrajectory_congr_ae`, `PaperLib.Dynamics.hasDerivAt_ltiTrajectory`.
- `PaperLib.Dynamics.ltiReachableSet_def`, `PaperLib.Dynamics.mem_ltiReachableSet_iff`,
  `PaperLib.Dynamics.ltiReachableSet_shift`, `PaperLib.Dynamics.convex_ltiReachableSet`,
  `PaperLib.Dynamics.isCompact_ltiReachableSet`.
- `PaperLib.Dynamics.boxControlSet_def`, `PaperLib.Dynamics.mem_boxControlSet_iff`,
  `PaperLib.Dynamics.convex_boxControlSet`, `PaperLib.Dynamics.isCompact_boxControlSet`,
  `PaperLib.Dynamics.boxControlSet_nonempty_iff`.
- `PaperLib.Dynamics.switchingVec_def`, `PaperLib.Dynamics.switchingVec_apply`,
  `PaperLib.Dynamics.continuous_switchingVec`,
  `PaperLib.Dynamics.inner_ltiTrajectory_zero_eq_integral_switchingVec`.
- `PaperLib.Dynamics.bangBangControl_def`, `PaperLib.Dynamics.bangBangControl_apply`,
  `PaperLib.Dynamics.bangBangControl_eq_ite`, `PaperLib.Dynamics.measurable_bangBangControl`,
  `PaperLib.Dynamics.bangBangControl_mem_boxControlSet`,
  `PaperLib.Dynamics.bangBangControl_achieves_exposedPoint`.
- `PaperLib.Dynamics.ltiReachabilityGramian_def`, `PaperLib.Dynamics.ltiReachabilityGramian_zero`,
  `PaperLib.Dynamics.ltiReachabilityGramian_eq_weightedControllabilityGramian`,
  `PaperLib.Dynamics.isSymm_ltiReachabilityGramian`,
  `PaperLib.Dynamics.posSemidef_ltiReachabilityGramian`,
  `PaperLib.Dynamics.ltiL2ReachableSet_def`, `PaperLib.Dynamics.mem_ltiL2ReachableSet_iff`,
  `PaperLib.Dynamics.mem_ltiL2ReachableSet_iff_of_posDef`.

## References

* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, doi:10.1007/978-0-8176-4755-1.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/CBO9781139020411.
* X. Li and J. Yong, *Necessary Conditions for Optimal Control of Distributed Parameter Systems*,
  SIAM J. Control Optim. **29** (1991), 895–908, doi:10.1137/0329049.
* L. W. Neustadt, *Synthesizing time optimal control systems*, J. Math. Anal. Appl. **1** (1960),
  484–493, doi:10.1016/0022-247X(60)90015-9.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

namespace PaperLib.Dynamics

/-! ### 1. Continuous-Time LTI Duhamel Trajectories -/

section DuhamelTrajectories

private lemma clm_intervalIntegrable_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma withLp_toLp_intervalIntegral {n : ℕ} (g : ℝ → (Fin n → ℝ)) (a b : ℝ) :
    WithLp.toLp 2 (∫ τ in a..b, g τ) = ∫ τ in a..b, WithLp.toLp 2 (g τ) := by
  let eL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let eR : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  by_cases hg : IntervalIntegrable g volume a b
  · exact (eL.intervalIntegral_comp_comm hg).symm
  · have hg' : ¬ IntervalIntegrable (fun τ ↦ WithLp.toLp 2 (g τ)) volume a b := by
      intro h
      exact hg (clm_intervalIntegrable_comp eR h)
    rw [intervalIntegral.integral_undef hg, intervalIntegral.integral_undef hg']
    rfl

private lemma hasDerivAt_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → ℝ → F) (f' : ι → F) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint : ∀ t : Finset ι, (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih' =>
      simp only [Finset.sum_insert hk]
      exact (ht k (Finset.mem_insert_self k t)).add
        (ih' fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_exp_smul_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma exp_smul_add_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_sub_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s - t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp ((-t) • A) := by
  rw [sub_eq_add_neg, exp_smul_add_mat]

private lemma intervalIntegrable_exp_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin m)} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable
      (fun τ ↦ WithLp.toLp 2 (NormedSpace.exp ((b - τ) • A) *ᵥ (B *ᵥ (u τ).ofLp)))
      volume a b := by
  have heq : (fun τ ↦ WithLp.toLp 2 (NormedSpace.exp ((b - τ) • A) *ᵥ (B *ᵥ (u τ).ofLp))) =
      ∑ i : Fin n, ∑ j : Fin m, fun τ ↦
        (NormedSpace.exp ((b - τ) • A) * B) i j • EuclideanSpace.single i ((u τ) j) := by
    ext τ i
    rw [PiLp.toLp_apply, Matrix.mulVec_mulVec]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.sum_mul]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hcont : ContinuousOn (fun τ ↦ (NormedSpace.exp ((b - τ) • A) * B) i j) (Set.uIcc a b) := by
    have hexp : Continuous fun τ : ℝ ↦ NormedSpace.exp ((b - τ) • A) :=
      (continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id)
    have hM : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((b - τ) • A) * B) := by
      refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop
    exact ((continuous_apply j).comp ((continuous_apply i).comp hM)).continuousOn
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin m))).smulRight
      (EuclideanSpace.single i (1 : ℝ))
  have hsingle : IntervalIntegrable (fun τ ↦ EuclideanSpace.single i ((u τ) j)) volume a b := by
    have hL : (fun τ ↦ L (u τ)) = fun τ ↦ EuclideanSpace.single i ((u τ) j) := by
      ext τ k
      simp [L, EuclideanSpace.single, PiLp.single_apply]
    rw [← hL]
    exact clm_intervalIntegrable_comp L hu
  exact hsingle.continuousOn_smul hcont

/-- Continuous-time LTI Duhamel (variation-of-constants) trajectory
$\Phi(A, B, t, x_0, u) = e^{tA} x_0 + \int_0^t e^{(t - \tau)A} B u(\tau)\,d\tau$ on
$\mathbb{R}^n$. -/
noncomputable def ltiTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (Matrix.linearVariationOfConstants A (fun τ ↦ B *ᵥ (u τ).ofLp) 0 x₀.ofLp t)

/-- Equivalence between `PaperLib.Dynamics.ltiTrajectory` and
`Matrix.linearVariationOfConstants`. -/
theorem ltiTrajectory_eq_linearVariationOfConstants {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    ltiTrajectory A B t x₀ u =
      WithLp.toLp 2
        (Matrix.linearVariationOfConstants A (fun τ ↦ B *ᵥ (u τ).ofLp) 0 x₀.ofLp t) := by
  rfl

/-- Defining Duhamel integral formula for `PaperLib.Dynamics.ltiTrajectory`. -/
theorem ltiTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    ltiTrajectory A B t x₀ u =
      WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp) +
        ∫ τ in (0 : ℝ)..t,
          WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ (u τ).ofLp)) := by
  rw [ltiTrajectory_eq_linearVariationOfConstants, Matrix.linearVariationOfConstants_def,
    sub_zero, WithLp.toLp_add, withLp_toLp_intervalIntegral]

/-- At $t = 0$, `PaperLib.Dynamics.ltiTrajectory` evaluates to the initial state $x_0$. -/
@[simp, grind =]
lemma ltiTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    ltiTrajectory A B 0 x₀ u = x₀ := by
  simp [ltiTrajectory]

/-- Under identically zero control $u = 0$, `PaperLib.Dynamics.ltiTrajectory` reduces to the
homogeneous flow $e^{tA} x_0$. -/
@[simp, grind =]
lemma ltiTrajectory_zero_control {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ltiTrajectory A B t x₀ 0 = WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp) := by
  simp [ltiTrajectory_def]

/-- Initial-state shift identity: $\Phi(A, B, t, x_0, u) = e^{tA} x_0 + \Phi(A, B, t, 0, u)$. -/
theorem ltiTrajectory_shift {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    ltiTrajectory A B t x₀ u =
      WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp) + ltiTrajectory A B t 0 u := by
  rw [ltiTrajectory_def, ltiTrajectory_def]
  simp

/-- Additivity of `PaperLib.Dynamics.ltiTrajectory` with respect to interval-integrable controls. -/
theorem ltiTrajectory_add_control {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (hu₁ : IntervalIntegrable u₁ volume 0 t)
    (hu₂ : IntervalIntegrable u₂ volume 0 t) :
    ltiTrajectory A B t x₀ (u₁ + u₂) =
      ltiTrajectory A B t x₀ u₁ + ltiTrajectory A B t 0 u₂ := by
  rw [ltiTrajectory_def, ltiTrajectory_def, ltiTrajectory_def]
  have hi₁ := intervalIntegrable_exp_mulVec A B hu₁
  have hi₂ := intervalIntegrable_exp_mulVec A B hu₂
  have hcongr : (∫ τ in (0 : ℝ)..t,
      WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ ((u₁ + u₂) τ).ofLp))) =
      ∫ τ in (0 : ℝ)..t,
        (WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ (u₁ τ).ofLp)) +
         WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ (u₂ τ).ofLp))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [Matrix.mulVec_add, WithLp.toLp_add]
  rw [hcongr, intervalIntegral.integral_add hi₁ hi₂]
  simp [add_assoc]

/-- Homogeneity of `PaperLib.Dynamics.ltiTrajectory` with respect to scalar multiplication of the
control from zero initial state. -/
theorem ltiTrajectory_smul_control {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t r : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    ltiTrajectory A B t 0 (r • u) = r • ltiTrajectory A B t 0 u := by
  rw [ltiTrajectory_def, ltiTrajectory_def]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, zero_add]
  have hcongr : (∫ τ in (0 : ℝ)..t,
      WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ ((r • u) τ).ofLp))) =
      ∫ τ in (0 : ℝ)..t,
        r • WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ (u τ).ofLp)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [Matrix.mulVec_smul, WithLp.toLp_smul]
  rw [hcongr, intervalIntegral.integral_smul]

/-- Joint linearity of `PaperLib.Dynamics.ltiTrajectory` under linear combinations of initial
states and interval-integrable controls. -/
theorem ltiTrajectory_linear_comb {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t a b : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (hu₁ : IntervalIntegrable u₁ volume 0 t)
    (hu₂ : IntervalIntegrable u₂ volume 0 t) :
    ltiTrajectory A B t (a • x₁ + b • x₂) (a • u₁ + b • u₂) =
      a • ltiTrajectory A B t x₁ u₁ + b • ltiTrajectory A B t x₂ u₂ := by
  rw [ltiTrajectory_add_control A B t (a • x₁ + b • x₂) (hu₁.smul a) (hu₂.smul b)]
  rw [ltiTrajectory_shift A B t (a • x₁ + b • x₂) (a • u₁)]
  rw [ltiTrajectory_smul_control A B t a u₁, ltiTrajectory_smul_control A B t b u₂]
  rw [ltiTrajectory_shift A B t x₁ u₁, ltiTrajectory_shift A B t x₂ u₂]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    WithLp.toLp_add, WithLp.toLp_smul, smul_add]
  module

/-- Almost-everywhere invariance of `PaperLib.Dynamics.ltiTrajectory` with respect to controls
agreeing almost everywhere on the unordered interval between $0$ and $t$. -/
theorem ltiTrajectory_congr_ae {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : u₁ =ᵐ[volume.restrict (Set.uIcc 0 t)] u₂) :
    ltiTrajectory A B t x₀ u₁ = ltiTrajectory A B t x₀ u₂ := by
  rw [ltiTrajectory_def, ltiTrajectory_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h' : u₁ =ᵐ[volume.restrict (Set.uIoc 0 t)] u₂ := by
    dsimp only [Set.uIoc]
    exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self h
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at h'
  filter_upwards [h'] with τ hτ hmem
  rw [hτ hmem]

/-- Differential equation for `PaperLib.Dynamics.ltiTrajectory`: for any continuous control $u$,
the curve $s \mapsto \Phi(A, B, s, x_0, u)$ is differentiable everywhere on $\mathbb{R}$ with
derivative $A \Phi(A, B, t, x_0, u) + B u(t)$. -/
theorem hasDerivAt_ltiTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ltiTrajectory A B s x₀ u)
      (WithLp.toLp 2 (A *ᵥ (ltiTrajectory A B t x₀ u).ofLp + B *ᵥ (u t).ofLp)) t := by
  let eL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let eR : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  let g : ℝ → (Fin n → ℝ) := fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ (u τ).ofLp)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A) :=
      (continuous_exp_smul_mat A).comp continuous_neg
    have _h2 : Continuous fun τ : ℝ ↦ B *ᵥ (u τ).ofLp :=
      B.mulVecLin.toContinuousLinearMap.continuous.comp (eR.continuous.comp hu)
    refine continuous_pi fun i ↦ ?_
    change Continuous fun τ : ℝ ↦ ∑ j : Fin n, NormedSpace.exp ((-τ) • A) i j * (B *ᵥ (u τ).ofLp) j
    fun_prop
  have hfactor : ∀ s : ℝ, ltiTrajectory A B s x₀ u =
      WithLp.toLp 2 (NormedSpace.exp (s • A) *ᵥ (x₀.ofLp + ∫ τ in (0 : ℝ)..s, g τ)) := by
    intro s
    rw [ltiTrajectory_eq_linearVariationOfConstants, Matrix.linearVariationOfConstants_def,
      sub_zero, Matrix.mulVec_add]
    congr 2
    have hcomm : (∫ τ in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g τ) =
        NormedSpace.exp (s • A) *ᵥ ∫ τ in (0 : ℝ)..s, g τ :=
      (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable 0 s)
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [g, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [← exp_smul_sub_mat]
  let G : ℝ → (Fin n → ℝ) := fun s ↦ x₀.ofLp + ∫ τ in (0 : ℝ)..s, g τ
  have hG_deriv : HasDerivAt G (g t) t := by
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hg_cont.continuousOn (s := Set.univ)).stronglyMeasurableAtFilter
        isOpen_univ t (Set.mem_univ t)
    exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hmeas hg_cont.continuousAt).const_add x₀.ofLp
  have hM_deriv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := by
    let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' A t
  have hpi_deriv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ G s)
      ((A * NormedSpace.exp (t • A)) *ᵥ G t + NormedSpace.exp (t • A) *ᵥ g t) t := by
    have hcoord_deriv : ∀ i : Fin n,
        HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ G s) i)
          (((A * NormedSpace.exp (t • A)) *ᵥ G t + NormedSpace.exp (t • A) *ᵥ g t) i) t := by
      intro i
      have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin n, NormedSpace.exp (s • A) i j * G s j)
          (∑ j : Fin n, ((A * NormedSpace.exp (t • A)) i j * G t j +
            NormedSpace.exp (t • A) i j * g t j)) t := by
        refine hasDerivAt_finset_sum Finset.univ _ _ t fun j _ ↦ ?_
        let Lij : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let Pij : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          ⟨Lij, Lij.continuous_of_finiteDimensional⟩
        have hMij : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
            ((A * NormedSpace.exp (t • A)) i j) t :=
          Pij.hasFDerivAt.comp_hasDerivAt t hM_deriv
        have hGj : HasDerivAt (fun s : ℝ ↦ G s j) (g t j) t :=
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t hG_deriv
        exact hMij.mul hGj
      refine hsum.congr_deriv ?_
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    have hsum_pi : HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin n,
          ((NormedSpace.exp (s • A) *ᵥ G s) i) • (Pi.single i (1 : ℝ) : Fin n → ℝ))
        (∑ i : Fin n,
          (((A * NormedSpace.exp (t • A)) *ᵥ G t + NormedSpace.exp (t • A) *ᵥ g t) i) •
            (Pi.single i (1 : ℝ) : Fin n → ℝ)) t :=
      hasDerivAt_finset_sum Finset.univ _ _ t fun i _ ↦
        (hcoord_deriv i).smul_const (Pi.single i (1 : ℝ) : Fin n → ℝ)
    refine (hsum_pi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · ext i
      simp [Finset.sum_apply, Pi.single_apply]
    · ext i
      simp [Finset.sum_apply, Pi.single_apply]
  have heq_fn : (fun s : ℝ ↦ ltiTrajectory A B s x₀ u) =
      fun s : ℝ ↦ eL (NormedSpace.exp (s • A) *ᵥ G s) := by
    funext s
    exact hfactor s
  rw [heq_fn]
  have hcomp := eL.hasFDerivAt.comp_hasDerivAt t hpi_deriv
  refine hcomp.congr_deriv ?_
  change WithLp.toLp 2 ((A * NormedSpace.exp (t • A)) *ᵥ G t + NormedSpace.exp (t • A) *ᵥ g t) = _
  congr 1
  have htraj_t : (ltiTrajectory A B t x₀ u).ofLp = NormedSpace.exp (t • A) *ᵥ G t :=
    congrArg WithLp.ofLp (hfactor t)
  rw [htraj_t]
  simp only [g, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← exp_smul_add_mat, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul]

end DuhamelTrajectories

/-! ### 2. Continuous-Time LTI Reachable Sets -/

section ReachableSets

/-- Continuous-time LTI reachable set $\mathcal{R}(A, B, \mathcal{U}, T, x_0)$ at horizon
$T$ from initial state $x_0$ under control constraint set $\mathcal{U} \subseteq \mathbb{R}^m$. -/
@[expose] def ltiReachableSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Set (EuclideanSpace ℝ (Fin m))) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    IntegrableOn u (Set.Icc 0 T) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), u t ∈ U) ∧
    ltiTrajectory A B T x₀ u = x}

/-- Definitional formula for `PaperLib.Dynamics.ltiReachableSet`. -/
theorem ltiReachableSet_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Set (EuclideanSpace ℝ (Fin m))) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ltiReachableSet A B U T x₀ =
      {x | ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
        IntegrableOn u (Set.Icc 0 T) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), u t ∈ U) ∧
        ltiTrajectory A B T x₀ u = x} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.ltiReachableSet`. -/
@[grind =]
lemma mem_ltiReachableSet_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Set (EuclideanSpace ℝ (Fin m))) (T : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ltiReachableSet A B U T x₀ ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
        IntegrableOn u (Set.Icc 0 T) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), u t ∈ U) ∧
        ltiTrajectory A B T x₀ u = x :=
  Iff.rfl

/-- Initial-state shift property for `PaperLib.Dynamics.ltiReachableSet`:
$\mathcal{R}(A, B, \mathcal{U}, T, x_0) = e^{TA} x_0 + \mathcal{R}(A, B, \mathcal{U}, T, 0)$. -/
theorem ltiReachableSet_shift {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Set (EuclideanSpace ℝ (Fin m))) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ltiReachableSet A B U T x₀ =
      (fun y ↦ WithLp.toLp 2 (NormedSpace.exp (T • A) *ᵥ x₀.ofLp) + y) ''
        ltiReachableSet A B U T 0 := by
  ext x
  simp only [mem_ltiReachableSet_iff, Set.mem_image]
  constructor
  · rintro ⟨u, hu_int, hu_mem, rfl⟩
    refine ⟨ltiTrajectory A B T 0 u, ⟨u, hu_int, hu_mem, rfl⟩, ?_⟩
    exact (ltiTrajectory_shift A B T x₀ u).symm
  · rintro ⟨y, ⟨u, hu_int, hu_mem, rfl⟩, rfl⟩
    exact ⟨u, hu_int, hu_mem, ltiTrajectory_shift A B T x₀ u⟩

/-- Convexity of `PaperLib.Dynamics.ltiReachableSet`: for $T \ge 0$ and convex $\mathcal{U}$,
$\mathcal{R}(A, B, \mathcal{U}, T, x_0)$ is convex in $\mathbb{R}^n$. -/
theorem convex_ltiReachableSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : Convex ℝ U) {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (ltiReachableSet A B U T x₀) := by
  rintro x₁ ⟨u₁, hu₁_int, hu₁_mem, rfl⟩ x₂ ⟨u₂, hu₂_int, hu₂_mem, rfl⟩ a b ha hb hab
  refine ⟨fun t ↦ a • u₁ t + b • u₂ t, (hu₁_int.smul a).add (hu₂_int.smul b), ?_, ?_⟩
  · filter_upwards [hu₁_mem, hu₂_mem] with t ht₁ ht₂
    exact hU ht₁ ht₂ ha hb hab
  · have hi₁ : IntervalIntegrable u₁ volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu₁_int
    have hi₂ : IntervalIntegrable u₂ volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu₂_int
    change ltiTrajectory A B T x₀ (a • u₁ + b • u₂) = _
    have hx₀ : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    calc
      ltiTrajectory A B T x₀ (a • u₁ + b • u₂)
          = ltiTrajectory A B T (a • x₀ + b • x₀) (a • u₁ + b • u₂) := by rw [hx₀]
      _ = a • ltiTrajectory A B T x₀ u₁ + b • ltiTrajectory A B T x₀ u₂ :=
          ltiTrajectory_linear_comb A B T a b x₀ x₀ hi₁ hi₂

/-- Compactness of `PaperLib.Dynamics.ltiReachableSet`: for $T \ge 0$ and compact convex
$\mathcal{U}$, $\mathcal{R}(A, B, \mathcal{U}, T, x_0)$ is compact in $\mathbb{R}^n$. -/
theorem isCompact_ltiReachableSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCompact (ltiReachableSet A B U T x₀) := by
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  choose u hu_int hu_mem hu_eq using hx
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let U' : Set (Fin m → ℝ) := e '' U
  have hU'_comp : IsCompact U' := hU_comp.image e.continuous
  have hU'_conv : Convex ℝ U' := hU_conv.linear_image e.toLinearMap
  let v : ℕ → ℝ → (Fin m → ℝ) := fun j t ↦ e (u j t)
  have hv_meas : ∀ j, AEStronglyMeasurable (v j) (volume.restrict (Set.Icc 0 T)) := fun j ↦
    e.continuous.comp_aestronglyMeasurable (hu_int j).aestronglyMeasurable
  have hv_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), v j t ∈ U' := fun j ↦
    (hu_mem j).mono fun t ht ↦ Set.mem_image_of_mem e ht
  obtain ⟨φ, v_lim, hφ_mono, hv_lim_meas, hv_lim_mem, hv_weak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT hU'_comp hU'_conv hv_meas hv_mem
  let u_lim : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ e.symm (v_lim t)
  have hu_lim_meas : AEStronglyMeasurable u_lim (volume.restrict (Set.Icc 0 T)) :=
    e.symm.continuous.comp_aestronglyMeasurable hv_lim_meas
  have hu_lim_mem : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), u_lim t ∈ U := by
    filter_upwards [hv_lim_mem] with t ht
    obtain ⟨w, hwU, hwe⟩ := ht
    simpa [u_lim, ← hwe] using hwU
  obtain ⟨R, hR⟩ := hU_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩
  have hu_lim_int : IntegrableOn u_lim (Set.Icc 0 T) := by
    refine Integrable.of_bound hu_lim_meas (max R 0) ?_
    filter_upwards [hu_lim_mem] with t ht
    have hnorm : ‖u_lim t‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR ht)
    exact hnorm.trans (le_max_left R 0)
  have hu_lim_interval : IntervalIntegrable u_lim volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_lim_int
  let x_lim : EuclideanSpace ℝ (Fin n) := ltiTrajectory A B T x₀ u_lim
  refine ⟨x_lim, ⟨u_lim, hu_lim_int, hu_lim_mem, rfl⟩, φ, hφ_mono, ?_⟩
  have hofLp : Filter.Tendsto (fun r ↦ (x (φ r)).ofLp) Filter.atTop (𝓝 x_lim.ofLp) := by
    rw [tendsto_pi_nhds]
    intro i
    have hcoord : ∀ (w : ℝ → EuclideanSpace ℝ (Fin m)),
        IntervalIntegrable w volume 0 T →
        (ltiTrajectory A B T x₀ w) i =
          (NormedSpace.exp (T • A) *ᵥ x₀.ofLp) i +
            ∑ k : Fin m, ∫ t in (0 : ℝ)..T,
              (w t k) * ((NormedSpace.exp ((T - t) • A) * B) i k) := by
      intro w hw
      rw [ltiTrajectory_def, PiLp.add_apply, PiLp.toLp_apply]
      congr 1
      have hiw := intervalIntegrable_exp_mulVec A B hw
      let pi : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i
      change pi (∫ τ in (0 : ℝ)..T,
        WithLp.toLp 2 (NormedSpace.exp ((T - τ) • A) *ᵥ (B *ᵥ (w τ).ofLp))) = _
      rw [← pi.intervalIntegral_comp_comm hiw]
      have hswap : (fun t : ℝ ↦
          pi (WithLp.toLp 2 (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ (w t).ofLp)))) =
          fun t : ℝ ↦ ∑ k : Fin m, (w t).ofLp k *
            ((NormedSpace.exp ((T - t) • A) * B) i k) := by
        ext t
        simp only [pi, EuclideanSpace.coe_proj, Matrix.mulVec_mulVec,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hswap]
      refine intervalIntegral_finset_sum Finset.univ _ 0 T fun k _ ↦ ?_
      have hk_int : IntervalIntegrable (fun t : ℝ ↦ (w t).ofLp k) volume 0 T :=
        clm_intervalIntegrable_comp
          (EuclideanSpace.proj k : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) hw
      have hψ_cont : ContinuousOn
          (fun t : ℝ ↦ (NormedSpace.exp ((T - t) • A) * B) i k) (Set.uIcc 0 T) := by
        have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) :=
          (continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id)
        have hM : Continuous (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) * B) := by
          refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
          simp only [Matrix.mul_apply]
          fun_prop
        exact ((continuous_apply k).comp ((continuous_apply i).comp hM)).continuousOn
      exact hk_int.mul_continuousOn hψ_cont
    have hlim_coord := hcoord u_lim hu_lim_interval
    have hseq_coord : ∀ r, (x (φ r)) i =
        (NormedSpace.exp (T • A) *ᵥ x₀.ofLp) i +
          ∑ k : Fin m, ∫ t in (0 : ℝ)..T,
            (v (φ r) t k) * ((NormedSpace.exp ((T - t) • A) * B) i k) := fun r ↦ by
      rw [← hu_eq (φ r)]
      exact hcoord (u (φ r))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hu_int (φ r)))
    change Filter.Tendsto (fun r ↦ (x (φ r)) i) Filter.atTop (𝓝 (x_lim i))
    simp_rw [hseq_coord]
    rw [hlim_coord]
    have hψ_int : ∀ k : Fin m,
        IntegrableOn (fun t : ℝ ↦ (NormedSpace.exp ((T - t) • A) * B) i k) (Set.Icc 0 T) := by
      intro k
      have hcont : Continuous fun t : ℝ ↦ (NormedSpace.exp ((T - t) • A) * B) i k := by
        have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) :=
          (continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id)
        have hM : Continuous (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) * B) := by
          refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
          simp only [Matrix.mul_apply]
          fun_prop
        exact (continuous_apply k).comp ((continuous_apply i).comp hM)
      exact hcont.continuousOn.integrableOn_Icc
    have hsum_tendsto : ∀ s : Finset (Fin m),
        Filter.Tendsto (fun r ↦ ∑ k ∈ s, ∫ t in (0 : ℝ)..T,
          (v (φ r) t k) * ((NormedSpace.exp ((T - t) • A) * B) i k)) Filter.atTop
          (𝓝 (∑ k ∈ s, ∫ t in (0 : ℝ)..T,
            (v_lim t k) * ((NormedSpace.exp ((T - t) • A) * B) i k))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact (hv_weak k _ (hψ_int k)).add ih
    exact tendsto_const_nhds.add (hsum_tendsto Finset.univ)
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto x_lim.ofLp).comp hofLp

end ReachableSets

/-! ### 3. Box Control Sets, Switching Vector, and Exposed-Point Bang-Bang Principle -/

section BoxAndBangBang

/-- Hyperrectangular box control set $\mathcal{U}_{\underline{u}, \overline{u}} = \{v \in
\mathbb{R}^m : \forall i,\ \underline{u}_i \le v_i \le \overline{u}_i\}$. -/
@[expose] def boxControlSet {m : ℕ} (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin m, uMin i ≤ u i ∧ u i ≤ uMax i}

/-- Definitional formula for `PaperLib.Dynamics.boxControlSet`. -/
theorem boxControlSet_def {m : ℕ} (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    boxControlSet uMin uMax = {u | ∀ i : Fin m, uMin i ≤ u i ∧ u i ≤ uMax i} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.boxControlSet`. -/
@[grind =]
lemma mem_boxControlSet_iff {m : ℕ} (uMin uMax u : EuclideanSpace ℝ (Fin m)) :
    u ∈ boxControlSet uMin uMax ↔ ∀ i : Fin m, uMin i ≤ u i ∧ u i ≤ uMax i :=
  Iff.rfl

/-- Convexity of `PaperLib.Dynamics.boxControlSet`. -/
theorem convex_boxControlSet {m : ℕ} (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (boxControlSet uMin uMax) := by
  intro u hu v hv a b ha hb hab i
  simp only [mem_boxControlSet_iff] at hu hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hu₁, hu₂⟩ := hu i
  obtain ⟨hv₁, hv₂⟩ := hv i
  have h1 : a * uMin i ≤ a * u i := mul_le_mul_of_nonneg_left hu₁ ha
  have h2 : b * uMin i ≤ b * v i := mul_le_mul_of_nonneg_left hv₁ hb
  have h3 : a * u i ≤ a * uMax i := mul_le_mul_of_nonneg_left hu₂ ha
  have h4 : b * v i ≤ b * uMax i := mul_le_mul_of_nonneg_left hv₂ hb
  have hmin_eq : uMin i = a * uMin i + b * uMin i := by
    calc uMin i = (a + b) * uMin i := by rw [hab, one_mul]
      _ = a * uMin i + b * uMin i := add_mul a b (uMin i)
  have hmax_eq : uMax i = a * uMax i + b * uMax i := by
    calc uMax i = (a + b) * uMax i := by rw [hab, one_mul]
      _ = a * uMax i + b * uMax i := add_mul a b (uMax i)
  exact ⟨by linarith, by linarith⟩

/-- Compactness of `PaperLib.Dynamics.boxControlSet`. -/
theorem isCompact_boxControlSet {m : ℕ} (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    IsCompact (boxControlSet uMin uMax) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hpi : IsCompact (Set.pi Set.univ fun i : Fin m ↦ Set.Icc (uMin i) (uMax i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : boxControlSet uMin uMax =
      e.symm '' (Set.pi Set.univ fun i : Fin m ↦ Set.Icc (uMin i) (uMax i)) := by
    ext u
    simp only [mem_boxControlSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    constructor
    · intro hu
      exact ⟨e u, hu, e.symm_apply_apply u⟩
    · rintro ⟨w, hw, rfl⟩ i
      exact hw i
  rw [heq]
  exact hpi.image e.symm.continuous

/-- Nonemptiness characterization for `PaperLib.Dynamics.boxControlSet`. -/
theorem boxControlSet_nonempty_iff {m : ℕ} (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (boxControlSet uMin uMax).Nonempty ↔ ∀ i : Fin m, uMin i ≤ uMax i := by
  constructor
  · rintro ⟨u, hu⟩ i
    exact (hu i).1.trans (hu i).2
  · intro h
    exact ⟨uMin, fun i ↦ ⟨le_rfl, h i⟩⟩

/-- Adjoint switching vector $\psi(t; c) = B^\top e^{(T - t)A^\top} c \in \mathbb{R}^m$ whose
$i$-th coordinate is $\langle c, e^{(T - t)A} b_i \rangle$. -/
noncomputable def switchingVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ c.ofLp))

/-- Definitional formula for `PaperLib.Dynamics.switchingVec`. -/
theorem switchingVec_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    switchingVec A B T c t =
      WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ c.ofLp)) := by
  rfl

/-- Coordinate formula $\psi_i(t; c) = \langle c, e^{(T - t)A} b_i \rangle$ for
`PaperLib.Dynamics.switchingVec`. -/
@[simp, grind =]
lemma switchingVec_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin m) :
    switchingVec A B T c t i =
      ⟪c, WithLp.toLp 2 (NormedSpace.exp ((T - t) • A) *ᵥ B.col i)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul]
  change (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ c.ofLp)) i =
    (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ c.ofLp) ⬝ᵥ B.col i
  rw [dotProduct_comm]
  rfl

/-- Continuity of the adjoint switching curve $t \mapsto \psi(t; c)$. -/
theorem continuous_switchingVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    Continuous (switchingVec A B T c) := by
  let eL : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp ((T - t) • Aᵀ) :=
    (continuous_exp_smul_mat Aᵀ).comp (continuous_const.sub continuous_id)
  refine eL.continuous.comp (continuous_pi fun i ↦ ?_)
  change Continuous fun t : ℝ ↦
    ∑ j : Fin n, Bᵀ i j * ∑ k : Fin n, NormedSpace.exp ((T - t) • Aᵀ) j k * c.ofLp k
  fun_prop

/-- Pointwise inner-product adjoint identity
$\langle \psi(t; c), v \rangle = \langle c, e^{(T - t)A} B v \rangle$. -/
theorem switchingVec_inner_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪switchingVec A B T c t, v⟫_ℝ =
      ⟪c, WithLp.toLp 2 (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v.ofLp))⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, switchingVec_def]
  change v.ofLp ⬝ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ c.ofLp)) =
    (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v.ofLp)) ⬝ᵥ c.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
    Matrix.transpose_transpose A, dotProduct_comm]

/-- Adjoint pairing identity: for every interval-integrable control $u$,
$\langle c, \Phi(A, B, T, 0, u) \rangle = \int_0^T \langle \psi(t; c), u(t) \rangle\,dt$. -/
theorem inner_ltiTrajectory_zero_eq_integral_switchingVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IntervalIntegrable u volume 0 T) :
    ⟪c, ltiTrajectory A B T 0 u⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪switchingVec A B T c t, u t⟫_ℝ := by
  rw [ltiTrajectory_def]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, zero_add]
  have hi := intervalIntegrable_exp_mulVec A B hu
  change (innerSL ℝ c) _ = _
  rw [← (innerSL ℝ c).intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (switchingVec_inner_eq A B T c t (u t)).symm

/-- Saturated bang-bang control associated with direction $c \in \mathbb{R}^n$:
$u^{\mathrm{bb}}_i(t; c) = \overline{u}_i$ if $\mathrm{sgn}(\psi_i(t; c)) \ge 0$ else
$\underline{u}_i$. -/
noncomputable def bangBangControl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (uMin uMax : EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    if 0 ≤ Real.sign (switchingVec A B T c t i) then uMax i else uMin i

/-- Definitional formula for `PaperLib.Dynamics.bangBangControl`. -/
theorem bangBangControl_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (uMin uMax : EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    bangBangControl A B uMin uMax T c t =
      WithLp.toLp 2 fun i ↦
        if 0 ≤ Real.sign (switchingVec A B T c t i) then uMax i else uMin i := by
  rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.bangBangControl`. -/
@[simp, grind =]
lemma bangBangControl_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (uMin uMax : EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin m) :
    bangBangControl A B uMin uMax T c t i =
      if 0 ≤ Real.sign (switchingVec A B T c t i) then uMax i else uMin i := by
  rfl

private lemma zero_le_real_sign_iff {r : ℝ} : 0 ≤ Real.sign r ↔ 0 ≤ r := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp
  · rw [Real.sign_of_pos hp]
    exact ⟨fun _ ↦ hp.le, fun _ ↦ zero_le_one⟩

/-- Direct threshold representation of `PaperLib.Dynamics.bangBangControl` without `Real.sign`. -/
theorem bangBangControl_eq_ite {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (uMin uMax : EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    bangBangControl A B uMin uMax T c t =
      WithLp.toLp 2 fun i ↦
        if 0 ≤ switchingVec A B T c t i then uMax i else uMin i := by
  ext i
  simp [bangBangControl_apply, zero_le_real_sign_iff]

/-- Borel measurability of `PaperLib.Dynamics.bangBangControl`. -/
theorem measurable_bangBangControl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (uMin uMax : EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    Measurable (bangBangControl A B uMin uMax T c) := by
  have heq : bangBangControl A B uMin uMax T c =
      fun t ↦ WithLp.toLp 2 (fun i ↦ if 0 ≤ switchingVec A B T c t i then uMax i else uMin i) := by
    funext t
    exact bangBangControl_eq_ite A B uMin uMax T c t
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hcont_i : Continuous fun t : ℝ ↦ switchingVec A B T c t i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_switchingVec A B T c)
  have hmeas_set : MeasurableSet {t : ℝ | 0 ≤ switchingVec A B T c t i} :=
    (isClosed_Ici.preimage hcont_i).measurableSet
  exact Measurable.ite hmeas_set measurable_const measurable_const

/-- Pointwise box admissibility of `PaperLib.Dynamics.bangBangControl` whenever $\underline{u} \le
\overline{u}$ coordinatewise. -/
theorem bangBangControl_mem_boxControlSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {uMin uMax : EuclideanSpace ℝ (Fin m)}
    (hMinMax : ∀ i : Fin m, uMin i ≤ uMax i) (T : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    bangBangControl A B uMin uMax T c t ∈ boxControlSet uMin uMax := by
  intro i
  rw [bangBangControl_apply]
  split_ifs
  · exact ⟨hMinMax i, le_rfl⟩
  · exact ⟨le_rfl, hMinMax i⟩

/-- Explicit exposing-direction form of the Pontryagin exposed-point bang-bang principle: if $c$
exposes $x$ over $\mathcal{R}(A, B, \mathcal{U}_{\underline{u}, \overline{u}}, T, 0)$, then $x$
is achieved by the saturated bang-bang control
`PaperLib.Dynamics.bangBangControl A B uMin uMax T c`. -/
theorem eq_ltiTrajectory_bangBangControl_of_exposed {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (uMin uMax : EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx_mem : x ∈ ltiReachableSet A B (boxControlSet uMin uMax) T 0)
    (hexp : ∀ y ∈ ltiReachableSet A B (boxControlSet uMin uMax) T 0,
      ⟪c, y⟫_ℝ ≤ ⟪c, x⟫_ℝ ∧ (⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ → y = x)) :
    x = ltiTrajectory A B T 0 (bangBangControl A B uMin uMax T c) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · obtain ⟨u, _, _, rfl⟩ := hx_mem
    simp
  obtain ⟨u, hu_int, hu_box, rfl⟩ := hx_mem
  have hMinMax : ∀ i : Fin m, uMin i ≤ uMax i := by
    by_contra hnot
    rw [← boxControlSet_nonempty_iff, Set.not_nonempty_iff_eq_empty] at hnot
    have hfalse : ∀ᵐ _ ∂volume.restrict (Set.Icc (0 : ℝ) T), False := by
      filter_upwards [hu_box] with t ht
      rw [hnot] at ht
      exact ht
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
      Real.volume_Icc, ENNReal.ofReal_eq_zero] at hfalse
    linarith
  let u_bb : ℝ → EuclideanSpace ℝ (Fin m) := bangBangControl A B uMin uMax T c
  have hu_bb_mem : ∀ t, u_bb t ∈ boxControlSet uMin uMax :=
    bangBangControl_mem_boxControlSet A B hMinMax T c
  obtain ⟨R, hR⟩ := (isCompact_boxControlSet uMin uMax).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin m))
  have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) := ⟨by simp⟩
  have hu_bb_int : IntegrableOn u_bb (Set.Icc 0 T) := by
    refine Integrable.of_bound
      (measurable_bangBangControl A B uMin uMax T c).aestronglyMeasurable (max R 0) ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hnorm : ‖u_bb t‖ ≤ R := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR (hu_bb_mem t))
    exact hnorm.trans (le_max_left R 0)
  have hy_mem : ltiTrajectory A B T 0 u_bb ∈ ltiReachableSet A B (boxControlSet uMin uMax) T 0 :=
    ⟨u_bb, hu_bb_int, Filter.Eventually.of_forall hu_bb_mem, rfl⟩
  have hi_u : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int
  have hi_bb : IntervalIntegrable u_bb volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_bb_int
  have hle_inner : ⟪c, ltiTrajectory A B T 0 u⟫_ℝ ≤ ⟪c, ltiTrajectory A B T 0 u_bb⟫_ℝ := by
    rw [inner_ltiTrajectory_zero_eq_integral_switchingVec A B T c hi_u,
      inner_ltiTrajectory_zero_eq_integral_switchingVec A B T c hi_bb]
    have hint1 : IntervalIntegrable (fun t ↦ ⟪switchingVec A B T c t, u t⟫_ℝ) volume 0 T := by
      have hcont : Continuous fun t ↦ switchingVec A B T c t := continuous_switchingVec A B T c
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcont.continuousOn (s := Set.Icc 0 T))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
      refine (hu_int.norm.const_mul (max M 0)).mono' ?_ ?_
      · exact continuous_inner.comp_aestronglyMeasurable
          (hcont.aestronglyMeasurable.prodMk hu_int.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))
    have hint2 : IntervalIntegrable (fun t ↦ ⟪switchingVec A B T c t, u_bb t⟫_ℝ) volume 0 T := by
      have hcont : Continuous fun t ↦ switchingVec A B T c t := continuous_switchingVec A B T c
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcont.continuousOn (s := Set.Icc 0 T))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
      refine (hu_bb_int.norm.const_mul (max M 0)).mono' ?_ ?_
      · exact continuous_inner.comp_aestronglyMeasurable
          (hcont.aestronglyMeasurable.prodMk hu_bb_int.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))
    refine intervalIntegral.integral_mono_ae_restrict hT hint1 hint2 ?_
    filter_upwards [hu_box] with t ht
    simp only [PiLp.inner_apply, real_inner_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hlo, hhi⟩ := ht i
    have hbb_i : u_bb t i = if 0 ≤ switchingVec A B T c t i then uMax i else uMin i := by
      simp [u_bb, bangBangControl_eq_ite]
    rw [hbb_i]
    split_ifs with hpos
    · exact mul_le_mul_of_nonneg_left hhi hpos
    · exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge hpos)
  exact ((hexp _ hy_mem).2 hle_inner).symm

/-- **Pontryagin exposed-point bang-bang principle**: every exposed point of the box-constrained
LTI reachable set $\mathcal{R}(A, B, \mathcal{U}_{\underline{u}, \overline{u}}, T, 0)$ is
achieved by a saturated bang-bang control `PaperLib.Dynamics.bangBangControl A B uMin uMax T c`. -/
theorem bangBangControl_achieves_exposedPoint {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (uMin uMax : EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (ltiReachableSet A B (boxControlSet uMin uMax) T 0).exposedPoints ℝ) :
    ∃ c : EuclideanSpace ℝ (Fin n),
      x = ltiTrajectory A B T 0 (bangBangControl A B uMin uMax T c) := by
  obtain ⟨hx_mem, l, hl⟩ := hx
  let c : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm l
  refine ⟨c, eq_ltiTrajectory_bangBangControl_of_exposed A B uMin uMax hT hx_mem fun y hy ↦ ?_⟩
  have hcy : ⟪c, y⟫_ℝ = l y := by
    simp [c, InnerProductSpace.toDual_symm_apply]
  have hcx : ⟪c, x⟫_ℝ = l x := by
    simp [c, InnerProductSpace.toDual_symm_apply]
  rw [hcy, hcx]
  exact hl y hy

end BoxAndBangBang

/-! ### 4. Continuous-Time Reachability Gramian and L²-Norm Ellipsoids -/

section ReachabilityGramian

/-- Continuous-time reachability Gramian on $[0, T]$:
$W_R(0, T) = \int_0^T e^{(T - \tau)A} B B^\top e^{(T - \tau)A^\top}\,d\tau$. -/
noncomputable def ltiReachabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ τ in (0 : ℝ)..T,
    NormedSpace.exp ((T - τ) • A) * B * Bᵀ * NormedSpace.exp ((T - τ) • Aᵀ)

/-- Definitional integral formula for `PaperLib.Dynamics.ltiReachabilityGramian`. -/
theorem ltiReachabilityGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    ltiReachabilityGramian A B T =
      ∫ τ in (0 : ℝ)..T,
        NormedSpace.exp ((T - τ) • A) * B * Bᵀ * NormedSpace.exp ((T - τ) • Aᵀ) := by
  rfl

/-- At horizon $T = 0$, `PaperLib.Dynamics.ltiReachabilityGramian` vanishes. -/
@[simp, grind =]
lemma ltiReachabilityGramian_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ltiReachabilityGramian A B 0 = 0 := by
  simp [ltiReachabilityGramian]

/-- Equivalence between `PaperLib.Dynamics.ltiReachabilityGramian A B T` and the unit-weight
backward-shifted `Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) (-T) 0`. -/
theorem ltiReachabilityGramian_eq_weightedControllabilityGramian {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    ltiReachabilityGramian A B T =
      Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) (-T) 0 := by
  rw [ltiReachabilityGramian_def, Matrix.weightedControllabilityGramian_def]
  have hcongr : (∫ τ in (0 : ℝ)..T,
      NormedSpace.exp ((T - τ) • A) * B * Bᵀ * NormedSpace.exp ((T - τ) • Aᵀ)) =
      ∫ τ in (0 : ℝ)..T,
        NormedSpace.exp (-(τ - T) • A) * B * Bᵀ * NormedSpace.exp (-(τ - T) • Aᵀ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [neg_sub]
  rw [hcongr, intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) T]
  simp

/-- Congruence identity relating `PaperLib.Dynamics.ltiReachabilityGramian A B T` to the forward
controllability Gramian on $[0, T]$:
$W_R(0, T) = e^{TA} W_c^1(A, B; 0, T) e^{TA^\top}$. -/
theorem ltiReachabilityGramian_eq_exp_mul_weightedControllabilityGramian {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    ltiReachabilityGramian A B T =
      NormedSpace.exp (T • A) *
        Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 T *
        NormedSpace.exp (T • Aᵀ) := by
  let L₁ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (NormedSpace.exp (T • A))).toContinuousLinearMap
  let L₂ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip
      (NormedSpace.exp (T • Aᵀ)) |>.toContinuousLinearMap
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦
    NormedSpace.exp ((-τ) • A) * B * Bᵀ * NormedSpace.exp ((-τ) • Aᵀ)
  have hf_cont : Continuous f := by
    have h1 : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A) :=
      (continuous_exp_smul_mat A).comp continuous_neg
    have h2 : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-τ) • Aᵀ) :=
      (continuous_exp_smul_mat Aᵀ).comp continuous_neg
    have h12 : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A) * B * Bᵀ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop
    exact h12.mul h2
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable 0 T
  rw [Matrix.weightedControllabilityGramian_def]
  simp_rw [one_smul]
  have hrhs : NormedSpace.exp (T • A) * (∫ τ in (0 : ℝ)..T, f τ) * NormedSpace.exp (T • Aᵀ) =
      L₂ (L₁ (∫ τ in (0 : ℝ)..T, f τ)) := rfl
  rw [hrhs, ← L₁.intervalIntegral_comp_comm hf_int,
    ← L₂.intervalIntegral_comp_comm (clm_intervalIntegrable_comp L₁ hf_int),
    ltiReachabilityGramian_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change NormedSpace.exp ((T - τ) • A) * B * Bᵀ * NormedSpace.exp ((T - τ) • Aᵀ) =
    NormedSpace.exp (T • A) * f τ * NormedSpace.exp (T • Aᵀ)
  dsimp only [f]
  rw [exp_smul_sub_mat A T τ, exp_smul_sub_mat Aᵀ T τ]
  simp only [Matrix.mul_assoc]
  rw [← exp_smul_add_mat Aᵀ T (-τ), ← exp_smul_add_mat Aᵀ (-τ) T, add_comm T (-τ)]

/-- Symmetry of `PaperLib.Dynamics.ltiReachabilityGramian`. -/
theorem isSymm_ltiReachabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    (ltiReachabilityGramian A B T).IsSymm := by
  rw [ltiReachabilityGramian_eq_weightedControllabilityGramian]
  exact Matrix.isSymm_weightedControllabilityGramian A B (fun _ ↦ 1) (-T) 0

/-- Positive semidefiniteness of `PaperLib.Dynamics.ltiReachabilityGramian` for $T \ge 0$. -/
theorem posSemidef_ltiReachabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (ltiReachabilityGramian A B T).PosSemidef := by
  rw [ltiReachabilityGramian_eq_weightedControllabilityGramian]
  exact Matrix.posSemidef_weightedControllabilityGramian A B (neg_nonpos.mpr hT)
    continuousOn_const fun _ _ ↦ zero_le_one

/-- Quadratic form identity for `PaperLib.Dynamics.ltiReachabilityGramian`:
$\langle x, W_R(0, T) x \rangle = \int_0^T \|\psi(\tau; x)\|_2^2\,d\tau$. -/
theorem inner_ltiReachabilityGramian_eq_integral_norm_sq_switchingVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, WithLp.toLp 2 (ltiReachabilityGramian A B T *ᵥ x.ofLp)⟫_ℝ =
      ∫ τ in (0 : ℝ)..T, ‖switchingVec A B T x τ‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    ltiReachabilityGramian_eq_weightedControllabilityGramian,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec A B (neg_nonpos.mpr hT)
      continuousOn_const x.ofLp]
  have hcongr : (∫ τ in (0 : ℝ)..T, ‖switchingVec A B T x τ‖ ^ 2) =
      ∫ τ in (0 : ℝ)..T,
        (1 : ℝ) * ((Bᵀ *ᵥ (NormedSpace.exp ((-(τ - T)) • Aᵀ) *ᵥ x.ofLp)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp ((-(τ - T)) • Aᵀ) *ᵥ x.ofLp))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      neg_sub, one_mul]
    rfl
  rw [hcongr, intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ (1 : ℝ) * ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x.ofLp)) ⬝ᵥ
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x.ofLp)))) T]
  simp

/-- Kalman controllability characterization of positive definiteness for
`PaperLib.Dynamics.ltiReachabilityGramian` on any positive horizon $T > 0$. -/
theorem isControllable_iff_posDef_ltiReachabilityGramian {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    Matrix.IsControllable A B ↔ (ltiReachabilityGramian A B T).PosDef := by
  rw [ltiReachabilityGramian_eq_weightedControllabilityGramian]
  have hneg : -T < 0 := neg_lt_zero.mpr hT
  have hpos : ∃ s₀ ∈ Set.Ioo (-T) 0, (0 : ℝ) < (fun _ : ℝ ↦ (1 : ℝ)) s₀ :=
    ⟨-T / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
  exact Matrix.isControllable_iff_posDef_weightedControllabilityGramian hneg continuousOn_const
    (fun _ _ ↦ zero_le_one) hpos

/-- $\mathcal{L}^2$-energy reachable set $\mathcal{R}_{L^2}(A, B, T, c)$ consisting of states
reachable from the origin at time $T$ with control energy
$\int_0^T \|u(\tau)\|_2^2\,d\tau \le c$. -/
@[expose] def ltiL2ReachableSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    MemLp u 2 (volume.restrict (Set.Icc 0 T)) ∧
    (∫ τ in (0 : ℝ)..T, ‖u τ‖ ^ 2) ≤ c ∧
    ltiTrajectory A B T 0 u = x}

/-- Definitional formula for `PaperLib.Dynamics.ltiL2ReachableSet`. -/
theorem ltiL2ReachableSet_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T c : ℝ) :
    ltiL2ReachableSet A B T c =
      {x | ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
        MemLp u 2 (volume.restrict (Set.Icc 0 T)) ∧
        (∫ τ in (0 : ℝ)..T, ‖u τ‖ ^ 2) ≤ c ∧
        ltiTrajectory A B T 0 u = x} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.ltiL2ReachableSet`. -/
@[grind =]
lemma mem_ltiL2ReachableSet_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ltiL2ReachableSet A B T c ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
        MemLp u 2 (volume.restrict (Set.Icc 0 T)) ∧
        (∫ τ in (0 : ℝ)..T, ‖u τ‖ ^ 2) ≤ c ∧
        ltiTrajectory A B T 0 u = x :=
  Iff.rfl

private lemma ltiTrajectory_switchingVec_eq_gramian_mulVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ltiTrajectory A B T 0 (switchingVec A B T z) =
      WithLp.toLp 2 (ltiReachabilityGramian A B T *ᵥ z.ofLp) := by
  rw [ltiTrajectory_def, ltiReachabilityGramian_def]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, zero_add]
  let mulZ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun M ↦ M *ᵥ z.ofLp
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ z.ofLp
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M z.ofLp }
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp mulZ.toContinuousLinearMap
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦
    NormedSpace.exp ((T - τ) • A) * B * Bᵀ * NormedSpace.exp ((T - τ) • Aᵀ)
  have hf_cont : Continuous f := by
    have h1 : Continuous fun τ : ℝ ↦ NormedSpace.exp ((T - τ) • A) :=
      (continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun τ : ℝ ↦ NormedSpace.exp ((T - τ) • Aᵀ) :=
      (continuous_exp_smul_mat Aᵀ).comp (continuous_const.sub continuous_id)
    have h12 : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((T - τ) • A) * B * Bᵀ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop
    exact h12.mul h2
  have hcomm : (∫ τ in (0 : ℝ)..T, L (f τ)) = L (∫ τ in (0 : ℝ)..T, f τ) :=
    L.intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 T)
  change (∫ τ in (0 : ℝ)..T,
      WithLp.toLp 2 (NormedSpace.exp ((T - τ) • A) *ᵥ (B *ᵥ (switchingVec A B T z τ).ofLp))) =
    L (∫ τ in (0 : ℝ)..T, f τ)
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change WithLp.toLp 2 (NormedSpace.exp ((T - τ) • A) *ᵥ
      (B *ᵥ (switchingVec A B T z τ).ofLp)) =
    WithLp.toLp 2 (f τ *ᵥ z.ofLp)
  dsimp only [f, switchingVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Pythagorean $\mathcal{L}^2$ control-energy decomposition around the minimum-energy Gramian
steering control $\tau \mapsto \psi(\tau; W_R(0, T)^{-1} x)$. -/
theorem integral_norm_sq_eq_inner_gramian_inv_add {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hW : (ltiReachabilityGramian A B T).PosDef)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Set.Icc 0 T))) :
    let x := ltiTrajectory A B T 0 u
    let z := WithLp.toLp 2 ((ltiReachabilityGramian A B T)⁻¹ *ᵥ x.ofLp)
    let u_opt := switchingVec A B T z
    (∫ τ in (0 : ℝ)..T, ‖u τ‖ ^ 2) =
      ⟪x, z⟫_ℝ + ∫ τ in (0 : ℝ)..T, ‖u τ - u_opt τ‖ ^ 2 := by
  intro x z u_opt
  have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) := ⟨by simp⟩
  have hu_intOn : IntegrableOn u (Set.Icc 0 T) := hu.integrable one_le_two
  have hu_interval : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_intOn
  have hu_sq_int : IntervalIntegrable (fun τ ↦ ‖u τ‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu.norm.integrable_sq
  have hu_opt_cont : Continuous u_opt := continuous_switchingVec A B T z
  have hu_opt_sq_int : IntervalIntegrable (fun τ ↦ ‖u_opt τ‖ ^ 2) volume 0 T :=
    (hu_opt_cont.norm.pow 2).intervalIntegrable 0 T
  have hcross_int : IntervalIntegrable (fun τ ↦ ⟪u τ, u_opt τ⟫_ℝ) volume 0 T := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu_opt_cont.continuousOn (s := Set.Icc 0 T))
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
    refine (hu_intOn.norm.const_mul (max M 0)).mono' ?_ ?_
    · exact continuous_inner.comp_aestronglyMeasurable
        (hu.aestronglyMeasurable.prodMk hu_opt_cont.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))
  have hopt_traj : ltiTrajectory A B T 0 u_opt = x := by
    rw [ltiTrajectory_switchingVec_eq_gramian_mulVec]
    have hunit : IsUnit (ltiReachabilityGramian A B T).det := hW.det_pos.ne'.isUnit
    ext i
    simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
  have hcross_eq : (∫ τ in (0 : ℝ)..T, ⟪u τ, u_opt τ⟫_ℝ) = ⟪x, z⟫_ℝ := by
    have hcomm : (∫ τ in (0 : ℝ)..T, ⟪u τ, u_opt τ⟫_ℝ) =
        ∫ τ in (0 : ℝ)..T, ⟪u_opt τ, u τ⟫_ℝ :=
      intervalIntegral.integral_congr fun τ _ ↦ real_inner_comm _ _
    rw [hcomm, ← inner_ltiTrajectory_zero_eq_integral_switchingVec A B T z hu_interval,
      real_inner_comm]
  have hopt_sq_eq : (∫ τ in (0 : ℝ)..T, ‖u_opt τ‖ ^ 2) = ⟪x, z⟫_ℝ := by
    have hsq : (∫ τ in (0 : ℝ)..T, ‖u_opt τ‖ ^ 2) =
        ∫ τ in (0 : ℝ)..T, ⟪u_opt τ, u_opt τ⟫_ℝ :=
      intervalIntegral.integral_congr fun τ _ ↦ (real_inner_self_eq_norm_sq _).symm
    rw [hsq, ← inner_ltiTrajectory_zero_eq_integral_switchingVec A B T z
      (hu_opt_cont.intervalIntegrable 0 T), hopt_traj, real_inner_comm]
  have hdiff_eq : (∫ τ in (0 : ℝ)..T, ‖u τ - u_opt τ‖ ^ 2) =
      (∫ τ in (0 : ℝ)..T, ‖u τ‖ ^ 2) - 2 * (∫ τ in (0 : ℝ)..T, ⟪u τ, u_opt τ⟫_ℝ) +
        ∫ τ in (0 : ℝ)..T, ‖u_opt τ‖ ^ 2 := by
    have hpt : (∫ τ in (0 : ℝ)..T, ‖u τ - u_opt τ‖ ^ 2) =
        ∫ τ in (0 : ℝ)..T, (‖u τ‖ ^ 2 - 2 * ⟪u τ, u_opt τ⟫_ℝ + ‖u_opt τ‖ ^ 2) :=
      intervalIntegral.integral_congr fun τ _ ↦ norm_sub_sq_real (u τ) (u_opt τ)
    rw [hpt, intervalIntegral.integral_add (hu_sq_int.sub (hcross_int.const_mul 2)) hu_opt_sq_int,
      intervalIntegral.integral_sub hu_sq_int (hcross_int.const_mul 2),
      intervalIntegral.integral_const_mul]
  linarith

/-- **Reachability Gramian ellipsoid characterization**: when $T \ge 0$ and
$W_R(0, T) \succ 0$, a state $x \in \mathbb{R}^n$ lies in $\mathcal{R}_{L^2}(A, B, T, c)$ if
and only if $\langle x, W_R(0, T)^{-1} x \rangle \le c$. -/
theorem mem_ltiL2ReachableSet_iff_of_posDef {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hW : (ltiReachabilityGramian A B T).PosDef)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    x ∈ ltiL2ReachableSet A B T c ↔
      ⟪x, WithLp.toLp 2 ((ltiReachabilityGramian A B T)⁻¹ *ᵥ x.ofLp)⟫_ℝ ≤ c := by
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((ltiReachabilityGramian A B T)⁻¹ *ᵥ x.ofLp)
  let u_opt : ℝ → EuclideanSpace ℝ (Fin m) := switchingVec A B T z
  have hu_opt_cont : Continuous u_opt := continuous_switchingVec A B T z
  have hu_opt_memLp : MemLp u_opt 2 (volume.restrict (Set.Icc 0 T)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu_opt_cont.continuousOn (s := Set.Icc 0 T))
    exact MemLp.of_bound hu_opt_cont.aestronglyMeasurable (max M 0)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact (hM τ hτ).trans (le_max_left M 0))
  have hopt_traj : ltiTrajectory A B T 0 u_opt = x := by
    rw [ltiTrajectory_switchingVec_eq_gramian_mulVec]
    have hunit : IsUnit (ltiReachabilityGramian A B T).det := hW.det_pos.ne'.isUnit
    ext i
    simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
  constructor
  · rintro ⟨u, hu_memLp, hu_cost, rfl⟩
    have hpyth := integral_norm_sq_eq_inner_gramian_inv_add A B hT hW hu_memLp
    dsimp only at hpyth
    have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..T, ‖u τ - u_opt τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    linarith
  · intro hle
    refine ⟨u_opt, hu_opt_memLp, ?_, hopt_traj⟩
    have hpyth := integral_norm_sq_eq_inner_gramian_inv_add A B hT hW hu_opt_memLp
    dsimp only at hpyth
    rw [hopt_traj] at hpyth
    have hzero : (∫ τ in (0 : ℝ)..T, ‖u_opt τ - u_opt τ‖ ^ 2) = 0 := by
      simp
    linarith

end ReachabilityGramian

/-! ### 5. One-Dimensional Integrator Benchmark Witnesses -/

section Integrator1DWitnesses

/-- Concrete 1D integrator witness ($A = 0, B = 1, T = 1, \mathcal{U} = [-1, 1]$) characterizing
$\mathcal{R}(0, 1, \mathcal{U}, 1, 0) = [-1, 1]$ and separating exposed boundary points $\pm 1$ from
the non-exposed interior point $0$. -/
private theorem integrator1D_exposedPoints_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let uMin : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    let uMax : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let R := ltiReachableSet A B (boxControlSet uMin uMax) 1 0
    R = {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 1} ∧
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ R.exposedPoints ℝ ∧
      (!₂[-1] : EuclideanSpace ℝ (Fin 1)) ∈ R.exposedPoints ℝ ∧
      (!₂[0] : EuclideanSpace ℝ (Fin 1)) ∈ R ∧
      (!₂[0] : EuclideanSpace ℝ (Fin 1)) ∉ R.exposedPoints ℝ := by
  intro A B uMin uMax R
  have htraj : ∀ (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      IntervalIntegrable u volume 0 1 →
      (ltiTrajectory A B 1 0 u) 0 = ∫ τ in (0 : ℝ)..1, (u τ) 0 := by
    intro u hu
    rw [ltiTrajectory_def]
    simp only [A, B, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec, WithLp.ofLp_zero,
      Matrix.mulVec_zero, WithLp.toLp_zero, zero_add, WithLp.toLp_ofLp]
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (0 : Fin 1)
    change p0 (∫ τ in (0 : ℝ)..1, u τ) = _
    rw [← p0.intervalIntegral_comp_comm hu]
    rfl
  have hR_eq : R = {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 1} := by
    ext x
    simp only [R, mem_ltiReachableSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu_int, hu_box, rfl⟩
      have hu_iv : IntervalIntegrable u volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu_int
      rw [htraj u hu_iv]
      have hu0_iv : IntervalIntegrable (fun τ ↦ (u τ) 0) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          ((EuclideanSpace.proj (0 : Fin 1) :
            StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).integrable_comp hu_int)
      have hlo : ∀ᵐ τ ∂volume.restrict (Set.Icc (0 : ℝ) 1), (-1 : ℝ) ≤ (u τ) 0 := by
        filter_upwards [hu_box] with τ hτ
        simpa [uMin] using (hτ 0).1
      have hhi : ∀ᵐ τ ∂volume.restrict (Set.Icc (0 : ℝ) 1), (u τ) 0 ≤ (1 : ℝ) := by
        filter_upwards [hu_box] with τ hτ
        simpa [uMax] using (hτ 0).2
      have h1 := intervalIntegral.integral_mono_ae_restrict zero_le_one
        (intervalIntegrable_const (c := (-1 : ℝ))) hu0_iv hlo
      have h2 := intervalIntegral.integral_mono_ae_restrict zero_le_one
        hu0_iv (intervalIntegrable_const (c := (1 : ℝ))) hhi
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hlo, hhi⟩
      let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[x 0]
      refine ⟨u, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Filter.Eventually.of_forall fun _ i ↦ ?_, ?_⟩
      · fin_cases i
        simpa [u, uMin, uMax] using ⟨hlo, hhi⟩
      · ext i
        fin_cases i
        change (ltiTrajectory A B 1 0 u) 0 = x 0
        rw [htraj u intervalIntegrable_const]
        simp [u]
  have h1_mem : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ R := by
    rw [hR_eq]
    norm_num
  have hm1_mem : (!₂[-1] : EuclideanSpace ℝ (Fin 1)) ∈ R := by
    rw [hR_eq]
    norm_num
  have h0_mem : (!₂[0] : EuclideanSpace ℝ (Fin 1)) ∈ R := by
    rw [hR_eq]
    norm_num
  have h1_exp : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ R.exposedPoints ℝ := by
    refine ⟨h1_mem, EuclideanSpace.proj (0 : Fin 1), fun y hy ↦ ?_⟩
    rw [hR_eq] at hy
    refine ⟨by simpa using hy.2, fun hge ↦ ?_⟩
    ext i
    fin_cases i
    simp only [EuclideanSpace.coe_proj, Matrix.cons_val_zero] at hge ⊢
    exact le_antisymm hy.2 hge
  have hm1_exp : (!₂[-1] : EuclideanSpace ℝ (Fin 1)) ∈ R.exposedPoints ℝ := by
    refine ⟨hm1_mem, -EuclideanSpace.proj (0 : Fin 1), fun y hy ↦ ?_⟩
    rw [hR_eq] at hy
    refine ⟨by simp; linarith [hy.1], fun hge ↦ ?_⟩
    ext i
    fin_cases i
    simp only [neg_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero] at hge ⊢
    change y 0 = -1
    linarith [hy.1]
  have h0_not_exp : (!₂[0] : EuclideanSpace ℝ (Fin 1)) ∉ R.exposedPoints ℝ := by
    rintro ⟨_, l, hl⟩
    let α : ℝ := l (!₂[1] : EuclideanSpace ℝ (Fin 1))
    have hl_eq : ∀ y : EuclideanSpace ℝ (Fin 1), l y = α * y 0 := by
      intro y
      have hy : y = y 0 • (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
        ext i
        fin_cases i
        simp
      conv_lhs => rw [hy, map_smul, smul_eq_mul, mul_comm]
    by_cases hα : 0 ≤ α
    · have hle : l (!₂[0] : EuclideanSpace ℝ (Fin 1)) ≤ l (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
        rw [hl_eq, hl_eq]
        simpa using hα
      have heq := (hl (!₂[1] : EuclideanSpace ℝ (Fin 1)) h1_mem).2 hle
      have h01 : (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0 = (!₂[0] : EuclideanSpace ℝ (Fin 1)) 0 :=
        congrArg (fun v ↦ v 0) heq
      norm_num at h01
    · have hle : l (!₂[0] : EuclideanSpace ℝ (Fin 1)) ≤ l (!₂[-1] : EuclideanSpace ℝ (Fin 1)) := by
        rw [hl_eq, hl_eq]
        simp
        linarith [lt_of_not_ge hα]
      have heq := (hl (!₂[-1] : EuclideanSpace ℝ (Fin 1)) hm1_mem).2 hle
      have h0m1 : (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0 = (!₂[0] : EuclideanSpace ℝ (Fin 1)) 0 :=
        congrArg (fun v ↦ v 0) heq
      norm_num at h0m1
  exact ⟨hR_eq, h1_exp, hm1_exp, h0_mem, h0_not_exp⟩

/-- Concrete 1D integrator Gramian witness ($A = 0, B = 1$): at $T = 2$, $W_R(0, 2) = [2] \succ 0$
and $\mathcal{R}_{L^2}(0, 1, 2, 2) = \{x : x_0^2 \le 4\}$, separating $2 \in \mathcal{R}_{L^2}$
from $3 \notin \mathcal{R}_{L^2}$, while at $T = 0$, $W_R(0, 0) = [0]$ is positive semidefinite
but not positive definite. -/
private theorem integrator1D_gramian_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    ltiReachabilityGramian A B 2 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (ltiReachabilityGramian A B 2).PosDef ∧
      ltiL2ReachableSet A B 2 2 = {x : EuclideanSpace ℝ (Fin 1) | x 0 ^ 2 ≤ 4} ∧
      (!₂[2] : EuclideanSpace ℝ (Fin 1)) ∈ ltiL2ReachableSet A B 2 2 ∧
      (!₂[3] : EuclideanSpace ℝ (Fin 1)) ∉ ltiL2ReachableSet A B 2 2 ∧
      (ltiReachabilityGramian A B 0).PosSemidef ∧
      ¬ (ltiReachabilityGramian A B 0).PosDef := by
  intro A B
  have hW2 : ltiReachabilityGramian A B 2 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [ltiReachabilityGramian_def]
    simp [A, B]
  have hW2_posDef : (ltiReachabilityGramian A B 2).PosDef := by
    rw [hW2]
    exact (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 2)
  have hW2_inv : (ltiReachabilityGramian A B 2)⁻¹ =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hW2]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  have hL2_eq : ltiL2ReachableSet A B 2 2 = {x : EuclideanSpace ℝ (Fin 1) | x 0 ^ 2 ≤ 4} := by
    ext x
    rw [mem_ltiL2ReachableSet_iff_of_posDef A B (by norm_num) hW2_posDef x 2,
      Set.mem_ofPred_eq, hW2_inv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_one]
    constructor <;> intro h <;> nlinarith
  have h2_mem : (!₂[2] : EuclideanSpace ℝ (Fin 1)) ∈ ltiL2ReachableSet A B 2 2 := by
    rw [hL2_eq]
    norm_num
  have h3_not_mem : (!₂[3] : EuclideanSpace ℝ (Fin 1)) ∉ ltiL2ReachableSet A B 2 2 := by
    rw [hL2_eq]
    norm_num
  have hW0_psd : (ltiReachabilityGramian A B 0).PosSemidef :=
    posSemidef_ltiReachabilityGramian A B le_rfl
  have hW0_not_posDef : ¬ (ltiReachabilityGramian A B 0).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := (1 : Fin 1 → ℝ)) one_ne_zero
    simp at hpos
  exact ⟨hW2, hW2_posDef, hL2_eq, h2_mem, h3_not_mem, hW0_psd, hW0_not_posDef⟩

end Integrator1DWitnesses

end PaperLib.Dynamics
