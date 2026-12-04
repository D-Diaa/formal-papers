/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Lee–Markus Euclidean and Sphere-Bundle Reachability-Boundary Maximum Principles

Variational reachability-boundary maximum principles for nonlinear autonomous $C^1$ controlled
differential equations on finite-dimensional real inner product spaces via smooth radial cutoff,
Ekeland's variational principle on the complete Ekeland control metric space, and needle-variation
sensitivity:

1. **Bounded-control reachability and response uniqueness**: local-$C^1$ controlled vector fields
   (`PaperLib.Dynamics.IsC1ControlField`), admissible bounded controls
   (`PaperLib.Dynamics.IsAdmissibleBoundedControl`), bounded-control reachable sets
   (`PaperLib.Dynamics.boundedControlReachableSet`), and Carathéodory response uniqueness
   (`PaperLib.Dynamics.eqOn_of_isAdmissibleBoundedControl`).
2. **Lee–Markus Euclidean Reachability-Boundary Maximum Principle**
   (`PaperLib.Dynamics.exists_adjoint_of_mem_frontier_reachableSet`): for any admissible bounded
   control steering `x₀` to the topological frontier of `boundedControlReachableSet f Ω x₀ t_f`
   (`0 < t_f`) with an arbitrary control constraint set `Ω ⊆ V`, there exists a backward adjoint
   curve `p` normalized by `‖p t_f‖ = 1` maximizing the Pontryagin Hamiltonian over `Ω` almost
   everywhere on `[0, t_f]`.
3. **Sphere-Bundle Reachability-Boundary Maximum Principle**
   (`PaperLib.Dynamics.exists_sphere_adjoint_of_mem_frontier`): for a regular controlled vector
   field on `WithLp 2 (E × F)` preserving the unit sphere `Metric.sphere (0 : F) 1` in the second
   factor at terminal time `t_f`, any Ekeland control whose terminal pair lies on the frontier of
   the sphere-bundle reachable set admits a unit-norm backward adjoint `p` whose directional
   terminal covector is orthogonal to the terminal unit vector (`⟪p_y(t_f), y_*(t_f)⟫ = 0`) and
   which maximizes the Hamiltonian almost everywhere on `[0, t_f]`.
4. **Scalar integrator witnesses** on `ℝ` with `Ω = [-1, 1]`: exact boundary adjoint `p ≡ 1` at the
   frontier endpoint `1`, and refutation of any unit-norm constant adjoint for the tent control
   reaching the interior state `0 ∈ (-1, 1)`.

## Main declarations

* `PaperLib.Dynamics.IsC1ControlField`, `PaperLib.Dynamics.isC1ControlField_def`,
  `PaperLib.Dynamics.isC1ControlField_iff`.
* `PaperLib.Dynamics.IsAdmissibleBoundedControl`,
  `PaperLib.Dynamics.isAdmissibleBoundedControl_def`,
  `PaperLib.Dynamics.isAdmissibleBoundedControl_iff`.
* `PaperLib.Dynamics.boundedControlReachableSet`,
  `PaperLib.Dynamics.boundedControlReachableSet_def`,
  `PaperLib.Dynamics.mem_boundedControlReachableSet_iff`.
* `PaperLib.Dynamics.eqOn_of_isAdmissibleBoundedControl`: a.e.-equal admissible bounded controls
  generate identical state responses on `[0, t_f]`.
* `PaperLib.Dynamics.exists_adjoint_of_mem_frontier_reachableSet`: Lee–Markus Euclidean
  reachability-boundary maximum principle (Lee & Markus 1967, Ch. 4, §4.2, Theorem 1).
* `PaperLib.Dynamics.exists_sphere_adjoint_of_mem_frontier`: sphere-bundle reachability-boundary
  maximum principle with terminal sphere tangency.
* `PaperLib.Dynamics.reachableSet_integrator_eq_Icc`,
  `PaperLib.Dynamics.not_exists_adjoint_integrator_tent_interior`: scalar integrator reachable set
  and negative interior sharpness result.

## References

* E. B. Lee and L. Markus, *Foundations of Optimal Control Theory*, John Wiley & Sons, 1967.
* I. Ekeland, *On the variational principle*, J. Math. Anal. Appl. 47 (1974), 324–353,
  DOI:10.1016/0022-247X(74)90025-0.
* H. Halkin, *Necessary conditions for optimal control problems with infinite horizons*,
  Econometrica 42 (1974), 267–272, DOI:10.2307/1911976.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, Classics in Applied Mathematics 5,
  SIAM, 1990, DOI:10.1137/1.9781611971309.
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton–Jacobi–Bellman Equations*, Birkhäuser, 1997, DOI:10.1007/978-0-8176-4755-1.
* X. Li and J. Yong, *Necessary conditions for optimal control of distributed parameter systems*,
  SIAM J. Control Optim. 29 (1991), 895–908, DOI:10.1137/0329049.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Local-$C^1$ controlled vector fields and bounded-control reachability -/

section ReachabilityAPI

/-- An autonomous controlled vector field `f : E × V → E` is **jointly continuous and state-`C¹`**
if `f` is continuous on `E × V`, `x ↦ f (x, v)` is `C¹` on `E` for every `v : V`, and the partial
state Fréchet derivative `(x, v) ↦ D_x f (x, v)` is continuous on `E × V`. -/
@[expose]
def IsC1ControlField {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace V]
    (f : E × V → E) : Prop :=
  Continuous f ∧ (∀ v, ContDiff ℝ 1 (fun x ↦ f (x, v))) ∧
    Continuous (fun q : E × V ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1)

/-- Definitional unfolding of `PaperLib.Dynamics.IsC1ControlField`. -/
theorem isC1ControlField_def {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V] (f : E × V → E) :
    IsC1ControlField f =
      (Continuous f ∧ (∀ v, ContDiff ℝ 1 (fun x ↦ f (x, v))) ∧
        Continuous (fun q : E × V ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1)) := rfl

@[grind =]
theorem isC1ControlField_iff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V] (f : E × V → E) :
    IsC1ControlField f ↔
      Continuous f ∧ (∀ v, ContDiff ℝ 1 (fun x ↦ f (x, v))) ∧
        Continuous (fun q : E × V ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1) := Iff.rfl

/-- An **admissible bounded control-trajectory pair** `(u, x)` on `[0, t_f]` for `f : E × V → E`
with control constraint `Ω : Set V` and initial state `x₀ : E`: `x 0 = x₀`, `x` is absolutely
continuous on `[0, t_f]`, `u` is strongly measurable, `u t ∈ Ω` for all `t ∈ [0, t_f]`, `u` is
norm-bounded on `[0, t_f]`, and `HasDerivAt x (f (x t, u t)) t` holds for a.e. `t ∈ [0, t_f]`. -/
@[expose]
def IsAdmissibleBoundedControl {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] (f : E × V → E) (Ω : Set V) (x₀ : E) (t_f : ℝ)
    (u : ℝ → V) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 t_f ∧ StronglyMeasurable u ∧
    (∀ t ∈ Icc 0 t_f, u t ∈ Ω) ∧ (∃ B : ℝ, ∀ t ∈ Icc 0 t_f, ‖u t‖ ≤ B) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 t_f), HasDerivAt x (f (x t, u t)) t

/-- Definitional unfolding of `PaperLib.Dynamics.IsAdmissibleBoundedControl`. -/
theorem isAdmissibleBoundedControl_def {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] (f : E × V → E) (Ω : Set V) (x₀ : E) (t_f : ℝ)
    (u : ℝ → V) (x : ℝ → E) :
    IsAdmissibleBoundedControl f Ω x₀ t_f u x =
      (x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 t_f ∧ StronglyMeasurable u ∧
        (∀ t ∈ Icc 0 t_f, u t ∈ Ω) ∧ (∃ B : ℝ, ∀ t ∈ Icc 0 t_f, ‖u t‖ ≤ B) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 t_f), HasDerivAt x (f (x t, u t)) t) := rfl

@[grind =]
theorem isAdmissibleBoundedControl_iff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] (f : E × V → E) (Ω : Set V) (x₀ : E) (t_f : ℝ)
    (u : ℝ → V) (x : ℝ → E) :
    IsAdmissibleBoundedControl f Ω x₀ t_f u x ↔
      x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 t_f ∧ StronglyMeasurable u ∧
        (∀ t ∈ Icc 0 t_f, u t ∈ Ω) ∧ (∃ B : ℝ, ∀ t ∈ Icc 0 t_f, ‖u t‖ ≤ B) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 t_f), HasDerivAt x (f (x t, u t)) t := Iff.rfl

/-- The **bounded-control reachable set** at horizon `t_f` from `x₀` under `f` and control
constraint `Ω`: terminal states `x t_f` of admissible bounded control-trajectory pairs on
`[0, t_f]`. -/
@[expose]
def boundedControlReachableSet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] (f : E × V → E) (Ω : Set V) (x₀ : E) (t_f : ℝ) : Set E :=
  {y : E | ∃ u x, IsAdmissibleBoundedControl f Ω x₀ t_f u x ∧ x t_f = y}

/-- Definitional unfolding of `PaperLib.Dynamics.boundedControlReachableSet`. -/
theorem boundedControlReachableSet_def {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] (f : E × V → E) (Ω : Set V) (x₀ : E) (t_f : ℝ) :
    boundedControlReachableSet f Ω x₀ t_f =
      {y : E | ∃ u x, IsAdmissibleBoundedControl f Ω x₀ t_f u x ∧ x t_f = y} := rfl

@[grind =]
theorem mem_boundedControlReachableSet_iff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] {f : E × V → E} {Ω : Set V} {x₀ y : E} {t_f : ℝ} :
    y ∈ boundedControlReachableSet f Ω x₀ t_f ↔
      ∃ u x, IsAdmissibleBoundedControl f Ω x₀ t_f u x ∧ x t_f = y := Iff.rfl

/-- **Response uniqueness for admissible bounded controls.**
For a jointly continuous state-$C^1$ controlled vector field `f : E × V → E` between
finite-dimensional real normed spaces and `0 ≤ t_f`, any two admissible bounded control-trajectory
pairs from `x₀` whose controls agree almost everywhere on `[0, t_f]` have identical state
trajectories on `[0, t_f]`. -/
theorem eqOn_of_isAdmissibleBoundedControl {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E × V → E} {Ω : Set V} {x₀ : E} {t_f : ℝ} {u₁ u₂ : ℝ → V} {x₁ x₂ : ℝ → E}
    (hf : IsC1ControlField f) (ht_f : 0 ≤ t_f)
    (h₁ : IsAdmissibleBoundedControl f Ω x₀ t_f u₁ x₁)
    (h₂ : IsAdmissibleBoundedControl f Ω x₀ t_f u₂ x₂)
    (hu : u₁ =ᵐ[volume.restrict (Icc 0 t_f)] u₂) :
    EqOn x₁ x₂ (Icc 0 t_f) := by
  have hx₁_cont : ContinuousOn x₁ (Icc 0 t_f) :=
    h₁.2.1.continuousOn.mono (by rw [uIcc_of_le ht_f])
  have hx₂_cont : ContinuousOn x₂ (Icc 0 t_f) :=
    h₂.2.1.continuousOn.mono (by rw [uIcc_of_le ht_f])
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₁_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₂_cont
  obtain ⟨B₁, hB₁⟩ := h₁.2.2.2.2.1
  obtain ⟨B₂, hB₂⟩ := h₂.2.2.2.2.1
  let R : ℝ := max (max R₁ R₂) 0
  let B : ℝ := max (max B₁ B₂) 0
  have hx₁_ball : ∀ t ∈ Icc 0 t_f, x₁ t ∈ Metric.closedBall (0 : E) R := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hR₁ t ht).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))
  have hx₂_ball : ∀ t ∈ Icc 0 t_f, x₂ t ∈ Metric.closedBall (0 : E) R := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hR₂ t ht).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))
  have hu₁_ball : ∀ t ∈ Icc 0 t_f, u₁ t ∈ Metric.closedBall (0 : V) B := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hB₁ t ht).trans ((le_max_left B₁ B₂).trans (le_max_left _ 0))
  have hu₂_ball : ∀ t ∈ Icc 0 t_f, u₂ t ∈ Metric.closedBall (0 : V) B := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hB₂ t ht).trans ((le_max_right B₁ B₂).trans (le_max_left _ 0))
  have hK_cpt : IsCompact (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : V) B) :=
    (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : V) B)
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hf.1.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK_cpt.exists_bound_of_continuousOn hf.2.2.continuousOn
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right L₀ 0
  have hf_int : ∀ {u : ℝ → V} {x : ℝ → E}, ContinuousOn x (Icc 0 t_f) → StronglyMeasurable u →
      (∀ t ∈ Icc 0 t_f, x t ∈ Metric.closedBall (0 : E) R) →
      (∀ t ∈ Icc 0 t_f, u t ∈ Metric.closedBall (0 : V) B) →
      IntegrableOn (fun t ↦ f (x t, u t)) (Icc 0 t_f) := by
    intro u x hx_c hu_sm hx_b hu_b
    refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
      (hf.1.comp_aestronglyMeasurable
        ((hx_c.aestronglyMeasurable measurableSet_Icc).prodMk hu_sm.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hM₀ (x t, u t) ⟨hx_b t ht, hu_b t ht⟩).trans (le_max_left M₀ 0)
  have hint₁ := hf_int hx₁_cont h₁.2.2.1 hx₁_ball hu₁_ball
  have hint₂ := hf_int hx₂_cont h₂.2.2.1 hx₂_ball hu₂_ball
  have hsol₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht_f hint₁).mp ⟨h₁.2.1, h₁.2.2.2.2.2⟩
  have hsol₂ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht_f hint₂).mp ⟨h₂.2.1, h₂.2.2.2.2.2⟩
  have hsol₂' : ∀ t ∈ Icc 0 t_f, x₂ t = x₂ 0 + ∫ s in (0 : ℝ)..t, f (x₂ s, u₁ s) := fun t ht ↦ by
    rw [hsol₂ t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu] with s hs hst
    rw [hs (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst) |>.imp_right (·.trans ht.2))]
  have hlip : ∀ y₁ ∈ Metric.closedBall (0 : E) R, ∀ y₂ ∈ Metric.closedBall (0 : E) R,
      ∀ v ∈ Metric.closedBall (0 : V) B, ‖f (y₁, v) - f (y₂, v)‖ ≤ L * ‖y₁ - y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ v hv ↦
      (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hf.2.1 v).differentiable one_ne_zero y)
        (fun y hy ↦ (hL₀ (y, v) ⟨hy, hv⟩).trans (le_max_left L₀ 0)) hy₂ hy₁
  have hint₂' := hf_int hx₂_cont h₁.2.2.1 hx₂_ball hu₁_ball
  have hgr_in : ∀ t ∈ Icc 0 t_f,
      ‖x₁ t - x₂ t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, L * ‖x₁ s - x₂ s‖ := fun t ht ↦ by
    rw [zero_add, hsol₁ t ht, hsol₂' t ht, h₁.1, h₂.1, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hint₁.mono_set (Icc_subset_Icc_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hint₂'.mono_set (Icc_subset_Icc_right ht.2)))]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs ↦
        hlip _ (hx₁_ball s ⟨hs.1.le, hs.2.trans ht.2⟩) _ (hx₂_ball s ⟨hs.1.le, hs.2.trans ht.2⟩)
          _ (hu₁_ball s ⟨hs.1.le, hs.2.trans ht.2⟩))
      (((hx₁_cont.sub hx₂_cont).norm.const_mul L).intervalIntegrable_of_Icc ht_f |>.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht_f ▸ ht)))
  have hzero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hx₁_cont.sub hx₂_cont).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hL_nn) hgr_in
  intro t ht
  have ht0 := hzero t ht
  rw [Pi.sub_apply, zero_mul] at ht0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht0)

end ReachabilityAPI

/-! ### Smooth cubic Hermite radial cutoff -/

section RadialCutoff

private noncomputable def hermiteStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if s ≤ 1 then 1 - 3 * s ^ 2 + 2 * s ^ 3 else 0

private noncomputable def hermiteDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then -6 * s + 6 * s ^ 2 else 0

private lemma hermiteStep_nonneg (s : ℝ) : 0 ≤ hermiteStep s := by
  unfold hermiteStep
  split_ifs with h0 h1
  · exact zero_le_one
  · push Not at h0
    have hfac : 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    rw [hfac]; exact mul_nonneg (sq_nonneg _) (by linarith)
  · exact le_rfl

private lemma hermiteStep_le_one (s : ℝ) : hermiteStep s ≤ 1 := by
  unfold hermiteStep
  split_ifs with h0 h1
  · exact le_rfl
  · nlinarith [sq_nonneg s]
  · exact zero_le_one

private lemma hermiteStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : hermiteStep s = 1 :=
  ite_eq_left hs

private lemma hermiteStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteStep s = 0 := by
  unfold hermiteStep
  rw [ite_eq_right (by linarith)]
  split_ifs with h1
  · have heq : s = 1 := le_antisymm h1 hs; subst heq; norm_num
  · rfl

private lemma continuous_hermiteDeriv : Continuous hermiteDeriv := by
  unfold hermiteDeriv
  refine continuous_const.if_le ?_ continuous_id continuous_const
    (fun s hs ↦ by simp [hs])
  exact ((continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_id.pow 2))).if_le continuous_const continuous_id
    continuous_const (fun s hs ↦ by rw [hs]; norm_num)

private lemma hasDerivAt_hermiteStep (s : ℝ) : HasDerivAt hermiteStep (hermiteDeriv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (hermiteDeriv s) s := by
      simp only [hermiteDeriv, ite_eq_left hs0.le]
      exact hasDerivAt_const s 1
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs0] with t ht
    exact hermiteStep_of_nonpos ht.le
  · simp only [hermiteDeriv, le_refl, ↓reduceIte]
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min (c / 3) 1 by positivity)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    simp only [hermiteStep_of_nonpos le_rfl, sub_zero, smul_zero, Real.norm_eq_abs]
    by_cases ht0 : t ≤ 0
    · rw [hermiteStep_of_nonpos ht0, sub_self, abs_zero]; positivity
    · push Not at ht0
      have ht1 : t ≤ 1 := by linarith [abs_of_pos ht0, ht.trans_le (min_le_right _ _)]
      have htc : t < c / 3 := by linarith [abs_of_pos ht0, ht.trans_le (min_le_left _ _)]
      unfold hermiteStep
      rw [ite_eq_right (not_le.mpr ht0), ite_eq_left ht1]
      have heq : 1 - 3 * t ^ 2 + 2 * t ^ 3 - 1 = -(t ^ 2 * (3 - 2 * t)) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (by linarith),
        abs_of_pos ht0]
      nlinarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hmem : Ioo 0 1 ∈ 𝓝 s := Ioo_mem_nhds hs0 hs1
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) (-6 * s + 6 * s ^ 2) s := by
        have hd := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).const_mul 3)).add
          ((hasDerivAt_pow 3 s).const_mul 2)
        exact hd.congr_deriv (by ring)
      simp only [hermiteDeriv, ite_eq_right (not_le.mpr hs0), ite_eq_left hs1.le]
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with t ht
      unfold hermiteStep
      rw [ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2.le]
    · simp only [hermiteDeriv, show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte]
      rw [show (-6 : ℝ) * 1 + 6 * 1 ^ 2 = 0 by norm_num, hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (show 0 < min (c / 3) 1 by positivity)]
        with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      simp only [hermiteStep_of_one_le le_rfl, sub_zero, smul_zero, Real.norm_eq_abs]
      by_cases ht1 : 1 ≤ t
      · rw [hermiteStep_of_one_le ht1, abs_zero]; positivity
      · push Not at ht1
        have hlt1 : |t - 1| < 1 := ht.trans_le (min_le_right _ _)
        have ht0 : 0 < t := by linarith [neg_abs_le (t - 1)]
        have htc : 1 - t < c / 3 := by
          have habs := ht.trans_le (min_le_left _ _)
          rw [abs_of_neg (sub_neg.mpr ht1), neg_sub] at habs; exact habs
        unfold hermiteStep
        rw [ite_eq_right (not_le.mpr ht0), ite_eq_left ht1.le]
        have heq : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
        rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith),
          abs_of_neg (sub_neg.mpr ht1), neg_sub]
        nlinarith [1 - t]
    · simp only [hermiteDeriv, ite_eq_right (by linarith : ¬s ≤ 0), ite_eq_right (not_le.mpr hs1)]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with t ht
      exact hermiteStep_of_one_le ht.le

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hermiteDeriv s),
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp continuous_hermiteDeriv,
    fun s ↦ (hasDerivAt_hermiteStep s).hasFDerivAt⟩

private noncomputable def radialCutoff {E : Type*} [NormedAddCommGroup E]
    (R : ℝ) (x : E) : ℝ :=
  hermiteStep ((‖x‖ ^ 2 - R ^ 2) / (2 * R + 1))

private lemma radialCutoff_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    0 ≤ radialCutoff R x :=
  hermiteStep_nonneg _

private lemma radialCutoff_le_one {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    radialCutoff R x ≤ 1 :=
  hermiteStep_le_one _

private lemma radialCutoff_eq_one_of_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 ≤ R) {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) :
    radialCutoff R x = 1 := by
  rw [mem_closedBall_zero_iff] at hx
  refine hermiteStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
  nlinarith [norm_nonneg x]

private lemma radialCutoff_eq_zero_of_notMem_closedBall {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 ≤ R) {x : E} (hx : x ∉ Metric.closedBall (0 : E) (R + 1)) :
    radialCutoff R x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  refine hermiteStep_of_one_le ((one_le_div (by linarith)).mpr ?_)
  nlinarith [norm_nonneg x]

private lemma contDiff_radialCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) : ContDiff ℝ 1 (radialCutoff (E := E) R) := by
  have heq : radialCutoff (E := E) R =
      fun x : E ↦ hermiteStep ((inner ℝ x x - R ^ 2) / (2 * R + 1)) := by
    ext x; simp only [radialCutoff, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_hermiteStep.comp
    (((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const (2 * R + 1))

private lemma exists_isRegularControlField_radialCutoff {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E × V → E} (hf : IsC1ControlField f) {R : ℝ} (hR : 0 ≤ R)
    {K : Set V} (hK : Bornology.IsBounded K) :
    ∃ M L : ℝ,
      IsRegularControlField (fun q : E × K ↦ radialCutoff R q.1 • f (q.1, (q.2 : V))) M L := by
  let φ : E → ℝ := radialCutoff R
  have hφ : ContDiff ℝ 1 φ := contDiff_radialCutoff R
  have hfd_eq : ∀ (x : E) (v : V), fderiv ℝ (fun y ↦ φ y • f (y, v)) x =
      φ x • fderiv ℝ (fun y ↦ f (y, v)) x + (fderiv ℝ φ x).smulRight (f (x, v)) := fun x v ↦
    (((hφ.differentiable one_ne_zero x).hasFDerivAt).smul
      (((hf.2.1 v).differentiable one_ne_zero x).hasFDerivAt)).fderiv
  have hfd_cont : Continuous (fun q : E × V ↦ fderiv ℝ (fun y ↦ φ y • f (y, q.2)) q.1) := by
    have heq : (fun q : E × V ↦ fderiv ℝ (fun y ↦ φ y • f (y, q.2)) q.1) =
        fun q : E × V ↦ φ q.1 • fderiv ℝ (fun y ↦ f (y, q.2)) q.1 +
          (fderiv ℝ φ q.1).smulRight (f q) := by ext q : 1; exact hfd_eq q.1 q.2
    rw [heq]
    exact ((hφ.continuous.comp continuous_fst).smul hf.2.2).add
      ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp₂
        ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst) hf.1)
  have hS_cpt : IsCompact (Metric.closedBall (0 : E) (R + 1) ×ˢ closure K) :=
    (isCompact_closedBall (0 : E) (R + 1)).prod hK.isCompact_closure
  obtain ⟨M₀, hM₀⟩ := hS_cpt.exists_bound_of_continuousOn
    ((hφ.continuous.comp continuous_fst).smul hf.1).continuousOn
  obtain ⟨L₀, hL₀⟩ := hS_cpt.exists_bound_of_continuousOn hfd_cont.continuousOn
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  refine ⟨M, L, le_max_right _ _, le_max_right _ _,
    ((hφ.continuous.comp continuous_fst).smul
      (hf.1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))),
    fun v ↦ by dsimp only; exact hφ.smul (hf.2.1 (v : V)),
    hfd_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun x v ↦ ?_, fun x v ↦ ?_⟩
  · dsimp only
    by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
    · exact (hM₀ (x, (v : V)) ⟨hx, subset_closure v.2⟩).trans (le_max_left M₀ 0)
    · rw [radialCutoff_eq_zero_of_notMem_closedBall hR hx, zero_smul, norm_zero]
      exact le_max_right M₀ 0
  · dsimp only
    by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
    · exact (hL₀ (x, (v : V)) ⟨hx, subset_closure v.2⟩).trans (le_max_left L₀ 0)
    · have hev : (fun y ↦ φ y • f (y, (v : V))) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        simp only [φ, radialCutoff_eq_zero_of_notMem_closedBall hR hy, zero_smul]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right L₀ 0

end RadialCutoff

/-! ### Shared terminal-norm differentiation and Ekeland needle-variation helpers -/

section VariationalHelpers

private lemma hasFDerivAt_norm_sub {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {q₀ z : G} (hr : 0 < ‖q₀ - z‖) :
    let p_b : G := -(‖q₀ - z‖⁻¹ • (q₀ - z))
    HasFDerivAt (fun q : G ↦ ‖q - z‖) (-(innerSL ℝ p_b)) q₀ := by
  intro p_b
  let r : ℝ := ‖q₀ - z‖
  have hsub : HasFDerivAt (fun q : G ↦ q - z) (ContinuousLinearMap.id ℝ G) q₀ :=
    (hasFDerivAt_id q₀).sub_const z
  have hsq : HasFDerivAt (fun q : G ↦ inner ℝ (q - z) (q - z))
      ((2 : ℝ) • innerSL ℝ (q₀ - z)) q₀ := by
    refine (hsub.inner ℝ hsub).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm]
    ring
  have hne_sq : inner ℝ (q₀ - z) (q₀ - z) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos hr).ne'
  have hsqrt := (Real.hasDerivAt_sqrt hne_sq).comp_hasFDerivAt q₀ hsq
  have hfun : (fun q : G ↦ Real.sqrt (inner ℝ (q - z) (q - z))) = fun q : G ↦ ‖q - z‖ := by
    ext q; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [Function.comp_def] at hsqrt
  rw [← hfun]
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  have hr_sqrt : Real.sqrt (inner ℝ (q₀ - z) (q₀ - z)) = r := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hr.le]
  simp only [smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, hr_sqrt, p_b, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]
  ring

private lemma needle_variation_bound_of_ekeland_terminal
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {U : Type*} [TopologicalSpace U] {g : G × U → G} {M L a b δ : ℝ}
    (hab : a ≤ b) (hg : IsRegularControlField g M L) (hδ : 0 < δ)
    {x₀ z : G} {u : EkelandControl a b U}
    (hr : 0 < ‖controlTraj hg hab x₀ u b - z‖)
    {p : ℝ → G} (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = -(‖controlTraj hg hab x₀ u b - z‖⁻¹ • (controlTraj hg hab x₀ u b - z)) +
        ∫ s in t..b, (controlJacobian hg hab x₀ u s).adjoint (p s))
    (hEk : ∀ u' : EkelandControl a b U,
      ‖controlTraj hg hab x₀ u b - z‖ ≤
        ‖controlTraj hg hab x₀ u' b - z‖ + δ * dist u' u) :
    ∀ᵐ τ ∂volume.restrict (Icc a b), ∀ v : U,
      inner ℝ (p τ)
        (g (controlTraj hg hab x₀ u τ, v) - g (controlTraj hg hab x₀ u τ, u.rep τ)) ≤ δ := by
  set x := controlTraj hg hab x₀ u
  let p_b : G := -(‖x b - z‖⁻¹ • (x b - z))
  let F : G → ℝ := fun q ↦ ‖q - z‖
  have hF_deriv : HasFDerivAt F (-(innerSL ℝ p_b)) (x b) := hasFDerivAt_norm_sub hr
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_forall_tendsto_inner_needle_variation hg hab x₀ p_b u hp_cont hp_sol]
    with τ hτ v
  let q : ℝ → G := fun ε ↦ controlTraj hg hab x₀ (u.needle τ ε v) b
  let C : ℝ := 2 * M * Real.exp (L * (b - a))
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖q ε - x b‖ ≤ C * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h2 := norm_controlTraj_sub_le hg hab x₀ x₀ (u.needle τ ε v) u b (right_mem_Icc.mpr hab)
    rw [sub_self, norm_zero, zero_add] at h2
    have hdn : dist (u.needle τ ε v) u ≤ ε :=
      (u.dist_needle_le τ ε v).trans_eq (max_eq_left (le_of_lt hε))
    exact h2.trans (by
      calc 2 * M * dist (u.needle τ ε v) u * Real.exp (L * (b - a))
        _ ≤ 2 * M * ε * Real.exp (L * (b - a)) := by gcongr; linarith [hg.nonneg_bound]
        _ = C * ε := by dsimp only [C]; ring)
  have hbigO : (fun ε : ℝ ↦ q ε - x b) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbd] with ε hε hq
    rw [Real.norm_of_nonneg (le_of_lt hε)]; exact hq
  have hqt : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (x b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [id_eq, mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C)
  have hrem : Tendsto (fun ε : ℝ ↦
      ε⁻¹ * (F (q ε) - F (x b)) - ε⁻¹ * (-(innerSL ℝ p_b)) (q ε - x b))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (((hF_deriv.isLittleO.comp_tendsto hqt).trans_isBigO hbigO).tendsto_div_nhds_zero).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    dsimp only [Function.comp_def]; ring
  have hlin : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (-(innerSL ℝ p_b)) (q ε - x b))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(inner ℝ (p τ) (g (x τ, v) - g (x τ, u.rep τ))))) := by
    refine (hτ v).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [neg_apply, innerSL_apply_apply, mul_neg]; rfl
  have hF_tend : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (F (q ε) - F (x b)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(inner ℝ (p τ) (g (x τ, v) - g (x τ, u.rep τ))))) := by
    simpa only [zero_add, sub_add_cancel] using hrem.add hlin
  have hge : -δ ≤ -(inner ℝ (p τ) (g (x τ, v) - g (x τ, u.rep τ))) := by
    refine ge_of_tendsto hF_tend ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hdn : dist (u.needle τ ε v) u ≤ ε :=
      (u.dist_needle_le τ ε v).trans_eq (max_eq_left (le_of_lt hε))
    have h1 : -(δ * ε) ≤ F (q ε) - F (x b) := by
      linarith [hEk (u.needle τ ε v), mul_le_mul_of_nonneg_left hdn hδ.le]
    exact (le_of_eq (by field_simp [ne_of_gt hε])).trans
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hε)))
  linarith

private lemma ae_eventually_eq_of_dist_le_pow_two {U : Type*} [TopologicalSpace U] {a b : ℝ}
    {u : ℕ → EkelandControl a b U} {u_bar : EkelandControl a b U}
    (hdist : ∀ n, dist (u n) u_bar ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᶠ n in atTop, (u n).rep t = u_bar.rep t := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let A : ℕ → Set ℝ := fun n ↦ {t | (u n).rep t ≠ u_bar.rep t}
  have hfin : ∀ s : Set ℝ, μ s ≠ ⊤ := fun s ↦
    ((measure_mono (subset_univ s)).trans_lt
      (by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top)).ne
  have hμA : ∀ n, μ (A n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (hfin (A n))]
    exact (ENNReal.ofReal_le_ofReal (hdist n)).trans_eq (by
      rw [ENNReal.ofReal_pow (by positivity), one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])
  have hsum : ∑' n, μ (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.mpr (by norm_num))
      (tsum_le_tsum hμA)
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) (MeasureTheory.measure_limsup_atTop_eq_zero hsum)
  rw [mem_ofPred_eq, eventually_atTop] at ht; push Not at ht
  simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  intro m; obtain ⟨n, hn, hne⟩ := ht m; exact ⟨n, hn, hne⟩

private lemma tendsto_adjoint_fixed_initial
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {U : Type*} [TopologicalSpace U] {g : G × U → G} {M L a b : ℝ}
    (hab : a ≤ b) (hg : IsRegularControlField g M L)
    (x₀ : G) {u : ℕ → EkelandControl a b U} {u_bar : EkelandControl a b U}
    {p_seq : ℕ → ℝ → G} {p : ℝ → G}
    (hu : Tendsto u atTop (𝓝 u_bar))
    (hae_u : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᶠ n in atTop, (u n).rep t = u_bar.rep t)
    (hp_seq_cont : ∀ n, ContinuousOn (p_seq n) (Icc a b))
    (hp_seq_sol : ∀ n, ∀ t ∈ Icc a b, p_seq n t = p_seq n b +
      ∫ s in t..b, (controlJacobian hg hab x₀ (u n) s).adjoint (p_seq n s))
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p b + ∫ s in t..b, (controlJacobian hg hab x₀ u_bar s).adjoint (p s))
    (hpb : Tendsto (fun n ↦ p_seq n b) atTop (𝓝 (p b))) :
    ∀ t ∈ Icc a b, Tendsto (fun n ↦ p_seq n t) atTop (𝓝 (p t)) := by
  let A_bar := controlJacobian hg hab x₀ u_bar
  let A_seq : ℕ → ℝ → G →L[ℝ] G := fun n ↦ controlJacobian hg hab x₀ (u n)
  let r : ℕ → ℝ → ℝ := fun n s ↦ ‖(A_seq n s).adjoint (p s) - (A_bar s).adjoint (p s)‖
  obtain ⟨Kp, hKp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let K : ℝ := max Kp 0
  have hp_bd : ∀ s ∈ Icc a b, ‖p s‖ ≤ K := fun s hs ↦ (hKp s hs).trans (le_max_left Kp 0)
  have hr_meas : ∀ n, AEStronglyMeasurable (r n) (volume.restrict (Icc a b)) := fun n ↦ by
    have hcar1 := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hg hab x₀ (u n))
      (integrableOn_norm_controlJacobian hg hab x₀ (u n)) (integrableOn_zero (μ := volume))
    have hcar2 := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hg hab x₀ u_bar)
      (integrableOn_norm_controlJacobian hg hab x₀ u_bar) (integrableOn_zero (μ := volume))
    have h1 : AEStronglyMeasurable (fun s ↦ (A_seq n s).adjoint (p s))
        (volume.restrict (Icc a b)) :=
      (hcar1.integrableOn_comp hp_cont).aestronglyMeasurable.neg.congr
        (Eventually.of_forall fun s ↦ by simp [A_seq])
    have h2 : AEStronglyMeasurable (fun s ↦ (A_bar s).adjoint (p s))
        (volume.restrict (Icc a b)) :=
      (hcar2.integrableOn_comp hp_cont).aestronglyMeasurable.neg.congr
        (Eventually.of_forall fun s ↦ by simp [A_bar])
    exact (h1.sub h2).norm
  have hr_dom : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), ‖r n s‖ ≤ 2 * L * K := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖(A_seq n s).adjoint (p s)‖ ≤ L * K :=
      ((A_seq n s).adjoint.le_opNorm (p s)).trans (mul_le_mul
        (by rw [LinearIsometryEquiv.norm_map]; exact norm_controlJacobian_le hg hab x₀ (u n) s)
        (hp_bd s hs) (norm_nonneg _) hg.nonneg_lip)
    have h2 : ‖(A_bar s).adjoint (p s)‖ ≤ L * K :=
      ((A_bar s).adjoint.le_opNorm (p s)).trans (mul_le_mul
        (by rw [LinearIsometryEquiv.norm_map]; exact norm_controlJacobian_le hg hab x₀ u_bar s)
        (hp_bd s hs) (norm_nonneg _) hg.nonneg_lip)
    linarith [norm_sub_le ((A_seq n s).adjoint (p s)) ((A_bar s).adjoint (p s))]
  have hr_ae : ∀ᵐ s ∂volume.restrict (Icc a b), Tendsto (fun n ↦ r n s) atTop (𝓝 0) := by
    filter_upwards [hae_u, ae_restrict_mem measurableSet_Icc] with s hs_u hs
    have hx_tend : Tendsto (fun n ↦ controlTraj hg hab x₀ (u n) s) atTop
        (𝓝 (controlTraj hg hab x₀ u_bar s)) :=
      ((continuous_controlTraj_eval hg hab hs).tendsto (x₀, u_bar)).comp
        (tendsto_const_nhds.prodMk_nhds hu)
    have hA_tend : Tendsto (fun n ↦ A_seq n s) atTop (𝓝 (A_bar s)) := by
      refine ((hg.continuous_fderiv.tendsto (controlTraj hg hab x₀ u_bar s, u_bar.rep s)).comp
        (hx_tend.prodMk_nhds tendsto_const_nhds)).congr' ?_
      filter_upwards [hs_u] with n hn
      simp only [Function.comp_def, A_seq, controlJacobian_def, hn]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      ((((ContinuousLinearMap.apply ℝ G (p s)).continuous.comp
        ContinuousLinearMap.adjoint.continuous).tendsto (A_bar s)).comp hA_tend)
  have hint_zero : Tendsto (fun n ↦ ∫ s in Icc a b, r n s) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * L * K) hr_meas
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) hr_dom hr_ae
  have hbound : ∀ n, ∀ t ∈ Icc a b,
      ‖p_seq n t - p t‖ ≤ (‖p_seq n b - p b‖ + ∫ s in Icc a b, r n s) * Real.exp (L * (b - a)) := by
    intro n t ht
    have hcar_n := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hg hab x₀ (u n))
      (integrableOn_norm_controlJacobian hg hab x₀ (u n)) (integrableOn_zero (μ := volume))
    have hcar_bar := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hg hab x₀ u_bar)
      (integrableOn_norm_controlJacobian hg hab x₀ u_bar) (integrableOn_zero (μ := volume))
    have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral
      (f₁ := fun s q ↦ -(A_seq n s).adjoint q - 0) (f₂ := fun s q ↦ -(A_bar s).adjoint q - 0)
      hcar_n (hp_seq_cont n) hp_cont (hcar_bar.integrableOn_comp hp_cont)
      (fun τ hτ ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_seq_sol n τ hτ)
      (fun τ hτ ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_sol τ hτ) t ht
    have hr_int : IntegrableOn (r n) (Icc a b) :=
      (integrableOn_const (C := 2 * L * K) (hs := measure_Icc_lt_top.ne)).mono'
        (hr_meas n) (hr_dom n)
    have hsub_int : (∫ s in t..b, ‖-(A_seq n s).adjoint (p s) - 0 -
        (-(A_bar s).adjoint (p s) - 0)‖) ≤ ∫ s in Icc a b, r n s := by
      have heq : (fun s ↦ ‖-(A_seq n s).adjoint (p s) - 0 - (-(A_bar s).adjoint (p s) - 0)‖) =
          r n := by ext s; simp only [r, sub_zero, neg_sub_neg, norm_sub_rev]
      rw [heq, intervalIntegral.integral_of_le ht.2]
      exact setIntegral_mono_set hr_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩)
    have hexp_le : Real.exp (∫ s in t..b, ‖A_seq n s‖) ≤ Real.exp (L * (b - a)) := by
      refine Real.exp_le_exp.mpr ?_
      have hint_L : (∫ s in t..b, ‖A_seq n s‖) ≤ ∫ _ in t..b, L :=
        intervalIntegral.integral_mono_on ht.2
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
            ((integrableOn_norm_controlJacobian hg hab x₀ (u n)).mono_set
              (Icc_subset_Icc_left ht.1)))
          intervalIntegrable_const (fun s _ ↦ norm_controlJacobian_le hg hab x₀ (u n) s)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_L
      exact hint_L.trans (by nlinarith [hg.nonneg_lip, ht.1])
    exact hgr.trans (mul_le_mul (add_le_add le_rfl hsub_int) hexp_le (Real.exp_nonneg _)
      (add_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)))
  intro t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound n t ht) ?_
  simpa only [add_zero, zero_mul] using
    ((tendsto_iff_norm_sub_tendsto_zero.mp hpb).add hint_zero).mul_const (Real.exp (L * (b - a)))

end VariationalHelpers

/-! ### Lee–Markus Euclidean Reachability-Boundary Maximum Principle -/

section LeeMarkusBoundaryPMP

private lemma exists_adjoint_on_bounded_slice {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E × V → E} (hf : IsC1ControlField f) {Ω : Set V} {x₀ : E} {t_f : ℝ} (ht_f : 0 < t_f)
    {u_star : ℝ → V} {x_star : ℝ → E}
    (hadm : IsAdmissibleBoundedControl f Ω x₀ t_f u_star x_star)
    (hbd : x_star t_f ∈ frontier (boundedControlReachableSet f Ω x₀ t_f))
    {R B₀ N : ℝ} (hR_ge : 2 ≤ R) (hx_star_le : ∀ t ∈ Icc 0 t_f, ‖x_star t‖ ≤ R - 2)
    (hB₀ : ∀ t ∈ Icc 0 t_f, ‖u_star t‖ ≤ B₀) (hN : B₀ ≤ N) :
    ∃ p : ℝ → E,
      ‖p t_f‖ = 1 ∧
      ContinuousOn p (Icc 0 t_f) ∧
      (∀ t ∈ Icc 0 t_f, p t = p t_f +
        ∫ s in t..t_f, ((fderiv ℝ (fun y ↦ f (y, u_star s)) (x_star s)).adjoint (p s))) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 t_f), ∀ v ∈ Ω ∩ Metric.closedBall (0 : V) N,
        inner ℝ (p t) (f (x_star t, v)) ≤ inner ℝ (p t) (f (x_star t, u_star t)) := by
  classical
  have hR_nn : 0 ≤ R := by linarith
  let K : Set V := Ω ∩ Metric.closedBall (0 : V) N
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset inter_subset_right
  obtain ⟨M', L', hf_cut⟩ := exists_isRegularControlField_radialCutoff hf hR_nn hK_bdd
  have hu_mem_K : ∀ t ∈ Icc 0 t_f, u_star t ∈ K := fun t ht ↦
    ⟨hadm.2.2.2.1 t ht, mem_closedBall_zero_iff.mpr ((hB₀ t ht).trans hN)⟩
  let u₀ : K := ⟨u_star 0, hu_mem_K 0 ⟨le_rfl, ht_f.le⟩⟩
  let u_lift : ℝ → K := fun t ↦ if ht : t ∈ Icc 0 t_f then ⟨u_star t, hu_mem_K t ht⟩ else u₀
  have hu_lift_sm : StronglyMeasurable u_lift := by
    let mV : MeasurableSpace V := borel V
    have hbV : BorelSpace V := ⟨rfl⟩
    let u_val : ℝ → V := fun t ↦ if t ∈ Icc 0 t_f then u_star t else (u₀ : V)
    have hu_val_m : Measurable u_val :=
      Measurable.ite measurableSet_Icc hadm.2.2.1.measurable measurable_const
    have hu_val_K : ∀ t, u_val t ∈ K := fun t ↦ by
      dsimp only [u_val]; split_ifs with ht; exacts [hu_mem_K t ht, u₀.2]
    have hsub_m : Measurable (fun t ↦ (⟨u_val t, hu_val_K t⟩ : K)) := hu_val_m.subtype_mk
    have heq_lift : (fun t ↦ (⟨u_val t, hu_val_K t⟩ : K)) = u_lift := by
      ext1 t; dsimp only [u_val, u_lift]; split_ifs <;> rfl
    exact heq_lift ▸ hsub_m.stronglyMeasurable
  let u_star_ek : EkelandControl 0 t_f K :=
    EkelandControl.mk u_lift hu_lift_sm.aestronglyMeasurable
  have hu_rep_ae : (fun t ↦ (u_star_ek.rep t : V)) =ᵐ[volume.restrict (Icc 0 t_f)] u_star := by
    filter_upwards [EkelandControl.rep_mk_ae (a := 0) (b := t_f) u_lift
      hu_lift_sm.aestronglyMeasurable, ae_restrict_mem measurableSet_Icc] with t ht hmem
    rw [ht]; simp only [u_lift, dite_eq_left hmem]
  have hx_star_cont : ContinuousOn x_star (Icc 0 t_f) :=
    hadm.2.1.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  have hx_star_eq : EqOn x_star (controlTraj hf_cut ht_f.le x₀ u_star_ek) (Icc 0 t_f) := by
    have hint : IntegrableOn (fun t ↦ f (x_star t, u_star t)) (Icc 0 t_f) := by
      have hcut_int := (hf_cut.isCaratheodoryLipschitzOn_control ht_f.le
        u_star_ek.aestronglyMeasurable_rep).integrableOn_comp hx_star_cont
      refine hcut_int.congr_fun_ae ?_
      filter_upwards [hu_rep_ae, ae_restrict_mem measurableSet_Icc] with t htu ht
      rw [htu, radialCutoff_eq_one_of_mem_closedBall hR_nn
        (mem_closedBall_zero_iff.mpr ((hx_star_le t ht).trans (by linarith))), one_smul]
    have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht_f.le hint).mp ⟨hadm.2.1, hadm.2.2.2.2.2⟩
    refine eqOn_controlTraj_of_eq_add_intervalIntegral hf_cut ht_f.le hx_star_cont fun t ht ↦ ?_
    rw [hsol t ht, hadm.1]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_rep_ae] with s hs hst
    have hs_mem : s ∈ Icc 0 t_f :=
      Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst) |>.imp_right (·.trans ht.2)
    rw [← hs hs_mem, radialCutoff_eq_one_of_mem_closedBall hR_nn
      (mem_closedBall_zero_iff.mpr ((hx_star_le s hs_mem).trans (by linarith))), one_smul]
  let D_lip : ℝ := (2 * M' + 1) * Real.exp (L' * t_f)
  have hD_pos : 0 < D_lip := mul_pos (by linarith [hf_cut.nonneg_bound]) (Real.exp_pos _)
  let r₀ : ℝ := 1 / (2 * D_lip)
  have hr₀_pos : 0 < r₀ := by positivity
  have hreach_of_dist : ∀ u : EkelandControl 0 t_f K, dist u u_star_ek ≤ r₀ →
      controlTraj hf_cut ht_f.le x₀ u t_f ∈ boundedControlReachableSet f Ω x₀ t_f := by
    intro u hdist
    let x_u := controlTraj hf_cut ht_f.le x₀ u
    have hxu_ball : ∀ t ∈ Icc 0 t_f, ‖x_u t‖ ≤ R - 1 := fun t ht ↦ by
      have hsub := norm_controlTraj_sub_le hf_cut ht_f.le x₀ x₀ u u_star_ek t ht
      rw [sub_self, norm_zero, zero_add, sub_zero, ← hx_star_eq ht] at hsub
      have h1 : 2 * M' * dist u u_star_ek * Real.exp (L' * t_f) ≤ D_lip * r₀ := by
        calc 2 * M' * dist u u_star_ek * Real.exp (L' * t_f)
          _ ≤ (2 * M' + 1) * r₀ * Real.exp (L' * t_f) := by
              gcongr
              · linarith [hf_cut.nonneg_bound]
              · linarith
          _ = D_lip * r₀ := by dsimp only [D_lip]; ring
      have h2 : D_lip * r₀ = 1 / 2 := by dsimp only [r₀]; field_simp [hD_pos.ne']
      linarith [norm_sub_norm_le (x_u t) (x_star t), hx_star_le t ht]
    refine ⟨fun t ↦ (u.rep t : V), x_u, ⟨controlTraj_initial hf_cut ht_f.le x₀ u,
      absolutelyContinuousOnInterval_controlTraj hf_cut ht_f.le x₀ u,
      continuous_subtype_val.comp_stronglyMeasurable u.stronglyMeasurable_rep,
      fun t _ ↦ (u.rep t).2.1, ⟨N, fun t _ ↦ mem_closedBall_zero_iff.mp (u.rep t).2.2⟩, ?_⟩, rfl⟩
    filter_upwards [ae_hasDerivAt_controlTraj hf_cut ht_f.le x₀ u,
      ae_restrict_mem measurableSet_Icc] with t hderiv ht
    rwa [radialCutoff_eq_one_of_mem_closedBall hR_nn
      (mem_closedBall_zero_iff.mpr ((hxu_ball t ht).trans (by linarith))), one_smul] at hderiv
  let δ : ℕ → ℝ := fun m ↦ min (r₀ / 2) (1 / ((m : ℝ) + 1))
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ lt_min (by positivity) (by positivity)
  have h_ek_step : ∀ m : ℕ, ∃ (u_m : EkelandControl 0 t_f K) (p_m : ℝ → E),
      dist u_m u_star_ek ≤ δ m ∧ ‖p_m t_f‖ = 1 ∧
      AbsolutelyContinuousOnInterval p_m 0 t_f ∧
      (∀ t ∈ Icc 0 t_f, p_m t = p_m t_f +
        ∫ s in t..t_f, (controlJacobian hf_cut ht_f.le x₀ u_m s).adjoint (p_m s)) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t_f), ∀ v : K,
        inner ℝ (p_m τ)
          (radialCutoff R (controlTraj hf_cut ht_f.le x₀ u_m τ) •
            f (controlTraj hf_cut ht_f.le x₀ u_m τ, (v : V)) -
           radialCutoff R (controlTraj hf_cut ht_f.le x₀ u_m τ) •
            f (controlTraj hf_cut ht_f.le x₀ u_m τ, (u_m.rep τ : V))) ≤ δ m := by
    intro m
    have hnot_sub :
        ¬(Metric.ball (x_star t_f) ((δ m) ^ 2) ⊆ boundedControlReachableSet f Ω x₀ t_f) :=
      fun hsub ↦ hbd.2 (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (Metric.ball_mem_nhds _ (sq_pos_of_pos (hδ_pos m))) hsub))
    obtain ⟨z_m, hz_ball, hz_not_mem⟩ := not_subset.mp hnot_sub
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz_ball
    let J : EkelandControl 0 t_f K → ℝ := fun u ↦ ‖controlTraj hf_cut ht_f.le x₀ u t_f - z_m‖
    have hJ_cont : Continuous J :=
      (((continuous_controlTraj_eval hf_cut ht_f.le (right_mem_Icc.mpr ht_f.le)).comp
        (continuous_const.prodMk continuous_id)).sub continuous_const).norm
    have hJ_bdd : BddBelow (range J) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨u_m, hEk_le, hEk_min⟩ :=
      hJ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hJ_bdd
        (hδ_pos m) u_star_ek
    have hEk_all : ∀ u', J u_m ≤ J u' + δ m * dist u' u_m := fun u' ↦ by
      by_cases hu' : u' = u_m
      · rw [hu', dist_self, mul_zero, add_zero]
      · exact (hEk_min u' hu').le
    have hJ_star : J u_star_ek < (δ m) ^ 2 := by
      dsimp only [J]; rwa [← hx_star_eq (right_mem_Icc.mpr ht_f.le)]
    have hdist_le : dist u_m u_star_ek ≤ δ m := by
      nlinarith [hEk_le, hJ_star, norm_nonneg (controlTraj hf_cut ht_f.le x₀ u_m t_f - z_m),
        hδ_pos m]
    have hxm_mem : controlTraj hf_cut ht_f.le x₀ u_m t_f ∈ boundedControlReachableSet f Ω x₀ t_f :=
      hreach_of_dist u_m (hdist_le.trans ((min_le_left _ _).trans (by linarith)))
    have hrm_pos : 0 < ‖controlTraj hf_cut ht_f.le x₀ u_m t_f - z_m‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz_not_mem (heq ▸ hxm_mem))
    let p_bm : E := -(‖controlTraj hf_cut ht_f.le x₀ u_m t_f - z_m‖⁻¹ •
      (controlTraj hf_cut ht_f.le x₀ u_m t_f - z_m))
    have hpbm_norm : ‖p_bm‖ = 1 := by
      dsimp only [p_bm]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrm_pos.le),
        inv_mul_cancel₀ hrm_pos.ne']
    obtain ⟨p_m, hp_ac, hpb_eq, hp_sol, _, _⟩ :=
      existsUnique_controlAdjoint hf_cut ht_f.le x₀ u_m p_bm
    have hp_cont : ContinuousOn p_m (Icc 0 t_f) :=
      hp_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
    have hneedle := needle_variation_bound_of_ekeland_terminal ht_f.le hf_cut (hδ_pos m)
      hrm_pos hp_cont hp_sol hEk_all
    exact ⟨u_m, p_m, hdist_le, by rw [hpb_eq]; exact hpbm_norm, hp_ac,
      fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht, hneedle⟩
  choose u_s p_s hu_d hpb_norm hp_ac_s hp_sol_s hneedle_s using h_ek_step
  obtain ⟨p_b, hp_b_sph, σ, hσ_mono, hσ_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq fun m ↦ mem_sphere_zero_iff_norm.mpr (hpb_norm m)
  have hpow2 : StrictMono (fun n : ℕ ↦ 2 ^ n) :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  let κ : ℕ → ℕ := fun n ↦ σ (2 ^ n)
  have hδ_pow : ∀ n, δ (κ n) ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    refine (min_le_right _ _).trans ?_
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (κ n : ℝ) := by exact_mod_cast hσ_mono.id_le (2 ^ n)
    push_cast at h1; linarith
  have hδ_tend : Tendsto (fun n ↦ δ (κ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hδ_pos (κ n)).le) hδ_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hu_tend : Tendsto (fun n ↦ u_s (κ n)) atTop (𝓝 u_star_ek) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hu_d (κ n)) hδ_tend)
  have hae_u : ∀ᵐ t ∂volume.restrict (Icc 0 t_f),
      ∀ᶠ n in atTop, (u_s (κ n)).rep t = u_star_ek.rep t :=
    ae_eventually_eq_of_dist_le_pow_two fun n ↦ (hu_d (κ n)).trans (hδ_pow n)
  obtain ⟨p, hp_ac, hpb_eq, hp_sol, _, _⟩ :=
    existsUnique_controlAdjoint hf_cut ht_f.le x₀ u_star_ek p_b
  have hp_cont : ContinuousOn p (Icc 0 t_f) :=
    hp_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  have hpb_tend : Tendsto (fun n ↦ p_s (κ n) t_f) atTop (𝓝 (p t_f)) := by
    rw [hpb_eq]; exact hσ_tend.comp hpow2.tendsto_atTop
  have hp_tend : ∀ t ∈ Icc 0 t_f, Tendsto (fun n ↦ p_s (κ n) t) atTop (𝓝 (p t)) :=
    tendsto_adjoint_fixed_initial ht_f.le hf_cut x₀ hu_tend hae_u
      (fun n ↦ (hp_ac_s (κ n)).continuousOn.mono (by rw [uIcc_of_le ht_f.le]))
      (fun n ↦ hp_sol_s (κ n)) hp_cont (fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht) hpb_tend
  have hjac_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t_f),
      controlJacobian hf_cut ht_f.le x₀ u_star_ek s =
        fderiv ℝ (fun y ↦ f (y, u_star s)) (x_star s) := by
    filter_upwards [hu_rep_ae, ae_restrict_mem measurableSet_Icc] with s hsu hs
    rw [controlJacobian_def, ← hx_star_eq hs]
    dsimp only
    rw [hsu]
    have hlt_R : ‖x_star s‖ < R := by linarith [hx_star_le s hs]
    have hev : (fun y ↦ radialCutoff R y • f (y, u_star s)) =ᶠ[𝓝 (x_star s)]
        fun y ↦ f (y, u_star s) := by
      filter_upwards [Metric.ball_mem_nhds (x_star s) (sub_pos.mpr hlt_R)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy_le : ‖y‖ ≤ R := by linarith [norm_sub_norm_le y (x_star s)]
      rw [radialCutoff_eq_one_of_mem_closedBall hR_nn (mem_closedBall_zero_iff.mpr hy_le), one_smul]
    exact hev.fderiv_eq
  refine ⟨p, by rw [hpb_eq]; exact mem_sphere_zero_iff_norm.mp hp_b_sph, hp_cont,
    fun t ht ↦ ?_, ?_⟩
  · rw [hp_sol t ht, hpb_eq]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hjac_ae] with s hs hst
    rw [hs (Ioc_subset_Icc_self (uIoc_of_le ht.2 ▸ hst) |>.imp_left ht.1.trans)]
  · filter_upwards [ae_all_iff.mpr fun n ↦ hneedle_s (κ n), hae_u, hu_rep_ae,
      ae_restrict_mem measurableSet_Icc] with t ht_ineq ht_u htu ht v hv
    let v_K : K := ⟨v, hv⟩
    have hxt : Tendsto (fun n ↦ controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t) atTop
        (𝓝 (x_star t)) := by
      rw [hx_star_eq ht]
      exact ((continuous_controlTraj_eval hf_cut ht_f.le ht).tendsto (x₀, u_star_ek)).comp
        (tendsto_const_nhds.prodMk_nhds hu_tend)
    have hcut_one : radialCutoff R (x_star t) = 1 :=
      radialCutoff_eq_one_of_mem_closedBall hR_nn
        (mem_closedBall_zero_iff.mpr ((hx_star_le t ht).trans (by linarith)))
    have hfv : Tendsto (fun n ↦ radialCutoff R (controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t) •
        f (controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t, v)) atTop
        (𝓝 (f (x_star t, v))) := by
      have h1 := (((contDiff_radialCutoff R).continuous.tendsto (x_star t)).comp hxt).smul
        ((hf.1.tendsto (x_star t, v)).comp (hxt.prodMk_nhds tendsto_const_nhds))
      simpa only [Function.comp_def, hcut_one, one_smul] using h1
    have hfu : Tendsto (fun n ↦ radialCutoff R (controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t) •
        f (controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t, ((u_s (κ n)).rep t : V))) atTop
        (𝓝 (f (x_star t, u_star t))) := by
      have hbase : Tendsto (fun n ↦ radialCutoff R (controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t) •
          f (controlTraj hf_cut ht_f.le x₀ (u_s (κ n)) t, u_star t)) atTop
          (𝓝 (f (x_star t, u_star t))) := by
        have h1 := (((contDiff_radialCutoff R).continuous.tendsto (x_star t)).comp hxt).smul
          ((hf.1.tendsto (x_star t, u_star t)).comp (hxt.prodMk_nhds tendsto_const_nhds))
        simpa only [Function.comp_def, hcut_one, one_smul] using h1
      refine hbase.congr' ?_
      filter_upwards [ht_u] with n hn
      simp only [hn, htu]
    have hle : inner ℝ (p t) (f (x_star t, v) - f (x_star t, u_star t)) ≤ 0 :=
      le_of_tendsto_of_tendsto' ((hp_tend t ht).inner (hfv.sub hfu)) hδ_tend
        fun n ↦ ht_ineq n v_K
    rw [inner_sub_right] at hle; linarith

/-- **Lee–Markus Euclidean Reachability-Boundary Maximum Principle**
(Lee & Markus 1967, Ch. 4, §4.2, Theorem 1).
Let `f : E × V → E` be a jointly continuous state-$C^1$ autonomous controlled vector field between
finite-dimensional real spaces (`E` an inner product space, `V` a normed space), `Ω : Set V` an
arbitrary control constraint set, `x₀ : E`, and `0 < t_f`. If an admissible bounded
control-trajectory pair `(u_star, x_star)` steers `x₀` to
`x_star t_f ∈ frontier (boundedControlReachableSet f Ω x₀ t_f)`, then there exists an absolutely
continuous backward adjoint curve `p : ℝ → E` on `[0, t_f]` with `‖p t_f‖ = 1` solving
`p'(t) = -(D_x f(x_star t, u_star t))^* p(t)` almost everywhere on `[0, t_f]` and maximizing
`v ↦ ⟪p t, f(x_star t, v)⟫` over all `v ∈ Ω` at `u_star t` almost everywhere on `[0, t_f]`. -/
theorem exists_adjoint_of_mem_frontier_reachableSet {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E × V → E} (hf : IsC1ControlField f) {Ω : Set V} {x₀ : E} {t_f : ℝ} (ht_f : 0 < t_f)
    {u_star : ℝ → V} {x_star : ℝ → E}
    (hadm : IsAdmissibleBoundedControl f Ω x₀ t_f u_star x_star)
    (hbd : x_star t_f ∈ frontier (boundedControlReachableSet f Ω x₀ t_f)) :
    ∃ p : ℝ → E,
      ‖p t_f‖ = 1 ∧
      AbsolutelyContinuousOnInterval p 0 t_f ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 t_f),
        HasDerivAt p (-((fderiv ℝ (fun y ↦ f (y, u_star t)) (x_star t)).adjoint (p t))) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 t_f), ∀ v ∈ Ω,
        inner ℝ (p t) (f (x_star t, v)) ≤ inner ℝ (p t) (f (x_star t, u_star t)) := by
  have hx_star_cont : ContinuousOn x_star (Icc 0 t_f) :=
    hadm.2.1.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_star_cont
  obtain ⟨B_raw, hB_raw⟩ := hadm.2.2.2.2.1
  let R : ℝ := max R₀ 0 + 2
  let B₀ : ℝ := max B_raw 0
  have hR_ge : 2 ≤ R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  have hx_star_le : ∀ t ∈ Icc 0 t_f, ‖x_star t‖ ≤ R - 2 := fun t ht ↦ by
    dsimp only [R]; linarith [hR₀ t ht, le_max_left R₀ 0]
  have hB₀ : ∀ t ∈ Icc 0 t_f, ‖u_star t‖ ≤ B₀ := fun t ht ↦
    (hB_raw t ht).trans (le_max_left B_raw 0)
  let A_star : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun y ↦ f (y, u_star t)) (x_star t)
  have hA_meas : AEStronglyMeasurable A_star (volume.restrict (Icc 0 t_f)) :=
    hf.2.2.comp_aestronglyMeasurable
      ((hx_star_cont.aestronglyMeasurable measurableSet_Icc).prodMk
        hadm.2.2.1.aestronglyMeasurable)
  have hA_int : IntegrableOn (fun t ↦ ‖A_star t‖) (Icc 0 t_f) := by
    have hcpt : IsCompact (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : V) B₀) :=
      (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : V) B₀)
    obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn hf.2.2.continuousOn
    refine (integrableOn_const (C := max L₀ 0) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hL₀ (x_star t, u_star t)
      ⟨mem_closedBall_zero_iff.mpr ((hx_star_le t ht).trans (by linarith)),
       mem_closedBall_zero_iff.mpr (hB₀ t ht)⟩).trans (le_max_left L₀ 0)
  choose p_j hp_j_norm hp_j_cont hp_j_sol hp_j_max using fun j : ℕ ↦
    exists_adjoint_on_bounded_slice hf ht_f hadm hbd hR_ge hx_star_le hB₀
      (show B₀ ≤ B₀ + (j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
  obtain ⟨p_b, hp_b_sph, σ, hσ_mono, hσ_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq fun j ↦ mem_sphere_zero_iff_norm.mpr (hp_j_norm j)
  obtain ⟨p, hp_ac, hpb_eq, hp_int, hp_deriv, _⟩ :=
    ODE.existsUnique_backwardAdjointSol ht_f.le hA_meas hA_int (integrableOn_zero (μ := volume)) p_b
  have hp_cont : ContinuousOn p (Icc 0 t_f) :=
    hp_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  have hp_sol : ∀ t ∈ Icc 0 t_f, p t = p t_f + ∫ s in t..t_f, (A_star s).adjoint (p s) :=
    fun t ht ↦ by rw [hpb_eq]; simpa only [Pi.zero_apply, add_zero] using hp_int t ht
  have hcar_adj := ODE.isCaratheodoryLipschitzOn_neg_adjoint ht_f.le hA_meas hA_int
    (integrableOn_zero (μ := volume))
  have hp_tend : ∀ t ∈ Icc 0 t_f, Tendsto (fun k ↦ p_j (σ k) t) atTop (𝓝 (p t)) := by
    have hint_A_le : ∀ t ∈ Icc 0 t_f,
        (∫ s in t..t_f, ‖A_star s‖) ≤ ∫ s in (0 : ℝ)..t_f, ‖A_star s‖ := fun t ht ↦ by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht_f.le]
      exact setIntegral_mono_set (hA_int.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2⟩)
    intro t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpb_lim : Tendsto (fun k ↦ ‖p_j (σ k) t_f - p t_f‖ *
        Real.exp (∫ s in (0 : ℝ)..t_f, ‖A_star s‖)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ‖p_j (σ k) t_f - p t_f‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hpb_eq ▸ hσ_tend)
      simpa only [zero_mul] using h0.mul_const (Real.exp (∫ s in (0 : ℝ)..t_f, ‖A_star s‖))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpb_lim
    have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral
      (f₁ := fun s q ↦ -(A_star s).adjoint q - 0) (f₂ := fun s q ↦ -(A_star s).adjoint q - 0)
      hcar_adj (hp_j_cont (σ k)) hp_cont (hcar_adj.integrableOn_comp hp_cont)
      (fun τ hτ ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_j_sol (σ k) τ hτ)
      (fun τ hτ ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_sol τ hτ) t ht
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at hgr
    exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_A_le t ht))
      (norm_nonneg _))
  refine ⟨p, by rw [hpb_eq]; exact mem_sphere_zero_iff_norm.mp hp_b_sph, hp_ac,
    hp_deriv.mono fun t ht ↦ by simpa only [A_star, Pi.zero_apply, sub_zero] using ht, ?_⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ hp_j_max (σ k),
    ae_restrict_mem measurableSet_Icc] with t ht_max ht v hv
  obtain ⟨m, hm⟩ := exists_nat_ge (‖v‖ - B₀)
  refine le_of_tendsto_of_tendsto ((hp_tend t ht).inner tendsto_const_nhds)
    ((hp_tend t ht).inner tendsto_const_nhds) (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
  refine ht_max k v ⟨hv, mem_closedBall_zero_iff.mpr ?_⟩
  have hmk : (m : ℝ) ≤ (σ k : ℝ) := by exact_mod_cast hk.trans (hσ_mono.id_le k)
  linarith

end LeeMarkusBoundaryPMP

/-! ### Sphere-Bundle Reachability-Boundary Maximum Principle -/

section SphereBundleBoundaryPMP

private lemma withLp_norm_sq_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (w : WithLp 2 (E × F)) :
    ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- **Sphere-Bundle Reachability-Boundary Maximum Principle.**
For a regular controlled vector field `g` on `WithLp 2 (E × F)` (`E`, `F` finite-dimensional real
inner product spaces, `U` a pseudometrizable control space, `0 < t_f`) whose trajectories from
`(x₀, y₀)` (`y₀ ∈ Metric.sphere (0 : F) 1`) satisfy terminal sphere invariance `‖y(t_f)‖ = 1`, any
Ekeland control `u_star` whose terminal pair `(x_*(t_f), y_*(t_f))` lies on the frontier of the
sphere-bundle reachable set in `E × Metric.sphere (0 : F) 1` admits an absolutely continuous
backward adjoint `p : ℝ → WithLp 2 (E × F)` on `[0, t_f]` satisfying `‖p t_f‖ = 1`, terminal sphere
tangency `⟪(p t_f)_2, y_*(t_f)⟫ = 0`, the backward adjoint integral equation, and almost-everywhere
Hamiltonian maximization over `U` on `[0, t_f]`. -/
theorem exists_sphere_adjoint_of_mem_frontier {E F U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace U] [PseudoMetrizableSpace U]
    {g : (WithLp 2 (E × F)) × U → WithLp 2 (E × F)} {M L t_f : ℝ}
    (ht_f : 0 < t_f) (hg : IsRegularControlField g M L)
    (x₀ : E) (y₀ : Metric.sphere (0 : F) 1)
    (hsphere_inv : ∀ u : EkelandControl 0 t_f U,
      ‖(WithLp.ofLp (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u t_f)).2‖ = 1)
    (u_star : EkelandControl 0 t_f U)
    (hbd : ((WithLp.ofLp (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u_star t_f)).1,
        (⟨(WithLp.ofLp (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u_star t_f)).2,
          mem_sphere_zero_iff_norm.mpr (hsphere_inv u_star)⟩ : Metric.sphere (0 : F) 1)) ∈
      frontier (range (fun u : EkelandControl 0 t_f U ↦
        ((WithLp.ofLp (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u t_f)).1,
          (⟨(WithLp.ofLp (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u t_f)).2,
            mem_sphere_zero_iff_norm.mpr (hsphere_inv u)⟩ : Metric.sphere (0 : F) 1))))) :
    ∃ p : ℝ → WithLp 2 (E × F),
      ‖p t_f‖ = 1 ∧
      inner ℝ (WithLp.ofLp (p t_f)).2
        (WithLp.ofLp (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u_star t_f)).2 = 0 ∧
      AbsolutelyContinuousOnInterval p 0 t_f ∧
      (∀ t ∈ Icc 0 t_f, p t = p t_f +
        ∫ s in t..t_f,
          (controlJacobian hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u_star s).adjoint (p s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 t_f), ∀ v : U,
        inner ℝ (p t)
          (g (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u_star t, v)) ≤
        inner ℝ (p t)
          (g (controlTraj hg ht_f.le (WithLp.toLp 2 (x₀, (y₀ : F))) u_star t, u_star.rep t)) := by
  let W := WithLp 2 (E × F)
  have hW_fin : FiniteDimensional ℝ W :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toLinearEquiv.finiteDimensional
  let q₀ : W := WithLp.toLp 2 (x₀, (y₀ : F))
  let π_end : EkelandControl 0 t_f U → E × Metric.sphere (0 : F) 1 := fun u ↦
    ((WithLp.ofLp (controlTraj hg ht_f.le q₀ u t_f)).1,
      ⟨(WithLp.ofLp (controlTraj hg ht_f.le q₀ u t_f)).2,
        mem_sphere_zero_iff_norm.mpr (hsphere_inv u)⟩)
  let S_dir : Set (E × Metric.sphere (0 : F) 1) := range π_end
  let embed : E × Metric.sphere (0 : F) 1 → W := fun z ↦ WithLp.toLp 2 (z.1, (z.2 : F))
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have h_ek_step : ∀ k : ℕ, ∃ (u_k : EkelandControl 0 t_f U) (p_k : ℝ → W),
      dist u_k u_star ≤ δ k ∧ ‖p_k t_f‖ = 1 ∧
      |inner ℝ (WithLp.ofLp (p_k t_f)).2 (WithLp.ofLp (controlTraj hg ht_f.le q₀ u_k t_f)).2| ≤
        (1 / 2) * (δ k) ^ 2 ∧
      AbsolutelyContinuousOnInterval p_k 0 t_f ∧
      (∀ t ∈ Icc 0 t_f, p_k t = p_k t_f +
        ∫ s in t..t_f, (controlJacobian hg ht_f.le q₀ u_k s).adjoint (p_k s)) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t_f), ∀ v : U,
        inner ℝ (p_k τ)
          (g (controlTraj hg ht_f.le q₀ u_k τ, v) -
            g (controlTraj hg ht_f.le q₀ u_k τ, u_k.rep τ)) ≤ δ k := by
    intro k
    have hr_ball : 0 < (δ k) ^ 2 / 2 := by positivity
    have hnot_sub : ¬(Metric.ball (π_end u_star) ((δ k) ^ 2 / 2) ⊆ S_dir) :=
      fun hsub ↦ hbd.2 (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (Metric.ball_mem_nhds _ hr_ball) hsub))
    obtain ⟨z_k, hz_ball, hz_not_mem⟩ := not_subset.mp hnot_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz_ball
    have hdist_star : ‖controlTraj hg ht_f.le q₀ u_star t_f - embed z_k‖ < (δ k) ^ 2 := by
      have hd1 : ‖(WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).1 - z_k.1‖ <
          (δ k) ^ 2 / 2 := by
        have h := hz_ball.1; rw [dist_comm, dist_eq_norm] at h; exact h
      have hd2 : ‖(WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).2 - (z_k.2 : F)‖ <
          (δ k) ^ 2 / 2 := by
        have h := hz_ball.2; rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at h; exact h
      have hsq : ‖controlTraj hg ht_f.le q₀ u_star t_f - embed z_k‖ ^ 2 < ((δ k) ^ 2) ^ 2 := by
        rw [withLp_norm_sq_eq]
        change ‖(WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).1 - z_k.1‖ ^ 2 +
          ‖(WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).2 - (z_k.2 : F)‖ ^ 2 < _
        nlinarith [norm_nonneg ((WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).1 - z_k.1),
          norm_nonneg ((WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).2 - (z_k.2 : F)),
          sq_pos_of_pos (hδ_pos k)]
      nlinarith [norm_nonneg (controlTraj hg ht_f.le q₀ u_star t_f - embed z_k),
        sq_pos_of_pos (hδ_pos k)]
    let J : EkelandControl 0 t_f U → ℝ := fun u ↦ ‖controlTraj hg ht_f.le q₀ u t_f - embed z_k‖
    have hJ_cont : Continuous J :=
      (((continuous_controlTraj_eval hg ht_f.le (right_mem_Icc.mpr ht_f.le)).comp
        (continuous_const.prodMk continuous_id)).sub continuous_const).norm
    have hJ_pos : ∀ u, 0 < J u := fun u ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
      refine hz_not_mem ⟨u, Prod.ext ?_ (Subtype.ext ?_)⟩
      · have h1 := congrArg (fun w : W ↦ (WithLp.ofLp w).1) heq
        exact h1
      · have h2 := congrArg (fun w : W ↦ (WithLp.ofLp w).2) heq
        exact h2)
    have hJ_bdd : BddBelow (range J) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨u_k, hEk_le, hEk_min⟩ :=
      hJ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hJ_bdd
        (hδ_pos k) u_star
    have hEk_all : ∀ u', J u_k ≤ J u' + δ k * dist u' u_k := fun u' ↦ by
      by_cases hu' : u' = u_k
      · rw [hu', dist_self, mul_zero, add_zero]
      · exact (hEk_min u' hu').le
    have hr_k_pos : 0 < J u_k := hJ_pos u_k
    have hr_k_le : J u_k ≤ (δ k) ^ 2 := by
      linarith [hEk_le, hdist_star, mul_nonneg (hδ_pos k).le (dist_nonneg (x := u_k) (y := u_star))]
    have hdist_le : dist u_k u_star ≤ δ k := by nlinarith [hEk_le, hdist_star, hr_k_pos, hδ_pos k]
    let q_k : W := controlTraj hg ht_f.le q₀ u_k t_f
    let r_k : ℝ := J u_k
    let p_bk : W := -(r_k⁻¹ • (q_k - embed z_k))
    have hpbk_norm : ‖p_bk‖ = 1 := by
      dsimp only [p_bk, r_k, J]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_k_pos.le),
        inv_mul_cancel₀ hr_k_pos.ne']
    have htang : |inner ℝ (WithLp.ofLp p_bk).2 (WithLp.ofLp q_k).2| ≤ (1 / 2) * (δ k) ^ 2 := by
      let y_k : F := (WithLp.ofLp q_k).2
      let e_k : F := (z_k.2 : F)
      have hy_norm : ‖y_k‖ = 1 := hsphere_inv u_k
      have he_norm : ‖e_k‖ = 1 := mem_sphere_zero_iff_norm.mp z_k.2.2
      have hsub_sq : ‖y_k - e_k‖ ^ 2 = 2 * inner ℝ (y_k - e_k) y_k := by
        rw [norm_sub_sq_real, hy_norm, he_norm, inner_sub_left, real_inner_self_eq_norm_sq,
          hy_norm, real_inner_comm e_k y_k]
        ring
      have hsub_le_r : ‖y_k - e_k‖ ^ 2 ≤ r_k ^ 2 := by
        have h1 : r_k ^ 2 = ‖(WithLp.ofLp q_k).1 - z_k.1‖ ^ 2 + ‖y_k - e_k‖ ^ 2 :=
          withLp_norm_sq_eq (q_k - embed z_k)
        nlinarith [sq_nonneg ‖(WithLp.ofLp q_k).1 - z_k.1‖]
      have hin_nn : 0 ≤ inner ℝ (y_k - e_k) y_k := by nlinarith [sq_nonneg ‖y_k - e_k‖, hsub_sq]
      have hin_le : inner ℝ (y_k - e_k) y_k ≤ (1 / 2) * r_k ^ 2 := by linarith [hsub_sq, hsub_le_r]
      have hp2 : (WithLp.ofLp p_bk).2 = -(r_k⁻¹ • (y_k - e_k)) := rfl
      rw [hp2, inner_neg_left, inner_smul_left, RCLike.conj_to_real, abs_neg, abs_mul,
        abs_of_pos (inv_pos.mpr hr_k_pos), abs_of_nonneg hin_nn]
      calc r_k⁻¹ * inner ℝ (y_k - e_k) y_k
        _ ≤ r_k⁻¹ * ((1 / 2) * r_k ^ 2) :=
            mul_le_mul_of_nonneg_left hin_le (inv_nonneg.mpr hr_k_pos.le)
        _ = (1 / 2) * r_k := by field_simp [hr_k_pos.ne']
        _ ≤ (1 / 2) * (δ k) ^ 2 := by linarith
    obtain ⟨p_k, hp_ac, hpb_eq, hp_sol, _, _⟩ :=
      existsUnique_controlAdjoint hg ht_f.le q₀ u_k p_bk
    have hp_cont : ContinuousOn p_k (Icc 0 t_f) :=
      hp_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
    have hneedle := needle_variation_bound_of_ekeland_terminal ht_f.le hg (hδ_pos k)
      hr_k_pos hp_cont hp_sol hEk_all
    exact ⟨u_k, p_k, hdist_le, by rw [hpb_eq]; exact hpbk_norm,
      by rw [hpb_eq]; exact htang, hp_ac, fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht, hneedle⟩
  choose u_s p_s hu_d hpb_norm htang_s hp_ac_s hp_sol_s hneedle_s using h_ek_step
  obtain ⟨p_b, hp_b_sph, σ, hσ_mono, hσ_tend⟩ :=
    (isCompact_sphere (0 : W) 1).tendsto_subseq fun k ↦ mem_sphere_zero_iff_norm.mpr (hpb_norm k)
  have hpow2 : StrictMono (fun n : ℕ ↦ 2 ^ n) :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  let κ : ℕ → ℕ := fun n ↦ σ (2 ^ n)
  have hδ_pow : ∀ n, δ (κ n) ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [δ]; rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (κ n : ℝ) := by exact_mod_cast hσ_mono.id_le (2 ^ n)
    push_cast at h1; linarith
  have hδ_tend : Tendsto (fun n ↦ δ (κ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hδ_pos (κ n)).le) hδ_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hu_tend : Tendsto (fun n ↦ u_s (κ n)) atTop (𝓝 u_star) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hu_d (κ n)) hδ_tend)
  have hae_u : ∀ᵐ t ∂volume.restrict (Icc 0 t_f),
      ∀ᶠ n in atTop, (u_s (κ n)).rep t = u_star.rep t :=
    ae_eventually_eq_of_dist_le_pow_two fun n ↦ (hu_d (κ n)).trans (hδ_pow n)
  obtain ⟨p, hp_ac, hpb_eq, hp_sol, _, _⟩ :=
    existsUnique_controlAdjoint hg ht_f.le q₀ u_star p_b
  have hp_cont : ContinuousOn p (Icc 0 t_f) :=
    hp_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  have hpb_tend : Tendsto (fun n ↦ p_s (κ n) t_f) atTop (𝓝 (p t_f)) := by
    rw [hpb_eq]; exact hσ_tend.comp hpow2.tendsto_atTop
  have hp_tend : ∀ t ∈ Icc 0 t_f, Tendsto (fun n ↦ p_s (κ n) t) atTop (𝓝 (p t)) :=
    tendsto_adjoint_fixed_initial ht_f.le hg q₀ hu_tend hae_u
      (fun n ↦ (hp_ac_s (κ n)).continuousOn.mono (by rw [uIcc_of_le ht_f.le]))
      (fun n ↦ hp_sol_s (κ n)) hp_cont (fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht) hpb_tend
  have htang_lim : inner ℝ (WithLp.ofLp (p t_f)).2
      (WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).2 = 0 := by
    have hsnd_cont : Continuous (fun w : W ↦ (WithLp.ofLp w).2) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous
    have hp2_tend : Tendsto (fun n ↦ (WithLp.ofLp (p_s (κ n) t_f)).2) atTop
        (𝓝 (WithLp.ofLp (p t_f)).2) :=
      (hsnd_cont.tendsto (p t_f)).comp hpb_tend
    have hy_tend : Tendsto (fun n ↦ (WithLp.ofLp (controlTraj hg ht_f.le q₀ (u_s (κ n)) t_f)).2)
        atTop (𝓝 (WithLp.ofLp (controlTraj hg ht_f.le q₀ u_star t_f)).2) :=
      (hsnd_cont.tendsto _).comp
        (((continuous_controlTraj_eval hg ht_f.le (right_mem_Icc.mpr ht_f.le)).tendsto
          (q₀, u_star)).comp (tendsto_const_nhds.prodMk_nhds hu_tend))
    have hzero : Tendsto (fun n ↦ inner ℝ (WithLp.ofLp (p_s (κ n) t_f)).2
        (WithLp.ofLp (controlTraj hg ht_f.le q₀ (u_s (κ n)) t_f)).2) atTop (𝓝 0) := by
      have hbd_lim : Tendsto (fun n ↦ (1 / 2 : ℝ) * (δ (κ n)) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero, mul_zero] using (hδ_tend.pow 2).const_mul (1 / 2 : ℝ)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by rw [Real.norm_eq_abs]; exact htang_s (κ n)) hbd_lim)
    exact tendsto_nhds_unique (hp2_tend.inner hy_tend) hzero
  have hmax : ∀ᵐ t ∂volume.restrict (Icc 0 t_f), ∀ v : U,
      inner ℝ (p t) (g (controlTraj hg ht_f.le q₀ u_star t, v)) ≤
        inner ℝ (p t) (g (controlTraj hg ht_f.le q₀ u_star t, u_star.rep t)) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ hneedle_s (κ n), hae_u,
      ae_restrict_mem measurableSet_Icc] with t ht_ineq ht_u ht v
    have hqt : Tendsto (fun n ↦ controlTraj hg ht_f.le q₀ (u_s (κ n)) t) atTop
        (𝓝 (controlTraj hg ht_f.le q₀ u_star t)) :=
      ((continuous_controlTraj_eval hg ht_f.le ht).tendsto (q₀, u_star)).comp
        (tendsto_const_nhds.prodMk_nhds hu_tend)
    have hgv : Tendsto (fun n ↦ g (controlTraj hg ht_f.le q₀ (u_s (κ n)) t, v)) atTop
        (𝓝 (g (controlTraj hg ht_f.le q₀ u_star t, v))) :=
      (hg.continuous.tendsto _).comp (hqt.prodMk_nhds tendsto_const_nhds)
    have hgu : Tendsto (fun n ↦ g (controlTraj hg ht_f.le q₀ (u_s (κ n)) t, (u_s (κ n)).rep t))
        atTop (𝓝 (g (controlTraj hg ht_f.le q₀ u_star t, u_star.rep t))) := by
      refine ((hg.continuous.tendsto _).comp (hqt.prodMk_nhds tendsto_const_nhds)).congr' ?_
      filter_upwards [ht_u] with n hn; simp only [Function.comp_def, hn]
    have hle : inner ℝ (p t)
        (g (controlTraj hg ht_f.le q₀ u_star t, v) -
          g (controlTraj hg ht_f.le q₀ u_star t, u_star.rep t)) ≤ 0 :=
      le_of_tendsto_of_tendsto' ((hp_tend t ht).inner (hgv.sub hgu)) hδ_tend fun n ↦ ht_ineq n v
    rw [inner_sub_right] at hle; linarith
  exact ⟨p, by rw [hpb_eq]; exact mem_sphere_zero_iff_norm.mp hp_b_sph, htang_lim, hp_ac,
    fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht, hmax⟩

end SphereBundleBoundaryPMP

/-! ### Positive and negative scalar integrator witnesses -/

section Witnesses

private lemma isC1ControlField_scalar_integrator :
    IsC1ControlField (fun q : ℝ × ℝ ↦ q.2) := by
  refine ⟨continuous_snd, fun _ ↦ contDiff_const, ?_⟩
  have heq : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun _ : ℝ ↦ q.2) q.1) = 0 := by
    ext q : 1; exact fderiv_const_apply q.2
  rw [heq]; exact continuous_const

/-- **Scalar integrator reachable set:** for `x' = u` on `[0, 1]` from `x(0) = 0` with control
constraint `Ω = [-1, 1]`, the bounded-control reachable set at `t_f = 1` equals `[-1, 1]`. -/
theorem reachableSet_integrator_eq_Icc :
    boundedControlReachableSet (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1 = Icc (-1 : ℝ) 1 := by
  ext y; constructor
  · rintro ⟨u, x, ⟨hx0, hx_ac, hu_sm, hu_mem, _, hderiv⟩, rfl⟩
    have hu_int : IntegrableOn u (Icc 0 1) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hu_sm.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [Real.norm_eq_abs, abs_le]; exact hu_mem t ht)
    have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hu_int).mp ⟨hx_ac, hderiv⟩ 1 (right_mem_Icc.mpr zero_le_one)
    rw [hx0, zero_add] at hsol; rw [hsol]
    have hu_iv : IntervalIntegrable u volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu_int
    constructor
    · have hle := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hu_iv
        (fun s hs ↦ (hu_mem s hs).1)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_one]
        using hle
    · have hle := intervalIntegral.integral_mono_on zero_le_one hu_iv intervalIntegrable_const
        (fun s hs ↦ (hu_mem s hs).2)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hle
  · intro hy
    have hylip : LipschitzWith ‖y‖₊ (fun t : ℝ ↦ y * t) :=
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
    refine ⟨fun _ ↦ y, fun t ↦ y * t, ⟨mul_zero y,
      hylip.lipschitzOnWith.absolutelyContinuousOnInterval, stronglyMeasurable_const,
      fun _ _ ↦ hy, ⟨1, fun _ _ ↦ by rw [Real.norm_eq_abs, abs_le]; exact hy⟩,
      Eventually.of_forall fun t ↦ ((hasDerivAt_id t).const_mul y).congr_deriv (mul_one y)⟩,
      mul_one y⟩

/-- **Positive frontier witness on `ℝ`:** for `f(x, u) = u` on `[0, 1]` with `Ω = [-1, 1]` and
`x₀ = 0`, the constant control `u_star ≡ 1` steers `0` to
`1 ∈ frontier (boundedControlReachableSet ...)`, and
`PaperLib.Dynamics.exists_adjoint_of_mem_frontier_reachableSet` yields the unique normalized
adjoint `p ≡ 1` on `[0, 1]`. -/
private theorem exists_adjoint_integrator_frontier_witness :
    (1 : ℝ) ∈ frontier (boundedControlReachableSet (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1) ∧
    ∃ p : ℝ → ℝ,
      ‖p 1‖ = 1 ∧
      AbsolutelyContinuousOnInterval p 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt p 0 t) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ v ∈ Icc (-1 : ℝ) 1, p t * v ≤ p t * 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, p t = 1 := by
  have hfront :
      (1 : ℝ) ∈
        frontier (boundedControlReachableSet (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1) := by
    rw [reachableSet_integrator_eq_Icc, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Or.inr rfl
  have hadm : IsAdmissibleBoundedControl (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1
      (fun _ ↦ 1) id :=
    ⟨rfl, LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
      stronglyMeasurable_const, fun _ _ ↦ ⟨by norm_num, le_rfl⟩,
      ⟨1, fun _ _ ↦ by norm_num⟩, Eventually.of_forall fun t ↦ hasDerivAt_id t⟩
  obtain ⟨p, hp1_norm, hp_ac, hp_deriv, hp_max⟩ :=
    exists_adjoint_of_mem_frontier_reachableSet isC1ControlField_scalar_integrator zero_lt_one
      hadm hfront
  have hp_deriv0 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt p 0 t :=
    hp_deriv.mono fun t ht ↦ by
      rwa [fderiv_const_apply (1 : ℝ), map_zero, zero_apply, neg_zero] at ht
  have hp_const : ∀ t ∈ Icc (0 : ℝ) 1, p t = p 1 := fun t ht ↦ by
    have h :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        zero_le_one (integrableOn_zero (μ := volume))).mp ⟨hp_ac, hp_deriv0⟩ t ht
    simpa only [intervalIntegral.integral_zero, sub_zero] using h
  have hne : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by
    intro h0
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 1)) h0
    simp [Real.volume_Icc] at h1⟩
  have hp_max' : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      t ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∈ Icc (-1 : ℝ) 1, p t * v ≤ p t * 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hp_max] with t ht hmax
    refine ⟨ht, fun v hv ↦ ?_⟩
    have h := hmax v hv
    simp only [RCLike.inner_apply, RCLike.conj_to_real] at h
    linarith
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hp_max'.exists
  have hp1_nn : 0 ≤ p 1 := by
    have h := ht₀_max (-1) ⟨le_rfl, by norm_num⟩
    rw [hp_const t₀ ht₀_mem] at h; linarith
  have hp1_eq : p 1 = 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp1_nn] at hp1_norm; exact hp1_norm
  exact ⟨hfront, p, by rw [hp1_eq, norm_one], hp_ac, hp_deriv0,
    hp_max'.mono fun _ h ↦ h.2, fun t ht ↦ (hp_const t ht).trans hp1_eq⟩

/-- **Negative interior witness on `ℝ`:** the tent control
`u_tent t = if t ≤ 1 / 2 then 1 else -1` with trajectory
`x_tent t = if t ≤ 1 / 2 then t else 1 - t` is an admissible bounded control reaching the interior
point `0 ∈ interior (boundedControlReachableSet ...)` at `t_f = 1`, and **no** absolutely
continuous curve
`p : ℝ → ℝ` on `[0, 1]` with `‖p 1‖ = 1` and `HasDerivAt p 0 t` a.e. on `[0, 1]` maximizes
`v ↦ p t * v` over `[-1, 1]` at `u_tent t` a.e. on `[0, 1]`. -/
theorem not_exists_adjoint_integrator_tent_interior :
    let u_tent : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else -1
    let x_tent : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t else 1 - t
    IsAdmissibleBoundedControl (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1 u_tent x_tent ∧
    x_tent 1 ∈ interior (boundedControlReachableSet (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1) ∧
    ¬ ∃ p : ℝ → ℝ,
        ‖p 1‖ = 1 ∧
        AbsolutelyContinuousOnInterval p 0 1 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt p 0 t) ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ v ∈ Icc (-1 : ℝ) 1,
          p t * v ≤ p t * u_tent t := by
  intro u_tent x_tent
  have hx_eq_abs : x_tent = fun t : ℝ ↦ 1 / 2 - |t - 1 / 2| := by
    ext t; dsimp only [x_tent]
    split_ifs with ht
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hx_lip : LipschitzWith 1 x_tent := by
    rw [hx_eq_abs]
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    calc |(1 / 2 - |s - 1 / 2|) - (1 / 2 - |t - 1 / 2|)|
      _ = |(|t - 1 / 2| - |s - 1 / 2|)| := by ring_nf
      _ ≤ |(t - 1 / 2) - (s - 1 / 2)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |s - t| := by rw [abs_sub_comm]; ring_nf
  have hadm : IsAdmissibleBoundedControl (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1
      u_tent x_tent := by
    refine ⟨by simp [x_tent], hx_lip.lipschitzOnWith.absolutelyContinuousOnInterval,
      stronglyMeasurable_const.ite measurableSet_Iic stronglyMeasurable_const,
      fun t _ ↦ by dsimp only [u_tent]; split_ifs <;> norm_num,
      ⟨1, fun t _ ↦ by dsimp only [u_tent]; split_ifs <;> norm_num⟩, ?_⟩
    have hne : ∀ᵐ t : ℝ, t ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with t ht _
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · simp only [u_tent, ite_eq_left hlt.le]
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp only [x_tent, ite_eq_left hs.le, id_eq]
    · simp only [u_tent, ite_eq_right (not_le.mpr hgt)]
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp only [x_tent, ite_eq_right (not_le.mpr hs), Pi.sub_apply, id_eq]
  have hint :
      x_tent 1 ∈
        interior (boundedControlReachableSet (fun q : ℝ × ℝ ↦ q.2) (Icc (-1 : ℝ) 1) 0 1) := by
    rw [reachableSet_integrator_eq_Icc, interior_Icc]
    norm_num [x_tent]
  refine ⟨hadm, hint, ?_⟩
  rintro ⟨p, hp1_norm, hp_ac, hp_deriv, hp_max⟩
  have hp_const : ∀ t ∈ Icc (0 : ℝ) 1, p t = p 1 := fun t ht ↦ by
    have h :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        zero_le_one (integrableOn_zero (μ := volume))).mp ⟨hp_ac, hp_deriv⟩ t ht
    simpa only [intervalIntegral.integral_zero, sub_zero] using h
  have hsub1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hsub2 : Ioc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hne1 : NeZero (volume.restrict (Icc (0 : ℝ) (1 / 2))) := ⟨by
    intro h0
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 (1 / 2))) h0
    simp [Real.volume_Icc] at h1⟩
  have hne2 : NeZero (volume.restrict (Ioc (1 / 2 : ℝ) 1)) := ⟨by
    intro h0
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Ioc (1 / 2) 1)) h0
    simp [Real.volume_Ioc] at h1; norm_num at h1⟩
  have hmax1 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 / 2)),
      t ∈ Icc (0 : ℝ) (1 / 2) ∧ ∀ v ∈ Icc (-1 : ℝ) 1, p t * v ≤ p t * u_tent t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub1 hp_max] with t ht hmax
    exact ⟨ht, hmax⟩
  have hmax2 : ∀ᵐ t ∂volume.restrict (Ioc (1 / 2 : ℝ) 1),
      t ∈ Ioc (1 / 2 : ℝ) 1 ∧ ∀ v ∈ Icc (-1 : ℝ) 1, p t * v ≤ p t * u_tent t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub2 hp_max] with t ht hmax
    exact ⟨ht, hmax⟩
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := hmax1.exists
  obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := hmax2.exists
  have hp1_nn : 0 ≤ p 1 := by
    have h := ht₁_max (-1) ⟨le_rfl, by norm_num⟩
    rw [hp_const t₁ (hsub1 ht₁_mem)] at h
    simp only [u_tent, ite_eq_left ht₁_mem.2] at h; linarith
  have hp1_np : p 1 ≤ 0 := by
    have h := ht₂_max 1 ⟨by norm_num, le_rfl⟩
    rw [hp_const t₂ (hsub2 ht₂_mem)] at h
    simp only [u_tent, ite_eq_right (not_le.mpr ht₂_mem.1)] at h; linarith
  have hp1_zero : p 1 = 0 := le_antisymm hp1_np hp1_nn
  rw [hp1_zero, norm_zero] at hp1_norm; norm_num at hp1_norm

end Witnesses

end PaperLib.Dynamics
