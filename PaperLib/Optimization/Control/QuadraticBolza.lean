module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Control-Affine Quadratic Bolza Optimal Control on Box Constraints

Existence of optimal controls, Pontryagin maximum principle with backward adjoint equation, and
explicit saturated-box feedback characterization for fixed-horizon control-affine Bolza problems
\[
  \max_{u(\cdot) \in \prod_{k=0}^{m-1} [0, u_{\max, k}]}
    \int_0^T \Bigl(-L_0(x(t)) - \frac{1}{2} \sum_{k=0}^{m-1} c_k\, u_k(t)^2\Bigr)\,dt
\]
subject to the Carathéodory control-affine dynamics
\[
  x(t) = x_0 + \int_0^t \Bigl(F_{\mathrm{drift}}(x(s)) +
    \sum_{k=0}^{m-1} u_k(s)\, F_k(x(s))\Bigr)\,ds,
\]
where $F_{\mathrm{drift}}$ is the drift vector field (`F₀ : E → E`) and $F_0, \dots, F_{m-1}$
are the control vector fields (`F : Fin m → E → E`).

## Main declarations

* `Dynamics.controlBox`, `Dynamics.controlBox_def`, `Dynamics.mem_controlBox_iff`,
  `Dynamics.isCompact_controlBox`, `Dynamics.convex_controlBox`: box control constraint set
  $\prod_{k=0}^{m-1} [0, u_{\max, k}]$.
* `Dynamics.IsAdmissibleBoxTraj`, `Dynamics.isAdmissibleBoxTraj_def`,
  `Dynamics.isAdmissibleBoxTraj_iff`: admissible Carathéodory trajectory-control pairs on `[0, T]`.
* `Dynamics.quadraticBolzaObj`, `Dynamics.quadraticBolzaObj_def`,
  `Dynamics.quadraticBolzaObj_apply`: quadratic Bolza objective functional.
* `Dynamics.exists_maximizer_quadraticBolza_box`: existence of a globally optimal admissible pair
  under continuity, nonnegativity of quadratic penalties, nonemptiness, and a priori state bounds.
* `Dynamics.pontryagin_maximizer_quadraticBolza_box`: Pontryagin maximum principle on a ball around
  an optimal trajectory, producing the backward adjoint curve `lam` with terminal condition
  `lam T = 0`, adjoint integral and a.e. differential equations, and a.e. Hamiltonian maximization.
* `Dynamics.box_quadratic_maximizer_eq`, `Dynamics.ae_eq_box_quadratic_maximizer_of_pontryagin`:
  closed-form saturated box projection formula for strictly positive quadratic control weights.
* `Dynamics.quadraticBolza_scalar_witness`,
  `Dynamics.not_exists_maximizer_quadraticBolza_noncompact_witness`: concrete non-vacuity and
  noncompactness sharpness witnesses under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace Dynamics

/-! ### Control box, admissible trajectories, and quadratic Bolza objective -/

section Definitions

/-- The box control constraint set `∏ k, [0, uMax k]` in `Fin m → ℝ`. -/
@[expose] def controlBox {m : ℕ} (uMax : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Icc 0 (uMax k)

/-- Definitional unfolding of `Dynamics.controlBox`. -/
theorem controlBox_def {m : ℕ} (uMax : Fin m → ℝ) :
    controlBox uMax = Set.pi Set.univ fun k ↦ Set.Icc 0 (uMax k) := rfl

/-- Coordinatewise membership characterization for `Dynamics.controlBox`. -/
@[simp, grind =]
theorem mem_controlBox_iff {m : ℕ} {uMax u : Fin m → ℝ} :
    u ∈ controlBox uMax ↔ ∀ k : Fin m, 0 ≤ u k ∧ u k ≤ uMax k := by
  simp [controlBox_def, Set.mem_Icc, Pi.le_def, forall_and]

/-- Every control box `Dynamics.controlBox uMax` is compact in `Fin m → ℝ`. -/
theorem isCompact_controlBox {m : ℕ} (uMax : Fin m → ℝ) : IsCompact (controlBox uMax) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every control box `Dynamics.controlBox uMax` is convex in `Fin m → ℝ`. -/
theorem convex_controlBox {m : ℕ} (uMax : Fin m → ℝ) : Convex ℝ (controlBox uMax) :=
  convex_pi fun _ _ ↦ convex_Icc 0 (uMax _)

/-- A trajectory-control pair `(x, u)` is admissible on `[0, T]` for the control-affine ODE with
drift `F₀`, control fields `F`, box bounds `uMax`, and initial state `x₀` if `u` is a.e. strongly
measurable and valued in `controlBox uMax` a.e. on `[0, T]`, `x` is continuous on `[0, T]`, and
`(x, u)` satisfies the Carathéodory integral equation on `[0, T]`. -/
@[expose] def IsAdmissibleBoxTraj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (F₀ : E → E) (F : Fin m → E → E) (uMax : Fin m → ℝ) (T : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → (Fin m → ℝ)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), u t ∈ controlBox uMax) ∧
    ContinuousOn x (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (x s) + ∑ k : Fin m, u s k • F k (x s))

/-- Definitional unfolding of `Dynamics.IsAdmissibleBoxTraj`. -/
theorem isAdmissibleBoxTraj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (F₀ : E → E) (F : Fin m → E → E) (uMax : Fin m → ℝ) (T : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → (Fin m → ℝ)) :
    IsAdmissibleBoxTraj F₀ F uMax T x₀ x u =
      (AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), u t ∈ controlBox uMax) ∧
        ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (x s) + ∑ k : Fin m, u s k • F k (x s))) := rfl

/-- Characterization of `Dynamics.IsAdmissibleBoxTraj`. -/
@[simp, grind =]
theorem isAdmissibleBoxTraj_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (F₀ : E → E) (F : Fin m → E → E) (uMax : Fin m → ℝ) (T : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → (Fin m → ℝ)) :
    IsAdmissibleBoxTraj F₀ F uMax T x₀ x u ↔
      AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ k : Fin m, 0 ≤ u t k ∧ u t k ≤ uMax k) ∧
        ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (x s) + ∑ k : Fin m, u s k • F k (x s)) := by
  simp only [isAdmissibleBoxTraj_def, mem_controlBox_iff]

/-- The quadratic Bolza maximization objective
`∫ t in 0..T, (-L₀ (x t) - (1 / 2) * ∑ k, c k * (u t k) ^ 2)`. -/
@[expose] noncomputable def quadraticBolzaObj {E : Type*} (L₀ : E → ℝ) {m : ℕ} (c : Fin m → ℝ)
    (T : ℝ) (x : ℝ → E) (u : ℝ → (Fin m → ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..T, (-L₀ (x t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u t k) ^ 2)

/-- Definitional unfolding of `Dynamics.quadraticBolzaObj`. -/
theorem quadraticBolzaObj_def {E : Type*} (L₀ : E → ℝ) {m : ℕ} (c : Fin m → ℝ) (T : ℝ) :
    quadraticBolzaObj L₀ c T =
      fun x u ↦ ∫ t in (0 : ℝ)..T, (-L₀ (x t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u t k) ^ 2) :=
  rfl

/-- Evaluation formula for `Dynamics.quadraticBolzaObj`. -/
@[simp, grind =]
theorem quadraticBolzaObj_apply {E : Type*} (L₀ : E → ℝ) {m : ℕ} (c : Fin m → ℝ)
    (T : ℝ) (x : ℝ → E) (u : ℝ → (Fin m → ℝ)) :
    quadraticBolzaObj L₀ c T x u =
      ∫ t in (0 : ℝ)..T, (-L₀ (x t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u t k) ^ 2) := rfl

end Definitions

/-! ### Existence of an optimal box-constrained control -/

section Existence

private lemma integrableOn_controlBox_coord {m : ℕ} {uMax : Fin m → ℝ} {T : ℝ}
    {u : ℝ → (Fin m → ℝ)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax) (k : Fin m) :
    IntegrableOn (fun t ↦ u t k) (Icc 0 T) := by
  refine (integrableOn_const (C := |uMax k|) (hs := measure_Icc_lt_top.ne)).mono'
    ((continuous_apply k).comp_aestronglyMeasurable hu_meas) ?_
  filter_upwards [hu_mem] with t ht
  have hk := (mem_controlBox_iff.mp ht) k
  rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
  exact hk.2.trans (le_abs_self _)

private lemma integrableOn_controlBox_sq {m : ℕ} {uMax : Fin m → ℝ} {T : ℝ}
    {u : ℝ → (Fin m → ℝ)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax) (k : Fin m) :
    IntegrableOn (fun t ↦ (u t k) ^ 2) (Icc 0 T) := by
  refine (integrableOn_const (C := (uMax k) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
    (((continuous_pow 2).comp (continuous_apply k)).comp_aestronglyMeasurable hu_meas) ?_
  filter_upwards [hu_mem] with t ht
  have hk := (mem_controlBox_iff.mp ht) k
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

private lemma integrableOn_controlBox_vec {m : ℕ} {uMax : Fin m → ℝ} {T : ℝ}
    {u : ℝ → (Fin m → ℝ)} (huMax : ∀ k, 0 ≤ uMax k)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax) :
    IntegrableOn u (Icc 0 T) := by
  let R_U : ℝ := ∑ k : Fin m, uMax k
  refine (integrableOn_const (C := R_U) (hs := measure_Icc_lt_top.ne)).mono' hu_meas ?_
  filter_upwards [hu_mem] with t ht
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ huMax k)]
  intro k
  have hk := (mem_controlBox_iff.mp ht) k
  rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
  exact hk.2.trans (Finset.single_le_sum (fun j _ ↦ huMax j) (Finset.mem_univ k))

private lemma quadraticBolzaObj_eq_sub_sum {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {L₀ : E → ℝ} {uMax c : Fin m → ℝ} {T : ℝ} (hT : 0 < T) (hL₀ : Continuous L₀)
    {x : ℝ → E} {u : ℝ → (Fin m → ℝ)} (hx : ContinuousOn x (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax) :
    quadraticBolzaObj L₀ c T x u =
      -(∫ t in (0 : ℝ)..T, L₀ (x t)) -
        (1 / 2 : ℝ) * ∑ k : Fin m, c k * ∫ t in (0 : ℝ)..T, (u t k) ^ 2 := by
  have hL_ii : IntervalIntegrable (fun t ↦ L₀ (x t)) volume 0 T :=
    (hL₀.comp_continuousOn hx).intervalIntegrable_of_Icc hT.le
  have hsq_ii : ∀ k : Fin m, IntervalIntegrable (fun t ↦ c k * (u t k) ^ 2) volume 0 T := fun k ↦
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (integrableOn_controlBox_sq hu_meas hu_mem k)).const_mul (c k)
  have hsum_ii : IntervalIntegrable (fun t ↦ ∑ k : Fin m, c k * (u t k) ^ 2) volume 0 T := by
    rw [show (fun t ↦ ∑ k : Fin m, c k * (u t k) ^ 2) = ∑ k : Fin m, (fun t ↦ c k * (u t k) ^ 2)
      by ext t; simp]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hsq_ii k
  have hL_neg_ii : IntervalIntegrable (fun t ↦ -L₀ (x t)) volume 0 T := hL_ii.neg
  rw [quadraticBolzaObj_apply, intervalIntegral.integral_sub hL_neg_ii (hsum_ii.const_mul _),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ ↦ hsq_ii k]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- **Existence of an optimal box-constrained control for quadratic Bolza problems.**
On a finite-dimensional real normed space `E`, if the drift `F₀`, control fields `F k`, and
running cost `L₀` are continuous, the quadratic control weights `c k` are nonnegative, the box
bounds `uMax k` are nonnegative, at least one admissible pair exists, and all admissible
trajectories satisfy a uniform a priori norm bound on `[0, T]`, then `quadraticBolzaObj L₀ c T`
attains its maximum over `IsAdmissibleBoxTraj F₀ F uMax T x₀`. -/
theorem exists_maximizer_quadraticBolza_box {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {F₀ : E → E} {F : Fin m → E → E}
    {L₀ : E → ℝ} {uMax c : Fin m → ℝ} {T : ℝ} {x₀ : E}
    (hT : 0 < T) (huMax : ∀ k, 0 ≤ uMax k)
    (hF₀ : Continuous F₀) (hF : ∀ k, Continuous (F k)) (hL₀ : Continuous L₀)
    (hc : ∀ k, 0 ≤ c k)
    (hne : ∃ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u)
    (hbdd : ∃ R : ℝ, ∀ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u →
      ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R) :
    ∃ x_star u_star,
      IsAdmissibleBoxTraj F₀ F uMax T x₀ x_star u_star ∧
      ∀ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u →
        quadraticBolzaObj L₀ c T x u ≤ quadraticBolzaObj L₀ c T x_star u_star := by
  obtain ⟨R₀, hR₀⟩ := hbdd
  set R : ℝ := max R₀ 0
  have hR_bdd : ∀ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun x u hadm t ht ↦ (hR₀ x u hadm t ht).trans (le_max_left R₀ 0)
  obtain ⟨ML₀, hML₀⟩ :=
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hL₀.continuousOn
  set ML : ℝ := max ML₀ 0
  have hL₀_bd : ∀ y : E, ‖y‖ ≤ R → |L₀ y| ≤ ML := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hML₀ y (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy)).trans
      (le_max_left ML₀ 0)
  let S_val : Set ℝ :=
    {J | ∃ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u ∧ J = quadraticBolzaObj L₀ c T x u}
  have hS_ne : S_val.Nonempty := by
    obtain ⟨x, u, hadm⟩ := hne; exact ⟨quadraticBolzaObj L₀ c T x u, x, u, hadm, rfl⟩
  have hS_bdd : BddAbove S_val := by
    refine ⟨T * ML, ?_⟩
    rintro J ⟨x, u, hadm, rfl⟩
    have hadm' := (isAdmissibleBoxTraj_def ..).mp hadm
    rw [quadraticBolzaObj_eq_sub_sum hT hL₀ hadm'.2.2.1 hadm'.1 hadm'.2.1]
    have hsum_nn : 0 ≤ ∑ k : Fin m, c k * ∫ t in (0 : ℝ)..T, (u t k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k)
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
    have hL_le : -(∫ t in (0 : ℝ)..T, L₀ (x t)) ≤ T * ML := by
      have h1 : ‖∫ t in (0 : ℝ)..T, L₀ (x t)‖ ≤ ML * |T - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [uIoc_of_le hT.le] at ht
          exact hL₀_bd (x t) (hR_bdd x u hadm t (Ioc_subset_Icc_self ht))
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at h1
      linarith [neg_le_abs (∫ t in (0 : ℝ)..T, L₀ (x t))]
    linarith
  set J_star : ℝ := sSup S_val
  have hJ_le : ∀ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u →
      quadraticBolzaObj L₀ c T x u ≤ J_star := fun x u hadm ↦
    le_csSup hS_bdd ⟨x, u, hadm, rfl⟩
  have hex_seq : ∀ j : ℕ, ∃ p : (ℝ → E) × (ℝ → (Fin m → ℝ)),
      IsAdmissibleBoxTraj F₀ F uMax T x₀ p.1 p.2 ∧
      J_star - 1 / ((j : ℝ) + 1) < quadraticBolzaObj L₀ c T p.1 p.2 := fun j ↦ by
    obtain ⟨J, ⟨x, u, hadm, rfl⟩, hJ⟩ :=
      exists_lt_of_lt_csSup hS_ne
        (sub_lt_self J_star (div_pos one_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)))
    exact ⟨(x, u), hadm, hJ⟩
  choose seq hseq_adm hseq_gt using hex_seq
  let x_seq : ℕ → ℝ → E := fun j ↦ (seq j).1
  let u_seq : ℕ → ℝ → (Fin m → ℝ) := fun j ↦ (seq j).2
  have hu_meas : ∀ j, AEStronglyMeasurable (u_seq j) (volume.restrict (Icc 0 T)) :=
    fun j ↦ ((isAdmissibleBoxTraj_def ..).mp (hseq_adm j)).1
  have hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), u_seq j t ∈ controlBox uMax :=
    fun j ↦ ((isAdmissibleBoxTraj_def ..).mp (hseq_adm j)).2.1
  have hx_eq : ∀ j, ∀ t ∈ Icc 0 T, x_seq j t = x₀ +
      ∫ s in (0 : ℝ)..t, (F₀ (x_seq j s) + ∑ k : Fin m, u_seq j s k • F k (x_seq j s)) :=
    fun j ↦ ((isAdmissibleBoxTraj_def ..).mp (hseq_adm j)).2.2.2
  have hx_init : ∀ j, x_seq j 0 = x₀ := fun j ↦ by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_eq j 0 (left_mem_Icc.mpr hT.le)
  -- Step 1: weak control compactness on `[0, T]`.
  obtain ⟨ψ, u_w, hψ_mono, hu_w_meas, hu_w_mem, hweak⟩ :=
    exists_subseq_weak_tendsto_mem_convex hT.le (isCompact_controlBox uMax) (convex_controlBox uMax)
      hu_meas hu_mem
  -- Step 2: augmented trajectory compactness for `(x, ∫ u)` on `E × (Fin m → ℝ)`.
  let R_U : ℝ := ∑ k : Fin m, uMax k
  let w_seq : ℕ → ℝ → (Fin m → ℝ) := fun r t ↦ ∫ s in (0 : ℝ)..t, u_seq (ψ r) s
  let y_seq : ℕ → ℝ → E × (Fin m → ℝ) := fun r t ↦ (x_seq (ψ r) t, w_seq r t)
  let F₀_aug : E × (Fin m → ℝ) → E × (Fin m → ℝ) := fun p ↦ (F₀ p.1, 0)
  let F_aug : Fin m → E × (Fin m → ℝ) → E × (Fin m → ℝ) :=
    fun k p ↦ (F k p.1, Pi.single k (1 : ℝ))
  have hsum_single : ∀ v : Fin m → ℝ, (∑ k : Fin m, v k • Pi.single k (1 : ℝ)) = v := fun v ↦ by
    ext k; simp [Pi.single_apply]
  have hy_bdd : ∃ R_aug, ∀ r, ∀ t ∈ Icc 0 T, ‖y_seq r t‖ ≤ R_aug := by
    refine ⟨max R (T * R_U), fun r t ht ↦ ?_⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(hR_bdd _ _ (hseq_adm (ψ r)) t ht).trans (le_max_left _ _), ?_⟩
    have hw_bd : ‖w_seq r t‖ ≤ T * R_U := by
      have hint := integrableOn_controlBox_vec huMax (hu_meas (ψ r)) (hu_mem (ψ r))
      have hle : ‖∫ s in (0 : ℝ)..t, u_seq (ψ r) s‖ ≤ R_U * (t - 0) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
          intervalIntegrable_const).trans_eq (by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_mem (ψ r))] with s hs hst
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ huMax k)]
        intro k
        have hk := (mem_controlBox_iff.mp (hs ⟨hst.1.le, hst.2.trans ht.2⟩)) k
        rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
        exact hk.2.trans (Finset.single_le_sum (fun j _ ↦ huMax j) (Finset.mem_univ k))
      have hRU_nn : 0 ≤ R_U := Finset.sum_nonneg fun k _ ↦ huMax k
      calc ‖w_seq r t‖ ≤ R_U * (t - 0) := hle
        _ ≤ R_U * T := by nlinarith [ht.2]
        _ = T * R_U := mul_comm _ _
    exact hw_bd.trans (le_max_right _ _)
  have hy_eq : ∀ r, ∀ t ∈ Icc 0 T, y_seq r t = y_seq r 0 +
      ∫ s in (0 : ℝ)..t,
        (F₀_aug (y_seq r s) + ∑ k : Fin m, u_seq (ψ r) s k • F_aug k (y_seq r s)) := by
    intro r t ht
    have hf1_ii : IntervalIntegrable
        (fun s ↦ F₀ (x_seq (ψ r) s) + ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s))
        volume 0 t := by
      have hcont_x := ((isAdmissibleBoxTraj_def ..).mp (hseq_adm (ψ r))).2.2.1
      have h0 : IntervalIntegrable (fun s ↦ F₀ (x_seq (ψ r) s)) volume 0 t :=
        ((hF₀.comp_continuousOn hcont_x).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1
      have hk : ∀ k : Fin m, IntervalIntegrable (fun s ↦ u_seq (ψ r) s k • F k (x_seq (ψ r) s))
          volume 0 t := fun k ↦ by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        obtain ⟨Mk, hMk⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
          (hF k).continuousOn
        refine (integrableOn_const (C := uMax k * max Mk 0) (hs := measure_Icc_lt_top.ne)).mono'
          ((((continuous_apply k).comp_aestronglyMeasurable (hu_meas (ψ r))).smul
            (((hF k).comp_continuousOn hcont_x).aestronglyMeasurable
              measurableSet_Icc)).mono_measure
              (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
          (hu_mem (ψ r)), ae_restrict_mem measurableSet_Icc] with s hsu hs
        have hku := (mem_controlBox_iff.mp hsu) k
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hku.1]
        exact mul_le_mul hku.2
          ((hMk _ (by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hR_bdd _ _ (hseq_adm (ψ r)) s (Icc_subset_Icc_right ht.2 hs))).trans
              (le_max_left _ _))
          (norm_nonneg _) (huMax k)
      exact h0.add (by
        rw [show (fun s ↦ ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s)) =
          ∑ k : Fin m, (fun s ↦ u_seq (ψ r) s k • F k (x_seq (ψ r) s)) by ext s; simp]
        exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hk k)
    have hf2_ii : IntervalIntegrable (u_seq (ψ r)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_controlBox_vec huMax (hu_meas (ψ r)) (hu_mem (ψ r))).mono_set
          (Icc_subset_Icc_right ht.2))
    have hprod_eq : (fun s ↦
        F₀_aug (y_seq r s) + ∑ k : Fin m, u_seq (ψ r) s k • F_aug k (y_seq r s)) =
        fun s ↦ (F₀ (x_seq (ψ r) s) + ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s),
          u_seq (ψ r) s) := by
      ext s : 1
      refine Prod.ext ?_ ?_
      · simp only [F₀_aug, F_aug, y_seq, Prod.fst_add, Prod.fst_sum, Prod.smul_mk]
      · simp only [F₀_aug, F_aug, y_seq, Prod.snd_add, Prod.snd_sum, Prod.smul_mk, zero_add,
          hsum_single]
    have hp_ii : IntervalIntegrable (fun s ↦
        (F₀ (x_seq (ψ r) s) + ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s),
          u_seq (ψ r) s)) volume 0 t :=
      ⟨hf1_ii.1.prodMk hf2_ii.1, hf1_ii.2.prodMk hf2_ii.2⟩
    rw [hprod_eq]
    have h1 := ((ContinuousLinearMap.fst ℝ E (Fin m → ℝ)).intervalIntegral_comp_comm hp_ii).symm
    have h2 := ((ContinuousLinearMap.snd ℝ E (Fin m → ℝ)).intervalIntegral_comp_comm hp_ii).symm
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add]
      have h1' : (∫ s in (0 : ℝ)..t, (F₀ (x_seq (ψ r) s) +
          ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s), u_seq (ψ r) s)).1 =
          ∫ s in (0 : ℝ)..t,
            (F₀ (x_seq (ψ r) s) + ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s)) := h1
      rw [h1']
      simpa only [y_seq, hx_init (ψ r)] using hx_eq (ψ r) t ht
    · rw [Prod.snd_add]
      have h2' : (∫ s in (0 : ℝ)..t, (F₀ (x_seq (ψ r) s) +
          ∑ k : Fin m, u_seq (ψ r) s k • F k (x_seq (ψ r) s), u_seq (ψ r) s)).2 =
          ∫ s in (0 : ℝ)..t, u_seq (ψ r) s := h2
      rw [h2']
      simp [y_seq, w_seq]
  obtain ⟨η, y_lim, u_lim, hη_mono, hu_lim_meas, hu_lim_mem, hy_ac, hy_unif, hy_lim_eq⟩ :=
    exists_subseq_tendstoUniformlyOn_controlAffine hT (isCompact_controlBox uMax)
      (convex_controlBox uMax) (hF₀.comp continuous_fst |>.prodMk continuous_const)
      (fun k ↦ ((hF k).comp continuous_fst).prodMk continuous_const)
      (fun r ↦ hu_meas (ψ r)) (fun r ↦ hu_mem (ψ r)) hy_bdd hy_eq
  let φ : ℕ → ℕ := ψ ∘ η
  let x_star : ℝ → E := fun t ↦ (y_lim t).1
  have hy_lim_0 : y_lim 0 = (x₀, 0) := tendsto_nhds_unique
    (hy_unif.tendsto_at (left_mem_Icc.mpr hT.le))
    (tendsto_const_nhds.congr fun r ↦ by simp [y_seq, w_seq, hx_init])
  have hx_unif : TendstoUniformlyOn (fun r ↦ x_seq (φ r)) x_star atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hy_unif ⊢
    intro ε hε
    filter_upwards [hy_unif ε hε] with r hr t ht
    dsimp only [x_star, φ]
    exact (le_max_left (dist (y_lim t).1 (y_seq (η r) t).1)
      (dist (y_lim t).2 (y_seq (η r) t).2)).trans_lt (by
        simpa only [Prod.dist_eq] using hr t ht)
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) :=
    continuous_fst.comp_continuousOn (uIcc_of_le hT.le ▸ hy_ac.continuousOn)
  have hu_lim_int := integrableOn_controlBox_vec huMax hu_lim_meas hu_lim_mem
  have hu_w_int := integrableOn_controlBox_vec huMax hu_w_meas hu_w_mem
  have hlim_split : ∀ t ∈ Icc 0 T,
      x_star t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (x_star s) + ∑ k : Fin m, u_lim s k • F k (x_star s)) ∧
      (y_lim t).2 = ∫ s in (0 : ℝ)..t, u_lim s := by
    intro t ht
    have hprod_eq : (fun s ↦ F₀_aug (y_lim s) + ∑ k : Fin m, u_lim s k • F_aug k (y_lim s)) =
        fun s ↦ (F₀ (x_star s) + ∑ k : Fin m, u_lim s k • F k (x_star s), u_lim s) := by
      ext s : 1
      refine Prod.ext ?_ ?_
      · simp only [F₀_aug, F_aug, x_star, Prod.fst_add, Prod.fst_sum, Prod.smul_mk]
      · simp only [F₀_aug, F_aug, Prod.snd_add, Prod.snd_sum, Prod.smul_mk, zero_add,
          hsum_single]
    have hx_lim_bd : ∀ s ∈ Icc 0 T, ‖x_star s‖ ≤ R := fun s hs ↦
      le_of_tendsto (hx_unif.tendsto_at hs).norm
        (Eventually.of_forall fun r ↦ hR_bdd _ _ (hseq_adm (φ r)) s hs)
    have hf1_ii : IntervalIntegrable
        (fun s ↦ F₀ (x_star s) + ∑ k : Fin m, u_lim s k • F k (x_star s)) volume 0 t := by
      have h0 : IntervalIntegrable (fun s ↦ F₀ (x_star s)) volume 0 t :=
        ((hF₀.comp_continuousOn hx_star_cont).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hk : ∀ k : Fin m, IntervalIntegrable (fun s ↦ u_lim s k • F k (x_star s)) volume 0 t :=
        fun k ↦ by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
          obtain ⟨Mk, hMk⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
            (hF k).continuousOn
          refine (integrableOn_const (C := uMax k * max Mk 0) (hs := measure_Icc_lt_top.ne)).mono'
            ((((continuous_apply k).comp_aestronglyMeasurable hu_lim_meas).smul
              (((hF k).comp_continuousOn hx_star_cont).aestronglyMeasurable
                measurableSet_Icc)).mono_measure
                (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
            hu_lim_mem, ae_restrict_mem measurableSet_Icc] with s hsu hs
          have hku := (mem_controlBox_iff.mp hsu) k
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hku.1]
          exact mul_le_mul hku.2
            ((hMk _ (by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hx_lim_bd s (Icc_subset_Icc_right ht.2 hs))).trans (le_max_left _ _))
            (norm_nonneg _) (huMax k)
      exact h0.add (by
        rw [show (fun s ↦ ∑ k : Fin m, u_lim s k • F k (x_star s)) =
          ∑ k : Fin m, (fun s ↦ u_lim s k • F k (x_star s)) by ext s; simp]
        exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hk k)
    have hf2_ii : IntervalIntegrable u_lim volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hu_lim_int.mono_set (Icc_subset_Icc_right ht.2))
    have hp_ii : IntervalIntegrable (fun s ↦
        (F₀ (x_star s) + ∑ k : Fin m, u_lim s k • F k (x_star s), u_lim s)) volume 0 t :=
      ⟨hf1_ii.1.prodMk hf2_ii.1, hf1_ii.2.prodMk hf2_ii.2⟩
    have hye := hy_lim_eq t ht
    rw [hy_lim_0, hprod_eq] at hye
    refine ⟨?_, ?_⟩
    · have hfst := congrArg (ContinuousLinearMap.fst ℝ E (Fin m → ℝ)) hye
      rw [map_add, ← (ContinuousLinearMap.fst ℝ E (Fin m → ℝ)).intervalIntegral_comp_comm hp_ii]
        at hfst
      exact hfst
    · have hsnd := congrArg (ContinuousLinearMap.snd ℝ E (Fin m → ℝ)) hye
      rw [map_add, ← (ContinuousLinearMap.snd ℝ E (Fin m → ℝ)).intervalIntegral_comp_comm hp_ii]
        at hsnd
      simpa using hsnd
  have hstar_adm : IsAdmissibleBoxTraj F₀ F uMax T x₀ x_star u_lim :=
    ⟨hu_lim_meas, hu_lim_mem, hx_star_cont, fun t ht ↦ (hlim_split t ht).1⟩
  -- Step 3: identify `u_lim =ᵐ u_w` on `[0, T]` via the augmented control-integral component.
  have hu_ae_eq : u_lim =ᵐ[volume.restrict (Icc 0 T)] u_w := by
    have hint_eq : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, u_lim s) = ∫ s in (0 : ℝ)..t, u_w s := by
      intro t ht
      rw [← (hlim_split t ht).2]
      have h1 : Tendsto (fun r ↦ w_seq (η r) t) atTop (𝓝 (y_lim t).2) :=
        ((continuous_snd.tendsto (y_lim t)).comp (hy_unif.tendsto_at ht))
      have h2 : Tendsto (fun r ↦ w_seq (η r) t) atTop (𝓝 (∫ s in (0 : ℝ)..t, u_w s)) := by
        rw [tendsto_pi_nhds]; intro k
        let projK : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
        have hproj : ∀ f : ℝ → (Fin m → ℝ), IntegrableOn f (Icc 0 T) →
            (∫ s in (0 : ℝ)..t, f s) k =
              ∫ s in (0 : ℝ)..T, f s k * (Ioc 0 t).indicator (fun _ ↦ (1 : ℝ)) s := fun f hf ↦ by
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT.le]
          change projK (∫ s in Ioc 0 t, f s) = _
          rw [← projK.integral_comp_comm (hf.mono_set (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right ht.2)))]
          change (∫ s in Ioc 0 t, f s k) = _
          rw [show (fun s ↦ f s k * (Ioc 0 t).indicator (fun _ ↦ (1 : ℝ)) s) =
            (Ioc 0 t).indicator (fun s ↦ f s k) by
              ext s; by_cases hs : s ∈ Ioc 0 t <;> simp [hs],
            setIntegral_indicator measurableSet_Ioc,
            inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2)]
        have hwk := hweak k ((Ioc 0 t).indicator fun _ ↦ (1 : ℝ))
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc)
        simpa only [w_seq, Function.comp_def,
          hproj (u_seq _) (integrableOn_controlBox_vec huMax (hu_meas _) (hu_mem _)),
          hproj u_w hu_w_int] using hwk.comp hη_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have h1_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hu_lim_int
    have h2_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hu_w_int
    change ∀ᵐ t ∂volume.restrict (Icc 0 T), u_lim t = u_w t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h1_ii.ae_hasDerivAt_integral, h2_ii.ae_hasDerivAt_integral,
      (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ 0), (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ T)]
      with t hd1 hd2 ht0 htT ht
    have hioo : t ∈ Ioo 0 T := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne htT⟩
    have hfeq : (fun r ↦ ∫ s in (0 : ℝ)..r, u_lim s) =ᶠ[𝓝 t]
        (fun r ↦ ∫ s in (0 : ℝ)..r, u_w s) := by
      filter_upwards [Icc_mem_nhds hioo.1 hioo.2] with r hr; exact hint_eq r hr
    exact (hd1 (uIcc_of_le hT.le ▸ ht) 0 left_mem_uIcc).unique
      ((hd2 (uIcc_of_le hT.le ▸ ht) 0 left_mem_uIcc).congr_of_eventuallyEq hfeq)
  -- Step 4: upper semicontinuity of `quadraticBolzaObj` via `(u_{φ r} - u_lim)^2 ≥ 0`.
  have hL_tend : Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, L₀ (x_seq (φ r) t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, L₀ (x_star t))) := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ML)
      (fun r ↦ (((hL₀.comp_continuousOn ((isAdmissibleBoxTraj_def ..).mp
        (hseq_adm (φ r))).2.2.1).aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun r ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hL₀_bd _ (hR_bdd _ _ (hseq_adm (φ r)) t (Ioc_subset_Icc_self ht)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (hL₀.tendsto (x_star t)).comp (hx_unif.tendsto_at (Ioc_subset_Icc_self ht)))
  have hsq_lsc : ∀ k : Fin m,
      Tendsto (fun r ↦ 2 * (∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_w t k) -
          ∫ t in (0 : ℝ)..T, (u_w t k) ^ 2) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t k) ^ 2)) := fun k ↦ by
    have heq_sq : (∫ t in (0 : ℝ)..T, (u_w t k) ^ 2) = ∫ t in (0 : ℝ)..T, (u_lim t k) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae_eq] with t ht hti
      rw [uIoc_of_le hT.le] at hti; rw [ht (Ioc_subset_Icc_self hti)]
    have hw_k := (hweak k (fun t ↦ u_w t k)
      (integrableOn_controlBox_coord hu_w_meas hu_w_mem k)).comp hη_mono.tendsto_atTop
    have hmul_sq : (fun t ↦ u_w t k * u_w t k) = fun t ↦ (u_w t k) ^ 2 := by ext t; ring
    rw [hmul_sq] at hw_k
    have hlim := (hw_k.const_mul 2).sub (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, (u_w t k) ^ 2))
    simpa only [Function.comp_def, φ, two_mul, add_sub_cancel_right, heq_sq] using hlim
  have hJ_seq_tend : Tendsto (fun r ↦ quadraticBolzaObj L₀ c T (x_seq (φ r)) (u_seq (φ r))) atTop
      (𝓝 J_star) := by
    have h0 : Tendsto (fun j : ℕ ↦ J_star - 1 / ((j : ℝ) + 1)) atTop (𝓝 J_star) := by
      have hdiv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [sub_zero] using (tendsto_const_nhds (x := J_star)).sub hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (h0.comp (hψ_mono.comp hη_mono).tendsto_atTop)
      tendsto_const_nhds (fun r ↦ (hseq_gt (φ r)).le) (fun r ↦ hJ_le _ _ (hseq_adm (φ r)))
  have hrhs_tend : Tendsto (fun r ↦ -(∫ t in (0 : ℝ)..T, L₀ (x_seq (φ r) t)) -
      (1 / 2 : ℝ) * ∑ k : Fin m, c k * (2 * (∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_w t k) -
        ∫ t in (0 : ℝ)..T, (u_w t k) ^ 2)) atTop (𝓝 (quadraticBolzaObj L₀ c T x_star u_lim)) := by
    rw [quadraticBolzaObj_eq_sub_sum hT hL₀ hx_star_cont hu_lim_meas hu_lim_mem]
    exact hL_tend.neg.sub ((tendsto_finsetSum _ fun k _ ↦ (hsq_lsc k).const_mul (c k)).const_mul _)
  have hJ_le_star : J_star ≤ quadraticBolzaObj L₀ c T x_star u_lim := by
    refine le_of_tendsto_of_tendsto hJ_seq_tend hrhs_tend (Eventually.of_forall fun r ↦ ?_)
    have hadm_r := (isAdmissibleBoxTraj_def ..).mp (hseq_adm (φ r))
    dsimp only [x_seq, u_seq]
    rw [quadraticBolzaObj_eq_sub_sum hT hL₀ hadm_r.2.2.1 hadm_r.1 hadm_r.2.1]
    have hsum_le : ∑ k : Fin m, c k * (2 * (∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_w t k) -
        ∫ t in (0 : ℝ)..T, (u_w t k) ^ 2) ≤
        ∑ k : Fin m, c k * ∫ t in (0 : ℝ)..T, (u_seq (φ r) t k) ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hc k)
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (integrableOn_controlBox_sq (hu_meas (φ r)) (hu_mem (φ r)) k)
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (integrableOn_controlBox_sq hu_w_meas hu_w_mem k)
      have hi12 : IntervalIntegrable (fun t ↦ u_seq (φ r) t k * u_w t k) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
        refine (integrableOn_const (C := uMax k * uMax k) (hs := measure_Icc_lt_top.ne)).mono'
          (((continuous_apply k).comp_aestronglyMeasurable (hu_meas (φ r))).mul
            ((continuous_apply k).comp_aestronglyMeasurable hu_w_meas)) ?_
        filter_upwards [hu_mem (φ r), hu_w_mem] with t ht1 ht2
        have h1 := (mem_controlBox_iff.mp ht1) k; have h2 := (mem_controlBox_iff.mp ht2) k
        rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]; exact mul_le_mul h1.2 h2.2 h2.1 (huMax k)
      have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (u_seq (φ r) t k - u_w t k) ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
      have hexp : (fun t ↦ (u_seq (φ r) t k - u_w t k) ^ 2) =
          fun t ↦ (u_seq (φ r) t k) ^ 2 - 2 * (u_seq (φ r) t k * u_w t k) + (u_w t k) ^ 2 := by
        ext t; ring
      rw [hexp, intervalIntegral.integral_add (hi1.sub (hi12.const_mul 2)) hi2,
        intervalIntegral.integral_sub hi1 (hi12.const_mul 2),
        intervalIntegral.integral_const_mul] at hsq_nn
      linarith
    linarith
  exact ⟨x_star, u_lim, hstar_adm, fun x u hadm ↦ (hJ_le x u hadm).trans hJ_le_star⟩

end Existence

/-! ### Pontryagin maximum principle on a ball around an optimal trajectory -/

section Pontryagin

private lemma exists_bound_of_compact_support {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {g : E → F}
    (hg : Continuous g) (hzero : ∀ y ∉ K, g y = 0) : ∃ C ≥ 0, ∀ y : E, ‖g y‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ K
  · exact (hC₀ y hy).trans (le_max_left _ _)
  · rw [hzero y hy, norm_zero]; exact le_max_right _ _

private lemma fderiv_bump_smul_eq_zero_of_notMem_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → ℝ} {g : E → F} {y : E}
    (hy : y ∉ tsupport χ) : fderiv ℝ (fun z ↦ χ z • g z) y = 0 := by
  have hev : (fun z ↦ χ z • g z) =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz; simp [hz]
  rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : F)

/-- **Pontryagin maximum principle for box-constrained quadratic Bolza problems.**
Let `(x_star, u_star)` be an admissible pair on `[0, T]` (`0 < T`) that stays strictly inside the
open ball `‖x_star t‖ < R` and maximizes `quadraticBolzaObj L₀ c T` among all admissible pairs
staying in `‖x t‖ ≤ R`. Assuming `F₀`, `F k`, and `L₀` are `C¹` on a finite-dimensional real inner
product space `E`, there exists a continuous backward adjoint curve `lam : ℝ → E` with `lam T = 0`
satisfying the backward adjoint integral equation, the a.e. adjoint ODE, and the a.e. Hamiltonian
maximization condition over `controlBox uMax`. -/
theorem pontryagin_maximizer_quadraticBolza_box {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {F₀ : E → E} {F : Fin m → E → E}
    {L₀ : E → ℝ} {uMax c : Fin m → ℝ} {T R : ℝ} {x₀ : E} {x_star : ℝ → E}
    {u_star : ℝ → (Fin m → ℝ)}
    (hT : 0 < T) (huMax : ∀ k, 0 ≤ uMax k)
    (hF₀ : ContDiff ℝ 1 F₀) (hF : ∀ k, ContDiff ℝ 1 (F k)) (hL₀ : ContDiff ℝ 1 L₀)
    (hadm : IsAdmissibleBoxTraj F₀ F uMax T x₀ x_star u_star)
    (hR : ∀ t ∈ Set.Icc 0 T, ‖x_star t‖ < R)
    (hopt : ∀ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u →
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R) →
      quadraticBolzaObj L₀ c T x u ≤ quadraticBolzaObj L₀ c T x_star u_star) :
    ∃ lam : ℝ → E,
      ContinuousOn lam (Set.Icc 0 T) ∧ lam T = 0 ∧
      (∀ t ∈ Set.Icc 0 T, lam t = ∫ s in t..T,
        ((fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, u_star s k • F k y) (x_star s)).adjoint (lam s) -
          gradient L₀ (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt lam
        (gradient L₀ (x_star t) -
          (fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, u_star t k • F k y) (x_star t)).adjoint (lam t))
        t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ v ∈ controlBox uMax,
        -L₀ (x_star t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (v k) ^ 2 +
          inner ℝ (lam t) (F₀ (x_star t) + ∑ k : Fin m, v k • F k (x_star t)) ≤
        -L₀ (x_star t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star t k) ^ 2 +
          inner ℝ (lam t) (F₀ (x_star t) + ∑ k : Fin m, u_star t k • F k (x_star t))) := by
  classical
  have hadm' := (isAdmissibleBoxTraj_def ..).mp hadm
  have hu_meas := hadm'.1
  have hu_mem := hadm'.2.1
  have hx_cont := hadm'.2.2.1
  have hx_sol := hadm'.2.2.2
  have hR_pos : 0 < R := (norm_nonneg (x_star 0)).trans_lt (hR 0 (left_mem_Icc.mpr hT.le))
  -- Smooth radial bump `χ` equal to `1` on `closedBall 0 R` with compact support.
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR_pos, by linarith⟩
  have hχ_c1 : ContDiff ℝ 1 (χ : E → ℝ) := χ.contDiff
  let g₀ : E → E := fun y ↦ χ y • F₀ y
  let g : Fin m → E → E := fun k y ↦ χ y • F k y
  let hL : E → ℝ := fun y ↦ χ y * L₀ y
  have hg₀_c1 : ContDiff ℝ 1 g₀ := hχ_c1.smul hF₀
  have hg_c1 : ∀ k, ContDiff ℝ 1 (g k) := fun k ↦ hχ_c1.smul (hF k)
  have hhL_c1 : ContDiff ℝ 1 hL := hχ_c1.mul hL₀
  -- Augmented Hilbert space `H = WithLp 2 (E × ℝ)` and compact control subtype `U`.
  let U := {v : Fin m → ℝ // v ∈ controlBox uMax}
  let toLpL : (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearMap
  let fstL : WithLp 2 (E × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).comp (WithLp.linearEquiv 2 ℝ (E × ℝ)).toContinuousLinearMap
  let sndL : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ E ℝ).comp (WithLp.linearEquiv 2 ℝ (E × ℝ)).toContinuousLinearMap
  let fAug : WithLp 2 (E × ℝ) × U → WithLp 2 (E × ℝ) := fun q ↦
    WithLp.toLp 2
      (g₀ (WithLp.ofLp q.1).1 + ∑ k : Fin m, (q.2.1 k) • g k (WithLp.ofLp q.1).1,
       hL (WithLp.ofLp q.1).1 + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (q.2.1 k) ^ 2)
  have hfderiv_aug : ∀ (p : WithLp 2 (E × ℝ)) (v : U),
      fderiv ℝ (fun q ↦ fAug (q, v)) p =
        toLpL.comp (((fderiv ℝ g₀ (WithLp.ofLp p).1 +
          ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1).prod
            (fderiv ℝ hL (WithLp.ofLp p).1)).comp fstL) := fun p v ↦ by
    have h1 : HasFDerivAt (fun y : E ↦ g₀ y + ∑ k : Fin m, (v.1 k) • g k y)
        (fderiv ℝ g₀ (WithLp.ofLp p).1 +
          ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1) (WithLp.ofLp p).1 := by
      refine (hg₀_c1.differentiable one_ne_zero _).hasFDerivAt.add ?_
      exact HasFDerivAt.fun_sum fun k _ ↦
        ((hg_c1 k).differentiable one_ne_zero _).hasFDerivAt.const_smul (v.1 k)
    have h2 : HasFDerivAt (fun y : E ↦ hL y + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (v.1 k) ^ 2)
        (fderiv ℝ hL (WithLp.ofLp p).1) (WithLp.ofLp p).1 :=
      ((hhL_c1.differentiable one_ne_zero _).hasFDerivAt).add_const _
    exact (toLpL.hasFDerivAt.comp p ((h1.prodMk h2).comp p fstL.hasFDerivAt)).fderiv
  -- Global bounds `M`, `L` for `fAug` and its state Jacobian.
  have hK : IsCompact (tsupport (χ : E → ℝ)) := χ.hasCompactSupport
  obtain ⟨Cg₀, hCg₀_nn, hCg₀⟩ := exists_bound_of_compact_support hK hg₀_c1.continuous
    fun y hy ↦ by simp [g₀, image_eq_zero_of_notMem_tsupport hy]
  choose Cg hCg_nn hCg using fun k : Fin m ↦ exists_bound_of_compact_support hK (hg_c1 k).continuous
    fun y hy ↦ by simp [g, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨ChL, hChL_nn, hChL⟩ := exists_bound_of_compact_support hK hhL_c1.continuous
    fun y hy ↦ by simp [hL, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨Dg₀, hDg₀_nn, hDg₀⟩ := exists_bound_of_compact_support hK
    (hg₀_c1.continuous_fderiv one_ne_zero)
    fun y hy ↦ fderiv_bump_smul_eq_zero_of_notMem_tsupport hy
  choose Dg hDg_nn hDg using fun k : Fin m ↦ exists_bound_of_compact_support hK
    ((hg_c1 k).continuous_fderiv one_ne_zero)
    fun y hy ↦ fderiv_bump_smul_eq_zero_of_notMem_tsupport hy
  obtain ⟨DhL, hDhL_nn, hDhL⟩ := exists_bound_of_compact_support hK
    (hhL_c1.continuous_fderiv one_ne_zero)
    fun y hy ↦ fderiv_bump_smul_eq_zero_of_notMem_tsupport (g := L₀) hy
  let M : ℝ := ‖toLpL‖ * ((Cg₀ + ∑ k : Fin m, uMax k * Cg k) +
    (ChL + (1 / 2 : ℝ) * ∑ k : Fin m, |c k| * (uMax k) ^ 2))
  let L : ℝ := ‖toLpL‖ * ((Dg₀ + ∑ k : Fin m, uMax k * Dg k) + DhL) * ‖fstL‖
  have hCg_sum_nn : 0 ≤ Cg₀ + ∑ k : Fin m, uMax k * Cg k :=
    add_nonneg hCg₀_nn (Finset.sum_nonneg fun k _ ↦ mul_nonneg (huMax k) (hCg_nn k))
  have hCh_sum_nn : 0 ≤ ChL + (1 / 2 : ℝ) * ∑ k : Fin m, |c k| * (uMax k) ^ 2 :=
    add_nonneg hChL_nn (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hDg0_nn : 0 ≤ Dg₀ + ∑ k : Fin m, uMax k * Dg k :=
    add_nonneg hDg₀_nn (Finset.sum_nonneg fun k _ ↦ mul_nonneg (huMax k) (hDg_nn k))
  have hDg_sum_nn : 0 ≤ (Dg₀ + ∑ k : Fin m, uMax k * Dg k) + DhL :=
    add_nonneg hDg0_nn hDhL_nn
  have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg _) (add_nonneg hCg_sum_nn hCh_sum_nn)
  have hL_nn : 0 ≤ L := mul_nonneg (mul_nonneg (norm_nonneg _) hDg_sum_nn) (norm_nonneg _)
  have hfAug_reg : IsRegularControlField fAug M L := by
    refine ⟨hM_nn, hL_nn, ?_, ?_, ?_, ?_, ?_⟩
    · have hc1 : Continuous (fun q : WithLp 2 (E × ℝ) × U ↦
          g₀ (WithLp.ofLp q.1).1 + ∑ k : Fin m, (q.2.1 k) • g k (WithLp.ofLp q.1).1) :=
        (hg₀_c1.continuous.comp (fstL.continuous.comp continuous_fst)).add
          (continuous_finsetSum _ fun k _ ↦
            ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).smul
              ((hg_c1 k).continuous.comp (fstL.continuous.comp continuous_fst)))
      have hc2 : Continuous (fun q : WithLp 2 (E × ℝ) × U ↦
          hL (WithLp.ofLp q.1).1 + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (q.2.1 k) ^ 2) :=
        (hhL_c1.continuous.comp (fstL.continuous.comp continuous_fst)).add
          (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
            continuous_const.mul (((continuous_apply k).comp
              (continuous_subtype_val.comp continuous_snd)).pow 2)))
      exact toLpL.continuous.comp (hc1.prodMk hc2)
    · intro v
      have hc1 : ContDiff ℝ 1 (fun q : WithLp 2 (E × ℝ) ↦
          g₀ (WithLp.ofLp q).1 + ∑ k : Fin m, (v.1 k) • g k (WithLp.ofLp q).1) :=
        (hg₀_c1.comp fstL.contDiff).add
          (ContDiff.sum fun k _ ↦ contDiff_const.smul ((hg_c1 k).comp fstL.contDiff))
      have hc2 : ContDiff ℝ 1 (fun q : WithLp 2 (E × ℝ) ↦
          hL (WithLp.ofLp q).1 + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (v.1 k) ^ 2) :=
        (hhL_c1.comp fstL.contDiff).add contDiff_const
      exact toLpL.contDiff.comp (hc1.prodMk hc2)
    · have heq : (fun q : WithLp 2 (E × ℝ) × U ↦ fderiv ℝ (fun p ↦ fAug (p, q.2)) q.1) =
          fun q ↦ toLpL.comp (((fderiv ℝ g₀ (WithLp.ofLp q.1).1 +
            ∑ k : Fin m, (q.2.1 k) • fderiv ℝ (g k) (WithLp.ofLp q.1).1).prod
              (fderiv ℝ hL (WithLp.ofLp q.1).1)).comp fstL) := by
        ext q : 1; exact hfderiv_aug q.1 q.2
      rw [heq]
      have h1 : Continuous (fun q : WithLp 2 (E × ℝ) × U ↦
          fderiv ℝ g₀ (WithLp.ofLp q.1).1 +
            ∑ k : Fin m, (q.2.1 k) • fderiv ℝ (g k) (WithLp.ofLp q.1).1) :=
        ((hg₀_c1.continuous_fderiv one_ne_zero).comp (fstL.continuous.comp continuous_fst)).add
          (continuous_finsetSum _ fun k _ ↦
            ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).smul
              (((hg_c1 k).continuous_fderiv one_ne_zero).comp
                (fstL.continuous.comp continuous_fst)))
      have h2 : Continuous (fun q : WithLp 2 (E × ℝ) × U ↦ fderiv ℝ hL (WithLp.ofLp q.1).1) :=
        (hhL_c1.continuous_fderiv one_ne_zero).comp (fstL.continuous.comp continuous_fst)
      let prodCLE : ((E →L[ℝ] E) × (E →L[ℝ] ℝ)) ≃L[ℝ] (E →L[ℝ] E × ℝ) :=
        ContinuousLinearMap.prodL ℝ
      have hprod : Continuous (fun q : WithLp 2 (E × ℝ) × U ↦
          (fderiv ℝ g₀ (WithLp.ofLp q.1).1 +
            ∑ k : Fin m, (q.2.1 k) • fderiv ℝ (g k) (WithLp.ofLp q.1).1).prod
              (fderiv ℝ hL (WithLp.ofLp q.1).1)) := prodCLE.continuous.comp (h1.prodMk h2)
      exact (ContinuousLinearMap.compL ℝ (WithLp 2 (E × ℝ)) (E × ℝ) (WithLp 2 (E × ℝ))
          toLpL).continuous.comp
        (((ContinuousLinearMap.compL ℝ (WithLp 2 (E × ℝ)) E (E × ℝ)).flip
          fstL).continuous.comp hprod)
    · intro p v
      have hv := mem_controlBox_iff.mp v.2
      have hb1 : ‖g₀ (WithLp.ofLp p).1 + ∑ k : Fin m, (v.1 k) • g k (WithLp.ofLp p).1‖ ≤
          Cg₀ + ∑ k : Fin m, uMax k * Cg k := by
        refine (norm_add_le _ _).trans (add_le_add (hCg₀ _) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ ?_)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv k).1]
        exact mul_le_mul (hv k).2 (hCg k _) (norm_nonneg _) (huMax k)
      have hb2 : ‖hL (WithLp.ofLp p).1 + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (v.1 k) ^ 2‖ ≤
          ChL + (1 / 2 : ℝ) * ∑ k : Fin m, |c k| * (uMax k) ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add (hChL _) ?_)
        rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ ?_)) (by positivity)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [(hv k).1, (hv k).2]) (abs_nonneg _)
      have hprod_le : ‖(g₀ (WithLp.ofLp p).1 + ∑ k : Fin m, (v.1 k) • g k (WithLp.ofLp p).1,
          hL (WithLp.ofLp p).1 + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (v.1 k) ^ 2)‖ ≤
          (Cg₀ + ∑ k : Fin m, uMax k * Cg k) +
            (ChL + (1 / 2 : ℝ) * ∑ k : Fin m, |c k| * (uMax k) ^ 2) := by
        rw [Prod.norm_def, max_le_iff]
        exact ⟨hb1.trans (le_add_of_nonneg_right hCh_sum_nn),
          hb2.trans (le_add_of_nonneg_left hCg_sum_nn)⟩
      exact (toLpL.le_opNorm _).trans (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
    · intro p v
      rw [hfderiv_aug p v]
      have hv := mem_controlBox_iff.mp v.2
      have hb1 : ‖fderiv ℝ g₀ (WithLp.ofLp p).1 +
          ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1‖ ≤
          Dg₀ + ∑ k : Fin m, uMax k * Dg k := by
        refine (norm_add_le _ _).trans (add_le_add (hDg₀ _) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ ?_)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv k).1]
        exact mul_le_mul (hv k).2 (hDg k _) (norm_nonneg _) (huMax k)
      have hb_prod : ‖(fderiv ℝ g₀ (WithLp.ofLp p).1 +
          ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1).prod
            (fderiv ℝ hL (WithLp.ofLp p).1)‖ ≤
          (Dg₀ + ∑ k : Fin m, uMax k * Dg k) + DhL := by
        refine ContinuousLinearMap.opNorm_le_bound _ hDg_sum_nn fun y ↦ ?_
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
        have h1 := ((fderiv ℝ g₀ (WithLp.ofLp p).1 +
          ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right hb1 (norm_nonneg y))
        have h2 := ((fderiv ℝ hL (WithLp.ofLp p).1).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hDhL _) (norm_nonneg y))
        exact ⟨h1.trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDhL_nn) (norm_nonneg y)),
          h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDg0_nn) (norm_nonneg y))⟩
      calc ‖toLpL.comp (((fderiv ℝ g₀ (WithLp.ofLp p).1 +
            ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1).prod
              (fderiv ℝ hL (WithLp.ofLp p).1)).comp fstL)‖
        _ ≤ ‖toLpL‖ * ‖((fderiv ℝ g₀ (WithLp.ofLp p).1 +
            ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1).prod
              (fderiv ℝ hL (WithLp.ofLp p).1)).comp fstL‖ := ContinuousLinearMap.opNorm_comp_le ..
        _ ≤ ‖toLpL‖ * (‖(fderiv ℝ g₀ (WithLp.ofLp p).1 +
            ∑ k : Fin m, (v.1 k) • fderiv ℝ (g k) (WithLp.ofLp p).1).prod
              (fderiv ℝ hL (WithLp.ofLp p).1)‖ * ‖fstL‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _)
        _ ≤ L := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb_prod (norm_nonneg fstL))
            (norm_nonneg toLpL)).trans_eq (by dsimp only [L]; ring)
  -- Build Ekeland control `u_ek` on `[0, T]` representing `u_star`.
  let u_box : ℝ → U := fun t ↦
    if h : u_star t ∈ controlBox uMax then ⟨u_star t, h⟩
    else ⟨0, mem_controlBox_iff.mpr fun k ↦ ⟨le_rfl, huMax k⟩⟩
  have hu_box_ae : (fun t ↦ (u_box t).1) =ᵐ[volume.restrict (Icc 0 T)] u_star := by
    filter_upwards [hu_mem] with t ht
    by_cases h : u_star t ∈ controlBox uMax
    · dsimp only [u_box]; split_ifs; rfl
    · exact absurd ht h
  have hu_box_meas : AEStronglyMeasurable u_box (volume.restrict (Icc 0 T)) :=
    ((hu_meas.congr hu_box_ae.symm).aemeasurable.subtype_mk
      (hfs := fun t ↦ (u_box t).2)).aestronglyMeasurable
  let u_ek : EkelandControl 0 T U := EkelandControl.mk u_box hu_box_meas
  have hrep_ae : (fun t ↦ (u_ek.rep t).1) =ᵐ[volume.restrict (Icc 0 T)] u_star := by
    filter_upwards [EkelandControl.rep_mk_ae (a := (0 : ℝ)) (b := T) u_box hu_box_meas, hu_box_ae]
      with t h1 h2; rw [h1, h2]
  have htoLpL : ∀ p : E × ℝ, toLpL p = WithLp.toLp 2 p := fun _ ↦ rfl
  have hfstL_apply : ∀ p : WithLp 2 (E × ℝ), fstL p = p.ofLp.1 := fun _ ↦ rfl
  have hfst_mk : ∀ (a : E) (b : ℝ), fstL (WithLp.toLp 2 (a, b)) = a := fun _ _ ↦ rfl
  have hsnd_mk : ∀ (a : E) (b : ℝ), sndL (WithLp.toLp 2 (a, b)) = b := fun _ _ ↦ rfl
  -- Identify the augmented trajectory `X_star = controlTraj hfAug_reg hT.le (x₀, 0) u_ek`.
  let X₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, (0 : ℝ))
  let X_star := controlTraj hfAug_reg hT.le X₀ u_ek
  let z_star : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..t, (L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2)
  have hz_int : IntegrableOn
      (fun s ↦ L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2) (Icc 0 T) :=
    (hL₀.continuous.comp_continuousOn hx_cont).integrableOn_Icc.add
      ((integrable_finsetSum _ fun k _ ↦
        (integrableOn_controlBox_sq hu_meas hu_mem k).const_mul (c k)).const_mul _)
  have hX_star_eq : EqOn (fun t ↦ WithLp.toLp 2 (x_star t, z_star t)) X_star (Icc 0 T) := by
    refine eqOn_controlTraj_of_eq_add_intervalIntegral hfAug_reg hT.le ?_ fun t ht ↦ ?_
    · have hz_cont : ContinuousOn z_star (Icc 0 T) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le hT.le ▸ hz_int)
        rwa [uIcc_of_le hT.le] at hprim
      exact toLpL.continuous.comp_continuousOn (hx_cont.prodMk hz_cont)
    · have hint_f := (hfAug_reg.isCaratheodoryLipschitzOn_control hT.le
        u_ek.aestronglyMeasurable_rep).integrableOn_comp
          (toLpL.continuous.comp_continuousOn (hx_cont.prodMk
            (by have hp := intervalIntegral.continuousOn_primitive_interval
                  (uIcc_of_le hT.le ▸ hz_int); rwa [uIcc_of_le hT.le] at hp)))
      have hcongr_aug : (∫ s in (0 : ℝ)..t, fAug (WithLp.toLp 2 (x_star s, z_star s), u_ek.rep s)) =
          ∫ s in (0 : ℝ)..t, WithLp.toLp 2
            (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s),
             L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hrep_ae] with s hs hst
        rw [uIoc_of_le ht.1] at hst
        have hsIcc : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
        have hχ1 : χ (x_star s) = 1 :=
          χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact (hR s hsIcc).le)
        simp only [fAug, g₀, g, hL, hχ1, one_smul, one_mul, hs hsIcc]
      rw [hcongr_aug]
      have h1_ii : IntervalIntegrable
          (fun s ↦ F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s)) volume 0 t := by
        have hcomp := (fstL.integrable_comp (hint_f.mono_set (Icc_subset_Icc_right ht.2)))
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        refine hcomp.congr ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hrep_ae,
          ae_restrict_mem measurableSet_Icc] with s hs hsIcc
        have hχ1 : χ (x_star s) = 1 :=
          χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (hR s (Icc_subset_Icc_right ht.2 hsIcc)).le)
        dsimp only [Function.comp_def]
        rw [htoLpL]
        dsimp only [fAug]
        rw [hfst_mk]
        simp only [g₀, g, hχ1, one_smul, hs]
      have h2_ii : IntervalIntegrable
          (fun s ↦ L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hz_int.mono_set (Icc_subset_Icc_right ht.2))
      have hp_ii : IntervalIntegrable (fun s ↦
          (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s),
           L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2)) volume 0 t :=
        ⟨h1_ii.1.prodMk h2_ii.1, h1_ii.2.prodMk h2_ii.2⟩
      rw [show (fun s ↦ WithLp.toLp 2
            (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s),
             L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2)) =
          fun s ↦ toLpL (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s),
            L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2) from rfl,
        toLpL.intervalIntegral_comp_comm hp_ii, htoLpL]
      apply WithLp.ofLp_injective 2
      have h1 : (ContinuousLinearMap.fst ℝ E ℝ) (∫ s in (0 : ℝ)..t,
            (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s),
             L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2)) =
          ∫ s in (0 : ℝ)..t, (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s)) :=
        ((ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm hp_ii).symm
      have h2 : (ContinuousLinearMap.snd ℝ E ℝ) (∫ s in (0 : ℝ)..t,
            (F₀ (x_star s) + ∑ k : Fin m, u_star s k • F k (x_star s),
             L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2)) =
          ∫ s in (0 : ℝ)..t, (L₀ (x_star s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star s k) ^ 2) :=
        ((ContinuousLinearMap.snd ℝ E ℝ).intervalIntegral_comp_comm hp_ii).symm
      dsimp only [X₀]
      change (x_star t, z_star t) =
        (x₀ + (ContinuousLinearMap.fst ℝ E ℝ) (∫ s in (0 : ℝ)..t, _),
         0 + (ContinuousLinearMap.snd ℝ E ℝ) (∫ s in (0 : ℝ)..t, _))
      rw [h1, h2, ← hx_sol t ht, zero_add]
  have hx_star_fst : ∀ t ∈ Icc 0 T, (WithLp.ofLp (X_star t)).1 = x_star t := fun t ht ↦ by
    rw [← hX_star_eq ht]
  -- Construct backward adjoint `p_aug` with terminal condition `p_T = (0, -1)`.
  let p_T : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (-1 : ℝ))
  obtain ⟨p_aug, hp_ac, hp_T, hp_sol, hp_deriv, -⟩ :=
    existsUnique_controlAdjoint hfAug_reg hT.le X₀ u_ek p_T
  have hp_cont : ContinuousOn p_aug (Icc 0 T) := uIcc_of_le hT.le ▸ hp_ac.continuousOn
  -- Compute `(controlJacobian s).adjoint (p_aug s)` explicitly for `s ∈ Icc 0 T`.
  have hadj_eq : ∀ s ∈ Icc 0 T, (controlJacobian hfAug_reg hT.le X₀ u_ek s).adjoint (p_aug s) =
      WithLp.toLp 2
        ((fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, (u_ek.rep s).1 k • F k y) (x_star s)).adjoint
            (WithLp.ofLp (p_aug s)).1 +
          (WithLp.ofLp (p_aug s)).2 • gradient L₀ (x_star s), (0 : ℝ)) := by
    intro s hs
    have hball : x_star s ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact hR s hs
    have hχ_ev : (χ : E → ℝ) =ᶠ[𝓝 (x_star s)] 1 := χ.eventuallyEq_one_of_mem_ball hball
    have hg₀_fd : fderiv ℝ g₀ (x_star s) = fderiv ℝ F₀ (x_star s) :=
      Filter.EventuallyEq.fderiv_eq (hχ_ev.mono fun y hy ↦ by simp [g₀, hy])
    have hg_fd : ∀ k, fderiv ℝ (g k) (x_star s) = fderiv ℝ (F k) (x_star s) := fun k ↦
      Filter.EventuallyEq.fderiv_eq (hχ_ev.mono fun y hy ↦ by simp [g, hy])
    have hhL_fd : fderiv ℝ hL (x_star s) = fderiv ℝ L₀ (x_star s) :=
      Filter.EventuallyEq.fderiv_eq (hχ_ev.mono fun y hy ↦ by simp [hL, hy])
    have hB_fd : fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, (u_ek.rep s).1 k • F k y) (x_star s) =
        fderiv ℝ F₀ (x_star s) + ∑ k : Fin m, (u_ek.rep s).1 k • fderiv ℝ (F k) (x_star s) := by
      have h1 := (hF₀.differentiable one_ne_zero (x_star s)).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ ∑ k : Fin m, (u_ek.rep s).1 k • F k y)
          (∑ k : Fin m, (u_ek.rep s).1 k • fderiv ℝ (F k) (x_star s)) (x_star s) :=
        HasFDerivAt.fun_sum fun k _ ↦
          ((hF k).differentiable one_ne_zero (x_star s)).hasFDerivAt.const_smul _
      exact (h1.add h2).fderiv
    refine ext_inner_right ℝ fun q ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, controlJacobian_def,
      hfderiv_aug (X_star s) (u_ek.rep s), hx_star_fst s hs, hg₀_fd, hhL_fd]
    simp_rw [hg_fd, ← hB_fd]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [htoLpL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      hfstL_apply, ContinuousLinearMap.adjoint_inner_left, inner_add_left, inner_smul_left,
      inner_gradient_left, RCLike.conj_to_real, Real.inner_apply, zero_mul, add_zero]
  have hint_adj_pos :
      IntegrableOn (fun s ↦ (controlJacobian hfAug_reg hT.le X₀ u_ek s).adjoint (p_aug s))
        (Icc 0 T) := by
    have hint_adj := (ODE.isCaratheodoryLipschitzOn_neg_adjoint hT.le
      (aestronglyMeasurable_controlJacobian hfAug_reg hT.le X₀ u_ek)
      (integrableOn_norm_controlJacobian hfAug_reg hT.le X₀ u_ek)
      (integrableOn_zero (μ := volume))).integrableOn_comp hp_cont
    exact hint_adj.neg.congr (Eventually.of_forall fun s ↦ by
      simp only [Pi.neg_apply, sub_zero, neg_neg])
  -- Second adjoint coordinate is identically `-1`.
  have hp_snd : ∀ t ∈ Icc 0 T, (WithLp.ofLp (p_aug t)).2 = -1 := fun t ht ↦ by
    have hpt := hp_sol t ht
    have hcomp := congrArg sndL hpt
    have hint_pos : IntervalIntegrable
        (fun s ↦ (controlJacobian hfAug_reg hT.le X₀ u_ek s).adjoint (p_aug s)) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hint_adj_pos.mono_set (Icc_subset_Icc_left ht.1))
    rw [map_add, ← sndL.intervalIntegral_comp_comm hint_pos] at hcomp
    have hzero : (∫ s in t..T,
        sndL ((controlJacobian hfAug_reg hT.le X₀ u_ek s).adjoint (p_aug s))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_le ht.2] at hs
        rw [hadj_eq s ⟨ht.1.trans hs.1, hs.2⟩, hsnd_mk]]
      exact intervalIntegral.integral_zero
    rw [hzero, add_zero] at hcomp
    simpa [sndL, p_T] using hcomp
  let lam : ℝ → E := fun t ↦ (WithLp.ofLp (p_aug t)).1
  have hlam_cont : ContinuousOn lam (Icc 0 T) := fstL.continuous.comp_continuousOn hp_cont
  have hlam_T : lam T = 0 := by simp [lam, hp_T, p_T]
  have hlam_sol : ∀ t ∈ Icc 0 T, lam t = ∫ s in t..T,
      ((fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, u_star s k • F k y) (x_star s)).adjoint (lam s) -
        gradient L₀ (x_star s)) := fun t ht ↦ by
    have hpt := hp_sol t ht
    have hcomp := congrArg fstL hpt
    have hint_pos : IntervalIntegrable
        (fun s ↦ (controlJacobian hfAug_reg hT.le X₀ u_ek s).adjoint (p_aug s)) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hint_adj_pos.mono_set (Icc_subset_Icc_left ht.1))
    rw [map_add, ← fstL.intervalIntegral_comp_comm hint_pos] at hcomp
    have h0 : fstL p_T = 0 := rfl
    rw [h0, zero_add] at hcomp
    refine hcomp.trans (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hrep_ae] with s hs hst
    rw [uIoc_of_le ht.2] at hst
    have hsIcc : s ∈ Icc 0 T := ⟨ht.1.trans hst.1.le, hst.2⟩
    rw [hadj_eq s hsIcc, hp_snd s hsIcc, hfst_mk, hs hsIcc, neg_one_smul, sub_eq_add_neg]
  have hlam_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam
      (gradient L₀ (x_star t) -
        (fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, u_star t k • F k y) (x_star t)).adjoint (lam t))
      t := by
    filter_upwards [hp_deriv, hrep_ae, ae_restrict_mem measurableSet_Icc] with t hdt hrt ht
    have h1 : HasDerivAt lam
        (-(fstL ((controlJacobian hfAug_reg hT.le X₀ u_ek t).adjoint (p_aug t)))) t := by
      rw [← map_neg]
      exact fstL.hasFDerivAt.comp_hasDerivAt t hdt
    rw [hadj_eq t ht, hp_snd t ht, hfst_mk, hrt, neg_one_smul] at h1
    exact h1.congr_deriv (by dsimp only [lam]; abel)
  -- Needle variation optimality: for small `ε > 0`, perturbed trajectory stays in `closedBall 0 R`.
  obtain ⟨t_max, ht_max, ht_isMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hT.le⟩ hx_cont.norm
  set δ : ℝ := R - ‖x_star t_max‖
  have hδ_pos : 0 < δ := sub_pos.mpr (hR t_max ht_max)
  have hneedle_ae := ae_forall_tendsto_inner_needle_variation hfAug_reg hT.le X₀ p_T u_ek hp_cont
    hp_sol
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hneedle_ae
  have hmax_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ controlBox uMax,
      -L₀ (x_star t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (v k) ^ 2 +
        inner ℝ (lam t) (F₀ (x_star t) + ∑ k : Fin m, v k • F k (x_star t)) ≤
      -L₀ (x_star t) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_star t k) ^ 2 +
        inner ℝ (lam t) (F₀ (x_star t) + ∑ k : Fin m, u_star t k • F k (x_star t)) := by
    filter_upwards [hneedle_ae, hrep_ae, ae_restrict_mem measurableSet_Icc] with
        τ hτ hrepτ hτIcc v hv
    let vU : U := ⟨v, hv⟩
    have htend := hτ vU
    have hnonpos : inner ℝ (p_aug τ) (fAug (X_star τ, vU) - fAug (X_star τ, u_ek.rep τ)) ≤ 0 := by
      refine le_of_tendsto htend ?_
      set ε₀ : ℝ := δ / (‖fstL‖ * (2 * M * Real.exp (L * (T - 0))) + 1)
      have hε₀_pos : 0 < ε₀ := div_pos hδ_pos (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      let u_ε := u_ek.needle τ ε vU
      let X_ε := controlTraj hfAug_reg hT.le X₀ u_ε
      let x_ε : ℝ → E := fun t ↦ (WithLp.ofLp (X_ε t)).1
      let z_ε : ℝ → ℝ := fun t ↦ (WithLp.ofLp (X_ε t)).2
      let u_ε_fun : ℝ → (Fin m → ℝ) := fun t ↦ (u_ε.rep t).1
      have hx_ε_R : ∀ t ∈ Icc 0 T, ‖x_ε t‖ ≤ R := fun t ht ↦ by
        have hbd := norm_controlTraj_sub_le hfAug_reg hT.le X₀ X₀ u_ε u_ek t ht
        rw [sub_self, norm_zero, zero_add] at hbd
        have hd : dist u_ε u_ek ≤ ε :=
          (u_ek.dist_needle_le τ ε vU).trans_eq (max_eq_left hε.1.le)
        have hdiff : ‖x_ε t - x_star t‖ ≤ ‖fstL‖ * (2 * M * Real.exp (L * (T - 0))) * ε := by
          have hfx : x_ε t - x_star t = fstL (X_ε t - X_star t) := by
            rw [map_sub]; exact congrArg (x_ε t - ·) (hx_star_fst t ht).symm
          rw [hfx]
          calc ‖fstL (X_ε t - X_star t)‖
            _ ≤ ‖fstL‖ * ‖X_ε t - X_star t‖ := fstL.le_opNorm _
            _ ≤ ‖fstL‖ * (2 * M * dist u_ε u_ek * Real.exp (L * (T - 0))) :=
                mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
            _ ≤ ‖fstL‖ * (2 * M * ε * Real.exp (L * (T - 0))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd (by positivity))
                  (Real.exp_nonneg _)) (norm_nonneg _)
            _ = ‖fstL‖ * (2 * M * Real.exp (L * (T - 0))) * ε := by ring
        have hlt_δ : ‖fstL‖ * (2 * M * Real.exp (L * (T - 0))) * ε < δ := by
          have h1 : (‖fstL‖ * (2 * M * Real.exp (L * (T - 0))) + 1) * ε < δ :=
            (lt_div_iff₀ (by positivity)).mp hε.2 |>.trans_eq rfl |> fun h ↦ by
              rwa [mul_comm] at h
          nlinarith [hε.1]
        have hx_le : ‖x_star t‖ ≤ ‖x_star t_max‖ := ht_isMax ht
        have htri : ‖x_ε t‖ ≤ ‖x_star t‖ + ‖x_ε t - x_star t‖ := by
          simpa only [add_sub_cancel] using norm_add_le (x_star t) (x_ε t - x_star t)
        linarith
      have hX_ε_int : IntegrableOn (fun s ↦ fAug (X_ε s, u_ε.rep s)) (Icc 0 T) :=
        (hfAug_reg.isCaratheodoryLipschitzOn_control hT.le
          u_ε.aestronglyMeasurable_rep).integrableOn_comp
            (continuousOn_controlTraj hfAug_reg hT.le X₀ u_ε)
      have hfst_mk : ∀ (a : E) (b : ℝ), fstL (WithLp.toLp 2 (a, b)) = a := fun _ _ ↦ rfl
      have hsnd_mk : ∀ (a : E) (b : ℝ), sndL (WithLp.toLp 2 (a, b)) = b := fun _ _ ↦ rfl
      have hx_ε_adm : IsAdmissibleBoxTraj F₀ F uMax T x₀ x_ε u_ε_fun := by
        refine ⟨continuous_subtype_val.comp_aestronglyMeasurable u_ε.aestronglyMeasurable_rep,
          Eventually.of_forall fun t ↦ (u_ε.rep t).2,
          fstL.continuous.comp_continuousOn (continuousOn_controlTraj hfAug_reg hT.le X₀ u_ε),
          fun t ht ↦ ?_⟩
        have hsol_ε := congrArg fstL
          (controlTraj_eq_add_intervalIntegral hfAug_reg hT.le X₀ u_ε t ht)
        have hf_ii : IntervalIntegrable (fun s ↦ fAug (X_ε s, u_ε.rep s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hX_ε_int.mono_set (Icc_subset_Icc_right ht.2))
        rw [map_add, ← fstL.intervalIntegral_comp_comm hf_ii] at hsol_ε
        refine hsol_ε.trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
        rw [uIcc_of_le ht.1] at hs
        have hχ1 : χ (x_ε s) = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hx_ε_R s ⟨hs.1, hs.2.trans ht.2⟩)
        dsimp only [fAug]
        rw [hfst_mk]
        simp only [g₀, g, hχ1, one_smul, x_ε, u_ε_fun]
      have hz_ε_T : z_ε T = -quadraticBolzaObj L₀ c T x_ε u_ε_fun := by
        have hsol_ε := congrArg sndL
          (controlTraj_eq_add_intervalIntegral hfAug_reg hT.le X₀ u_ε T (right_mem_Icc.mpr hT.le))
        have hf_ii : IntervalIntegrable (fun s ↦ fAug (X_ε s, u_ε.rep s)) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hX_ε_int
        rw [map_add, ← sndL.intervalIntegral_comp_comm hf_ii] at hsol_ε
        have h0 : sndL X₀ = 0 := rfl
        rw [h0, zero_add] at hsol_ε
        rw [quadraticBolzaObj_apply, ← intervalIntegral.integral_neg]
        refine hsol_ε.trans (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [uIcc_of_le hT.le] at hs
        have hχ1 : χ (x_ε s) = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hx_ε_R s hs)
        dsimp only [fAug]
        rw [hsnd_mk]
        change hL (x_ε s) + (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_ε_fun s k) ^ 2 =
          -(-L₀ (x_ε s) - (1 / 2 : ℝ) * ∑ k : Fin m, c k * (u_ε_fun s k) ^ 2)
        simp only [hL, hχ1, one_mul]
        ring
      have hz_star_T : (WithLp.ofLp (X_star T)).2 = -quadraticBolzaObj L₀ c T x_star u_star := by
        rw [← hX_star_eq (right_mem_Icc.mpr hT.le)]
        simp only [z_star, quadraticBolzaObj_apply, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hinner_eq : inner ℝ p_T (X_ε T - X_star T) =
          quadraticBolzaObj L₀ c T x_ε u_ε_fun - quadraticBolzaObj L₀ c T x_star u_star := by
        rw [WithLp.prod_inner_apply]
        simp only [p_T, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
          inner_zero_left, zero_add, Real.inner_apply, z_ε, hz_ε_T, hz_star_T]
        ring
      rw [hinner_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.1.le)
        (sub_nonpos.mpr (hopt x_ε u_ε_fun hx_ε_adm hx_ε_R))
    have hχτ : χ (x_star τ) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hR τ hτIcc).le)
    rw [inner_sub_right, sub_nonpos, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hnonpos
    simp only [fAug, hx_star_fst τ hτIcc, g₀, g, hL, hχτ, one_smul, one_mul,
      hp_snd τ hτIcc, Real.inner_apply, vU, hrepτ] at hnonpos
    dsimp only [lam]
    linarith
  exact ⟨lam, hlam_cont, hlam_T, hlam_sol, hlam_deriv, hmax_ae⟩

end Pontryagin

/-! ### Explicit saturated box feedback characterization -/

section BoxFeedback

/-- **Closed-form unique maximizer of a strictly concave separable quadratic on a control box.**
If `0 ≤ uMax k` and `0 < c k` for all `k : Fin m`, and `u ∈ controlBox uMax` maximizes
`v ↦ -(1 / 2) * ∑ k, c k * (v k) ^ 2 + ∑ k, v k * a k` over `controlBox uMax`, then
`u k = min (uMax k) (max 0 (a k / c k))` for every `k : Fin m`. -/
theorem box_quadratic_maximizer_eq {m : ℕ} {uMax c a u : Fin m → ℝ}
    (huMax : ∀ k, 0 ≤ uMax k) (hc : ∀ k, 0 < c k) (hu : u ∈ controlBox uMax)
    (hmax : ∀ v ∈ controlBox uMax,
      -(1 / 2 : ℝ) * ∑ k : Fin m, c k * (v k) ^ 2 + ∑ k : Fin m, v k * a k ≤
      -(1 / 2 : ℝ) * ∑ k : Fin m, c k * (u k) ^ 2 + ∑ k : Fin m, u k * a k) :
    ∀ k : Fin m, u k = min (uMax k) (max 0 (a k / c k)) := by
  let v : Fin m → ℝ := fun k ↦ min (uMax k) (max 0 (a k / c k))
  have hv_mem : v ∈ controlBox uMax :=
    mem_controlBox_iff.mpr fun k ↦ ⟨le_min (huMax k) (le_max_left 0 _), min_le_left _ _⟩
  have hterm : ∀ k : Fin m, (1 / 2 : ℝ) * c k * (u k - v k) ^ 2 ≤
      (-(1 / 2 : ℝ) * (c k * (v k) ^ 2) + v k * a k) -
        (-(1 / 2 : ℝ) * (c k * (u k) ^ 2) + u k * a k) := fun k ↦ by
    have huk := (mem_controlBox_iff.mp hu) k
    have hck := hc k
    have hgrad : 0 ≤ (a k - c k * v k) * (v k - u k) := by
      rcases le_total (a k / c k) 0 with h0 | h0
      · have hvk : v k = 0 := by
          dsimp only [v]; rw [max_eq_left h0, min_eq_right (huMax k)]
        have hak : a k ≤ 0 := by
          by_contra h
          push Not at h
          exact absurd (div_pos h hck) h0.not_gt
        rw [hvk]; nlinarith [huk.1]
      · rcases le_total (a k / c k) (uMax k) with h1 | h1
        · have hvk : v k = a k / c k := by
            dsimp only [v]; rw [max_eq_right h0, min_eq_right h1]
          rw [hvk, mul_div_cancel₀ _ hck.ne', sub_self, zero_mul]
        · have hvk : v k = uMax k := by
            dsimp only [v]; rw [max_eq_right h0, min_eq_left h1]
          have hak : c k * uMax k ≤ a k := by
            have := mul_le_mul_of_nonneg_left h1 hck.le
            rwa [mul_div_cancel₀ _ hck.ne'] at this
          rw [hvk]; nlinarith [huk.2]
    linarith [show (-(1 / 2 : ℝ) * (c k * (v k) ^ 2) + v k * a k) -
      (-(1 / 2 : ℝ) * (c k * (u k) ^ 2) + u k * a k) =
      (1 / 2 : ℝ) * c k * (u k - v k) ^ 2 + (a k - c k * v k) * (v k - u k) by ring]
  have hsum_nonpos : ∑ k : Fin m, (1 / 2 : ℝ) * c k * (u k - v k) ^ 2 ≤ 0 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    have h2 := hmax v hv_mem
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith
  have hsum_zero : ∑ k : Fin m, (1 / 2 : ℝ) * c k * (u k - v k) ^ 2 = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hc k).le) (sq_nonneg _))
  intro k
  have hk0 : (1 / 2 : ℝ) * c k * (u k - v k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hc j).le) (sq_nonneg _)).mp
        hsum_zero k (Finset.mem_univ k)
  have hsq0 : (u k - v k) ^ 2 = 0 :=
    (mul_eq_zero.mp hk0).resolve_left (mul_pos (by positivity) (hc k)).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- **Pontryagin saturated-box feedback characterization.**
Combining `Dynamics.pontryagin_maximizer_quadraticBolza_box` with
`Dynamics.box_quadratic_maximizer_eq` under strictly positive quadratic penalties `0 < c k`, the
box-projection feedback law `u_star t k = min (uMax k) (max 0 (⟪lam t, F k (x_star t)⟫ / c k))`
almost everywhere on `[0, T]`. -/
theorem ae_eq_box_quadratic_maximizer_of_pontryagin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {F₀ : E → E} {F : Fin m → E → E}
    {L₀ : E → ℝ} {uMax c : Fin m → ℝ} {T R : ℝ} {x₀ : E} {x_star : ℝ → E}
    {u_star : ℝ → (Fin m → ℝ)}
    (hT : 0 < T) (huMax : ∀ k, 0 ≤ uMax k) (hc : ∀ k, 0 < c k)
    (hF₀ : ContDiff ℝ 1 F₀) (hF : ∀ k, ContDiff ℝ 1 (F k)) (hL₀ : ContDiff ℝ 1 L₀)
    (hadm : IsAdmissibleBoxTraj F₀ F uMax T x₀ x_star u_star)
    (hR : ∀ t ∈ Set.Icc 0 T, ‖x_star t‖ < R)
    (hopt : ∀ x u, IsAdmissibleBoxTraj F₀ F uMax T x₀ x u →
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R) →
      quadraticBolzaObj L₀ c T x u ≤ quadraticBolzaObj L₀ c T x_star u_star) :
    ∃ lam : ℝ → E,
      ContinuousOn lam (Set.Icc 0 T) ∧ lam T = 0 ∧
      (∀ t ∈ Set.Icc 0 T, lam t = ∫ s in t..T,
        ((fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, u_star s k • F k y) (x_star s)).adjoint (lam s) -
          gradient L₀ (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt lam
        (gradient L₀ (x_star t) -
          (fderiv ℝ (fun y ↦ F₀ y + ∑ k : Fin m, u_star t k • F k y) (x_star t)).adjoint (lam t))
        t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ k : Fin m,
        u_star t k = min (uMax k) (max 0 (inner ℝ (lam t) (F k (x_star t)) / c k))) := by
  obtain ⟨lam, hcont, hT0, hsol, hderiv, hmax⟩ :=
    pontryagin_maximizer_quadraticBolza_box hT huMax hF₀ hF hL₀ hadm hR hopt
  refine ⟨lam, hcont, hT0, hsol, hderiv, ?_⟩
  have hu_mem := ((isAdmissibleBoxTraj_def ..).mp hadm).2.1
  filter_upwards [hmax, hu_mem] with t ht hut
  refine box_quadratic_maximizer_eq huMax hc hut fun v hv ↦ ?_
  have htv := ht v hv
  simp only [inner_add_right, inner_sum, inner_smul_right] at htv
  linarith

end BoxFeedback

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete scalar non-vacuity witness.**
For `x'(t) = u(t)`, `x(0) = 0`, `u(t) ∈ [0, 1]`, `L₀(x) = -x`, `c = 1`, `T = 1`, the unique optimal
trajectory-control pair is `u_star t 0 = 1 - t`, `x_star t = t - t ^ 2 / 2` with costate
`lam t = 1 - t` and optimal Bolza value `1 / 6`. -/
theorem quadraticBolza_scalar_witness :
    let F₀ : ℝ → ℝ := fun _ ↦ 0
    let F : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let L₀ : ℝ → ℝ := fun x ↦ -x
    let uMax : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let x_star : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2
    let u_star : ℝ → (Fin 1 → ℝ) := fun t _ ↦ 1 - t
    let lam : ℝ → ℝ := fun t ↦ 1 - t
    IsAdmissibleBoxTraj F₀ F uMax 1 0 x_star u_star ∧
    (∀ x u, IsAdmissibleBoxTraj F₀ F uMax 1 0 x u →
      quadraticBolzaObj L₀ c 1 x u ≤ quadraticBolzaObj L₀ c 1 x_star u_star) ∧
    quadraticBolzaObj L₀ c 1 x_star u_star = 1 / 6 ∧
    lam 1 = 0 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, lam t = ∫ s in t..(1 : ℝ),
      ((fderiv ℝ (fun y : ℝ ↦ F₀ y + ∑ k : Fin 1, u_star s k • F k y) (x_star s)).adjoint (lam s) -
        gradient L₀ (x_star s))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      u_star t 0 = min (uMax 0) (max 0 (inner ℝ (lam t) (F 0 (x_star t)) / c 0))) := by
  intro F₀ F L₀ uMax c x_star u_star lam
  have hx_star_adm : IsAdmissibleBoxTraj F₀ F uMax 1 0 x_star u_star := by
    refine ⟨(continuous_pi fun _ ↦ continuous_const.sub continuous_id).aestronglyMeasurable,
      (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ mem_controlBox_iff.mpr fun _ ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      (continuous_id.sub ((continuous_pow 2).div_const 2)).continuousOn, fun t _ ↦ ?_⟩
    have hd : ∀ s, HasDerivAt x_star (1 - s) s := fun s ↦ by
      have h1 := hasDerivAt_id' s
      have h2 := ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring : 2 * s ^ 1 / 2 = s)
      exact h1.sub h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_const.sub continuous_id).intervalIntegrable 0 t)
    simp only [F₀, F, u_star, Fin.sum_univ_one, smul_eq_mul, mul_one, zero_add, hftc, x_star]
    ring
  have hval_star : quadraticBolzaObj L₀ c 1 x_star u_star = 1 / 6 := by
    rw [quadraticBolzaObj_apply]
    have hfun : (fun t : ℝ ↦ -L₀ (x_star t) - (1 / 2 : ℝ) * ∑ k : Fin 1, c k * (u_star t k) ^ 2) =
        fun t ↦ 2 * t - t ^ 2 - 1 / 2 := by
      ext t; simp [L₀, x_star, c, u_star]; ring
    rw [hfun]
    have hd : ∀ s, HasDerivAt (fun r : ℝ ↦ r ^ 2 - r ^ 3 / 3 - r / 2) (2 * s - s ^ 2 - 1 / 2) s :=
      fun s ↦ (((hasDerivAt_pow 2 s).sub ((hasDerivAt_pow 3 s).div_const 3)).sub
        ((hasDerivAt_id' s).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have hgrad_L₀ : ∀ y : ℝ, gradient L₀ y = -1 := fun y ↦ by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_gradient_left]
    change (fderiv ℝ (-fun x : ℝ ↦ x) y) z = inner ℝ (-1) z
    rw [(hasDerivAt_id' y).neg.hasFDerivAt.fderiv]
    simp
  have hfd_const : ∀ (s : ℝ) (y : ℝ),
      fderiv ℝ (fun z : ℝ ↦ F₀ z + ∑ k : Fin 1, u_star s k • F k z) y = 0 := fun s y ↦ by
    have : (fun z : ℝ ↦ F₀ z + ∑ k : Fin 1, u_star s k • F k z) = fun _ ↦ u_star s 0 := by
      ext z; simp [F₀, F]
    rw [this]; exact fderiv_const_apply _
  have hbdd : ∃ R : ℝ, ∀ x u, IsAdmissibleBoxTraj F₀ F uMax 1 0 x u →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ≤ R := by
    refine ⟨1, fun x u hadm t ht ↦ ?_⟩
    have hadm' := (isAdmissibleBoxTraj_def ..).mp hadm
    rw [hadm'.2.2.2 t ht, zero_add]
    have hbd : ‖∫ s in (0 : ℝ)..t, (F₀ (x s) + ∑ k : Fin 1, u s k • F k (x s))‖ ≤ 1 * (t - 0) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
        intervalIntegrable_const).trans_eq (by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hadm'.2.1] with s hs hst
      have hk := (mem_controlBox_iff.mp (hs ⟨hst.1.le, hst.2.trans ht.2⟩)) 0
      simp only [F₀, F, Fin.sum_univ_one, smul_eq_mul, mul_one, zero_add, Real.norm_eq_abs,
        abs_of_nonneg hk.1]
      exact hk.2
    linarith [ht.2]
  obtain ⟨x_opt, u_opt, hopt_adm, hopt_max⟩ := exists_maximizer_quadraticBolza_box zero_lt_one
    (fun _ ↦ zero_le_one) continuous_const (fun _ ↦ continuous_const) continuous_neg
    (fun _ ↦ zero_le_one) ⟨x_star, u_star, hx_star_adm⟩ hbdd
  have hopt_R : ∀ t ∈ Icc (0 : ℝ) 1, ‖x_opt t‖ < 2 := fun t ht ↦ by
    obtain ⟨R, hR⟩ := hbdd
    have h1 : ‖x_opt t‖ ≤ 1 := by
      have hadm' := (isAdmissibleBoxTraj_def ..).mp hopt_adm
      rw [hadm'.2.2.2 t ht, zero_add]
      have hbd : ‖∫ s in (0 : ℝ)..t, (F₀ (x_opt s) + ∑ k : Fin 1, u_opt s k • F k (x_opt s))‖ ≤
          1 * (t - 0) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
          intervalIntegrable_const).trans_eq (by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hadm'.2.1] with s hs hst
        have hk := (mem_controlBox_iff.mp (hs ⟨hst.1.le, hst.2.trans ht.2⟩)) 0
        simp only [F₀, F, Fin.sum_univ_one, smul_eq_mul, mul_one, zero_add, Real.norm_eq_abs,
          abs_of_nonneg hk.1]
        exact hk.2
      linarith [ht.2]
    linarith
  obtain ⟨lam_opt, -, -, hlam_opt_sol, -, hu_opt_ae⟩ :=
    ae_eq_box_quadratic_maximizer_of_pontryagin zero_lt_one (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_lt_one) contDiff_const (fun _ ↦ contDiff_const) contDiff_neg
      hopt_adm hopt_R (fun x u hadm _ ↦ hopt_max x u hadm)
  have hlam_opt_eq : ∀ t ∈ Icc (0 : ℝ) 1, lam_opt t = 1 - t := fun t ht ↦ by
    rw [hlam_opt_sol t ht]
    have hcongr : ∀ s, (fderiv ℝ (fun y : ℝ ↦ F₀ y + ∑ k : Fin 1, u_opt s k • F k y)
        (x_opt s)).adjoint (lam_opt s) - gradient L₀ (x_opt s) = 1 := fun s ↦ by
      have hfd0 : fderiv ℝ (fun y : ℝ ↦ F₀ y + ∑ k : Fin 1, u_opt s k • F k y) (x_opt s) = 0 := by
        have : (fun y : ℝ ↦ F₀ y + ∑ k : Fin 1, u_opt s k • F k y) = fun _ ↦ u_opt s 0 := by
          ext y; simp [F₀, F]
        rw [this]; exact fderiv_const_apply _
      have hzero : (0 : ℝ →L[ℝ] ℝ) (lam_opt s) = 0 := rfl
      rw [hfd0, map_zero, hzero, hgrad_L₀]; norm_num
    dsimp only [F₀, F, L₀] at hcongr
    rw [intervalIntegral.integral_congr fun s _ ↦ hcongr s, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  have hu_opt_eq : u_opt =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u_star := by
    filter_upwards [hu_opt_ae, ae_restrict_mem measurableSet_Icc] with t ht htIcc
    ext k; fin_cases k
    change u_opt t 0 = u_star t 0
    rw [ht 0, hlam_opt_eq t htIcc]
    simp only [Real.inner_apply, mul_one, div_one, u_star]
    rw [max_eq_right (by linarith [htIcc.2]), min_eq_right (by linarith [htIcc.1])]
  have hx_opt_eq : ∀ t ∈ Icc (0 : ℝ) 1, x_opt t = x_star t := fun t ht ↦ by
    rw [((isAdmissibleBoxTraj_def ..).mp hopt_adm).2.2.2 t ht,
      ((isAdmissibleBoxTraj_def ..).mp hx_star_adm).2.2.2 t ht]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_opt_eq] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    simp [F₀, F, hs ⟨hst.1.le, hst.2.trans ht.2⟩]
  have hobj_eq : quadraticBolzaObj L₀ c 1 x_opt u_opt = quadraticBolzaObj L₀ c 1 x_star u_star := by
    rw [quadraticBolzaObj_apply, quadraticBolzaObj_apply]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_opt_eq] with s hs hst
    rw [uIoc_of_le zero_le_one] at hst
    have hsIcc := Ioc_subset_Icc_self hst
    rw [hx_opt_eq s hsIcc, hs hsIcc]
  refine ⟨hx_star_adm, fun x u hadm ↦ (hopt_max x u hadm).trans_eq hobj_eq, hval_star,
    by simp [lam], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcongr : ∀ s, (fderiv ℝ (fun y : ℝ ↦ F₀ y + ∑ k : Fin 1, u_star s k • F k y)
        (x_star s)).adjoint (lam s) - gradient L₀ (x_star s) = 1 := fun s ↦ by
      have hzero : (0 : ℝ →L[ℝ] ℝ) (lam s) = 0 := rfl
      rw [hfd_const s (x_star s), map_zero, hzero, hgrad_L₀]
      norm_num
    dsimp only [lam]
    rw [intervalIntegral.integral_congr fun s _ ↦ hcongr s, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  · simp only [lam, F, c, uMax, Real.inner_apply, mul_one, div_one, u_star]
    rw [max_eq_right (by linarith [ht.2]), min_eq_right (by linarith [ht.1])]

/-- **Sharpness counterexample without compact control box or quadratic coercivity.**
For `x'(t) = u(t)`, `x(0) = 0`, `L₀(x) = -x`, `c = 0` on `[0, 1]` with the noncompact control set
`[0, ∞)`, constant controls `u_n ≡ n` yield objective value `n / 2 → +∞`, so no maximizer exists. -/
theorem not_exists_maximizer_quadraticBolza_noncompact_witness :
    let F₀ : ℝ → ℝ := fun _ ↦ 0
    let F : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let L₀ : ℝ → ℝ := fun x ↦ -x
    let c : Fin 1 → ℝ := fun _ ↦ 0
    let IsAdm : (ℝ → ℝ) → (ℝ → Fin 1 → ℝ) → Prop := fun x u ↦
      AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ u t 0) ∧
      ContinuousOn x (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x t = 0 + ∫ s in (0 : ℝ)..t, (F₀ (x s) + ∑ k : Fin 1, u s k • F k (x s))
    ¬ ∃ x_star u_star, IsAdm x_star u_star ∧
      ∀ x u, IsAdm x u →
        quadraticBolzaObj L₀ c 1 x u ≤ quadraticBolzaObj L₀ c 1 x_star u_star := by
  intro F₀ F L₀ c IsAdm ⟨x_star, u_star, _, hmax⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * quadraticBolzaObj L₀ c 1 x_star u_star)
  let x_n : ℝ → ℝ := fun t ↦ (n : ℝ) * t
  let u_n : ℝ → (Fin 1 → ℝ) := fun _ _ ↦ (n : ℝ)
  have hadn : IsAdm x_n u_n := by
    refine ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ Nat.cast_nonneg n,
      (continuous_const.mul continuous_id).continuousOn, fun t _ ↦ ?_⟩
    simp [F₀, F, x_n, u_n, mul_comm]
  have hval : quadraticBolzaObj L₀ c 1 x_n u_n = (n : ℝ) / 2 := by
    rw [quadraticBolzaObj_apply]
    have hfun : (fun t : ℝ ↦ -L₀ (x_n t) - (1 / 2 : ℝ) * ∑ k : Fin 1, c k * (u_n t k) ^ 2) =
        fun t ↦ (n : ℝ) * t := by ext t; simp [L₀, c, x_n]
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t ^ 2 / 2) ((n : ℝ) * s) s := fun s ↦
      (((hasDerivAt_pow 2 s).const_mul (n : ℝ)).div_const 2).congr_deriv (by ring)
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    ring
  linarith [hmax x_n u_n hadn]

end Witnesses

end Dynamics
