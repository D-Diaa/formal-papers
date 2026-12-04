module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Dynamics.Flow.TimeDependent
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Global ODE Transport Flows and Wasserstein Pushforward Stability

Develops global flow estimates for autonomous and nonautonomous Lipschitz ODEs on Banach spaces,
measure pushforward preservation of bounded support and absolute continuity, and equal-mass
Wasserstein pushforward stability estimates:

1. **Autonomous global flow estimates (`ODE.globalSolution`)**: displacement bounds for uniformly
   bounded vector fields, Grönwall vector-field perturbation bounds (`gronwallBound` and explicit
   `L > 0` / `L = 0` forms), spatial Lipschitz estimates, the bi-Lipschitz homeomorphism
   `ODE.globalSolutionHomeomorph`, and preservation of bounded support (`closedBall` null
   complements and topological `Measure.support`) and `≪ volume` under measure pushforward.
2. **Nonautonomous global flows (`ODE.nonautonomousFlow`)**: global existence, uniqueness, two-time
   semigroup composition, homeomorphism structure, Grönwall perturbation estimates, and measure
   preservation for time-continuous spatially-Lipschitz vector fields bounded along a reference
   point (`∃ M, ∀ t, ‖v t 0‖ ≤ M`), without assuming Lipschitz regularity in time.
3. **Equal-mass Wasserstein pushforward stability**: spatial Lipschitz contraction, displacement,
   and vector-field perturbation bounds for `TauCeti.wassersteinEDist` under autonomous and
   nonautonomous flows, together with a sharpness witness on `ℝ`.

## Main declarations

- **Autonomous flows**: `ODE.dist_globalSolution_self_le`, `ODE.globalSolution_const_one`,
  `ODE.dist_globalSolution_perturbation_le`, `ODE.dist_globalSolution_perturbation_le_of_pos`,
  `ODE.dist_globalSolution_perturbation_le_of_eq_zero`, `ODE.lipschitzWith_globalSolution`,
  `ODE.globalSolutionHomeomorph`, `ODE.measure_map_globalSolution_compl_closedBall_eq_zero`,
  `ODE.support_map_globalSolution_subset_closedBall`, `ODE.absolutelyContinuous_map_globalSolution`.
- **Nonautonomous flows**: `ODE.exists_norm_zero_le_of_point`, `ODE.nonautonomousFlow`,
  `ODE.hasDerivAt_nonautonomousFlow`, `ODE.eq_nonautonomousFlow`, `ODE.nonautonomousFlow_trans`,
  `ODE.nonautonomousFlow_eq_timeDependentFlow`, `ODE.nonautonomousFlow_eq_globalSolution`,
  `ODE.dist_nonautonomousFlow_le`, `ODE.lipschitzWith_nonautonomousFlow`,
  `ODE.dist_nonautonomousFlow_self_le`, `ODE.dist_nonautonomousFlow_perturbation_le`,
  `ODE.dist_nonautonomousFlow_perturbation_le_of_pos`,
  `ODE.dist_nonautonomousFlow_perturbation_le_of_eq_zero`, `ODE.continuous_nonautonomousFlow`,
  `ODE.nonautonomousFlowHomeomorph`, `ODE.measure_map_nonautonomousFlow_compl_closedBall_eq_zero`,
  `ODE.support_map_nonautonomousFlow_subset_closedBall`,
  `ODE.absolutelyContinuous_map_nonautonomousFlow`.
- **Wasserstein stability**: `TauCeti.wassersteinEDist_map_globalSolution_le`,
  `TauCeti.wassersteinEDist_self_map_globalSolution_le`,
  `TauCeti.wassersteinEDist_self_map_globalSolution_top_le`,
  `TauCeti.wassersteinEDist_dirac_zero_map_globalSolution_const_one`,
  `TauCeti.wassersteinEDist_map_globalSolution_perturbation_le`,
  `TauCeti.wassersteinEDist_map_globalSolution_perturbation_le_exp_mul`,
  `TauCeti.wassersteinEDist_map_nonautonomousFlow_le`,
  `TauCeti.wassersteinEDist_self_map_nonautonomousFlow_le`,
  `TauCeti.wassersteinEDist_self_map_nonautonomousFlow_top_le`,
  `TauCeti.wassersteinEDist_map_nonautonomousFlow_perturbation_le`,
  `TauCeti.wassersteinEDist_map_nonautonomousFlow_perturbation_le_exp_mul`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ODE

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Displacement bound for `ODE.globalSolution` under a uniform norm bound on the vector field. -/
theorem dist_globalSolution_self_le (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) (x : E) (t : ℝ) :
    dist (globalSolution v hv x t) x ≤ |t| * M := by
  rw [dist_eq_norm, globalSolution_eq_integral v hv x t, add_sub_cancel_left]
  calc ‖∫ s in (0 : ℝ)..t, v (globalSolution v hv x s)‖
      ≤ M * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hM _
    _ = |t| * M := by rw [sub_zero, mul_comm]

/-- Exact trajectory of the unit constant vector field on `ℝ`, witnessing sharpness of
`ODE.dist_globalSolution_self_le` with `M = 1`. -/
theorem globalSolution_const_one (x t : ℝ) :
    globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t = x + t := by
  have h := eq_globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1)
    (γ := fun u ↦ x + u) (fun u ↦ by simpa using (hasDerivAt_id u).const_add x)
  simpa using (congrFun h t).symm

private theorem gronwallBound_split (δ K ε x : ℝ) :
    gronwallBound δ K ε x = Real.exp (K * x) * δ + gronwallBound 0 K ε x := by
  by_cases hK : K = 0
  · subst hK
    rw [congrFun (gronwallBound_K0 δ ε) x, congrFun (gronwallBound_K0 0 ε) x]
    simp
  · rw [congrFun (gronwallBound_of_K_ne_0 hK) x, congrFun (gronwallBound_of_K_ne_0 hK) x]
    ring

private theorem dist_globalSolution_perturbation_le_of_nonneg (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤
      Real.exp (L * t) * dist x y + gronwallBound 0 L D t := by
  have happrox := dist_le_of_approx_trajectories_ODE (v := fun _ z ↦ v z) (K := L)
    (a := 0) (b := t) (f := globalSolution v hv x) (g := globalSolution w hw y)
    (f' := fun s ↦ v (globalSolution v hv x s)) (g' := fun s ↦ w (globalSolution w hw y s))
    (εf := 0) (εg := D) (δ := dist x y) (fun _ ↦ hv)
    (continuous_globalSolution_apply v hv x).continuousOn
    (fun s _ ↦ (hasDerivAt_globalSolution v hv x s).hasDerivWithinAt) (fun s _ ↦ by simp)
    (continuous_globalSolution_apply w hw y).continuousOn
    (fun s _ ↦ (hasDerivAt_globalSolution w hw y s).hasDerivWithinAt)
    (fun s _ ↦ by simpa [dist_eq_norm, norm_sub_rev] using hD (globalSolution w hw y s))
    (by simp) t ⟨ht, le_rfl⟩
  rwa [zero_add, sub_zero, gronwallBound_split] at happrox

/-- **Vector-field perturbation Grönwall bound** for autonomous global solutions: comparing the
flows of two Lipschitz vector fields `v` and `w` with `‖v x - w x‖ ≤ D` bounds the distance of
their trajectories by `exp (L * |t|) * dist x y + gronwallBound 0 L D |t|`. -/
theorem dist_globalSolution_perturbation_le (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    (x y : E) (t : ℝ) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤
      Real.exp (L * |t|) * dist x y + gronwallBound 0 L D |t| := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using
      dist_globalSolution_perturbation_le_of_nonneg v w hv hw hD x y ht
  · have hD' : ∀ z, ‖(-v z) - (-w z)‖ ≤ D := fun z ↦ by
      simpa only [neg_sub_neg, norm_sub_rev] using hD z
    have h := dist_globalSolution_perturbation_le_of_nonneg (fun z ↦ -v z) (fun z ↦ -w z)
      hv.neg hw.neg hD' x y (t := -t) (neg_nonneg.2 ht)
    rw [← globalSolution_neg v hv x (-t), ← globalSolution_neg w hw y (-t), neg_neg] at h
    simpa only [abs_of_nonpos ht] using h

/-- Explicit `L > 0` form of `ODE.dist_globalSolution_perturbation_le`, with inhomogeneous term
`(exp (L * |t|) - 1) / L * D`. -/
theorem dist_globalSolution_perturbation_le_of_pos (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) (hL : 0 < L)
    {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D) (x y : E) (t : ℝ) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤
      Real.exp (L * |t|) * dist x y + (Real.exp (L * |t|) - 1) / L * D := by
  refine (dist_globalSolution_perturbation_le v w hv hw hD x y t).trans_eq ?_
  rw [congrFun (gronwallBound_of_K_ne_0 (NNReal.coe_ne_zero.2 hL.ne')) |t|]
  ring

/-- Explicit `L = 0` form of `ODE.dist_globalSolution_perturbation_le`, giving
`dist x y + |t| * D`. -/
theorem dist_globalSolution_perturbation_le_of_eq_zero (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) (hL : L = 0)
    {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D) (x y : E) (t : ℝ) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤ dist x y + |t| * D := by
  subst hL
  refine (dist_globalSolution_perturbation_le v w hv hw hD x y t).trans_eq ?_
  simp only [NNReal.coe_zero, zero_mul, Real.exp_zero, one_mul,
    congrFun (gronwallBound_K0 0 D) |t|]
  ring

/-- Spatial Lipschitz bound for the time-`t` map of `ODE.globalSolution`. -/
theorem lipschitzWith_globalSolution (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    LipschitzWith ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩ fun x ↦ globalSolution v hv x t :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (globalSolution v hv x t) (globalSolution v hv y t) ≤ Real.exp (L * |t|) * dist x y
    rw [mul_comm]
    exact dist_globalSolution_le v hv x y t

/-- The time-`t` map of `ODE.globalSolution` packaged as a bi-Lipschitz homeomorphism of `E`,
with inverse given by the backward time-`(-t)` map. -/
@[expose]
def globalSolutionHomeomorph (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    E ≃ₜ E where
  toFun x := globalSolution v hv x t
  invFun x := globalSolution v hv x (-t)
  left_inv x := by dsimp only; rw [← globalSolution_add, add_neg_cancel, globalSolution_zero]
  right_inv x := by dsimp only; rw [← globalSolution_add, neg_add_cancel, globalSolution_zero]
  continuous_toFun := (lipschitzWith_globalSolution v hv t).continuous
  continuous_invFun := (lipschitzWith_globalSolution v hv (-t)).continuous

/-- Definitional unfolding of `ODE.globalSolutionHomeomorph`. -/
theorem globalSolutionHomeomorph_def (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    globalSolutionHomeomorph v hv t =
      { toFun := fun x ↦ globalSolution v hv x t
        invFun := fun x ↦ globalSolution v hv x (-t)
        left_inv := fun x ↦ by
          dsimp only; rw [← globalSolution_add, add_neg_cancel, globalSolution_zero]
        right_inv := fun x ↦ by
          dsimp only; rw [← globalSolution_add, neg_add_cancel, globalSolution_zero]
        continuous_toFun := (lipschitzWith_globalSolution v hv t).continuous
        continuous_invFun := (lipschitzWith_globalSolution v hv (-t)).continuous } :=
  rfl

@[simp, grind =]
theorem globalSolutionHomeomorph_apply (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (t : ℝ) (x : E) :
    globalSolutionHomeomorph v hv t x = globalSolution v hv x t :=
  rfl

@[simp, grind =]
theorem globalSolutionHomeomorph_symm (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    (globalSolutionHomeomorph v hv t).symm = globalSolutionHomeomorph v hv (-t) := by
  ext x; rfl

@[simp]
theorem globalSolutionHomeomorph_zero (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) :
    globalSolutionHomeomorph v hv 0 = Homeomorph.refl E := by
  ext x; exact globalSolution_zero v hv x

/-- Group-composition law for `ODE.globalSolutionHomeomorph`. -/
theorem globalSolutionHomeomorph_add (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t s : ℝ) :
    globalSolutionHomeomorph v hv (t + s) =
      (globalSolutionHomeomorph v hv t).trans (globalSolutionHomeomorph v hv s) := by
  ext x; exact globalSolution_add v hv x t s

end Autonomous

section AutonomousMeasure

/-- **Bounded-support preservation** under `ODE.globalSolution`: if `μ` is supported in
`closedBall 0 R` and `‖v x‖ ≤ M` everywhere, then the pushforward at time `t` is supported in
`closedBall 0 (R + |t| * M)`. -/
theorem measure_map_globalSolution_compl_closedBall_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M)
    {μ : Measure E} {R : ℝ} (hR : μ (closedBall (0 : E) R)ᶜ = 0) (t : ℝ) :
    (μ.map fun x ↦ globalSolution v hv x t) (closedBall (0 : E) (R + |t| * M))ᶜ = 0 := by
  rw [Measure.map_apply (lipschitzWith_globalSolution v hv t).continuous.measurable
    isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hR
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff] at hx ⊢
  intro hxR
  apply hx
  have hd := dist_globalSolution_self_le v hv hM x t
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_add_norm_sub' (globalSolution v hv x t) x]

/-- Topological `Measure.support` form of bounded-support preservation under
`ODE.globalSolution`. -/
theorem support_map_globalSolution_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M)
    {μ : Measure E} {R : ℝ} (hR : μ.support ⊆ closedBall (0 : E) R) (t : ℝ) :
    (μ.map fun x ↦ globalSolution v hv x t).support ⊆ closedBall (0 : E) (R + |t| * M) := by
  change (μ.map (globalSolutionHomeomorph v hv t)).support ⊆ closedBall (0 : E) (R + |t| * M)
  rw [Measure.support_map_homeomorph]
  rintro _ ⟨x, hx, rfl⟩
  rw [globalSolutionHomeomorph_apply, mem_closedBall_zero_iff]
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  have hd := dist_globalSolution_self_le v hv hM x t
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_add_norm_sub' (globalSolution v hv x t) x]

/-- **Absolute continuity preservation** under `ODE.globalSolution`: pushing forward an absolutely
continuous Borel measure on a finite-dimensional real normed space along a Lipschitz flow preserves
`≪ volume`. -/
theorem absolutelyContinuous_map_globalSolution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) {μ : Measure E} (hμ : μ ≪ volume) (t : ℝ) :
    (μ.map fun x ↦ globalSolution v hv x t) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (lipschitzWith_globalSolution v hv t).continuous.measurable hs]
  apply hμ
  have himg : (fun x ↦ globalSolution v hv x t) ⁻¹' s ⊆
      (fun y ↦ globalSolution v hv y (-t)) '' s := fun x hx ↦
    ⟨globalSolution v hv x t, hx, by
      dsimp only; rw [← globalSolution_add, add_neg_cancel, globalSolution_zero]⟩
  exact measure_mono_null himg
    ((lipschitzWith_globalSolution v hv (-t)).lipschitzOnWith.addHaar_image_eq_zero
      volume volume le_rfl hvol)

end AutonomousMeasure

section NonautonomousPicard

variable {E : Type*}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private def nonautoCurve (k s : ℝ) (x : E) (u : ℝ →ᵇ E) (t : ℝ) : E :=
  x + Real.cosh (2 * k * (t - s)) • u t

private theorem continuous_nonautoCurve (k s : ℝ) (x : E) (u : ℝ →ᵇ E) :
    Continuous (nonautoCurve k s x u) := by
  have hu : Continuous (⇑u) := u.continuous
  unfold nonautoCurve
  fun_prop

private theorem norm_nonautoCurve_sub_le (k s : ℝ) (x : E) (u : ℝ →ᵇ E) (t : ℝ) :
    ‖nonautoCurve k s x u t - x‖ ≤ Real.cosh (2 * k * (t - s)) * ‖u‖ := by
  simp only [nonautoCurve, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (Real.cosh_pos _).le

private theorem nonautoCurve_sub (k s : ℝ) (x : E) (u₁ u₂ : ℝ →ᵇ E) (t : ℝ) :
    nonautoCurve k s x u₁ t - nonautoCurve k s x u₂ t =
      Real.cosh (2 * k * (t - s)) • (u₁ t - u₂ t) := by
  simp [nonautoCurve, smul_sub]

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private def nonautoPicardMap (v : ℝ → E → E) (k s : ℝ) (x : E) (u : ℝ →ᵇ E) (t : ℝ) : E :=
  (Real.cosh (2 * k * (t - s)))⁻¹ • ∫ r in s..t, v r (nonautoCurve k s x u r)

private theorem continuous_nonautoPicardMap {v : ℝ → E → E} (hvc : Continuous (uncurry v))
    (k s : ℝ) (x : E) (u : ℝ →ᵇ E) :
    Continuous (nonautoPicardMap v k s x u) := by
  have hcomp : Continuous fun r ↦ v r (nonautoCurve k s x u r) :=
    hvc.comp (continuous_id.prodMk (continuous_nonautoCurve k s x u))
  have hint : Continuous fun t : ℝ ↦ ∫ r in s..t, v r (nonautoCurve k s x u r) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcomp.intervalIntegrable a b) s
  exact (Continuous.inv₀ (by fun_prop) fun _ ↦ (Real.cosh_pos _).ne').smul hint

private theorem norm_intervalIntegral_shift_le_cosh {k C s : ℝ} (hk : k ≠ 0) (hC : 0 ≤ C)
    {F : ℝ → E} (t : ℝ) (hF : ∀ r, ‖F r‖ ≤ C * Real.cosh (k * (r - s))) :
    ‖∫ r in s..t, F r‖ ≤ C * Real.cosh (k * (t - s)) / |k| := by
  have hshift : ∫ r in s..t, F r = ∫ q in (0 : ℝ)..(t - s), F (q + s) := by
    rw [intervalIntegral.integral_comp_add_right F s, zero_add, sub_add_cancel]
  rw [hshift]
  exact TauCeti.norm_intervalIntegral_le_cosh hk hC (t - s)
    (.of_forall fun q ↦ by simpa [add_sub_cancel_right] using hF (q + s))

private theorem norm_nonautoPicardMap_le {v : ℝ → E → E} {k M : ℝ} (hk : 0 < k)
    (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖)
    (hM : ∀ r, ‖v r 0‖ ≤ M) (s : ℝ) (x : E) (u : ℝ →ᵇ E) (t : ℝ) :
    ‖nonautoPicardMap v k s x u t‖ ≤ (max M 0 + k * ‖x‖ + k * ‖u‖) / (2 * k) := by
  set B : ℝ := max M 0 + k * ‖x‖
  have hvx (r : ℝ) : ‖v r x‖ ≤ B := by
    have h0 : ‖v r 0‖ ≤ max M 0 := (hM r).trans (le_max_left M 0)
    have h1 : ‖v r x - v r 0‖ ≤ k * ‖x‖ := by simpa using hv r x 0
    linarith [norm_sub_norm_le (v r x) (v r 0)]
  have hbound (r : ℝ) :
      ‖v r (nonautoCurve k s x u r)‖ ≤ (B + k * ‖u‖) * Real.cosh (2 * k * (r - s)) := by
    have h1 : ‖v r (nonautoCurve k s x u r) - v r x‖ ≤
        k * (Real.cosh (2 * k * (r - s)) * ‖u‖) :=
      (hv r _ _).trans (mul_le_mul_of_nonneg_left (norm_nonautoCurve_sub_le k s x u r) hk.le)
    nlinarith [norm_sub_norm_le (v r (nonautoCurve k s x u r)) (v r x),
      Real.one_le_cosh (2 * k * (r - s)), hvx r, norm_nonneg u, hk.le,
      mul_nonneg hk.le (norm_nonneg u), show 0 ≤ B by positivity]
  have hstep : ‖∫ r in s..t, v r (nonautoCurve k s x u r)‖ ≤
      (B + k * ‖u‖) * Real.cosh (2 * k * (t - s)) / (2 * k) :=
    (norm_intervalIntegral_shift_le_cosh (k := 2 * k) (by positivity) (by positivity) t
      hbound).trans_eq (by rw [abs_of_pos (by positivity)])
  have hcosh : (0 : ℝ) < Real.cosh (2 * k * (t - s)) := Real.cosh_pos _
  rw [nonautoPicardMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcosh),
    inv_mul_le_iff₀ hcosh]
  exact hstep.trans_eq (by dsimp only [B]; field_simp)

private def nonautoPicardOp {v : ℝ → E → E} (hvc : Continuous (uncurry v)) {k M : ℝ}
    (hk : 0 < k) (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖) (hM : ∀ r, ‖v r 0‖ ≤ M)
    (s : ℝ) (x : E) (u : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (nonautoPicardMap v k s x u)
    (continuous_nonautoPicardMap hvc k s x u) _ (norm_nonautoPicardMap_le hk hv hM s x u)

private theorem nonautoPicardOp_apply {v : ℝ → E → E} (hvc : Continuous (uncurry v)) {k M : ℝ}
    (hk : 0 < k) (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖) (hM : ∀ r, ‖v r 0‖ ≤ M)
    (s : ℝ) (x : E) (u : ℝ →ᵇ E) (t : ℝ) :
    nonautoPicardOp hvc hk hv hM s x u t = nonautoPicardMap v k s x u t := rfl

private theorem dist_nonautoPicardOp_le {v : ℝ → E → E} (hvc : Continuous (uncurry v)) {k M : ℝ}
    (hk : 0 < k) (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖) (hM : ∀ r, ‖v r 0‖ ≤ M)
    {s : ℝ} {x y : E} {u₁ u₂ : ℝ →ᵇ E} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ r, ‖nonautoCurve k s x u₁ r - nonautoCurve k s y u₂ r‖ ≤
      D * Real.cosh (2 * k * (r - s))) :
    dist (nonautoPicardOp hvc hk hv hM s x u₁) (nonautoPicardOp hvc hk hv hM s y u₂) ≤ D / 2 := by
  rw [BoundedContinuousFunction.dist_le (by linarith)]
  intro t
  have hcosh : (0 : ℝ) < Real.cosh (2 * k * (t - s)) := Real.cosh_pos _
  have hi₁ : IntervalIntegrable (fun r ↦ v r (nonautoCurve k s x u₁ r)) volume s t :=
    (hvc.comp (continuous_id.prodMk (continuous_nonautoCurve k s x u₁))).intervalIntegrable s t
  have hi₂ : IntervalIntegrable (fun r ↦ v r (nonautoCurve k s y u₂ r)) volume s t :=
    (hvc.comp (continuous_id.prodMk (continuous_nonautoCurve k s y u₂))).intervalIntegrable s t
  have hbound (r : ℝ) : ‖v r (nonautoCurve k s x u₁ r) - v r (nonautoCurve k s y u₂ r)‖ ≤
      k * D * Real.cosh (2 * k * (r - s)) :=
    (hv r _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb r) hk.le)
  have hint := norm_intervalIntegral_shift_le_cosh (k := 2 * k) (F := fun r ↦
    v r (nonautoCurve k s x u₁ r) - v r (nonautoCurve k s y u₂ r))
    (by positivity) (mul_nonneg hk.le hD) t hbound
  rw [intervalIntegral.integral_sub hi₁ hi₂, abs_of_pos (by positivity)] at hint
  rw [dist_eq_norm, nonautoPicardOp_apply, nonautoPicardOp_apply, nonautoPicardMap,
    nonautoPicardMap, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcosh),
    inv_mul_le_iff₀ hcosh]
  exact hint.trans_eq (by field_simp)

private theorem contractingWith_nonautoPicardOp {v : ℝ → E → E} (hvc : Continuous (uncurry v))
    {k M : ℝ} (hk : 0 < k) (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖)
    (hM : ∀ r, ‖v r 0‖ ≤ M) (s : ℝ) (x : E) :
    ContractingWith (1 / 2 : ℝ≥0) (nonautoPicardOp hvc hk hv hM s x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
  refine (dist_nonautoPicardOp_le hvc hk hv hM dist_nonneg fun r ↦ ?_).trans_eq (by ring)
  rw [nonautoCurve_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _),
    mul_comm (dist u₁ u₂)]
  gcongr
  simpa only [dist_eq_norm] using u₁.dist_coe_le_dist r

variable [CompleteSpace E]

private def nonautoFixedPoint {v : ℝ → E → E} (hvc : Continuous (uncurry v)) {k M : ℝ}
    (hk : 0 < k) (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖) (hM : ∀ r, ‖v r 0‖ ≤ M)
    (s : ℝ) (x : E) : ℝ →ᵇ E :=
  ContractingWith.fixedPoint _ (contractingWith_nonautoPicardOp hvc hk hv hM s x)

private theorem nonautoCurve_fixedPoint {v : ℝ → E → E} (hvc : Continuous (uncurry v)) {k M : ℝ}
    (hk : 0 < k) (hv : ∀ r y z, ‖v r y - v r z‖ ≤ k * ‖y - z‖) (hM : ∀ r, ‖v r 0‖ ≤ M)
    (s : ℝ) (x : E) (t : ℝ) :
    nonautoCurve k s x (nonautoFixedPoint hvc hk hv hM s x) t =
      x + ∫ r in s..t, v r (nonautoCurve k s x (nonautoFixedPoint hvc hk hv hM s x) r) := by
  have hfix : nonautoPicardOp hvc hk hv hM s x (nonautoFixedPoint hvc hk hv hM s x) =
      nonautoFixedPoint hvc hk hv hM s x := ContractingWith.fixedPoint_isFixedPt _
  have hpt := congrArg (fun w : ℝ →ᵇ E ↦ w t) hfix
  simp only [nonautoPicardOp_apply, nonautoPicardMap] at hpt
  rw [nonautoCurve, ← hpt, smul_inv_smul₀ (Real.cosh_pos (2 * k * (t - s))).ne']

end NonautonomousPicard

/-- For a spatially `L`-Lipschitz time-dependent vector field, uniform boundedness along any
single point `x₀` implies uniform boundedness along `0`, supplying the `hv_bound` hypothesis of
`ODE.nonautonomousFlow`. -/
theorem exists_norm_zero_le_of_point {E : Type*} [SeminormedAddCommGroup E] {v : ℝ → E → E}
    {L : ℝ≥0} (hv_lip : ∀ t, LipschitzWith L (v t)) (h : ∃ x₀ M₀, ∀ t, ‖v t x₀‖ ≤ M₀) :
    ∃ M, ∀ t, ‖v t 0‖ ≤ M := by
  obtain ⟨x₀, M₀, hM₀⟩ := h
  refine ⟨M₀ + L * ‖x₀‖, fun t ↦ ?_⟩
  have hlip : ‖v t 0 - v t x₀‖ ≤ L * ‖x₀‖ := by
    simpa [dist_eq_norm] using (hv_lip t).dist_le_mul 0 x₀
  linarith [norm_sub_norm_le (v t 0) (v t x₀), hM₀ t]

section NonautonomousFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section NonautonomousFlowAPI

variable (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : Continuous (uncurry v))
  (hv_lip : ∀ t, LipschitzWith L (v t)) (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)

/-- **Global nonautonomous flow of a time-continuous spatially-Lipschitz vector field.**
For `v : ℝ → E → E` on a Banach space `E` that is jointly continuous (`Continuous (uncurry v)`),
uniformly `L`-Lipschitz in space (`∀ t, LipschitzWith L (v t)`), and uniformly bounded along `0`
(`∃ M, ∀ t, ‖v t 0‖ ≤ M`, or equivalently along any single point by
`ODE.exists_norm_zero_le_of_point`), `ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t x` is the
value at time `t` of the unique global `C¹` curve `γ : ℝ → E` satisfying `γ' u = v u (γ u)` and
`γ s = x`. No Lipschitz condition in time is assumed. -/
def nonautonomousFlow (s t : ℝ) (x : E) : E :=
  nonautoCurve ((L : ℝ) + 1) s x
    (nonautoFixedPoint hv_cont (by positivity)
      (fun r ↦ ((hv_lip r).weaken (le_add_of_nonneg_right zero_le_one)).norm_sub_le)
      hv_bound.choose_spec s x) t

/-- Integral equation for `ODE.nonautonomousFlow`. -/
theorem nonautonomousFlow_eq_integral (s t : ℝ) (x : E) :
    nonautonomousFlow v hv_cont hv_lip hv_bound s t x =
      x + ∫ r in s..t, v r (nonautonomousFlow v hv_cont hv_lip hv_bound s r x) :=
  nonautoCurve_fixedPoint _ _ _ _ s x t

/-- The nonautonomous flow at `t = s` is the identity. -/
@[simp, grind =]
theorem nonautonomousFlow_self (s : ℝ) (x : E) :
    nonautonomousFlow v hv_cont hv_lip hv_bound s s x = x := by
  simpa using nonautonomousFlow_eq_integral v hv_cont hv_lip hv_bound s s x

/-- Continuity in the target time `t` of `ODE.nonautonomousFlow`. -/
theorem continuous_nonautonomousFlow_right (s : ℝ) (x : E) :
    Continuous fun t ↦ nonautonomousFlow v hv_cont hv_lip hv_bound s t x :=
  continuous_nonautoCurve _ s x _

/-- **Differential equation for `ODE.nonautonomousFlow`.** At every time `t`, the trajectory
`u ↦ nonautonomousFlow v ... s u x` has derivative `v t (nonautonomousFlow v ... s t x)`. -/
theorem hasDerivAt_nonautonomousFlow (s t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ nonautonomousFlow v hv_cont hv_lip hv_bound s u x)
      (v t (nonautonomousFlow v hv_cont hv_lip hv_bound s t x)) t := by
  have hcomp : Continuous fun r ↦ v r (nonautonomousFlow v hv_cont hv_lip hv_bound s r x) :=
    hv_cont.comp (continuous_id.prodMk
      (continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound s x))
  have hprim := intervalIntegral.integral_hasDerivAt_right (hcomp.intervalIntegrable s t)
    (hcomp.stronglyMeasurableAtFilter _ _) hcomp.continuousAt
  exact (hprim.const_add x).congr_of_eventuallyEq
    (.of_forall fun u ↦ nonautonomousFlow_eq_integral v hv_cont hv_lip hv_bound s u x)

/-- **Uniqueness of global solutions.** Every global curve `γ : ℝ → E` satisfying
`γ' t = v t (γ t)` for all `t` coincides with `ODE.nonautonomousFlow` initialized at `γ s`. -/
theorem eq_nonautonomousFlow {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v t (γ t)) t) (s t : ℝ) :
    γ t = nonautonomousFlow v hv_cont hv_lip hv_bound s t (γ s) :=
  congrFun
    (ODE_solution_unique_univ (v := v) (s := fun _ ↦ univ) (t₀ := s)
      (fun u ↦ (hv_lip u).lipschitzOnWith) (fun u ↦ ⟨hγ u, trivial⟩)
      (fun u ↦ ⟨hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound s u (γ s), trivial⟩)
      (by simp)) t

/-- Independence of `ODE.nonautonomousFlow` from the chosen Lipschitz and boundedness witnesses. -/
theorem nonautonomousFlow_congr {L' : ℝ≥0} (hv_cont' : Continuous (uncurry v))
    (hv_lip' : ∀ t, LipschitzWith L' (v t)) (hv_bound' : ∃ M, ∀ t, ‖v t 0‖ ≤ M) :
    nonautonomousFlow v hv_cont hv_lip hv_bound =
      nonautonomousFlow v hv_cont' hv_lip' hv_bound' := by
  funext s t x
  simpa only [nonautonomousFlow_self] using eq_nonautonomousFlow v hv_cont' hv_lip' hv_bound'
    (fun u ↦ hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound s u x) s t

/-- **Two-time composition law** (`Φ_{s, t} ∘ Φ_{r, s} = Φ_{r, t}`) for `ODE.nonautonomousFlow`. -/
@[simp]
theorem nonautonomousFlow_trans (r s t : ℝ) (x : E) :
    nonautonomousFlow v hv_cont hv_lip hv_bound s t
      (nonautonomousFlow v hv_cont hv_lip hv_bound r s x) =
      nonautonomousFlow v hv_cont hv_lip hv_bound r t x :=
  (eq_nonautonomousFlow v hv_cont hv_lip hv_bound
    (fun u ↦ hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound r u x) s t).symm

/-- Agreement of `ODE.nonautonomousFlow` with `TauCeti.timeDependentFlow` whenever the suspended
field `timeDependentSuspension v` is globally Lipschitz. -/
theorem nonautonomousFlow_eq_timeDependentFlow {K : ℝ≥0}
    (hv_susp : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s t : ℝ) (x : E) :
    nonautonomousFlow v hv_cont hv_lip hv_bound s t x =
      TauCeti.timeDependentFlow v hv_susp s t x := by
  simpa only [TauCeti.timeDependentFlow_self] using
    (eq_nonautonomousFlow v hv_cont hv_lip hv_bound
      (fun u ↦ TauCeti.hasDerivAt_timeDependentFlow v hv_susp s u x) s t).symm

private theorem nonautonomousFlow_neg_time (s t : ℝ) (x : E) :
    nonautonomousFlow v hv_cont hv_lip hv_bound s t x =
      nonautonomousFlow (fun u z ↦ -v (-u) z)
        (hv_cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg (fun u ↦ (hv_lip (-u)).neg)
        ⟨hv_bound.choose, fun u ↦ by simpa only [norm_neg] using hv_bound.choose_spec (-u)⟩
        (-s) (-t) x := by
  let γ : ℝ → E := fun u ↦ nonautonomousFlow v hv_cont hv_lip hv_bound s (-u) x
  have hγ (u : ℝ) : HasDerivAt γ (-v (-u) (γ u)) u := by
    simpa only [γ, Function.comp_def, neg_one_smul] using
      (hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound s (-u) x).scomp u
        (hasDerivAt_id u).neg
  simpa only [γ, neg_neg, nonautonomousFlow_self] using
    eq_nonautonomousFlow (fun u z ↦ -v (-u) z)
      (hv_cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg (fun u ↦ (hv_lip (-u)).neg)
      ⟨hv_bound.choose, fun u ↦ by simpa only [norm_neg] using hv_bound.choose_spec (-u)⟩
      hγ (-s) (-t)

end NonautonomousFlowAPI

/-- Agreement of `ODE.nonautonomousFlow` with `ODE.globalSolution` when `v` is autonomous. -/
theorem nonautonomousFlow_eq_globalSolution (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (s t : ℝ) (x : E) :
    nonautonomousFlow (fun _ ↦ v) (hv.continuous.comp continuous_snd) (fun _ ↦ hv)
      ⟨‖v 0‖, fun _ ↦ le_rfl⟩ s t x =
      globalSolution v hv x (t - s) := by
  have h := eq_nonautonomousFlow (fun _ ↦ v) (hv.continuous.comp continuous_snd)
    (fun _ ↦ hv) ⟨‖v 0‖, fun _ ↦ le_rfl⟩
    (γ := fun u ↦ globalSolution v hv x (u - s))
    (fun u ↦ (hasDerivAt_globalSolution v hv x (u - s)).comp_sub_const u s) s t
  simpa only [sub_self, globalSolution_zero] using h.symm

private theorem dist_nonautonomousFlow_perturbation_le_of_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    {s t : ℝ} (hst : s ≤ t) (x y : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t x)
      (nonautonomousFlow w hw_cont hw_lip hw_bound s t y) ≤
      Real.exp (L * (t - s)) * dist x y + gronwallBound 0 L D (t - s) := by
  have happrox := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := s) (b := t)
    (f := fun u ↦ nonautonomousFlow v hv_cont hv_lip hv_bound s u x)
    (g := fun u ↦ nonautonomousFlow w hw_cont hw_lip hw_bound s u y)
    (f' := fun u ↦ v u (nonautonomousFlow v hv_cont hv_lip hv_bound s u x))
    (g' := fun u ↦ w u (nonautonomousFlow w hw_cont hw_lip hw_bound s u y))
    (εf := 0) (εg := D) (δ := dist x y) hv_lip
    (continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound s x).continuousOn
    (fun u _ ↦ (hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound s u x).hasDerivWithinAt)
    (fun u _ ↦ by simp)
    (continuous_nonautonomousFlow_right w hw_cont hw_lip hw_bound s y).continuousOn
    (fun u _ ↦ (hasDerivAt_nonautonomousFlow w hw_cont hw_lip hw_bound s u y).hasDerivWithinAt)
    (fun u _ ↦ by
      simpa [dist_eq_norm, norm_sub_rev] using
        hD u (nonautonomousFlow w hw_cont hw_lip hw_bound s u y))
    (by simp) t ⟨hst, le_rfl⟩
  rwa [zero_add, gronwallBound_split] at happrox

/-- **Grönwall perturbation bound** between two nonautonomous flows `v` and `w` on any time pair
`(s, t)`. -/
theorem dist_nonautonomousFlow_perturbation_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (s t : ℝ) (x y : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t x)
      (nonautonomousFlow w hw_cont hw_lip hw_bound s t y) ≤
      Real.exp (L * |t - s|) * dist x y + gronwallBound 0 L D |t - s| := by
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using
      dist_nonautonomousFlow_perturbation_le_of_le v w hv_cont hv_lip hv_bound
        hw_cont hw_lip hw_bound hD hst x y
  · have h := dist_nonautonomousFlow_perturbation_le_of_le
      (fun u z ↦ -v (-u) z) (fun u z ↦ -w (-u) z)
      (hv_cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg (fun u ↦ (hv_lip (-u)).neg)
      ⟨hv_bound.choose, fun u ↦ by simpa only [norm_neg] using hv_bound.choose_spec (-u)⟩
      (hw_cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg (fun u ↦ (hw_lip (-u)).neg)
      ⟨hw_bound.choose, fun u ↦ by simpa only [norm_neg] using hw_bound.choose_spec (-u)⟩
      (fun u z ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hD (-u) z) (neg_le_neg hts) x y
    rw [← nonautonomousFlow_neg_time v hv_cont hv_lip hv_bound s t x,
      ← nonautonomousFlow_neg_time w hw_cont hw_lip hw_bound s t y] at h
    rwa [show -t - -s = |t - s| by rw [abs_of_nonpos (sub_nonpos.2 hts)]; ring] at h

/-- Explicit `L > 0` form of `ODE.dist_nonautonomousFlow_perturbation_le`. -/
theorem dist_nonautonomousFlow_perturbation_le_of_pos (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) (hL : 0 < L) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (s t : ℝ) (x y : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t x)
      (nonautonomousFlow w hw_cont hw_lip hw_bound s t y) ≤
      Real.exp (L * |t - s|) * dist x y + (Real.exp (L * |t - s|) - 1) / L * D := by
  refine (dist_nonautonomousFlow_perturbation_le v w hv_cont hv_lip hv_bound
    hw_cont hw_lip hw_bound hD s t x y).trans_eq ?_
  rw [congrFun (gronwallBound_of_K_ne_0 (NNReal.coe_ne_zero.2 hL.ne')) |t - s|]
  ring

/-- Explicit `L = 0` form of `ODE.dist_nonautonomousFlow_perturbation_le`. -/
theorem dist_nonautonomousFlow_perturbation_le_of_eq_zero (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) (hL : L = 0) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (s t : ℝ) (x y : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t x)
      (nonautonomousFlow w hw_cont hw_lip hw_bound s t y) ≤ dist x y + |t - s| * D := by
  subst hL
  refine (dist_nonautonomousFlow_perturbation_le v w hv_cont hv_lip hv_bound
    hw_cont hw_lip hw_bound hD s t x y).trans_eq ?_
  simp only [NNReal.coe_zero, zero_mul, Real.exp_zero, one_mul,
    congrFun (gronwallBound_K0 0 D) |t - s|]
  ring

section NonautonomousEstimates

variable (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : Continuous (uncurry v))
  (hv_lip : ∀ t, LipschitzWith L (v t)) (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)

/-- **Spatial Lipschitz estimate** for `ODE.nonautonomousFlow`. -/
theorem dist_nonautonomousFlow_le (s t : ℝ) (x y : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t x)
      (nonautonomousFlow v hv_cont hv_lip hv_bound s t y) ≤
      Real.exp (L * |t - s|) * dist x y := by
  simpa only [gronwallBound_ε0_δ0, add_zero] using
    dist_nonautonomousFlow_perturbation_le v v hv_cont hv_lip hv_bound
      hv_cont hv_lip hv_bound (D := 0) (fun _ _ ↦ by simp) s t x y

/-- Bundled `LipschitzWith` statement for `ODE.nonautonomousFlow` in the initial point `x`. -/
theorem lipschitzWith_nonautonomousFlow (s t : ℝ) :
    LipschitzWith ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩
      (nonautonomousFlow v hv_cont hv_lip hv_bound s t) :=
  LipschitzWith.of_dist_le_mul (dist_nonautonomousFlow_le v hv_cont hv_lip hv_bound s t)

/-- **Displacement bound** for `ODE.nonautonomousFlow` under a uniform norm bound `M` on `v`. -/
theorem dist_nonautonomousFlow_self_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M) (s t : ℝ) (x : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t x) x ≤ |t - s| * M := by
  rw [dist_eq_norm, nonautonomousFlow_eq_integral v hv_cont hv_lip hv_bound s t x,
    add_sub_cancel_left, mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hM _ _

private theorem continuous_gronwallBound_zero (K : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ gronwallBound 0 K q.1 q.2 := by
  by_cases hK : K = 0
  · subst hK
    have heq : (fun q : ℝ × ℝ ↦ gronwallBound 0 0 q.1 q.2) = fun q ↦ q.1 * q.2 := by
      ext ⟨ε, x⟩; rw [congrFun (gronwallBound_K0 0 ε) x]; ring
    rw [heq]; fun_prop
  · have heq : (fun q : ℝ × ℝ ↦ gronwallBound 0 K q.1 q.2) =
        fun q ↦ (q.1 / K) * (Real.exp (K * q.2) - 1) := by
      ext ⟨ε, x⟩; rw [congrFun (gronwallBound_of_K_ne_0 hK) x]; ring
    rw [heq]; fun_prop

private theorem dist_nonautonomousFlow_self_le_gronwall_of_le {M : ℝ}
    (hM : ∀ u, ‖v u 0‖ ≤ M) {s t : ℝ} (hst : s ≤ t) (z : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t z) z ≤
      gronwallBound 0 L (max M 0 + L * ‖z‖) (t - s) := by
  have hvz (u : ℝ) : ‖v u z‖ ≤ max M 0 + L * ‖z‖ := by
    have h0 : ‖v u 0‖ ≤ max M 0 := (hM u).trans (le_max_left M 0)
    have h1 : ‖v u z - v u 0‖ ≤ L * ‖z‖ := by
      simpa [dist_eq_norm] using (hv_lip u).dist_le_mul z 0
    linarith [norm_sub_norm_le (v u z) (v u 0)]
  have happrox := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := s) (b := t)
    (f := fun u ↦ nonautonomousFlow v hv_cont hv_lip hv_bound s u z) (g := fun _ ↦ z)
    (f' := fun u ↦ v u (nonautonomousFlow v hv_cont hv_lip hv_bound s u z)) (g' := fun _ ↦ 0)
    (εf := 0) (εg := max M 0 + L * ‖z‖) (δ := 0) hv_lip
    (continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound s z).continuousOn
    (fun u _ ↦ (hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound s u z).hasDerivWithinAt)
    (fun u _ ↦ by simp)
    continuousOn_const (fun u _ ↦ hasDerivWithinAt_const u _ z)
    (fun u _ ↦ by simpa [dist_zero_left] using hvz u)
    (by simp) t ⟨hst, le_rfl⟩
  rwa [zero_add] at happrox

private theorem dist_nonautonomousFlow_self_le_gronwall {M : ℝ}
    (hM : ∀ u, ‖v u 0‖ ≤ M) (s t : ℝ) (z : E) :
    dist (nonautonomousFlow v hv_cont hv_lip hv_bound s t z) z ≤
      gronwallBound 0 L (max M 0 + L * ‖z‖) |t - s| := by
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using
      dist_nonautonomousFlow_self_le_gronwall_of_le v hv_cont hv_lip hv_bound hM hst z
  · have h := dist_nonautonomousFlow_self_le_gronwall_of_le
      (fun u y ↦ -v (-u) y)
      (hv_cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg
      (fun u ↦ (hv_lip (-u)).neg)
      ⟨hv_bound.choose, fun u ↦ by simpa only [norm_neg] using hv_bound.choose_spec (-u)⟩
      (fun u ↦ by simpa only [norm_neg] using hM (-u)) (neg_le_neg hts) z
    rw [← nonautonomousFlow_neg_time v hv_cont hv_lip hv_bound s t z] at h
    rwa [show -t - -s = |t - s| by rw [abs_of_nonpos (sub_nonpos.2 hts)]; ring] at h

/-- **Joint continuity** of `ODE.nonautonomousFlow` in `(s, t, x)`. -/
theorem continuous_nonautonomousFlow :
    Continuous fun p : (ℝ × ℝ) × E ↦
      nonautonomousFlow v hv_cont hv_lip hv_bound p.1.1 p.1.2 p.2 := by
  let M : ℝ := max hv_bound.choose 0
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨s₀, t₀⟩, x₀⟩
  have hg : Continuous fun p : (ℝ × ℝ) × E ↦
      gronwallBound 0 L (M + L * ‖p.2‖) |s₀ - p.1.1| :=
    (continuous_gronwallBound_zero L).comp
      (f := fun p : (ℝ × ℝ) × E ↦ (M + L * ‖p.2‖, |s₀ - p.1.1|)) (by fun_prop)
  have hc : Continuous fun p : (ℝ × ℝ) × E ↦
      Real.exp (L * |p.1.2 - s₀|) *
        (gronwallBound 0 L (M + L * ‖p.2‖) |s₀ - p.1.1| + dist p.2 x₀) := by fun_prop
  refine ((continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound s₀ x₀).continuousAt.comp
    (continuous_snd.comp continuous_fst).continuousAt).congr_dist ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_)
    (by simpa [gronwallBound_x0] using (hc.continuousAt (x := ((s₀, t₀), x₀))).tendsto)
  rw [dist_comm, ← nonautonomousFlow_trans v hv_cont hv_lip hv_bound p.1.1 s₀ p.1.2 p.2]
  refine (dist_nonautonomousFlow_le v hv_cont hv_lip hv_bound s₀ p.1.2 _ x₀).trans ?_
  gcongr
  exact (dist_triangle _ p.2 _).trans (add_le_add
    (dist_nonautonomousFlow_self_le_gronwall v hv_cont hv_lip hv_bound
      hv_bound.choose_spec p.1.1 s₀ p.2) le_rfl)

/-- The two-time evolution map of `ODE.nonautonomousFlow` packaged as a homeomorphism `E ≃ₜ E`,
with inverse given by backward evolution from `t` to `s`. -/
@[expose]
def nonautonomousFlowHomeomorph (s t : ℝ) : E ≃ₜ E where
  toFun := nonautonomousFlow v hv_cont hv_lip hv_bound s t
  invFun := nonautonomousFlow v hv_cont hv_lip hv_bound t s
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := (lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous
  continuous_invFun := (lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound t s).continuous

/-- Definitional unfolding of `ODE.nonautonomousFlowHomeomorph`. -/
theorem nonautonomousFlowHomeomorph_def (s t : ℝ) :
    nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound s t =
      { toFun := nonautonomousFlow v hv_cont hv_lip hv_bound s t
        invFun := nonautonomousFlow v hv_cont hv_lip hv_bound t s
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp
        continuous_toFun :=
          (lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous
        continuous_invFun :=
          (lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound t s).continuous } :=
  rfl

@[simp, grind =]
theorem nonautonomousFlowHomeomorph_apply (s t : ℝ) (x : E) :
    nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound s t x =
      nonautonomousFlow v hv_cont hv_lip hv_bound s t x :=
  rfl

@[simp, grind =]
theorem nonautonomousFlowHomeomorph_symm (s t : ℝ) :
    (nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound s t).symm =
      nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound t s := by
  ext x; rfl

@[simp]
theorem nonautonomousFlowHomeomorph_self (s : ℝ) :
    nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound s s = Homeomorph.refl E := by
  ext x; exact nonautonomousFlow_self v hv_cont hv_lip hv_bound s x

/-- Two-time composition law for `ODE.nonautonomousFlowHomeomorph`. -/
theorem nonautonomousFlowHomeomorph_trans (r s t : ℝ) :
    (nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound r s).trans
      (nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound s t) =
      nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound r t := by
  ext x; exact nonautonomousFlow_trans v hv_cont hv_lip hv_bound r s t x

end NonautonomousEstimates

end NonautonomousFlow

section NonautonomousMeasure

section SupportAndBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] (v : ℝ → E → E) {L : ℝ≥0}
  (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
  (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M) {M R : ℝ} {μ : Measure E}

/-- **Bounded-support preservation** under `ODE.nonautonomousFlow`. -/
theorem measure_map_nonautonomousFlow_compl_closedBall_eq_zero
    (hM : ∀ t x, ‖v t x‖ ≤ M) (hR : μ (closedBall (0 : E) R)ᶜ = 0) (s t : ℝ) :
    (μ.map (nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (closedBall (0 : E) (R + |t - s| * M))ᶜ = 0 := by
  rw [Measure.map_apply
    (lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hR
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff] at hx ⊢
  intro hxR
  apply hx
  have hd := dist_nonautonomousFlow_self_le v hv_cont hv_lip hv_bound hM s t x
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_add_norm_sub' (nonautonomousFlow v hv_cont hv_lip hv_bound s t x) x]

/-- Topological `Measure.support` form of bounded-support preservation under
`ODE.nonautonomousFlow`. -/
theorem support_map_nonautonomousFlow_subset_closedBall
    (hM : ∀ t x, ‖v t x‖ ≤ M) (hR : μ.support ⊆ closedBall (0 : E) R) (s t : ℝ) :
    (μ.map (nonautonomousFlow v hv_cont hv_lip hv_bound s t)).support ⊆
      closedBall (0 : E) (R + |t - s| * M) := by
  change (μ.map (nonautonomousFlowHomeomorph v hv_cont hv_lip hv_bound s t)).support ⊆ _
  rw [Measure.support_map_homeomorph]
  rintro _ ⟨x, hx, rfl⟩
  rw [nonautonomousFlowHomeomorph_apply, mem_closedBall_zero_iff]
  have hd := dist_nonautonomousFlow_self_le v hv_cont hv_lip hv_bound hM s t x
  rw [dist_eq_norm] at hd
  linarith [mem_closedBall_zero_iff.1 (hR hx),
    norm_le_norm_add_norm_sub' (nonautonomousFlow v hv_cont hv_lip hv_bound s t x) x]

end SupportAndBall

/-- **Absolute continuity preservation** under `ODE.nonautonomousFlow`. -/
theorem absolutelyContinuous_map_nonautonomousFlow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : Continuous (uncurry v))
    (hv_lip : ∀ t, LipschitzWith L (v t)) (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    {μ : Measure E} (hμ : μ ≪ volume) (s t : ℝ) :
    (μ.map (nonautonomousFlow v hv_cont hv_lip hv_bound s t)) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
  rw [Measure.map_apply
    (lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable hA]
  apply hμ
  have himg : nonautonomousFlow v hv_cont hv_lip hv_bound s t ⁻¹' A ⊆
      nonautonomousFlow v hv_cont hv_lip hv_bound t s '' A := fun x hx ↦
    ⟨nonautonomousFlow v hv_cont hv_lip hv_bound s t x, hx, by simp⟩
  exact measure_mono_null himg
    ((lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound t s).lipschitzOnWith
      |>.addHaar_image_eq_zero volume volume le_rfl hvol)

end NonautonomousMeasure

end ODE

namespace TauCeti

section WassersteinFlowStability

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem wassersteinEDist_self_map_le_aux {f : E → E} {B : ℝ}
    (hf : Measurable f) (hfB : ∀ x, dist (f x) x ≤ B) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) :
    wassersteinEDist p μ (μ.map f) ≤ ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹ := by
  have hmeas : Measurable fun x ↦ edist x (f x) :=
    measurable_edist.comp (measurable_id.prodMk hf)
  refine (wassersteinEDist_map_le measurable_edist hf.aemeasurable p (μ := μ)).trans ?_
  have hpt (x : E) : edist x (f x) ≤ ENNReal.ofReal B := by
    rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (hfB x)
  refine (eLpNorm_mono_eNorm (g := fun _ : E ↦ ENNReal.ofReal B)
    hmeas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpt x).trans_eq ?_
  rw [eLpNorm_const' (ENNReal.ofReal B) hp0 hp_top, eNorm_eq_self, one_div]

private theorem wassersteinEDist_self_map_top_le_aux {f : E → E} {B : ℝ}
    (hf : Measurable f) (hfB : ∀ x, dist (f x) x ≤ B) (μ : Measure E) :
    wassersteinEDist ∞ μ (μ.map f) ≤ ENNReal.ofReal B := by
  have hmeas : Measurable fun x ↦ edist x (f x) :=
    measurable_edist.comp (measurable_id.prodMk hf)
  refine (wassersteinEDist_map_le measurable_edist hf.aemeasurable ∞ (μ := μ)).trans ?_
  have hpt (x : E) : edist x (f x) ≤ ENNReal.ofReal B := by
    rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (hfB x)
  refine (eLpNorm_mono_eNorm (g := fun _ : E ↦ ENNReal.ofReal B)
    hmeas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpt x).trans ?_
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [eLpNorm_const (ENNReal.ofReal B) ENNReal.top_ne_zero hμ]; simp

private theorem wassersteinEDist_map_perturbation_aux {f g : E → E} {K : ℝ≥0} {B : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hB : 0 ≤ B)
    (hfg : ∀ x y, dist (f x) (g y) ≤ K * dist x y + B)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    wassersteinEDist p (μ.map f) (ν.map g) ≤
      (K : ℝ≥0∞) * wassersteinEDist p μ ν + ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨π₀, hπ₀⟩ := exists_isCoupling_iff.2 hmass
  set C : ℝ≥0∞ := ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹
  have hC_ne_top : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top μ univ))
  have hkey (π : Measure (E × E)) (hπ : IsCoupling π μ ν) :
      wassersteinEDist p (μ.map f) (ν.map g) ≤
        (K : ℝ≥0∞) * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π + C := by
    refine (wassersteinEDist_map_le_eLpNorm (p := p) hπ
      hf.aestronglyMeasurable hg.aestronglyMeasurable).trans ?_
    have hpt (z : E × E) : edist (f z.1) (g z.2) ≤
        (K : ℝ≥0∞) * edist z.1 z.2 + ENNReal.ofReal B := by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg K.coe_nonneg dist_nonneg) hB]
      exact ENNReal.ofReal_le_ofReal (hfg z.1 z.2)
    have hmono : eLpNorm (fun z : E × E ↦ edist (f z.1) (g z.2)) p π ≤
        eLpNorm ((fun z : E × E ↦ (K : ℝ≥0∞) * edist z.1 z.2) +
          fun _ : E × E ↦ ENNReal.ofReal B) p π :=
      eLpNorm_mono_eNorm (measurable_edist.comp (hf.prodMap hg)).aestronglyMeasurable
        fun z ↦ by simpa only [Pi.add_apply, eNorm_eq_self] using hpt z
    refine hmono.trans ((eLpNorm_add_le hp1).trans ?_)
    have hπu : π univ = μ univ := by rw [← Measure.fst_univ, hπ.fst_eq]
    rw [eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable,
      eLpNorm_const' (ENNReal.ofReal B) hp0 hp_top, eNorm_eq_self, one_div, hπu]
  by_cases hK : K = 0
  · simpa [hK] using hkey π₀ hπ₀
  · by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hCle : C ≤ wassersteinEDist p (μ.map f) (ν.map g) := le_add_self.trans hlt.le
    have hsub : (K : ℝ≥0∞) * wassersteinEDist p μ ν <
        wassersteinEDist p (μ.map f) (ν.map g) - C := by
      by_contra hge
      refine hlt.not_ge ?_
      calc wassersteinEDist p (μ.map f) (ν.map g)
          = wassersteinEDist p (μ.map f) (ν.map g) - C + C := (tsub_add_cancel_of_le hCle).symm
        _ ≤ (K : ℝ≥0∞) * wassersteinEDist p μ ν + C := by gcongr; exact le_of_not_gt hge
    have hdiv : wassersteinEDist p μ ν <
        (wassersteinEDist p (μ.map f) (ν.map g) - C) / (K : ℝ≥0∞) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hK))
        (Or.inl ENNReal.coe_ne_top)]
      simpa only [mul_comm] using hsub
    obtain ⟨π, hπ, hπlt⟩ := wassersteinEDist_lt_iff.1 hdiv
    have hmul : (K : ℝ≥0∞) * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π <
        wassersteinEDist p (μ.map f) (ν.map g) - C := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
    exact ((ENNReal.add_lt_add_right hC_ne_top hmul).trans_eq
      (tsub_add_cancel_of_le hCle)).not_ge (hkey π hπ)

private theorem exp_gronwall_relax_aux {L : ℝ≥0} {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (W m : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (L * τ)) * W + ENNReal.ofReal (gronwallBound 0 L D τ) * m ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * τ)) * W +
        m * ENNReal.ofReal (Real.exp (L * τ / p.toReal) * gronwallBound 0 L D τ) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hG0 : 0 ≤ gronwallBound 0 L D τ := by
    simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl hD L.coe_nonneg hτ
  refine add_le_add ?_ ?_
  · gcongr
    have h1 : 1 ≤ (p.toReal + 1) / p.toReal := by rw [le_div_iff₀ hp_pos]; linarith
    nlinarith [L.coe_nonneg]
  · rw [mul_comm]
    gcongr
    nlinarith [Real.one_le_exp (div_nonneg (mul_nonneg L.coe_nonneg hτ) hp_pos.le)]

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Spatial Lipschitz contraction of `W_p` under `ODE.globalSolution`.** -/
theorem wassersteinEDist_map_globalSolution_le (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (p : ℝ≥0∞) (μ ν : Measure E) (t : ℝ) :
    wassersteinEDist p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (Real.exp (L * |t|)) * wassersteinEDist p μ ν := by
  have h := wassersteinEDist_map_le_mul_of_ne_zero (p := p) measurable_edist
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (ODE.lipschitzWith_globalSolution v hv t) (NNReal.coe_ne_zero.1 (Real.exp_pos _).ne') μ ν
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- **Displacement bound for `W_p` (`0 < p < ∞`) under `ODE.globalSolution`.** -/
theorem wassersteinEDist_self_map_globalSolution_le (v : E → E) {L : ℝ≥0}
    (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) (t : ℝ) :
    wassersteinEDist p μ (μ.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (|t| * M) * (μ univ) ^ p.toReal⁻¹ :=
  wassersteinEDist_self_map_le_aux (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (fun x ↦ ODE.dist_globalSolution_self_le v hv hM x t) hp0 hp_top μ

/-- **Displacement bound for `W_∞` under `ODE.globalSolution`.** -/
theorem wassersteinEDist_self_map_globalSolution_top_le (v : E → E) {L : ℝ≥0}
    (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) (μ : Measure E) (t : ℝ) :
    wassersteinEDist ∞ μ (μ.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (|t| * M) :=
  wassersteinEDist_self_map_top_le_aux
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (fun x ↦ ODE.dist_globalSolution_self_le v hv hM x t) μ

/-- **Sharpness witness on `ℝ`** for `TauCeti.wassersteinEDist_self_map_globalSolution_le` and
`TauCeti.wassersteinEDist_self_map_globalSolution_top_le`: translating `Measure.dirac 0` along the
unit constant vector field (`M = 1`, `μ univ = 1`) achieves exact equality
`W_p(δ_0, Φ_t # δ_0) = ENNReal.ofReal |t|` for every `p ≠ 0` (both `0 < p < ∞` and `p = ∞`). -/
theorem wassersteinEDist_dirac_zero_map_globalSolution_const_one {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (t : ℝ) :
    wassersteinEDist p (Measure.dirac (0 : ℝ))
      ((Measure.dirac (0 : ℝ)).map fun x ↦
        ODE.globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t) =
      ENNReal.ofReal |t| := by
  have hmeas : Measurable fun x : ℝ ↦
      ODE.globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t :=
    (ODE.lipschitzWith_globalSolution _ (LipschitzWith.const 1) t).continuous.measurable
  rw [Measure.map_dirac' hmeas, ODE.globalSolution_const_one, zero_add,
    wassersteinEDist_dirac_dirac hp0, edist_dist, Real.dist_eq, zero_sub, abs_neg]

/-- **Sharp Grönwall perturbation bound for `W_p` (`1 ≤ p < ∞`) under `ODE.globalSolution`.**
For finite equal-mass measures `μ, ν` and Lipschitz fields `v, w` with `‖v x - w x‖ ≤ D`:
`W_p(Φ_t^v # μ, Φ_t^w # ν) ≤ exp(L * |t|) W_p(μ, ν) + gronwallBound 0 L D |t| * μ(E)^{1/p}`. -/
theorem wassersteinEDist_map_globalSolution_perturbation_le (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (t : ℝ) :
    wassersteinEDist p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution w hw x t) ≤
      ENNReal.ofReal (Real.exp (L * |t|)) * wassersteinEDist p μ ν +
        ENNReal.ofReal (gronwallBound 0 L D |t|) * (μ univ) ^ p.toReal⁻¹ := by
  have hG0 : 0 ≤ gronwallBound 0 L D |t| := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl ((norm_nonneg _).trans (hD 0)) L.coe_nonneg (abs_nonneg t)
  have h := wassersteinEDist_map_perturbation_aux
    (K := ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩)
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (ODE.lipschitzWith_globalSolution w hw t).continuous.measurable
    hG0 (fun x y ↦ ODE.dist_globalSolution_perturbation_le v w hv hw hD x y t) hp1 hp_top hmass
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- Relaxed exponential-prefactor form of
`TauCeti.wassersteinEDist_map_globalSolution_perturbation_le` for `0 ≤ t`, matching the prefactors
`exp (((p + 1) / p) L t)` and `exp (L t / p) * gronwallBound 0 L D t` in measure-PDE stability. -/
theorem wassersteinEDist_map_globalSolution_perturbation_le_exp_mul (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinEDist p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution w hw x t) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * t)) * wassersteinEDist p μ ν +
        (μ univ) ^ p.toReal⁻¹ *
          ENNReal.ofReal (Real.exp (L * t / p.toReal) * gronwallBound 0 L D t) := by
  have hsharp := wassersteinEDist_map_globalSolution_perturbation_le v w hv hw hD hp1 hp_top
    hmass t
  rw [abs_of_nonneg ht] at hsharp
  exact hsharp.trans (exp_gronwall_relax_aux ((norm_nonneg _).trans (hD 0)) ht hp1 hp_top _ _)

section NonautonomousWasserstein

variable (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : Continuous (uncurry v))
  (hv_lip : ∀ t, LipschitzWith L (v t)) (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)

/-- **Spatial Lipschitz contraction of `W_p` under `ODE.nonautonomousFlow`.** -/
theorem wassersteinEDist_map_nonautonomousFlow_le (p : ℝ≥0∞) (μ ν : Measure E) (s t : ℝ) :
    wassersteinEDist p (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (ν.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t)) ≤
      ENNReal.ofReal (Real.exp (L * |t - s|)) * wassersteinEDist p μ ν := by
  have h := wassersteinEDist_map_le_mul_of_ne_zero (p := p) measurable_edist
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t)
    (NNReal.coe_ne_zero.1 (Real.exp_pos _).ne') μ ν
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- **Displacement bound for `W_p` (`0 < p < ∞`) under `ODE.nonautonomousFlow`.** -/
theorem wassersteinEDist_self_map_nonautonomousFlow_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) (s t : ℝ) :
    wassersteinEDist p μ (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t)) ≤
      ENNReal.ofReal (|t - s| * M) * (μ univ) ^ p.toReal⁻¹ :=
  wassersteinEDist_self_map_le_aux
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.dist_nonautonomousFlow_self_le v hv_cont hv_lip hv_bound hM s t) hp0 hp_top μ

/-- **Displacement bound for `W_∞` under `ODE.nonautonomousFlow`.** -/
theorem wassersteinEDist_self_map_nonautonomousFlow_top_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M)
    (μ : Measure E) (s t : ℝ) :
    wassersteinEDist ∞ μ (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t)) ≤
      ENNReal.ofReal (|t - s| * M) :=
  wassersteinEDist_self_map_top_le_aux
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.dist_nonautonomousFlow_self_le v hv_cont hv_lip hv_bound hM s t) μ

end NonautonomousWasserstein

/-- **Sharp Grönwall perturbation bound for `W_p` (`1 ≤ p < ∞`) under `ODE.nonautonomousFlow`.** -/
theorem wassersteinEDist_map_nonautonomousFlow_perturbation_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (s t : ℝ) :
    wassersteinEDist p (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (ν.map (ODE.nonautonomousFlow w hw_cont hw_lip hw_bound s t)) ≤
      ENNReal.ofReal (Real.exp (L * |t - s|)) * wassersteinEDist p μ ν +
        ENNReal.ofReal (gronwallBound 0 L D |t - s|) * (μ univ) ^ p.toReal⁻¹ := by
  have hG0 : 0 ≤ gronwallBound 0 L D |t - s| := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl ((norm_nonneg _).trans (hD s 0)) L.coe_nonneg (abs_nonneg _)
  have h := wassersteinEDist_map_perturbation_aux
    (K := ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩)
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousFlow w hw_cont hw_lip hw_bound s t).continuous.measurable
    hG0
    (ODE.dist_nonautonomousFlow_perturbation_le v w hv_cont hv_lip hv_bound
      hw_cont hw_lip hw_bound hD s t) hp1 hp_top hmass
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- Relaxed exponential-prefactor form of
`TauCeti.wassersteinEDist_map_nonautonomousFlow_perturbation_le` for `s ≤ t`. -/
theorem wassersteinEDist_map_nonautonomousFlow_perturbation_le_exp_mul
    (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {s t : ℝ} (hst : s ≤ t) :
    wassersteinEDist p (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (ν.map (ODE.nonautonomousFlow w hw_cont hw_lip hw_bound s t)) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * (t - s))) *
        wassersteinEDist p μ ν +
        (μ univ) ^ p.toReal⁻¹ *
          ENNReal.ofReal (Real.exp (L * (t - s) / p.toReal) * gronwallBound 0 L D (t - s)) := by
  have hsub : 0 ≤ t - s := sub_nonneg.2 hst
  have hsharp := wassersteinEDist_map_nonautonomousFlow_perturbation_le v w
    hv_cont hv_lip hv_bound hw_cont hw_lip hw_bound hD hp1 hp_top hmass s t
  rw [abs_of_nonneg hsub] at hsharp
  exact hsharp.trans (exp_gronwall_relax_aux ((norm_nonneg _).trans (hD s 0)) hsub hp1 hp_top _ _)

end WassersteinFlowStability

end TauCeti

end
