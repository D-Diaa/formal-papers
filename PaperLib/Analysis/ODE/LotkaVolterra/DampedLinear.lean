module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Non-Autonomous Scalar Damped Linear ODEs on `[0, ∞)`

Reusable theory for the non-autonomous scalar damped linear ordinary differential equation
$$v'(t) = -a(t) v(t) + b(t), \qquad t \in [0, \infty),$$
with coefficients $a, b : \mathbb{R} \to \mathbb{R}$ continuous on $[0, \infty)$:

1. **Solution predicate**: `ODE.IsScalarLinearForcedSol` requiring `HasDerivWithinAt` within
   `Set.Ici (0 : ℝ)` at every $t \ge 0$, with `ODE.isScalarLinearForcedSol_def`,
   `ODE.isScalarLinearForcedSol_iff`, and `ODE.isScalarLinearForcedSol_of_hasDerivAt`.
2. **Duhamel / variation-of-constants representation**: explicit formula
   `ODE.scalarLinearForcedSol`, existence (`ODE.isScalarLinearForcedSol_scalarLinearForcedSol`),
   and uniqueness (`ODE.eq_scalarLinearForcedSol`).
3. **Nonnegativity and uniform $L^\infty$ bounds**: `ODE.nonneg_of_isScalarLinearForcedSol`,
   `ODE.le_of_damping_lower_bound`, `ODE.le_max_of_damping_lower_bound`,
   `ODE.abs_sub_le_integral_of_damping_lower_bound`, and `ODE.abs_sub_le_of_sup_forcing`.
4. **Global asymptotic convergence**: `ODE.tendsto_of_damping_lower_bound_of_tendsto_residual` and
   `ODE.tendsto_div_of_damping_lower_bound_of_tendsto`.
5. **Multiplicative integrating-factor rewriting**: `ODE.scalarLinearForcedSol_eq_factor` and
   `ODE.le_of_factor_damping` for damping decompositions $a(t) = 2 g(t) + c$ with $p' = -g p$.
6. **Periodic response and exponential attraction**: explicit `T`-periodic initial value
   `ODE.periodicScalarLinearForcedInit` and Duhamel solution `ODE.periodicScalarLinearForcedSol`,
   periodicity (`ODE.periodicScalarLinearForcedSol_add_period`), two-point and periodic uniqueness
   (`ODE.eqOn_periodicScalarLinearForcedSol`,
   `ODE.eqOn_periodicScalarLinearForcedSol_of_periodic`), nonnegativity
   (`ODE.periodicScalarLinearForcedInit_nonneg`, `ODE.periodicScalarLinearForcedSol_nonneg`), and
   exponential attraction (`ODE.sub_periodicScalarLinearForcedSol_eq`,
   `ODE.abs_sub_periodicScalarLinearForcedSol_le`,
   `ODE.tendsto_sub_periodicScalarLinearForcedSol`).
7. **Witnesses and sharpness**: `ODE.dampedLinear_tendsto_witness` (time-varying damping and
   forcing converging to $2$) and `ODE.exists_counterexample_pointwise_gronwall` (failure of the
   naive pointwise residual bound at a zero of the forcing).

## Main declarations

* `ODE.IsScalarLinearForcedSol`, `ODE.isScalarLinearForcedSol_def`,
  `ODE.isScalarLinearForcedSol_iff`, `ODE.isScalarLinearForcedSol_of_hasDerivAt`
* `ODE.scalarLinearForcedSol`, `ODE.scalarLinearForcedSol_def`,
  `ODE.scalarLinearForcedSol_apply`, `ODE.scalarLinearForcedSol_zero`,
  `ODE.isScalarLinearForcedSol_scalarLinearForcedSol`, `ODE.eq_scalarLinearForcedSol`
* `ODE.nonneg_of_isScalarLinearForcedSol`, `ODE.le_of_damping_lower_bound`,
  `ODE.le_max_of_damping_lower_bound`, `ODE.abs_sub_le_integral_of_damping_lower_bound`,
  `ODE.abs_sub_le_of_sup_forcing`
* `ODE.tendsto_of_damping_lower_bound_of_tendsto_residual`,
  `ODE.tendsto_div_of_damping_lower_bound_of_tendsto`
* `ODE.scalarLinearForcedSol_eq_factor`, `ODE.le_of_factor_damping`
* `ODE.periodicScalarLinearForcedInit`, `ODE.periodicScalarLinearForcedInit_def`,
  `ODE.periodicScalarLinearForcedInit_apply`, `ODE.periodicScalarLinearForcedSol`,
  `ODE.periodicScalarLinearForcedSol_def`, `ODE.periodicScalarLinearForcedSol_apply`,
  `ODE.periodicScalarLinearForcedSol_zero`,
  `ODE.isScalarLinearForcedSol_periodicScalarLinearForcedSol`,
  `ODE.periodicScalarLinearForcedSol_add_period`, `ODE.eqOn_periodicScalarLinearForcedSol`,
  `ODE.eqOn_periodicScalarLinearForcedSol_of_periodic`,
  `ODE.sub_periodicScalarLinearForcedSol_eq`, `ODE.abs_sub_periodicScalarLinearForcedSol_le`,
  `ODE.tendsto_sub_periodicScalarLinearForcedSol`,
  `ODE.periodicScalarLinearForcedInit_nonneg`, `ODE.periodicScalarLinearForcedSol_nonneg`
* `ODE.dampedLinear_tendsto_witness`, `ODE.exists_counterexample_pointwise_gronwall`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Solution Predicate -/

section SolutionPredicate

/-- `v : ℝ → ℝ` is a solution on `[0, ∞)` of the non-autonomous scalar damped linear ODE
`v'(t) = -a(t) * v(t) + b(t)`. -/
def IsScalarLinearForcedSol (a b v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (-a t * v t + b t) (Set.Ici 0) t

/-- Unfolding lemma for `ODE.IsScalarLinearForcedSol`. -/
theorem isScalarLinearForcedSol_def (a b v : ℝ → ℝ) :
    IsScalarLinearForcedSol a b v =
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (-a t * v t + b t) (Set.Ici 0) t) := rfl

/-- Equivalence unfolding `ODE.IsScalarLinearForcedSol`. -/
@[simp, grind =] theorem isScalarLinearForcedSol_iff (a b v : ℝ → ℝ) :
    IsScalarLinearForcedSol a b v ↔
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (-a t * v t + b t) (Set.Ici 0) t := Iff.rfl

/-- Every function having the two-sided derivative `-a t * v t + b t` at all `t ≥ 0` satisfies
`ODE.IsScalarLinearForcedSol a b v`. -/
theorem isScalarLinearForcedSol_of_hasDerivAt {a b v : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt v (-a t * v t + b t) t) :
    IsScalarLinearForcedSol a b v :=
  fun t ht ↦ (hv t ht).hasDerivWithinAt

end SolutionPredicate

/-! ### 2. Explicit Duhamel / Variation-of-Constants Formula -/

section VariationOfConstants

/-- Explicit Duhamel / variation-of-constants solution on `[0, ∞)` of `v' = -a v + b` with
initial value `v₀` at `t = 0`. -/
noncomputable def scalarLinearForcedSol (a b : ℝ → ℝ) (v₀ t : ℝ) : ℝ :=
  v₀ * Real.exp (-∫ s in (0 : ℝ)..t, a s) +
    ∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u)

/-- Function-level unfolding of `ODE.scalarLinearForcedSol`. -/
theorem scalarLinearForcedSol_def (a b : ℝ → ℝ) (v₀ : ℝ) :
    scalarLinearForcedSol a b v₀ = fun t ↦
      v₀ * Real.exp (-∫ s in (0 : ℝ)..t, a s) +
        ∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u) := rfl

/-- Pointwise evaluation of `ODE.scalarLinearForcedSol`. -/
@[simp, grind =] theorem scalarLinearForcedSol_apply (a b : ℝ → ℝ) (v₀ t : ℝ) :
    scalarLinearForcedSol a b v₀ t =
      v₀ * Real.exp (-∫ s in (0 : ℝ)..t, a s) +
        ∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u) := rfl

/-- Initial value of `ODE.scalarLinearForcedSol` at `t = 0`. -/
theorem scalarLinearForcedSol_zero (a b : ℝ → ℝ) (v₀ : ℝ) :
    scalarLinearForcedSol a b v₀ 0 = v₀ := by
  simp only [scalarLinearForcedSol_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    mul_one, add_zero]

private lemma continuous_clampZero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    Continuous (fun x : ℝ ↦ f (max x 0)) :=
  hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

private lemma intervalIntegrable_of_continuousOn_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable f volume s t :=
  (hf.mono (ordConnected_Ici.uIcc_subset hs ht)).intervalIntegrable

private lemma integral_sub_integral_eq_of_continuousOn_Ici {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, a u) - (∫ u in (0 : ℝ)..s, a u) = ∫ u in s..t, a u := by
  have h1 := intervalIntegrable_of_continuousOn_Ici ha le_rfl hs
  have h2 := intervalIntegrable_of_continuousOn_Ici ha hs ht
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma continuous_primitive_clampZero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f (max s 0)) :=
  continuous_iff_continuousAt.2 fun t ↦
    ((continuous_clampZero hf).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

private lemma integral_clampZero_eq {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ u in s..t, f (max u 0) = ∫ u in s..t, f u :=
  intervalIntegral.integral_congr fun u hu ↦ by
    have hu0 : 0 ≤ u := (ordConnected_Ici.uIcc_subset hs ht hu)
    simp [max_eq_left hu0]

private lemma continuousOn_exp_neg_integral_right {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun s ↦ Real.exp (-∫ u in s..t, a u)) (Set.Icc 0 t) := by
  let A' : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, a (max u 0)
  have hA' : Continuous A' := continuous_primitive_clampZero ha
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (A' s - A' t)) :=
    Real.continuous_exp.comp (hA'.sub continuous_const)
  refine hcont.continuousOn.congr fun s hs ↦ ?_
  have h1 : A' s = ∫ u in (0 : ℝ)..s, a u := integral_clampZero_eq le_rfl hs.1
  have h2 : A' t = ∫ u in (0 : ℝ)..t, a u := integral_clampZero_eq le_rfl ht
  dsimp only
  rw [h1, h2, ← integral_sub_integral_eq_of_continuousOn_Ici ha hs.1 ht]
  ring_nf

/-- `ODE.scalarLinearForcedSol a b v₀` is a solution on `[0, ∞)` of `v' = -a v + b` whenever
`a` and `b` are continuous on `[0, ∞)`. -/
theorem isScalarLinearForcedSol_scalarLinearForcedSol {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) (v₀ : ℝ) :
    IsScalarLinearForcedSol a b (scalarLinearForcedSol a b v₀) := by
  let a' : ℝ → ℝ := fun x ↦ a (max x 0)
  let b' : ℝ → ℝ := fun x ↦ b (max x 0)
  have ha' : Continuous a' := continuous_clampZero ha
  have hb' : Continuous b' := continuous_clampZero hb
  let A' : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, a' u
  have hA'c : Continuous A' := continuous_primitive_clampZero ha
  let g' : ℝ → ℝ := fun s ↦ b' s * Real.exp (A' s)
  have hg' : Continuous g' := hb'.mul (Real.continuous_exp.comp hA'c)
  let B' : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g' s
  let w : ℝ → ℝ := fun t ↦ Real.exp (-A' t) * (v₀ + B' t)
  have hw_eq : ∀ t ∈ Set.Ici (0 : ℝ), scalarLinearForcedSol a b v₀ t = w t := fun t ht ↦ by
    have hA_eq : A' t = ∫ u in (0 : ℝ)..t, a u := integral_clampZero_eq le_rfl ht
    have hint_eq : (∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u)) =
        Real.exp (-A' t) * B' t := by
      have hcongr : (∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u)) =
          ∫ s in (0 : ℝ)..t, g' s * Real.exp (-A' t) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        have hAs : A' s = ∫ u in (0 : ℝ)..s, a u := integral_clampZero_eq le_rfl hs.1
        have hsub : -∫ u in s..t, a u = A' s - A' t := by
          rw [hAs, hA_eq, ← integral_sub_integral_eq_of_continuousOn_Ici ha hs.1 ht]
          ring
        dsimp [g', b']
        rw [max_eq_left hs.1, hsub, sub_eq_add_neg, Real.exp_add]
        ring
      rw [hcongr, intervalIntegral.integral_mul_const, mul_comm]
    simp only [scalarLinearForcedSol_apply, w, ← hA_eq, hint_eq]
    ring
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hA'_d : HasDerivAt A' (a t) t := by
    simpa [a', max_eq_left ht0] using (ha'.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hB'_d : HasDerivAt B' (b t * Real.exp (A' t)) t := by
    simpa [g', b', max_eq_left ht0] using (hg'.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hw_d : HasDerivAt w (-a t * w t + b t) t := by
    refine ((hA'_d.neg.exp).mul (hB'_d.const_add v₀)).congr_deriv ?_
    have hcanc : Real.exp (-A' t) * Real.exp (A' t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp [w]
    linear_combination b t * hcanc
  refine hw_d.hasDerivWithinAt.congr (fun s hs ↦ hw_eq s hs) (hw_eq t ht) |>.congr_deriv ?_
  rw [hw_eq t ht]

/-- **Uniqueness / exact Duhamel representation**: any solution on `[0, ∞)` of `v' = -a v + b`
with `a, b` continuous on `[0, ∞)` agrees on `[0, ∞)` with `ODE.scalarLinearForcedSol a b (v 0)`. -/
theorem eq_scalarLinearForcedSol {a b v : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) :
    ∀ t : ℝ, 0 ≤ t → v t = scalarLinearForcedSol a b (v 0) t := by
  let u : ℝ → ℝ := scalarLinearForcedSol a b (v 0)
  have hu : IsScalarLinearForcedSol a b u :=
    isScalarLinearForcedSol_scalarLinearForcedSol ha hb (v 0)
  have hdiff : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun x ↦ v x - u x) ((-a s) • (v s - u s)) (Set.Ici 0) s := by
    intro s hs
    exact ((hv s hs).sub (hu s hs)).congr_deriv (by simp only [smul_eq_mul]; ring)
  intro t ht
  have hzero := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici ha.neg
    hdiff (Set.mem_Ici.mpr le_rfl) ht
  have hu0 : u 0 = v 0 := scalarLinearForcedSol_zero a b (v 0)
  rw [hu0, sub_self, smul_zero, sub_eq_zero] at hzero
  exact hzero

end VariationOfConstants

/-! ### 3. Nonnegativity and Uniform `L^∞` A Priori Bounds -/

section AprioriBounds

private lemma exp_neg_integral_le_exp_neg_mul_sub {a : ℝ → ℝ} {ζ s t : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (haζ : ∀ u : ℝ, 0 ≤ u → ζ ≤ a u)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-∫ u in s..t, a u) ≤ Real.exp (-ζ * (t - s)) := by
  refine Real.exp_le_exp.mpr ?_
  have hmono : ∫ _ in s..t, ζ ≤ ∫ u in s..t, a u :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const
      (intervalIntegrable_of_continuousOn_Ici ha hs (hs.trans hst))
      fun u hu ↦ haζ u (hs.trans hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma integral_exp_neg_mul_sub (ζ a b : ℝ) (hζ : ζ ≠ 0) :
    ∫ s in a..b, Real.exp (-ζ * (b - s)) = (1 - Real.exp (-ζ * (b - a))) / ζ := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-ζ * (b - s)) / ζ
  have hF : ∀ s ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-ζ * (b - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -ζ * (b - x)) (-ζ * -1) s :=
      ((hasDerivAt_id s).const_sub b).const_mul (-ζ)
    refine (hlin.exp.div_const ζ).congr_deriv ?_
    rw [show -ζ * -1 = ζ by ring, mul_div_cancel_right₀ _ hζ]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-ζ * (b - s))) volume a b :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, sub_div]

/-- **Positivity preservation**: if `v' = -a v + b` on `[0, ∞)` with `a, b` continuous on
`[0, ∞)`, `v 0 ≥ 0`, and `b t ≥ 0` for all `t ≥ 0`, then `v t ≥ 0` for all `t ≥ 0`. -/
theorem nonneg_of_isScalarLinearForcedSol {a b v : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hv0 : 0 ≤ v 0)
    (hb0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ v t := by
  intro t ht
  rw [eq_scalarLinearForcedSol ha hb hv t ht, scalarLinearForcedSol_apply]
  refine add_nonneg (mul_nonneg hv0 (Real.exp_pos _).le) ?_
  exact intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hb0 s hs.1) (Real.exp_pos _).le

/-- **Exponential-interpolation upper bound** under uniform positive damping `a t ≥ ζ > 0` and
nonnegative bounded forcing `0 ≤ b t ≤ B`. -/
theorem le_of_damping_lower_bound {a b v : ℝ → ℝ} {ζ B : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hζ : 0 < ζ)
    (haζ : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) (hv0 : 0 ≤ v 0)
    (hbB : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t ∧ b t ≤ B) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ v 0 * Real.exp (-ζ * t) + (B / ζ) * (1 - Real.exp (-ζ * t)) := by
  intro t ht
  rw [eq_scalarLinearForcedSol ha hb hv t ht, scalarLinearForcedSol_apply]
  have h1 : v 0 * Real.exp (-∫ s in (0 : ℝ)..t, a s) ≤ v 0 * Real.exp (-ζ * t) := by
    refine mul_le_mul_of_nonneg_left ?_ hv0
    simpa only [sub_zero] using exp_neg_integral_le_exp_neg_mul_sub ha haζ le_rfl ht
  have hint_lhs : IntervalIntegrable (fun s ↦ b s * Real.exp (-∫ u in s..t, a u)) volume 0 t :=
    ((hb.mono Icc_subset_Ici_self).mul
      (continuousOn_exp_neg_integral_right ha ht)).intervalIntegrable_of_Icc ht
  have hint_rhs : IntervalIntegrable (fun s ↦ B * Real.exp (-ζ * (t - s))) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  have h2 : (∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u)) ≤
      ∫ s in (0 : ℝ)..t, B * Real.exp (-ζ * (t - s)) := by
    refine intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
    have hbs := hbB s hs.1
    exact mul_le_mul hbs.2 (exp_neg_integral_le_exp_neg_mul_sub ha haζ hs.1 hs.2)
      (Real.exp_pos _).le (hbs.1.trans hbs.2)
  have hrhs_eq : (∫ s in (0 : ℝ)..t, B * Real.exp (-ζ * (t - s))) =
      (B / ζ) * (1 - Real.exp (-ζ * t)) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub ζ 0 t hζ.ne', sub_zero]
    ring
  linarith

/-- **Uniform $L^\infty$ bound** `v t ≤ max (v 0) (B / ζ)` under uniform positive damping
`a t ≥ ζ > 0` and nonnegative bounded forcing `0 ≤ b t ≤ B`. -/
theorem le_max_of_damping_lower_bound {a b v : ℝ → ℝ} {ζ B : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hζ : 0 < ζ)
    (haζ : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) (hv0 : 0 ≤ v 0)
    (hbB : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t ∧ b t ≤ B) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ max (v 0) (B / ζ) := by
  intro t ht
  have hle := le_of_damping_lower_bound ha hb hv hζ haζ hv0 hbB t ht
  have hexp_pos : 0 ≤ Real.exp (-ζ * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-ζ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : v 0 * Real.exp (-ζ * t) ≤ max (v 0) (B / ζ) * Real.exp (-ζ * t) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos
  have h2 : (B / ζ) * (1 - Real.exp (-ζ * t)) ≤ max (v 0) (B / ζ) * (1 - Real.exp (-ζ * t)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hexp_le)
  linarith

/-- **Residual Duhamel error bound** relative to any reference value `vInf : ℝ` under a lower
damping bound `a t ≥ ζ` on `[0, ∞)` (valid for any `ζ : ℝ`, in particular `ζ > 0`). -/
theorem abs_sub_le_integral_of_damping_lower_bound {a b v : ℝ → ℝ} {ζ vInf : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (haζ : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) :
    ∀ t : ℝ, 0 ≤ t → |v t - vInf| ≤ |v 0 - vInf| * Real.exp (-ζ * t) +
      ∫ s in (0 : ℝ)..t, |b s - a s * vInf| * Real.exp (-ζ * (t - s)) := by
  let w : ℝ → ℝ := fun t ↦ v t - vInf
  let r : ℝ → ℝ := fun t ↦ b t - a t * vInf
  have hr : ContinuousOn r (Set.Ici 0) := hb.sub (ha.mul continuousOn_const)
  have hw : IsScalarLinearForcedSol a r w := fun t ht ↦ by
    convert (hv t ht).sub_const vInf using 1
    dsimp [w, r]
    ring
  intro t ht
  have hrep := eq_scalarLinearForcedSol ha hr hw t ht
  rw [show w t = v t - vInf from rfl, show w 0 = v 0 - vInf from rfl,
    scalarLinearForcedSol_apply] at hrep
  have htri : |v t - vInf| ≤ |(v 0 - vInf) * Real.exp (-∫ s in (0 : ℝ)..t, a s)| +
      |∫ s in (0 : ℝ)..t, r s * Real.exp (-∫ u in s..t, a u)| := by
    rw [hrep]; exact abs_add_le _ _
  have hterm1 : |(v 0 - vInf) * Real.exp (-∫ s in (0 : ℝ)..t, a s)| ≤
      |v 0 - vInf| * Real.exp (-ζ * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [sub_zero] using exp_neg_integral_le_exp_neg_mul_sub ha haζ le_rfl ht
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-ζ * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_lhs : IntervalIntegrable (fun s ↦ |r s| * Real.exp (-∫ u in s..t, a u)) volume 0 t :=
    ((hr.abs.mono Icc_subset_Ici_self).mul
      (continuousOn_exp_neg_integral_right ha ht)).intervalIntegrable_of_Icc ht
  have hint_rhs : IntervalIntegrable (fun s ↦ |r s| * Real.exp (-ζ * (t - s))) volume 0 t :=
    ((hr.abs.mono Icc_subset_Ici_self).mul hcont_exp.continuousOn).intervalIntegrable_of_Icc ht
  have habs_int : |∫ s in (0 : ℝ)..t, r s * Real.exp (-∫ u in s..t, a u)| ≤
      ∫ s in (0 : ℝ)..t, |r s| * Real.exp (-∫ u in s..t, a u) := by
    have h1 : |∫ s in (0 : ℝ)..t, r s * Real.exp (-∫ u in s..t, a u)| ≤
        ∫ s in (0 : ℝ)..t, |r s * Real.exp (-∫ u in s..t, a u)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ r s * Real.exp (-∫ u in s..t, a u)) ht
    refine h1.trans_eq (intervalIntegral.integral_congr fun s _ ↦ ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmono : (∫ s in (0 : ℝ)..t, |r s| * Real.exp (-∫ u in s..t, a u)) ≤
      ∫ s in (0 : ℝ)..t, |r s| * Real.exp (-ζ * (t - s)) :=
    intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦
      mul_le_mul_of_nonneg_left (exp_neg_integral_le_exp_neg_mul_sub ha haζ hs.1 hs.2)
        (abs_nonneg _)
  exact htri.trans (add_le_add hterm1 (habs_int.trans hmono))

/-- **Finite-horizon supremum error bound** from a uniform bound `|b s - a s * vInf| ≤ M` on
`[0, t]` (`M ≥ 0` follows automatically from `0 ∈ [0, t]`). -/
theorem abs_sub_le_of_sup_forcing {a b v : ℝ → ℝ} {ζ vInf M t : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hζ : 0 < ζ)
    (haζ : ∀ s : ℝ, 0 ≤ s → ζ ≤ a s) (ht : 0 ≤ t)
    (hM : ∀ s ∈ Set.Icc 0 t, |b s - a s * vInf| ≤ M) :
    |v t - vInf| ≤ |v 0 - vInf| * Real.exp (-ζ * t) + (M / ζ) * (1 - Real.exp (-ζ * t)) := by
  have hbase := abs_sub_le_integral_of_damping_lower_bound (vInf := vInf) ha hb hv haζ t ht
  have hr : ContinuousOn (fun s ↦ |b s - a s * vInf|) (Set.Icc 0 t) :=
    ((hb.sub (ha.mul continuousOn_const)).abs).mono Icc_subset_Ici_self
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-ζ * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_lhs : IntervalIntegrable
      (fun s ↦ |b s - a s * vInf| * Real.exp (-ζ * (t - s))) volume 0 t :=
    (hr.mul hcont_exp.continuousOn).intervalIntegrable_of_Icc ht
  have hint_rhs : IntervalIntegrable (fun s ↦ M * Real.exp (-ζ * (t - s))) volume 0 t :=
    (continuous_const.mul hcont_exp).intervalIntegrable 0 t
  have hmono : (∫ s in (0 : ℝ)..t, |b s - a s * vInf| * Real.exp (-ζ * (t - s))) ≤
      ∫ s in (0 : ℝ)..t, M * Real.exp (-ζ * (t - s)) :=
    intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦
      mul_le_mul_of_nonneg_right (hM s hs) (Real.exp_pos _).le
  have hrhs_eq : (∫ s in (0 : ℝ)..t, M * Real.exp (-ζ * (t - s))) =
      (M / ζ) * (1 - Real.exp (-ζ * t)) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub ζ 0 t hζ.ne', sub_zero]
    ring
  linarith

end AprioriBounds

/-! ### 4. Global Asymptotic Convergence -/

section Asymptotics

/-- **Global asymptotic convergence** toward `vInf` when `a t ≥ ζ > 0` uniformly on `[0, ∞)` and
the residual `b t - a t * vInf → 0` as `t → +∞`. -/
theorem tendsto_of_damping_lower_bound_of_tendsto_residual {a b v : ℝ → ℝ} {ζ vInf : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hζ : 0 < ζ)
    (haζ : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t)
    (hres : Tendsto (fun t ↦ b t - a t * vInf) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 vInf) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ → ℝ := fun t ↦ b t - a t * vInf
  have hr_cont : ContinuousOn r (Set.Ici 0) := hb.sub (ha.mul continuousOn_const)
  obtain ⟨T0_raw, hT0_raw⟩ := Metric.tendsto_atTop.1 hres (ε * ζ / 4) (by positivity)
  let T0 : ℝ := max T0_raw 0
  have hT0_nonneg : 0 ≤ T0 := le_max_right _ _
  have hT0_bound : ∀ s : ℝ, T0 ≤ s → |r s| ≤ ε * ζ / 4 := fun s hs ↦ by
    have := hT0_raw s ((le_max_left _ _).trans hs)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  let C0 : ℝ := |v 0 - vInf| + ∫ s in (0 : ℝ)..T0, |r s| * Real.exp (ζ * s)
  have hC0_nonneg : 0 ≤ C0 := by
    refine add_nonneg (abs_nonneg _) ?_
    exact intervalIntegral.integral_nonneg hT0_nonneg fun s _ ↦
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hdecay : Tendsto (fun t : ℝ ↦ C0 * Real.exp (-ζ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -(ζ * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hζ)
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-ζ * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hmul).congr fun t ↦ by
        simp only [Function.comp_apply, neg_mul]
    simpa only [mul_zero] using hexp_lim.const_mul C0
  obtain ⟨T1_raw, hT1_raw⟩ := Metric.tendsto_atTop.1 hdecay (ε / 2) (by positivity)
  refine ⟨max T0 T1_raw, fun t ht ↦ ?_⟩
  have ht_T0 : T0 ≤ t := (le_max_left _ _).trans ht
  have ht_T1 : T1_raw ≤ t := (le_max_right _ _).trans ht
  have ht_nonneg : 0 ≤ t := hT0_nonneg.trans ht_T0
  have hhead_lt : C0 * Real.exp (-ζ * t) < ε / 2 := by
    have h1 := hT1_raw t ht_T1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0_nonneg (Real.exp_pos _).le)] at h1
  have habs_int : ContinuousOn (fun s ↦ |r s| * Real.exp (-ζ * (t - s))) (Set.Icc 0 t) :=
    ((hr_cont.abs.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn)
  have hint1 : IntervalIntegrable (fun s ↦ |r s| * Real.exp (-ζ * (t - s))) volume 0 T0 :=
    (habs_int.mono (Set.Icc_subset_Icc_right ht_T0)).intervalIntegrable_of_Icc hT0_nonneg
  have hint2 : IntervalIntegrable (fun s ↦ |r s| * Real.exp (-ζ * (t - s))) volume T0 t :=
    (habs_int.mono (Set.Icc_subset_Icc_left hT0_nonneg)).intervalIntegrable_of_Icc ht_T0
  have hsplit : (∫ s in (0 : ℝ)..t, |r s| * Real.exp (-ζ * (t - s))) =
      (∫ s in (0 : ℝ)..T0, |r s| * Real.exp (-ζ * (t - s))) +
        ∫ s in T0..t, |r s| * Real.exp (-ζ * (t - s)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hhead_eq : (∫ s in (0 : ℝ)..T0, |r s| * Real.exp (-ζ * (t - s))) =
      Real.exp (-ζ * t) * ∫ s in (0 : ℝ)..T0, |r s| * Real.exp (ζ * s) := by
    have hc : (∫ s in (0 : ℝ)..T0, |r s| * Real.exp (-ζ * (t - s))) =
        ∫ s in (0 : ℝ)..T0, Real.exp (-ζ * t) * (|r s| * Real.exp (ζ * s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show -ζ * (t - s) = -ζ * t + ζ * s by ring, Real.exp_add]; ring
    rw [hc, intervalIntegral.integral_const_mul]
  have htail_le : (∫ s in T0..t, |r s| * Real.exp (-ζ * (t - s))) ≤ ε / 4 := by
    have hint_rhs : IntervalIntegrable (fun s ↦ (ε * ζ / 4) * Real.exp (-ζ * (t - s)))
        volume T0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable T0 t
    have hmono := intervalIntegral.integral_mono_on ht_T0 hint2 hint_rhs fun s hs ↦
      mul_le_mul_of_nonneg_right (hT0_bound s hs.1) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub ζ T0 t hζ.ne'] at hmono
    have hfrac_le : (1 - Real.exp (-ζ * (t - T0))) / ζ ≤ 1 / ζ :=
      div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hζ.le
    calc (∫ s in T0..t, |r s| * Real.exp (-ζ * (t - s)))
        ≤ (ε * ζ / 4) * ((1 - Real.exp (-ζ * (t - T0))) / ζ) := hmono
      _ ≤ (ε * ζ / 4) * (1 / ζ) := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = ε / 4 := by field_simp
  have hbase := abs_sub_le_integral_of_damping_lower_bound (vInf := vInf) ha hb hv haζ t
    ht_nonneg
  rw [Real.dist_eq]
  have hC0_eq : |v 0 - vInf| * Real.exp (-ζ * t) +
      (∫ s in (0 : ℝ)..T0, |r s| * Real.exp (-ζ * (t - s))) = C0 * Real.exp (-ζ * t) := by
    rw [hhead_eq]; dsimp [C0]; ring
  linarith

/-- **Global asymptotic convergence** toward `bInf / aInf` when `a t ≥ ζ > 0` uniformly on
`[0, ∞)`, `a t → aInf > 0`, and `b t → bInf`. -/
theorem tendsto_div_of_damping_lower_bound_of_tendsto {a b v : ℝ → ℝ} {ζ aInf bInf : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hζ : 0 < ζ)
    (haζ : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t)
    (ha_lim : Tendsto a atTop (𝓝 aInf)) (haInf : 0 < aInf)
    (hb_lim : Tendsto b atTop (𝓝 bInf)) :
    Tendsto v atTop (𝓝 (bInf / aInf)) := by
  refine tendsto_of_damping_lower_bound_of_tendsto_residual ha hb hv hζ haζ ?_
  have hsub : Tendsto (fun t ↦ b t - a t * (bInf / aInf)) atTop
      (𝓝 (bInf - aInf * (bInf / aInf))) :=
    hb_lim.sub (ha_lim.mul_const (bInf / aInf))
  rwa [mul_div_cancel₀ _ haInf.ne', sub_self] at hsub

end Asymptotics

/-! ### 5. Multiplicative Integrating-Factor Rewriting -/

section FactorDamping

private lemma integral_two_mul_add_const {a g : ℝ → ℝ} {c s t : ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (ha : ∀ u : ℝ, 0 ≤ u → a u = 2 * g u + c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ u in s..t, a u = 2 * (∫ u in s..t, g u) + (t - s) * c := by
  have hg_int : IntervalIntegrable g volume s t := intervalIntegrable_of_continuousOn_Ici hg hs ht
  calc ∫ u in s..t, a u
      = ∫ u in s..t, (2 * g u + c) := intervalIntegral.integral_congr fun u hu ↦
        ha u (ordConnected_Ici.uIcc_subset hs ht hu)
    _ = (∫ u in s..t, 2 * g u) + ∫ _ in s..t, c :=
        intervalIntegral.integral_add (hg_int.const_mul 2) intervalIntegrable_const
    _ = 2 * (∫ u in s..t, g u) + (t - s) * c := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]

/-- **Multiplicative integrating-factor identity**: if `p' = -g p` on `[0, ∞)` with `p 0 > 0`
and `a = 2 g + c`, then `ODE.scalarLinearForcedSol a b v₀ t` rewrites in terms of `(p t)^2` and
`exp (-c * t)`. -/
theorem scalarLinearForcedSol_eq_factor {a b p g : ℝ → ℝ} {v₀ c : ℝ}
    (hg : ContinuousOn g (Set.Ici 0))
    (hp : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p (-g t * p t) (Set.Ici 0) t)
    (hp0 : 0 < p 0) (ha : ∀ t : ℝ, 0 ≤ t → a t = 2 * g t + c) :
    ∀ t : ℝ, 0 ≤ t → scalarLinearForcedSol a b v₀ t =
      (v₀ / (p 0) ^ 2) * (p t) ^ 2 * Real.exp (-c * t) +
        (p t) ^ 2 * Real.exp (-c * t) *
          ∫ s in (0 : ℝ)..t, (b s / (p s) ^ 2) * Real.exp (c * s) := by
  have hp_rep : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → p t = Real.exp (-∫ u in s..t, g u) * p s :=
    fun hs ht ↦ by
      have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg.neg
        (fun u hu ↦ (hp u hu).congr_deriv (by simp only [Pi.neg_apply, smul_eq_mul, neg_mul]))
        hs ht
      simpa only [Pi.neg_apply, intervalIntegral.integral_neg, smul_eq_mul] using h
  have hp_pos : ∀ {s : ℝ}, 0 ≤ s → 0 < p s := fun hs ↦ by
    rw [hp_rep le_rfl hs]; exact mul_pos (Real.exp_pos _) hp0
  have hexp_two : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      Real.exp (-2 * ∫ u in s..t, g u) = (p t) ^ 2 / (p s) ^ 2 := fun {s t} hs ht ↦ by
    have hrat : Real.exp (-∫ u in s..t, g u) = p t / p s := by
      rw [hp_rep hs ht, mul_div_cancel_right₀ _ (hp_pos hs).ne']
    have hsq : Real.exp (-2 * ∫ u in s..t, g u) = (Real.exp (-∫ u in s..t, g u)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hsq, hrat, div_pow]
  intro t ht
  have ha0t : -∫ u in (0 : ℝ)..t, a u = (-2 * ∫ u in (0 : ℝ)..t, g u) + (-c * t) := by
    rw [integral_two_mul_add_const hg ha le_rfl ht]; ring
  have hterm1 : v₀ * Real.exp (-∫ s in (0 : ℝ)..t, a s) =
      (v₀ / (p 0) ^ 2) * (p t) ^ 2 * Real.exp (-c * t) := by
    rw [ha0t, Real.exp_add, hexp_two le_rfl ht]; ring
  have hterm2 : (∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u)) =
      (p t) ^ 2 * Real.exp (-c * t) *
        ∫ s in (0 : ℝ)..t, (b s / (p s) ^ 2) * Real.exp (c * s) := by
    have hcongr : (∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ u in s..t, a u)) =
        ∫ s in (0 : ℝ)..t,
          ((p t) ^ 2 * Real.exp (-c * t)) * ((b s / (p s) ^ 2) * Real.exp (c * s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hast : -∫ u in s..t, a u = (-2 * ∫ u in s..t, g u) + (-c * t) + c * s := by
        rw [integral_two_mul_add_const hg ha hs.1 ht]; ring
      rw [hast, Real.exp_add, Real.exp_add, hexp_two hs.1 ht]
      have hps_ne : (p s) ^ 2 ≠ 0 := pow_ne_zero 2 (hp_pos hs.1).ne'
      field_simp
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [scalarLinearForcedSol_apply, hterm1, hterm2]

/-- **Sharp factor-weighted $L^\infty$ bound** when `pLo ≤ p t ≤ pHi` (`0 < pLo`), `c > 0`, and
`0 ≤ b t`, `b t / (p t)^2 ≤ M` on `[0, ∞)`. -/
theorem le_of_factor_damping {a b p g : ℝ → ℝ} {v₀ c pLo pHi M : ℝ}
    (hg : ContinuousOn g (Set.Ici 0))
    (hp : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p (-g t * p t) (Set.Ici 0) t)
    (ha : ∀ t : ℝ, 0 ≤ t → a t = 2 * g t + c)
    (hc : 0 < c) (hpLo : 0 < pLo)
    (hp_bounds : ∀ t : ℝ, 0 ≤ t → pLo ≤ p t ∧ p t ≤ pHi)
    (hv0 : 0 ≤ v₀)
    (hbM : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t ∧ b t / (p t) ^ 2 ≤ M) :
    ∀ t : ℝ, 0 ≤ t → scalarLinearForcedSol a b v₀ t ≤
      (v₀ / (p 0) ^ 2) * pHi ^ 2 * Real.exp (-c * t) +
        (M / c) * pHi ^ 2 * (1 - Real.exp (-c * t)) := by
  have hp0 : 0 < p 0 := hpLo.trans_le (hp_bounds 0 le_rfl).1
  have hM0 : 0 ≤ M := by
    have hb0 := hbM 0 le_rfl; exact (div_nonneg hb0.1 (sq_nonneg _)).trans hb0.2
  intro t ht
  rw [scalarLinearForcedSol_eq_factor hg hp hp0 ha t ht]
  have hp_sq_le : (p t) ^ 2 ≤ pHi ^ 2 := sq_le_sq' (by linarith [hp_bounds t ht]) (hp_bounds t ht).2
  have hterm1 : (v₀ / (p 0) ^ 2) * (p t) ^ 2 * Real.exp (-c * t) ≤
      (v₀ / (p 0) ^ 2) * pHi ^ 2 * Real.exp (-c * t) := by
    have h1 : 0 ≤ (v₀ / (p 0) ^ 2) * Real.exp (-c * t) :=
      mul_nonneg (div_nonneg hv0 (sq_nonneg _)) (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_right hp_sq_le h1]
  have hint_rhs : IntervalIntegrable (fun s ↦ M * Real.exp (c * s)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hrhs_eq : (∫ s in (0 : ℝ)..t, M * Real.exp (c * s)) = (M / c) * (Real.exp (c * t) - 1) := by
    have hF : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun x : ℝ ↦ (M / c) * Real.exp (c * x)) (M * Real.exp (c * s)) s :=
      fun s _ ↦ (((by simpa using (hasDerivAt_id s).const_mul c :
        HasDerivAt (fun x : ℝ ↦ c * x) c s).exp).const_mul (M / c)).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_rhs, mul_zero, Real.exp_zero,
      mul_sub, mul_one]
  have hInt_nonneg : 0 ≤ (M / c) * (Real.exp (c * t) - 1) :=
    mul_nonneg (div_nonneg hM0 hc.le) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc.le ht)))
  have hInt_le : (∫ s in (0 : ℝ)..t, (b s / (p s) ^ 2) * Real.exp (c * s)) ≤
      (M / c) * (Real.exp (c * t) - 1) := by
    by_cases hint : IntervalIntegrable (fun s ↦ (b s / (p s) ^ 2) * Real.exp (c * s)) volume 0 t
    · rw [← hrhs_eq]
      exact intervalIntegral.integral_mono_on ht hint hint_rhs fun s hs ↦
        mul_le_mul_of_nonneg_right (hbM s hs.1).2 (Real.exp_pos _).le
    · rw [intervalIntegral.integral_undef hint]; exact hInt_nonneg
  have hterm2 : (p t) ^ 2 * Real.exp (-c * t) *
      (∫ s in (0 : ℝ)..t, (b s / (p s) ^ 2) * Real.exp (c * s)) ≤
      (M / c) * pHi ^ 2 * (1 - Real.exp (-c * t)) := by
    have hstep1 := mul_le_mul_of_nonneg_left hInt_le
      (mul_nonneg (sq_nonneg (p t)) (Real.exp_pos (-c * t)).le)
    have hstep2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp_sq_le (Real.exp_pos (-c * t)).le) hInt_nonneg
    have hcanc : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hsimp : pHi ^ 2 * Real.exp (-c * t) * ((M / c) * (Real.exp (c * t) - 1)) =
        (M / c) * pHi ^ 2 * (1 - Real.exp (-c * t)) := by
      linear_combination (M / c) * pHi ^ 2 * hcanc
    exact hstep1.trans (hstep2.trans hsimp.le)
  exact add_le_add hterm1 hterm2

end FactorDamping

/-! ### 6. Periodic Response and Exponential Attraction -/

section PeriodicResponse

/-- Explicit initial value at `t = 0` of the unique `T`-periodic solution on `[0, ∞)` of
`v' = -a v + b` under uniform positive damping. -/
noncomputable def periodicScalarLinearForcedInit (a b : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..T, b s * Real.exp (-∫ u in s..T, a u)) /
    (1 - Real.exp (-∫ s in (0 : ℝ)..T, a s))

/-- Function-level unfolding of `ODE.periodicScalarLinearForcedInit`. -/
theorem periodicScalarLinearForcedInit_def (a b : ℝ → ℝ) :
    periodicScalarLinearForcedInit a b = fun T ↦
      (∫ s in (0 : ℝ)..T, b s * Real.exp (-∫ u in s..T, a u)) /
        (1 - Real.exp (-∫ s in (0 : ℝ)..T, a s)) := rfl

/-- Pointwise evaluation of `ODE.periodicScalarLinearForcedInit`. -/
@[simp, grind =] theorem periodicScalarLinearForcedInit_apply (a b : ℝ → ℝ) (T : ℝ) :
    periodicScalarLinearForcedInit a b T =
      (∫ s in (0 : ℝ)..T, b s * Real.exp (-∫ u in s..T, a u)) /
        (1 - Real.exp (-∫ s in (0 : ℝ)..T, a s)) := rfl

/-- Explicit Duhamel representation of the `T`-periodic solution on `[0, ∞)` of `v' = -a v + b`. -/
noncomputable def periodicScalarLinearForcedSol (a b : ℝ → ℝ) (T t : ℝ) : ℝ :=
  scalarLinearForcedSol a b (periodicScalarLinearForcedInit a b T) t

/-- Function-level unfolding of `ODE.periodicScalarLinearForcedSol`. -/
theorem periodicScalarLinearForcedSol_def (a b : ℝ → ℝ) (T : ℝ) :
    periodicScalarLinearForcedSol a b T =
      scalarLinearForcedSol a b (periodicScalarLinearForcedInit a b T) := rfl

/-- Pointwise evaluation of `ODE.periodicScalarLinearForcedSol`. -/
@[simp, grind =] theorem periodicScalarLinearForcedSol_apply (a b : ℝ → ℝ) (T t : ℝ) :
    periodicScalarLinearForcedSol a b T t =
      scalarLinearForcedSol a b (periodicScalarLinearForcedInit a b T) t := rfl

/-- Initial value of `ODE.periodicScalarLinearForcedSol` at `t = 0`. -/
theorem periodicScalarLinearForcedSol_zero (a b : ℝ → ℝ) (T : ℝ) :
    periodicScalarLinearForcedSol a b T 0 = periodicScalarLinearForcedInit a b T :=
  scalarLinearForcedSol_zero a b (periodicScalarLinearForcedInit a b T)

/-- `ODE.periodicScalarLinearForcedSol a b T` solves `v' = -a v + b` on `[0, ∞)` whenever `a` and
`b` are continuous on `[0, ∞)`. -/
theorem isScalarLinearForcedSol_periodicScalarLinearForcedSol {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) (T : ℝ) :
    IsScalarLinearForcedSol a b (periodicScalarLinearForcedSol a b T) :=
  isScalarLinearForcedSol_scalarLinearForcedSol ha hb (periodicScalarLinearForcedInit a b T)

private lemma one_sub_exp_neg_integral_pos {a : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hT : 0 < T) (hζ : 0 < ζ) (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) :
    0 < 1 - Real.exp (-∫ s in (0 : ℝ)..T, a s) := by
  have hle := exp_neg_integral_le_exp_neg_mul_sub ha ha_lo le_rfl hT.le
  linarith [Real.exp_lt_one_iff.mpr (show -ζ * (T - 0) < 0 by nlinarith)]

private lemma periodicScalarLinearForcedSol_period {a b : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hT : 0 < T) (hζ : 0 < ζ) (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) :
    periodicScalarLinearForcedSol a b T T = periodicScalarLinearForcedInit a b T := by
  have hden := (one_sub_exp_neg_integral_pos ha hT hζ ha_lo).ne'
  rw [periodicScalarLinearForcedSol_apply, scalarLinearForcedSol_apply,
    periodicScalarLinearForcedInit_apply]
  field_simp; ring

private lemma isScalarLinearForcedSol_add_period {a b v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha_per : ∀ t : ℝ, 0 ≤ t → a (t + T) = a t)
    (hb_per : ∀ t : ℝ, 0 ≤ t → b (t + T) = b t) (hv : IsScalarLinearForcedSol a b v) :
    IsScalarLinearForcedSol a b (fun t ↦ v (t + T)) := fun t ht ↦ by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ x + T) (Set.Ici 0) (Set.Ici 0) := fun x hx ↦ add_nonneg hx hT
  have hshift := ((hasDerivAt_id t).add_const T).hasDerivWithinAt (s := Set.Ici 0)
  exact ((hv (t + T) (add_nonneg ht hT)).comp t hshift hmaps).congr_deriv (by
    rw [ha_per t ht, hb_per t ht, mul_one])

/-- **`T`-periodicity on `[0, ∞)`**: when `a` and `b` are continuous and `T`-periodic on `[0, ∞)`
(`T > 0`) with uniform positive damping `a t ≥ ζ > 0`, `ODE.periodicScalarLinearForcedSol a b T`
satisfies `v (t + T) = v t` for all `t ≥ 0`. -/
theorem periodicScalarLinearForcedSol_add_period {a b : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) (hT : 0 < T)
    (ha_per : ∀ t : ℝ, 0 ≤ t → a (t + T) = a t) (hb_per : ∀ t : ℝ, 0 ≤ t → b (t + T) = b t)
    (hζ : 0 < ζ) (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) :
    ∀ t : ℝ, 0 ≤ t →
      periodicScalarLinearForcedSol a b T (t + T) = periodicScalarLinearForcedSol a b T t := by
  have hw := isScalarLinearForcedSol_add_period hT.le ha_per hb_per
    (isScalarLinearForcedSol_periodicScalarLinearForcedSol ha hb T)
  intro t ht
  have hrep := eq_scalarLinearForcedSol ha hb hw t ht
  rwa [zero_add, periodicScalarLinearForcedSol_period ha hT hζ ha_lo,
    ← periodicScalarLinearForcedSol_apply] at hrep

/-- **Uniqueness under the two-point periodic boundary condition `w T = w 0`**: under uniform
positive damping `a t ≥ ζ > 0` and `T > 0`, any solution `w` of `v' = -a v + b` on `[0, ∞)`
satisfying `w T = w 0` has initial value `ODE.periodicScalarLinearForcedInit a b T` and coincides
with `ODE.periodicScalarLinearForcedSol a b T` on `[0, ∞)`. -/
theorem eqOn_periodicScalarLinearForcedSol {a b w : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hT : 0 < T) (hζ : 0 < ζ) (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t)
    (hw : IsScalarLinearForcedSol a b w) (hwT : w T = w 0) :
    w 0 = periodicScalarLinearForcedInit a b T ∧
      Set.EqOn w (periodicScalarLinearForcedSol a b T) (Set.Ici 0) := by
  have hden := (one_sub_exp_neg_integral_pos ha hT hζ ha_lo).ne'
  have hrepT := eq_scalarLinearForcedSol ha hb hw T hT.le
  rw [hwT, scalarLinearForcedSol_apply] at hrepT
  have hw0 : w 0 = periodicScalarLinearForcedInit a b T := by
    rw [periodicScalarLinearForcedInit_apply, eq_div_iff hden]; linarith
  refine ⟨hw0, fun t ht ↦ ?_⟩
  rw [eq_scalarLinearForcedSol ha hb hw t ht, hw0, ← periodicScalarLinearForcedSol_apply]

/-- **Uniqueness of the `T`-periodic solution on `[0, ∞)`**: under uniform positive damping
`a t ≥ ζ > 0` and `T > 0`, any `T`-periodic solution `w` of `v' = -a v + b` on `[0, ∞)` has
initial value `ODE.periodicScalarLinearForcedInit a b T` and coincides with
`ODE.periodicScalarLinearForcedSol a b T` on `[0, ∞)`. -/
theorem eqOn_periodicScalarLinearForcedSol_of_periodic {a b w : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hT : 0 < T) (hζ : 0 < ζ) (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t)
    (hw : IsScalarLinearForcedSol a b w) (hw_per : ∀ t : ℝ, 0 ≤ t → w (t + T) = w t) :
    w 0 = periodicScalarLinearForcedInit a b T ∧
      Set.EqOn w (periodicScalarLinearForcedSol a b T) (Set.Ici 0) :=
  eqOn_periodicScalarLinearForcedSol ha hb hT hζ ha_lo hw (by simpa using hw_per 0 le_rfl)

/-- **Exact homogeneous difference formula** between an arbitrary solution `v` of `v' = -a v + b`
on `[0, ∞)` and `ODE.periodicScalarLinearForcedSol a b T`. -/
theorem sub_periodicScalarLinearForcedSol_eq {a b v : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (T : ℝ) :
    ∀ t : ℝ, 0 ≤ t →
      v t - periodicScalarLinearForcedSol a b T t =
        (v 0 - periodicScalarLinearForcedInit a b T) * Real.exp (-∫ s in (0 : ℝ)..t, a s) := by
  intro t ht
  rw [eq_scalarLinearForcedSol ha hb hv t ht, periodicScalarLinearForcedSol_apply,
    scalarLinearForcedSol_apply, scalarLinearForcedSol_apply]; ring

/-- **Exponential contraction toward the periodic response**: if `a t ≥ ζ` on `[0, ∞)` (for any
`ζ : ℝ`, in particular `ζ > 0`), any solution `v` of `v' = -a v + b` on `[0, ∞)` satisfies
`|v t - periodicScalarLinearForcedSol a b T t| ≤ |v 0 - periodicScalarLinearForcedInit a b T| *
exp (-ζ * t)` for all `t ≥ 0`. -/
theorem abs_sub_periodicScalarLinearForcedSol_le {a b v : ℝ → ℝ} {ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) (T : ℝ) :
    ∀ t : ℝ, 0 ≤ t →
      |v t - periodicScalarLinearForcedSol a b T t| ≤
        |v 0 - periodicScalarLinearForcedInit a b T| * Real.exp (-ζ * t) := by
  intro t ht
  rw [sub_periodicScalarLinearForcedSol_eq ha hb hv T t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [sub_zero] using exp_neg_integral_le_exp_neg_mul_sub ha ha_lo le_rfl ht

/-- **Global exponential attraction to the periodic response**: under uniform positive damping
`a t ≥ ζ > 0` on `[0, ∞)`, for every solution `v` of `v' = -a v + b` on `[0, ∞)` we have
`v t - periodicScalarLinearForcedSol a b T t → 0` as `t → +∞`. -/
theorem tendsto_sub_periodicScalarLinearForcedSol {a b v : ℝ → ℝ} {ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hv : IsScalarLinearForcedSol a b v) (hζ : 0 < ζ)
    (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) (T : ℝ) :
    Tendsto (fun t ↦ v t - periodicScalarLinearForcedSol a b T t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmul : Tendsto (fun t : ℝ ↦ -(ζ * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hζ)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-ζ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hmul).congr fun t ↦ by simp only [Function.comp_apply, neg_mul]
  have hrhs := hexp.const_mul |v 0 - periodicScalarLinearForcedInit a b T|
  rw [mul_zero] at hrhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs] using abs_sub_periodicScalarLinearForcedSol_le ha hb hv ha_lo T t ht

/-- **Nonnegativity of the periodic initial value** when `a t ≥ ζ > 0` and `b s ≥ 0` on `[0, ∞)`
(`T > 0`). -/
theorem periodicScalarLinearForcedInit_nonneg {a b : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hT : 0 < T) (hζ : 0 < ζ)
    (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) (hb0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) :
    0 ≤ periodicScalarLinearForcedInit a b T := by
  rw [periodicScalarLinearForcedInit_apply]
  exact div_nonneg (intervalIntegral.integral_nonneg hT.le fun s hs ↦
    mul_nonneg (hb0 s hs.1) (Real.exp_pos _).le) (one_sub_exp_neg_integral_pos ha hT hζ ha_lo).le

/-- **Nonnegativity of the periodic response** on `[0, ∞)` when `a t ≥ ζ > 0` and `b s ≥ 0` on
`[0, ∞)` (`T > 0`). -/
theorem periodicScalarLinearForcedSol_nonneg {a b : ℝ → ℝ} {T ζ : ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) (hT : 0 < T) (hζ : 0 < ζ)
    (ha_lo : ∀ t : ℝ, 0 ≤ t → ζ ≤ a t) (hb0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ periodicScalarLinearForcedSol a b T t :=
  nonneg_of_isScalarLinearForcedSol ha hb (isScalarLinearForcedSol_periodicScalarLinearForcedSol
    ha hb T) (by rw [periodicScalarLinearForcedSol_zero]; exact
      periodicScalarLinearForcedInit_nonneg ha hT hζ ha_lo hb0) hb0

end PeriodicResponse

/-! ### 7. Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Nontrivial convergent witness** with time-varying damping `a t = 2 + exp (-t)` and forcing
`b t = 4 + exp (-t)`: for any `v₀ : ℝ`, `scalarLinearForcedSol a b v₀` solves `v' = -a v + b` on
`[0, ∞)` with `v 0 = v₀` and `v t → 2` as `t → +∞`. -/
theorem dampedLinear_tendsto_witness (v₀ : ℝ) :
    let a : ℝ → ℝ := fun t ↦ 2 + Real.exp (-t)
    let b : ℝ → ℝ := fun t ↦ 4 + Real.exp (-t)
    let v : ℝ → ℝ := scalarLinearForcedSol a b v₀
    v 0 = v₀ ∧ IsScalarLinearForcedSol a b v ∧ Tendsto v atTop (𝓝 2) := by
  intro a b v
  have ha_cont : ContinuousOn a (Set.Ici 0) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hb_cont : ContinuousOn b (Set.Ici 0) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hsol := isScalarLinearForcedSol_scalarLinearForcedSol ha_cont hb_cont v₀
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ha_lim : Tendsto a atTop (𝓝 2) := by simpa using tendsto_const_nhds.add hexp_lim
  have hb_lim : Tendsto b atTop (𝓝 4) := by simpa using tendsto_const_nhds.add hexp_lim
  have hlim : Tendsto v atTop (𝓝 2) := by
    have hdiv := tendsto_div_of_damping_lower_bound_of_tendsto ha_cont hb_cont hsol
      (by norm_num : (0 : ℝ) < 2) (fun t _ ↦ by dsimp [a]; linarith [Real.exp_pos (-t)])
      ha_lim (by norm_num : (0 : ℝ) < 2) hb_lim
    simpa [show (4 : ℝ) / 2 = 2 by norm_num] using hdiv
  exact ⟨scalarLinearForcedSol_zero a b v₀, hsol, hlim⟩

/-- **Sharpness counterexample against pointwise Grönwall residual bounds**: for `v' = -2 v + 2 f`
with `f t = sin t`, `v 0 = 0`, and `vInf = 0`, at `t₀ = π > 0` we have `f π = 0` yet
`|v π - 0| > 0 = |v 0 - 0| * exp (-2 π) + (2 / 2) * |f π - 0|`. -/
theorem exists_counterexample_pointwise_gronwall :
    ∃ (f v : ℝ → ℝ) (t₀ : ℝ), 0 < t₀ ∧ Continuous f ∧ v 0 = 0 ∧
      IsScalarLinearForcedSol (fun _ ↦ 2) (fun t ↦ 2 * f t) v ∧ f t₀ = 0 ∧
      |v 0 - 0| * Real.exp (-2 * t₀) + (2 / 2 : ℝ) * |f t₀ - 0| < |v t₀ - 0| := by
  let f : ℝ → ℝ := Real.sin
  let v : ℝ → ℝ := fun t ↦ (2 / 5 : ℝ) * (2 * Real.sin t - Real.cos t + Real.exp (-2 * t))
  refine ⟨f, v, Real.pi, Real.pi_pos, Real.continuous_sin, by simp [v], ?_, Real.sin_pi, ?_⟩
  · refine isScalarLinearForcedSol_of_hasDerivAt fun t _ ↦ ?_
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * t) * (-2)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-2)).exp
    have hv_d : HasDerivAt v
        ((2 / 5 : ℝ) * (2 * Real.cos t - (-Real.sin t) + Real.exp (-2 * t) * (-2))) t :=
      (((Real.hasDerivAt_sin t).const_mul 2).sub (Real.hasDerivAt_cos t)).add hexp
        |>.const_mul (2 / 5 : ℝ)
    refine hv_d.congr_deriv ?_; dsimp [v, f]; ring
  · have hv0 : v 0 = 0 := by simp [v]
    have hfpi : f Real.pi = 0 := Real.sin_pi
    have hv_pi : v Real.pi = (2 / 5 : ℝ) * (1 + Real.exp (-2 * Real.pi)) := by simp [v]
    have hv_pi_pos : 0 < v Real.pi := by rw [hv_pi]; linarith [Real.exp_pos (-2 * Real.pi)]
    rw [hv0, hfpi, sub_zero, abs_zero, zero_mul, mul_zero, add_zero, sub_zero,
      abs_of_pos hv_pi_pos]
    exact hv_pi_pos

end Witnesses

end ODE
