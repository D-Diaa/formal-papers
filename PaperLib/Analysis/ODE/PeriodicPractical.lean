/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Periodic Averaging: Finite-Horizon Closeness and Practical Stability

This module develops non-smooth periodic averaging theory for time-periodic ordinary differential
equations $\dot{x} = \gamma f(t, x)$ on real normed and Banach spaces under standard Lean axioms,
following Khalil (*Nonlinear Systems*, 3rd ed., §10.4) and Sanders, Verhulst, and Murdock
(*Averaging Methods in Nonlinear Dynamical Systems*, 2nd ed., Chapters 2 and 4):

1. **Averaged vector field**: `ODE.averagedField`, linearity, period-shift invariance, norm and
   spatial Lipschitz transfer, zero-mean period integrals, and uniform $2 M T$ primitive bounds.
2. **Frozen-anchor oscillatory integral estimate**: freezing the slow averaged trajectory $x_a$ at
   each period anchor $k T$ bounds $\|\int_0^t (f(\tau, x_a(\tau)) - f_a(x_a(\tau)))\,d\tau\|$ by
   $2 M T + 2 \gamma L M T t$ without requiring spatial differentiability $\partial f / \partial x$.
3. **Finite-horizon closeness and tube bootstrap**: integral Grönwall trajectory error bounds,
   closeness below `ODE.averagingThreshold`, and automatic tube trapping on $[0, \bar{t} / \gamma]$.
4. **Semi-global and global practical stability**: iterative window contraction under averaged
   $\mathcal{KL}$ stability on bounded target sets $A$, strengthening to global practical
   stability under uniform outside-set decay, together with concrete witnesses and counterexamples.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ## 1. Averaged Vector Field and Zero-Mean Oscillatory Primitive -/

section AveragedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **time-averaged vector field** `averagedField T f x = T⁻¹ • ∫ t in 0..T, f t x`. -/
noncomputable def averagedField (T : ℝ) (f : ℝ → E → E) (x : E) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, f t x

/-- Unapplied defining equality for `ODE.averagedField`. -/
theorem averagedField_def (T : ℝ) (f : ℝ → E → E) :
    averagedField T f = fun x ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t x := by rfl

@[simp, grind =]
theorem averagedField_apply (T : ℝ) (f : ℝ → E → E) (x : E) :
    averagedField T f x = T⁻¹ • ∫ t in (0 : ℝ)..T, f t x := by rfl

/-- At zero period `T = 0`, `ODE.averagedField 0 f` evaluates to `0`. -/
theorem averagedField_zero_period (f : ℝ → E → E) (x : E) :
    averagedField 0 f x = 0 := by simp

/-- Averaging a constant vector field over a nonzero period returns that constant vector. -/
theorem averagedField_const [CompleteSpace E] {T : ℝ} (hT : T ≠ 0) (c : E) (x : E) :
    averagedField T (fun _ _ ↦ c) x = c := by
  simp [averagedField_apply, smul_smul, inv_mul_cancel₀ hT]

/-- Pointwise additivity of `ODE.averagedField` for interval-integrable vector fields. -/
theorem averagedField_add {T : ℝ} {f g : ℝ → E → E} {x : E}
    (hf : IntervalIntegrable (fun t ↦ f t x) volume 0 T)
    (hg : IntervalIntegrable (fun t ↦ g t x) volume 0 T) :
    averagedField T (fun t y ↦ f t y + g t y) x =
      averagedField T f x + averagedField T g x := by
  simp only [averagedField_apply, intervalIntegral.integral_add hf hg, smul_add]

/-- Pointwise subtractivity of `ODE.averagedField` for interval-integrable vector fields. -/
theorem averagedField_sub {T : ℝ} {f g : ℝ → E → E} {x : E}
    (hf : IntervalIntegrable (fun t ↦ f t x) volume 0 T)
    (hg : IntervalIntegrable (fun t ↦ g t x) volume 0 T) :
    averagedField T (fun t y ↦ f t y - g t y) x =
      averagedField T f x - averagedField T g x := by
  simp only [averagedField_apply, intervalIntegral.integral_sub hf hg, smul_sub]

/-- Real scalar homogeneity of `ODE.averagedField`. -/
theorem averagedField_smul (T c : ℝ) (f : ℝ → E → E) (x : E) :
    averagedField T (fun t y ↦ c • f t y) x = c • averagedField T f x := by
  rw [averagedField_apply, averagedField_apply, intervalIntegral.integral_smul, smul_comm]

/-- Phase-shift invariance of `ODE.averagedField` for `T`-periodic fields. -/
theorem averagedField_shift_periodic {T : ℝ} {f : ℝ → E → E} {x : E}
    (hper : Periodic (fun t ↦ f t x) T) (s : ℝ) :
    averagedField T (fun t y ↦ f (t + s) y) x = averagedField T f x := by
  simp only [averagedField_apply]; congr 1
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ f t x), zero_add, add_comm T s,
    hper.intervalIntegral_add_eq s 0, zero_add]

/-- Pointwise norm bound transfer from `f` on `[0, T]` to `ODE.averagedField T f`. -/
theorem norm_averagedField_le {T M : ℝ} {f : ℝ → E → E} {x : E}
    (hT : 0 < T) (hM : ∀ t ∈ Icc 0 T, ‖f t x‖ ≤ M) :
    ‖averagedField T f x‖ ≤ M := by
  rw [averagedField_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hint : ‖∫ t in (0 : ℝ)..T, f t x‖ ≤ M * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hT.le] at ht; exact hM t ⟨ht.1.le, ht.2⟩
  rw [sub_zero, abs_of_pos hT] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)).trans_eq (by field_simp [hT.ne'])

/-- Set-wise norm bound transfer on `D : Set E` for `ODE.averagedField`. -/
theorem norm_averagedField_le_on {T M : ℝ} {f : ℝ → E → E} {D : Set E}
    (hT : 0 < T) (hM : ∀ t ∈ Icc 0 T, ∀ x ∈ D, ‖f t x‖ ≤ M) {x : E} (hx : x ∈ D) :
    ‖averagedField T f x‖ ≤ M :=
  norm_averagedField_le hT fun t ht ↦ hM t ht x hx

/-- Spatial Lipschitz constant transfer on `D : Set E` to `ODE.averagedField T f`. -/
theorem norm_averagedField_sub_le {T L : ℝ} {f : ℝ → E → E} {D : Set E}
    (hT : 0 < T) (hf_int : ∀ x ∈ D, IntervalIntegrable (fun t ↦ f t x) volume 0 T)
    (hL : ∀ t ∈ Icc 0 T, ∀ x ∈ D, ∀ y ∈ D, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖averagedField T f x - averagedField T f y‖ ≤ L * ‖x - y‖ := by
  rw [averagedField_apply, averagedField_apply, ← smul_sub,
    ← intervalIntegral.integral_sub (hf_int x hx) (hf_int y hy),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hint : ‖∫ t in (0 : ℝ)..T, (f t x - f t y)‖ ≤ L * ‖x - y‖ * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hT.le] at ht; exact hL t ⟨ht.1.le, ht.2⟩ x hx y hy
  rw [sub_zero, abs_of_pos hT] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)).trans_eq (by field_simp [hT.ne'])

/-- Over `[0, T]`, the oscillatory deviation `f t x - averagedField T f x` has zero integral. -/
theorem integral_sub_averagedField_eq_zero [CompleteSpace E] {T : ℝ} {f : ℝ → E → E} {x : E}
    (hT : 0 < T) (hf_int : IntervalIntegrable (fun t ↦ f t x) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (f t x - averagedField T f x) = 0 := by
  rw [intervalIntegral.integral_sub hf_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, averagedField_apply, smul_smul,
    mul_inv_cancel₀ hT.ne', one_smul, sub_self]

/-- Over every period window `[a, a + T]`, `f t x - averagedField T f x` has zero integral. -/
theorem integral_add_period_sub_averagedField_eq_zero [CompleteSpace E] {T : ℝ}
    {f : ℝ → E → E} {x : E} (hT : 0 < T) (hper : Periodic (fun t ↦ f t x) T)
    (hf_int : IntervalIntegrable (fun t ↦ f t x) volume 0 T) (a : ℝ) :
    ∫ t in a..(a + T), (f t x - averagedField T f x) = 0 := by
  have hg_per : Periodic (fun t ↦ f t x - averagedField T f x) T := fun t ↦ by simp [hper t]
  rw [hg_per.intervalIntegral_add_eq a 0, zero_add]
  exact integral_sub_averagedField_eq_zero hT hf_int

private lemma integral_zero_nat_mul_eq_sum {g : ℝ → E} {T : ℝ} (N : ℕ)
    (hg : ∀ k < N, IntervalIntegrable g volume ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :
    (∀ b ≤ N, IntervalIntegrable g volume 0 ((b : ℝ) * T)) ∧
      ∫ τ in (0 : ℝ)..((N : ℝ) * T), g τ =
        ∑ k ∈ Finset.range N, ∫ τ in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), g τ := by
  induction N with
  | zero => exact ⟨fun b hb ↦ by obtain rfl := Nat.eq_zero_of_le_zero hb; simp, by simp⟩
  | succ n ih =>
    obtain ⟨h_int_n, h_sum_n⟩ := ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)
    have h_step := hg n (Nat.lt_succ_self n)
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · rcases Nat.of_le_succ hb with hbn | rfl
      · exact h_int_n b hbn
      · exact (h_int_n n le_rfl).trans h_step
    · rw [Finset.sum_range_succ, ← h_sum_n,
        intervalIntegral.integral_add_adjacent_intervals (h_int_n n le_rfl) h_step]

omit [NormedSpace ℝ E] in
private lemma norm_periodic_le_of_Icc {T M : ℝ} {g : ℝ → E}
    (hT : 0 < T) (hper : Periodic g T) (hM : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M) (τ : ℝ) :
    ‖g τ‖ ≤ M := by
  have hr := Int.fract_div_mul_self_mem_Ico T τ hT
  have heq : g τ = g (Int.fract (τ / T) * T) := by
    conv_lhs => rw [(Int.fract_div_mul_self_add_zsmul_eq T τ hT.ne').symm]
    exact hper.zsmul ⌊τ / T⌋ _
  rw [heq]; exact hM _ ⟨hr.1, hr.2.le⟩

private lemma floor_mul_window_bounds {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 < Δ) :
    ((⌊t / Δ⌋₊ : ℝ) * Δ ≤ t) ∧ (t - (⌊t / Δ⌋₊ : ℝ) * Δ ≤ Δ) := by
  have hn_le : (⌊t / Δ⌋₊ : ℝ) * Δ ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hΔ.le)) hΔ.le).trans_eq
      (div_mul_cancel₀ t hΔ.ne')
  have hmul : t < ((⌊t / Δ⌋₊ : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
  exact ⟨hn_le, by linarith⟩

/-- **Uniform oscillatory primitive bound**: for a `T`-periodic field bounded by `M` on `[0, T]`,
`‖∫ τ in 0..t, (f τ x - averagedField T f x)‖ ≤ 2 * M * T` uniformly for `t ≥ 0`. -/
theorem norm_integral_sub_averagedField_le [CompleteSpace E] {T M : ℝ} {f : ℝ → E → E} {x : E}
    (hT : 0 < T) (hper : Periodic (fun t ↦ f t x) T)
    (hf_int : IntervalIntegrable (fun t ↦ f t x) volume 0 T)
    (hM : ∀ t ∈ Icc 0 T, ‖f t x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ τ in (0 : ℝ)..t, (f τ x - averagedField T f x)‖ ≤ 2 * M * T := by
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0 x)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  let g : ℝ → E := fun τ ↦ f τ x - averagedField T f x
  have hg_per : Periodic g T := fun τ ↦ by simp [g, hper τ]
  have hg_int : ∀ a b, IntervalIntegrable g volume a b :=
    hg_per.intervalIntegrable₀ hT.ne' (hf_int.sub intervalIntegrable_const)
  let N : ℕ := ⌊t / T⌋₊
  obtain ⟨hNT_le, ht_sub⟩ := floor_mul_window_bounds ht hT
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_int 0 ((N : ℝ) * T)) (hg_int ((N : ℝ) * T) t)]
  have hfull : ∫ τ in (0 : ℝ)..((N : ℝ) * T), g τ = 0 := by
    rw [(integral_zero_nat_mul_eq_sum N fun k _ ↦ hg_int _ _).2]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T by push_cast; ring]
    exact integral_add_period_sub_averagedField_eq_zero hT hper hf_int ((k : ℝ) * T)
  rw [hfull, zero_add]
  have htail := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ) * T) (b := t)
    (C := 2 * M) (f := g) fun τ _ ↦ (norm_sub_le _ _).trans <| by
      linarith [norm_periodic_le_of_Icc hT hper hM τ, norm_averagedField_le hT hM]
  rw [abs_of_nonneg (sub_nonneg.mpr hNT_le)] at htail
  exact htail.trans (mul_le_mul_of_nonneg_left ht_sub (by positivity))

end AveragedField

/-! ## 2. Time Shifting, Scaling, and Non-Smooth Frozen-Anchor Integral Estimate -/

section FrozenAnchor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifting a global solution of `x' = f t x` on `[0, ∞)` forward by `t₀ ≥ 0` yields a global
solution of `y' = f (t + t₀) y` starting at `x t₀`. -/
theorem IsGlobalODESolutionIci.shift {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalODESolutionIci f x₀ x) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsGlobalODESolutionIci (fun s y ↦ f (s + t₀) y) (x t₀) (fun s ↦ x (s + t₀)) := by
  rw [isGlobalODESolutionIci_iff]
  have hmaps : MapsTo (fun τ : ℝ ↦ τ + t₀) (Ici 0) (Ici 0) := fun _ hτ ↦ add_nonneg hτ ht₀
  refine ⟨hx.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps,
    by simp, fun s (hs : 0 ≤ s) ↦ ?_⟩
  have hadd : HasDerivWithinAt (fun τ : ℝ ↦ τ + t₀) 1 (Ici 0) s := by
    simpa using (hasDerivAt_id s |>.add_const t₀).hasDerivWithinAt
  simpa [Function.comp_def] using (hx.hasDerivWithinAt (add_nonneg hs ht₀)).scomp s hadd hmaps

/-- Scaling time by `γ ≥ 0` sends a global solution `X` of `X' = v X` to a global solution
`t ↦ X (γ * t)` of `x' = γ • v x`. -/
theorem IsGlobalODESolutionIci.scale_time {v : E → E} {x₀ : E} {X : ℝ → E}
    (hX : IsGlobalODESolutionIci (fun _ ↦ v) x₀ X) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsGlobalODESolutionIci (fun _ y ↦ γ • v y) x₀ (fun t ↦ X (γ * t)) := by
  rw [isGlobalODESolutionIci_iff]
  have hmaps : MapsTo (fun τ : ℝ ↦ γ * τ) (Ici 0) (Ici 0) := fun _ hτ ↦ mul_nonneg hγ hτ
  refine ⟨hX.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps,
    by simp [hX.apply_zero], fun t (ht : 0 ≤ t) ↦ ?_⟩
  have hmul : HasDerivWithinAt (fun τ : ℝ ↦ γ * τ) γ (Ici 0) t := by
    simpa using ((hasDerivAt_id t).const_mul γ).hasDerivWithinAt
  simpa [Function.comp_def] using
    (hX.hasDerivWithinAt (mul_nonneg hγ ht)).scomp t hmul hmaps

omit [NormedSpace ℝ E] in
private lemma continuousOn_comp_field_Icc {f : ℝ → E → E} {D : Set E} {L a b : ℝ}
    (hL : 0 ≤ L) (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖)
    {u : ℝ → E} (hu_cont : ContinuousOn u (Icc a b)) (huD : ∀ τ ∈ Icc a b, u τ ∈ D) :
    ContinuousOn (fun τ ↦ f τ (u τ)) (Icc a b) := by
  have hlip : ∀ s ∈ Icc a b, LipschitzOnWith L.toNNReal (f s) D := fun s _ ↦
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]; exact hf_lip s y₁ hy₁ y₂ hy₂
  exact (continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry f) L.toNNReal hlip
    fun y hy ↦ (hf_cont y hy).continuousOn).comp (continuousOn_id.prodMk hu_cont)
    fun τ hτ ↦ ⟨hτ, huD τ hτ⟩

private lemma norm_integral_sub_averagedField_of_lip_curve [CompleteSpace E]
    {T γ M L t : ℝ} {f : ℝ → E → E} {D : Set E} {x_a : ℝ → E}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hxa_cont : ContinuousOn x_a (Icc 0 t))
    (hxa_lip : ∀ τ₁ ∈ Icc 0 t, ∀ τ₂ ∈ Icc τ₁ t, ‖x_a τ₂ - x_a τ₁‖ ≤ γ * M * (τ₂ - τ₁))
    (hxaD : ∀ τ ∈ Icc 0 t, x_a τ ∈ D)
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ‖∫ τ in (0 : ℝ)..t, (f τ (x_a τ) - averagedField T f (x_a τ))‖ ≤
      2 * M * T + 2 * γ * L * M * T * t := by
  have hf_int_D : ∀ y ∈ D, IntervalIntegrable (fun s ↦ f s y) volume 0 T :=
    fun y hy ↦ (hf_cont y hy).intervalIntegrable 0 T
  have havg_lip : ∀ y₁ ∈ D, ∀ y₂ ∈ D,
      ‖averagedField T f y₁ - averagedField T f y₂‖ ≤ L * ‖y₁ - y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ ↦ norm_averagedField_sub_le hT hf_int_D
      (fun s _ u hu v hv ↦ hf_lip s u hu v hv) hy₁ hy₂
  have havg_cont : ContinuousOn (fun τ ↦ averagedField T f (x_a τ)) (Icc 0 t) :=
    ((LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
      exact havg_lip y₁ hy₁ y₂ hy₂) :
      LipschitzOnWith L.toNNReal (averagedField T f) D).continuousOn.comp hxa_cont hxaD
  let g : ℝ → E := fun τ ↦ f τ (x_a τ) - averagedField T f (x_a τ)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuousOn_comp_field_Icc hL hf_cont hf_lip hxa_cont hxaD).sub havg_cont
  have hg_int : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, IntervalIntegrable g volume a b :=
    fun a ha b hb ↦ (hg_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  let N : ℕ := ⌊t / T⌋₊
  obtain ⟨hNT_le, ht_sub⟩ := floor_mul_window_bounds ht hT
  have hNT_mem : (N : ℝ) * T ∈ Icc 0 t := ⟨by positivity, hNT_le⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_int 0 ⟨le_rfl, ht⟩ _ hNT_mem) (hg_int _ hNT_mem t ⟨ht, le_rfl⟩)]
  have htail : ‖∫ τ in ((N : ℝ) * T)..t, g τ‖ ≤ 2 * M * T := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ) * T) (b := t)
      (C := 2 * M) (f := g) fun τ hτ ↦ by
        rw [uIoc_of_le hNT_le] at hτ
        have hτD := hxaD τ ⟨(by positivity : (0 : ℝ) ≤ (N : ℝ) * T).trans hτ.1.le, hτ.2⟩
        linarith [norm_sub_le (f τ (x_a τ)) (averagedField T f (x_a τ)), hf_bdd τ _ hτD,
          norm_averagedField_le hT fun s _ ↦ hf_bdd s _ hτD]
    rw [abs_of_nonneg (sub_nonneg.mpr hNT_le)] at hb
    exact hb.trans (by nlinarith)
  have hfull : ‖∫ τ in (0 : ℝ)..((N : ℝ) * T), g τ‖ ≤ 2 * γ * L * M * T * t := by
    have hsum_eq := (integral_zero_nat_mul_eq_sum (g := g) N fun k hk ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) * T ≤ (N : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hT.le
      have hk0 : (k : ℝ) * T ≤ (N : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hT.le
      exact hg_int _ ⟨by positivity, hk0.trans hNT_le⟩ _ ⟨by positivity, hk1.trans hNT_le⟩).2
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2 * γ * L * M * T * T) fun k hk ↦ ?_).trans ?_)
    · rw [Finset.mem_range] at hk
      set a := (k : ℝ) * T
      have haT_le : a + T ≤ (N : ℝ) * T := by
        have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
        nlinarith
      rw [show ((k + 1 : ℕ) : ℝ) * T = a + T by push_cast [a]; ring]
      have ha_mem : a ∈ Icc 0 t := ⟨by positivity, (le_add_of_nonneg_right hT.le).trans
        (haT_le.trans hNT_le)⟩
      have haT_mem : a + T ∈ Icc 0 t := ⟨by positivity, haT_le.trans hNT_le⟩
      have hyk := hxaD a ha_mem
      let g₀ : ℝ → E := fun τ ↦ f τ (x_a a) - averagedField T f (x_a a)
      have hg₀_int : IntervalIntegrable g₀ volume a (a + T) :=
        ((hf_cont _ hyk).intervalIntegrable a (a + T)).sub intervalIntegrable_const
      have h0 := integral_add_period_sub_averagedField_eq_zero hT (hf_per _ hyk) (hf_int_D _ hyk) a
      rw [← sub_zero (∫ τ in a..(a + T), g τ), ← h0,
        ← intervalIntegral.integral_sub (hg_int a ha_mem (a + T) haT_mem) hg₀_int]
      have hpiece := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + T)
        (C := 2 * γ * L * M * T) (f := fun τ ↦ g τ - g₀ τ) fun τ hτ ↦ by
          rw [uIoc_of_le (le_add_of_nonneg_right hT.le)] at hτ
          have hτ_mem : τ ∈ Icc 0 t :=
            ⟨(by positivity : (0 : ℝ) ≤ a).trans hτ.1.le, hτ.2.trans (haT_le.trans hNT_le)⟩
          have hτD := hxaD τ hτ_mem
          have hinc : ‖x_a τ - x_a a‖ ≤ γ * M * T :=
            (hxa_lip a ha_mem τ ⟨hτ.1.le, hτ_mem.2⟩).trans
              (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (mul_nonneg hγ hM))
          have heq : g τ - g₀ τ = (f τ (x_a τ) - f τ (x_a a)) -
              (averagedField T f (x_a τ) - averagedField T f (x_a a)) := by
            simp only [g, g₀]; abel
          rw [heq]
          calc ‖(f τ (x_a τ) - f τ (x_a a)) -
                (averagedField T f (x_a τ) - averagedField T f (x_a a))‖
            _ ≤ ‖f τ (x_a τ) - f τ (x_a a)‖ +
                ‖averagedField T f (x_a τ) - averagedField T f (x_a a)‖ := norm_sub_le _ _
            _ ≤ L * ‖x_a τ - x_a a‖ + L * ‖x_a τ - x_a a‖ :=
                add_le_add (hf_lip τ _ hτD _ hyk) (havg_lip _ hτD _ hyk)
            _ = 2 * L * ‖x_a τ - x_a a‖ := by ring
            _ ≤ 2 * L * (γ * M * T) := mul_le_mul_of_nonneg_left hinc (by positivity)
            _ = 2 * γ * L * M * T := by ring
      rwa [add_sub_cancel_left, abs_of_pos hT] at hpiece
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (N : ℝ) * (2 * γ * L * M * T * T) = 2 * γ * L * M * T * ((N : ℝ) * T) := by ring
        _ ≤ 2 * γ * L * M * T * t := mul_le_mul_of_nonneg_left hNT_le (by positivity)
  linarith [norm_add_le (∫ τ in (0 : ℝ)..((N : ℝ) * T), g τ) (∫ τ in ((N : ℝ) * T)..t, g τ)]

/-- **Non-smooth frozen-anchor oscillatory integral estimate**: if `x_a` solves the slow averaged
ODE `x_a' = γ • f_a x_a` (where `f_a` agrees with `ODE.averagedField T f` on `D`) and remains in
`D` on `[0, t]`, then without any differentiability of `f` in `x`, freezing `x_a` at `k * T` on
each full period `[k * T, (k + 1) * T]` yields
`‖∫ τ in 0..t, (f τ (x_a τ) - averagedField T f (x_a τ))‖ ≤ 2 * M * T + 2 * γ * L * M * T * t`. -/
theorem norm_integral_sub_averagedField_along_le [CompleteSpace E]
    {T γ M L t : ℝ} {f : ℝ → E → E} {f_a : E → E} {D : Set E} {x_a0 : E} {x_a : ℝ → E}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hxa : IsGlobalODESolutionIci (fun _ y ↦ γ • f_a y) x_a0 x_a)
    (hfa_eq : ∀ y ∈ D, f_a y = averagedField T f y)
    (hxaD : ∀ τ ∈ Icc 0 t, x_a τ ∈ D)
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ‖∫ τ in (0 : ℝ)..t, (f τ (x_a τ) - averagedField T f (x_a τ))‖ ≤
      2 * M * T + 2 * γ * L * M * T * t := by
  refine norm_integral_sub_averagedField_of_lip_curve hT hγ hM hL ht (hxa.continuousOn_Icc t)
    (fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_) hxaD hf_per hf_cont hf_bdd hf_lip
  have hsub : Icc τ₁ τ₂ ⊆ Icc 0 t := fun s hs ↦ ⟨hτ₁.1.trans hs.1, hs.2.trans hτ₂.2⟩
  simpa using norm_image_sub_le_of_norm_deriv_right_le_segment
    ((hxa.continuousOn_Icc t).mono hsub)
    (fun s hs ↦ hxa.hasDerivWithinAt_Ici (hτ₁.1.trans hs.1))
    (C := γ * M) (fun s hs ↦ by
      have hsD := hxaD s ⟨hτ₁.1.trans hs.1, hs.2.le.trans hτ₂.2⟩
      rw [hfa_eq _ hsD, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left (norm_averagedField_le hT fun u _ ↦ hf_bdd u _ hsD) hγ)
    τ₂ ⟨hτ₂.1, le_rfl⟩

end FrozenAnchor

/-! ## 3. Finite-Horizon Periodic Averaging Closeness and Tube Bootstrap -/

section FiniteHorizonCloseness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eq_add_smul_integral_Icc [CompleteSpace E] {g : ℝ → E → E} {γ t : ℝ}
    {x₀ : E} {x : ℝ → E} (hx : IsGlobalODESolutionIci (fun s y ↦ γ • g s y) x₀ x)
    (hgx : ContinuousOn (fun s ↦ g s (x s)) (Icc 0 t)) {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    x τ = x₀ + γ • ∫ s in (0 : ℝ)..τ, g s (x s) := by
  have hsub : uIcc 0 τ ⊆ Icc 0 t := by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2
  have hftc : ∫ s in (0 : ℝ)..τ, γ • g s (x s) = x τ - x 0 :=
    integral_eq_sub_of_hasDeriv_right
      (by rw [uIcc_of_le hτ.1]; exact hx.continuousOn_Icc τ)
      (fun s hs ↦ by rw [min_eq_left hτ.1] at hs; exact (hx.hasDerivAt hs.1).hasDerivWithinAt)
      ((hgx.mono hsub).const_smul γ).intervalIntegrable
  rw [intervalIntegral.integral_smul] at hftc
  rw [hftc, hx.apply_zero, add_sub_cancel]

/-- **Quantitative finite-horizon averaging error bound**: whenever the exact trajectory `x` and
averaged trajectory `x_a` remain inside `D` on `[0, t]`, their pointwise deviation satisfies
`‖x τ - x_a τ‖ ≤ (‖x₀ - x_a0‖ + 2 * γ * M * T * (1 + γ * L * t)) * exp (γ * L * τ)` for all
`τ ∈ [0, t]`. -/
theorem norm_sub_averaged_trajectory_le [CompleteSpace E]
    {T γ M L t : ℝ} {f : ℝ → E → E} {f_a : E → E} {D : Set E}
    {x₀ x_a0 : E} {x x_a : ℝ → E}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hfa_eq : ∀ y ∈ D, f_a y = averagedField T f y)
    (hx : IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x)
    (hxa : IsGlobalODESolutionIci (fun _ y ↦ γ • f_a y) x_a0 x_a)
    (hxD : ∀ τ ∈ Icc 0 t, x τ ∈ D) (hxaD : ∀ τ ∈ Icc 0 t, x_a τ ∈ D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    ‖x τ - x_a τ‖ ≤
      (‖x₀ - x_a0‖ + 2 * γ * M * T * (1 + γ * L * t)) * Real.exp (γ * L * τ) := by
  have hfx_cont := continuousOn_comp_field_Icc hL hf_cont hf_lip (hx.continuousOn_Icc t) hxD
  have hfxa_cont := continuousOn_comp_field_Icc hL hf_cont hf_lip (hxa.continuousOn_Icc t) hxaD
  have havg_cont : ContinuousOn (fun s ↦ f_a (x_a s)) (Icc 0 t) := by
    have hL_on : LipschitzOnWith L.toNNReal (averagedField T f) D :=
      LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
        exact norm_averagedField_sub_le hT (fun y hy ↦ (hf_cont y hy).intervalIntegrable 0 T)
          (fun s _ u hu v hv ↦ hf_lip s u hu v hv) hy₁ hy₂
    exact (hL_on.continuousOn.comp (hxa.continuousOn_Icc t) hxaD).congr
      fun s hs ↦ hfa_eq _ (hxaD s hs)
  let φ : ℝ → ℝ := fun s ↦ ‖x s - x_a s‖
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    continuous_norm.comp_continuousOn ((hx.continuousOn_Icc t).sub (hxa.continuousOn_Icc t))
  set c := ‖x₀ - x_a0‖ + 2 * γ * M * T * (1 + γ * L * t)
  have hgron : ∀ s ∈ Icc 0 t, φ s ≤ c + (γ * L) * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    have hsub_Icc : uIcc 0 s ⊆ Icc 0 t := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have h1 := (hfx_cont.mono hsub_Icc).intervalIntegrable (μ := volume)
    have h2 := (hfxa_cont.mono hsub_Icc).intervalIntegrable (μ := volume)
    have h3 : IntervalIntegrable (fun u ↦ averagedField T f (x_a u)) volume 0 s :=
      ((havg_cont.congr fun u hu ↦ (hfa_eq _ (hxaD u hu)).symm).mono hsub_Icc).intervalIntegrable
    have hfa_int_eq : ∫ u in (0 : ℝ)..s, f_a (x_a u) =
        ∫ u in (0 : ℝ)..s, averagedField T f (x_a u) :=
      intervalIntegral.integral_congr fun u hu ↦ hfa_eq _ (hxaD u (hsub_Icc hu))
    have hdiff : x s - x_a s = (x₀ - x_a0) +
        γ • (∫ u in (0 : ℝ)..s, (f u (x u) - f u (x_a u))) +
        γ • (∫ u in (0 : ℝ)..s, (f u (x_a u) - averagedField T f (x_a u))) := by
      rw [eq_add_smul_integral_Icc hx hfx_cont hs, eq_add_smul_integral_Icc hxa havg_cont hs,
        hfa_int_eq, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_sub h2 h3, smul_sub, smul_sub]
      abel
    have hosc : ‖∫ u in (0 : ℝ)..s, (f u (x_a u) - averagedField T f (x_a u))‖ ≤
        2 * M * T * (1 + γ * L * t) := by
      have h1' := norm_integral_sub_averagedField_along_le hT hγ hM hL hs.1 hxa hfa_eq
        (fun u hu ↦ hxaD u ⟨hu.1, hu.2.trans hs.2⟩) hf_per hf_cont hf_bdd hf_lip
      have h2' : 2 * γ * L * M * T * s ≤ 2 * γ * L * M * T * t :=
        mul_le_mul_of_nonneg_left hs.2 (by positivity)
      have hring : 2 * M * T * (1 + γ * L * t) = 2 * M * T + 2 * γ * L * M * T * t := by ring
      linarith
    have hlip_int : ‖∫ u in (0 : ℝ)..s, (f u (x u) - f u (x_a u))‖ ≤
        L * ∫ u in (0 : ℝ)..s, φ u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1
        (Filter.Eventually.of_forall fun u hu ↦ ?_)
        ((hφ_cont.mono hsub_Icc).const_mul L).intervalIntegrable
      have hu_mem : u ∈ Icc 0 t := ⟨hu.1.le, hu.2.trans hs.2⟩
      exact hf_lip u _ (hxD u hu_mem) _ (hxaD u hu_mem)
    change ‖x s - x_a s‖ ≤ _
    rw [hdiff]
    calc ‖(x₀ - x_a0) + γ • (∫ u in (0 : ℝ)..s, (f u (x u) - f u (x_a u))) +
          γ • (∫ u in (0 : ℝ)..s, (f u (x_a u) - averagedField T f (x_a u)))‖
      _ ≤ ‖x₀ - x_a0‖ + γ * ‖∫ u in (0 : ℝ)..s, (f u (x u) - f u (x_a u))‖ +
          γ * ‖∫ u in (0 : ℝ)..s, (f u (x_a u) - averagedField T f (x_a u))‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]; exact le_rfl
      _ ≤ ‖x₀ - x_a0‖ + γ * (L * ∫ u in (0 : ℝ)..s, φ u) +
          γ * (2 * M * T * (1 + γ * L * t)) := by gcongr
      _ = c + (γ * L) * ∫ u in (0 : ℝ)..s, φ u := by simp only [c]; ring
  simpa [φ, c, sub_zero] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (mul_nonneg hγ hL) hgron τ hτ

/-- Explicit small-parameter threshold `γStar` guaranteeing trajectory closeness `< d / 2` over
the `O(1 / γ)` time horizon `[0, tBar / γ]`. -/
noncomputable def averagingThreshold (T d tBar M L : ℝ) : ℝ :=
  (d / 2) / ((1 + 2 * M * T * (1 + L * tBar)) * Real.exp (L * tBar))

/-- Unapplied defining equality for `ODE.averagingThreshold`. -/
theorem averagingThreshold_def :
    averagingThreshold = fun T d tBar M L ↦
      (d / 2) / ((1 + 2 * M * T * (1 + L * tBar)) * Real.exp (L * tBar)) := by
  rfl

@[simp, grind =]
theorem averagingThreshold_apply (T d tBar M L : ℝ) :
    averagingThreshold T d tBar M L =
      (d / 2) / ((1 + 2 * M * T * (1 + L * tBar)) * Real.exp (L * tBar)) := by
  rfl

/-- `ODE.averagingThreshold` is strictly positive whenever `0 < T`, `0 < d`, `0 < tBar`,
`0 ≤ M`, and `0 ≤ L`. -/
theorem averagingThreshold_pos {T d tBar M L : ℝ}
    (hT : 0 < T) (hd : 0 < d) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    0 < averagingThreshold T d tBar M L := by
  rw [averagingThreshold_apply]
  exact div_pos (half_pos hd) (mul_pos (by positivity) (Real.exp_pos _))

private lemma averagingThreshold_le_half {T d tBar M L : ℝ}
    (hT : 0 < T) (hd : 0 < d) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    averagingThreshold T d tBar M L ≤ d / 2 := by
  rw [averagingThreshold_apply]
  have ha : 1 ≤ 1 + 2 * M * T * (1 + L * tBar) := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ Real.exp (L * tBar) := Real.one_le_exp (mul_nonneg hL htBar.le)
  exact div_le_self (half_pos hd).le (by nlinarith)

private lemma error_le_half_of_lt_threshold [CompleteSpace E]
    {T d tBar M L γ t : ℝ} {f : ℝ → E → E} {f_a : E → E} {D : Set E}
    {x₀ x_a0 : E} {x x_a : ℝ → E}
    (hT : 0 < T) (hd : 0 < d) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hγ : γ ∈ Ioo 0 (averagingThreshold T d tBar M L))
    (hx₀ : ‖x₀ - x_a0‖ ≤ averagingThreshold T d tBar M L)
    (ht : t ∈ Icc 0 (tBar / γ))
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hfa_eq : ∀ y ∈ D, f_a y = averagedField T f y)
    (hx : IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x)
    (hxa : IsGlobalODESolutionIci (fun _ y ↦ γ • f_a y) x_a0 x_a)
    (hxD : ∀ τ ∈ Icc 0 t, x τ ∈ D) (hxaD : ∀ τ ∈ Icc 0 t, x_a τ ∈ D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    ‖x τ - x_a τ‖ ≤ d / 2 := by
  set γStar := averagingThreshold T d tBar M L
  have hγ_pos : 0 < γ := hγ.1
  have hγt : γ * t ≤ tBar :=
    (mul_le_mul_of_nonneg_left ht.2 hγ_pos.le).trans_eq (mul_div_cancel₀ _ hγ_pos.ne')
  have hγτ : γ * τ ≤ tBar := (mul_le_mul_of_nonneg_left hτ.2 hγ_pos.le).trans hγt
  have hmain := norm_sub_averaged_trajectory_le hT hγ_pos.le hM hL
    hf_per hf_cont hf_bdd hf_lip hfa_eq hx hxa hxD hxaD hτ
  have hden_pos : 0 < (1 + 2 * M * T * (1 + L * tBar)) * Real.exp (L * tBar) :=
    mul_pos (by positivity) (Real.exp_pos _)
  have h1 : 1 + γ * L * t ≤ 1 + L * tBar := by
    have := mul_le_mul_of_nonneg_left hγt hL; linarith
  have h2 : 2 * γ * M * T * (1 + γ * L * t) ≤ 2 * γStar * M * T * (1 + L * tBar) := by
    have hle := hγ.2.le; have hpos : 0 ≤ 2 * M * T * (1 + L * tBar) := by positivity
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by nlinarith)
  have hγS := averagingThreshold_pos hT hd htBar hM hL
  calc ‖x τ - x_a τ‖
    _ ≤ (‖x₀ - x_a0‖ + 2 * γ * M * T * (1 + γ * L * t)) * Real.exp (γ * L * τ) := hmain
    _ ≤ (γStar + 2 * γStar * M * T * (1 + L * tBar)) * Real.exp (L * tBar) :=
        mul_le_mul (add_le_add hx₀ h2)
          (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hγτ hL]))
          (Real.exp_nonneg _) (by positivity)
    _ = γStar * ((1 + 2 * M * T * (1 + L * tBar)) * Real.exp (L * tBar)) := by ring
    _ = d / 2 := by
        simp only [γStar, averagingThreshold_apply]; exact div_mul_cancel₀ (d / 2) hden_pos.ne'

/-- **Periodic averaging closeness with automatic tube bootstrap (threshold form)**: if the slow
averaged trajectory `x_a` stays inside `D₀` on `[0, t]` (`t ≤ tBar / γ`) and the `d`-tube around
`D₀` lies inside `D`, then for every `γ ∈ (0, averagingThreshold T d tBar M L)` and every initial
condition with `‖x₀ - x_a0‖ ≤ averagingThreshold T d tBar M L`, the exact trajectory `x`
automatically remains inside `D` and within `d / 2` (hence `< d`) of `x_a` across `[0, t]`. -/
theorem periodic_averaging_closeness_of_lt_threshold [CompleteSpace E]
    {T d tBar M L γ t : ℝ} {f : ℝ → E → E} {f_a : E → E} {D₀ D : Set E}
    {x₀ x_a0 : E} {x x_a : ℝ → E}
    (hT : 0 < T) (hd : 0 < d) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hD_tube : {y : E | infDist y D₀ ≤ d} ⊆ D)
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hfa_eq : ∀ y ∈ D, f_a y = averagedField T f y)
    (hγ : γ ∈ Ioo 0 (averagingThreshold T d tBar M L))
    (hx₀ : ‖x₀ - x_a0‖ ≤ averagingThreshold T d tBar M L)
    (hx : IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x)
    (hxa : IsGlobalODESolutionIci (fun _ y ↦ γ • f_a y) x_a0 x_a)
    (ht : t ∈ Icc 0 (tBar / γ)) (hxa_D₀ : ∀ τ ∈ Icc 0 t, x_a τ ∈ D₀) :
    ∀ τ ∈ Icc 0 t, x τ ∈ D ∧ ‖x τ - x_a τ‖ ≤ d / 2 := by
  have hD₀_sub_D : D₀ ⊆ D := fun y hy ↦
    hD_tube (by simp [infDist_zero_of_mem hy, hd.le])
  let g : ℝ → ℝ := fun τ ↦ infDist (x τ) D₀
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuous_infDist_pt D₀).comp_continuousOn (hx.continuousOn_Icc t)
  have hg0_lt : g 0 < d := by
    have hxa0_mem : x_a0 ∈ D₀ := hxa.apply_zero ▸ hxa_D₀ 0 ⟨le_rfl, ht.1⟩
    calc g 0 = infDist x₀ D₀ := by simp [g, hx.apply_zero]
      _ ≤ infDist x_a0 D₀ + dist x₀ x_a0 := infDist_le_infDist_add_dist
      _ = ‖x₀ - x_a0‖ := by simp [infDist_zero_of_mem hxa0_mem, dist_eq_norm]
      _ ≤ averagingThreshold T d tBar M L := hx₀
      _ ≤ d / 2 := averagingThreshold_le_half hT hd htBar hM hL
      _ < d := half_lt_self hd
  have hall_le_d : ∀ τ ∈ Icc 0 t, g τ ≤ d := by
    by_contra! hbad
    obtain ⟨τ₁, hτ₁_mem, hτ₁_gt⟩ := hbad
    let B : Set ℝ := {s ∈ Icc 0 t | d ≤ g s}
    have hB_ne : B.Nonempty := ⟨τ₁, hτ₁_mem, hτ₁_gt.le⟩
    have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
    set s₀ := sInf B
    have hs₀_nn : 0 ≤ s₀ := le_csInf hB_ne fun s hs ↦ hs.1.1
    have hs₀_le_t : s₀ ≤ t := (csInf_le hB_bdd ⟨hτ₁_mem, hτ₁_gt.le⟩).trans hτ₁_mem.2
    have hs₀_ge_d : d ≤ g s₀ := by
      by_contra hlt; push Not at hlt
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp ((hg_cont s₀ ⟨hs₀_nn, hs₀_le_t⟩) (Iio_mem_nhds hlt))
      obtain ⟨b, hbB, hb_lt⟩ := exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right s₀ hr_pos)
      have hb_ball : b ∈ Metric.ball s₀ r ∩ Icc 0 t :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd hbB))]; linarith, hbB.1⟩
      exact not_lt_of_ge hbB.2 (hr_sub hb_ball)
    have hs₀_pos : 0 < s₀ :=
      hs₀_nn.lt_of_ne' fun h0 ↦ by rw [h0] at hs₀_ge_d; linarith
    have hs₀_le_d : g s₀ ≤ d := by
      by_contra hgt; push Not at hgt
      obtain ⟨c, hc_Icc, hgc⟩ := intermediate_value_Icc hs₀_pos.le
        (hg_cont.mono (Icc_subset_Icc_right hs₀_le_t)) ⟨hg0_lt.le, hgt.le⟩
      have hc_lt : c < s₀ := lt_of_le_of_ne hc_Icc.2 (by intro heq; subst heq; linarith)
      exact not_le_of_gt hc_lt (csInf_le hB_bdd ⟨⟨hc_Icc.1, hc_Icc.2.trans hs₀_le_t⟩, hgc.ge⟩)
    have hx_sub_D : ∀ s ∈ Icc 0 s₀, x s ∈ D := fun s hs ↦ by
      apply hD_tube; change g s ≤ d
      rcases hs.2.eq_or_lt with rfl | hslt
      · exact hs₀_le_d
      · by_contra hge; push Not at hge
        exact not_le_of_gt hslt (csInf_le hB_bdd ⟨⟨hs.1, hslt.le.trans hs₀_le_t⟩, hge.le⟩)
    have herr := error_le_half_of_lt_threshold hT hd htBar hM hL hγ hx₀
      ⟨hs₀_nn, hs₀_le_t.trans ht.2⟩ hf_per hf_cont hf_bdd hf_lip hfa_eq hx hxa
      hx_sub_D (fun s hs ↦ hD₀_sub_D (hxa_D₀ s ⟨hs.1, hs.2.trans hs₀_le_t⟩))
      ⟨hs₀_nn, le_rfl⟩
    have hg_s₀_le : g s₀ ≤ d / 2 := by
      calc g s₀ ≤ infDist (x_a s₀) D₀ + dist (x s₀) (x_a s₀) := infDist_le_infDist_add_dist
        _ = ‖x s₀ - x_a s₀‖ := by
            simp [infDist_zero_of_mem (hxa_D₀ s₀ ⟨hs₀_nn, hs₀_le_t⟩), dist_eq_norm]
        _ ≤ d / 2 := herr
    linarith
  have hxD_all : ∀ τ ∈ Icc 0 t, x τ ∈ D := fun τ hτ ↦ hD_tube (hall_le_d τ hτ)
  intro τ hτ
  exact ⟨hxD_all τ hτ, error_le_half_of_lt_threshold hT hd htBar hM hL hγ hx₀ ht
    hf_per hf_cont hf_bdd hf_lip hfa_eq hx hxa hxD_all
    (fun s hs ↦ hD₀_sub_D (hxa_D₀ s hs)) hτ⟩

/-- **Finite-horizon periodic averaging closeness (in-tube version)**: there exists `γStar > 0`
such that for all `γ ∈ (0, γStar)`, any exact and averaged solutions remaining in `D` on `[0, t]`
(`0 ≤ t ≤ tBar / γ`) with `‖x₀ - x_a0‖ ≤ γStar` satisfy `‖x t - x_a t‖ ≤ d`. -/
theorem exists_periodic_averaging_closeness_in_tube [CompleteSpace E]
    {T d tBar M L : ℝ} {f : ℝ → E → E} {D : Set E}
    (hT : 0 < T) (hd : 0 < d) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃ γStar > (0 : ℝ), ∀ γ ∈ Ioo 0 γStar, ∀ (x₀ x_a0 : E) (x x_a : ℝ → E),
      ‖x₀ - x_a0‖ ≤ γStar →
      IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x →
      IsGlobalODESolutionIci (fun _ y ↦ γ • averagedField T f y) x_a0 x_a →
      ∀ t ∈ Icc 0 (tBar / γ),
        (∀ τ ∈ Icc 0 t, x τ ∈ D) → (∀ τ ∈ Icc 0 t, x_a τ ∈ D) →
        ‖x t - x_a t‖ ≤ d := by
  refine ⟨averagingThreshold T d tBar M L, averagingThreshold_pos hT hd htBar hM hL,
    fun γ hγ x₀ x_a0 x x_a hx₀ hx hxa t ht hxD hxaD ↦ ?_⟩
  have hle := error_le_half_of_lt_threshold hT hd htBar hM hL hγ hx₀ ht
    hf_per hf_cont hf_bdd hf_lip (fun _ _ ↦ rfl) hx hxa hxD hxaD ⟨ht.1, le_rfl⟩
  linarith

/-- **Finite-horizon periodic averaging closeness (automatic tube bootstrap)**: if `{y | infDist
y D₀ ≤ d} ⊆ D`, there exists `γStar > 0` such that for every `γ ∈ (0, γStar)` and every exact and
averaged solutions with `‖x₀ - x_a0‖ ≤ γStar`, whenever `x_a` remains in `D₀` on `[0, t]`
(`0 ≤ t ≤ tBar / γ`), the exact trajectory `x` automatically remains inside `D` and satisfies
`‖x τ - x_a τ‖ ≤ d` across `[0, t]`. -/
theorem exists_periodic_averaging_closeness [CompleteSpace E]
    {T d tBar M L : ℝ} {f : ℝ → E → E} {D₀ D : Set E}
    (hT : 0 < T) (hd : 0 < d) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hD_tube : {y : E | infDist y D₀ ≤ d} ⊆ D)
    (hf_per : ∀ y ∈ D, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y ∈ D, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃ γStar > (0 : ℝ), ∀ γ ∈ Ioo 0 γStar, ∀ (x₀ x_a0 : E) (x x_a : ℝ → E),
      ‖x₀ - x_a0‖ ≤ γStar →
      IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x →
      IsGlobalODESolutionIci (fun _ y ↦ γ • averagedField T f y) x_a0 x_a →
      ∀ t ∈ Icc 0 (tBar / γ), (∀ τ ∈ Icc 0 t, x_a τ ∈ D₀) →
        ∀ τ ∈ Icc 0 t, x τ ∈ D ∧ ‖x τ - x_a τ‖ ≤ d := by
  refine ⟨averagingThreshold T d tBar M L, averagingThreshold_pos hT hd htBar hM hL,
    fun γ hγ x₀ x_a0 x x_a hx₀ hx hxa t ht hxa_D₀ τ hτ ↦ ?_⟩
  obtain ⟨hD, hnorm⟩ := periodic_averaging_closeness_of_lt_threshold hT hd htBar hM hL
    hD_tube hf_per hf_cont hf_bdd hf_lip (fun _ _ ↦ rfl) hγ hx₀ hx hxa ht hxa_D₀ τ hτ
  exact ⟨hD, by linarith⟩

end FiniteHorizonCloseness

/-! ## 4. Semi-Global Practical Stability under Averaged $\mathcal{KL}$ Stability -/

section SemiGlobalPracticalStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma isBounded_infDist_le {A : Set E} (hA_ne : A.Nonempty)
    (hA_bdd : Bornology.IsBounded A) (R : ℝ) :
    Bornology.IsBounded {y : E | infDist y A ≤ R} := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨R_A, hR_A⟩ := (Metric.isBounded_iff_subset_closedBall a₀).mp hA_bdd
  refine (Metric.isBounded_closedBall (x := a₀) (r := max R 0 + 1 + R_A)).subset fun y hy ↦ ?_
  have hlt : infDist y A < max R 0 + 1 :=
    lt_of_le_of_lt hy (lt_of_le_of_lt (le_max_left R 0) (lt_add_one _))
  obtain ⟨a, haA, hdist⟩ := (infDist_lt_iff ⟨a₀, ha₀⟩).mp hlt
  rw [Metric.mem_closedBall]
  have ha_ball : dist a a₀ ≤ R_A := Metric.mem_closedBall.mp (hR_A haA)
  linarith [dist_triangle y a a₀]

private lemma clamp01_abs_sub_le (u v : ℝ) :
    |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |u - v| := by
  have hmin : |min 1 u - min 1 v| ≤ |u - v| := by
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  rcases le_total 0 (min 1 u) with hu0 | hu0 <;> rcases le_total 0 (min 1 v) with hv0 | hv0
  · rw [max_eq_right hu0, max_eq_right hv0]; exact hmin
  · rw [max_eq_right hu0, max_eq_left hv0, sub_zero, abs_of_nonneg hu0]
    linarith [le_abs_self (min 1 u - min 1 v)]
  · rw [max_eq_left hu0, max_eq_right hv0, zero_sub, abs_neg, abs_of_nonneg hv0]
    linarith [abs_sub_comm (min 1 u) (min 1 v), le_abs_self (min 1 v - min 1 u)]
  · rw [max_eq_left hu0, max_eq_left hv0]; simp

private lemma exists_cutoff_global_sol [CompleteSpace E] {f : ℝ → E → E} {A : Set E}
    {γ R M₁ L₁ : ℝ} (hγ : 0 ≤ γ) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hf_cont : ∀ y : E, Continuous (fun s ↦ f s y))
    (hf_bdd₁ : ∀ s (y : E), infDist y A ≤ R + 1 → ‖f s y‖ ≤ M₁)
    (hf_lip₁ : ∀ s (y₁ y₂ : E), infDist y₁ A ≤ R + 1 → infDist y₂ A ≤ R + 1 →
      ‖f s y₁ - f s y₂‖ ≤ L₁ * ‖y₁ - y₂‖) (x₀ : E) :
    (∀ y : E, infDist y A ≤ R → max 0 (min 1 (R + 1 - infDist y A)) = 1) ∧
    (∃ x : ℝ → E,
      IsGlobalODESolutionIci
        (fun s y ↦ γ • (max 0 (min 1 (R + 1 - infDist y A)) • f s y)) x₀ x ∧
      ∀ y : ℝ → E,
        IsGlobalODESolutionIci
          (fun s z ↦ γ • (max 0 (min 1 (R + 1 - infDist z A)) • f s z)) x₀ y →
        EqOn y x (Ici 0)) := by
  let ψ : E → ℝ := fun y ↦ max 0 (min 1 (R + 1 - infDist y A))
  have hψ_one : ∀ y : E, infDist y A ≤ R → ψ y = 1 := fun y hy ↦ by
    simp [ψ, min_eq_left (show 1 ≤ R + 1 - infDist y A by linarith)]
  have hψ_zero : ∀ y : E, R + 1 < infDist y A → ψ y = 0 := fun y hy ↦ by
    simp [ψ, max_eq_left ((min_le_right (1 : ℝ) (R + 1 - infDist y A)).trans
      (by linarith : R + 1 - infDist y A ≤ 0))]
  have hψ_bounds : ∀ y : E, 0 ≤ ψ y ∧ ψ y ≤ 1 := fun y ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_lip : ∀ y₁ y₂ : E, |ψ y₁ - ψ y₂| ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have hinf_abs : |infDist y₁ A - infDist y₂ A| ≤ ‖y₁ - y₂‖ := by
      rw [abs_le, ← dist_eq_norm]
      have h1 := infDist_le_infDist_add_dist (x := y₂) (y := y₁) (s := A)
      rw [dist_comm] at h1
      exact ⟨by linarith, by linarith [infDist_le_infDist_add_dist (x := y₁) (y := y₂) (s := A)]⟩
    calc |ψ y₁ - ψ y₂|
      _ ≤ |(R + 1 - infDist y₁ A) - (R + 1 - infDist y₂ A)| := clamp01_abs_sub_le _ _
      _ = |infDist y₁ A - infDist y₂ A| := by
          rw [show (R + 1 - infDist y₁ A) - (R + 1 - infDist y₂ A) =
            -(infDist y₁ A - infDist y₂ A) by ring, abs_neg]
      _ ≤ ‖y₁ - y₂‖ := hinf_abs
  have hg_lip : ∀ s (y₁ y₂ : E),
      ‖γ • (ψ y₁ • f s y₁) - γ • (ψ y₂ • f s y₂)‖ ≤ γ * (M₁ + L₁) * ‖y₁ - y₂‖ := by
    intro s y₁ y₂
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    have hcase : ∀ u v : E, infDist u A ≤ R + 1 → R + 1 < infDist v A →
        ‖ψ u • f s u - ψ v • f s v‖ ≤ (M₁ + L₁) * ‖u - v‖ := fun u v hu hv ↦ by
      rw [hψ_zero v hv, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hψ_bounds u).1]
      have hψu : ψ u ≤ ‖u - v‖ := by
        have := hψ_lip u v; rwa [hψ_zero v hv, sub_zero, abs_of_nonneg (hψ_bounds u).1] at this
      exact (mul_le_mul hψu (hf_bdd₁ s u hu) (norm_nonneg _) (norm_nonneg _)).trans
        (by nlinarith [norm_nonneg (u - v)])
    rcases le_or_gt (infDist y₁ A) (R + 1) with hy₁ | hy₁ <;>
      rcases le_or_gt (infDist y₂ A) (R + 1) with hy₂ | hy₂
    · have hdecomp : ψ y₁ • f s y₁ - ψ y₂ • f s y₂ =
          (ψ y₁ - ψ y₂) • f s y₁ + ψ y₂ • (f s y₁ - f s y₂) := by rw [sub_smul, smul_sub]; abel
      rw [hdecomp]
      have htri := norm_add_le ((ψ y₁ - ψ y₂) • f s y₁) (ψ y₂ • (f s y₁ - f s y₂))
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_bounds y₂).1] at htri
      have hb1 := mul_le_mul (hψ_lip y₁ y₂) (hf_bdd₁ s y₁ hy₁) (norm_nonneg _) (norm_nonneg _)
      have hb2 := mul_le_mul (hψ_bounds y₂).2 (hf_lip₁ s y₁ y₂ hy₁ hy₂) (norm_nonneg _) zero_le_one
      nlinarith
    · exact hcase y₁ y₂ hy₁ hy₂
    · rw [norm_sub_rev, norm_sub_rev y₁ y₂]; exact hcase y₂ y₁ hy₂ hy₁
    · rw [hψ_zero y₁ hy₁, hψ_zero y₂ hy₂]; simp only [zero_smul, sub_self, norm_zero]; positivity
  exact ⟨hψ_one, existsUnique_isGlobalODESolutionIci continuousOn_const
    (fun u ↦ (((hf_cont u).const_smul (ψ u)).const_smul γ).continuousOn)
    (fun s _ y₁ y₂ ↦ hg_lip s y₁ y₂) x₀⟩

private lemma window_kl_step [CompleteSpace E]
    {T d_tilde tBar M L γ t_start : ℝ} {f g : ℝ → E → E} {A : Set E} {D₀ D : Set E}
    {β : ℝ → ℝ → ℝ} {x₀ : E} {x : ℝ → E}
    (hT : 0 < T) (hd_tilde : 0 < d_tilde) (htBar : 0 < tBar) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hD_tube : {y : E | infDist y D₀ ≤ d_tilde} ⊆ D)
    (hf_per : ∀ y : E, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y : E, Continuous (fun s ↦ f s y))
    (hg_eq : ∀ s, ∀ y ∈ D, g s y = f s y)
    (hf_bdd : ∀ s, ∀ y ∈ D, ‖f s y‖ ≤ M)
    (hf_lip : ∀ s, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hβ : IsClassKL β)
    (havg_kl : ∀ γ' > (0 : ℝ), ∀ z₀ : E, ∃ x_a : ℝ → E,
      IsGlobalODESolutionIci (fun _ y ↦ γ' • averagedField T f y) z₀ x_a ∧
      ∀ t ≥ (0 : ℝ), infDist (x_a t) A ≤ β (infDist z₀ A) (γ' * t))
    (hγ : γ ∈ Ioo 0 (averagingThreshold T d_tilde tBar M L))
    (hx : IsGlobalODESolutionIci (fun s y ↦ γ • g s y) x₀ x)
    (ht_start : 0 ≤ t_start)
    (hxa_D₀ : ∀ x_a : ℝ → E,
      (∀ t ≥ (0 : ℝ), infDist (x_a t) A ≤ β (infDist (x t_start) A) (γ * t)) →
      ∀ s ∈ Icc 0 (tBar / γ), x_a s ∈ D₀) :
    let Δ := tBar / γ
    (∀ s ∈ Icc 0 Δ, x (s + t_start) ∈ D ∧
      infDist (x (s + t_start)) A ≤ β (infDist (x t_start) A) 0 + d_tilde) ∧
    infDist (x (Δ + t_start)) A ≤ β (infDist (x t_start) A) tBar + d_tilde := by
  intro Δ
  have hΔ_pos : 0 < Δ := div_pos htBar hγ.1
  obtain ⟨x_a, hxa_sol, hxa_kl⟩ := havg_kl γ hγ.1 (x t_start)
  have hfa_eq : ∀ y ∈ D, averagedField T f y =
      averagedField T (fun s z ↦ g (s + t_start) z) y := fun y hy ↦ by
    rw [← averagedField_shift_periodic (hf_per y) t_start]
    simp only [averagedField_apply]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ (hg_eq _ y hy).symm
  have hx₀_zero : ‖x t_start - x t_start‖ ≤ averagingThreshold T d_tilde tBar M L := by
    rw [sub_self, norm_zero]; exact (averagingThreshold_pos hT hd_tilde htBar hM hL).le
  have hclose := periodic_averaging_closeness_of_lt_threshold hT hd_tilde htBar hM hL hD_tube
    (fun y hy s ↦ by dsimp only; rw [hg_eq _ y hy, hg_eq _ y hy, add_right_comm]; exact hf_per y _)
    (fun y hy ↦ by
      have heq : (fun s ↦ g (s + t_start) y) = fun s ↦ f (s + t_start) y :=
        funext fun s ↦ hg_eq _ y hy
      rw [heq]; exact (hf_cont y).comp (continuous_id.add continuous_const))
    (fun s y hy ↦ by rw [hg_eq _ y hy]; exact hf_bdd _ y hy)
    (fun s y₁ hy₁ y₂ hy₂ ↦ by rw [hg_eq _ y₁ hy₁, hg_eq _ y₂ hy₂]; exact hf_lip _ y₁ hy₁ y₂ hy₂)
    hfa_eq hγ hx₀_zero (hx.shift ht_start) hxa_sol ⟨hΔ_pos.le, le_rfl⟩ (hxa_D₀ x_a hxa_kl)
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · obtain ⟨hD_s, hnorm_s⟩ := hclose s hs
    have hant := hβ.antitoneOn_right (infDist_nonneg (x := x t_start) (s := A)) le_rfl
      (mul_nonneg hγ.1.le hs.1) (mul_nonneg hγ.1.le hs.1)
    refine ⟨hD_s, ?_⟩
    have htri := infDist_le_infDist_add_dist (x := x (s + t_start)) (y := x_a s) (s := A)
    rw [dist_eq_norm] at htri
    linarith [hxa_kl s hs.1, hnorm_s.trans (half_le_self hd_tilde.le)]
  · obtain ⟨_, hnorm_Δ⟩ := hclose Δ ⟨hΔ_pos.le, le_rfl⟩
    have htri := infDist_le_infDist_add_dist (x := x (Δ + t_start)) (y := x_a Δ) (s := A)
    rw [dist_eq_norm] at htri
    have hkl := hxa_kl Δ hΔ_pos.le
    rw [mul_div_cancel₀ tBar hγ.1.ne'] at hkl
    linarith [hnorm_Δ.trans (half_le_self hd_tilde.le)]

/-- **Semi-global practical stability via periodic averaging**: if `A` is nonempty and bounded,
`f` is `T`-periodic in time, continuous in time, and bounded and spatially Lipschitz on every
bounded tube `{y | infDist y A ≤ R}`, and the slow averaged system is $\mathcal{KL}$-stable
relative to `A`, then for every target radius `d > 0` and initial radius `ρ > 0` there exist
`tBar > 0` and `γStar > 0` such that for all `γ ∈ (0, γStar)` and all `x₀` with
`infDist x₀ A ≤ ρ`, a unique global solution `x` exists on `[0, ∞)`, is bounded on `[0, ∞)`, and
satisfies `infDist (x t) A ≤ d` for all `t ≥ tBar / γ`. -/
theorem exists_semiGlobal_practical_stability_periodic [CompleteSpace E]
    {T : ℝ} {f : ℝ → E → E} {A : Set E} {β : ℝ → ℝ → ℝ}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) (hT : 0 < T)
    (hf_per : ∀ y : E, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y : E, Continuous (fun s ↦ f s y))
    (hf_tube : ∀ R > (0 : ℝ), ∃ M L : ℝ,
      (∀ s (y : E), infDist y A ≤ R → ‖f s y‖ ≤ M) ∧
      (∀ s (y₁ y₂ : E), infDist y₁ A ≤ R → infDist y₂ A ≤ R →
        ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖))
    (hβ : IsClassKL β)
    (havg_kl : ∀ γ > (0 : ℝ), ∀ z₀ : E, ∃ x_a : ℝ → E,
      IsGlobalODESolutionIci (fun _ y ↦ γ • averagedField T f y) z₀ x_a ∧
      ∀ t ≥ (0 : ℝ), infDist (x_a t) A ≤ β (infDist z₀ A) (γ * t))
    {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) :
    ∃ tBar > (0 : ℝ), ∃ γStar > (0 : ℝ),
      ∀ γ ∈ Ioo 0 γStar, ∀ x₀ : E, infDist x₀ A ≤ ρ →
        (∃ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x ∧
          ∀ y : ℝ → E, IsGlobalODESolutionIci (fun s z ↦ γ • f s z) x₀ y →
            EqOn y x (Ici 0)) ∧
        ∀ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x →
          Bornology.IsBounded (x '' Ici 0) ∧
          ∀ t ≥ tBar / γ, infDist (x t) A ≤ d := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := (hβ.isClassK_left le_rfl).exists_pos_forall_lt (half_pos hd)
  let ρ_sub : ℝ := min (d / 4) (δ₀ / 2)
  have hρ_sub_pos : 0 < ρ_sub := lt_min (by positivity) (half_pos hδ₀_pos)
  have hβ_ρsub_lt : β ρ_sub 0 < d / 2 :=
    hδ₀_lt ρ_sub ⟨hρ_sub_pos.le, (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)⟩
  let d_tilde : ℝ := ρ_sub / 2
  have hd_tilde_pos : 0 < d_tilde := half_pos hρ_sub_pos
  have hsum_lt_d : β ρ_sub 0 + d_tilde < d := by
    have : ρ_sub ≤ d / 4 := min_le_left _ _; linarith [show d_tilde = ρ_sub / 2 from rfl]
  let ρ_max : ℝ := max ρ ρ_sub
  have hρ_max_pos : 0 < ρ_max := lt_of_lt_of_le hρ (le_max_left _ _)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
    ((hβ.tendsto_right hρ_max_pos.le).eventually (Iio_mem_nhds hd_tilde_pos))
  let tBar : ℝ := max t₀ 1
  have htBar_pos : 0 < tBar := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hβ_tBar_lt : β ρ_max tBar < d_tilde := ht₀ tBar (le_max_left _ _)
  let R₀ : ℝ := max (β ρ_max 0) ρ_max
  let R : ℝ := R₀ + d_tilde + 1
  have hR_pos : 0 < R := by
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hρ_max_pos (le_max_right _ _)
    positivity
  let D₀ : Set E := {y : E | infDist y A ≤ R₀}
  let D : Set E := {y : E | infDist y A ≤ R}
  have hD_tube : {y : E | infDist y D₀ ≤ d_tilde} ⊆ D := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hD₀_ne : D₀.Nonempty := ⟨a₀, by
      change infDist a₀ A ≤ R₀; rw [infDist_zero_of_mem ha₀]
      exact hρ_max_pos.le.trans (le_max_right _ _)⟩
    intro y hy
    obtain ⟨w, hwD₀, hdist⟩ := (infDist_lt_iff hD₀_ne).mp (lt_of_le_of_lt hy (lt_add_one _))
    change infDist y A ≤ R
    have hw_le : infDist w A ≤ R₀ := hwD₀
    linarith [infDist_le_infDist_add_dist (x := y) (y := w) (s := A)]
  obtain ⟨M_raw, L_raw, hf_M_raw, hf_L_raw⟩ := hf_tube R hR_pos
  let M : ℝ := max M_raw 0
  let L : ℝ := max L_raw 0
  obtain ⟨M₁_raw, L₁_raw, hf_M₁_raw, hf_L₁_raw⟩ := hf_tube (R + 1) (by positivity)
  set γStar := averagingThreshold T d_tilde tBar M L
  refine ⟨tBar, htBar_pos, γStar, averagingThreshold_pos hT hd_tilde_pos htBar_pos
    (le_max_right _ _) (le_max_right _ _), fun γ hγ x₀ hx₀_ρ ↦ ?_⟩
  have hcore : ∀ (g : ℝ → E → E), (∀ s, ∀ y ∈ D, g s y = f s y) →
      ∀ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • g s y) x₀ x →
        (∀ t ≥ (0 : ℝ), x t ∈ D) ∧ (∀ t ≥ tBar / γ, infDist (x t) A ≤ d) := by
    intro g hg_eq x hx
    set Δ := tBar / γ
    have hΔ_pos : 0 < Δ := div_pos htBar_pos hγ.1
    have hstep : ∀ t_start ≥ (0 : ℝ), infDist (x t_start) A ≤ ρ_max →
        (∀ s ∈ Icc 0 Δ, x (s + t_start) ∈ D ∧
          infDist (x (s + t_start)) A ≤ β (infDist (x t_start) A) 0 + d_tilde) ∧
        infDist (x (Δ + t_start)) A ≤ ρ_sub := by
      intro t_start ht_start hr_start
      have hw := window_kl_step (D₀ := D₀) (D := D) hT hd_tilde_pos htBar_pos
        (le_max_right _ _) (le_max_right _ _) hD_tube hf_per hf_cont hg_eq
        (fun s y hy ↦ (hf_M_raw s y hy).trans (le_max_left _ _))
        (fun s y₁ hy₁ y₂ hy₂ ↦ (hf_L_raw s y₁ y₂ hy₁ hy₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        hβ havg_kl hγ hx ht_start fun x_a hxa_kl s hs ↦ by
          change infDist (x_a s) A ≤ R₀
          have hant := hβ.antitoneOn_right (infDist_nonneg (x := x t_start) (s := A)) le_rfl
            (mul_nonneg hγ.1.le hs.1) (mul_nonneg hγ.1.le hs.1)
          have hmon := (hβ.isClassK_left le_rfl).monotoneOn
            (infDist_nonneg (x := x t_start) (s := A)) hρ_max_pos.le hr_start
          exact ((hxa_kl s hs.1).trans (hant.trans hmon)).trans (le_max_left _ _)
      have hmon := (hβ.isClassK_left htBar_pos.le).monotoneOn
        (infDist_nonneg (x := x t_start) (s := A)) hρ_max_pos.le hr_start
      exact ⟨hw.1, by linarith [hw.2, hβ_tBar_lt.le, show d_tilde = ρ_sub / 2 from rfl]⟩
    have hind : ∀ n : ℕ, infDist (x ((n : ℝ) * Δ)) A ≤ if n = 0 then ρ_max else ρ_sub := by
      intro n; induction n with
      | zero => dsimp only [ρ_max]; simpa [hx.apply_zero] using hx₀_ρ.trans (le_max_left ρ ρ_sub)
      | succ k ih =>
        have hr_k : infDist (x ((k : ℝ) * Δ)) A ≤ ρ_max := by
          split_ifs at ih <;> [exact ih; exact ih.trans (le_max_right _ _)]
        have heq : ((k + 1 : ℕ) : ℝ) * Δ = Δ + (k : ℝ) * Δ := by push_cast; ring
        have h2 := (hstep ((k : ℝ) * Δ) (by positivity) hr_k).2; rwa [heq]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hn_le, ht_le⟩ := floor_mul_window_bounds ht hΔ_pos
      let n : ℕ := ⌊t / Δ⌋₊
      have hr_n : infDist (x ((n : ℝ) * Δ)) A ≤ ρ_max := by
        have h := hind n; split_ifs at h <;> [exact h; exact h.trans (le_max_right _ _)]
      simpa [sub_add_cancel] using ((hstep ((n : ℝ) * Δ) (by positivity) hr_n).1
        (t - (n : ℝ) * Δ) ⟨sub_nonneg.mpr hn_le, ht_le⟩).1
    · obtain ⟨hn_le, ht_le⟩ := floor_mul_window_bounds (hΔ_pos.le.trans ht) hΔ_pos
      let n : ℕ := ⌊t / Δ⌋₊
      have hn_ne : n ≠ 0 :=
        Nat.one_le_iff_ne_zero.mp (Nat.le_floor (by simpa using (one_le_div hΔ_pos).mpr ht))
      have hr_sub : infDist (x ((n : ℝ) * Δ)) A ≤ ρ_sub := by simpa [hn_ne] using hind n
      have hmem := ((hstep ((n : ℝ) * Δ) (by positivity) (hr_sub.trans (le_max_right _ _))).1
        (t - (n : ℝ) * Δ) ⟨sub_nonneg.mpr hn_le, ht_le⟩).2
      rw [sub_add_cancel] at hmem
      have hmon := (hβ.isClassK_left le_rfl).monotoneOn
        (infDist_nonneg (x := x ((n : ℝ) * Δ)) (s := A)) hρ_sub_pos.le hr_sub
      linarith
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨hψ_one, ⟨x_cut, hx_cut, huniq_cut⟩⟩ := exists_cutoff_global_sol (A := A) (R := R)
      hγ.1.le (le_max_right M₁_raw 0) (le_max_right L₁_raw 0) hf_cont
      (fun s y hy ↦ (hf_M₁_raw s y hy).trans (le_max_left _ _))
      (fun s y₁ y₂ hy₁ hy₂ ↦ (hf_L₁_raw s y₁ y₂ hy₁ hy₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) x₀
    have hg_eq : ∀ s, ∀ y ∈ D, max 0 (min 1 (R + 1 - infDist y A)) • f s y = f s y :=
      fun s y hy ↦ by rw [hψ_one y hy, one_smul]
    have hx_in_D := (hcore (fun s y ↦ max 0 (min 1 (R + 1 - infDist y A)) • f s y)
      hg_eq x_cut hx_cut).1
    refine ⟨x_cut, ⟨hx_cut.1, hx_cut.2.1, fun t (ht : 0 ≤ t) ↦ ?_⟩, fun y hy ↦ huniq_cut y ?_⟩
    · have hderiv := hx_cut.2.2 t ht; dsimp only at hderiv ⊢
      rwa [hg_eq t (x_cut t) (hx_in_D t ht)] at hderiv
    · have hy_in_D := (hcore f (fun _ _ _ ↦ rfl) y hy).1
      refine ⟨hy.1, hy.2.1, fun t (ht : 0 ≤ t) ↦ ?_⟩
      dsimp only; rw [hg_eq t (y t) (hy_in_D t ht)]; exact hy.2.2 t ht
  · obtain ⟨hx_in_D, hx_attr⟩ := hcore f (fun _ _ _ ↦ rfl) x hx
    exact ⟨(isBounded_infDist_le hA_ne hA_bdd R).subset
      (by rintro _ ⟨t, ht, rfl⟩; exact hx_in_D t ht), hx_attr⟩

/-- **Semi-global practical stability on proper normed spaces**: convenience specialization of
`ODE.exists_semiGlobal_practical_stability_periodic` deriving bounded-tube regularity from
boundedness and Lipschitzness on compact sets `K ⊆ E`. -/
theorem exists_semiGlobal_practical_stability_periodic_proper [ProperSpace E]
    {T : ℝ} {f : ℝ → E → E} {A : Set E} {β : ℝ → ℝ → ℝ}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) (hT : 0 < T)
    (hf_per : ∀ y : E, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y : E, Continuous (fun s ↦ f s y))
    (hf_compact : ∀ K : Set E, IsCompact K → ∃ M L : ℝ,
      (∀ s, ∀ y ∈ K, ‖f s y‖ ≤ M) ∧
      (∀ s, ∀ y₁ ∈ K, ∀ y₂ ∈ K, ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖))
    (hβ : IsClassKL β)
    (havg_kl : ∀ γ > (0 : ℝ), ∀ z₀ : E, ∃ x_a : ℝ → E,
      IsGlobalODESolutionIci (fun _ y ↦ γ • averagedField T f y) z₀ x_a ∧
      ∀ t ≥ (0 : ℝ), infDist (x_a t) A ≤ β (infDist z₀ A) (γ * t))
    {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) :
    ∃ tBar > (0 : ℝ), ∃ γStar > (0 : ℝ),
      ∀ γ ∈ Ioo 0 γStar, ∀ x₀ : E, infDist x₀ A ≤ ρ →
        (∃ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x ∧
          ∀ y : ℝ → E, IsGlobalODESolutionIci (fun s z ↦ γ • f s z) x₀ y →
            EqOn y x (Ici 0)) ∧
        ∀ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x →
          Bornology.IsBounded (x '' Ici 0) ∧
          ∀ t ≥ tBar / γ, infDist (x t) A ≤ d := by
  refine exists_semiGlobal_practical_stability_periodic hA_ne hA_bdd hT hf_per hf_cont
    (fun R _hR ↦ ?_) hβ havg_kl hd hρ
  obtain ⟨M, L, hM, hL⟩ := hf_compact _ (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_infDist_le hA_ne hA_bdd R).closure)
  exact ⟨M, L, fun s y hy ↦ hM s y (subset_closure hy),
    fun s y₁ y₂ hy₁ hy₂ ↦ hL s y₁ (subset_closure hy₁) y₂ (subset_closure hy₂)⟩

end SemiGlobalPracticalStability

/-! ## 5. Global Practical Stability under Uniform Outside-Set Decay -/

section GlobalPracticalStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponentially damped linear comparison functions `(r, t) ↦ C * r * exp (-c * t)` (`0 < C`,
`0 < c`) satisfy the uniform outside-set decay condition
`∀ r₀ > 0, ∃ t₂ > 0, ∀ r > r₀, β r t₂ ≤ r - r₀ / 2`. -/
theorem isClassKL_mul_exp_uniform_outside_decay {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ r₀ > (0 : ℝ), ∃ t₂ > (0 : ℝ), ∀ r > r₀,
      C * r * Real.exp (-c * t₂) ≤ r - r₀ / 2 := by
  intro r₀ hr₀
  let t₂ : ℝ := max 1 ((Real.log (2 * C) + 1) / c)
  refine ⟨t₂, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_⟩
  have hct : Real.log (2 * C) < c * t₂ := by
    have := (div_le_iff₀ hc).mp (le_max_right (1 : ℝ) ((Real.log (2 * C) + 1) / c)); linarith
  have hexp : C * Real.exp (-c * t₂) ≤ 1 / 2 := by
    have he := Real.exp_lt_exp.mpr (by rw [Real.log_inv]; linarith : -c * t₂ < Real.log ((2 * C)⁻¹))
    rw [Real.exp_log (inv_pos.mpr (by positivity))] at he
    have := mul_lt_mul_of_pos_left he hC
    have hcancel : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC.ne']
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hexp (hr₀.trans hr).le]

/-- **Global practical stability via periodic averaging**: if `A` is nonempty and bounded, `f` is
globally bounded by `M` and globally `L`-Lipschitz on `E`, and the averaged $\mathcal{KL}$ bound
`β` satisfies uniform outside-set decay `∀ r₀ > 0, ∃ t₂ > 0, ∀ r > r₀, β r t₂ ≤ r - r₀ / 2`, then
for every `d > 0` there exists `γStar > 0` (independent of `x₀`) such that for every
`γ ∈ (0, γStar)` and every `x₀ : E`, the unique global trajectory `x` is bounded on `[0, ∞)`,
enters `{y | infDist y A ≤ d}` in finite time, and satisfies
`limsup_{t → ∞} infDist (x t) A ≤ d`. -/
theorem exists_global_practical_stability_periodic [CompleteSpace E]
    {T M L : ℝ} {f : ℝ → E → E} {A : Set E} {β : ℝ → ℝ → ℝ}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    (hT : 0 < T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_per : ∀ y : E, Periodic (fun s ↦ f s y) T)
    (hf_cont : ∀ y : E, Continuous (fun s ↦ f s y))
    (hf_bdd : ∀ s (y : E), ‖f s y‖ ≤ M)
    (hf_lip : ∀ s (y₁ y₂ : E), ‖f s y₁ - f s y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hβ : IsClassKL β)
    (hβ_decay : ∀ r₀ > (0 : ℝ), ∃ t₂ > (0 : ℝ), ∀ r > r₀, β r t₂ ≤ r - r₀ / 2)
    (havg_kl : ∀ γ > (0 : ℝ), ∀ z₀ : E, ∃ x_a : ℝ → E,
      IsGlobalODESolutionIci (fun _ y ↦ γ • averagedField T f y) z₀ x_a ∧
      ∀ t ≥ (0 : ℝ), infDist (x_a t) A ≤ β (infDist z₀ A) (γ * t))
    {d : ℝ} (hd : 0 < d) :
    ∃ γStar > (0 : ℝ), ∀ γ ∈ Ioo 0 γStar, ∀ x₀ : E,
      (∃ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x ∧
        ∀ y : ℝ → E, IsGlobalODESolutionIci (fun s z ↦ γ • f s z) x₀ y →
          EqOn y x (Ici 0)) ∧
      ∀ x : ℝ → E, IsGlobalODESolutionIci (fun s y ↦ γ • f s y) x₀ x →
        Bornology.IsBounded (x '' Ici 0) ∧
        (∃ tEnter ≥ (0 : ℝ), ∀ t ≥ tEnter, infDist (x t) A ≤ d) ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ infDist (x t) A) ∧
        Filter.limsup (fun t ↦ infDist (x t) A) atTop ≤ d := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := (hβ.isClassK_left le_rfl).exists_pos_forall_lt (half_pos hd)
  let ρ_sub : ℝ := min (d / 4) (δ₀ / 2)
  have hρ_sub_pos : 0 < ρ_sub := lt_min (by positivity) (half_pos hδ₀_pos)
  have hβ_ρsub_lt : β ρ_sub 0 < d / 2 :=
    hδ₀_lt ρ_sub ⟨hρ_sub_pos.le, (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)⟩
  let d_tilde : ℝ := ρ_sub / 4
  have hd_tilde_pos : 0 < d_tilde := by positivity
  have hsum_lt_d : β ρ_sub 0 + d_tilde < d := by
    have : ρ_sub ≤ d / 4 := min_le_left _ _; linarith [show d_tilde = ρ_sub / 4 from rfl]
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp
    ((hβ.tendsto_right hρ_sub_pos.le).eventually (Iio_mem_nhds (half_pos hρ_sub_pos)))
  obtain ⟨t₂, ht₂_pos, ht₂_dec⟩ := hβ_decay ρ_sub hρ_sub_pos
  let tBar : ℝ := max (max t₁ 1) t₂
  have htBar_pos : 0 < tBar := lt_of_lt_of_le ht₂_pos (le_max_right _ _)
  have hβ_sub_tBar : β ρ_sub tBar < ρ_sub / 2 :=
    ht₁ tBar ((le_max_left t₁ 1).trans (le_max_left _ _))
  set γStar := averagingThreshold T d_tilde tBar M L
  refine ⟨γStar, averagingThreshold_pos hT hd_tilde_pos htBar_pos hM hL, fun γ hγ x₀ ↦ ⟨?_, ?_⟩⟩
  · exact existsUnique_isGlobalODESolutionIci continuousOn_const
      (fun u ↦ ((hf_cont u).const_smul γ).continuousOn)
      (fun s _ y₁ y₂ ↦ by
        simp only [Pi.smul_apply]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ.1.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hf_lip s y₁ y₂) hγ.1.le) x₀
  · intro x hx
    set Δ := tBar / γ
    have hΔ_pos : 0 < Δ := div_pos htBar_pos hγ.1
    have hwin := fun t_start (ht_start : 0 ≤ t_start) ↦
      window_kl_step (D₀ := univ) (D := univ) hT hd_tilde_pos htBar_pos hM hL
        (subset_univ _) hf_per hf_cont (fun _ _ _ ↦ rfl) (fun s y _ ↦ hf_bdd s y)
        (fun s y₁ _ y₂ _ ↦ hf_lip s y₁ y₂) hβ havg_kl hγ hx ht_start (fun _ _ _ _ ↦ trivial)
    let a : ℕ → ℝ := fun n ↦ infDist (x ((n : ℝ) * Δ)) A
    have ha_step_inv : ∀ n : ℕ, a n ≤ ρ_sub → a (n + 1) ≤ ρ_sub := fun n hn ↦ by
      have h1 := (hwin ((n : ℝ) * Δ) (by positivity)).2
      have heq : (((n + 1 : ℕ) : ℝ) * Δ) = Δ + (n : ℝ) * Δ := by push_cast; ring
      have hmon := (hβ.isClassK_left htBar_pos.le).monotoneOn
        (infDist_nonneg (x := x ((n : ℝ) * Δ)) (s := A)) hρ_sub_pos.le hn
      have hd_eq : d_tilde = ρ_sub / 4 := rfl
      calc a (n + 1) = infDist (x (Δ + (n : ℝ) * Δ)) A := by dsimp [a]; rw [heq]
        _ ≤ β (a n) tBar + d_tilde := h1
        _ ≤ ρ_sub := by linarith [hβ_sub_tBar.le]
    have ha_step_dec : ∀ n : ℕ, ρ_sub < a n → a (n + 1) ≤ a n - d_tilde := fun n hn ↦ by
      have h1 := (hwin ((n : ℝ) * Δ) (by positivity)).2
      have heq : (((n + 1 : ℕ) : ℝ) * Δ) = Δ + (n : ℝ) * Δ := by push_cast; ring
      have hant := hβ.antitoneOn_right (infDist_nonneg (x := x ((n : ℝ) * Δ)) (s := A))
        ht₂_pos.le htBar_pos.le (le_max_right _ _)
      have hd_eq : d_tilde = ρ_sub / 4 := rfl
      calc a (n + 1) = infDist (x (Δ + (n : ℝ) * Δ)) A := by dsimp [a]; rw [heq]
        _ ≤ β (a n) tBar + d_tilde := h1
        _ ≤ a n - d_tilde := by linarith [ht₂_dec (a n) hn]
    have ha_bdd : ∀ n : ℕ, a n ≤ max (a 0) ρ_sub := fun n ↦ by
      induction n with
      | zero => exact le_max_left _ _
      | succ k ih =>
        rcases le_or_gt (a k) ρ_sub with hle | hgt
        · exact (ha_step_inv k hle).trans (le_max_right _ _)
        · linarith [ha_step_dec k hgt]
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, a n₀ ≤ ρ_sub := by
      by_contra! hall
      let K : ℕ := ⌊a 0 / d_tilde⌋₊ + 1
      have hdec_n : ∀ m : ℕ, a m ≤ a 0 - (m : ℝ) * d_tilde := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih => have hk := ha_step_dec k (hall k); push_cast; linarith
      have hK_gt : a 0 < (K : ℝ) * d_tilde := (div_lt_iff₀ hd_tilde_pos).mp
        (by simp only [K, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _)
      linarith [hdec_n K, infDist_nonneg (x := x ((K : ℝ) * Δ)) (s := A)]
    have ha_after : ∀ n ≥ n₀, a n ≤ ρ_sub := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => exact hn₀
      | succ k _ ih => exact ha_step_inv k ih
    have hwin_bound : ∀ t ≥ (0 : ℝ),
        infDist (x t) A ≤ β (a ⌊t / Δ⌋₊) 0 + d_tilde := fun t ht ↦ by
      obtain ⟨hn_le, ht_le⟩ := floor_mul_window_bounds ht hΔ_pos
      have h1 := ((hwin ((⌊t / Δ⌋₊ : ℝ) * Δ) (by positivity)).1
        (t - (⌊t / Δ⌋₊ : ℝ) * Δ) ⟨sub_nonneg.mpr hn_le, ht_le⟩).2
      rwa [sub_add_cancel] at h1
    have htraj_bdd : Bornology.IsBounded (x '' Ici 0) := by
      refine (isBounded_infDist_le hA_ne hA_bdd (β (max (a 0) ρ_sub) 0 + d_tilde)).subset ?_
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
      have hmon := (hβ.isClassK_left le_rfl).monotoneOn
        (infDist_nonneg (x := x ((⌊t / Δ⌋₊ : ℝ) * Δ)) (s := A))
        (hρ_sub_pos.le.trans (le_max_right _ _)) (ha_bdd ⌊t / Δ⌋₊)
      exact (hwin_bound t ht).trans (add_le_add hmon le_rfl)
    let tEnter : ℝ := (n₀ : ℝ) * Δ
    have h_enter : ∀ t ≥ tEnter, infDist (x t) A ≤ d := fun t ht ↦ by
      have hn_ge : n₀ ≤ ⌊t / Δ⌋₊ := Nat.le_floor (by simpa using (le_div_iff₀ hΔ_pos).mpr ht)
      have hmon := (hβ.isClassK_left le_rfl).monotoneOn
        (infDist_nonneg (x := x ((⌊t / Δ⌋₊ : ℝ) * Δ)) (s := A))
        hρ_sub_pos.le (ha_after ⌊t / Δ⌋₊ hn_ge)
      linarith [hwin_bound t ((by positivity : (0 : ℝ) ≤ tEnter).trans ht)]
    have hev_le : ∀ᶠ t in atTop, infDist (x t) A ≤ d :=
      Filter.eventually_atTop.mpr ⟨tEnter, h_enter⟩
    have h_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ infDist (x t) A) :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop
        (Filter.Eventually.of_forall fun _ ↦ infDist_nonneg)
    exact ⟨htraj_bdd, ⟨tEnter, by positivity, h_enter⟩, ⟨d, hev_le⟩,
      Filter.limsup_le_of_le h_cobdd hev_le⟩

end GlobalPracticalStability

/-! ## 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma integral_sin_two_pi_mul : ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) = 0 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ -Real.cos (2 * Real.pi * s) / (2 * Real.pi))
        (Real.sin (2 * Real.pi * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
        (-(Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi))
    simpa using (h1.neg.div_const (2 * Real.pi)).congr_deriv
      (by rw [neg_neg]; exact mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp [Real.cos_two_pi]

/-- **Concrete sinusoidal periodic averaging witness**: for the scalar `1`-periodic system
`x' = γ * (-x + sin (2 * π * t))` around `A = {0}`, `averagedField 1 f x = -x`, and for every
`d > 0` and `ρ > 0` there exist `tBar > 0` and `γStar > 0` such that for all `γ ∈ (0, γStar)`
and `|x₀| ≤ ρ`, the unique global solution `x` is bounded on `[0, ∞)` and satisfies `|x t| ≤ d`
for all `t ≥ tBar / γ`. -/
theorem periodic_averaging_sin_forcing_witness {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) :
    let f : ℝ → ℝ → ℝ := fun t x ↦ -x + Real.sin (2 * Real.pi * t)
    averagedField 1 f = (fun x ↦ -x) ∧
    ∃ tBar > (0 : ℝ), ∃ γStar > (0 : ℝ),
      ∀ γ ∈ Ioo 0 γStar, ∀ x₀ : ℝ, |x₀| ≤ ρ →
        (∃ x : ℝ → ℝ, IsGlobalODESolutionIci (fun t y ↦ γ * f t y) x₀ x ∧
          ∀ y : ℝ → ℝ, IsGlobalODESolutionIci (fun t z ↦ γ * f t z) x₀ y →
            EqOn y x (Ici 0)) ∧
        ∀ x : ℝ → ℝ, IsGlobalODESolutionIci (fun t y ↦ γ * f t y) x₀ x →
          Bornology.IsBounded (x '' Ici 0) ∧
          ∀ t ≥ tBar / γ, |x t| ≤ d := by
  intro f
  have havg : averagedField 1 f = fun x ↦ -x := by
    ext x
    rw [averagedField_apply, inv_one, one_smul,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const, integral_sin_two_pi_mul]
    simp
  refine ⟨havg, ?_⟩
  have hsg := exists_semiGlobal_practical_stability_periodic (E := ℝ) (T := 1) (f := f)
    (A := {(0 : ℝ)}) (β := fun r t ↦ 1 * r * Real.exp (-1 * t))
    (singleton_nonempty 0) Bornology.isBounded_singleton zero_lt_one
    (fun y s ↦ by
      simp only [f]
      rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
        Real.sin_add_two_pi])
    (fun y ↦ by dsimp only [f]; fun_prop)
    (fun R hR ↦ ⟨R + 1, 1,
      fun s y hy ↦ by
        rw [infDist_singleton, Real.dist_eq, sub_zero] at hy
        rw [Real.norm_eq_abs]
        linarith [abs_add_le (-y) (Real.sin (2 * Real.pi * s)),
          abs_neg y, Real.abs_sin_le_one (2 * Real.pi * s)],
      fun s y₁ y₂ _ _ ↦ by
        simp only [f, Real.norm_eq_abs, one_mul]
        rw [show (-y₁ + Real.sin (2 * Real.pi * s)) - (-y₂ + Real.sin (2 * Real.pi * s)) =
          -(y₁ - y₂) by ring, abs_neg]⟩)
    (isClassKL_mul_exp zero_lt_one zero_lt_one)
    (fun γ hγ z₀ ↦ by
      refine ⟨fun t ↦ z₀ * Real.exp (-γ * t), ?_, fun t _ ↦ ?_⟩
      · have hbase : IsGlobalODESolutionIci (fun _ (y : ℝ) ↦ -y) z₀
            (fun t ↦ z₀ * Real.exp (-t)) := by
          rw [isGlobalODESolutionIci_iff]
          refine ⟨by fun_prop, by simp, fun t _ ↦ ?_⟩
          convert (((hasDerivAt_id t).neg.exp).const_mul z₀).hasDerivWithinAt using 1
          · ext s; simp
          · simp
        have hsc := hbase.scale_time hγ.le
        rw [havg]; simpa [smul_eq_mul, neg_mul] using hsc
      · simp only [infDist_singleton, Real.dist_eq, sub_zero, abs_mul,
          abs_of_pos (Real.exp_pos (-γ * t))]
        have h1 : -1 * (γ * t) = -γ * t := by ring
        rw [h1, one_mul])
    hd hρ
  simpa [infDist_singleton, Real.dist_eq, sub_zero, smul_eq_mul] using hsg

/-- **Sharpness of boundedness of the target set in semi-global practical stability**: on
`E = ℝ × ℝ` with unbounded target `A = Set.univ ×ˢ {(0 : ℝ)}` and `1`-periodic field
`f t (x₁, x₂) = (1, -x₂)`, all periodicity, continuity, global Lipschitz, and averaged
$\mathcal{KL}$-stability hypotheses hold, yet from `x₀ = (0, 0) ∈ A` the unique global solution
`x t = (γ * t, 0)` is unbounded on `[0, ∞)` for every `γ > 0`. -/
theorem semiGlobal_unbounded_target_counterexample :
    let A : Set (ℝ × ℝ) := univ ×ˢ {(0 : ℝ)}
    let f : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦ (1, -p.2)
    A.Nonempty ∧ ¬ Bornology.IsBounded A ∧
    (∀ y, Periodic (fun s ↦ f s y) 1) ∧
    (∀ y, Continuous (fun s ↦ f s y)) ∧
    (∀ s y₁ y₂, ‖f s y₁ - f s y₂‖ ≤ 1 * ‖y₁ - y₂‖) ∧
    averagedField 1 f = (fun p ↦ (1, -p.2)) ∧
    (∀ γ > (0 : ℝ), ∀ z₀ : ℝ × ℝ, ∃ x_a : ℝ → ℝ × ℝ,
      IsGlobalODESolutionIci (fun _ y ↦ γ • averagedField 1 f y) z₀ x_a ∧
      ∀ t ≥ (0 : ℝ), infDist (x_a t) A ≤ infDist z₀ A * Real.exp (-(1 : ℝ) * (γ * t))) ∧
    (∀ γ > (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
      IsGlobalODESolutionIci (fun s y ↦ γ • f s y) (0, 0) x ∧
      ¬ Bornology.IsBounded (x '' Ici 0)) := by
  intro A f
  have hA0 : ((0 : ℝ), (0 : ℝ)) ∈ A := by dsimp only [A]; exact ⟨trivial, rfl⟩
  have hinfA : ∀ p : ℝ × ℝ, infDist p A = |p.2| := fun p ↦ by
    apply le_antisymm
    · have hmem : (p.1, (0 : ℝ)) ∈ A := by dsimp only [A]; exact ⟨trivial, rfl⟩
      refine (infDist_le_dist_of_mem hmem).trans ?_
      simp only [Prod.dist_eq, Real.dist_eq, dist_self, sub_zero]
      exact max_le (abs_nonneg _) le_rfl
    · refine (Metric.le_infDist ⟨(0, 0), hA0⟩).mpr fun q hq ↦ ?_
      have hq2 : q.2 = 0 := by dsimp only [A] at hq; exact (Set.mem_prod.mp hq).2
      simp only [Prod.dist_eq, Real.dist_eq, hq2, sub_zero]; exact le_max_right _ _
  have havg : averagedField 1 f = fun p ↦ (1, -p.2) := by
    ext p <;> simp [averagedField_apply, f]
  refine ⟨⟨(0, 0), hA0⟩, ?_, fun _ _ ↦ rfl, fun _ ↦ continuous_const, ?_, havg, ?_, ?_⟩
  · intro hbdd
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hbdd
    have hmem : (max C 0 + 1, (0 : ℝ)) ∈ A := by dsimp only [A]; exact ⟨trivial, rfl⟩
    have hle : ‖((max C 0 + 1 : ℝ), (0 : ℝ))‖ ≤ C := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hC hmem)
    have hnorm : max C 0 + 1 ≤ ‖((max C 0 + 1 : ℝ), (0 : ℝ))‖ := by
      simp [Prod.norm_def, abs_of_pos (by positivity : 0 < max C 0 + 1)]
    linarith [le_max_left C 0]
  · intro _ y₁ y₂
    simp only [f, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, one_mul, Real.norm_eq_abs]
    rw [show -y₁.2 - -y₂.2 = -(y₁.2 - y₂.2) by ring, abs_neg]
    exact max_le (le_max_of_le_left (abs_nonneg _)) (le_max_right _ _)
  · intro γ hγ z₀
    refine ⟨fun t ↦ (z₀.1 + γ * t, z₀.2 * Real.exp (-γ * t)), ?_, fun t _ ↦ ?_⟩
    · rw [isGlobalODESolutionIci_iff]
      refine ⟨by fun_prop, by simp, fun t _ ↦ ?_⟩
      have h1 : HasDerivAt (fun s ↦ z₀.1 + γ * s) (γ * 1) t :=
        ((hasDerivAt_id t).const_mul γ).const_add z₀.1
      have h2 : HasDerivAt (fun s ↦ z₀.2 * Real.exp (-γ * s))
          (z₀.2 * (Real.exp (-γ * t) * -γ)) t := by
        refine ((((hasDerivAt_id t).const_mul (-γ)).exp).const_mul z₀.2).congr_deriv ?_; simp
      rw [havg]
      refine (h1.prodMk h2).hasDerivWithinAt.congr_deriv ?_
      ext
      · simp [Prod.smul_mk]
      · simp [Prod.smul_mk, smul_eq_mul]; ring
    · rw [hinfA, hinfA, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [show -(1 : ℝ) * (γ * t) = -γ * t by ring]
  · intro γ hγ
    refine ⟨fun t ↦ (γ * t, 0), ?_, ?_⟩
    · rw [isGlobalODESolutionIci_iff]
      refine ⟨by fun_prop, by simp, fun t _ ↦ ?_⟩
      have h1 : HasDerivAt (fun s ↦ γ * s) (γ * 1) t := (hasDerivAt_id t).const_mul γ
      exact (h1.prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt.congr_deriv
        (by ext <;> simp [f, Prod.smul_mk, smul_eq_mul])
    · intro hbdd
      obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hbdd
      let t₀ : ℝ := (max C 0 + 1) / γ
      have hmem : (γ * t₀, (0 : ℝ)) ∈ (fun t ↦ (γ * t, (0 : ℝ))) '' Ici 0 :=
        ⟨t₀, div_nonneg (by positivity) hγ.le, rfl⟩
      have hle : ‖(γ * t₀, (0 : ℝ))‖ ≤ C := by
        simpa [dist_zero_right] using Metric.mem_closedBall.mp (hC hmem)
      have hgt : γ * t₀ = max C 0 + 1 := mul_div_cancel₀ _ hγ.ne'
      have hnorm : max C 0 + 1 ≤ ‖(γ * t₀, (0 : ℝ))‖ := by
        rw [hgt]; simp [Prod.norm_def, abs_of_pos (by positivity : 0 < max C 0 + 1)]
      linarith [le_max_left C 0]

/-- **Sharpness of uniform-in-`r` outside-set decay in global practical stability**: the smooth
globally bounded, globally `1`-Lipschitz scalar field `f_a x = -x / (1 + x ^ 2)` admits a
$\mathcal{KL}$ certificate `β r t = r * exp (-t / (1 + r ^ 2))` satisfying pointwise decay
`∀ r₀ > 0, ∀ r > r₀, ∃ tStar > 0, β r tStar ≤ r - r₀ / 2`, yet violates uniform outside-set
decay `∃ t₂ > 0, ∀ r > 1, β r t₂ ≤ r - 1 / 2` (and for any `t₂ > 0`, solutions starting at
large `r > 0` satisfy `x_r t₂ > r - 1 / 2`). -/
theorem nonuniform_outside_decay_counterexample :
    let f_a : ℝ → ℝ := fun x ↦ -x / (1 + x ^ 2)
    let β : ℝ → ℝ → ℝ := fun r t ↦ r * Real.exp (-t / (1 + r ^ 2))
    (∀ x : ℝ, |f_a x| ≤ 1 / 2) ∧
    (∀ x y : ℝ, |f_a x - f_a y| ≤ 1 * |x - y|) ∧
    IsClassKL β ∧
    (∀ r₀ > (0 : ℝ), ∀ r > r₀, ∃ tStar > (0 : ℝ), β r tStar ≤ r - r₀ / 2) ∧
    ¬ (∃ t₂ > (0 : ℝ), ∀ r > (1 : ℝ), β r t₂ ≤ r - 1 / 2) ∧
    (∀ t₂ > (0 : ℝ), ∃ r > (1 : ℝ), ∀ x : ℝ → ℝ,
      IsGlobalODESolutionIci (fun _ y ↦ f_a y) r x → r - 1 / 2 < x t₂) := by
  intro f_a β
  have hf_bdd : ∀ x : ℝ, |f_a x| ≤ 1 / 2 := fun x ↦ by
    have hden : 0 < 1 + x ^ 2 := by positivity
    rw [abs_div, abs_neg, abs_of_pos hden, div_le_div_iff₀ hden zero_lt_two]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  refine ⟨hf_bdd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hx : 0 < 1 + x ^ 2 := by positivity
    have hy : 0 < 1 + y ^ 2 := by positivity
    have heq : f_a x - f_a y = (x - y) * (x * y - 1) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
      dsimp only [f_a]; field_simp [hx.ne', hy.ne']; ring
    rw [one_mul, heq, abs_div, abs_mul, abs_of_pos (mul_pos hx hy), div_le_iff₀ (mul_pos hx hy)]
    have hnum : |x * y - 1| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y),
        sq_nonneg (x * y - 1), sq_nonneg (x * y + 1)]
    exact mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
  · refine ⟨fun t ht ↦ ⟨?_, by simp [β], fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_⟩,
      fun r hr ↦ ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, ?_⟩⟩
    · dsimp only [β]
      exact continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuous_const.add (continuous_id.pow 2)).continuousOn
          fun r _ ↦ by positivity))
    · dsimp only [β]
      rcases hr₁.eq_or_lt with rfl | hr₁_pos
      · rw [zero_mul]; exact mul_pos hlt (Real.exp_pos _)
      · have hexp : Real.exp (-t / (1 + r₁ ^ 2)) ≤ Real.exp (-t / (1 + r₂ ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left ht (by positivity) (by nlinarith)
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hexp hr₁_pos.le (Real.exp_pos _)
    · dsimp only [β]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))) hr
    · dsimp only [β]
      have hneg : Tendsto (fun t : ℝ ↦ -t / (1 + r ^ 2)) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ t * (1 + r ^ 2)⁻¹) atTop atTop :=
          Tendsto.atTop_mul_const (inv_pos.mpr (by positivity : 0 < 1 + r ^ 2)) tendsto_id
        simpa [Function.comp_def, div_eq_mul_inv, neg_mul] using tendsto_neg_atTop_atBot.comp h1
      simpa [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul r
  · intro r₀ hr₀ r hr
    have hr_pos : 0 < r := hr₀.trans hr
    have h1r : 0 < 1 + r ^ 2 := by positivity
    let tStar : ℝ := (1 + r ^ 2) * (Real.log 2 + 1)
    refine ⟨tStar, mul_pos h1r (by positivity), ?_⟩
    have hdiv : Real.log 2 < tStar / (1 + r ^ 2) := by
      have : tStar / (1 + r ^ 2) = Real.log 2 + 1 := mul_div_cancel_left₀ _ h1r.ne'; linarith
    have hexp : Real.exp (-tStar / (1 + r ^ 2)) ≤ 1 / 2 := by
      have he := Real.exp_lt_exp.mpr
        (by rw [neg_div, Real.log_inv, neg_lt_neg_iff]; exact hdiv :
          -tStar / (1 + r ^ 2) < Real.log ((2 : ℝ)⁻¹))
      rw [Real.exp_log (by positivity)] at he; linarith
    nlinarith [mul_le_mul_of_nonneg_left hexp hr_pos.le]
  · rintro ⟨t₂, ht₂, hunif⟩
    let r : ℝ := max (2 * t₂ + 2) 2
    have hr_gt1 : 1 < r := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have h1le : 1 - t₂ / (1 + r ^ 2) ≤ Real.exp (-t₂ / (1 + r ^ 2)) := by
      rw [neg_div, sub_eq_add_neg]; linarith [Real.add_one_le_exp (-(t₂ / (1 + r ^ 2)))]
    have hmul : r * (1 - t₂ / (1 + r ^ 2)) ≤ β r t₂ := mul_le_mul_of_nonneg_left h1le hr_pos.le
    have hdiv_lt : r * t₂ / (1 + r ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ h1r zero_lt_two]; have := le_max_left (2 * t₂ + 2) 2; nlinarith
    have hsub_eq : r * (1 - t₂ / (1 + r ^ 2)) = r - r * t₂ / (1 + r ^ 2) := by ring
    linarith [hunif r hr_gt1]
  · intro t₂ ht₂
    let r : ℝ := max (3 * t₂ + 2) 2
    have hr_gt1 : 1 < r := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    refine ⟨r, hr_gt1, fun x hx ↦ ?_⟩
    have h2 : 3 * t₂ + 2 ≤ r := le_max_left _ _
    have hlarge : ∀ s ∈ Icc 0 t₂, 2 * t₂ + 1 ≤ x s := fun s hs ↦ by
      have habs := norm_image_sub_le_of_norm_deriv_right_le_segment
        (hx.continuousOn_Icc t₂) (fun u hu ↦ hx.hasDerivWithinAt_Ici hu.1)
        (C := 1 / 2) (fun u _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd (x u)) s hs
      rw [hx.apply_zero, sub_zero, Real.norm_eq_abs, abs_le] at habs; linarith [hs.2]
    have hsmall : ∀ s ∈ Ico 0 t₂, ‖f_a (x s)‖ ≤ 1 / (2 * t₂ + 1) := fun s hs ↦ by
      have hxs : 2 * t₂ + 1 ≤ x s := hlarge s ⟨hs.1, hs.2.le⟩
      have hden : 0 < 1 + (x s) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hden,
        div_le_div_iff₀ hden (by positivity), abs_of_pos (by linarith)]
      nlinarith
    have hstep2 := norm_image_sub_le_of_norm_deriv_right_le_segment
      (hx.continuousOn_Icc t₂) (fun u hu ↦ hx.hasDerivWithinAt_Ici hu.1)
      (C := 1 / (2 * t₂ + 1)) hsmall t₂ ⟨ht₂.le, le_rfl⟩
    rw [hx.apply_zero, sub_zero, Real.norm_eq_abs, abs_le] at hstep2
    have hfrac : 1 / (2 * t₂ + 1) * t₂ < 1 / 2 := by
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith [hstep2.1]

end Witnesses

end ODE
