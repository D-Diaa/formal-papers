module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Viscous Desnyansky–Novikov Dyadic Shell System and Leray–Hopf Solutions

This module develops the foundational theory (under standard Lean axioms) of the viscous
Desnyansky–Novikov dyadic
shell model of fluid turbulence on $[0, T]$:

1. **Interval Sobolev space $W_2^1(0, T)$ and $W_1^1$ integration by parts**: characterization
   `DyadicModel.MemW21` via $L^2((0, T])$ weak derivatives, continuity on $[0, T]$, vector-space
   closure, classical-$C^1$ criterion, and the Fubini $W_1^1$ product and quadratic rules.
2. **Dyadic integral solutions and Leray–Hopf energy inequality**: 1-based shell indexing
   ($u_0 \equiv 0$ on $[0, T]$), vector-field right-hand side `DyadicModel.dyadicRhs`, admissible
   data `DyadicModel.HasDyadicData`, integral solutions `DyadicModel.IsDyadicSolution`,
   Leray–Hopf solutions `DyadicModel.IsLerayHopfSolution`, mode-wise kinetic energy balance, and
   absolute-summability guards for both sides of the Leray–Hopf energy inequality.
3. **Duhamel integrating-factor formula, forward positivity, and standard Lean axioms
   base/obstruction cases**:
   explicit integrating-factor representation for unforced shells, forward nonnegativity
   conservation, global zero-data Leray–Hopf uniqueness across all $\beta \in \mathbb{R}$,
   boundary-condition obstructions, and a stationary forced Leray–Hopf witness.

## Main declarations

* `DyadicModel.MemW21`, `DyadicModel.MemW21.continuousOn`, `DyadicModel.MemW21.const`,
  `DyadicModel.MemW21.neg`, `DyadicModel.MemW21.add`, `DyadicModel.MemW21.sub`,
  `DyadicModel.MemW21.smul`, `DyadicModel.MemW21.of_continuousOn_hasDerivAt`
* `DyadicModel.integral_mul_add_mul_of_eq_integral`, `DyadicModel.sq_sub_sq_eq_two_mul_integral`
* `DyadicModel.dyadicRhs`, `DyadicModel.HasDyadicData`, `DyadicModel.IsDyadicSolution`,
  `DyadicModel.IsLerayHopfSolution`, `DyadicModel.IsDyadicSolution.energy_mode_identity`,
  `DyadicModel.summable_lerayHopf_lhs`, `DyadicModel.summable_lerayHopf_rhs`
* `DyadicModel.dyadic_positivity_formula`, `DyadicModel.dyadic_nonneg_of_initial_nonneg`,
  `DyadicModel.dyadic_nonneg_all`
* `DyadicModel.isLerayHopfSolution_zero`, `DyadicModel.zero_data_lerayHopf_unique`,
  `DyadicModel.not_isDyadicSolution_of_mode_zero_ne_zero`,
  `DyadicModel.exists_stationary_forced_lerayHopfSolution`
-/

@[expose] public section

namespace DyadicModel

open MeasureTheory Set Filter Topology

/-! ### Interval Sobolev space $W_2^1(0, T)$ and $W_1^1$ integration by parts -/

/-- A function $u : \mathbb{R} \to \mathbb{R}$ belongs to the interval Sobolev space $W_2^1(0, T)$
if there exists a weak derivative $w \in L^2((0, T])$ such that
$u(t) = u(0) + \int_0^t w(\tau)\,d\tau$ for every $t \in [0, T]$. -/
def MemW21 (u : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ w : ℝ → ℝ, MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) ∧
    ∀ t ∈ Set.Icc 0 T, u t = u 0 + ∫ τ in (0 : ℝ)..t, w τ

/-- Unfolding characterization of `MemW21`. -/
theorem memW21_def {u : ℝ → ℝ} {T : ℝ} :
    MemW21 u T ↔
      ∃ w : ℝ → ℝ, MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) ∧
        ∀ t ∈ Set.Icc 0 T, u t = u 0 + ∫ τ in (0 : ℝ)..t, w τ :=
  Iff.rfl

/-- Predicate characterization of `MemW21`. -/
theorem memW21_iff {u : ℝ → ℝ} {T : ℝ} :
    MemW21 u T ↔
      ∃ w : ℝ → ℝ, MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) ∧
        ∀ t ∈ Set.Icc 0 T, u t = u 0 + ∫ τ in (0 : ℝ)..t, w τ :=
  Iff.rfl

/-- Every function in $L^2((0, T])$ ($T \ge 0$) is interval-integrable on $[0, T]$. -/
theorem intervalIntegrable_of_memLp_two {w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable w MeasureTheory.volume 0 T := by
  have h1 : MemLp w 1 (volume.restrict (Ioc 0 T)) := hw.mono_exponent (by norm_num)
  rw [memLp_one_iff_integrable] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 h1

/-- For every $w \in L^2((0, T])$ ($T \ge 0$), $t \mapsto w(t)^2$ is interval-integrable on
$[0, T]$. -/
theorem intervalIntegrable_sq_of_memLp_two {w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable (fun t ↦ w t ^ 2) MeasureTheory.volume 0 T := by
  have hsq : Integrable (fun t ↦ w t ^ 2) (volume.restrict (Ioc 0 T)) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).1 hw
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hsq

/-- Every function in $W_2^1(0, T)$ is continuous on $[0, T]$. -/
theorem MemW21.continuousOn {u : ℝ → ℝ} {T : ℝ} (hu : MemW21 u T) :
    ContinuousOn u (Set.Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · rcases hu with ⟨w, hw, heq⟩
    have hint : IntervalIntegrable w volume 0 T := intervalIntegrable_of_memLp_two hT hw
    have hint_uIcc : IntegrableOn w (uIcc 0 T) volume := by
      rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hint
    have hprim : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, w τ) (Icc 0 T) := by
      simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    exact (continuousOn_const.add hprim).congr heq
  · rw [Icc_eq_empty hT]
    exact continuousOn_empty u

/-- Every constant function belongs to $W_2^1(0, T)$. -/
@[simp]
theorem MemW21.const (c T : ℝ) : MemW21 (fun _ ↦ c) T := by
  refine ⟨fun _ ↦ 0, MemLp.zero, fun t _ ↦ ?_⟩
  simp

/-- The zero function belongs to $W_2^1(0, T)$. -/
@[simp]
theorem memW21_zero (T : ℝ) : MemW21 0 T :=
  MemW21.const 0 T

/-- Negation preserves membership in $W_2^1(0, T)$. -/
theorem MemW21.neg {u : ℝ → ℝ} {T : ℝ} (hu : MemW21 u T) :
    MemW21 (fun t ↦ -u t) T := by
  rcases hu with ⟨w, hw, heq⟩
  refine ⟨fun t ↦ -w t, hw.neg, fun t ht ↦ ?_⟩
  dsimp only
  rw [heq t ht, intervalIntegral.integral_neg]
  ring

/-- Addition preserves membership in $W_2^1(0, T)$. -/
theorem MemW21.add {u v : ℝ → ℝ} {T : ℝ} (hu : MemW21 u T) (hv : MemW21 v T) :
    MemW21 (fun t ↦ u t + v t) T := by
  rcases hu with ⟨w₁, hw₁, heq₁⟩
  rcases hv with ⟨w₂, hw₂, heq₂⟩
  refine ⟨fun t ↦ w₁ t + w₂ t, hw₁.add hw₂, fun t ht ↦ ?_⟩
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have h1 : IntervalIntegrable w₁ volume 0 t :=
    (intervalIntegrable_of_memLp_two hT hw₁).mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rwa [uIcc_of_le hT]))
  have h2 : IntervalIntegrable w₂ volume 0 t :=
    (intervalIntegrable_of_memLp_two hT hw₂).mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rwa [uIcc_of_le hT]))
  dsimp only
  rw [heq₁ t ht, heq₂ t ht, intervalIntegral.integral_add h1 h2]
  ring

/-- Subtraction preserves membership in $W_2^1(0, T)$. -/
theorem MemW21.sub {u v : ℝ → ℝ} {T : ℝ} (hu : MemW21 u T) (hv : MemW21 v T) :
    MemW21 (fun t ↦ u t - v t) T := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Scalar multiplication preserves membership in $W_2^1(0, T)$. -/
theorem MemW21.smul {u : ℝ → ℝ} {T : ℝ} (hu : MemW21 u T) (c : ℝ) :
    MemW21 (fun t ↦ c * u t) T := by
  rcases hu with ⟨w, hw, heq⟩
  refine ⟨fun t ↦ c * w t, hw.const_mul c, fun t ht ↦ ?_⟩
  dsimp only
  rw [heq t ht, intervalIntegral.integral_const_mul]
  ring

/-- A function continuous on $[0, T]$ with classical derivative $w \in L^2((0, T])$ on $(0, T)$
belongs to $W_2^1(0, T)$. -/
theorem MemW21.of_continuousOn_hasDerivAt {u w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (w t) t)
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))) :
    MemW21 u T := by
  refine ⟨w, hw, fun t ht ↦ ?_⟩
  have hint : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_of_memLp_two hT hw).mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rwa [uIcc_of_le hT]))
  have hsub : ∫ τ in (0 : ℝ)..t, w τ = u t - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hcont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩) hint
  linarith

private lemma fubini_primitive_mul {a t : ℝ} (hat : a ≤ t) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IntervalIntegrable w₁ volume a t)
    (hw₂ : IntervalIntegrable w₂ volume a t) :
    (∫ τ in a..t, w₁ τ) * (∫ τ in a..t, w₂ τ) =
      (∫ τ in a..t, w₁ τ * ∫ s in a..τ, w₂ s) +
        (∫ τ in a..t, (∫ s in a..τ, w₁ s) * w₂ τ) := by
  set μ : Measure ℝ := volume.restrict (Ioc a t)
  have h1 : Integrable w₁ μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hw₁
  have h2 : Integrable w₂ μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hw₂
  have hprod : Integrable (fun p : ℝ × ℝ ↦ w₁ p.1 * w₂ p.2) (μ.prod μ) := h1.mul_prod h2
  set S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  set S₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
  set F₁ : ℝ × ℝ → ℝ := S₁.indicator (fun p ↦ w₁ p.1 * w₂ p.2)
  set F₂ : ℝ × ℝ → ℝ := S₂.indicator (fun p ↦ w₁ p.1 * w₂ p.2)
  have hF₁ : Integrable F₁ (μ.prod μ) := hprod.indicator hS₁
  have hF₂ : Integrable F₂ (μ.prod μ) := hprod.indicator hS₂
  have hsplit : (fun p : ℝ × ℝ ↦ w₁ p.1 * w₂ p.2) = fun p ↦ F₁ p + F₂ p := by
    ext ⟨x, y⟩
    simp only [F₁, F₂, S₁, S₂, Set.indicator, Set.mem_ofPred_eq]
    by_cases hxy : y ≤ x
    · simp [hxy, not_lt.2 hxy]
    · simp [hxy, lt_of_not_ge hxy]
  have hLHS : (∫ τ in a..t, w₁ τ) * (∫ τ in a..t, w₂ τ) =
      (∫ p, F₁ p ∂(μ.prod μ)) + (∫ p, F₂ p ∂(μ.prod μ)) := by
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    change (∫ τ, w₁ τ ∂μ) * (∫ s, w₂ s ∂μ) = _
    rw [← integral_prod_mul, hsplit, integral_add hF₁ hF₂]
  have hI₁ : ∫ p, F₁ p ∂(μ.prod μ) = ∫ τ in a..t, w₁ τ * ∫ s in a..τ, w₂ s := by
    rw [integral_prod F₁ hF₁, intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ ↦ ?_)
    have h_inner : ∫ s, F₁ (τ, s) ∂μ = w₁ τ * ∫ s in Ioc a τ, w₂ s := by
      have h_eq : (fun s ↦ F₁ (τ, s)) = (Iic τ).indicator (fun s ↦ w₁ τ * w₂ s) := by
        ext s
        simp only [F₁, S₁, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
      rw [h_eq, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioc_inter_Iic, min_eq_right hτ.2, integral_const_mul]
    rw [h_inner, intervalIntegral.integral_of_le (le_of_lt hτ.1)]
  have hI₂ : ∫ p, F₂ p ∂(μ.prod μ) = ∫ τ in a..t, (∫ s in a..τ, w₁ s) * w₂ τ := by
    rw [integral_prod F₂ hF₂, integral_integral_swap (f := fun x y ↦ F₂ (x, y)) hF₂,
      intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ?_)
    have h_inner : ∫ τ, F₂ (τ, s) ∂μ = (∫ τ in Ioc a s, w₁ τ) * w₂ s := by
      have h_eq : (fun τ ↦ F₂ (τ, s)) = (Iio s).indicator (fun τ ↦ w₁ τ * w₂ s) := by
        ext τ
        simp only [F₂, S₂, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio]
      rw [h_eq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm]
      have hinter : Ioc a t ∩ Iio s = Ioo a s := by
        ext τ
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, le_trans (le_of_lt h2) hs.2⟩, h2⟩⟩
      rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const]
    rw [h_inner, intervalIntegral.integral_of_le (le_of_lt hs.1)]
  rw [hLHS, hI₁, hI₂]

/-- General $W_1^1$ product rule (integration by parts) on $[a, b]$: if $u, v$ are primitives of
integrable functions $w_1, w_2$ on $[a, b]$, then
$u(t) v(t) - u(a) v(a) = \int_a^t (w_1(\tau) v(\tau) + u(\tau) w_2(\tau))\,d\tau$ for all
$t \in [a, b]$. -/
theorem integral_mul_add_mul_of_eq_integral {a b : ℝ} (hab : a ≤ b)
    {u v w₁ w₂ : ℝ → ℝ}
    (hw₁ : IntervalIntegrable w₁ MeasureTheory.volume a b)
    (hw₂ : IntervalIntegrable w₂ MeasureTheory.volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ τ in a..t, w₁ τ)
    (hv : ∀ t ∈ Set.Icc a b, v t = v a + ∫ τ in a..t, w₂ τ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u t * v t - u a * v a = ∫ τ in a..t, (w₁ τ * v τ + u τ * w₂ τ) := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
  have hw₁t : IntervalIntegrable w₁ volume a t := hw₁.mono_set hsub
  have hw₂t : IntervalIntegrable w₂ volume a t := hw₂.mono_set hsub
  have hw₁_uIcc : IntegrableOn w₁ (uIcc a t) volume := by
    rw [uIcc_of_le ht.1, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 hw₁t
  have hw₂_uIcc : IntegrableOn w₂ (uIcc a t) volume := by
    rw [uIcc_of_le ht.1, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 hw₂t
  have hA_cont : ContinuousOn (fun τ ↦ ∫ s in a..τ, w₁ s) (uIcc a t) :=
    intervalIntegral.continuousOn_primitive_interval hw₁_uIcc
  have hB_cont : ContinuousOn (fun τ ↦ ∫ s in a..τ, w₂ s) (uIcc a t) :=
    intervalIntegral.continuousOn_primitive_interval hw₂_uIcc
  have h1_int : IntervalIntegrable (fun τ ↦ w₁ τ * (v a + ∫ s in a..τ, w₂ s)) volume a t :=
    hw₁t.mul_continuousOn (continuousOn_const.add hB_cont)
  have h2_int : IntervalIntegrable (fun τ ↦ (u a + ∫ s in a..τ, w₁ s) * w₂ τ) volume a t :=
    hw₂t.continuousOn_mul (continuousOn_const.add hA_cont)
  have hcongr : ∫ τ in a..t, (w₁ τ * v τ + u τ * w₂ τ) =
      ∫ τ in a..t, (w₁ τ * (v a + ∫ s in a..τ, w₂ s) +
        (u a + ∫ s in a..τ, w₁ s) * w₂ τ) := by
    refine intervalIntegral.integral_congr (fun τ hτ ↦ ?_)
    rw [uIcc_of_le ht.1] at hτ
    have hτab : τ ∈ Icc a b := ⟨hτ.1, le_trans hτ.2 ht.2⟩
    rw [hu τ hτab, hv τ hτab]
  have hsplit1 : ∫ τ in a..t, w₁ τ * (v a + ∫ s in a..τ, w₂ s) =
      v a * (∫ τ in a..t, w₁ τ) + ∫ τ in a..t, w₁ τ * ∫ s in a..τ, w₂ s := by
    have hlin : (fun τ ↦ w₁ τ * (v a + ∫ s in a..τ, w₂ s)) =
        fun τ ↦ v a * w₁ τ + w₁ τ * ∫ s in a..τ, w₂ s := by
      ext τ; ring
    rw [hlin, intervalIntegral.integral_add (hw₁t.const_mul (v a)) (hw₁t.mul_continuousOn hB_cont),
      intervalIntegral.integral_const_mul]
  have hsplit2 : ∫ τ in a..t, (u a + ∫ s in a..τ, w₁ s) * w₂ τ =
      u a * (∫ τ in a..t, w₂ τ) + ∫ τ in a..t, (∫ s in a..τ, w₁ s) * w₂ τ := by
    have hlin : (fun τ ↦ (u a + ∫ s in a..τ, w₁ s) * w₂ τ) =
        fun τ ↦ u a * w₂ τ + (∫ s in a..τ, w₁ s) * w₂ τ := by
      ext τ; ring
    rw [hlin, intervalIntegral.integral_add (hw₂t.const_mul (u a)) (hw₂t.continuousOn_mul hA_cont),
      intervalIntegral.integral_const_mul]
  rw [hcongr, intervalIntegral.integral_add h1_int h2_int, hsplit1, hsplit2, hu t ht, hv t ht]
  have hfub := fubini_primitive_mul ht.1 hw₁t hw₂t
  linarith

/-- Quadratic $W_1^1$ identity: if $u$ is a primitive of an integrable function $w$ on $[a, b]$,
then $u(t)^2 - u(a)^2 = 2 \int_a^t u(\tau) w(\tau)\,d\tau$ for every $t \in [a, b]$. -/
theorem sq_sub_sq_eq_two_mul_integral {a b : ℝ} (hab : a ≤ b)
    {u w : ℝ → ℝ}
    (hw : IntervalIntegrable w MeasureTheory.volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ τ in a..t, w τ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u t ^ 2 - u a ^ 2 = 2 * ∫ τ in a..t, u τ * w τ := by
  have hprod := integral_mul_add_mul_of_eq_integral hab hw hw hu hu ht
  have hlin : (fun τ ↦ w τ * u τ + u τ * w τ) = fun τ ↦ 2 * (u τ * w τ) := by
    ext τ; ring
  rw [hlin, intervalIntegral.integral_const_mul] at hprod
  linarith [sq (u t), sq (u a)]

/-! ### Dyadic shell system and Leray–Hopf solutions -/

/-- The right-hand side of shell $n + 1$ ($n \in \mathbb{N}$) in the viscous dyadic system, using
1-based shell indexing where $u_0 \equiv 0$ on $[0, T]$. -/
noncomputable def dyadicRhs (lam beta : ℝ) (f : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  f (n + 1) t - lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t +
    lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n t ^ 2 -
    lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 1) t * u (n + 2) t

/-- Unfolding formula for `dyadicRhs`. -/
theorem dyadicRhs_def {lam beta : ℝ} {f u : ℕ → ℝ → ℝ} {n : ℕ} {t : ℝ} :
    dyadicRhs lam beta f u n t =
      f (n + 1) t - lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t +
        lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n t ^ 2 -
        lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 1) t * u (n + 2) t :=
  rfl

/-- Evaluating `dyadicRhs` on the identically zero shell trajectory yields the shell forcing. -/
@[simp]
theorem dyadicRhs_zero_trajectory (lam beta : ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicRhs lam beta f (fun _ _ ↦ 0) n t = f (n + 1) t := by
  simp [dyadicRhs]

/-- Evaluating `dyadicRhs` on `0 : ℕ → ℝ → ℝ` yields the shell forcing. -/
@[simp]
theorem dyadicRhs_zero_right (lam beta : ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicRhs lam beta f 0 n t = f (n + 1) t := by
  simp [dyadicRhs]

/-- Admissibility conditions on initial shell amplitudes $\{a_{n+1}\}_{n \ge 0} \in \ell^2$ and
forcing $\{f_{n+1}\}_{n \ge 0}$ with $f_{n+1} \in L^2((0, T])$ and
$\sum_{n=0}^\infty \lambda^{-2(n+1)} \int_0^T f_{n+1}(t)^2\,dt < \infty$. -/
def HasDyadicData (lam T : ℝ) (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  Summable (fun n : ℕ ↦ a (n + 1) ^ 2) ∧
    (∀ n : ℕ, MeasureTheory.MemLp (f (n + 1)) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 T))) ∧
    Summable (fun n : ℕ ↦ lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, f (n + 1) t ^ 2)

/-- Unfolding characterization of `HasDyadicData`. -/
theorem hasDyadicData_def {lam T : ℝ} {a : ℕ → ℝ} {f : ℕ → ℝ → ℝ} :
    HasDyadicData lam T a f ↔
      Summable (fun n : ℕ ↦ a (n + 1) ^ 2) ∧
        (∀ n : ℕ, MeasureTheory.MemLp (f (n + 1)) 2
          (MeasureTheory.volume.restrict (Set.Ioc 0 T))) ∧
        Summable (fun n : ℕ ↦
          lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, f (n + 1) t ^ 2) :=
  Iff.rfl

/-- Predicate characterization of `HasDyadicData`. -/
theorem hasDyadicData_iff {lam T : ℝ} {a : ℕ → ℝ} {f : ℕ → ℝ → ℝ} :
    HasDyadicData lam T a f ↔
      Summable (fun n : ℕ ↦ a (n + 1) ^ 2) ∧
        (∀ n : ℕ, MeasureTheory.MemLp (f (n + 1)) 2
          (MeasureTheory.volume.restrict (Set.Ioc 0 T))) ∧
        Summable (fun n : ℕ ↦
          lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, f (n + 1) t ^ 2) :=
  Iff.rfl

/-- Zero initial data and zero forcing satisfy `HasDyadicData` at every $(\lambda, T)$. -/
@[simp]
theorem hasDyadicData_zero (lam T : ℝ) :
    HasDyadicData lam T (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨by simp, fun _ ↦ MemLp.zero, by simp⟩

/-- A componentwise $W_2^1(0, T)$ integral solution of the viscous dyadic system with boundary
condition $u_0 \equiv 0$ on $[0, T]$ and initial values $u_{n+1}(0) = a_{n+1}$. -/
def IsDyadicSolution (lam beta T : ℝ) (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, u 0 t = 0) ∧
    (∀ n : ℕ, MemW21 (u (n + 1)) T) ∧
    (∀ n : ℕ, u (n + 1) 0 = a (n + 1)) ∧
    (∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      u (n + 1) t = a (n + 1) + ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta f u n τ)

/-- Unfolding characterization of `IsDyadicSolution`. -/
theorem isDyadicSolution_def {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ} :
    IsDyadicSolution lam beta T a f u ↔
      (∀ t ∈ Set.Icc 0 T, u 0 t = 0) ∧
        (∀ n : ℕ, MemW21 (u (n + 1)) T) ∧
        (∀ n : ℕ, u (n + 1) 0 = a (n + 1)) ∧
        (∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
          u (n + 1) t = a (n + 1) + ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta f u n τ) :=
  Iff.rfl

/-- Predicate characterization of `IsDyadicSolution`. -/
theorem isDyadicSolution_iff {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ} :
    IsDyadicSolution lam beta T a f u ↔
      (∀ t ∈ Set.Icc 0 T, u 0 t = 0) ∧
        (∀ n : ℕ, MemW21 (u (n + 1)) T) ∧
        (∀ n : ℕ, u (n + 1) 0 = a (n + 1)) ∧
        (∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
          u (n + 1) t = a (n + 1) + ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta f u n τ) :=
  Iff.rfl

/-- Every shell $u_k$ ($k \in \mathbb{N}$) of a dyadic solution is continuous on $[0, T]$. -/
theorem IsDyadicSolution.continuousOn {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a f u) : ∀ k : ℕ, ContinuousOn (u k) (Set.Icc 0 T)
  | 0 => continuousOn_const.congr hu.1
  | k + 1 => (hu.2.1 k).continuousOn

/-- For any unforced dyadic solution on $[0, T]$, every shell right-hand side is continuous on
$[0, T]$. -/
theorem IsDyadicSolution.continuousOn_dyadicRhs_zero {lam beta T : ℝ} {a : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u) (n : ℕ) :
    ContinuousOn (dyadicRhs lam beta (fun _ _ ↦ 0) u n) (Set.Icc 0 T) :=
  (((continuousOn_const.sub (continuousOn_const.mul (hu.continuousOn (n + 1)))).add
    (continuousOn_const.mul ((hu.continuousOn n).pow 2))).sub
    ((continuousOn_const.mul (hu.continuousOn (n + 1))).mul (hu.continuousOn (n + 2))))

/-- A Leray–Hopf solution of the viscous dyadic system: a componentwise $W_2^1(0, T)$ dyadic
solution with uniform-in-time $\ell^2$ kinetic energy bound, finite $L^2(0, T; H^1)$ enstrophy
dissipation, and satisfying the Leray–Hopf energy inequality for all $t \in [0, T]$. -/
def IsLerayHopfSolution (lam beta T : ℝ) (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  IsDyadicSolution lam beta T a f u ∧
    (∃ M : ℝ, ∀ t ∈ Set.Icc 0 T,
      Summable (fun n : ℕ ↦ u (n + 1) t ^ 2) ∧ ∑' n : ℕ, u (n + 1) t ^ 2 ≤ M) ∧
    Summable (fun n : ℕ ↦ lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2) ∧
    (∀ t ∈ Set.Icc 0 T,
      ∑' n : ℕ, (u (n + 1) t ^ 2 +
        2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) ≤
      ∑' n : ℕ, (a (n + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ))

/-- Unfolding characterization of `IsLerayHopfSolution`. -/
theorem isLerayHopfSolution_def {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ} :
    IsLerayHopfSolution lam beta T a f u ↔
      IsDyadicSolution lam beta T a f u ∧
        (∃ M : ℝ, ∀ t ∈ Set.Icc 0 T,
          Summable (fun n : ℕ ↦ u (n + 1) t ^ 2) ∧ ∑' n : ℕ, u (n + 1) t ^ 2 ≤ M) ∧
        Summable (fun n : ℕ ↦
          lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2) ∧
        (∀ t ∈ Set.Icc 0 T,
          ∑' n : ℕ, (u (n + 1) t ^ 2 +
            2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) ≤
          ∑' n : ℕ, (a (n + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ)) :=
  Iff.rfl

/-- Predicate characterization of `IsLerayHopfSolution`. -/
theorem isLerayHopfSolution_iff {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ} :
    IsLerayHopfSolution lam beta T a f u ↔
      IsDyadicSolution lam beta T a f u ∧
        (∃ M : ℝ, ∀ t ∈ Set.Icc 0 T,
          Summable (fun n : ℕ ↦ u (n + 1) t ^ 2) ∧ ∑' n : ℕ, u (n + 1) t ^ 2 ≤ M) ∧
        Summable (fun n : ℕ ↦
          lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2) ∧
        (∀ t ∈ Set.Icc 0 T,
          ∑' n : ℕ, (u (n + 1) t ^ 2 +
            2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) ≤
          ∑' n : ℕ, (a (n + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ)) :=
  Iff.rfl

private lemma intervalIntegrable_dyadicRhs {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a f u) (hT : 0 ≤ T) (n : ℕ)
    (hf : MemLp (f (n + 1)) 2 (volume.restrict (Ioc 0 T))) :
    IntervalIntegrable (dyadicRhs lam beta f u n) volume 0 T := by
  have hf_int : IntervalIntegrable (f (n + 1)) volume 0 T := intervalIntegrable_of_memLp_two hT hf
  have hc0 : ContinuousOn (u n) (Icc 0 T) := hu.continuousOn n
  have hc1 : ContinuousOn (u (n + 1)) (Icc 0 T) := hu.continuousOn (n + 1)
  have hc2 : ContinuousOn (u (n + 2)) (Icc 0 T) := hu.continuousOn (n + 2)
  have hcont : ContinuousOn (fun τ ↦
      -(lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ) +
        lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n τ ^ 2 -
        lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 1) τ * u (n + 2) τ) (Icc 0 T) :=
    (((continuousOn_const.mul hc1).neg).add (continuousOn_const.mul (hc0.pow 2))).sub
      ((continuousOn_const.mul hc1).mul hc2)
  have heq : dyadicRhs lam beta f u n = fun τ ↦
      f (n + 1) τ + (-(lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ) +
        lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n τ ^ 2 -
        lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 1) τ * u (n + 2) τ) := by
    ext τ; simp only [dyadicRhs]; ring
  rw [heq]
  exact hf_int.add (hcont.intervalIntegrable_of_Icc hT)

/-- Mode-wise kinetic energy balance for a dyadic solution on $[0, T]$: for every $n \in
\mathbb{N}$ with $f_{n+1} \in L^2((0, T])$ and every $t \in [0, T]$, multiplying shell $n + 1$ by
$2 u_{n+1}$ and integrating over $[0, t]$ equates kinetic energy, viscous dissipation, adjacent
cubic energy flux, initial energy, and external power. -/
theorem IsDyadicSolution.energy_mode_identity
    {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a f u) (hT : 0 ≤ T)
    (n : ℕ)
    (hf : MeasureTheory.MemLp (f (n + 1)) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u (n + 1) t ^ 2 +
      2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) -
      2 * lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u n τ ^ 2 * u (n + 1) τ) +
      2 * lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2 * u (n + 2) τ) =
    a (n + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ := by
  have hrhs_int : IntervalIntegrable (dyadicRhs lam beta f u n) volume 0 T :=
    intervalIntegrable_dyadicRhs hu hT n hf
  have hprim : ∀ s ∈ Icc 0 T,
      u (n + 1) s = u (n + 1) 0 + ∫ τ in (0 : ℝ)..s, dyadicRhs lam beta f u n τ := by
    intro s hs
    rw [hu.2.2.1 n]
    exact hu.2.2.2 n s hs
  have hsq := sq_sub_sq_eq_two_mul_integral hT hrhs_int hprim ht
  rw [hu.2.2.1 n] at hsq
  have hsub : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
  have hf_t : IntervalIntegrable (f (n + 1)) volume 0 t :=
    (intervalIntegrable_of_memLp_two hT hf).mono_set hsub
  have hc0 : ContinuousOn (u n) (Icc 0 t) := (hu.continuousOn n).mono (Icc_subset_Icc_right ht.2)
  have hc1 : ContinuousOn (u (n + 1)) (Icc 0 t) :=
    (hu.continuousOn (n + 1)).mono (Icc_subset_Icc_right ht.2)
  have hc2 : ContinuousOn (u (n + 2)) (Icc 0 t) :=
    (hu.continuousOn (n + 2)).mono (Icc_subset_Icc_right ht.2)
  have hfu : IntervalIntegrable (fun τ ↦ f (n + 1) τ * u (n + 1) τ) volume 0 t :=
    hf_t.mul_continuousOn (by rwa [uIcc_of_le ht.1])
  have hdiss : IntervalIntegrable
      (fun τ ↦ lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ ^ 2) volume 0 t :=
    (continuousOn_const.mul (hc1.pow 2)).intervalIntegrable_of_Icc ht.1
  have hflux1 : IntervalIntegrable
      (fun τ ↦ lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * (u n τ ^ 2 * u (n + 1) τ)) volume 0 t :=
    (continuousOn_const.mul ((hc0.pow 2).mul hc1)).intervalIntegrable_of_Icc ht.1
  have hflux2 : IntervalIntegrable
      (fun τ ↦ lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * (u (n + 1) τ ^ 2 * u (n + 2) τ)) volume 0 t :=
    (continuousOn_const.mul ((hc1.pow 2).mul hc2)).intervalIntegrable_of_Icc ht.1
  have hexpand : (fun τ ↦ u (n + 1) τ * dyadicRhs lam beta f u n τ) = fun τ ↦
      ((f (n + 1) τ * u (n + 1) τ -
        lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ ^ 2) +
        lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * (u n τ ^ 2 * u (n + 1) τ)) -
        lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * (u (n + 1) τ ^ 2 * u (n + 2) τ) := by
    ext τ; simp only [dyadicRhs]; ring
  rw [hexpand, intervalIntegral.integral_sub ((hfu.sub hdiss).add hflux1) hflux2,
    intervalIntegral.integral_add (hfu.sub hdiss) hflux1,
    intervalIntegral.integral_sub hfu hdiss,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hsq
  linarith

private lemma integral_nonneg_mono_right {g : ℝ → ℝ} {t T : ℝ}
    (ht : t ∈ Icc 0 T) (hg_int : IntervalIntegrable g volume 0 T)
    (hg_nonneg : ∀ τ ∈ Icc 0 T, 0 ≤ g τ) :
    ∫ τ in (0 : ℝ)..t, g τ ≤ ∫ τ in (0 : ℝ)..T, g τ := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have h1 : IntervalIntegrable g volume 0 t :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have h2 : IntervalIntegrable g volume t T :=
    hg_int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT]) right_mem_uIcc)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have htail : 0 ≤ ∫ τ in t..T, g τ :=
    intervalIntegral.integral_nonneg ht.2 (fun τ hτ ↦ hg_nonneg τ ⟨le_trans ht.1 hτ.1, hτ.2⟩)
  linarith

/-- Summability guard for the left-hand side of the Leray–Hopf energy inequality at any
$t \in [0, T]$. -/
theorem summable_lerayHopf_lhs {lam T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hl2 : Summable (fun n : ℕ ↦ u (n + 1) t ^ 2))
    (hh1 : Summable (fun n : ℕ ↦
      lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2)) :
    Summable (fun n : ℕ ↦
      u (n + 1) t ^ 2 +
        2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) := by
  have hdiss : Summable (fun n : ℕ ↦
      lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hh1
    · exact mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _)
        (intervalIntegral.integral_nonneg ht.1 (fun τ _ ↦ sq_nonneg _))
    · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hlam) _)
      exact integral_nonneg_mono_right ht ((hcont n).pow 2 |>.intervalIntegrable_of_Icc hT)
        (fun τ _ ↦ sq_nonneg _)
  simpa [mul_assoc] using hl2.add (hdiss.mul_left 2)

/-- Summability guard for the right-hand side of the Leray–Hopf energy inequality at any
$t \in [0, T]$. -/
theorem summable_lerayHopf_rhs {lam T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hdata : HasDyadicData lam T a f) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hh1 : Summable (fun n : ℕ ↦
      lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2)) :
    Summable (fun n : ℕ ↦
      a (n + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ) := by
  have hmaj : Summable (fun n : ℕ ↦
      (1 / 2 : ℝ) * (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, f (n + 1) τ ^ 2) +
        lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2))) :=
    (hdata.2.2.add hh1).mul_left (1 / 2)
  have hfu_summable : Summable (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    rw [Real.norm_eq_abs]
    have hsub : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
    have hf_sq_T : IntervalIntegrable (fun τ ↦ f (n + 1) τ ^ 2) volume 0 T :=
      intervalIntegrable_sq_of_memLp_two hT (hdata.2.1 n)
    have hu_sq_T : IntervalIntegrable (fun τ ↦ u (n + 1) τ ^ 2) volume 0 T :=
      ((hcont n).pow 2).intervalIntegrable_of_Icc hT
    have hf_t : IntervalIntegrable (f (n + 1)) volume 0 t :=
      (intervalIntegrable_of_memLp_two hT (hdata.2.1 n)).mono_set hsub
    have hfu_t : IntervalIntegrable (fun τ ↦ f (n + 1) τ * u (n + 1) τ) volume 0 t :=
      hf_t.mul_continuousOn
        ((hcont n).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
    set c : ℝ := lam ^ ((n + 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
    have hc_sq : c ^ 2 = lam ^ (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [sq, ← Real.rpow_add hlam, two_mul]
    have hc_inv_sq : c⁻¹ ^ 2 = lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [inv_pow, hc_sq, ← Real.rpow_neg (le_of_lt hlam), neg_mul]
    have hpoint : ∀ τ ∈ Icc 0 t,
        |f (n + 1) τ * u (n + 1) τ| ≤
          (1 / 2 : ℝ) * (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * f (n + 1) τ ^ 2 +
            lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ ^ 2) := by
      intro τ _
      have hne : c ≠ 0 := ne_of_gt hc_pos
      have hcross : c⁻¹ * |f (n + 1) τ| * (c * |u (n + 1) τ|) = |f (n + 1) τ * u (n + 1) τ| := by
        rw [abs_mul]; field_simp [hne]
      have h1 : (c⁻¹ * |f (n + 1) τ|) ^ 2 = lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * f (n + 1) τ ^ 2 := by
        rw [mul_pow, sq_abs, hc_inv_sq]
      have h2 : (c * |u (n + 1) τ|) ^ 2 = lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ ^ 2 := by
        rw [mul_pow, sq_abs, hc_sq]
      nlinarith [sq_nonneg (c⁻¹ * |f (n + 1) τ| - c * |u (n + 1) τ|),
        sq (c⁻¹ * |f (n + 1) τ| - c * |u (n + 1) τ|)]
    have hrhs_t : IntervalIntegrable (fun τ ↦
        (1 / 2 : ℝ) * (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * f (n + 1) τ ^ 2 +
          lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ ^ 2)) volume 0 t :=
      (((hf_sq_T.mono_set hsub).const_mul _).add ((hu_sq_T.mono_set hsub).const_mul _)).const_mul _
    calc |∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ|
        ≤ ∫ τ in (0 : ℝ)..t, |f (n + 1) τ * u (n + 1) τ| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ τ in (0 : ℝ)..t,
            (1 / 2 : ℝ) * (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * f (n + 1) τ ^ 2 +
              lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ ^ 2) :=
          intervalIntegral.integral_mono_on ht.1 hfu_t.abs hrhs_t hpoint
      _ = (1 / 2 : ℝ) * (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, f (n + 1) τ ^ 2) +
            lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add ((hf_sq_T.mono_set hsub).const_mul _)
              ((hu_sq_T.mono_set hsub).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ (1 / 2 : ℝ) * (lam ^ (-2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, f (n + 1) τ ^ 2) +
            lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · exact mul_le_mul_of_nonneg_left
              (integral_nonneg_mono_right ht hf_sq_T (fun _ _ ↦ sq_nonneg _))
              (Real.rpow_nonneg (le_of_lt hlam) _)
          · exact mul_le_mul_of_nonneg_left
              (integral_nonneg_mono_right ht hu_sq_T (fun _ _ ↦ sq_nonneg _))
              (Real.rpow_nonneg (le_of_lt hlam) _)
  exact hdata.1.add (hfu_summable.mul_left 2)

/-- For any Leray–Hopf solution with $\lambda > 0$ and $T \ge 0$, the series on the left-hand side
of the Leray–Hopf energy inequality is summable at every $t \in [0, T]$. -/
theorem IsLerayHopfSolution.summable_energy_lhs {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsLerayHopfSolution lam beta T a f u) (hlam : 0 < lam) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Summable (fun n : ℕ ↦
      u (n + 1) t ^ 2 +
        2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) := by
  rcases hu.2.1 with ⟨_, hM⟩
  exact summable_lerayHopf_lhs hlam hT (fun n ↦ hu.1.continuousOn (n + 1)) ht (hM t ht).1 hu.2.2.1

/-- For any Leray–Hopf solution with admissible data, $\lambda > 0$, and $T \ge 0$, the series on
the right-hand side of the Leray–Hopf energy inequality is summable at every $t \in [0, T]$. -/
theorem IsLerayHopfSolution.summable_energy_rhs {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsLerayHopfSolution lam beta T a f u) (hdata : HasDyadicData lam T a f)
    (hlam : 0 < lam) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Summable (fun n : ℕ ↦
      a (n + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, f (n + 1) τ * u (n + 1) τ) :=
  summable_lerayHopf_rhs hdata hlam hT (fun n ↦ hu.1.continuousOn (n + 1)) ht hu.2.2.1

/-! ### Duhamel integrating-factor formula and forward positivity -/

/-- Explicit Duhamel integrating-factor formula for an unforced shell ($f_{n+1} \equiv 0$ on
$[0, T]$) of a dyadic solution. -/
theorem dyadic_positivity_formula {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a f u) (n : ℕ)
    (hf : ∀ τ ∈ Set.Icc 0 T, f (n + 1) τ = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc t₀ T) :
    u (n + 1) t =
      u (n + 1) t₀ *
        Real.exp (-∫ σ in t₀..t,
          (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 2) σ)) +
      ∫ s in t₀..t,
        Real.exp (-∫ σ in s..t,
          (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 2) σ)) *
        (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2) := by
  have hT : 0 ≤ T := le_trans ht₀.1 ht₀.2
  have ht₀T : t₀ ≤ T := ht₀.2
  set p : ℝ → ℝ := fun σ ↦
    lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 2) σ
  set P : ℝ → ℝ := fun s ↦ ∫ σ in t₀..s, p σ
  set E : ℝ → ℝ := fun s ↦ Real.exp (P s)
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (hu.continuousOn (n + 2)))
  have hp_cont_sub : ContinuousOn p (Icc t₀ T) := hp_cont.mono (Icc_subset_Icc_left ht₀.1)
  have hp_int_sub : IntervalIntegrable p volume t₀ T := hp_cont_sub.intervalIntegrable_of_Icc ht₀T
  have hP_cont : ContinuousOn P (Icc t₀ T) := by
    have hp_uIcc : IntegrableOn p (uIcc t₀ T) volume := by
      rw [uIcc_of_le ht₀T, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀T).1 hp_int_sub
    simpa [P, uIcc_of_le ht₀T] using intervalIntegral.continuousOn_primitive_interval hp_uIcc
  have hE_cont : ContinuousOn E (Icc t₀ T) := Real.continuous_exp.comp_continuousOn hP_cont
  have hEp_int : IntervalIntegrable (fun τ ↦ E τ * p τ) volume t₀ T :=
    (hE_cont.mul hp_cont_sub).intervalIntegrable_of_Icc ht₀T
  have hE_deriv : ∀ s ∈ Ioo t₀ T, HasDerivAt E (E s * p s) s := by
    intro s hs
    have hP_deriv : HasDerivAt P (p s) s := by
      have hp_int_s : IntervalIntegrable p volume t₀ s :=
        hp_int_sub.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le ht₀T]; exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
      have hp_sc : StronglyMeasurableAtFilter p (𝓝 s) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hp_cont_sub.mono Ioo_subset_Icc_self) s hs
      exact intervalIntegral.integral_hasDerivAt_right hp_int_s hp_sc
        (hp_cont_sub.continuousAt (Icc_mem_nhds hs.1 hs.2))
    exact hP_deriv.exp
  have hE_prim : ∀ s ∈ Icc t₀ T, E s = E t₀ + ∫ τ in t₀..s, E τ * p τ := by
    intro s hs
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hE_cont.mono (Icc_subset_Icc_right hs.2))
      (fun x hx ↦ hE_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩)
      (hEp_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀T])))
    linarith
  have hrhs_cont : ContinuousOn (dyadicRhs lam beta f u n) (Icc 0 T) := by
    have hcont0 : ContinuousOn (fun τ ↦
        -(lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * u (n + 1) τ) +
          lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n τ ^ 2 -
          lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 1) τ * u (n + 2) τ) (Icc 0 T) :=
      (((continuousOn_const.mul (hu.continuousOn (n + 1))).neg).add
        (continuousOn_const.mul ((hu.continuousOn n).pow 2))).sub
        ((continuousOn_const.mul (hu.continuousOn (n + 1))).mul (hu.continuousOn (n + 2)))
    refine hcont0.congr (fun τ hτ ↦ ?_)
    simp only [dyadicRhs, hf τ hτ]; ring
  have hrhs_int : IntervalIntegrable (dyadicRhs lam beta f u n) volume 0 T :=
    hrhs_cont.intervalIntegrable_of_Icc hT
  have hrhs_int_sub : IntervalIntegrable (dyadicRhs lam beta f u n) volume t₀ T :=
    hrhs_int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT]) right_mem_uIcc)
  have hu_prim : ∀ s ∈ Icc t₀ T,
      u (n + 1) s = u (n + 1) t₀ + ∫ τ in t₀..s, dyadicRhs lam beta f u n τ := by
    intro s hs
    have hs0T : s ∈ Icc 0 T := ⟨le_trans ht₀.1 hs.1, hs.2⟩
    have h1 : IntervalIntegrable (dyadicRhs lam beta f u n) volume 0 t₀ :=
      hrhs_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
    have h2 : IntervalIntegrable (dyadicRhs lam beta f u n) volume t₀ s :=
      hrhs_int_sub.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀T]))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith [hu.2.2.2 n s hs0T, hu.2.2.2 n t₀ ht₀]
  have hprod := integral_mul_add_mul_of_eq_integral ht₀T hrhs_int_sub hEp_int hu_prim hE_prim ht
  have hEt₀ : E t₀ = 1 := by simp [E, P]
  rw [hEt₀, mul_one] at hprod
  have hcancel : ∫ τ in t₀..t, (dyadicRhs lam beta f u n τ * E τ + u (n + 1) τ * (E τ * p τ)) =
      ∫ τ in t₀..t, E τ * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n τ ^ 2) := by
    refine intervalIntegral.integral_congr (fun τ hτ ↦ ?_)
    rw [uIcc_of_le ht.1] at hτ
    have hτ0T : τ ∈ Icc 0 T := ⟨le_trans ht₀.1 hτ.1, le_trans hτ.2 ht.2⟩
    simp only [dyadicRhs, p, hf τ hτ0T]; ring
  rw [hcancel] at hprod
  have hmul : u (n + 1) t =
      Real.exp (-P t) * (u (n + 1) t₀ +
        ∫ τ in t₀..t, E τ * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n τ ^ 2)) := by
    have hstep : u (n + 1) t * E t =
        u (n + 1) t₀ + ∫ τ in t₀..t, E τ * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n τ ^ 2) := by
      linarith
    have hinv : Real.exp (-P t) * E t = 1 := by
      simp only [E, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc u (n + 1) t = (Real.exp (-P t) * E t) * u (n + 1) t := by rw [hinv, one_mul]
      _ = Real.exp (-P t) * (u (n + 1) t * E t) := by ring
      _ = _ := by rw [hstep]
  rw [hmul, mul_add, mul_comm (Real.exp (-P t)) (u (n + 1) t₀),
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
  rw [uIcc_of_le ht.1] at hs
  have hp_t₀s : IntervalIntegrable p volume t₀ s :=
    hp_int_sub.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le ht₀T]; exact ⟨hs.1, le_trans hs.2 ht.2⟩))
  have hp_st : IntervalIntegrable p volume s t :=
    hp_int_sub.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le ht₀T]; exact ⟨hs.1, le_trans hs.2 ht.2⟩)
      (by rwa [uIcc_of_le ht₀T]))
  have hPsplit : P s + ∫ σ in s..t, p σ = P t :=
    intervalIntegral.integral_add_adjacent_intervals hp_t₀s hp_st
  have hexp : Real.exp (-P t) * E s = Real.exp (-∫ σ in s..t, p σ) := by
    simp only [E, ← Real.exp_add]; congr 1; linarith
  rw [← mul_assoc, hexp]

/-- Forward positivity conservation for an unforced shell ($f_{n+1} \equiv 0$ on $[0, T]$) of a
dyadic solution with $\lambda \ge 0$. -/
theorem dyadic_nonneg_of_initial_nonneg {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a f u) (hlam : 0 ≤ lam) (n : ℕ)
    (hf : ∀ τ ∈ Set.Icc 0 T, f (n + 1) τ = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc t₀ T)
    (hinit : 0 ≤ u (n + 1) t₀) :
    0 ≤ u (n + 1) t := by
  rw [dyadic_positivity_formula hu n hf ht₀ ht]
  refine add_nonneg (mul_nonneg hinit (le_of_lt (Real.exp_pos _))) ?_
  refine intervalIntegral.integral_nonneg ht.1 (fun s _ ↦ ?_)
  exact mul_nonneg (le_of_lt (Real.exp_pos _))
    (mul_nonneg (Real.rpow_nonneg hlam _) (sq_nonneg _))

/-- Global nonnegativity across all shells $k \in \mathbb{N}$ on $[0, T]$ for any unforced dyadic
solution with $\lambda \ge 0$ and $a_{n+1} \ge 0$. -/
theorem dyadic_nonneg_all {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u) (hlam : 0 ≤ lam)
    (ha : ∀ n : ℕ, 0 ≤ a (n + 1)) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, 0 ≤ u k t
  | 0, t, ht => by rw [hu.1 t ht]
  | n + 1, t, ht => by
      have hT : 0 ≤ T := le_trans ht.1 ht.2
      exact dyadic_nonneg_of_initial_nonneg hu hlam n (fun _ _ ↦ rfl)
        ⟨le_rfl, hT⟩ ⟨ht.1, ht.2⟩ (by rw [hu.2.2.1 n]; exact ha n)

/-! ### Base cases (under standard Lean axioms), stationary forced witnesses, and boundary
  obstructions -/

/-- The identically zero trajectory is a dyadic solution on $[0, T]$ for zero initial data and
zero forcing at every $(\lambda, \beta, T)$. -/
@[simp]
theorem isDyadicSolution_zero (lam beta T : ℝ) :
    IsDyadicSolution lam beta T (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ MemW21.const 0 T, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- The identically zero trajectory is a Leray–Hopf solution on $[0, T]$ for zero initial data and
zero forcing at every $(\lambda, \beta, T)$. -/
@[simp]
theorem isLerayHopfSolution_zero (lam beta T : ℝ) :
    IsLerayHopfSolution lam beta T (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨isDyadicSolution_zero lam beta T, ⟨0, fun _ _ ↦ ⟨by simp, by simp⟩⟩, by simp, fun _ _ ↦ by simp⟩

/-- Unconditional standard Lean axioms uniqueness for zero data across all $\beta \in \mathbb{R}$:
  if
$\lambda > 0$ and $T \ge 0$, any Leray–Hopf solution on $[0, T]$ with $a \equiv 0$ and $f \equiv 0$
vanishes identically on $[0, T]$. -/
theorem zero_data_lerayHopf_unique {lam beta T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T)
    (hu : IsLerayHopfSolution lam beta T (fun _ ↦ 0) (fun _ _ ↦ 0) u) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, u k t = 0
  | 0, t, ht => hu.1.1 t ht
  | n + 1, t, ht => by
      have hsum := hu.summable_energy_lhs hlam hT ht
      have hnonneg : ∀ m : ℕ, 0 ≤ u (m + 1) t ^ 2 +
          2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2 := by
        intro m
        refine add_nonneg (sq_nonneg _) (mul_nonneg ?_ ?_)
        · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hlam) _)
        · exact intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ sq_nonneg _)
      have hterm_le : u (n + 1) t ^ 2 +
          2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2) ≤ 0 := by
        calc u (n + 1) t ^ 2 +
              2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2)
            ≤ ∑' m : ℕ, (u (m + 1) t ^ 2 +
                2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2) :=
              hsum.le_tsum n (fun m _ ↦ hnonneg m)
          _ ≤ ∑' m : ℕ, ((0 : ℝ) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, 0 * u (m + 1) τ) :=
              hu.2.2.2 t ht
          _ = 0 := by simp
      have hdiss_nonneg :
          0 ≤ 2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2 := by
        refine mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hlam) _)) ?_
        exact intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ sq_nonneg _)
      have hsq_zero : u (n + 1) t ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hsq_zero

/-- Boundary-condition obstruction: any trajectory with $v_0(0) \ne 0$ fails to be a dyadic
solution (and hence fails to be a Leray–Hopf solution) on $[0, T]$ whenever $T \ge 0$. -/
theorem not_isDyadicSolution_of_mode_zero_ne_zero {lam beta T : ℝ} {a : ℕ → ℝ}
    {f v : ℕ → ℝ → ℝ} (hT : 0 ≤ T) (hv0 : v 0 0 ≠ 0) :
    ¬ IsDyadicSolution lam beta T a f v :=
  fun h ↦ hv0 (h.1 0 ⟨le_rfl, hT⟩)

/-- Nontrivial stationary forced Leray–Hopf witness valid for all $\lambda > 0$, $\beta \in
\mathbb{R}$, and $T \ge 0$: the stationary mode-$1$ profile $u_1 \equiv 1$, $u_k \equiv 0$
($k \ne 1$) with $f_1 \equiv \lambda^2$, $f_2 \equiv -\lambda^{2\beta}$ is an admissible,
nonvanishing Leray–Hopf solution on $[0, T]$. -/
theorem exists_stationary_forced_lerayHopfSolution {lam beta T : ℝ} (hlam : 0 < lam)
    (hT : 0 ≤ T) :
    ∃ (a : ℕ → ℝ) (f u : ℕ → ℝ → ℝ),
      HasDyadicData lam T a f ∧ IsLerayHopfSolution lam beta T a f u ∧ u 1 0 = 1 ∧
        0 < ∑' n : ℕ, (u (n + 1) T ^ 2 +
          2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2) := by
  set a : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  set f : ℕ → ℝ → ℝ := fun k _ ↦
    if k = 1 then lam ^ (2 : ℝ) else if k = 2 then -(lam ^ (beta * 2)) else 0
  set u : ℕ → ℝ → ℝ := fun k _ ↦ if k = 1 then 1 else 0
  refine ⟨a, f, u, ?_, ?_, by simp [u], ?_⟩
  · refine ⟨?_, fun _ ↦ memLp_const _, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) (fun n hn ↦ ?_)
      simp only [Finset.mem_singleton] at hn; simp [a, hn]
    · refine summable_of_ne_finset_zero (s := {0, 1}) (fun n hn ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have h2 : n + 1 ≠ 2 := by omega
      simp [f, hn.1, h2]
  · have hrhs : ∀ n : ℕ, ∀ τ : ℝ, dyadicRhs lam beta f u n τ = 0 := by
      intro n τ
      match n with
      | 0 =>
        simp only [dyadicRhs, f, u]; norm_num
      | 1 =>
        simp only [dyadicRhs, f, u]; norm_num
      | k + 2 =>
        have h2 : k + 2 + 1 ≠ 2 := by omega
        have h3 : k + 2 ≠ 1 := by omega
        have h4 : k + 2 + 2 ≠ 1 := by omega
        simp [dyadicRhs, f, u, h2, h3, h4]
    have hsol : IsDyadicSolution lam beta T a f u := by
      refine ⟨fun _ _ ↦ by simp [u], fun _ ↦ MemW21.const _ T, fun _ ↦ rfl, fun n t _ ↦ ?_⟩
      simp [u, a, hrhs]
    refine ⟨hsol, ⟨1, fun t _ ↦ ?_⟩, ?_, fun t _ ↦ ?_⟩
    · have hsum : Summable (fun n : ℕ ↦ u (n + 1) t ^ 2) := by
        refine summable_of_ne_finset_zero (s := {0}) (fun n hn ↦ ?_)
        simp only [Finset.mem_singleton] at hn; simp [u, hn]
      refine ⟨hsum, ?_⟩
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [u, hn])]; simp [u]
    · refine summable_of_ne_finset_zero (s := {0}) (fun n hn ↦ ?_)
      simp only [Finset.mem_singleton] at hn; simp [u, hn]
    · rw [tsum_eq_single 0 (fun n hn ↦ by simp [u, hn]),
        tsum_eq_single 0 (fun n hn ↦ by simp [a, u, hn])]
      simp only [u, a, f, zero_add, Nat.cast_one, mul_one, ↓reduceIte, one_pow,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      linarith
  · rw [tsum_eq_single 0 (fun n hn ↦ by simp [u, hn])]
    simp only [u, zero_add, Nat.cast_one, mul_one, ↓reduceIte, one_pow,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpow : 0 < lam ^ (2 : ℝ) := Real.rpow_pos_of_pos hlam 2
    linarith [mul_nonneg (le_of_lt hpow) hT]

/-- Positive witness for $W_2^1(0, 1)$: the identity function belongs to $W_2^1(0, 1)$. -/
theorem exists_memW21 : ∃ u : ℝ → ℝ, MemW21 u 1 := by
  refine ⟨fun t ↦ t, fun _ ↦ 1, memLp_const (1 : ℝ), fun t _ ↦ ?_⟩
  simp

/-- Negative witness for $W_2^1(0, 1)$: a function with a jump discontinuity at $0$ does not
belong to $W_2^1(0, 1)$. -/
theorem exists_not_memW21 : ∃ u : ℝ → ℝ, ¬ MemW21 u 1 := by
  refine ⟨fun t ↦ if t = 0 then 0 else 1, fun h ↦ ?_⟩
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) (Icc 0 1) 0 :=
    h.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have h0 : Tendsto (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) (𝓝[Ioo 0 1] 0) (𝓝 0) := by
    have hsub : 𝓝[Ioo (0 : ℝ) 1] 0 ≤ 𝓝[Icc (0 : ℝ) 1] 0 := nhdsWithin_mono 0 Ioo_subset_Icc_self
    simpa using hcont.tendsto.mono_left hsub
  have h1 : Tendsto (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) (𝓝[Ioo 0 1] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ne_of_gt ht.1]
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact nhdsGT_neBot 0
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at h01

end DyadicModel

end
