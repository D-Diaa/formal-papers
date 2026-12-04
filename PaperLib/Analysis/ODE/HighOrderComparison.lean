/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# High-Order Scalar ODE Solution Predicates, Companion Systems, and Strict Comparison

Differential and integral solution predicates, first-order companion vector fields, and strict
comparison theorems on `[t₀, a]` for `n`-th order scalar ODEs
$x^{(n)}(t) = F(t, x(t), x'(t), \dots, x^{(n-1)}(t))$ ($n \ge 1$):

1. **Differential and integral solution predicates**: `ODE.companionVec`, `ODE.IsHighOrderODESolOn`,
   `ODE.IsHighOrderIntegralSolOn`, global `ContDiff` specialization, and bidirectional equivalence
   (`ODE.IsHighOrderODESolOn.to_isHighOrderIntegralSolOn`,
   `ODE.IsHighOrderIntegralSolOn.to_isHighOrderODESolOn`).
2. **Companion first-order vector field**: `ODE.companionField`,
   `ODE.isHighOrderODESolOn_companionVec_derivWithin`,
   and `ODE.isHighOrderODESolOn_of_companionField`.
3. **Strict `n`-th order comparison**: `ODE.highOrder_strict_comparison` (`f < g` and monotonicity
   in coordinates `0, ..., n - 2`) and `ODE.highOrder_strict_comparison_integral` (uniform strict
   separation `f + c ≤ g` for Carathéodory integral subsolutions).

## Main declarations

* `ODE.companionVec`, `ODE.companionVec_def`, `ODE.companionVec_apply`,
  `ODE.continuousOn_companionVec`, `ODE.iteratedDerivWithin_Icc_eq_iteratedDeriv`,
  `ODE.companionVec_Icc_eq_iteratedDeriv`.
* `ODE.IsHighOrderODESolOn`, `ODE.isHighOrderODESolOn_def`, `ODE.isHighOrderODESolOn_iff`,
  `ODE.isHighOrderODESolOn_of_contDiff`.
* `ODE.IsHighOrderIntegralSolOn`, `ODE.isHighOrderIntegralSolOn_def`,
  `ODE.isHighOrderIntegralSolOn_iff`, `ODE.IsHighOrderODESolOn.to_isHighOrderIntegralSolOn`,
  `ODE.IsHighOrderIntegralSolOn.to_isHighOrderODESolOn`.
* `ODE.companionField`, `ODE.companionField_def`, `ODE.companionField_apply`,
  `ODE.isHighOrderODESolOn_companionVec_derivWithin`, `ODE.isHighOrderODESolOn_of_companionField`.
* `ODE.highOrder_strict_comparison`, `ODE.highOrder_strict_comparison_integral`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

/-! ## 1. Companion Vector and High-Order Solution Predicates -/

section SolutionPredicates

/-- Companion state vector `(x(t), x'(t), ..., x^{(n-1)}(t))` within a set `I`. -/
@[expose] def companionVec (n : ℕ) (x : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ iteratedDerivWithin i.1 x I t

/-- Defining formula for `ODE.companionVec`. -/
theorem companionVec_def (n : ℕ) (x : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    companionVec n x I t = fun i ↦ iteratedDerivWithin i.1 x I t := rfl

@[simp, grind =]
theorem companionVec_apply (n : ℕ) (x : ℝ → ℝ) (I : Set ℝ) (t : ℝ) (i : Fin n) :
    companionVec n x I t i = iteratedDerivWithin i.1 x I t := rfl

/-- On `[t₀, a]` with `t₀ < a`, a `C^{n-1}` function has continuous companion state vector. -/
theorem continuousOn_companionVec {n : ℕ} {x : ℝ → ℝ} {t₀ a : ℝ} (hta : t₀ < a)
    (hx : ContDiffOn ℝ (n - 1 : ℕ) x (Icc t₀ a)) :
    ContinuousOn (companionVec n x (Icc t₀ a)) (Icc t₀ a) :=
  continuousOn_pi.mpr fun i ↦
    hx.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.le_sub_one_of_lt i.2))
      (uniqueDiffOn_Icc hta)

/-- For `t₀ < a` and `x ∈ C^n(ℝ)`, iterated derivatives within `[t₀, a]` of order `k ≤ n` agree
with global iterated derivatives on `[t₀, a]`. -/
theorem iteratedDerivWithin_Icc_eq_iteratedDeriv {n k : ℕ} {x : ℝ → ℝ} {t₀ a t : ℝ}
    (hta : t₀ < a) (hx : ContDiff ℝ n x) (hk : k ≤ n) (ht : t ∈ Icc t₀ a) :
    iteratedDerivWithin k x (Icc t₀ a) t = iteratedDeriv k x t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hta)
    (hx.contDiffAt.of_le (Nat.cast_le.mpr hk)) ht

/-- For `t₀ < a` and `x ∈ C^n(ℝ)`, `ODE.companionVec n x (Icc t₀ a) t` agrees coordinatewise with
`iteratedDeriv i.1 x t` on `[t₀, a]`. -/
theorem companionVec_Icc_eq_iteratedDeriv {n : ℕ} {x : ℝ → ℝ} {t₀ a t : ℝ} (hta : t₀ < a)
    (hx : ContDiff ℝ n x) (ht : t ∈ Icc t₀ a) :
    companionVec n x (Icc t₀ a) t = fun i : Fin n ↦ iteratedDeriv i.1 x t :=
  funext fun i ↦ iteratedDerivWithin_Icc_eq_iteratedDeriv hta hx i.2.le ht

/-- Classical `C^n` solution predicate on `[t₀, a]` for
`x^{(n)}(t) = F(t, x(t), ..., x^{(n-1)}(t))` with initial jet `y₀` at `t₀`. -/
@[expose] def IsHighOrderODESolOn (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t₀ a : ℝ) (y₀ : Fin n → ℝ)
    (x : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n x (Icc t₀ a) ∧
    (∀ i : Fin n, iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i) ∧
    ∀ t ∈ Icc t₀ a, iteratedDerivWithin n x (Icc t₀ a) t = F t (companionVec n x (Icc t₀ a) t)

/-- Defining formula for `ODE.IsHighOrderODESolOn`. -/
theorem isHighOrderODESolOn_def (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t₀ a : ℝ)
    (y₀ : Fin n → ℝ) (x : ℝ → ℝ) :
    IsHighOrderODESolOn n F t₀ a y₀ x =
      (ContDiffOn ℝ n x (Icc t₀ a) ∧
        (∀ i : Fin n, iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i) ∧
        ∀ t ∈ Icc t₀ a,
          iteratedDerivWithin n x (Icc t₀ a) t = F t (companionVec n x (Icc t₀ a) t)) := rfl

@[simp, grind =]
theorem isHighOrderODESolOn_iff (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t₀ a : ℝ)
    (y₀ : Fin n → ℝ) (x : ℝ → ℝ) :
    IsHighOrderODESolOn n F t₀ a y₀ x ↔
      ContDiffOn ℝ n x (Icc t₀ a) ∧
        (∀ i : Fin n, iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i) ∧
        ∀ t ∈ Icc t₀ a,
          iteratedDerivWithin n x (Icc t₀ a) t = F t (companionVec n x (Icc t₀ a) t) := Iff.rfl

theorem IsHighOrderODESolOn.contDiffOn {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderODESolOn n F t₀ a y₀ x) :
    ContDiffOn ℝ n x (Icc t₀ a) := hx.1

theorem IsHighOrderODESolOn.init {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderODESolOn n F t₀ a y₀ x) (i : Fin n) :
    iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i := hx.2.1 i

theorem IsHighOrderODESolOn.companionVec_init {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderODESolOn n F t₀ a y₀ x) :
    companionVec n x (Icc t₀ a) t₀ = y₀ := funext hx.2.1

theorem IsHighOrderODESolOn.deriv_eq {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderODESolOn n F t₀ a y₀ x)
    {t : ℝ} (ht : t ∈ Icc t₀ a) :
    iteratedDerivWithin n x (Icc t₀ a) t = F t (companionVec n x (Icc t₀ a) t) := hx.2.2 t ht

/-- Global `C^n` scalar functions solving `iteratedDeriv n x t = F t (fun i ↦ iteratedDeriv i x t)`
on `[t₀, a]` with `t₀ < a` satisfy `ODE.IsHighOrderODESolOn`. -/
theorem isHighOrderODESolOn_of_contDiff {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hta : t₀ < a) (hx : ContDiff ℝ n x)
    (hinit : ∀ i : Fin n, iteratedDeriv i.1 x t₀ = y₀ i)
    (hode : ∀ t ∈ Icc t₀ a, iteratedDeriv n x t = F t (fun i : Fin n ↦ iteratedDeriv i.1 x t)) :
    IsHighOrderODESolOn n F t₀ a y₀ x := by
  refine ⟨hx.contDiffOn, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hta hx i.2.le (left_mem_Icc.mpr hta.le)]
    exact hinit i
  · rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hta hx le_rfl ht,
      companionVec_Icc_eq_iteratedDeriv hta hx ht]
    exact hode t ht

/-- Carathéodory / integral solution predicate on `[t₀, a]` for `n`-th order scalar ODEs (`n ≥ 1`):
`x` is `C^{n-1}` on `[t₀, a]`, matches `y₀` at `t₀`, and `x^{(n-1)}` satisfies the interval
integral equation `x^{(n-1)}(t) = y₀ (n - 1) + ∫ s in t₀..t, F s (companionVec n x (Icc t₀ a) s)`.
-/
@[expose] def IsHighOrderIntegralSolOn (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t₀ a : ℝ)
    (y₀ : Fin n → ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ hn : 0 < n, ContDiffOn ℝ (n - 1 : ℕ) x (Icc t₀ a) ∧
    (∀ i : Fin n, iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i) ∧
    ∀ t ∈ Icc t₀ a,
      IntervalIntegrable (fun s ↦ F s (companionVec n x (Icc t₀ a) s)) volume t₀ t ∧
        iteratedDerivWithin (n - 1) x (Icc t₀ a) t =
          y₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ +
            ∫ s in t₀..t, F s (companionVec n x (Icc t₀ a) s)

/-- Defining formula for `ODE.IsHighOrderIntegralSolOn`. -/
theorem isHighOrderIntegralSolOn_def (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t₀ a : ℝ)
    (y₀ : Fin n → ℝ) (x : ℝ → ℝ) :
    IsHighOrderIntegralSolOn n F t₀ a y₀ x =
      (∃ hn : 0 < n, ContDiffOn ℝ (n - 1 : ℕ) x (Icc t₀ a) ∧
        (∀ i : Fin n, iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i) ∧
        ∀ t ∈ Icc t₀ a,
          IntervalIntegrable (fun s ↦ F s (companionVec n x (Icc t₀ a) s)) volume t₀ t ∧
            iteratedDerivWithin (n - 1) x (Icc t₀ a) t =
              y₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ +
                ∫ s in t₀..t, F s (companionVec n x (Icc t₀ a) s)) := rfl

@[simp, grind =]
theorem isHighOrderIntegralSolOn_iff (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t₀ a : ℝ)
    (y₀ : Fin n → ℝ) (x : ℝ → ℝ) :
    IsHighOrderIntegralSolOn n F t₀ a y₀ x ↔
      ∃ hn : 0 < n, ContDiffOn ℝ (n - 1 : ℕ) x (Icc t₀ a) ∧
        (∀ i : Fin n, iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i) ∧
        ∀ t ∈ Icc t₀ a,
          IntervalIntegrable (fun s ↦ F s (companionVec n x (Icc t₀ a) s)) volume t₀ t ∧
            iteratedDerivWithin (n - 1) x (Icc t₀ a) t =
              y₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ +
                ∫ s in t₀..t, F s (companionVec n x (Icc t₀ a) s) := Iff.rfl

theorem IsHighOrderIntegralSolOn.pos {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x) : 0 < n :=
  hx.1

theorem IsHighOrderIntegralSolOn.contDiffOn {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x) :
    ContDiffOn ℝ (n - 1 : ℕ) x (Icc t₀ a) := hx.2.1

theorem IsHighOrderIntegralSolOn.init {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x) (i : Fin n) :
    iteratedDerivWithin i.1 x (Icc t₀ a) t₀ = y₀ i := hx.2.2.1 i

theorem IsHighOrderIntegralSolOn.companionVec_init {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x) :
    companionVec n x (Icc t₀ a) t₀ = y₀ := funext hx.2.2.1

theorem IsHighOrderIntegralSolOn.intervalIntegrable {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x)
    {t : ℝ} (ht : t ∈ Icc t₀ a) :
    IntervalIntegrable (fun s ↦ F s (companionVec n x (Icc t₀ a) s)) volume t₀ t :=
  (hx.2.2.2 t ht).1

theorem IsHighOrderIntegralSolOn.integral_eq {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t₀ a : ℝ}
    {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x)
    {t : ℝ} (ht : t ∈ Icc t₀ a) :
    iteratedDerivWithin (n - 1) x (Icc t₀ a) t =
      y₀ ⟨n - 1, Nat.sub_lt hx.pos zero_lt_one⟩ +
        ∫ s in t₀..t, F s (companionVec n x (Icc t₀ a) s) :=
  (hx.2.2.2 t ht).2

private lemma hasDerivWithinAt_iteratedDerivWithin_of_contDiffOn {m k : ℕ} {x : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s) (hx : ContDiffOn ℝ m x s) (hk : k < m)
    (ht : t ∈ s) :
    HasDerivWithinAt (iteratedDerivWithin k x s) (iteratedDerivWithin (k + 1) x s t) s t := by
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k x s) s t :=
    hx.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) hs t ht
  exact (congr_fun (iteratedDerivWithin_succ (n := k) (f := x) (s := s)) t) ▸
    hdiff.hasDerivWithinAt

/-- Every classical `C^n` solution (`n ≥ 1`, `t₀ ≤ a`) with continuous right-hand side along the
trajectory is an integral solution in the sense of `ODE.IsHighOrderIntegralSolOn`. -/
theorem IsHighOrderODESolOn.to_isHighOrderIntegralSolOn {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hn : 0 < n) (hta : t₀ ≤ a)
    (hx : IsHighOrderODESolOn n F t₀ a y₀ x)
    (hcont : ContinuousOn (fun t ↦ F t (companionVec n x (Icc t₀ a) t)) (Icc t₀ a)) :
    IsHighOrderIntegralSolOn n F t₀ a y₀ x := by
  refine ⟨hn, hx.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)), hx.init, fun t ht ↦ ?_⟩
  have hint : IntervalIntegrable (fun s ↦ F s (companionVec n x (Icc t₀ a) s)) volume t₀ t :=
    (hcont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hta) ht)).intervalIntegrable
  refine ⟨hint, ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_gt
  · simp [hx.init ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
  have hta_lt : t₀ < a := ht_gt.trans_le ht.2
  let g : ℝ → ℝ := iteratedDerivWithin (n - 1) x (Icc t₀ a)
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    (hx.contDiffOn.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.sub_le n 1))
      (uniqueDiffOn_Icc hta_lt)).mono (Icc_subset_Icc_right ht.2)
  have hg_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt g (F s (companionVec n x (Icc t₀ a) s)) s :=
    fun s hs ↦ by
      have hsI : s ∈ Icc t₀ a := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hd := hasDerivWithinAt_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc hta_lt)
        hx.contDiffOn (Nat.sub_lt hn zero_lt_one) hsI
      rw [show (n - 1) + 1 = n from Nat.sub_add_cancel hn, hx.deriv_eq hsI] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv hint
  have hg0 : g t₀ = y₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    hx.init ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  dsimp only [g] at hftc hg0; linarith

/-- Conversely, when `t₀ < a` and `t ↦ F t (companionVec n x (Icc t₀ a) t)` is continuous on
`[t₀, a]`, any integral solution is a classical `C^n` solution `ODE.IsHighOrderODESolOn`. -/
theorem IsHighOrderIntegralSolOn.to_isHighOrderODESolOn {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hta : t₀ < a)
    (hx : IsHighOrderIntegralSolOn n F t₀ a y₀ x)
    (hcont : ContinuousOn (fun t ↦ F t (companionVec n x (Icc t₀ a) t)) (Icc t₀ a)) :
    IsHighOrderODESolOn n F t₀ a y₀ x := by
  let h : ℝ → ℝ := fun t ↦ F t (companionVec n x (Icc t₀ a) t)
  let g : ℝ → ℝ := iteratedDerivWithin (n - 1) x (Icc t₀ a)
  let c₀ : ℝ := y₀ ⟨n - 1, Nat.sub_lt hx.pos zero_lt_one⟩
  have hderiv_g : ∀ t ∈ Icc t₀ a, HasDerivWithinAt g (h t) (Icc t₀ a) t := fun t ht ↦ by
    have hfact : Fact (t ∈ Icc t₀ a) := ⟨ht⟩
    have hftc : HasDerivWithinAt (fun u ↦ c₀ + ∫ s in t₀..u, h s) (h t) (Icc t₀ a) t :=
      (intervalIntegral.integral_hasDerivWithinAt_right (hx.intervalIntegrable ht)
        (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcont t ht)).const_add c₀
    exact hftc.congr_of_mem (fun s hs ↦ by simpa [g, c₀, h] using hx.integral_eq hs) ht
  have hg_c1 : ContDiffOn ℝ 1 g (Icc t₀ a) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hta)]
    exact ⟨fun t ht ↦ (hderiv_g t ht).differentiableWithinAt,
      hcont.congr fun t ht ↦ (hderiv_g t ht).derivWithin (uniqueDiffOn_Icc hta t ht)⟩
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hx.pos
  have hx_cn : ContDiffOn ℝ n x (Icc t₀ a) := by
    rw [← hn1]
    exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hta)).2
      ⟨hx.contDiffOn, hg_c1⟩
  refine ⟨hx_cn, hx.init, fun t ht ↦ ?_⟩
  rw [show iteratedDerivWithin n x (Icc t₀ a) t = derivWithin g (Icc t₀ a) t by
    rw [← hn1]; exact congr_fun iteratedDerivWithin_succ t]
  exact (hderiv_g t ht).derivWithin (uniqueDiffOn_Icc hta t ht)

end SolutionPredicates

/-! ## 2. Companion First-Order Vector Field and Strict Comparison -/

section CompanionField

/-- Companion first-order vector field `(z₁, ..., z_{n-1}, F(t, z))` on `Fin n → ℝ`. -/
@[expose] def companionField (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (z : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ if h : i.1 + 1 < n then z ⟨i.1 + 1, h⟩ else F t z

/-- Defining formula for `ODE.companionField`. -/
theorem companionField_def (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (z : Fin n → ℝ) :
    companionField n F t z =
      fun i ↦ if h : i.1 + 1 < n then z ⟨i.1 + 1, h⟩ else F t z := rfl

@[simp, grind =]
theorem companionField_apply (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (z : Fin n → ℝ)
    (i : Fin n) :
    companionField n F t z i = if h : i.1 + 1 < n then z ⟨i.1 + 1, h⟩ else F t z := rfl

private lemma companionField_apply_lt {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    {z : Fin n → ℝ} {i : Fin n} (hi : i.1 + 1 < n) :
    companionField n F t z i = z ⟨i.1 + 1, hi⟩ := by
  rw [companionField_apply]; split_ifs; rfl

private lemma companionField_apply_last {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    {z : Fin n → ℝ} (hn : 0 < n) :
    companionField n F t z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = F t z := by
  have hnot : ¬ (n - 1 + 1 < n) := by omega
  rw [companionField_apply]; exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim

/-- The companion vector `ODE.companionVec n x (Icc t₀ a)` of any `ODE.IsHighOrderODESolOn`
solves the first-order companion ODE for `ODE.companionField n F` on `[t₀, a]`. -/
theorem isHighOrderODESolOn_companionVec_derivWithin {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {y₀ : Fin n → ℝ} {x : ℝ → ℝ} (hta : t₀ < a)
    (hx : IsHighOrderODESolOn n F t₀ a y₀ x) :
    ∀ t ∈ Icc t₀ a,
      HasDerivWithinAt (companionVec n x (Icc t₀ a))
        (companionField n F t (companionVec n x (Icc t₀ a) t)) (Icc t₀ a) t := by
  intro t ht
  rw [hasDerivWithinAt_pi]
  intro i
  have hd := hasDerivWithinAt_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc hta)
    hx.contDiffOn i.2 ht
  by_cases hi : i.1 + 1 < n
  · rw [companionField_apply_lt hi]; simpa only [companionVec_apply] using hd
  · have hlast : i.1 + 1 = n := by omega
    rw [companionField_apply, dite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    simpa only [companionVec_apply, hlast, hx.deriv_eq ht] using hd

/-- Conversely, a `HasDerivWithinAt` solution `z` of `ODE.companionField n F` with continuous
forcing `t ↦ F t (z t)` yields an `ODE.IsHighOrderODESolOn` via its `0`-th coordinate. -/
theorem isHighOrderODESolOn_of_companionField {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {y₀ : Fin n → ℝ} {z : ℝ → (Fin n → ℝ)} (hn : 0 < n) (hta : t₀ < a)
    (hz₀ : z t₀ = y₀)
    (hdz : ∀ t ∈ Icc t₀ a, HasDerivWithinAt z (companionField n F t (z t)) (Icc t₀ a) t)
    (hcont : ContinuousOn (fun t ↦ F t (z t)) (Icc t₀ a)) :
    IsHighOrderODESolOn n F t₀ a y₀ (fun t ↦ z t ⟨0, hn⟩) ∧
      ∀ t ∈ Icc t₀ a, companionVec n (fun s ↦ z s ⟨0, hn⟩) (Icc t₀ a) t = z t := by
  let x : ℝ → ℝ := fun t ↦ z t ⟨0, hn⟩
  have hz_cont : ContinuousOn z (Icc t₀ a) := HasDerivWithinAt.continuousOn hdz
  have mk_c1 : ∀ (k : ℕ) (g' : ℝ → ℝ), ContinuousOn g' (Icc t₀ a) →
      (∀ t ∈ Icc t₀ a,
        HasDerivWithinAt (iteratedDerivWithin k x (Icc t₀ a)) (g' t) (Icc t₀ a) t) →
      ContDiffOn ℝ 1 (iteratedDerivWithin k x (Icc t₀ a)) (Icc t₀ a) := fun k g' hg' hdg ↦ by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hta)]
    exact ⟨fun t ht ↦ (hdg t ht).differentiableWithinAt,
      hg'.congr fun t ht ↦ (hdg t ht).derivWithin (uniqueDiffOn_Icc hta t ht)⟩
  have hind : ∀ k : ℕ, (hk : k < n) → ContDiffOn ℝ k x (Icc t₀ a) ∧
      ∀ t ∈ Icc t₀ a, iteratedDerivWithin k x (Icc t₀ a) t = z t ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro hk
      exact ⟨contDiffOn_zero.mpr ((continuous_apply (⟨0, hk⟩ : Fin n)).comp_continuousOn hz_cont),
        fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro hk1
      have hk : k < n := Nat.lt_of_succ_lt hk1
      obtain ⟨hx_k, heq_k⟩ := ih hk
      have hderiv_k : ∀ t ∈ Icc t₀ a, HasDerivWithinAt (iteratedDerivWithin k x (Icc t₀ a))
          (z t ⟨k + 1, hk1⟩) (Icc t₀ a) t := fun t ht ↦ by
        have hpi := (hasDerivWithinAt_pi.mp (hdz t ht)) ⟨k, hk⟩
        rw [companionField_apply_lt hk1] at hpi
        exact hpi.congr_of_mem heq_k ht
      have h_c1 := mk_c1 k (fun t ↦ z t ⟨k + 1, hk1⟩)
        ((continuous_apply (⟨k + 1, hk1⟩ : Fin n)).comp_continuousOn hz_cont) hderiv_k
      refine ⟨(contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        (uniqueDiffOn_Icc hta)).2 ⟨hx_k, h_c1⟩, fun t ht ↦ ?_⟩
      rw [congr_fun iteratedDerivWithin_succ t]
      exact (hderiv_k t ht).derivWithin (uniqueDiffOn_Icc hta t ht)
  have hcomp : ∀ t ∈ Icc t₀ a, companionVec n x (Icc t₀ a) t = z t := fun t ht ↦
    funext fun i ↦ (hind i.1 i.2).2 t ht
  obtain ⟨hx_n1, heq_n1⟩ := hind (n - 1) (Nat.sub_lt hn zero_lt_one)
  have hderiv_last : ∀ t ∈ Icc t₀ a,
      HasDerivWithinAt (iteratedDerivWithin (n - 1) x (Icc t₀ a)) (F t (z t)) (Icc t₀ a) t :=
    fun t ht ↦ by
      have hpi := (hasDerivWithinAt_pi.mp (hdz t ht)) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      rw [companionField_apply_last hn] at hpi
      exact hpi.congr_of_mem heq_n1 ht
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hx_cn : ContDiffOn ℝ n x (Icc t₀ a) := by
    rw [← hn1]
    exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hta)).2
      ⟨hx_n1, mk_c1 (n - 1) (fun t ↦ F t (z t)) hcont hderiv_last⟩
  refine ⟨⟨hx_cn, fun i ↦ ?_, fun t ht ↦ ?_⟩, hcomp⟩
  · rw [← companionVec_apply, hcomp t₀ (left_mem_Icc.mpr hta.le), hz₀]
  · rw [hcomp t ht, show iteratedDerivWithin n x (Icc t₀ a) t =
      derivWithin (iteratedDerivWithin (n - 1) x (Icc t₀ a)) (Icc t₀ a) t by
        rw [← hn1]; exact congr_fun iteratedDerivWithin_succ t]
    exact (hderiv_last t ht).derivWithin (uniqueDiffOn_Icc hta t ht)

end CompanionField

section StrictComparison

private lemma exists_right_nbhd_lt {h : ℝ → ℝ} {t₀ a c₀ : ℝ} (hta : t₀ < a)
    (hcont : ContinuousWithinAt h (Icc t₀ a) t₀) (hlt : c₀ < h t₀) :
    ∃ δ ∈ Ioo t₀ a, ∀ t ∈ Icc t₀ δ, c₀ < h t := by
  have hnhds := hcont.eventually (lt_mem_nhds hlt)
  rw [nhdsWithin_Icc_eq_nhdsGE hta, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  refine ⟨min ((t₀ + a) / 2) (t₀ + r / 2),
    ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩, fun t ht ↦ ?_⟩
  apply hball _ ht.1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2, min_le_right ((t₀ + a) / 2) (t₀ + r / 2)]

private lemma exists_left_nbhd_lt {h : ℝ → ℝ} {t₀ a T c₀ : ℝ} (htT : t₀ < T) (hTa : T ≤ a)
    (hcont : ContinuousWithinAt h (Icc t₀ a) T) (hlt : c₀ < h T) :
    ∃ s ∈ Ioo t₀ T, ∀ u ∈ Icc s T, c₀ < h u := by
  have hnhds := hcont.eventually (lt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  let s : ℝ := max ((t₀ + T) / 2) (T - r / 2)
  have hs_gt : t₀ < s := lt_max_of_lt_left (by linarith)
  refine ⟨s, ⟨hs_gt, max_lt (by linarith) (by linarith)⟩, fun u hu ↦
    hball ?_ ⟨(hs_gt.le.trans hu.1), hu.2.trans hTa⟩⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
  linarith [hu.1, le_max_right ((t₀ + T) / 2) (T - r / 2)]

private lemma exists_first_zero_Ioc {h : ℝ → ℝ} {t₀ δ b : ℝ} (htδ : t₀ < δ)
    (hcont : ContinuousOn h (Icc δ b)) (hpos : ∀ t ∈ Ioc t₀ δ, 0 < h t)
    (hbad : ∃ t ∈ Ioc t₀ b, h t ≤ 0) :
    ∃ T ∈ Ioc δ b, h T = 0 ∧ ∀ s ∈ Ioo t₀ T, 0 < h s := by
  obtain ⟨t_bad, ht_bad, hle_bad⟩ := hbad
  have ht_gt : δ < t_bad := by
    by_contra hle; push Not at hle
    exact (hpos t_bad ⟨ht_bad.1, hle⟩).not_ge hle_bad
  let S : Set ℝ := { s ∈ Icc δ b | h s ≤ 0 }
  have hS_ne : S.Nonempty := ⟨t_bad, ⟨ht_gt.le, ht_bad.2⟩, hle_bad⟩
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := (isClosed_Icc.isClosed_le hcont continuousOn_const).csInf_mem hS_ne
    ⟨δ, fun _ hx ↦ hx.1.1⟩
  have hT_gt : δ < T := lt_of_le_of_ne hT_mem.1.1 fun heq ↦
    (hpos δ ⟨htδ, le_rfl⟩).not_ge (heq ▸ hT_mem.2)
  have hpos_Ioo : ∀ s ∈ Ioo t₀ T, 0 < h s := fun s hs ↦ by
    rcases le_or_gt s δ with hsδ | hsδ
    · exact hpos s ⟨hs.1, hsδ⟩
    · by_contra hle; push Not at hle
      exact hs.2.not_ge (csInf_le ⟨δ, fun _ hx ↦ hx.1.1⟩
        ⟨⟨hsδ.le, hs.2.le.trans hT_mem.1.2⟩, hle⟩)
  have hT_ge0 : 0 ≤ h T := by
    have htend : Tendsto h (𝓝[Ioo δ T] T) (𝓝 (h T)) :=
      ((hcont.mono (Icc_subset_Icc_right hT_mem.1.2)) T ⟨hT_gt.le, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_mono T Ioo_subset_Icc_self)
    rw [nhdsWithin_Ioo_eq_nhdsLT hT_gt] at htend
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hT_gt] with s hs
    exact (hpos_Ioo s ⟨htδ.trans hs.1, hs.2⟩).le
  exact ⟨T, ⟨hT_gt, hT_mem.1.2⟩, le_antisymm hT_mem.2 hT_ge0, hpos_Ioo⟩

private lemma iteratedDerivWithin_pos_Ioc_of_pos {k : ℕ} {φ : ℝ → ℝ} {t₀ a δ : ℝ}
    (hta : t₀ < a) (hδ : δ ∈ Ioo t₀ a) (hφ : ContDiffOn ℝ k φ (Icc t₀ a))
    (hinit : ∀ j < k, iteratedDerivWithin j φ (Icc t₀ a) t₀ = 0)
    (hpos : ∀ t ∈ Ioc t₀ δ, 0 < iteratedDerivWithin k φ (Icc t₀ a) t) :
    ∀ j ≤ k, ∀ t ∈ Ioc t₀ δ, 0 < iteratedDerivWithin j φ (Icc t₀ a) t := by
  have hstep : ∀ d ≤ k, ∀ t ∈ Ioc t₀ δ, 0 < iteratedDerivWithin (k - d) φ (Icc t₀ a) t := fun d ↦ by
    induction d with
    | zero => intro _ t ht; simpa only [Nat.sub_zero] using hpos t ht
    | succ d ih =>
      intro hd1 t ht
      let m : ℕ := k - (d + 1)
      have hm_lt : m < k := by dsimp [m]; omega
      have hm1_eq : m + 1 = k - d := by dsimp [m]; omega
      have hcont := (hφ.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hm_lt.le)
        (uniqueDiffOn_Icc hta)).mono (Icc_subset_Icc_right (ht.2.trans hδ.2.le))
      have hderiv : ∀ s ∈ Ioo t₀ t, HasDerivAt (iteratedDerivWithin m φ (Icc t₀ a))
          (iteratedDerivWithin (m + 1) φ (Icc t₀ a) s) s := fun s hs ↦
        (hasDerivWithinAt_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc hta) hφ hm_lt
          ⟨hs.1.le, hs.2.le.trans (ht.2.trans hδ.2.le)⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le (ht.2.trans hδ.2.le)))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ ht.1 hcont hderiv
      have hξ_pos : 0 < iteratedDerivWithin (m + 1) φ (Icc t₀ a) ξ :=
        hm1_eq ▸ ih (Nat.le_of_succ_le hd1) ξ ⟨hξ.1, hξ.2.le.trans ht.2⟩
      rw [hinit m hm_lt, sub_zero] at hslope
      exact (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp (hslope ▸ hξ_pos)
  intro j hj t ht
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have hdk : d ≤ k := by omega
  rw [show j = k - d by omega]
  exact hstep d hdk t ht

private lemma exists_rolle_descent_chain {n : ℕ} {φ : ℝ → ℝ} {t₀ a δ : ℝ}
    (hta : t₀ < a) (hδ : δ ∈ Ioo t₀ a) (hφ : ContDiffOn ℝ (n - 1 : ℕ) φ (Icc t₀ a))
    (hinit : ∀ j ≤ n - 1, iteratedDerivWithin j φ (Icc t₀ a) t₀ = 0)
    (hpos : ∀ j ≤ n - 1, ∀ t ∈ Ioc t₀ δ, 0 < iteratedDerivWithin j φ (Icc t₀ a) t)
    (hnonpos : ∃ t ∈ Ioc t₀ a, φ t ≤ 0) :
    ∃ T : ℝ, T ∈ Ioc δ a ∧
      (∀ j < n - 1, 0 ≤ iteratedDerivWithin j φ (Icc t₀ a) T) ∧
      (∀ j ≤ n - 1, ∀ s ∈ Ioo t₀ T, 0 < iteratedDerivWithin j φ (Icc t₀ a) s) ∧
      iteratedDerivWithin (n - 1) φ (Icc t₀ a) T = 0 := by
  have hchain : ∀ m ≤ n - 1, ∃ t : ℕ → ℝ,
      (∀ j ≤ m, t j ∈ Ioc δ a ∧ iteratedDerivWithin j φ (Icc t₀ a) (t j) = 0 ∧
        ∀ s ∈ Ioo t₀ (t j), 0 < iteratedDerivWithin j φ (Icc t₀ a) s) ∧
      ∀ j < m, t (j + 1) ≤ t j := fun m ↦ by
    induction m with
    | zero =>
      intro hm
      have hφ_cont := (hφ.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.zero_le (n - 1)))
        (uniqueDiffOn_Icc hta)).mono (Icc_subset_Icc_left hδ.1.le)
      obtain ⟨T, hT_mem, hT_zero, hT_pos⟩ :=
        exists_first_zero_Ioc hδ.1 hφ_cont (hpos 0 hm) hnonpos
      refine ⟨fun _ ↦ T, fun j hj ↦ ?_, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact ⟨hT_mem, hT_zero, hT_pos⟩
    | succ m ih =>
      intro hm1
      have hm : m ≤ n - 1 := Nat.le_of_succ_le hm1
      obtain ⟨t, ht_prop, ht_anti⟩ := ih hm
      obtain ⟨htm_mem, htm_zero, _⟩ := ht_prop m le_rfl
      have hg_cont := (hφ.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hm)
        (uniqueDiffOn_Icc hta)).mono (Icc_subset_Icc_right htm_mem.2)
      have hg_deriv : ∀ s ∈ Ioo t₀ (t m), HasDerivAt (iteratedDerivWithin m φ (Icc t₀ a))
          (iteratedDerivWithin (m + 1) φ (Icc t₀ a) s) s := fun s hs ↦
        (hasDerivWithinAt_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc hta) hφ hm1
          ⟨hs.1.le, hs.2.le.trans htm_mem.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le htm_mem.2))
      obtain ⟨ξ, hξ, hξ_zero⟩ := exists_hasDerivAt_eq_zero (hδ.1.trans htm_mem.1) hg_cont
        (by rw [hinit m hm, htm_zero]) hg_deriv
      have hg'_cont := (hφ.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hm1)
        (uniqueDiffOn_Icc hta)).mono (Icc_subset_Icc hδ.1.le htm_mem.2)
      obtain ⟨T, hT_mem, hT_zero, hT_pos⟩ := exists_first_zero_Ioc hδ.1 hg'_cont
        (hpos (m + 1) hm1) ⟨ξ, ⟨hξ.1, hξ.2.le⟩, hξ_zero.le⟩
      refine ⟨Function.update t (m + 1) T, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rcases hj.eq_or_lt with rfl | hj_lt
        · simp only [Function.update_self]
          exact ⟨⟨hT_mem.1, hT_mem.2.trans htm_mem.2⟩, hT_zero, hT_pos⟩
        · rw [Function.update_of_ne (Nat.ne_of_lt hj_lt)]
          exact ht_prop j (Nat.lt_succ_iff.mp hj_lt)
      · rw [Function.update_of_ne (Nat.ne_of_lt hj)]
        rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj_lt
        · simpa only [Function.update_self] using hT_mem.2
        · rw [Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ hj_lt))]
          exact ht_anti j hj_lt
  obtain ⟨t, ht_prop, ht_anti⟩ := hchain (n - 1) le_rfl
  have hle_step : ∀ j k : ℕ, j + k ≤ n - 1 → t (j + k) ≤ t j := fun j k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hjk
      have hjm : j + k < n - 1 := by omega
      calc t (j + (k + 1)) = t ((j + k) + 1) := by ring_nf
        _ ≤ t (j + k) := ht_anti (j + k) hjm
        _ ≤ t j := ih hjm.le
  have hle_last : ∀ j ≤ n - 1, t (n - 1) ≤ t j := fun j hj ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj; exact hk ▸ hle_step j k hk.symm.le
  obtain ⟨hT_mem, hT_zero, _⟩ := ht_prop (n - 1) le_rfl
  refine ⟨t (n - 1), hT_mem, fun j hj ↦ ?_, fun j hj s hs ↦ ?_, hT_zero⟩
  · obtain ⟨_, htj_zero, htj_pos⟩ := ht_prop j hj.le
    rcases (hle_last j hj.le).eq_or_lt with heq | hlt
    · rw [heq, htj_zero]
    · exact (htj_pos (t (n - 1)) ⟨hδ.1.trans hT_mem.1, hlt⟩).le
  · exact (ht_prop j hj).2.2 s ⟨hs.1, hs.2.trans_le (hle_last j hj)⟩

/-- **Strict `n`-th order ODE comparison theorem on `[t₀, a]`.**
Let `n ≥ 1` and `t₀ < a`. If `ψ` and `Ψ` solve `x^{(n)} = f(t, x, ..., x^{(n-1)})` and
`x^{(n)} = g(t, x, ..., x^{(n-1)})` on `[t₀, a]` with the same initial jet `y₀` at `t₀` and
trajectories inside `D₀`, `f(t, z) < g(t, z)` on `[t₀, a] × D₀`, and at least one of `f` or `g` is
nondecreasing in `z₀, ..., z_{n-2}` (with `z_{n-1}` held fixed), then `ψ t < Ψ t` on `(t₀, a]`. -/
theorem highOrder_strict_comparison {n : ℕ} {f g : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {y₀ : Fin n → ℝ} {ψ Ψ : ℝ → ℝ}
    (hn : 0 < n) (hta : t₀ < a)
    (hψ : IsHighOrderODESolOn n f t₀ a y₀ ψ) (hΨ : IsHighOrderODESolOn n g t₀ a y₀ Ψ)
    (hψ_mem : ∀ t ∈ Icc t₀ a, companionVec n ψ (Icc t₀ a) t ∈ D₀)
    (hΨ_mem : ∀ t ∈ Icc t₀ a, companionVec n Ψ (Icc t₀ a) t ∈ D₀)
    (hfg : ∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, f t z < g t z)
    (hmono :
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        f t z ≤ f t w) ∨
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        g t z ≤ g t w)) :
    ∀ t ∈ Ioc t₀ a, ψ t < Ψ t := by
  let φ : ℝ → ℝ := fun t ↦ Ψ t - ψ t
  have hφ : ContDiffOn ℝ n φ (Icc t₀ a) := hΨ.contDiffOn.sub hψ.contDiffOn
  have hφ_sub : ∀ k ≤ n, ∀ t ∈ Icc t₀ a, iteratedDerivWithin k φ (Icc t₀ a) t =
      iteratedDerivWithin k Ψ (Icc t₀ a) t - iteratedDerivWithin k ψ (Icc t₀ a) t :=
    fun k hk t ht ↦ iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hta)
      ((hΨ.contDiffOn t ht).of_le (Nat.cast_le.mpr hk))
      ((hψ.contDiffOn t ht).of_le (Nat.cast_le.mpr hk))
  have hinit : ∀ j < n, iteratedDerivWithin j φ (Icc t₀ a) t₀ = 0 := fun j hj ↦ by
    rw [hφ_sub j hj.le t₀ (left_mem_Icc.mpr hta.le), hΨ.init ⟨j, hj⟩, hψ.init ⟨j, hj⟩, sub_self]
  have hφn_t0 : 0 < iteratedDerivWithin n φ (Icc t₀ a) t₀ := by
    rw [hφ_sub n le_rfl t₀ (left_mem_Icc.mpr hta.le),
      hΨ.deriv_eq (left_mem_Icc.mpr hta.le), hψ.deriv_eq (left_mem_Icc.mpr hta.le),
      hΨ.companionVec_init, hψ.companionVec_init]
    exact sub_pos.mpr (hfg t₀ (left_mem_Icc.mpr hta.le) y₀
      (hψ.companionVec_init ▸ hψ_mem t₀ (left_mem_Icc.mpr hta.le)))
  have hφn_cont := hφ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hta)
  obtain ⟨δ, hδ, hφn_pos⟩ :=
    exists_right_nbhd_lt hta (hφn_cont t₀ (left_mem_Icc.mpr hta.le)) hφn_t0
  have hφ_pos_all := iteratedDerivWithin_pos_Ioc_of_pos hta hδ hφ hinit
    fun t ht ↦ hφn_pos t ⟨ht.1.le, ht.2⟩
  intro t ht
  by_contra hle; push Not at hle
  obtain ⟨T, hT_mem, hT_coord, hT_pos_all, hT_last_zero⟩ := exists_rolle_descent_chain hta hδ
    (hφ.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
    (fun j hj ↦ hinit j (Nat.lt_of_le_pred hn hj))
    (fun j hj ↦ hφ_pos_all j (hj.trans (Nat.sub_le n 1))) ⟨t, ht, sub_nonpos.mpr hle⟩
  have hTI : T ∈ Icc t₀ a := ⟨(hδ.1.trans hT_mem.1).le, hT_mem.2⟩
  have hcoord : ∀ i : Fin n, i.1 + 1 < n →
      companionVec n ψ (Icc t₀ a) T i ≤ companionVec n Ψ (Icc t₀ a) T i := fun i hi ↦ by
    have h0 := hT_coord i.1 (Nat.lt_sub_of_add_lt hi)
    rw [hφ_sub i.1 i.2.le T hTI] at h0
    simpa [companionVec_apply] using h0
  have hlast : companionVec n ψ (Icc t₀ a) T ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      companionVec n Ψ (Icc t₀ a) T ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    rw [hφ_sub (n - 1) (Nat.sub_le n 1) T hTI] at hT_last_zero
    simpa [companionVec_apply] using (sub_eq_zero.mp hT_last_zero).symm
  have hgap : 0 < iteratedDerivWithin n φ (Icc t₀ a) T := by
    rw [hφ_sub n le_rfl T hTI, hΨ.deriv_eq hTI, hψ.deriv_eq hTI]
    rcases hmono with hf_m | hg_m
    · exact sub_pos.mpr ((hf_m T hTI _ (hψ_mem T hTI) _ (hΨ_mem T hTI) hcoord hlast).trans_lt
        (hfg T hTI _ (hΨ_mem T hTI)))
    · exact sub_pos.mpr ((hfg T hTI _ (hψ_mem T hTI)).trans_le
        (hg_m T hTI _ (hψ_mem T hTI) _ (hΨ_mem T hTI) hcoord hlast))
  obtain ⟨s, hs, hpos_sT⟩ :=
    exists_left_nbhd_lt (hδ.1.trans hT_mem.1) hT_mem.2 (hφn_cont T hTI) hgap
  let g_last : ℝ → ℝ := iteratedDerivWithin (n - 1) φ (Icc t₀ a)
  have hg_cont : ContinuousOn g_last (Icc s T) :=
    (hφ.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.sub_le n 1))
      (uniqueDiffOn_Icc hta)).mono (Icc_subset_Icc hs.1.le hT_mem.2)
  have hg_deriv : ∀ u ∈ Ioo s T, HasDerivAt g_last (iteratedDerivWithin n φ (Icc t₀ a) u) u :=
    fun u hu ↦ by
      have hd := hasDerivWithinAt_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc hta) hφ
        (Nat.sub_lt hn zero_lt_one) ⟨hs.1.le.trans hu.1.le, hu.2.le.trans hT_mem.2⟩
      rw [show (n - 1) + 1 = n from Nat.sub_add_cancel hn] at hd
      exact hd.hasDerivAt (Icc_mem_nhds (hs.1.trans hu.1) (hu.2.trans_le hT_mem.2))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g_last _ hs.2 hg_cont hg_deriv
  have hξ_pos := hpos_sT ξ ⟨hξ.1.le, hξ.2.le⟩
  have hslope_neg : (g_last T - g_last s) / (T - s) < 0 := by
    rw [show g_last T = 0 from hT_last_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hT_pos_all (n - 1) le_rfl s hs))
      (sub_pos.mpr hs.2)
  exact hξ_pos.not_gt (hslope ▸ hslope_neg)

/-- **Strict `n`-th order integral / Carathéodory comparison theorem on `[t₀, a]`.**
Let `n ≥ 1`, `t₀ < a`, and `D₀` be open. Suppose `ψ` is an integral solution of
`x^{(n)} = f(t, x, ..., x^{(n-1)})` and `Ψ` is a classical `C^n` solution of
`x^{(n)} = g(t, x, ..., x^{(n-1)})` on `[t₀, a]` with common initial jet `y₀` at `t₀` and
trajectories inside `D₀`. If `g` is jointly continuous on `[t₀, a] × D₀`, `f` and `g` satisfy
`∃ c > 0, ∀ t ∈ [t₀, a], ∀ z ∈ D₀, f t z + c ≤ g t z`, and at least one of `f` or `g` is
nondecreasing in `z₀, ..., z_{n-2}` (with `z_{n-1}` fixed), then `ψ t < Ψ t` on `(t₀, a]`. -/
theorem highOrder_strict_comparison_integral {n : ℕ} {f g : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {y₀ : Fin n → ℝ} {ψ Ψ : ℝ → ℝ}
    (hn : 0 < n) (hta : t₀ < a) (hD₀ : IsOpen D₀)
    (hψ : IsHighOrderIntegralSolOn n f t₀ a y₀ ψ) (hΨ : IsHighOrderODESolOn n g t₀ a y₀ Ψ)
    (hψ_mem : ∀ t ∈ Icc t₀ a, companionVec n ψ (Icc t₀ a) t ∈ D₀)
    (hΨ_mem : ∀ t ∈ Icc t₀ a, companionVec n Ψ (Icc t₀ a) t ∈ D₀)
    (hg_cont : ContinuousOn (uncurry g) (Icc t₀ a ×ˢ D₀))
    (hsep : ∃ c > 0, ∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, f t z + c ≤ g t z)
    (hmono :
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        f t z ≤ f t w) ∨
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        g t z ≤ g t w)) :
    ∀ t ∈ Ioc t₀ a, ψ t < Ψ t := by
  obtain ⟨c, hc, hfcg⟩ := hsep
  let φ : ℝ → ℝ := fun t ↦ Ψ t - ψ t
  have hφ : ContDiffOn ℝ (n - 1 : ℕ) φ (Icc t₀ a) :=
    (hΨ.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1))).sub hψ.contDiffOn
  have hφ_sub : ∀ k ≤ n - 1, ∀ t ∈ Icc t₀ a, iteratedDerivWithin k φ (Icc t₀ a) t =
      iteratedDerivWithin k Ψ (Icc t₀ a) t - iteratedDerivWithin k ψ (Icc t₀ a) t :=
    fun k hk t ht ↦ iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hta)
      ((hΨ.contDiffOn t ht).of_le (Nat.cast_le.mpr (hk.trans (Nat.sub_le n 1))))
      ((hψ.contDiffOn t ht).of_le (Nat.cast_le.mpr hk))
  have hinit : ∀ j ≤ n - 1, iteratedDerivWithin j φ (Icc t₀ a) t₀ = 0 := fun j hj ↦ by
    have hjn : j < n := Nat.lt_of_le_pred hn hj
    rw [hφ_sub j hj t₀ (left_mem_Icc.mpr hta.le), hΨ.init ⟨j, hjn⟩, hψ.init ⟨j, hjn⟩, sub_self]
  let zψ := companionVec n ψ (Icc t₀ a)
  let zΨ := companionVec n Ψ (Icc t₀ a)
  have hzψ_cont := continuousOn_companionVec hta hψ.contDiffOn
  have hzΨ_cont :=
    continuousOn_companionVec hta (hΨ.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
  have hgΨ_cont : ContinuousOn (fun t ↦ g t (zΨ t)) (Icc t₀ a) :=
    hg_cont.comp (continuousOn_id.prodMk hzΨ_cont) fun t ht ↦ ⟨ht, hΨ_mem t ht⟩
  have hgψ_cont : ContinuousOn (fun t ↦ g t (zψ t)) (Icc t₀ a) :=
    hg_cont.comp (continuousOn_id.prodMk hzψ_cont) fun t ht ↦ ⟨ht, hψ_mem t ht⟩
  have hΨ_int := hΨ.to_isHighOrderIntegralSolOn hn hta.le hgΨ_cont
  have hdiff_int_eq : ∀ t ∈ Icc t₀ a, iteratedDerivWithin (n - 1) φ (Icc t₀ a) t =
      ∫ s in t₀..t, (g s (zΨ s) - f s (zψ s)) := fun t ht ↦ by
    rw [hφ_sub (n - 1) le_rfl t ht, hΨ_int.integral_eq ht, hψ.integral_eq ht,
      add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hΨ_int.intervalIntegrable ht) (hψ.intervalIntegrable ht)]
  have hzero_t0 : -(c / 2) < g t₀ (zΨ t₀) - g t₀ (zψ t₀) := by
    have hz0 : g t₀ (zΨ t₀) - g t₀ (zψ t₀) = 0 := by
      dsimp only [zΨ, zψ]; rw [hΨ.companionVec_init, hψ.companionVec_init, sub_self]
    linarith
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_right_nbhd_lt hta
    ((hgΨ_cont.sub hgψ_cont) t₀ (left_mem_Icc.mpr hta.le)) hzero_t0
  have hlast_pos_δ : ∀ t ∈ Ioc t₀ δ, 0 < iteratedDerivWithin (n - 1) φ (Icc t₀ a) t :=
    fun t ht ↦ by
      have htI : t ∈ Icc t₀ a := ⟨ht.1.le, ht.2.trans hδ.2.le⟩
      rw [hdiff_int_eq t htI]
      have hbd : ∀ s ∈ Icc t₀ t, c / 2 ≤ g s (zΨ s) - f s (zψ s) := fun s hs ↦ by
        have hsI : s ∈ Icc t₀ a := ⟨hs.1, hs.2.trans htI.2⟩
        have hdiff : -(c / 2) < g s (zΨ s) - g s (zψ s) := hδ_lt s ⟨hs.1, hs.2.trans ht.2⟩
        linarith [hfcg s hsI (zψ s) (hψ_mem s hsI)]
      have hle_int := intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const
        ((hΨ_int.intervalIntegrable htI).sub (hψ.intervalIntegrable htI)) hbd
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr ht.1) (half_pos hc)) hle_int
  have hφ_pos_all := iteratedDerivWithin_pos_Ioc_of_pos hta hδ hφ
    (fun j hj ↦ hinit j hj.le) hlast_pos_δ
  intro t ht
  by_contra hle; push Not at hle
  obtain ⟨T, hT_mem, hT_coord, hT_pos_all, hT_last_zero⟩ :=
    exists_rolle_descent_chain hta hδ hφ hinit hφ_pos_all ⟨t, ht, sub_nonpos.mpr hle⟩
  have hTI : T ∈ Icc t₀ a := ⟨(hδ.1.trans hT_mem.1).le, hT_mem.2⟩
  have hcoord : ∀ i : Fin n, i.1 + 1 < n → zψ T i ≤ zΨ T i := fun i hi ↦ by
    have h0 := hT_coord i.1 (Nat.lt_sub_of_add_lt hi)
    rw [hφ_sub i.1 (Nat.le_sub_one_of_lt i.2) T hTI] at h0
    simpa [zψ, zΨ, companionVec_apply] using h0
  have hlast : zψ T ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      zΨ T ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    rw [hφ_sub (n - 1) le_rfl T hTI] at hT_last_zero
    simpa [zψ, zΨ, companionVec_apply] using (sub_eq_zero.mp hT_last_zero).symm
  have hnear_T : ∃ s ∈ Ioo t₀ T, ∀ u ∈ Icc s T, c / 2 ≤ g u (zΨ u) - f u (zψ u) := by
    rcases hmono with hf_m | hg_m
    · let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      let zmix : ℝ → Fin n → ℝ := fun u ↦ Function.update (zΨ u) ilast (zψ u ilast)
      have hzmix_cont : ContinuousOn zmix (Icc t₀ a) := continuousOn_pi.mpr fun i ↦ by
        by_cases hi : i = ilast
        · subst hi; simp only [zmix, Function.update_self]
          exact (continuous_apply ilast).comp_continuousOn hzψ_cont
        · simp only [zmix, Function.update_of_ne hi]
          exact (continuous_apply i).comp_continuousOn hzΨ_cont
      have hzmix_T : zmix T = zΨ T := funext fun i ↦ by
        by_cases hi : i = ilast
        · subst hi; simp [zmix, hlast, ilast]
        · simp [zmix, Function.update_of_ne hi]
      have hzmix_mem : ∀ᶠ u in 𝓝[Icc t₀ a] T, zmix u ∈ D₀ :=
        (hzmix_cont T hTI).eventually (hD₀.mem_nhds (hzmix_T ▸ hΨ_mem T hTI))
      have hgmix_cont : ContinuousWithinAt (fun u ↦ g u (zmix u)) (Icc t₀ a) T :=
        (hg_cont (T, zmix T) ⟨hTI, hzmix_T ▸ hΨ_mem T hTI⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(continuousWithinAt_id.prodMk (hzmix_cont T hTI)).tendsto,
            (hzmix_mem.and self_mem_nhdsWithin).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩)
      have hnhds_diff : ∀ᶠ u in 𝓝[Icc t₀ a] T, -(c / 2) < g u (zΨ u) - g u (zmix u) := by
        have hlt : -(c / 2) < g T (zΨ T) - g T (zmix T) := by rw [hzmix_T, sub_self]; linarith
        exact ((hgΨ_cont T hTI).sub hgmix_cont).eventually (lt_mem_nhds hlt)
      have hcomb := hzmix_mem.and hnhds_diff
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
      obtain ⟨rT, hrT, hball⟩ := hcomb
      let s : ℝ := max ((t₀ + T) / 2) (T - rT / 2)
      have hs_gt : t₀ < s := lt_max_of_lt_left (by linarith [hδ.1, hT_mem.1])
      refine ⟨s, ⟨hs_gt, max_lt (by linarith [hδ.1, hT_mem.1]) (by linarith)⟩, fun u hu ↦ ?_⟩
      have huI : u ∈ Icc t₀ a := ⟨hs_gt.le.trans hu.1, hu.2.trans hT_mem.2⟩
      have hu_dist : dist u T < rT := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
        linarith [hu.1, le_max_right ((t₀ + T) / 2) (T - rT / 2)]
      obtain ⟨humix_D₀, hu_diff⟩ := hball hu_dist huI
      rcases hu.2.eq_or_lt with rfl | hu_lt
      · linarith [hf_m u huI (zψ u) (hψ_mem u huI) (zΨ u) (hΨ_mem u huI) hcoord hlast,
          hfcg u huI (zΨ u) (hΨ_mem u huI)]
      · have hcoord_u : ∀ i : Fin n, i.1 + 1 < n → zψ u i ≤ zmix u i := fun i hi ↦ by
          have hi_ne : i ≠ ilast := fun h ↦ by
            have := congrArg Fin.val h; simp [ilast] at this; omega
          rw [show zmix u i = zΨ u i from Function.update_of_ne hi_ne _ _]
          have h0 := hT_pos_all i.1 (Nat.le_sub_one_of_lt i.2) u ⟨hs_gt.trans_le hu.1, hu_lt⟩
          rw [hφ_sub i.1 (Nat.le_sub_one_of_lt i.2) u huI] at h0
          exact (sub_pos.mp h0).le
        linarith [hf_m u huI (zψ u) (hψ_mem u huI) (zmix u) humix_D₀ hcoord_u
            (by simp [zmix, ilast]),
          hfcg u huI (zmix u) humix_D₀]
    · have hgap_T : -(c / 2) < g T (zΨ T) - g T (zψ T) := by
        linarith [hg_m T hTI (zψ T) (hψ_mem T hTI) (zΨ T) (hΨ_mem T hTI) hcoord hlast]
      obtain ⟨s, hs, hlt_sT⟩ := exists_left_nbhd_lt (hδ.1.trans hT_mem.1) hT_mem.2
        ((hgΨ_cont.sub hgψ_cont) T hTI) hgap_T
      refine ⟨s, hs, fun u hu ↦ ?_⟩
      have huI : u ∈ Icc t₀ a := ⟨(hs.1.trans_le hu.1).le, hu.2.trans hT_mem.2⟩
      have hdiff : -(c / 2) < g u (zΨ u) - g u (zψ u) := hlt_sT u hu
      linarith [hfcg u huI (zψ u) (hψ_mem u huI)]
  obtain ⟨s, hs, hbound⟩ := hnear_T
  have hsI : s ∈ Icc t₀ a := ⟨hs.1.le, hs.2.le.trans hT_mem.2⟩
  have hint_s := (hΨ_int.intervalIntegrable hsI).sub (hψ.intervalIntegrable hsI)
  have hint_T := (hΨ_int.intervalIntegrable hTI).sub (hψ.intervalIntegrable hTI)
  have hint_sT := hint_s.symm.trans hint_T
  have hle_int := intervalIntegral.integral_mono_on hs.2.le intervalIntegrable_const hint_sT hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  have hsub_eq : ∫ u in s..T, (g u (zΨ u) - f u (zψ u)) =
      iteratedDerivWithin (n - 1) φ (Icc t₀ a) T - iteratedDerivWithin (n - 1) φ (Icc t₀ a) s := by
    rw [hdiff_int_eq T hTI, hdiff_int_eq s hsI,
      ← intervalIntegral.integral_add_adjacent_intervals hint_s hint_sT]
    ring
  rw [hsub_eq, hT_last_zero, zero_sub] at hle_int
  linarith [hT_pos_all (n - 1) le_rfl s hs, mul_pos (sub_pos.mpr hs.2) (half_pos hc)]

end StrictComparison

end ODE

end
