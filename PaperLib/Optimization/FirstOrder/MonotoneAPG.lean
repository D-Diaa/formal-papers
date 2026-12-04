/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Nonconvex Monotone Accelerated Proximal Gradient

This module develops the nonconvex Monotone Accelerated Proximal Gradient (`Monotone APG`)
algorithm of Li and Lin (2015, Algorithm 2) on real inner product and Hilbert spaces.

## Main declarations

* `Optimization.apgWeight`, `Optimization.apgWeight_def`, `Optimization.apgWeight_zero`,
  `Optimization.apgWeight_one`, `Optimization.apgWeight_add_two`,
  `Optimization.apgWeight_succ_of_one_le`, `Optimization.apgWeight_succ_eq_nesterovWeight`,
  `Optimization.apgWeight_sq_sub`, `Optimization.one_le_apgWeight`, `Optimization.apgWeight_pos`,
  `Optimization.half_add_one_le_apgWeight`, `Optimization.apgWeight_strictMono`.
* `Optimization.IsMonitoredProxGradSeq`, `Optimization.isMonitoredProxGradSeq_def`,
  `Optimization.isMonitoredProxGradSeq_iff`, `Optimization.IsMonotoneAPGSeq`,
  `Optimization.isMonotoneAPGSeq_def`, `Optimization.isMonotoneAPGSeq_iff`,
  `Optimization.IsMonotoneAPGSeq.isMonitoredProxGradSeq`.
* `Optimization.monitoredProxGrad_monitor_decrease`, `Optimization.monotoneAPG_monitor_decrease`,
  `Optimization.antitone_erealCompositeObj_of_isMonotoneAPGSeq`,
  `Optimization.omegaLimitSet_subset_critical_of_isMonitoredProxGradSeq`,
  `Optimization.omegaLimitSet_subset_critical_of_isMonotoneAPGSeq`,
  `Optimization.tendsto_of_omegaLimitSet_singleton_of_isMonotoneAPGSeq`,
  `Optimization.tendsto_of_unique_critical_in_omegaLimitSet_of_isMonotoneAPGSeq`.
* `Optimization.monotoneAPG_convex_rate`, `Optimization.monotoneAPG_convex_rate_of_two_le`.
* `Optimization.exists_nontrivial_isMonotoneAPGSeq`,
  `Optimization.exists_nontrivial_monotoneAPG_monitor_active`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### Extrapolation weights for Monotone APG -/

section ApgWeights

/-- Extrapolation weight sequence for Monotone APG: `0 ↦ 0`, `1 ↦ 1`, and
`t + 1 ↦ (1 + √(1 + 4 * apgWeight t ^ 2)) / 2` for `t ≥ 1`. -/
@[expose] def apgWeight : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | t + 2 => (1 + Real.sqrt (1 + 4 * apgWeight (t + 1) ^ 2)) / 2

/-- Definitional characterization of `Optimization.apgWeight`. -/
theorem apgWeight_def (t : ℕ) :
    apgWeight t =
      Nat.casesOn t 0 fun k ↦
        Nat.casesOn k 1 fun m ↦ (1 + Real.sqrt (1 + 4 * apgWeight (m + 1) ^ 2)) / 2 := by
  cases t with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Initial zero weight `apgWeight 0 = 0`. -/
@[simp, grind =]
theorem apgWeight_zero : apgWeight 0 = 0 := rfl

/-- Initial unit weight `apgWeight 1 = 1`. -/
@[simp, grind =]
theorem apgWeight_one : apgWeight 1 = 1 := rfl

/-- Recursive step `apgWeight (t + 2) = (1 + √(1 + 4 * apgWeight (t + 1) ^ 2)) / 2`. -/
@[simp, grind =]
theorem apgWeight_add_two (t : ℕ) :
    apgWeight (t + 2) = (1 + Real.sqrt (1 + 4 * apgWeight (t + 1) ^ 2)) / 2 := rfl

/-- Recursive step for `1 ≤ t`: `apgWeight (t + 1) = (1 + √(1 + 4 * apgWeight t ^ 2)) / 2`. -/
theorem apgWeight_succ_of_one_le {t : ℕ} (ht : 1 ≤ t) :
    apgWeight (t + 1) = (1 + Real.sqrt (1 + 4 * apgWeight t ^ 2)) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Bridge to `TauCeti.nesterovWeight`: `apgWeight (k + 1) = TauCeti.nesterovWeight k`. -/
theorem apgWeight_succ_eq_nesterovWeight (k : ℕ) :
    apgWeight (k + 1) = TauCeti.nesterovWeight k := by
  induction k with
  | zero => simp
  | succ k ih => rw [apgWeight_add_two, TauCeti.nesterovWeight_succ, ih]

/-- Fundamental quadratic identity `apgWeight (t + 1) ^ 2 - apgWeight (t + 1) = apgWeight t ^ 2`
for every `t : ℕ`. -/
theorem apgWeight_sq_sub (t : ℕ) :
    apgWeight (t + 1) ^ 2 - apgWeight (t + 1) = apgWeight t ^ 2 := by
  cases t with
  | zero => simp
  | succ k => simp only [apgWeight_succ_eq_nesterovWeight, TauCeti.nesterovWeight_sq_sub]

/-- Lower bound `1 ≤ apgWeight t` for all `t ≥ 1`. -/
theorem one_le_apgWeight {t : ℕ} (ht : 1 ≤ t) : 1 ≤ apgWeight t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [apgWeight_succ_eq_nesterovWeight]
  exact TauCeti.one_le_nesterovWeight k

/-- Strict positivity `0 < apgWeight t` for all `t ≥ 1`. -/
theorem apgWeight_pos {t : ℕ} (ht : 1 ≤ t) : 0 < apgWeight t :=
  zero_lt_one.trans_le (one_le_apgWeight ht)

/-- Linear growth lower bound `((t : ℝ) + 1) / 2 ≤ apgWeight t` for all `t ≥ 1`. -/
theorem half_add_one_le_apgWeight {t : ℕ} (ht : 1 ≤ t) : ((t : ℝ) + 1) / 2 ≤ apgWeight t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [apgWeight_succ_eq_nesterovWeight, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  exact TauCeti.half_add_two_le_nesterovWeight k

/-- Strict monotonicity of `Optimization.apgWeight` on `ℕ`. -/
theorem apgWeight_strictMono : StrictMono apgWeight :=
  strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      simpa [apgWeight_succ_eq_nesterovWeight] using
        TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self m)

end ApgWeights

/-! ### Monitored proximal gradient and Monotone APG trajectory predicates -/

section TrajectoryDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- General monitored proximal-gradient sequence `(x, z, v, η)` for minimizing `(f · : EReal) + h`
with stepsizes `s, u > 0` and arbitrary extrapolation sequence `η`. -/
@[expose] def IsMonitoredProxGradSeq (f : H → ℝ) (g : H → H) (h : H → EReal) (s u : ℝ)
    (x z v η : ℕ → H) : Prop :=
  0 < s ∧ 0 < u ∧
    ∀ t ≥ 1,
      z (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (η t - s • g (η t)) ∧
        v (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal u) (x t - u • g (x t)) ∧
        x (t + 1) = if (f (z (t + 1)) : EReal) + h (z (t + 1)) ≤
            (f (v (t + 1)) : EReal) + h (v (t + 1))
          then z (t + 1) else v (t + 1)

/-- Defining formula for `Optimization.IsMonitoredProxGradSeq`. -/
theorem isMonitoredProxGradSeq_def (f : H → ℝ) (g : H → H) (h : H → EReal) (s u : ℝ)
    (x z v η : ℕ → H) :
    IsMonitoredProxGradSeq f g h s u x z v η =
      (0 < s ∧ 0 < u ∧
        ∀ t ≥ 1,
          z (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (η t - s • g (η t)) ∧
            v (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal u) (x t - u • g (x t)) ∧
            x (t + 1) = if (f (z (t + 1)) : EReal) + h (z (t + 1)) ≤
                (f (v (t + 1)) : EReal) + h (v (t + 1))
              then z (t + 1) else v (t + 1)) := rfl

/-- Equivalence characterizing `Optimization.IsMonitoredProxGradSeq`. -/
theorem isMonitoredProxGradSeq_iff {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} :
    IsMonitoredProxGradSeq f g h s u x z v η ↔
      0 < s ∧ 0 < u ∧
        ∀ t ≥ 1,
          z (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (η t - s • g (η t)) ∧
            v (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal u) (x t - u • g (x t)) ∧
            x (t + 1) = if (f (z (t + 1)) : EReal) + h (z (t + 1)) ≤
                (f (v (t + 1)) : EReal) + h (v (t + 1))
              then z (t + 1) else v (t + 1) := Iff.rfl

/-- Nonconvex Monotone Accelerated Proximal Gradient (`Monotone APG`, Li & Lin 2015, Algorithm 2)
trajectory predicate for minimizing `(f · : EReal) + h` with stepsizes `s, u > 0`. -/
@[expose] def IsMonotoneAPGSeq (f : H → ℝ) (g : H → H) (h : H → EReal) (s u : ℝ)
    (x z v η : ℕ → H) : Prop :=
  x 1 = x 0 ∧ z 1 = x 0 ∧ η 0 = x 0 ∧ 0 < s ∧ 0 < u ∧
    ∀ t ≥ 1,
      η t = x t + (apgWeight (t - 1) / apgWeight t) • (z t - x t) +
          ((apgWeight (t - 1) - 1) / apgWeight t) • (x t - x (t - 1)) ∧
        z (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (η t - s • g (η t)) ∧
        v (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal u) (x t - u • g (x t)) ∧
        x (t + 1) = if (f (z (t + 1)) : EReal) + h (z (t + 1)) ≤
            (f (v (t + 1)) : EReal) + h (v (t + 1))
          then z (t + 1) else v (t + 1)

/-- Defining formula for `Optimization.IsMonotoneAPGSeq`. -/
theorem isMonotoneAPGSeq_def (f : H → ℝ) (g : H → H) (h : H → EReal) (s u : ℝ)
    (x z v η : ℕ → H) :
    IsMonotoneAPGSeq f g h s u x z v η =
      (x 1 = x 0 ∧ z 1 = x 0 ∧ η 0 = x 0 ∧ 0 < s ∧ 0 < u ∧
        ∀ t ≥ 1,
          η t = x t + (apgWeight (t - 1) / apgWeight t) • (z t - x t) +
              ((apgWeight (t - 1) - 1) / apgWeight t) • (x t - x (t - 1)) ∧
            z (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (η t - s • g (η t)) ∧
            v (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal u) (x t - u • g (x t)) ∧
            x (t + 1) = if (f (z (t + 1)) : EReal) + h (z (t + 1)) ≤
                (f (v (t + 1)) : EReal) + h (v (t + 1))
              then z (t + 1) else v (t + 1)) := rfl

/-- Equivalence characterizing `Optimization.IsMonotoneAPGSeq`. -/
theorem isMonotoneAPGSeq_iff {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} :
    IsMonotoneAPGSeq f g h s u x z v η ↔
      x 1 = x 0 ∧ z 1 = x 0 ∧ η 0 = x 0 ∧ 0 < s ∧ 0 < u ∧
        ∀ t ≥ 1,
          η t = x t + (apgWeight (t - 1) / apgWeight t) • (z t - x t) +
              ((apgWeight (t - 1) - 1) / apgWeight t) • (x t - x (t - 1)) ∧
            z (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (η t - s • g (η t)) ∧
            v (t + 1) ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal u) (x t - u • g (x t)) ∧
            x (t + 1) = if (f (z (t + 1)) : EReal) + h (z (t + 1)) ≤
                (f (v (t + 1)) : EReal) + h (v (t + 1))
              then z (t + 1) else v (t + 1) := Iff.rfl

namespace IsMonitoredProxGradSeq

/-- Monitor objective dominance: `F (x (t + 1)) ≤ F (v (t + 1))` for `t ≥ 1`. -/
theorem erealCompositeObj_x_succ_le_v_succ {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    {t : ℕ} (ht : 1 ≤ t) :
    (f (x (t + 1)) : EReal) + h (x (t + 1)) ≤ (f (v (t + 1)) : EReal) + h (v (t + 1)) := by
  rw [(hmon.2.2 t ht).2.2]; split_ifs with hle <;> [exact hle; exact le_rfl]

/-- Accelerated candidate objective dominance: `F (x (t + 1)) ≤ F (z (t + 1))` for `t ≥ 1`. -/
theorem erealCompositeObj_x_succ_le_z_succ {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    {t : ℕ} (ht : 1 ≤ t) :
    (f (x (t + 1)) : EReal) + h (x (t + 1)) ≤ (f (z (t + 1)) : EReal) + h (z (t + 1)) := by
  rw [(hmon.2.2 t ht).2.2]; split_ifs with hle <;> [exact le_rfl; exact (not_le.1 hle).le]

end IsMonitoredProxGradSeq

namespace IsMonotoneAPGSeq

/-- Every `IsMonotoneAPGSeq` is an `IsMonitoredProxGradSeq`. -/
theorem isMonitoredProxGradSeq {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} (hapg : IsMonotoneAPGSeq f g h s u x z v η) :
    IsMonitoredProxGradSeq f g h s u x z v η :=
  ⟨hapg.2.2.2.1, hapg.2.2.2.2.1, fun t ht ↦ (hapg.2.2.2.2.2 t ht).2⟩

/-- At step `t = 1`, the extrapolation point coincides with `x 1`: `η 1 = x 1`. -/
theorem eta_one {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} (hapg : IsMonotoneAPGSeq f g h s u x z v η) : η 1 = x 1 := by
  have h1 := (hapg.2.2.2.2.2 1 le_rfl).1
  rw [Nat.sub_self, apgWeight_zero, apgWeight_one, zero_div, zero_smul, add_zero, hapg.1,
    sub_self, smul_zero, add_zero] at h1
  exact h1.trans hapg.1.symm

end IsMonotoneAPGSeq

end TrajectoryDefs

/-! ### Monitor sufficient decrease and cluster criticality (Li & Lin 2015, Thm. 1) -/

section NonconvexConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Monitor sufficient decrease** for general monitored proximal-gradient sequences: for `t ≥ 1`,
`F (x (t + 1)) + ((1 / u - L) / 2 * ‖v (t + 1) - x t‖ ^ 2 : ℝ) ≤ F (x t)`. -/
theorem monitoredProxGrad_monitor_decrease {f : H → ℝ} {g : H → H} {h : H → EReal} {s u L : ℝ}
    {x z v η : ℕ → H} (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥)
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    (f (x (t + 1)) : EReal) + h (x (t + 1)) +
        (((1 / u - L) / 2 * ‖v (t + 1) - x t‖ ^ 2 : ℝ) : EReal) ≤
      (f (x t) : EReal) + h (x t) :=
  (add_le_add (hmon.erealCompositeObj_x_succ_le_v_succ ht) le_rfl).trans
    (PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent hmon.2.1 hbot
      (hsmooth (v (t + 1)) (x t)) (hmon.2.2 t ht).2.1)

/-- **Monitor sufficient decrease for Monotone APG**: for all `t ≥ 1`,
`F (x (t + 1)) + (((1 / u - L) / 2 * ‖v (t + 1) - x t‖ ^ 2 : ℝ) : EReal) ≤ F (x t)`. -/
theorem monotoneAPG_monitor_decrease {f : H → ℝ} {g : H → H} {h : H → EReal} {s u L : ℝ}
    {x z v η : ℕ → H} (hapg : IsMonotoneAPGSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥)
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    (f (x (t + 1)) : EReal) + h (x (t + 1)) +
        (((1 / u - L) / 2 * ‖v (t + 1) - x t‖ ^ 2 : ℝ) : EReal) ≤
      (f (x t) : EReal) + h (x t) :=
  monitoredProxGrad_monitor_decrease hapg.isMonitoredProxGradSeq hbot hsmooth ht

/-- Objective monotonicity `F (x (t + 1)) ≤ F (x t)` for `t ≥ 1` when `0 < L` and `u ≤ 1 / L`. -/
theorem antitone_erealCompositeObj_of_isMonotoneAPGSeq {f : H → ℝ} {g : H → H} {h : H → EReal}
    {s u L : ℝ} {x z v η : ℕ → H} (hapg : IsMonotoneAPGSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥)
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    (hL : 0 < L) (huL : u ≤ 1 / L) {t : ℕ} (ht : 1 ≤ t) :
    (f (x (t + 1)) : EReal) + h (x (t + 1)) ≤ (f (x t) : EReal) + h (x t) := by
  have hlu : L ≤ 1 / u := (le_one_div hL hapg.2.2.2.2.1).2 huL
  have hnn : (0 : EReal) ≤ (((1 / u - L) / 2 * ‖v (t + 1) - x t‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (mul_nonneg (by linarith) (sq_nonneg _))
  exact (le_add_of_nonneg_right hnn).trans (monotoneAPG_monitor_decrease hapg hbot hsmooth ht)

private lemma apply_v_succ_ne_top {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀, h y₀ ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) :
    h (v (t + 1)) ≠ ⊤ :=
  TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent (hmon.2.2 t ht).2.1
    (TauCeti.moreauYosida_ne_top_of_isProper (TauCeti.isProper_iff.2 ⟨hbot, hdom⟩)
      (Real.toNNReal_pos.2 hmon.2.1) _)

private lemma apply_x_succ_ne_top {f : H → ℝ} {g : H → H} {h : H → EReal} {s u : ℝ}
    {x z v η : ℕ → H} (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀, h y₀ ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) :
    (f (x (t + 1)) : EReal) + h (x (t + 1)) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (EReal.add_ne_top (EReal.coe_ne_top _) (apply_v_succ_ne_top hmon hbot hdom ht))
    (hmon.erealCompositeObj_x_succ_le_v_succ ht)

private lemma summable_monitor_step_sq_of_isMonitoredProxGradSeq {f : H → ℝ} {g : H → H}
    {h : H → EReal} {s u L : ℝ} {x z v η : ℕ → H}
    (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀, h y₀ ≠ ⊤)
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    (hL : 0 < L) (huL : u < 1 / L)
    (hbdd : BddBelow (range (fun w ↦ ((f w : EReal) + h w).toReal))) :
    Summable (fun t ↦ ‖v (t + 1) - x t‖ ^ 2) := by
  obtain ⟨m, hm⟩ := hbdd
  have hm' : ∀ w, m ≤ ((f w : EReal) + h w).toReal := fun w ↦ hm (mem_range_self w)
  let c : ℝ := (1 / u - L) / 2
  have hc_pos : 0 < c := by have := (lt_one_div hL hmon.2.1).2 huL; dsimp [c]; linarith
  have hF_bot : ∀ w, (f w : EReal) + h w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hbot w⟩
  have hF_top : ∀ k : ℕ, (f (x (k + 2)) : EReal) + h (x (k + 2)) ≠ ⊤ := fun k ↦
    apply_x_succ_ne_top hmon hbot hdom (Nat.le_add_left 1 k)
  have hstep : ∀ k : ℕ,
      ((f (x (k + 3)) : EReal) + h (x (k + 3))).toReal + c * ‖v (k + 3) - x (k + 2)‖ ^ 2 ≤
        ((f (x (k + 2)) : EReal) + h (x (k + 2))).toReal := fun k ↦ by
    have hdesc := monitoredProxGrad_monitor_decrease hmon hbot hsmooth (t := k + 2)
      (Nat.le_add_left 1 (k + 1))
    rw [← EReal.coe_toReal (hF_top (k + 1)) (hF_bot _),
      ← EReal.coe_toReal (hF_top k) (hF_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hdesc
    exact hdesc
  have hsum_le : ∀ N : ℕ, (∑ k ∈ Finset.range N, c * ‖v (k + 3) - x (k + 2)‖ ^ 2) ≤
      ((f (x 2) : EReal) + h (x 2)).toReal - m := fun N ↦ by
    have htel : (∑ k ∈ Finset.range N, c * ‖v (k + 3) - x (k + 2)‖ ^ 2) ≤
        ((f (x 2) : EReal) + h (x 2)).toReal -
          ((f (x (N + 2)) : EReal) + h (x (N + 2))).toReal := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ]; linarith [hstep N]
    linarith [hm' (x (N + 2))]
  have hsumm_c := summable_of_sum_range_le (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hsum_le
  exact (summable_nat_add_iff 2).1 ((hsumm_c.const_smul c⁻¹).congr fun k ↦ by
    dsimp [c]; rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])

private lemma tendsto_erealCompositeObj_of_subseq {f : H → ℝ} {g : H → H} {h : H → EReal}
    {s u L : ℝ} {x z v η : ℕ → H} (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hlsc : LowerSemicontinuous h) (hdom : ∃ y₀, h y₀ ≠ ⊤)
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖)
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    (hL : 0 < L) (huL : u < 1 / L)
    (hbdd : BddBelow (range (fun w ↦ ((f w : EReal) + h w).toReal)))
    {xStar : H} {τ : ℕ → ℕ} (hτ_ge : ∀ j, 2 ≤ τ j) (hτ_top : Tendsto τ atTop atTop)
    (hx_lim : Tendsto (fun j ↦ x (τ j)) atTop (𝓝 xStar))
    (hv_lim : Tendsto (fun j ↦ v (τ j + 1)) atTop (𝓝 xStar)) :
    ((f xStar : EReal) + h xStar ≠ ⊥ ∧ (f xStar : EReal) + h xStar ≠ ⊤) ∧
      Tendsto (fun j ↦ ((f (v (τ j + 1)) : EReal) + h (v (τ j + 1))).toReal) atTop
        (𝓝 ((f xStar : EReal) + h xStar).toReal) := by
  have hF_bot : ∀ w, (f w : EReal) + h w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hbot w⟩
  have hF_top : ∀ k : ℕ, (f (x (k + 2)) : EReal) + h (x (k + 2)) ≠ ⊤ := fun k ↦
    apply_x_succ_ne_top hmon hbot hdom (Nat.le_add_left 1 k)
  have hv_top : ∀ j : ℕ, (f (v (τ j + 1)) : EReal) + h (v (τ j + 1)) ≠ ⊤ := fun j ↦
    EReal.add_ne_top (EReal.coe_ne_top _)
      (apply_v_succ_ne_top hmon hbot hdom (by have := hτ_ge j; omega))
  have hcoef : 0 ≤ (1 / u - L) / 2 := by
    have := (lt_one_div hL hmon.2.1).2 huL; linarith
  let e : ℕ → ℝ := fun k ↦ ((f (x (k + 2)) : EReal) + h (x (k + 2))).toReal
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    have hnn : (0 : EReal) ≤ (((1 / u - L) / 2 * ‖v (k + 3) - x (k + 2)‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (mul_nonneg hcoef (sq_nonneg _))
    have hle := (le_add_of_nonneg_right hnn).trans
      (monitoredProxGrad_monitor_decrease hmon hbot hsmooth (t := k + 2)
        (Nat.le_add_left 1 (k + 1)))
    dsimp [e]
    rw [← EReal.coe_toReal (hF_top (k + 1)) (hF_bot _),
      ← EReal.coe_toReal (hF_top k) (hF_bot _), EReal.coe_le_coe_iff] at hle
    exact hle
  obtain ⟨m, hm⟩ := hbdd
  let c_star : ℝ := ⨅ k, e k
  have he_lim : Tendsto e atTop (𝓝 c_star) :=
    tendsto_atTop_ciInf he_anti ⟨m, by rintro _ ⟨k, rfl⟩; exact hm (mem_range_self _)⟩
  have hτ_sub : ∀ d : ℕ, Tendsto (fun j ↦ τ j - d) atTop atTop := fun d ↦ by
    rw [tendsto_atTop_atTop] at hτ_top ⊢
    intro N; obtain ⟨J, hJ⟩ := hτ_top (N + d); exact ⟨J, fun j hj ↦ by have := hJ j hj; omega⟩
  have hxτ_lim : Tendsto (fun j ↦ ((f (x (τ j)) : EReal) + h (x (τ j))).toReal)
      atTop (𝓝 c_star) :=
    (he_lim.comp (hτ_sub 2)).congr fun j ↦ by
      have hj := hτ_ge j; dsimp [e]; rw [show τ j - 2 + 2 = τ j by omega]
  have hxτ1_lim : Tendsto (fun j ↦ ((f (x (τ j + 1)) : EReal) + h (x (τ j + 1))).toReal)
      atTop (𝓝 c_star) :=
    (he_lim.comp (hτ_sub 1)).congr fun j ↦ by
      have hj := hτ_ge j; dsimp [e]; rw [show τ j - 1 + 2 = τ j + 1 by omega]
  have hv_val_lim : Tendsto (fun j ↦ ((f (v (τ j + 1)) : EReal) + h (v (τ j + 1))).toReal)
      atTop (𝓝 c_star) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hxτ1_lim hxτ_lim (fun j ↦ ?_) (fun j ↦ ?_)
    · have hj := hτ_ge j
      have hle := hmon.erealCompositeObj_x_succ_le_v_succ (t := τ j) (by omega)
      rw [← EReal.coe_toReal ((show τ j + 1 = (τ j - 1) + 2 by omega) ▸ hF_top (τ j - 1))
        (hF_bot _), ← EReal.coe_toReal (hv_top j) (hF_bot _), EReal.coe_le_coe_iff] at hle
      exact hle
    · have hj := hτ_ge j
      have hnn : (0 : EReal) ≤
          (((1 / u - L) / 2 * ‖v (τ j + 1) - x (τ j)‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg hcoef (sq_nonneg _))
      have hle := (le_add_of_nonneg_right hnn).trans
        (PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent hmon.2.1 hbot
          (hsmooth (v (τ j + 1)) (x (τ j))) (hmon.2.2 (τ j) (by omega)).2.1)
      have hFτ : (f (x (τ j)) : EReal) + h (x (τ j)) ≠ ⊤ := by
        rw [show τ j = (τ j - 2) + 2 by omega]; exact hF_top (τ j - 2)
      rw [← EReal.coe_toReal (hv_top j) (hF_bot _),
        ← EReal.coe_toReal hFτ (hF_bot _), EReal.coe_le_coe_iff] at hle
      exact hle
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun y ↦ (hf y).continuousAt
  have hle_c : (f xStar : EReal) + h xStar ≤ (c_star : EReal) := by
    by_contra! hlt
    obtain ⟨q, hq_gt, hq_lt⟩ : ∃ q : ℝ, c_star - f xStar < q ∧ (q : EReal) < h xStar := by
      rcases eq_or_ne (h xStar) ⊤ with htop | htop
      · exact ⟨c_star - f xStar + 1, by linarith, by rw [htop]; exact EReal.coe_lt_top _⟩
      · have hlt' : (c_star : EReal) < ((f xStar + (h xStar).toReal : ℝ) : EReal) := by
          simpa [EReal.coe_add, EReal.coe_toReal htop (hbot xStar)] using hlt
        have hr : c_star - f xStar < (h xStar).toReal :=
          by linarith [EReal.coe_lt_coe_iff.1 hlt']
        let q : ℝ := (c_star - f xStar + (h xStar).toReal) / 2
        refine ⟨q, by dsimp [q]; linarith, ?_⟩
        rw [← EReal.coe_toReal htop (hbot xStar), EReal.coe_lt_coe_iff]; dsimp [q]; linarith
    let ε : ℝ := (q - (c_star - f xStar)) / 2
    have hlo : f xStar - ε < f xStar := by dsimp [ε]; linarith
    have hhi : c_star < c_star + ε := by dsimp [ε]; linarith
    obtain ⟨j, hhj, hfj, hvj⟩ := ((hv_lim.eventually (hlsc xStar (q : EReal) hq_lt)).and
      ((((hf_cont.tendsto xStar).comp hv_lim).eventually (Ioi_mem_nhds hlo)).and
      (hv_val_lim.eventually (Iio_mem_nhds hhi)))).exists
    have hF_gt : ((c_star + ε : ℝ) : EReal) < (f (v (τ j + 1)) : EReal) + h (v (τ j + 1)) := by
      rw [show c_star + ε = (f xStar - ε) + q by dsimp [ε]; ring, EReal.coe_add]
      exact EReal.add_lt_add (EReal.coe_lt_coe_iff.2 hfj) hhj
    rw [← EReal.coe_toReal (hv_top j) (hF_bot _), EReal.coe_lt_coe_iff] at hF_gt
    exact absurd hF_gt (not_lt.2 (le_of_lt hvj))
  have hxStar_top : (f xStar : EReal) + h xStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top c_star) hle_c
  have hx_h_top : h xStar ≠ ⊤ := fun htop ↦ hxStar_top (by simp [htop])
  have hge_c : c_star ≤ ((f xStar : EReal) + h xStar).toReal := by
    have hτ_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hmon.2.1.le
    have hmin_le : ∀ j : ℕ, ((f (v (τ j + 1)) : EReal) + h (v (τ j + 1))).toReal +
          dist (x (τ j) - u • g (x (τ j))) (v (τ j + 1)) ^ 2 / (2 * u) ≤
        f (v (τ j + 1)) + (h xStar).toReal +
          dist (x (τ j) - u • g (x (τ j))) xStar ^ 2 / (2 * u) := fun j ↦ by
      have hj := hτ_ge j
      have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent
        (Real.toNNReal_pos.2 hmon.2.1) (hmon.2.2 (τ j) (by omega)).2.1 xStar
      have hv_h_top := apply_v_succ_ne_top hmon hbot hdom (by omega : 1 ≤ τ j)
      rw [hτ_coe, ← EReal.coe_toReal hv_h_top (hbot _), ← EReal.coe_toReal hx_h_top (hbot _),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      have hFv : ((f (v (τ j + 1)) : EReal) + h (v (τ j + 1))).toReal =
          f (v (τ j + 1)) + (h (v (τ j + 1))).toReal := by
        rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hv_h_top (hbot _),
          EReal.toReal_coe]
      linarith
    have hg_cont : Continuous g := Metric.continuous_iff.2 fun y ε hε ↦ ⟨ε / L, div_pos hε hL,
      fun w hw ↦ by
        rw [dist_eq_norm] at hw ⊢
        calc ‖g w - g y‖ ≤ L * ‖w - y‖ := hg w y
          _ < L * (ε / L) := mul_lt_mul_of_pos_left hw hL
          _ = ε := mul_div_cancel₀ ε hL.ne'⟩
    have hc_lim := hx_lim.sub ((tendsto_const_nhds (x := u)).smul
      ((hg_cont.tendsto xStar).comp hx_lim))
    have hlim_le := le_of_tendsto_of_tendsto
      (hv_val_lim.add (((hc_lim.dist hv_lim).pow 2).div_const (2 * u)))
      ((((hf_cont.tendsto xStar).comp hv_lim).add tendsto_const_nhds).add
        (((hc_lim.dist tendsto_const_nhds).pow 2).div_const (2 * u)))
      (Eventually.of_forall hmin_le)
    have hFx : ((f xStar : EReal) + h xStar).toReal = f xStar + (h xStar).toReal := by
      rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hx_h_top (hbot _),
        EReal.toReal_coe]
    linarith
  have hFx_le_c : ((f xStar : EReal) + h xStar).toReal ≤ c_star := by
    rw [← EReal.coe_toReal hxStar_top (hF_bot _), EReal.coe_le_coe_iff] at hle_c; exact hle_c
  exact ⟨⟨hF_bot xStar, hxStar_top⟩, (le_antisymm hFx_le_c hge_c) ▸ hv_val_lim⟩

/-- **Omega-limit criticality (Li & Lin 2015, Theorem 1)** for general monitored proximal-gradient
sequences: `‖v (t + 1) - x t‖ ^ 2` is summable and every cluster point of `x` is a limiting
critical point of `(f · : EReal) + h`. -/
theorem omegaLimitSet_subset_critical_of_isMonitoredProxGradSeq {f : H → ℝ} {g : H → H}
    {h : H → EReal} {s u L : ℝ} {x z v η : ℕ → H}
    (hmon : IsMonitoredProxGradSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hlsc : LowerSemicontinuous h) (hdom : ∃ y₀, h y₀ ≠ ⊤)
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖)
    (hL : 0 < L) (huL : u < 1 / L)
    (hbdd : BddBelow (range (fun w ↦ ((f w : EReal) + h w).toReal))) :
    Summable (fun t ↦ ‖v (t + 1) - x t‖ ^ 2) ∧
      ∀ xStar ∈ PaperLib.Optimization.omegaLimitSet x,
        (0 : H →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun w ↦ (f w : EReal) + h w) xStar := by
  have hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2 := fun a b ↦
    TauCeti.apply_le_add_inner_add_div_norm_sq hf hg b a
  have hsumm :=
    summable_monitor_step_sq_of_isMonitoredProxGradSeq hmon hbot hdom hsmooth hL huL hbdd
  refine ⟨hsumm, fun xStar hxStar ↦ ?_⟩
  rw [PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq] at hxStar
  obtain ⟨σ, hσ_mono, hσ_lim⟩ := hxStar
  let τ : ℕ → ℕ := fun j ↦ σ (j + 2)
  have hτ_ge : ∀ j, 2 ≤ τ j := fun j ↦
    Nat.le_trans (Nat.le_add_left 2 j) (hσ_mono.id_le (j + 2))
  have hτ_top : Tendsto τ atTop atTop := hσ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 2)
  have hx_lim : Tendsto (fun j ↦ x (τ j)) atTop (𝓝 xStar) :=
    hσ_lim.comp (tendsto_add_atTop_nat 2)
  have hv_diff_lim : Tendsto (fun j ↦ ‖v (τ j + 1) - x (τ j)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (hsumm.tendsto_atTop_zero.comp hτ_top)
  have hv_lim : Tendsto (fun j ↦ v (τ j + 1)) atTop (𝓝 xStar) := by
    simpa using hx_lim.add (tendsto_zero_iff_norm_tendsto_zero.2 hv_diff_lim)
  obtain ⟨⟨hF_bot, hF_top⟩, hv_val_lim⟩ := tendsto_erealCompositeObj_of_subseq hmon hbot hlsc hdom
    hf hg hsmooth hL huL hbdd hτ_ge hτ_top hx_lim hv_lim
  let y : ℕ → H := fun j ↦ v (τ j + 1)
  let w : ℕ → H →L[ℝ] ℝ := fun j ↦
    innerSL ℝ ((1 / u) • (x (τ j) - y j) + (g (y j) - g (x (τ j))))
  have hcont_fderiv : ∀ q : H, ContinuousAt (fderiv ℝ f) q := fun q ↦ by
    rw [show fderiv ℝ f = fun a ↦ innerSL ℝ (g a) from funext fun a ↦ (hf a).fderiv]
    refine (innerSL ℝ (E := H)).continuous.continuousAt.comp (Metric.continuousAt_iff.2 fun ε hε ↦
      ⟨ε / L, div_pos hε hL, fun a ha ↦ ?_⟩)
    rw [dist_eq_norm] at ha ⊢
    calc ‖g a - g q‖ ≤ L * ‖a - q‖ := hg a q
      _ < L * (ε / L) := mul_lt_mul_of_pos_left ha hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hw_mem : ∀ j, w j ∈ VariationalAnalysis.limitingSubdiff (fun q ↦ (f q : EReal) + h q)
      (y j) := fun j ↦ by
    have hj := hτ_ge j
    have hy_top : h (y j) ≠ ⊤ := apply_v_succ_ne_top hmon hbot hdom (by omega)
    have hlim_h := VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff h (y j)
      (PaperLib.Optimization.innerSL_prox_mem_frechetSubdiff
        hmon.2.1 hbot hy_top (hmon.2.2 (τ j) (by omega)).2.1)
    rw [show (fun q ↦ (f q : EReal) + h q) = fun q ↦ h q + (f q : EReal) from
        funext fun _ ↦ add_comm _ _,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
        (hf (y j)) (Eventually.of_forall fun q ↦ (hf q).differentiableAt) (hcont_fderiv (y j))]
    have hsub_eq : w j - innerSL ℝ (g (y j)) =
        innerSL ℝ ((1 / u) • (x (τ j) - y j) - g (x (τ j))) := by
      ext q; simp only [w, sub_apply, innerSL_apply_apply]
      rw [← inner_sub_left]; congr 1; abel
    rwa [hsub_eq]
  have hw_lim : Tendsto w atTop (𝓝 (0 : H →L[ℝ] ℝ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hv_diff_lim.const_mul (1 / u + L))
      (fun j ↦ norm_nonneg (w j)) fun j ↦ ?_
    calc ‖w j‖
        ≤ ‖(1 / u) • (x (τ j) - y j) + (g (y j) - g (x (τ j)))‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q ↦
            by rw [innerSL_apply_apply]; exact abs_real_inner_le_norm _ q
      _ ≤ ‖(1 / u) • (x (τ j) - y j)‖ + ‖g (y j) - g (x (τ j))‖ := norm_add_le _ _
      _ ≤ (1 / u) * ‖y j - x (τ j)‖ + L * ‖y j - x (τ j)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (one_div_pos.2 hmon.2.1).le, norm_sub_rev (x (τ j))]
          exact add_le_add le_rfl (hg (y j) (x (τ j)))
      _ = (1 / u + L) * ‖v (τ j + 1) - x (τ j)‖ := by dsimp [y]; ring
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto hF_bot hF_top hw_mem hv_lim
    hv_val_lim hw_lim

/-- **Omega-limit criticality for Monotone APG (Li & Lin 2015, Theorem 1)**:
`Summable (fun t ↦ ‖v (t + 1) - x t‖ ^ 2)` and every `xStar ∈ PaperLib.Optimization.omegaLimitSet x`
is a limiting critical point `(0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff F xStar`. -/
theorem omegaLimitSet_subset_critical_of_isMonotoneAPGSeq {f : H → ℝ} {g : H → H}
    {h : H → EReal} {s u L : ℝ} {x z v η : ℕ → H}
    (hapg : IsMonotoneAPGSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hlsc : LowerSemicontinuous h) (hdom : ∃ y₀, h y₀ ≠ ⊤)
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖)
    (hL : 0 < L) (huL : u < 1 / L)
    (hbdd : BddBelow (range (fun w ↦ ((f w : EReal) + h w).toReal))) :
    Summable (fun t ↦ ‖v (t + 1) - x t‖ ^ 2) ∧
      ∀ xStar ∈ PaperLib.Optimization.omegaLimitSet x,
        (0 : H →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun w ↦ (f w : EReal) + h w) xStar :=
  omegaLimitSet_subset_critical_of_isMonitoredProxGradSeq hapg.isMonitoredProxGradSeq
    hbot hlsc hdom hf hg hL huL hbdd

/-- **Trajectory convergence from singleton omega-limit set**: on a finite-dimensional Hilbert
space, any bounded sequence `x` with `PaperLib.Optimization.omegaLimitSet x = {xStar}` converges
to `xStar`. -/
theorem tendsto_of_omegaLimitSet_singleton_of_isMonotoneAPGSeq [FiniteDimensional ℝ H]
    {x : ℕ → H} {xStar : H}
    (hbdd : Bornology.IsBounded (range x))
    (hΩ : PaperLib.Optimization.omegaLimitSet x = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  have hinf := PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd
  rw [hΩ] at hinf
  simp only [Metric.infDist_singleton] at hinf
  exact tendsto_iff_dist_tendsto_zero.2 hinf

/-- **Trajectory convergence to a unique critical cluster point**: on a finite-dimensional Hilbert
space, if `x` is a bounded Monotone APG sequence (`u < 1 / L`) and `xStar` is the unique critical
point of `F w = (f w : EReal) + h w` in `PaperLib.Optimization.omegaLimitSet x`, then `x` converges
to `xStar`. -/
theorem tendsto_of_unique_critical_in_omegaLimitSet_of_isMonotoneAPGSeq [FiniteDimensional ℝ H]
    {f : H → ℝ} {g : H → H} {h : H → EReal} {s u L : ℝ} {x z v η : ℕ → H} {xStar : H}
    (hapg : IsMonotoneAPGSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥) (hlsc : LowerSemicontinuous h) (hdom : ∃ y₀, h y₀ ≠ ⊤)
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖)
    (hL : 0 < L) (huL : u < 1 / L)
    (hbdd_val : BddBelow (range (fun w ↦ ((f w : EReal) + h w).toReal)))
    (hbdd_x : Bornology.IsBounded (range x))
    (huniq : ∀ y ∈ PaperLib.Optimization.omegaLimitSet x,
      (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (fun w ↦ (f w : EReal) + h w) y →
        y = xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  have hcrit := (omegaLimitSet_subset_critical_of_isMonotoneAPGSeq hapg hbot hlsc hdom
    hf hg hL huL hbdd_val).2
  obtain ⟨y₀, hy₀⟩ := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd_x
  have hy₀_eq : y₀ = xStar := huniq y₀ hy₀ (hcrit y₀ hy₀)
  exact tendsto_of_omegaLimitSet_singleton_of_isMonotoneAPGSeq hbdd_x (by
    ext y; exact ⟨fun hy ↦ huniq y hy (hcrit y hy), fun hy ↦ hy ▸ hy₀_eq ▸ hy₀⟩)

end NonconvexConvergence

/-! ### Convex $O(1 / t^2)$ convergence rate (Li & Lin 2015, Theorem 2) -/

section ConvexRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma two_mul_compositeObj_sub_le_of_mem_resolvent {f : H → ℝ} {g : H → H}
    {h : H → EReal} {L s : ℝ} (hs : 0 < s) (hprop : TauCeti.IsProper h)
    (hconv_h : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    (hf_conv : ∀ a b, f a + ⟪g a, b - a⟫ ≤ f b)
    (hL : 0 < L) (hsL : s ≤ 1 / L) {y p q : H}
    (hp : p ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal s) (y - s • g y))
    (hq : h q ≠ ⊤) :
    h p ≠ ⊤ ∧
      2 * s * (TauCeti.compositeObj f h p - TauCeti.compositeObj f h q) ≤
        ‖y - q‖ ^ 2 - ‖p - q‖ ^ 2 := by
  have hbot : ∀ w, h w ≠ ⊥ := (TauCeti.isProper_iff.1 hprop).1
  have hτ : (0 : ℝ≥0) < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hτ_coe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  have hp_top : h p ≠ ⊤ := TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent hp
    (TauCeti.moreauYosida_ne_top_of_isProper hprop hτ _)
  refine ⟨hp_top, ?_⟩
  have hmin := TauCeti.apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent hprop hconv_h hτ hp q
  rw [hτ_coe, ← EReal.coe_toReal hp_top (hbot p), ← EReal.coe_toReal hq (hbot q),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have h2s : 0 < 2 * s := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmin h2s.le
  rw [show 2 * s * ((h p).toReal + ‖y - s • g y - p‖ ^ 2 / (2 * s) + ‖q - p‖ ^ 2 / (2 * s)) =
      2 * s * (h p).toReal + ‖y - s • g y - p‖ ^ 2 + ‖q - p‖ ^ 2 by field_simp [h2s.ne'],
    show 2 * s * ((h q).toReal + ‖y - s • g y - q‖ ^ 2 / (2 * s)) =
      2 * s * (h q).toReal + ‖y - s • g y - q‖ ^ 2 by field_simp [h2s.ne']] at hmul
  have hexp : ∀ w : H, ‖y - s • g y - w‖ ^ 2 =
      ‖w - y‖ ^ 2 + 2 * s * ⟪g y, w - y⟫ + s ^ 2 * ‖g y‖ ^ 2 := fun w ↦ by
    rw [show y - s • g y - w = -(w - y) - s • g y by abel, norm_sub_sq_real, norm_neg,
      norm_smul, Real.norm_of_nonneg hs.le, inner_neg_left, real_inner_smul_right,
      real_inner_comm (w - y) (g y)]
    ring
  rw [hexp p, hexp q, norm_sub_rev q y, norm_sub_rev q p] at hmul
  have hsm := mul_le_mul_of_nonneg_left (hsmooth p y) h2s.le
  have hcv := mul_le_mul_of_nonneg_left (hf_conv y q) h2s.le
  rw [show 2 * s * (f y + ⟪g y, p - y⟫ + L / 2 * ‖p - y‖ ^ 2) =
      2 * s * f y + 2 * s * ⟪g y, p - y⟫ + s * L * ‖p - y‖ ^ 2 by ring] at hsm
  rw [show 2 * s * (f y + ⟪g y, q - y⟫) = 2 * s * f y + 2 * s * ⟪g y, q - y⟫ by ring] at hcv
  have hdrop : 0 ≤ (1 - s * L) * ‖p - y‖ ^ 2 :=
    mul_nonneg (sub_nonneg.2 ((le_div_iff₀ hL).1 hsL)) (sq_nonneg _)
  rw [show 2 * s * (TauCeti.compositeObj f h p - TauCeti.compositeObj f h q) =
      2 * s * f p + 2 * s * (h p).toReal - 2 * s * f q - 2 * s * (h q).toReal by
    simp only [TauCeti.compositeObj_def]; ring]
  linarith

/-- **Convex $O(1 / t^2)$ convergence rate for Monotone APG (Li & Lin 2015, Theorem 2)**:
when `f` is convex, `h` has convex epigraph, `s ≤ 1 / L` (`0 < L`), and `xStar` minimizes
`F w := (f w : EReal) + h w` on `H`, every iterate `x (t + 1)` with `t ≥ 1` satisfies
`(F (x (t + 1))).toReal - (F xStar).toReal ≤ 2 * ‖x 1 - xStar‖ ^ 2 / (s * ((t : ℝ) + 1) ^ 2)`. -/
theorem monotoneAPG_convex_rate {f : H → ℝ} {g : H → H} {h : H → EReal} {s u L : ℝ}
    {x z v η : ℕ → H} {xStar : H}
    (hapg : IsMonotoneAPGSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥)
    (hconv_h : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    (hf_conv : ∀ a b, f a + ⟪g a, b - a⟫ ≤ f b)
    (hL : 0 < L) (hsL : s ≤ 1 / L)
    (hxStar : ∀ w, (f xStar : EReal) + h xStar ≤ (f w : EReal) + h w)
    {t : ℕ} (ht : 1 ≤ t) :
    ((f (x (t + 1)) : EReal) + h (x (t + 1))).toReal -
        ((f xStar : EReal) + h xStar).toReal ≤
      2 * ‖x 1 - xStar‖ ^ 2 / (s * ((t : ℝ) + 1) ^ 2) := by
  have hs : 0 < s := hapg.2.2.2.1
  rcases eq_or_ne (h xStar) ⊤ with hxStar_top | hxStar_top
  · have htop_all : ∀ w, (f w : EReal) + h w = ⊤ := fun w ↦ by
      have hle := hxStar w; rw [hxStar_top, EReal.coe_add_top, top_le_iff] at hle; exact hle
    rw [htop_all (x (t + 1)), htop_all xStar, EReal.toReal_top, sub_zero]; positivity
  have hprop : TauCeti.IsProper h := TauCeti.isProper_iff.2 ⟨hbot, ⟨xStar, hxStar_top⟩⟩
  have hF_toReal : ∀ {w : H}, h w ≠ ⊤ →
      ((f w : EReal) + h w).toReal = TauCeti.compositeObj f h w := fun {w} hw ↦ by
    change (TauCeti.erealCompositeObj f h w).toReal = TauCeti.compositeObj f h w
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot w) hw, EReal.toReal_coe]
  have hmin_real : ∀ {w : H}, h w ≠ ⊤ →
      TauCeti.compositeObj f h xStar ≤ TauCeti.compositeObj f h w := fun {w} hw ↦ by
    have hle : TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h w := hxStar w
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot xStar) hxStar_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot w) hw, EReal.coe_le_coe_iff] at hle
    exact hle
  let anchor : ℕ → H := fun k ↦ x (k + 1) + apgWeight (k + 1) • (z (k + 2) - x (k + 1))
  let lyap : ℕ → ℝ := fun k ↦
    2 * s * apgWeight (k + 1) ^ 2 * (TauCeti.compositeObj f h (x (k + 2)) -
      TauCeti.compositeObj f h xStar) + ‖anchor k - xStar‖ ^ 2
  have hz_step : ∀ k : ℕ, h (z (k + 2)) ≠ ⊤ ∧ h (x (k + 2)) ≠ ⊤ ∧
      TauCeti.compositeObj f h (x (k + 2)) ≤ TauCeti.compositeObj f h (z (k + 2)) := fun k ↦ by
    have hz_top : h (z (k + 2)) ≠ ⊤ := TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent
      (hapg.2.2.2.2.2 (k + 1) (Nat.le_add_left 1 k)).2.1
      (TauCeti.moreauYosida_ne_top_of_isProper hprop (Real.toNNReal_pos.2 hs) _)
    have hle : TauCeti.erealCompositeObj f h (x (k + 2)) ≤
        TauCeti.erealCompositeObj f h (z (k + 2)) :=
      hapg.isMonitoredProxGradSeq.erealCompositeObj_x_succ_le_z_succ
        (t := k + 1) (Nat.le_add_left 1 k)
    have hx_F_top := ne_top_of_le_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hz_top) hle
    have hx_top : h (x (k + 2)) ≠ ⊤ := fun htop ↦ hx_F_top (by simp [htop])
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot _) hx_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot _) hz_top, EReal.coe_le_coe_iff] at hle
    exact ⟨hz_top, hx_top, hle⟩
  have hlyap_zero : lyap 0 ≤ ‖x 1 - xStar‖ ^ 2 := by
    obtain ⟨_, _, hxz⟩ := hz_step 0
    have h3 := (two_mul_compositeObj_sub_le_of_mem_resolvent hs hprop hconv_h hsmooth hf_conv
      hL hsL (hapg.2.2.2.2.2 1 le_rfl).2.1 hxStar_top).2
    rw [hapg.eta_one] at h3
    dsimp [lyap]
    rw [show anchor 0 = z 2 by simp [anchor], one_pow, mul_one]
    have h2s_xz := mul_le_mul_of_nonneg_left (sub_le_sub_right hxz (TauCeti.compositeObj f h xStar))
      (by positivity : (0 : ℝ) ≤ 2 * s)
    linarith
  have hlyap_succ : ∀ k : ℕ, lyap (k + 1) ≤ lyap k := fun k ↦ by
    have hk2 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
    let w : ℝ := apgWeight (k + 2)
    have hw_ge1 : 1 ≤ w := one_le_apgWeight hk2
    have hw_pos : 0 < w := zero_lt_one.trans_le hw_ge1
    have hw_ne : w ≠ 0 := hw_pos.ne'
    let q : H := (1 - w⁻¹) • x (k + 2) + w⁻¹ • xStar
    have h1w_nn : 0 ≤ 1 - w⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hw_ge1)
    have hw_inv_nn : 0 ≤ w⁻¹ := inv_nonneg.2 hw_pos.le
    obtain ⟨_, hx_k2_top, _⟩ := hz_step k
    obtain ⟨_, _, hxz_k3⟩ := hz_step (k + 1)
    have hq_epi := TauCeti.le_coe_of_convex_epigraph hconv_h hx_k2_top hxStar_top
      h1w_nn hw_inv_nn (sub_add_cancel 1 w⁻¹)
    have hq_top : h q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq_epi
    have hq_toReal :
        (h q).toReal ≤ (1 - w⁻¹) * (h (x (k + 2))).toReal + w⁻¹ * (h xStar).toReal := by
      have h' := hq_epi
      rw [← EReal.coe_toReal hq_top (hbot q), EReal.coe_le_coe_iff] at h'; exact h'
    have hfq : f q ≤ (1 - w⁻¹) * f (x (k + 2)) + w⁻¹ * f xStar := by
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hf_conv q (x (k + 2))) h1w_nn)
        (mul_le_mul_of_nonneg_left (hf_conv q xStar) hw_inv_nn)
      have hzero : (1 - w⁻¹) • (x (k + 2) - q) + w⁻¹ • (xStar - q) = 0 := by dsimp [q]; module
      have hinner_zero : (1 - w⁻¹) * ⟪g q, x (k + 2) - q⟫ + w⁻¹ * ⟪g q, xStar - q⟫ = 0 := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
          inner_zero_right]
      linarith
    have hFq : TauCeti.compositeObj f h q ≤
        (1 - w⁻¹) * TauCeti.compositeObj f h (x (k + 2)) +
          w⁻¹ * TauCeti.compositeObj f h xStar := by
      simp only [TauCeti.compositeObj_def]; linarith
    have h3 := (two_mul_compositeObj_sub_le_of_mem_resolvent hs hprop hconv_h hsmooth hf_conv
      hL hsL (hapg.2.2.2.2.2 (k + 2) hk2).2.1 hq_top).2
    have hmul_w : 2 * s * w ^ 2 *
        (TauCeti.compositeObj f h (x (k + 3)) - TauCeti.compositeObj f h q) ≤
        w ^ 2 * (‖η (k + 2) - q‖ ^ 2 - ‖z (k + 3) - q‖ ^ 2) := by
      have h2s_xz3 := mul_le_mul_of_nonneg_left
        (sub_le_sub_right hxz_k3 (TauCeti.compositeObj f h q)) (by positivity : (0 : ℝ) ≤ 2 * s)
      have h2 := mul_le_mul_of_nonneg_left (h2s_xz3.trans h3) (sq_nonneg w)
      linarith
    have hobj_comb :
        w ^ 2 * (TauCeti.compositeObj f h (x (k + 3)) - TauCeti.compositeObj f h xStar) -
          (w ^ 2 - w) * (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar) ≤
        w ^ 2 * (TauCeti.compositeObj f h (x (k + 3)) - TauCeti.compositeObj f h q) := by
      have hmul' := mul_le_mul_of_nonneg_left (show (TauCeti.compositeObj f h (x (k + 3)) -
          TauCeti.compositeObj f h xStar) - (1 - w⁻¹) * (TauCeti.compositeObj f h (x (k + 2)) -
          TauCeti.compositeObj f h xStar) ≤ TauCeti.compositeObj f h (x (k + 3)) -
          TauCeti.compositeObj f h q by linarith) (sq_nonneg w)
      have hw_id : w ^ 2 * (1 - w⁻¹) = w ^ 2 - w := by field_simp [hw_ne]
      calc w ^ 2 * (TauCeti.compositeObj f h (x (k + 3)) - TauCeti.compositeObj f h xStar) -
            (w ^ 2 - w) * (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar)
          = w ^ 2 * ((TauCeti.compositeObj f h (x (k + 3)) - TauCeti.compositeObj f h xStar) -
              (1 - w⁻¹) * (TauCeti.compositeObj f h (x (k + 2)) -
                TauCeti.compositeObj f h xStar)) := by rw [← hw_id]; ring
        _ ≤ w ^ 2 * (TauCeti.compositeObj f h (x (k + 3)) - TauCeti.compositeObj f h q) := hmul'
    have h1w_eq : 1 - w⁻¹ = (w - 1) / w := by field_simp [hw_ne]
    have hvec_z : w • (z (k + 3) - q) = anchor (k + 1) - xStar := by
      dsimp only [q, anchor]
      rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl, h1w_eq]
      have hw1 : w * ((w - 1) / w) = w - 1 := mul_div_cancel₀ _ hw_ne
      have hw2 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
      simp only [smul_sub, smul_add, smul_smul, hw1, hw2, one_smul]
      rw [show k + 1 + 2 = k + 3 from rfl]; dsimp only [w]; module
    have hvec_eta : w • (η (k + 2) - q) = anchor k - xStar := by
      have heta_eq := (hapg.2.2.2.2.2 (k + 2) hk2).1
      rw [show k + 2 - 1 = k + 1 by omega] at heta_eq
      dsimp only [q, anchor]
      rw [heta_eq, h1w_eq]
      have hw1 : w * (apgWeight (k + 1) / apgWeight (k + 2)) = apgWeight (k + 1) :=
        mul_div_cancel₀ _ hw_ne
      have hw2 : w * ((apgWeight (k + 1) - 1) / apgWeight (k + 2)) = apgWeight (k + 1) - 1 :=
        mul_div_cancel₀ _ hw_ne
      have hw3 : w * ((w - 1) / w) = w - 1 := mul_div_cancel₀ _ hw_ne
      have hw4 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
      simp only [smul_sub, smul_add, smul_smul, hw1, hw2, hw3, hw4, one_smul]
      module
    have hnorm_z : w ^ 2 * ‖z (k + 3) - q‖ ^ 2 = ‖anchor (k + 1) - xStar‖ ^ 2 := by
      rw [← hvec_z, norm_smul, Real.norm_of_nonneg hw_pos.le, mul_pow]
    have hnorm_eta : w ^ 2 * ‖η (k + 2) - q‖ ^ 2 = ‖anchor k - xStar‖ ^ 2 := by
      rw [← hvec_eta, norm_smul, Real.norm_of_nonneg hw_pos.le, mul_pow]
    have h2s_obj : 2 * s * w ^ 2 * (TauCeti.compositeObj f h (x (k + 3)) -
        TauCeti.compositeObj f h xStar) - 2 * s * (w ^ 2 - w) *
        (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar) ≤
        w ^ 2 * (‖η (k + 2) - q‖ ^ 2 - ‖z (k + 3) - q‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hobj_comb (by positivity : (0 : ℝ) ≤ 2 * s)
      linarith
    dsimp only [lyap]
    rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl, show (k + 1 + 2 : ℕ) = k + 3 from rfl,
      ← apgWeight_sq_sub (k + 1), ← hnorm_z, ← hnorm_eta]
    change 2 * s * w ^ 2 * (TauCeti.compositeObj f h (x (k + 3)) -
        TauCeti.compositeObj f h xStar) + w ^ 2 * ‖z (k + 3) - q‖ ^ 2 ≤
      2 * s * (w ^ 2 - w) * (TauCeti.compositeObj f h (x (k + 2)) -
        TauCeti.compositeObj f h xStar) + w ^ 2 * ‖η (k + 2) - q‖ ^ 2
    linarith
  have hlyap_le : ∀ k : ℕ, lyap k ≤ ‖x 1 - xStar‖ ^ 2 := fun k ↦ by
    induction k with
    | zero => exact hlyap_zero
    | succ k ih => exact (hlyap_succ k).trans ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨_, hx_top, _⟩ := hz_step k
  rw [hF_toReal hx_top, hF_toReal hxStar_top]
  have hsub_nn : 0 ≤ TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar :=
    sub_nonneg.2 (hmin_real hx_top)
  have hw_lb : ((k : ℝ) + 2) / 2 ≤ apgWeight (k + 1) := by
    have h := half_add_one_le_apgWeight (Nat.le_add_left 1 k)
    rwa [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at h
  have hsq_lb : (((k : ℝ) + 2) / 2) ^ 2 ≤ apgWeight (k + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hw_lb 2
  have hchain : (s * ((k : ℝ) + 2) ^ 2 / 2) *
      (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar) ≤
      ‖x 1 - xStar‖ ^ 2 := by
    calc (s * ((k : ℝ) + 2) ^ 2 / 2) *
          (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar)
        = (2 * s * (((k : ℝ) + 2) / 2) ^ 2) *
            (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar) := by ring
      _ ≤ (2 * s * apgWeight (k + 1) ^ 2) *
            (TauCeti.compositeObj f h (x (k + 2)) - TauCeti.compositeObj f h xStar) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_lb (by positivity)) hsub_nn
      _ ≤ lyap k := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ ‖x 1 - xStar‖ ^ 2 := hlyap_le k
  have hden_pos : 0 < s * ((k : ℝ) + 2) ^ 2 := by positivity
  rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
    le_div_iff₀ hden_pos]
  linarith

/-- **Convex $O(1 / t^2)$ convergence rate (shifted index form, `t ≥ 2`)**: for all `t ≥ 2`,
`(F (x t)).toReal - (F xStar).toReal ≤ 2 * ‖x 1 - xStar‖ ^ 2 / (s * (t : ℝ) ^ 2)`. -/
theorem monotoneAPG_convex_rate_of_two_le {f : H → ℝ} {g : H → H} {h : H → EReal} {s u L : ℝ}
    {x z v η : ℕ → H} {xStar : H}
    (hapg : IsMonotoneAPGSeq f g h s u x z v η)
    (hbot : ∀ y, h y ≠ ⊥)
    (hconv_h : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hsmooth : ∀ a b, f a ≤ f b + ⟪g b, a - b⟫ + L / 2 * ‖a - b‖ ^ 2)
    (hf_conv : ∀ a b, f a + ⟪g a, b - a⟫ ≤ f b)
    (hL : 0 < L) (hsL : s ≤ 1 / L)
    (hxStar : ∀ w, (f xStar : EReal) + h xStar ≤ (f w : EReal) + h w)
    {t : ℕ} (ht : 2 ≤ t) :
    ((f (x t) : EReal) + h (x t)).toReal - ((f xStar : EReal) + h xStar).toReal ≤
      2 * ‖x 1 - xStar‖ ^ 2 / (s * (t : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hrate := monotoneAPG_convex_rate hapg hbot hconv_h hsmooth hf_conv hL hsL hxStar
    (t := m + 1) (Nat.le_add_left 1 m)
  rwa [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring]
    at hrate

end ConvexRate


/-! ### Nontrivial trajectory examples -/

section Witnesses

private lemma moreauYosidaResolvent_zero_fun {H : Type*} [NormedAddCommGroup H]
    (τ : ℝ≥0) (y : H) :
    TauCeti.moreauYosidaResolvent (0 : H → EReal) τ y = {y} := by
  ext w; rw [TauCeti.mem_moreauYosidaResolvent_iff]
  simp only [Pi.zero_apply, zero_add, ne_eq, edist_ne_top, not_false_eq_true, forall_const,
    true_and, EReal.coe_ennreal_le_coe_ennreal_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, by rintro rfl q; simp⟩
  have hle := h y
  rw [edist_self, zero_pow two_ne_zero, ENNReal.zero_div, nonpos_iff_eq_zero] at hle
  have hed : edist y w ^ 2 = 0 := (ENNReal.div_eq_zero_iff.1 hle).resolve_right (by finiteness)
  exact (edist_eq_zero.1 ((mul_eq_zero.1 (by rwa [sq] at hed)).elim id id)).symm

private def witnessState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (g : H → H) (s u : ℝ) (x₀ : H) : ℕ → H × H × H × H
  | 0 => (x₀, x₀, x₀, x₀)
  | 1 => (x₀, x₀, x₀, x₀)
  | t + 2 =>
    let prev := witnessState f g s u x₀ (t + 1); let pprev := witnessState f g s u x₀ t
    let xt := prev.1; let zt := prev.2.1; let xprev := pprev.1
    let ηt := xt + (apgWeight t / apgWeight (t + 1)) • (zt - xt) +
      ((apgWeight t - 1) / apgWeight (t + 1)) • (xt - xprev)
    let zt1 := ηt - s • g ηt; let vt1 := xt - u • g xt
    (if f zt1 ≤ f vt1 then zt1 else vt1, zt1, vt1, ηt)

private lemma isMonotoneAPGSeq_witnessState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (g : H → H) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (x₀ : H) :
    IsMonotoneAPGSeq f g 0 s u
      (fun k ↦ (witnessState f g s u x₀ k).1) (fun k ↦ (witnessState f g s u x₀ k).2.1)
      (fun k ↦ (witnessState f g s u x₀ k).2.2.1)
      (fun k ↦ (witnessState f g s u x₀ (k + 1)).2.2.2) := by
  refine ⟨rfl, rfl, rfl, hs, hu, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [moreauYosidaResolvent_zero_fun, mem_singleton_iff,
    moreauYosidaResolvent_zero_fun, mem_singleton_iff]
  simp only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff, Nat.add_sub_cancel]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma half_norm_sq_smooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : ‖a‖ ^ 2 / 2 ≤ ‖b‖ ^ 2 / 2 + ⟪b, a - b⟫ + (1 : ℝ) / 2 * ‖a - b‖ ^ 2 := by
  rw [show ‖a‖ ^ 2 = ‖b + (a - b)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real]; linarith

/-- On any nontrivial real inner product space `H`, constructs a non-stationary
`IsMonotoneAPGSeq` trajectory (`x 2 ≠ x 1`) satisfying objective monotonicity and
$O(1 / t^2)$ convex suboptimality decay, together with a perturbed extrapolation sequence
`ηBad` failing `IsMonotoneAPGSeq`. -/
theorem exists_nontrivial_isMonotoneAPGSeq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (s u : ℝ) (x z v η ηBad : ℕ → H),
      IsMonotoneAPGSeq f g 0 s u x z v η ∧
        ¬ IsMonotoneAPGSeq f g 0 s u x z v ηBad ∧ x 2 ≠ x 1 ∧
        ∀ t ≥ 1,
          (f (x (t + 1)) : EReal) + ((0 : H → EReal) (x (t + 1))) ≤
            (f (x t) : EReal) + ((0 : H → EReal) (x t)) ∧
          f (x (t + 1)) - f 0 ≤ 2 * ‖x 1 - 0‖ ^ 2 / (s * ((t : ℝ) + 1) ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun w ↦ ‖w‖ ^ 2 / 2; let g : H → H := id
  let s : ℝ := 1 / 2; let u : ℝ := 1 / 3
  let x := fun k ↦ (witnessState f g s u x₀ k).1; let z := fun k ↦ (witnessState f g s u x₀ k).2.1
  let v := fun k ↦ (witnessState f g s u x₀ k).2.2.1
  let η := fun k ↦ (witnessState f g s u x₀ (k + 1)).2.2.2
  have hapg := isMonotoneAPGSeq_witnessState f g (s := s) (u := u) (by norm_num) (by norm_num) x₀
  have hsmooth : ∀ a b : H, f a ≤ f b + ⟪g b, a - b⟫ + (1 : ℝ) / 2 * ‖a - b‖ ^ 2 :=
    half_norm_sq_smooth
  have hf_conv : ∀ a b : H, f a + ⟪g a, b - a⟫ ≤ f b := fun a b ↦ by
    dsimp [f, g]; rw [show ‖b‖ ^ 2 = ‖a + (b - a)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real]
    linarith [sq_nonneg ‖b - a‖]
  have hxStar : ∀ w : H, (f 0 : EReal) + (0 : H → EReal) 0 ≤ (f w : EReal) + (0 : H → EReal) w :=
    fun w ↦ by simp only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff, f, norm_zero,
      zero_pow two_ne_zero, zero_div]; positivity
  refine ⟨f, g, s, u, x, z, v, η, fun _ ↦ 0, hapg, fun hbad ↦ hx₀ hbad.2.2.1.symm, ?_, ?_⟩
  · have hη1 : η 1 = x₀ := by dsimp only [η, witnessState]; simp [sub_self, smul_zero, add_zero]
    have hz2 : z 2 = (1 / 2 : ℝ) • x₀ := by
      change η 1 - (1 / 2 : ℝ) • η 1 = (1 / 2 : ℝ) • x₀; rw [hη1]; module
    have hv2 : v 2 = (2 / 3 : ℝ) • x₀ := by
      change x₀ - (1 / 3 : ℝ) • x₀ = (2 / 3 : ℝ) • x₀; module
    have hle : f (z 2) ≤ f (v 2) := by
      rw [hz2, hv2]; dsimp only [f]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_pow, mul_pow]
      nlinarith [sq_nonneg ‖x₀‖]
    change (if f (z 2) ≤ f (v 2) then z 2 else v 2) ≠ x₀
    rw [ite_eq_left_iff.2 fun hbad ↦ False.elim (hbad hle), hz2]
    intro heq
    have hsmul : ((-1 / 2 : ℝ)) • x₀ = 0 :=
      (show (-1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ - x₀ by module).trans (sub_eq_zero.2 heq)
    exact hx₀ ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))
  · intro t ht
    refine ⟨antitone_erealCompositeObj_of_isMonotoneAPGSeq hapg (fun _ ↦ EReal.coe_ne_bot _)
      hsmooth one_pos (by norm_num [u]) ht, ?_⟩
    have hconv_zero : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} :=
      fun p hp q hq a b ha hb _ ↦ by
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
        exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    have hrate := monotoneAPG_convex_rate hapg (fun _ ↦ EReal.coe_ne_bot _)
      hconv_zero hsmooth hf_conv one_pos (by norm_num [s]) hxStar ht
    simpa only [Pi.zero_apply, add_zero, EReal.toReal_coe] using hrate

/-- **Active monitor-branch witness**: exhibits an `IsMonotoneAPGSeq` where `s > 1 / L` causes the
extrapolated step `z 2` to increase the objective (`F (v 2) < F (z 2)`), so the monitor branch
`x 2 = v 2` is strictly selected while `monotoneAPG_monitor_decrease` preserves descent. -/
theorem exists_nontrivial_monotoneAPG_monitor_active {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (s u : ℝ) (x z v η : ℕ → H),
      IsMonotoneAPGSeq f g 0 s u x z v η ∧ (f (v 2) : EReal) < (f (z 2) : EReal) ∧ x 2 = v 2 ∧
        (f (x 2) : EReal) + (((1 / u - 1) / 2 * ‖v 2 - x 1‖ ^ 2 : ℝ) : EReal) ≤
          (f (x 1) : EReal) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun w ↦ ‖w‖ ^ 2 / 2; let g : H → H := id
  let s : ℝ := 3; let u : ℝ := 1 / 2
  let x := fun k ↦ (witnessState f g s u x₀ k).1; let z := fun k ↦ (witnessState f g s u x₀ k).2.1
  let v := fun k ↦ (witnessState f g s u x₀ k).2.2.1
  let η := fun k ↦ (witnessState f g s u x₀ (k + 1)).2.2.2
  have hapg := isMonotoneAPGSeq_witnessState f g (s := s) (u := u) (by norm_num) (by norm_num) x₀
  have hsmooth : ∀ a b : H, f a ≤ f b + ⟪g b, a - b⟫ + (1 : ℝ) / 2 * ‖a - b‖ ^ 2 :=
    half_norm_sq_smooth
  have hη1 : η 1 = x₀ := by dsimp only [η, witnessState]; simp [sub_self, smul_zero, add_zero]
  have hz2 : z 2 = (-2 : ℝ) • x₀ := by
    change η 1 - (3 : ℝ) • η 1 = (-2 : ℝ) • x₀; rw [hη1]; module
  have hv2 : v 2 = (1 / 2 : ℝ) • x₀ := by change x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀; module
  have hx0_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
  have hlt : (f (v 2) : EReal) < (f (z 2) : EReal) := by
    rw [hz2, hv2, EReal.coe_lt_coe_iff]; dsimp [f]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), mul_pow, mul_pow]
    nlinarith
  have hx2 : x 2 = v 2 := by
    change (if f (z 2) ≤ f (v 2) then z 2 else v 2) = v 2
    exact ite_eq_right_iff.2 fun hle ↦ False.elim ((EReal.coe_lt_coe_iff.1 hlt).not_ge hle)
  have hdesc := monotoneAPG_monitor_decrease hapg (fun _ ↦ EReal.coe_ne_bot _) hsmooth le_rfl
  simp only [Pi.zero_apply, add_zero] at hdesc
  exact ⟨f, g, s, u, x, z, v, η, hapg, hlt, hx2, hdesc⟩


end Witnesses

end Optimization

end

end
