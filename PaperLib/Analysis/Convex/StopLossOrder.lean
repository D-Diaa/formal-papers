/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Continuous

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stop-Loss Superposition and the Truncated-Sum Karamata Theorem

This module develops boundary regularity for monotone convex and odd-convex real functions,
finite-node and $C^2$ stop-loss decompositions into nonnegative superpositions of positive-part
ramps `(x - t)⁺`, and the discrete truncated-sum Karamata theorem characterizing the increasing
convex (stop-loss) order on finite nonnegative families of arbitrary cardinalities:

1. **Boundary regularity and star-shapedness on `[0, ∞)`**:
   - `ConvexOn.map_mul_le_of_mem_Icc_nonneg` and `ConvexOn.map_mul_le_mul_of_mem_Icc_nonneg`:
     star-shapedness `F (t * x) ≤ (1 - t) * F 0 + t * F x` and `F (t * x) ≤ t * F x` for
     `t ∈ [0, 1]` and `0 ≤ x`.
   - `ConvexOn.continuousOn_Ici_zero_of_monotoneOn`: specialization of
     `TauCeti`'s `ConvexOn.continuousOn_Ici_of_monotoneOn` to `[0, ∞)`.
   - `Function.Odd.monotone_of_monotoneOn_Ici` and
     `Function.Odd.continuous_of_monotoneOn_Ici_of_convexOn_Ici`: global monotonicity and
     continuity of odd functions that are monotone (and convex) on `[0, ∞)`.
2. **Finite-node stop-loss superposition and $C^2$ integral representation**:
   - `TauCeti.stopLossWeight`: successive secant-slope increments of `F` along a node sequence
     `t : ℕ → ℝ`, with defining equations `stopLossWeight_def`, `stopLossWeight_zero`,
     `stopLossWeight_succ`, telescoping sum `sum_stopLossWeight_eq_slope`, and nonnegativity
     `stopLossWeight_nonneg_of_convexOn`.
   - `TauCeti.sum_stopLossWeight_mul_posPart_sub_eq`: exact interpolation
     `∑ k ∈ Finset.range m, stopLossWeight F t k * (t q - t k)⁺ = F (t q)` at all nodes `q ≤ m`.
   - `TauCeti.exists_posPart_sub_superposition_on_finset`: exact representation of any monotone
     convex `F` on `[0, ∞)` with `F 0 = 0` on any finite `S ⊆ [0, ∞)` as a nonnegative linear
     combination of `(x - t k)⁺` with `0 ≤ t k`.
   - `TauCeti.eq_deriv_zero_mul_add_integral_posPart_sub_mul_deriv_deriv`: exact Taylor-type
     stop-loss integral formula for `ContDiff ℝ 2 F` with `F 0 = 0`.
3. **Truncated-sum Karamata theorem / discrete increasing convex order**:
   - `TauCeti.sum_le_sum_of_posPart_sub_sum_le` and `TauCeti.sum_le_sum_of_max_sub_sum_le`:
     stop-loss dominance `∑ j ∈ J, (b j - t)⁺ ≤ ∑ i ∈ I, (a i - t)⁺` for all `t ≥ 0` implies
     `∑ j ∈ J, F (b j) ≤ ∑ i ∈ I, F (a i)` for every monotone convex `F` on `[0, ∞)` with
     `F 0 = 0`.
   - `TauCeti.forall_posPart_sub_sum_le_iff_forall_convexOn_sum_le`: full bidirectional
     characterization of discrete stop-loss dominance.
4. **Non-vacuity and hypothesis-sharpness witnesses**:
   - `TauCeti.exists_strict_stopLoss_dominance_ne_card`: distinct-cardinality dominance witness
     `![2]` vs `![1, 1]`.
   - `TauCeti.exists_stopLoss_counterexample_without_map_zero`,
     `TauCeti.exists_stopLoss_counterexample_without_convexOn`, and
     `TauCeti.exists_stopLoss_counterexample_without_monotoneOn`: sharpness witnesses refuting
     the conclusion when `F 0 = 0`, convexity, or monotonicity is dropped.

## Main declarations

* `ConvexOn.map_mul_le_of_mem_Icc_nonneg`, `ConvexOn.map_mul_le_mul_of_mem_Icc_nonneg`,
  `ConvexOn.continuousOn_Ici_zero_of_monotoneOn`
* `Function.Odd.monotone_of_monotoneOn_Ici`,
  `Function.Odd.continuous_of_monotoneOn_Ici_of_convexOn_Ici`
* `TauCeti.stopLossWeight`, `TauCeti.stopLossWeight_def`, `TauCeti.stopLossWeight_zero`,
  `TauCeti.stopLossWeight_succ`, `TauCeti.sum_stopLossWeight_eq_slope`,
  `TauCeti.stopLossWeight_nonneg_of_convexOn`, `TauCeti.sum_stopLossWeight_mul_posPart_sub_eq`,
  `TauCeti.exists_posPart_sub_superposition_on_finset`,
  `TauCeti.eq_deriv_zero_mul_add_integral_posPart_sub_mul_deriv_deriv`
* `TauCeti.sum_le_sum_of_posPart_sub_sum_le`, `TauCeti.sum_le_sum_of_max_sub_sum_le`,
  `TauCeti.forall_posPart_sub_sum_le_iff_forall_convexOn_sum_le`
* `TauCeti.exists_strict_stopLoss_dominance_ne_card`,
  `TauCeti.exists_stopLoss_counterexample_without_map_zero`,
  `TauCeti.exists_stopLoss_counterexample_without_convexOn`,
  `TauCeti.exists_stopLoss_counterexample_without_monotoneOn`
-/

public section

open MeasureTheory Set

/-! ### Boundary regularity and star-shapedness on `[0, ∞)` -/

namespace ConvexOn

/-- Star-shapedness on `[0, ∞)`: if `F : ℝ → ℝ` is convex on `[0, ∞)`, `t ∈ [0, 1]`, and `0 ≤ x`,
then `F (t * x) ≤ (1 - t) * F 0 + t * F x`. -/
theorem map_mul_le_of_mem_Icc_nonneg {F : ℝ → ℝ} (hF : ConvexOn ℝ (Ici (0 : ℝ)) F)
    {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    F (t * x) ≤ (1 - t) * F 0 + t * F x := by
  have h := hF.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add] using h

/-- Star-shapedness at zero: if `F : ℝ → ℝ` is convex on `[0, ∞)` with `F 0 = 0`, `t ∈ [0, 1]`,
and `0 ≤ x`, then `F (t * x) ≤ t * F x`. -/
theorem map_mul_le_mul_of_mem_Icc_nonneg {F : ℝ → ℝ} (hF : ConvexOn ℝ (Ici (0 : ℝ)) F)
    (hF0 : F 0 = 0) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    F (t * x) ≤ t * F x := by
  simpa only [hF0, mul_zero, zero_add] using hF.map_mul_le_of_mem_Icc_nonneg ht hx

/-- A monotone function that is convex on `[0, ∞)` is continuous on `[0, ∞)` (specialization of
`ConvexOn.continuousOn_Ici_of_monotoneOn` to `a = 0`). -/
theorem continuousOn_Ici_zero_of_monotoneOn {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) F) (hmono : MonotoneOn F (Ici (0 : ℝ))) :
    ContinuousOn F (Ici (0 : ℝ)) :=
  hconv.continuousOn_Ici_of_monotoneOn hmono

end ConvexOn

namespace Function

/-- An odd function `F : ℝ → ℝ` that is monotone on `[0, ∞)` is globally monotone on `ℝ`. -/
theorem Odd.monotone_of_monotoneOn_Ici {F : ℝ → ℝ} (hodd : F.Odd)
    (hmono : MonotoneOn F (Ici (0 : ℝ))) : Monotone F := by
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact hmono hx (hx.trans hxy) hxy
  · rcases le_total 0 y with hy | hy
    · have hx' : F x ≤ F 0 := by
        have h1 : F 0 ≤ F (-x) := hmono le_rfl (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)
        rw [hodd x] at h1
        have h0 : F 0 = 0 := hodd.map_zero
        linarith
      exact hx'.trans (hmono le_rfl hy hy)
    · have h1 : F (-y) ≤ F (-x) :=
        hmono (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_le_neg hxy)
      rw [hodd y, hodd x] at h1
      linarith

/-- An odd function `F : ℝ → ℝ` that is monotone and convex on `[0, ∞)` is globally continuous
on `ℝ`. -/
theorem Odd.continuous_of_monotoneOn_Ici_of_convexOn_Ici {F : ℝ → ℝ} (hodd : F.Odd)
    (hmono : MonotoneOn F (Ici (0 : ℝ))) (hconv : ConvexOn ℝ (Ici (0 : ℝ)) F) :
    Continuous F := by
  have hcont_pos : ContinuousOn F (Ici (0 : ℝ)) := hconv.continuousOn_Ici_of_monotoneOn hmono
  have hcont_neg : ContinuousOn F (Iic (0 : ℝ)) := by
    have hcomp : ContinuousOn (fun x : ℝ ↦ -F (-x)) (Iic (0 : ℝ)) :=
      (hcont_pos.comp continuous_neg.continuousOn (fun x hx ↦ neg_nonneg.mpr hx)).neg
    refine hcomp.congr fun x _ ↦ ?_
    dsimp only
    rw [hodd x, neg_neg]
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hcont_neg.union_of_isClosed hcont_pos isClosed_Iic isClosed_Ici

end Function

/-! ### Finite-node piecewise-linear stop-loss superposition and smooth integral representation -/

namespace TauCeti

section StopLossSuperposition

/-- Successive secant-slope increments of `F : ℝ → ℝ` along a node sequence `t : ℕ → ℝ`:
`stopLossWeight F t 0 = slope F (t 0) (t 1)` and
`stopLossWeight F t (k + 1) = slope F (t (k + 1)) (t (k + 2)) - slope F (t k) (t (k + 1))`. -/
noncomputable def stopLossWeight (F : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => slope F (t 0) (t 1)
  | k + 1 => slope F (t (k + 1)) (t (k + 2)) - slope F (t k) (t (k + 1))

/-- Explicit recursive formula for `stopLossWeight`. -/
theorem stopLossWeight_def (F : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    stopLossWeight F t k = match k with
      | 0 => slope F (t 0) (t 1)
      | j + 1 => slope F (t (j + 1)) (t (j + 2)) - slope F (t j) (t (j + 1)) := by
  cases k <;> rfl

/-- Base evaluation `stopLossWeight F t 0 = slope F (t 0) (t 1)`. -/
@[simp, grind =]
theorem stopLossWeight_zero (F : ℝ → ℝ) (t : ℕ → ℝ) :
    stopLossWeight F t 0 = slope F (t 0) (t 1) := by
  rfl

/-- Step evaluation
`stopLossWeight F t (k + 1) = slope F (t (k + 1)) (t (k + 2)) - slope F (t k) (t (k + 1))`. -/
@[simp, grind =]
theorem stopLossWeight_succ (F : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    stopLossWeight F t (k + 1) =
      slope F (t (k + 1)) (t (k + 2)) - slope F (t k) (t (k + 1)) := by
  rfl

/-- Partial sums of `stopLossWeight` telescope to the secant slope on `[t k, t (k + 1)]`. -/
theorem sum_stopLossWeight_eq_slope (F : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), stopLossWeight F t j = slope F (t k) (t (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, stopLossWeight_succ]
    ring

/-- Along a strictly increasing sequence of nodes in `[0, ∞)`, every stop-loss weight of a
monotone convex function on `[0, ∞)` is nonnegative. -/
theorem stopLossWeight_nonneg_of_convexOn {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici (0 : ℝ)))
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) F) {t : ℕ → ℝ} {m : ℕ}
    (ht0 : ∀ k ≤ m, 0 ≤ t k) (hinc : ∀ k < m, t k < t (k + 1)) {k : ℕ} (hk : k < m) :
    0 ≤ stopLossWeight F t k := by
  cases k with
  | zero =>
    rw [stopLossWeight_zero]
    exact hmono.slope_nonneg (ht0 0 (Nat.zero_le m)) (ht0 1 hk)
  | succ j =>
    rw [stopLossWeight_succ, sub_nonneg, slope_def_field, slope_def_field]
    have hlt1 : t j < t (j + 1) := hinc j (Nat.lt_of_succ_lt hk)
    have hlt2 : t (j + 1) < t (j + 2) := hinc (j + 1) hk
    exact hconv.slope_mono_adjacent (ht0 j (Nat.le_of_lt (Nat.lt_of_succ_lt hk)))
      (ht0 (j + 2) (Nat.succ_le_of_lt hk)) hlt1 hlt2

/-- Exact piecewise-linear interpolation at the nodes `t 0, …, t m`: if `F 0 = 0`, `t 0 = 0`,
and `t` is strictly increasing up to `m`, then for every `q ≤ m`,
`∑ k ∈ Finset.range m, stopLossWeight F t k * (t q - t k)⁺ = F (t q)`. -/
theorem sum_stopLossWeight_mul_posPart_sub_eq {F : ℝ → ℝ} (hF0 : F 0 = 0)
    {t : ℕ → ℝ} {m : ℕ} (ht0 : t 0 = 0) (hinc : ∀ k < m, t k < t (k + 1))
    {q : ℕ} (hq : q ≤ m) :
    ∑ k ∈ Finset.range m, stopLossWeight F t k * (t q - t k)⁺ = F (t q) := by
  have hmono_le : ∀ {i j : ℕ}, i ≤ j → j ≤ m → t i ≤ t j := by
    intro i j hij hjm
    induction j with
    | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      rw [hi]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjm)).trans
          (hinc j (Nat.lt_of_succ_le hjm)).le
  have hsplit : ∑ k ∈ Finset.range m, stopLossWeight F t k * (t q - t k)⁺ =
      ∑ k ∈ Finset.range q, stopLossWeight F t k * (t q - t k) := by
    rw [← Finset.sum_subset (Finset.range_mono hq)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkq : k ≤ q := Nat.le_of_lt (Finset.mem_range.mp hk)
      rw [posPart_eq_self.mpr (sub_nonneg.mpr (hmono_le hkq hq))]
    · intro k hkm hkq
      have hqk : q ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hkq)
      have hkm' : k ≤ m := Nat.le_of_lt (Finset.mem_range.mp hkm)
      rw [posPart_eq_zero.mpr (sub_nonpos.mpr (hmono_le hqk hkm')), mul_zero]
  rw [hsplit]
  clear hsplit
  induction q with
  | zero => simp [ht0, hF0]
  | succ r ih =>
    have hr : r ≤ m := Nat.le_of_succ_le hq
    have hdiff :
        ∑ k ∈ Finset.range (r + 1), stopLossWeight F t k * (t (r + 1) - t k) -
          ∑ k ∈ Finset.range r, stopLossWeight F t k * (t r - t k) =
        (∑ k ∈ Finset.range (r + 1), stopLossWeight F t k) * (t (r + 1) - t r) := by
      have hstep :
          ∑ k ∈ Finset.range (r + 1), stopLossWeight F t k * (t (r + 1) - t k) =
          ∑ k ∈ Finset.range r, stopLossWeight F t k * (t (r + 1) - t k) +
            stopLossWeight F t r * (t (r + 1) - t r) :=
        Finset.sum_range_succ _ r
      rw [hstep, add_sub_right_comm, ← Finset.sum_sub_distrib]
      have hsub :
          ∑ k ∈ Finset.range r,
              (stopLossWeight F t k * (t (r + 1) - t k) -
                stopLossWeight F t k * (t r - t k)) =
          ∑ k ∈ Finset.range r, stopLossWeight F t k * (t (r + 1) - t r) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsub, ← Finset.sum_range_succ (fun k ↦ stopLossWeight F t k * (t (r + 1) - t r)),
        ← Finset.sum_mul]
    have hslope :
        (∑ k ∈ Finset.range (r + 1), stopLossWeight F t k) * (t (r + 1) - t r) =
          F (t (r + 1)) - F (t r) := by
      rw [sum_stopLossWeight_eq_slope, mul_comm]
      simpa only [smul_eq_mul, vsub_eq_sub] using sub_smul_slope F (t r) (t (r + 1))
    linarith [ih hr]

/-- **Finite-node stop-loss superposition**: every monotone convex function `F : ℝ → ℝ` on
`[0, ∞)` with `F 0 = 0` coincides on any finite subset `S ⊆ [0, ∞)` with a finite nonnegative
linear combination of stop-loss ramps `x ↦ (x - t k)⁺` with knots `0 ≤ t k`. -/
theorem exists_posPart_sub_superposition_on_finset {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Ici (0 : ℝ))) (hconv : ConvexOn ℝ (Ici (0 : ℝ)) F)
    (hF0 : F 0 = 0) {S : Finset ℝ} (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ (m : ℕ) (t c : ℕ → ℝ),
      (∀ k < m, 0 ≤ t k) ∧ (∀ k < m, 0 ≤ c k) ∧
      ∀ x ∈ S, F x = ∑ k ∈ Finset.range m, c k * (x - t k)⁺ := by
  classical
  let P : Finset ℝ := insert (0 : ℝ) S
  have hP0 : (0 : ℝ) ∈ P := Finset.mem_insert_self 0 S
  have hP_nonneg : ∀ x ∈ P, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact hS x hxS
  have hP_card_pos : 0 < P.card := Finset.card_pos.mpr ⟨0, hP0⟩
  let m : ℕ := P.card - 1
  have hm_card : P.card = m + 1 := (Nat.sub_add_cancel hP_card_pos).symm
  let e : Fin (m + 1) ↪o ℝ := P.orderEmbOfFin hm_card
  let t : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then e ⟨k, hk⟩ else 0
  have ht_val : ∀ k (hk : k < m + 1), t k = e ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have ht0 : t 0 = 0 := by
    rw [ht_val 0 (Nat.zero_lt_succ m), Finset.orderEmbOfFin_zero hm_card (Nat.zero_lt_succ m)]
    exact le_antisymm (Finset.min'_le P 0 hP0) (hP_nonneg _ (Finset.min'_mem P _))
  have ht_nonneg : ∀ k ≤ m, 0 ≤ t k := fun k hk ↦ by
    rw [ht_val k (Nat.lt_succ_of_le hk)]
    exact hP_nonneg _ (Finset.orderEmbOfFin_mem P hm_card _)
  have ht_inc : ∀ k < m, t k < t (k + 1) := fun k hk ↦ by
    rw [ht_val k (Nat.lt_succ_of_lt hk), ht_val (k + 1) (Nat.succ_lt_succ hk)]
    exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  refine ⟨m, t, stopLossWeight F t, fun k hk ↦ ht_nonneg k (Nat.le_of_lt hk),
    fun k hk ↦ stopLossWeight_nonneg_of_convexOn hmono hconv ht_nonneg ht_inc hk, ?_⟩
  intro x hxS
  have hxP : x ∈ P := Finset.mem_insert_of_mem hxS
  have hx_range : x ∈ Set.range e := by
    rw [show Set.range e = (P : Set ℝ) from Finset.range_orderEmbOfFin P hm_card]
    exact Finset.mem_coe.mpr hxP
  obtain ⟨q, hqx⟩ := hx_range
  have htq : t q.1 = x := by
    rw [ht_val q.1 q.2, Fin.eta, hqx]
  rw [← htq]
  exact (sum_stopLossWeight_mul_posPart_sub_eq hF0 ht0 ht_inc (Nat.lt_succ_iff.mp q.2)).symm

/-- **Smooth ($C^2$) stop-loss integral representation**: for `F : ℝ → ℝ` of class `C^2` with
`F 0 = 0` and `0 ≤ x ≤ M`,
`F x = deriv F 0 * x + ∫ t in 0..M, (x - t)⁺ * deriv (deriv F) t`. -/
theorem eq_deriv_zero_mul_add_integral_posPart_sub_mul_deriv_deriv {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    F x = deriv F 0 * x + ∫ t in (0 : ℝ)..M, (x - t)⁺ * deriv (deriv F) t := by
  have hF1 : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hF2_cont : Continuous (deriv (deriv F)) := hF1.continuous_deriv_one
  have hpos_cont : Continuous (fun t : ℝ ↦ (x - t)⁺) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hint_0x : IntervalIntegrable (fun t : ℝ ↦ (x - t)⁺ * deriv (deriv F) t) volume 0 x :=
    (hpos_cont.mul hF2_cont).intervalIntegrable 0 x
  have hint_xM : IntervalIntegrable (fun t : ℝ ↦ (x - t)⁺ * deriv (deriv F) t) volume x M :=
    (hpos_cont.mul hF2_cont).intervalIntegrable x M
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xM]
  have hzero_xM : ∫ t in x..M, (x - t)⁺ * deriv (deriv F) t = 0 := by
    rw [intervalIntegral.integral_of_le hxM]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr ht.1.le), zero_mul]
  have hcongr_0x :
      ∫ t in (0 : ℝ)..x, (x - t)⁺ * deriv (deriv F) t =
        ∫ t in (0 : ℝ)..x, (x - t) * deriv (deriv F) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    rw [posPart_eq_self.mpr (sub_nonneg.mpr ht.2)]
  rw [hzero_xM, add_zero, hcongr_0x]
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun s : ℝ ↦ x - s) (-1 : ℝ) t := fun t _ ↦
    (hasDerivAt_id t).const_sub x
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (deriv F) (deriv (deriv F) t) t := fun t _ ↦
    (hF.differentiable_deriv_two t).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    intervalIntegrable_const (hF2_cont.intervalIntegrable 0 x)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt F (deriv F t) t := fun t _ ↦
    ((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one t).hasDerivAt
  have hftc : ∫ t in (0 : ℝ)..x, deriv F t = F x - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hF1.continuous.intervalIntegrable 0 x)
  have hneg_int : ∫ t in (0 : ℝ)..x, (-1 : ℝ) * deriv F t = -(F x - F 0) := by
    simp only [neg_one_mul, intervalIntegral.integral_neg, hftc]
  rw [hibp, hneg_int, hF0]
  ring

end StopLossSuperposition

/-! ### Truncated-sum Karamata theorem and discrete increasing convex order -/

section TruncatedKaramata

/-- **Truncated-sum Karamata theorem (stop-loss characterization of the increasing convex
order)**: if `a : ι → ℝ` on `I` and `b : κ → ℝ` on `J` are nonnegative finite families satisfying
`∑ j ∈ J, (b j - t)⁺ ≤ ∑ i ∈ I, (a i - t)⁺` for every `t ≥ 0`, then
`∑ j ∈ J, F (b j) ≤ ∑ i ∈ I, F (a i)` for every monotone convex function `F : ℝ → ℝ` on `[0, ∞)`
with `F 0 = 0`. -/
theorem sum_le_sum_of_posPart_sub_sum_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j)
    (hdom : ∀ t : ℝ, 0 ≤ t → ∑ j ∈ J, (b j - t)⁺ ≤ ∑ i ∈ I, (a i - t)⁺)
    {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici (0 : ℝ))) (hconv : ConvexOn ℝ (Ici (0 : ℝ)) F)
    (hF0 : F 0 = 0) :
    ∑ j ∈ J, F (b j) ≤ ∑ i ∈ I, F (a i) := by
  classical
  let S : Finset ℝ := I.image a ∪ J.image b
  have hS : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxI | hxJ
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxI
      exact ha i hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxJ
      exact hb j hj
  obtain ⟨m, t, c, ht0, hc0, hF_eq⟩ :=
    exists_posPart_sub_superposition_on_finset hmono hconv hF0 hS
  have hsum_b : ∑ j ∈ J, F (b j) =
      ∑ k ∈ Finset.range m, c k * ∑ j ∈ J, (b j - t k)⁺ := by
    calc ∑ j ∈ J, F (b j)
        = ∑ j ∈ J, ∑ k ∈ Finset.range m, c k * (b j - t k)⁺ :=
          Finset.sum_congr rfl fun j hj ↦
            hF_eq (b j) (Finset.mem_union_right _ (Finset.mem_image_of_mem b hj))
      _ = ∑ k ∈ Finset.range m, ∑ j ∈ J, c k * (b j - t k)⁺ := Finset.sum_comm
      _ = ∑ k ∈ Finset.range m, c k * ∑ j ∈ J, (b j - t k)⁺ :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum J _ (c k)).symm
  have hsum_a : ∑ i ∈ I, F (a i) =
      ∑ k ∈ Finset.range m, c k * ∑ i ∈ I, (a i - t k)⁺ := by
    calc ∑ i ∈ I, F (a i)
        = ∑ i ∈ I, ∑ k ∈ Finset.range m, c k * (a i - t k)⁺ :=
          Finset.sum_congr rfl fun i hi ↦
            hF_eq (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem a hi))
      _ = ∑ k ∈ Finset.range m, ∑ i ∈ I, c k * (a i - t k)⁺ := Finset.sum_comm
      _ = ∑ k ∈ Finset.range m, c k * ∑ i ∈ I, (a i - t k)⁺ :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum I _ (c k)).symm
  rw [hsum_b, hsum_a]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  exact mul_le_mul_of_nonneg_left (hdom (t k) (ht0 k hkm)) (hc0 k hkm)

/-- Truncated-sum Karamata theorem stated with explicit `max (· - t) 0` truncation. -/
theorem sum_le_sum_of_max_sub_sum_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j)
    (hdom : ∀ t : ℝ, 0 ≤ t → ∑ j ∈ J, max (b j - t) 0 ≤ ∑ i ∈ I, max (a i - t) 0)
    {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici (0 : ℝ))) (hconv : ConvexOn ℝ (Ici (0 : ℝ)) F)
    (hF0 : F 0 = 0) :
    ∑ j ∈ J, F (b j) ≤ ∑ i ∈ I, F (a i) :=
  sum_le_sum_of_posPart_sub_sum_le I J ha hb
    (fun t ht ↦ by simpa only [posPart_def] using hdom t ht) hmono hconv hF0

/-- **Bidirectional stop-loss characterization of the discrete increasing convex order**:
for nonnegative finite families `a` on `I` and `b` on `J`, stop-loss dominance
`∀ t ≥ 0, ∑ j ∈ J, (b j - t)⁺ ≤ ∑ i ∈ I, (a i - t)⁺` holds if and only if
`∑ j ∈ J, F (b j) ≤ ∑ i ∈ I, F (a i)` holds for every monotone convex `F : ℝ → ℝ` on `[0, ∞)`
with `F 0 = 0`. -/
theorem forall_posPart_sub_sum_le_iff_forall_convexOn_sum_le {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j) :
    (∀ t : ℝ, 0 ≤ t → ∑ j ∈ J, (b j - t)⁺ ≤ ∑ i ∈ I, (a i - t)⁺) ↔
      ∀ F : ℝ → ℝ, MonotoneOn F (Ici (0 : ℝ)) → ConvexOn ℝ (Ici (0 : ℝ)) F → F 0 = 0 →
        ∑ j ∈ J, F (b j) ≤ ∑ i ∈ I, F (a i) := by
  refine ⟨fun hdom F hmono hconv hF0 ↦
    sum_le_sum_of_posPart_sub_sum_le I J ha hb hdom hmono hconv hF0, fun hF t ht ↦ ?_⟩
  have hmono_t : MonotoneOn (fun x : ℝ ↦ (x - t)⁺) (Ici (0 : ℝ)) :=
    fun x _ y _ hxy ↦ posPart_mono (sub_le_sub_right hxy t)
  have hconv_t : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (x - t)⁺) := by
    refine ⟨convex_Ici 0, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [posPart_def, smul_eq_mul]
    refine sup_le ?_ (add_nonneg (mul_nonneg hp le_sup_right) (mul_nonneg hq le_sup_right))
    calc p * x + q * y - t
        = p * x + q * y - (p + q) * t := by rw [hpq, one_mul]
      _ = p * (x - t) + q * (y - t) := by ring
      _ ≤ p * ((x - t) ⊔ 0) + q * ((y - t) ⊔ 0) :=
          add_le_add (mul_le_mul_of_nonneg_left le_sup_left hp)
            (mul_le_mul_of_nonneg_left le_sup_left hq)
  have hzero_t : (0 - t)⁺ = 0 := posPart_eq_zero.mpr (by linarith)
  exact hF (fun x : ℝ ↦ (x - t)⁺) hmono_t hconv_t hzero_t

end TruncatedKaramata

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma stopLoss_witness_two_vs_one_one :
    ∀ t : ℝ, 0 ≤ t →
      ∑ j : Fin 2, ((![1, 1] : Fin 2 → ℝ) j - t)⁺ ≤
        ∑ i : Fin 1, ((![2] : Fin 1 → ℝ) i - t)⁺ := by
  intro t ht
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    posPart_def]
  rcases le_total t 1 with ht1 | ht1
  · rw [sup_eq_left.mpr (by linarith : (0 : ℝ) ≤ 1 - t),
      sup_eq_left.mpr (by linarith : (0 : ℝ) ≤ 2 - t)]
    linarith
  · rw [sup_eq_right.mpr (by linarith : (1 : ℝ) - t ≤ 0)]
    linarith [le_sup_right (a := (2 : ℝ) - t) (b := (0 : ℝ))]

/-- **Distinct-cardinality dominance witness**: `a = ![2]` (`Fin 1`) strictly dominates
`b = ![1, 1]` (`Fin 2`) in the stop-loss order for all `t ≥ 0`, with strictly greater value at
`t = 1`. -/
theorem exists_strict_stopLoss_dominance_ne_card :
    ∃ (a : Fin 1 → ℝ) (b : Fin 2 → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ j : Fin 2, (b j - t)⁺ ≤ ∑ i : Fin 1, (a i - t)⁺) ∧
      ∑ j : Fin 2, (b j - 1)⁺ < ∑ i : Fin 1, (a i - 1)⁺ := by
  refine ⟨![2], ![1, 1], fun i ↦ by fin_cases i; norm_num,
    fun j ↦ by fin_cases j <;> norm_num, stopLoss_witness_two_vs_one_one, ?_⟩
  simp [posPart_def]

/-- **Sharpness of `F 0 = 0`**: without `F 0 = 0`, the constant monotone convex function `F ≡ 1`
violates `∑ j, F (b j) ≤ ∑ i, F (a i)` on the stop-loss dominated distinct-cardinality pair
`a = ![2]`, `b = ![1, 1]`. -/
theorem exists_stopLoss_counterexample_without_map_zero :
    ∃ (a : Fin 1 → ℝ) (b : Fin 2 → ℝ) (F : ℝ → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ j : Fin 2, (b j - t)⁺ ≤ ∑ i : Fin 1, (a i - t)⁺) ∧
      MonotoneOn F (Ici (0 : ℝ)) ∧ ConvexOn ℝ (Ici (0 : ℝ)) F ∧
      ∑ i : Fin 1, F (a i) < ∑ j : Fin 2, F (b j) := by
  refine ⟨![2], ![1, 1], fun _ ↦ (1 : ℝ), fun i ↦ by fin_cases i; norm_num,
    fun j ↦ by fin_cases j <;> norm_num, stopLoss_witness_two_vs_one_one,
    monotoneOn_const, convexOn_const 1 (convex_Ici 0), ?_⟩
  simp

/-- **Sharpness of convexity**: without `ConvexOn ℝ (Ici 0) F`, the monotone concave function
`F x = min x 1` with `F 0 = 0` violates `∑ j, F (b j) ≤ ∑ i, F (a i)` on `a = ![2]`,
`b = ![1, 1]`. -/
theorem exists_stopLoss_counterexample_without_convexOn :
    ∃ (a : Fin 1 → ℝ) (b : Fin 2 → ℝ) (F : ℝ → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ j : Fin 2, (b j - t)⁺ ≤ ∑ i : Fin 1, (a i - t)⁺) ∧
      MonotoneOn F (Ici (0 : ℝ)) ∧ F 0 = 0 ∧ ¬ ConvexOn ℝ (Ici (0 : ℝ)) F ∧
      ∑ i : Fin 1, F (a i) < ∑ j : Fin 2, F (b j) := by
  refine ⟨![2], ![1, 1], fun x ↦ min x 1, fun i ↦ by fin_cases i; norm_num,
    fun j ↦ by fin_cases j <;> norm_num, stopLoss_witness_two_vs_one_one,
    fun x _ y _ hxy ↦ min_le_min_right 1 hxy, by norm_num, ?_, ?_⟩
  · intro hconv
    have hmid := hconv.2 (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    norm_num at hmid
  · simp [Fin.sum_univ_two]

/-- **Sharpness of monotonicity**: without `MonotoneOn F (Ici 0)`, the convex function
`F x = -x` with `F 0 = 0` violates `∑ j, F (b j) ≤ ∑ i, F (a i)` on the stop-loss dominated pair
`a = ![3]`, `b = ![2]`. -/
theorem exists_stopLoss_counterexample_without_monotoneOn :
    ∃ (a : Fin 1 → ℝ) (b : Fin 1 → ℝ) (F : ℝ → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ j : Fin 1, (b j - t)⁺ ≤ ∑ i : Fin 1, (a i - t)⁺) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) F ∧ F 0 = 0 ∧ ¬ MonotoneOn F (Ici (0 : ℝ)) ∧
      ∑ i : Fin 1, F (a i) < ∑ j : Fin 1, F (b j) := by
  refine ⟨![3], ![2], fun x ↦ -x, fun i ↦ by fin_cases i; norm_num,
    fun j ↦ by fin_cases j; norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro t _
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    exact posPart_mono (by linarith)
  · refine ⟨convex_Ici 0, fun x _ y _ p q _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  · intro hmono
    have h := hmono (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h
  · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num

end Witnesses

end TauCeti
