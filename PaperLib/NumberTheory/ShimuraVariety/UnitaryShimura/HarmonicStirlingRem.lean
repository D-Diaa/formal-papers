/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler-Mascheroni Harmonic Defect and Logarithmic Stirling Remainder Bounds

For positive integers $n \ge 1$ and $K \ge 1$, this module establishes explicit two-sided
elementary bounds for the harmonic logarithmic truncation defect relative to the
Euler-Mascheroni constant $\gamma$ and for the logarithmic Stirling remainder of $K!$:

1. **Harmonic defect bounds**: `harmonic_defect_bounds` proves
   $0 \le \sum_{k=1}^{n} \frac{1}{k} - \log n - \gamma \le \frac{1}{n}$ for all $n \ge 1$ by
   combining the monotone Euler-Mascheroni bracketing sequences with the elementary logarithm
   inequality $\log(1 + 1/n) \le 1/n$.
2. **Logarithmic Stirling remainder bounds**: `one_le_stirling_log_rem` and
   `stirling_log_rem_le_one_add_log` prove
   $1 \le \log(K!) - (K \log K - K) \le 1 + \log K$ for all $K \ge 1$ by induction on $K$ using
   $\frac{1}{K+1} \le \log(K + 1) - \log K \le \frac{1}{K}$.
3. **Combined remainder package**: `harmonic_and_stirling_rem_bounds` assembles the nonnegativity
  and
   unit-offset upper bounds for both remainders simultaneously.
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem

private theorem sum_Icc_one_div_eq_harmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) = (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [harmonic_zero]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hmem, ih, harmonic_succ, one_div]
    push_cast
    ring

private theorem log_succ_sub_log_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ∧
      Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
  refine ⟨?_, ?_⟩
  · have hlog_lo := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_ne hm1_ne] at hlog_lo
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
      have hsplit : (m : ℝ) / ((m : ℝ) + 1) =
          ((m : ℝ) + 1) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by
        rw [← sub_div]
        ring_nf
      rw [hsplit, div_self hm1_ne]
      ring
    linarith
  · have hlog_hi := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    rw [Real.log_div hm1_ne hm_ne, add_div, div_self hm_ne, add_sub_cancel_left] at hlog_hi
    exact hlog_hi

private theorem stirling_log_rem_succ_sub (m : ℕ) :
    (Real.log (((m + 1).factorial : ℕ) : ℝ) -
        (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) -
      (Real.log (m.factorial : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))) =
    1 - (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_log :
      Real.log (((m + 1).factorial : ℕ) : ℝ) =
        Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hm1_ne hfac_ne]
  rw [hfac_log, Nat.cast_add, Nat.cast_one]
  ring

/-- Two-sided quantitative bounds for the harmonic truncation defect: for every $n \ge 1$,
$0 \le \sum_{k=1}^{n} \frac{1}{k} - \log n - \gamma \le \frac{1}{n}$. -/
theorem harmonic_defect_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ) -
        Real.eulerMascheroniConstant ∧
      (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ) -
        Real.eulerMascheroniConstant ≤ 1 / (n : ℝ) := by
  rw [sum_Icc_one_div_eq_harmonic]
  have hn0 : n ≠ 0 := by omega
  have hupper_seq := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq', ite_eq_right hn0] at hupper_seq
  have hlower_seq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  rw [Real.eulerMascheroniSeq] at hlower_seq
  have hlog_hi := (log_succ_sub_log_bounds hn).2
  exact ⟨by linarith, by linarith⟩

/-- Sharp unit lower bound for the logarithmic Stirling remainder: for every $K \ge 1$,
$1 \le \log(K!) - (K \log K - K)$. -/
theorem one_le_stirling_log_rem {K_ord : ℕ} (hK : 1 ≤ K_ord) :
    1 ≤ Real.log (K_ord.factorial : ℝ) -
      ((K_ord : ℝ) * Real.log (K_ord : ℝ) - (K_ord : ℝ)) := by
  refine Nat.le_induction ?_ ?_ K_ord hK
  · simp
  · intro m hm ih
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left (log_succ_sub_log_bounds hm).2 hm_pos.le
    rw [one_div, mul_inv_cancel₀ hm_pos.ne'] at hmul
    have hdiff := stirling_log_rem_succ_sub m
    linarith

/-- Logarithmic upper bound for the Stirling remainder: for every $K \ge 1$,
$\log(K!) - (K \log K - K) \le 1 + \log K$. -/
theorem stirling_log_rem_le_one_add_log {K_ord : ℕ} (hK : 1 ≤ K_ord) :
    Real.log (K_ord.factorial : ℝ) -
      ((K_ord : ℝ) * Real.log (K_ord : ℝ) - (K_ord : ℝ)) ≤
      1 + Real.log (K_ord : ℝ) := by
  refine Nat.le_induction ?_ ?_ K_ord hK
  · simp
  · intro m hm ih
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (log_succ_sub_log_bounds hm).1 hm1_pos.le
    rw [one_div, mul_inv_cancel₀ hm1_pos.ne'] at hmul
    have hexpand :
        ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) =
          (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) +
            (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
      ring
    have hdiff := stirling_log_rem_succ_sub m
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
    rw [hcast] at hdiff ⊢
    linarith

/-- Simultaneous nonnegativity and upper bounds for the Euler-Mascheroni harmonic truncation
defect and the logarithmic Stirling factorial remainder for $n \ge 1$ and $K \ge 1$. -/
theorem harmonic_and_stirling_rem_bounds
    {n K_ord : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K_ord) :
    (0 ≤ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ) -
        Real.eulerMascheroniConstant ∧
      (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ) -
        Real.eulerMascheroniConstant ≤ 1) ∧
    (0 ≤ Real.log (K_ord.factorial : ℝ) - ((K_ord : ℝ) * Real.log (K_ord : ℝ) - (K_ord : ℝ)) ∧
      Real.log (K_ord.factorial : ℝ) - ((K_ord : ℝ) * Real.log (K_ord : ℝ) - (K_ord : ℝ)) ≤
        1 + Real.log (K_ord : ℝ)) := by
  have hharm := harmonic_defect_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hinv_le_one : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hstir_lo := one_le_stirling_log_rem hK
  have hstir_hi := stirling_log_rem_le_one_add_log hK
  exact ⟨⟨hharm.1, hharm.2.trans hinv_le_one⟩, ⟨by linarith, hstir_hi⟩⟩

/-! ### 4. Factorial Logarithmic Bounds, Kudla Radial Green Profile, and Equipped Divisors -/

/-- Discrete Euler–Mascheroni harmonic truncation defect `H_n - log n - γ`. -/
@[expose] noncomputable def harmonicStirlingDefect (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ) - Real.eulerMascheroniConstant

/-- Lower Stirling bound `n * log n - n ≤ log(n!)` for all `n : ℕ`. -/
theorem factorial_log_ge (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hrem := (harmonic_and_stirling_rem_bounds hn1 hn1).2.1
    linarith

/-- Upper Stirling bound `log(n!) - (n * log n - n) ≤ 2 * (1 + log(1 + n))` for `1 ≤ n`. -/
theorem factorial_log_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) ≤
      2 * (1 + Real.log (1 + (n : ℝ))) := by
  have hhi := (harmonic_and_stirling_rem_bounds hn hn).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log (1 + (n : ℝ)) :=
    Real.log_le_log hn_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith)
  linarith

/-- Tensor-order logarithmic scaling `(1 + log(1 + K_ord)) / R_ten ≤ 1 + log(1 + K_ord / R_ten)`
for `1 ≤ R_ten`. -/
theorem log_ord_scale {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ) :
    (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
  have hR1 : (1 : ℝ) ≤ (R_ten : ℝ) := Nat.one_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := by linarith
  have hK_nn : (0 : ℝ) ≤ (K_ord : ℝ) := Nat.cast_nonneg K_ord
  have hprod_le : 1 + (K_ord : ℝ) ≤ (R_ten : ℝ) * (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
    field_simp [hR_pos.ne']
    linarith
  have hlog_le : Real.log (1 + (K_ord : ℝ)) ≤
      Real.log (R_ten : ℝ) + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
    calc Real.log (1 + (K_ord : ℝ))
        ≤ Real.log ((R_ten : ℝ) * (1 + (K_ord : ℝ) / (R_ten : ℝ))) :=
          Real.log_le_log (by linarith) hprod_le
      _ = Real.log (R_ten : ℝ) + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) :=
          Real.log_mul hR_pos.ne' (by positivity)
  have hlogR : Real.log (R_ten : ℝ) ≤ (R_ten : ℝ) - 1 := by
    have h := Real.log_le_sub_one_of_pos hR_pos
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) :=
    Real.log_nonneg (by linarith [div_nonneg hK_nn hR_pos.le])
  rw [div_le_iff₀ hR_pos]
  nlinarith

/-- Kudla's archimedean radial Green profile `ξ_Kud(y, r) = E₁(y r)`. -/
@[expose] noncomputable def kudlaRadialGreen (y r : ℝ) : ℝ :=
  Real.expIntegralE1 (y * r)

/-- Definitional unfolding of `kudlaRadialGreen`. -/
theorem kudlaRadialGreen_def (y r : ℝ) :
    kudlaRadialGreen y r = Real.expIntegralE1 (y * r) :=
  rfl

/-- Exact logarithmic singularity of Kudla's radial Green profile as `r → 0⁺`: for `y > 0`,
`lim_{r → 0⁺} (kudlaRadialGreen y r + log r) = -γ - log y`. -/
theorem tendsto_kudlaRadialGreen_add_log_nhdsGT_zero {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun r : ℝ ↦ kudlaRadialGreen y r + Real.log r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant - Real.log y)) := by
  have hcont : Continuous (fun r : ℝ ↦ Real.expIntegralSeries (-(y * r))) :=
    Real.differentiable_expIntegralSeries.continuous.comp
      ((continuous_const.mul continuous_id).neg)
  have hS : Filter.Tendsto (fun r : ℝ ↦ Real.expIntegralSeries (-(y * r)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun r : ℝ ↦ Real.expIntegralSeries (-(y * r)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.expIntegralSeries (-(y * 0)))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.expIntegralSeries_zero] using h0
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ -Real.eulerMascheroniConstant - Real.log y -
        Real.expIntegralSeries (-(y * r)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant - Real.log y)) := by
    simpa using
      (tendsto_const_nhds (x := -Real.eulerMascheroniConstant - Real.log y)).sub hS
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [kudlaRadialGreen_def, Real.expIntegralE1_eq_series (mul_pos hy hr),
    Real.log_mul hy.ne' hr.ne']
  ring

/-- Equipped arithmetic divisor class on a type `Cycle` of `1`-dimensional test cycles,
consisting of finite-place intersection multiplicity `finIntersect`, archimedean Green evaluation
`greenEval`, and generic-fiber Chern degree `chernDeg`. -/
@[ext]
structure EquippedDivisorClass (Cycle : Type*) where
  /-- Non-archimedean intersection multiplicity functional. -/
  finIntersect : Cycle → ℝ
  /-- Archimedean Green evaluation functional. -/
  greenEval : Cycle → ℝ
  /-- Generic-fiber first Chern degree functional. -/
  chernDeg : Cycle → ℝ

/-- Termwise addition on `EquippedDivisorClass Cycle`. -/
instance instAddEquippedDivisorClass {Cycle : Type*} : Add (EquippedDivisorClass Cycle) where
  add Z₁ Z₂ :=
    ⟨Z₁.finIntersect + Z₂.finIntersect, Z₁.greenEval + Z₂.greenEval, Z₁.chernDeg + Z₂.chernDeg⟩

/-- Generic-fiber Chern degree component of `Z₁ + Z₂`. -/
@[simp]
theorem EquippedDivisorClass.add_chernDeg {Cycle : Type*} (Z₁ Z₂ : EquippedDivisorClass Cycle) :
    (Z₁ + Z₂).chernDeg = Z₁.chernDeg + Z₂.chernDeg :=
  rfl

/-- Purely archimedean equipped divisor class `a(g) := (0, g, 0)`. -/
@[expose] def pureArchEquipped {Cycle : Type*} (g : Cycle → ℝ) : EquippedDivisorClass Cycle :=
  ⟨0, g, 0⟩

/-- Constant-metric shift class `(0, c * deg, 0)`. -/
@[expose] def constMetricEquipped {Cycle : Type*} (deg : Cycle → ℝ) (c : ℝ) :
    EquippedDivisorClass Cycle :=
  pureArchEquipped (fun C ↦ c * deg C)

/-- Generic-fiber Chern degree component of `constMetricEquipped deg c` vanishes. -/
@[simp]
theorem constMetricEquipped_chernDeg {Cycle : Type*} (deg : Cycle → ℝ) (c : ℝ) :
    (constMetricEquipped deg c).chernDeg = 0 :=
  rfl

/-- Arithmetic cycle height pairing `I_fin(C) + (1 / 2) * Ξ(C)`. -/
@[expose] noncomputable def arithCyclePairing {Cycle : Type*}
    (Z : EquippedDivisorClass Cycle) (C : Cycle) : ℝ :=
  Z.finIntersect C + (1 / 2 : ℝ) * Z.greenEval C

/-- Pairing a purely archimedean class `pureArchEquipped g` against `C` yields `(1 / 2) * g C`. -/
@[simp]
theorem arithCyclePairing_pureArchEquipped {Cycle : Type*} (g : Cycle → ℝ) (C : Cycle) :
    arithCyclePairing (pureArchEquipped g) C = (1 / 2 : ℝ) * g C := by
  simp [arithCyclePairing, pureArchEquipped]

/-- Degree-zero constant-metric invariance of `arithCyclePairing`. -/
theorem arithCyclePairing_add_constMetricEquipped_of_deg_zero {Cycle : Type*}
    (Z : EquippedDivisorClass Cycle) {deg : Cycle → ℝ} (c : ℝ) {C : Cycle}
    (hdeg : deg C = 0) :
    arithCyclePairing (Z + constMetricEquipped deg c) C = arithCyclePairing Z C := by
  change (Z.finIntersect C + 0) + (1 / 2 : ℝ) * (Z.greenEval C + c * deg C) =
    Z.finIntersect C + (1 / 2 : ℝ) * Z.greenEval C
  rw [hdeg, mul_zero, add_zero, add_zero]

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
