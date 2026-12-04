/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Small-Gain Separation Functions and Sign-Preserving Envelopes

Reusable smooth comparison-function separation infrastructure for nonlinear small-gain arguments on
`ℝ`:

1. **$C^1$ sign-preserving bounding functions**:
   `PaperLib.ODE.exists_c1_between_zero_and_pos_neg` constructs, for any `ε > 0`, a continuously
   differentiable function `ρ : ℝ → ℝ` with `|deriv ρ r| < ε` everywhere, strictly sandwiched
   between `0` and any continuous sign-preserving function `ρ₀ : ℝ → ℝ` (`ρ₀ r < ρ r < 0` on
   `(-∞, 0)` and `0 < ρ r < ρ₀ r` on `(0, ∞)`).
2. **Smooth small-gain separation functions**:
   - `PaperLib.ODE.exists_c1_compl_zero_between_of_smallGain` constructs a continuous, strictly
     increasing function `φ : ℝ → ℝ` with `φ 0 = 0`, `Tendsto φ atTop atTop`,
     `Tendsto φ atBot atBot`, `ContDiffOn ℝ 1 φ {0}ᶜ`, and `0 < deriv φ r` on `{0}ᶜ`, strictly
     separating `φ₁⁻¹` and `φ₂` (`r < φ₁ (φ r) ∧ φ r < φ₂ r` on `(-∞, 0)` and
     `φ₂ r < φ r ∧ φ₁ (φ r) < r` on `(0, ∞)`) under the small-gain inequalities
     `r < φ₁ (φ₂ r)` for `r < 0` and `φ₁ (φ₂ r) < r` for `r > 0`.
   - `PaperLib.ODE.exists_odd_c1_compl_zero_between_of_smallGain` constructs an odd separating
     function (`∀ r, φ (-r) = -φ r`) with the same regularity and growth properties from
     class-$\mathcal{K}_\infty$ (`ODE.IsClassKInf`) gains `φ₁, φ₂` satisfying `φ₁ (φ₂ r) < r`
     for `r > 0`.
3. **Sharpness**:
   `PaperLib.ODE.not_exists_smallGain_separation_of_le` shows that strictness of the small-gain
   inequality cannot be relaxed to `φ₁ (φ₂ r) ≥ r` at any `r > 0` for monotone `φ₁`.
-/

open Filter Metric Set Topology ODE
open scoped ContDiff NNReal

namespace PaperLib.ODE

/-! ## 1. $C^1$ Bounding Functions -/

section C1Bounding

private noncomputable def unitBump (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 1) - Real.smoothTransition u

private lemma unitBump_zero : unitBump 0 = 1 := by
  simp [unitBump, Real.smoothTransition.one_of_one_le le_rfl,
    Real.smoothTransition.zero_of_nonpos le_rfl]

private lemma unitBump_nonneg (u : ℝ) : 0 ≤ unitBump u := by
  dsimp [unitBump]
  rcases le_or_gt u 0 with hu | hu
  · rw [Real.smoothTransition.zero_of_nonpos hu, sub_zero]
    rcases le_or_gt (u + 1) 0 with hu1 | hu1
    · rw [Real.smoothTransition.zero_of_nonpos hu1]
    · exact (Real.smoothTransition.pos_of_pos hu1).le
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    rcases lt_or_ge u 1 with hu1 | hu1
    · exact sub_nonneg.mpr (Real.smoothTransition.lt_one_of_lt_one hu1).le
    · rw [Real.smoothTransition.one_of_one_le hu1, sub_self]

private lemma contDiff_unitBump : ContDiff ℝ ∞ unitBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

private lemma unitBump_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : unitBump u = 0 := by
  dsimp [unitBump]
  rcases le_abs.mp hu with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma abs_lt_one_of_unitBump_ne_zero {u : ℝ} (hu : unitBump u ≠ 0) : |u| < 1 :=
  by_contra fun h ↦ hu (unitBump_eq_zero_of_one_le_abs (not_lt.mp h))

private lemma icc_int_eq_triple (m : ℤ) :
    Finset.Icc (m - 1) (m + 1) = insert (m - 1) (insert m {m + 1}) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma floor_eq_or_eq_sub_one {m : ℤ} {t : ℝ}
    (ht : t ∈ Ioo ((m : ℝ) - 1) ((m : ℝ) + 1)) : ⌊t⌋ = m ∨ ⌊t⌋ = m - 1 := by
  have hm_le : m - 1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; exact ht.1.le)
  have h_le_m : ⌊t⌋ ≤ m :=
    Int.lt_add_one_iff.mp (by exact_mod_cast (Int.floor_le t).trans_lt ht.2)
  omega

private noncomputable def bumpSum (h : ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), h k * unitBump (t - k)

private lemma bumpSum_eqOn_Ioo (h : ℤ → ℝ) (m : ℤ) :
    EqOn (bumpSum h)
      (fun t ↦ ∑ k ∈ Finset.Icc (m - 1) (m + 1), h k * unitBump (t - k))
      (Ioo ((m : ℝ) - 1) ((m : ℝ) + 1)) := fun t ht ↦ by
  rcases floor_eq_or_eq_sub_one ht with hfl | hfl
  · simp [bumpSum, hfl]
  · have htm : t < m := by
      have := Int.lt_floor_add_one t; rw [hfl] at this; push_cast at this; linarith
    have hleft := unitBump_eq_zero_of_one_le_abs (u := t - ((m - 2 : ℤ) : ℝ))
      (le_abs.mpr (.inl (by push_cast; linarith [ht.1])))
    have hright := unitBump_eq_zero_of_one_le_abs (u := t - ((m + 1 : ℤ) : ℝ))
      (le_abs.mpr (.inr (by push_cast; linarith)))
    have hIcc1 : Finset.Icc (m - 2) m = insert (m - 2) (insert (m - 1) {m}) := by
      simpa only [show (m - 1 - 1 : ℤ) = m - 2 by omega, show (m - 1 + 1 : ℤ) = m by omega] using
        icc_int_eq_triple (m - 1)
    simp only [bumpSum, hfl]
    rw [show Finset.Icc (m - 1 - 1) (m - 1 + 1) = Finset.Icc (m - 2) m by
        rw [show (m - 1 - 1 : ℤ) = m - 2 by omega, show (m - 1 + 1 : ℤ) = m by omega],
      hIcc1, icc_int_eq_triple m,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
      hleft, hright]
    ring

private lemma contDiff_bumpSum (h : ℤ → ℝ) : ContDiff ℝ ∞ (bumpSum h) := by
  rw [contDiff_iff_contDiffAt]
  intro t; let m : ℤ := ⌊t⌋
  have hs_cd : ContDiff ℝ ∞
      (fun y : ℝ ↦ ∑ k ∈ Finset.Icc (m - 1) (m + 1), h k * unitBump (y - k)) :=
    ContDiff.sum fun k _ ↦
      contDiff_const.mul (contDiff_unitBump.comp (contDiff_id.sub contDiff_const))
  exact hs_cd.contDiffAt.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith [Int.floor_le t], Int.lt_floor_add_one t⟩)
      (bumpSum_eqOn_Ioo h m))

private lemma deriv_bumpSum_eq (h : ℤ → ℝ) (t : ℝ) :
    deriv (bumpSum h) t =
      ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), h k * deriv unitBump (t - k) := by
  let m : ℤ := ⌊t⌋
  have ht_mem : t ∈ Ioo ((m : ℝ) - 1) ((m : ℝ) + 1) :=
    ⟨by linarith [Int.floor_le t], Int.lt_floor_add_one t⟩
  have hev : bumpSum h =ᶠ[𝓝 t]
      fun y ↦ ∑ k ∈ Finset.Icc (m - 1) (m + 1), h k * unitBump (y - k) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) (bumpSum_eqOn_Ioo h m)
  rw [hev.deriv_eq]
  have hd : ∀ k ∈ Finset.Icc (m - 1) (m + 1),
      HasDerivAt (fun y : ℝ ↦ h k * unitBump (y - k))
        (h k * deriv unitBump (t - k)) t := fun k _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (k : ℝ)
    have h2 : HasDerivAt unitBump (deriv unitBump (t - k)) (t - k) :=
      (contDiff_unitBump.differentiable (by decide) (t - k)).hasDerivAt
    simpa only [Function.comp_def, mul_one] using (h2.comp t h1).const_mul (h k)
  exact (HasDerivAt.fun_sum hd).deriv

private lemma sum_Icc_unitBump (t : ℝ) :
    ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), unitBump (t - k) = 1 := by
  set m : ℤ := ⌊t⌋
  rw [icc_int_eq_triple m, Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [unitBump]
  have h1 : Real.smoothTransition (t - ((m - 1 : ℤ) : ℝ) + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by push_cast; linarith [Int.floor_le t])
  have h0 : Real.smoothTransition (t - ((m + 1 : ℤ) : ℝ)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by push_cast; linarith [Int.lt_floor_add_one t])
  have heq1 : t - ((m - 1 : ℤ) : ℝ) = t - (m : ℝ) + 1 := by push_cast; ring
  have heq2 : t - ((m + 1 : ℤ) : ℝ) + 1 = t - (m : ℝ) := by push_cast; ring
  rw [h1, h0, heq1, heq2]
  ring

private lemma bumpSum_le_of_forall_le {c : ℤ → ℝ} {t M : ℝ}
    (hc : ∀ k : ℤ, |t - k| < 1 → c k ≤ M) : bumpSum c t ≤ M := by
  calc bumpSum c t
      ≤ ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), M * unitBump (t - k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hψ : unitBump (t - k) = 0
        · simp [hψ]
        · exact mul_le_mul_of_nonneg_right
            (hc k (abs_lt_one_of_unitBump_ne_zero hψ)) (unitBump_nonneg _)
    _ = M := by rw [← Finset.mul_sum, sum_Icc_unitBump t, mul_one]

private lemma exists_pos_bound_deriv_unitBump :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |deriv unitBump u| ≤ B := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩
    ((contDiff_unitBump.continuous_deriv (by simp) |>.abs).continuousOn
      (s := Icc (-1 : ℝ) 1))
  refine ⟨|deriv unitBump u₀| + 1, by positivity, fun u ↦ ?_⟩
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · exact (hu₀ hu).trans (lt_add_one _).le
  · rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have hev : unitBump =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      rcases hu with hu | hu
      · exact eventually_of_mem (Iio_mem_nhds hu) fun y (hy : y < -1) ↦
          unitBump_eq_zero_of_one_le_abs (le_abs.mpr (.inr (by linarith)))
      · exact eventually_of_mem (Ioi_mem_nhds hu) fun y (hy : 1 < y) ↦
          unitBump_eq_zero_of_one_le_abs (le_abs.mpr (.inl (by linarith)))
    rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

private lemma bumpSum_log_deriv_bound {c : ℤ → ℝ} {B ε : ℝ} (hc_pos : ∀ k, 0 < c k)
    (hB_pos : 0 < B) (hε : 0 < ε) (hB_le : ∀ u, |deriv unitBump u| ≤ B)
    (hc_bound : ∀ k : ℤ, c k ≤ ε * min 1 (Real.exp (2 * ((k : ℝ) - 1))) / (12 * B))
    {r : ℝ} (hr : 0 < r) :
    |deriv (fun y ↦ bumpSum c (Real.log y)) r| ≤ min (ε / 4) (r * ε / 4) := by
  have hderiv_r : deriv (fun y ↦ bumpSum c (Real.log y)) r =
      (∑ k ∈ Finset.Icc (⌊Real.log r⌋ - 1) (⌊Real.log r⌋ + 1),
        c k * deriv unitBump (Real.log r - k)) * r⁻¹ := by
    have h2 := ((contDiff_bumpSum c).differentiable (by decide) (Real.log r)).hasDerivAt
    simpa only [Function.comp_def, deriv_bumpSum_eq] using
      (h2.comp r (Real.hasDerivAt_log hr.ne')).deriv
  rw [hderiv_r, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  let t : ℝ := Real.log r
  have hterm : ∀ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1),
      |c k * deriv unitBump (t - k)| * r⁻¹ ≤ min (ε / 12) (r * ε / 12) := fun k _ ↦ by
    by_cases htk : 1 < |t - k|
    · have hev : unitBump =ᶠ[𝓝 (t - k)] fun _ ↦ (0 : ℝ) := by
        rcases lt_abs.mp htk with h1 | h1
        · exact eventually_of_mem (Ioi_mem_nhds h1) fun y (hy : 1 < y) ↦
            unitBump_eq_zero_of_one_le_abs (le_abs.mpr (.inl hy.le))
        · have hlt_neg : t - k < -1 := by linarith
          exact eventually_of_mem (Iio_mem_nhds hlt_neg) fun y (hy : y < -1) ↦
            unitBump_eq_zero_of_one_le_abs (le_abs.mpr (.inr (by linarith)))
      rw [hev.deriv_eq, deriv_const, mul_zero, abs_zero, zero_mul]
      exact le_min (by positivity) (by positivity)
    · push Not at htk
      let x : ℝ := Real.exp ((k : ℝ) - 1)
      have hx_pos : 0 < x := Real.exp_pos _
      have hx_le_r : x ≤ r := by
        rw [← Real.exp_log hr]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp htk).1])
      have hexp2 : Real.exp (2 * ((k : ℝ) - 1)) = x ^ 2 := by
        rw [show 2 * ((k : ℝ) - 1) = ((k : ℝ) - 1) + ((k : ℝ) - 1) by ring, Real.exp_add, sq]
      have hck_le : c k ≤ ε * min 1 (x ^ 2) / (12 * B) := by rw [← hexp2]; exact hc_bound k
      have hprod1 :
          |c k * deriv unitBump (t - k)| * r⁻¹ ≤ ε * min 1 (x ^ 2) / (12 * x) := by
        rw [abs_mul, abs_of_pos (hc_pos k)]
        have hm_nn : 0 ≤ ε * min 1 (x ^ 2) / (12 * B) :=
          div_nonneg (mul_nonneg hε.le (le_min zero_le_one (sq_nonneg x))) (by positivity)
        calc c k * |deriv unitBump (t - k)| * r⁻¹
            ≤ (ε * min 1 (x ^ 2) / (12 * B)) * B * r⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hck_le (hB_le (t - k)) (abs_nonneg _) hm_nn) (inv_pos.mpr hr).le
          _ ≤ (ε * min 1 (x ^ 2) / (12 * B)) * B * x⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ hx_pos hx_le_r) (mul_nonneg hm_nn hB_pos.le)
          _ = ε * min 1 (x ^ 2) / (12 * x) := by
              have hBne := hB_pos.ne'; have hxne := hx_pos.ne'; field_simp [hBne, hxne]
      refine hprod1.trans (le_min ?_ ?_)
      · have hmin_x : min 1 (x ^ 2) ≤ x := by
          rcases le_total x 1 with hx1 | hx1
          · exact (min_le_right 1 (x ^ 2)).trans (by nlinarith)
          · exact (min_le_left 1 (x ^ 2)).trans hx1
        calc ε * min 1 (x ^ 2) / (12 * x) ≤ ε * x / (12 * x) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_x hε.le) (by positivity)
          _ = ε / 12 := by have hxne := hx_pos.ne'; field_simp [hxne]
      · calc ε * min 1 (x ^ 2) / (12 * x) ≤ ε * x ^ 2 / (12 * x) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (min_le_right 1 (x ^ 2)) hε.le) (by positivity)
          _ = x * ε / 12 := by have hxne := hx_pos.ne'; field_simp [hxne]
          _ ≤ r * ε / 12 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx_le_r hε.le) (by norm_num)
  have hcard : ((Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1)).card : ℝ) ≤ 3 := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : (⌊t⌋ + 1 + 1 - (⌊t⌋ - 1)).toNat ≤ 3)
  calc |∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), c k * deriv unitBump (t - k)| * r⁻¹
      ≤ (∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1),
          |c k * deriv unitBump (t - k)|) * r⁻¹ :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hr).le
    _ = ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), |c k * deriv unitBump (t - k)| * r⁻¹ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), min (ε / 12) (r * ε / 12) := Finset.sum_le_sum hterm
    _ ≤ 3 * min (ε / 12) (r * ε / 12) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (le_min (by positivity) (by positivity))
    _ = min (ε / 4) (r * ε / 4) := by
        rw [mul_min_of_nonneg _ _ (by norm_num),
          show (3 : ℝ) * (ε / 12) = ε / 4 by ring,
          show (3 : ℝ) * (r * ε / 12) = r * ε / 4 by ring]

private lemma exists_c1_pos_between {f : ℝ → ℝ} (hcont : Continuous f) (hpos : ∀ r > 0, 0 < f r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rhoPos : ℝ → ℝ, ContDiff ℝ 1 rhoPos ∧ (∀ r ≤ 0, rhoPos r = 0) ∧
      (∀ r, |deriv rhoPos r| ≤ ε / 4) ∧ (∀ r > 0, 0 < rhoPos r ∧ rhoPos r < f r) := by
  obtain ⟨B, hB_pos, hB_le⟩ := exists_pos_bound_deriv_unitBump
  have hmin_pos : ∀ k : ℤ, ∃ m > (0 : ℝ),
      ∀ r ∈ Icc (Real.exp ((k : ℝ) - 1)) (Real.exp ((k : ℝ) + 1)), m ≤ f r := fun k ↦ by
    obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨Real.exp ((k : ℝ) - 1), left_mem_Icc.mpr (Real.exp_le_exp.mpr (by linarith))⟩
      (hcont.continuousOn (s := Icc (Real.exp ((k : ℝ) - 1)) (Real.exp ((k : ℝ) + 1))))
    exact ⟨f r₀, hpos r₀ ((Real.exp_pos _).trans_le hr₀.1), fun r hr ↦ hmin hr⟩
  choose m hm_pos hm_le using hmin_pos
  let c : ℤ → ℝ := fun k ↦
    min (m k / 2) (min (Real.exp (2 * ((k : ℝ) - 1)))
      (ε * min 1 (Real.exp (2 * ((k : ℝ) - 1))) / (12 * B)))
  have hc_pos : ∀ k : ℤ, 0 < c k := fun k ↦
    lt_min (half_pos (hm_pos k))
      (lt_min (Real.exp_pos _)
        (div_pos (mul_pos hε (lt_min one_pos (Real.exp_pos _))) (by positivity)))
  let rhoPos : ℝ → ℝ := fun r ↦ if 0 < r then bumpSum c (Real.log r) else 0
  have hrhoPos_nonpos : ∀ r ≤ 0, rhoPos r = 0 := fun r hr ↦ by
    dsimp [rhoPos]; exact ite_eq_right_iff.mpr fun h ↦ absurd hr h.not_ge
  have hrhoPos_pos_at : ∀ r > 0, rhoPos r = bumpSum c (Real.log r) := fun r hr ↦ by
    dsimp [rhoPos]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
  have hrhoPos_pos_eq : ∀ r > 0, rhoPos =ᶠ[𝓝 r] fun y ↦ bumpSum c (Real.log y) := fun r hr ↦
    eventually_of_mem (Ioi_mem_nhds hr) fun y (hy : 0 < y) ↦ hrhoPos_pos_at y hy
  have hrhoPos_cdOn : ContDiffOn ℝ 1 rhoPos (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun r hr ↦
      (((contDiff_bumpSum c).contDiffAt.comp r (Real.contDiffAt_log.mpr hr.ne')).of_le
        (by decide)).congr_of_eventuallyEq (hrhoPos_pos_eq r hr)
  have hrhoPos_deriv_bound : ∀ r > 0, |deriv rhoPos r| ≤ min (ε / 4) (r * ε / 4) := fun r hr ↦ by
    rw [(hrhoPos_pos_eq r hr).deriv_eq]
    exact bumpSum_log_deriv_bound hc_pos hB_pos hε hB_le
      (fun k ↦ (min_le_right _ _).trans (min_le_right _ _)) hr
  have hrhoPos_bounds : ∀ r > 0, 0 < rhoPos r ∧ rhoPos r < f r := fun r hr ↦ by
    rw [hrhoPos_pos_at r hr]
    have hpos_sum : 0 < bumpSum c (Real.log r) := by
      by_contra hnot; push Not at hnot
      have hterm_nn : ∀ k ∈ Finset.Icc (⌊Real.log r⌋ - 1) (⌊Real.log r⌋ + 1),
          0 ≤ c k * unitBump (Real.log r - k) :=
        fun k _ ↦ mul_nonneg (hc_pos k).le (unitBump_nonneg _)
      have hsum0 : ∑ k ∈ Finset.Icc (⌊Real.log r⌋ - 1) (⌊Real.log r⌋ + 1),
          unitBump (Real.log r - k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ (mul_eq_zero.mp (le_antisymm
          ((Finset.single_le_sum hterm_nn hk).trans hnot) (hterm_nn k hk))).resolve_left
          (hc_pos k).ne'
      linarith [sum_Icc_unitBump (Real.log r)]
    have hup_sum : bumpSum c (Real.log r) ≤ f r / 2 :=
      bumpSum_le_of_forall_le fun (k : ℤ) htk ↦ by
        have hr_mem : r ∈ Icc (Real.exp ((k : ℝ) - 1)) (Real.exp ((k : ℝ) + 1)) := by
          rw [← Real.exp_log hr]
          exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_lt.mp htk).1]),
            Real.exp_le_exp.mpr (by linarith [(abs_lt.mp htk).2])⟩
        exact (min_le_left _ _).trans
          (div_le_div_of_nonneg_right (hm_le k r hr_mem) zero_le_two)
    exact ⟨hpos_sum, hup_sum.trans_lt (half_lt_self (hpos r hr))⟩
  have hrhoPos_small : ∀ r ∈ Ioo (0 : ℝ) 1, rhoPos r ≤ r ^ 2 := fun r ⟨hr0, _⟩ ↦ by
    rw [hrhoPos_pos_at r hr0]
    refine bumpSum_le_of_forall_le fun (k : ℤ) htk ↦ ?_
    calc c k ≤ Real.exp (2 * ((k : ℝ) - 1)) := (min_le_right _ _).trans (min_le_left _ _)
      _ = Real.exp ((k : ℝ) - 1) ^ 2 := by
          rw [show 2 * ((k : ℝ) - 1) = ((k : ℝ) - 1) + ((k : ℝ) - 1) by ring, Real.exp_add, sq]
      _ ≤ r ^ 2 := by
          have hexp_le : Real.exp ((k : ℝ) - 1) ≤ r := by
            rw [← Real.exp_log hr0]; exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp htk).1])
          exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
  have hderiv0 : HasDerivAt rhoPos 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim_abs : Tendsto (fun y : ℝ ↦ |y|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim_abs
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
      with r (hr1 : r < 1) (hr0 : r ≠ 0)
    rw [Real.norm_eq_abs, slope_def_field, hrhoPos_nonpos 0 le_rfl, sub_zero, sub_zero, abs_div]
    rcases lt_or_gt_of_ne hr0 with hneg | hpos_r
    · rw [hrhoPos_nonpos r hneg.le, abs_zero, zero_div]; exact abs_nonneg r
    · rw [abs_of_pos (hrhoPos_bounds r hpos_r).1, abs_of_pos hpos_r, div_le_iff₀ hpos_r, ← sq]
      exact hrhoPos_small r ⟨hpos_r, hr1⟩
  have hderiv_neg : ∀ r < 0, deriv rhoPos r = 0 := fun r hr ↦ by
    have hev : rhoPos =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds hr) fun z hz ↦ hrhoPos_nonpos z hz.le
    rw [hev.deriv_eq, deriv_const]
  have hdiff : Differentiable ℝ rhoPos := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hr) fun y hy ↦ hrhoPos_nonpos y hy.le)
    · exact hderiv0.differentiableAt
    · exact (hrhoPos_cdOn.differentiableOn one_ne_zero r hr).differentiableAt (Ioi_mem_nhds hr)
  have hcont_deriv : Continuous (deriv rhoPos) := by
    rw [continuous_iff_continuousAt]
    intro r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact continuousAt_const.congr
        (eventually_of_mem (Iio_mem_nhds hr) fun y hy ↦ (hderiv_neg y hy).symm)
    · rw [ContinuousAt, hderiv0.deriv]
      have hlim : Tendsto (fun y : ℝ ↦ |y| * ε / 4) (𝓝 0) (𝓝 0) := by
        simpa only [abs_zero, zero_mul, zero_div] using
          ((continuous_abs.mul_const ε).div_const 4).continuousAt (x := (0 : ℝ)) |>.tendsto
      refine squeeze_zero_norm (fun y ↦ ?_) hlim
      rw [Real.norm_eq_abs]
      rcases le_or_gt y 0 with hy | hy
      · rcases eq_or_lt_of_le hy with rfl | hlt
        · rw [hderiv0.deriv, abs_zero]; positivity
        · rw [hderiv_neg y hlt, abs_zero]; positivity
      · rw [abs_of_pos hy]; exact (hrhoPos_deriv_bound y hy).trans (min_le_right _ _)
    · exact (hrhoPos_cdOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
        (Ioi_mem_nhds hr)
  have hderiv_all : ∀ r, |deriv rhoPos r| ≤ ε / 4 := fun r ↦ by
    rcases le_or_gt r 0 with hr | hr
    · rcases eq_or_lt_of_le hr with rfl | hlt
      · rw [hderiv0.deriv, abs_zero]; positivity
      · rw [hderiv_neg r hlt, abs_zero]; positivity
    · exact (hrhoPos_deriv_bound r hr).trans (min_le_left _ _)
  exact ⟨rhoPos, contDiff_one_iff_deriv.mpr ⟨hdiff, hcont_deriv⟩, hrhoPos_nonpos, hderiv_all,
    hrhoPos_bounds⟩

/-- **$C^1$ Bounding Function**: for any continuous function `ρ₀ : ℝ → ℝ` that is strictly
negative on `(-∞, 0)` and strictly positive on `(0, ∞)`, and any `ε > 0`, there exists a `C^1`
function `ρ : ℝ → ℝ` with `|deriv ρ r| < ε` everywhere such that `ρ₀ r < ρ r < 0` for `r < 0`
and `0 < ρ r < ρ₀ r` for `r > 0`. -/
public theorem exists_c1_between_zero_and_pos_neg {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hneg : ∀ r < 0, ρ₀ r < 0) (hpos : ∀ r > 0, 0 < ρ₀ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ 1 ρ ∧ (∀ r, |deriv ρ r| < ε) ∧
      (∀ r < 0, ρ₀ r < ρ r ∧ ρ r < 0) ∧ (∀ r > 0, 0 < ρ r ∧ ρ r < ρ₀ r) := by
  obtain ⟨rhoPos, hPos_cd, hPos_nonpos, hPos_deriv, hPos_bounds⟩ :=
    exists_c1_pos_between hcont hpos hε
  obtain ⟨rhoNeg, hNeg_cd, hNeg_nonpos, hNeg_deriv, hNeg_bounds⟩ :=
    exists_c1_pos_between (hcont.comp continuous_neg).neg
      (fun r hr ↦ neg_pos.mpr (hneg (-r) (neg_lt_zero.mpr hr))) hε
  let ρ : ℝ → ℝ := fun r ↦ rhoPos r - rhoNeg (-r)
  refine ⟨ρ, hPos_cd.sub (hNeg_cd.comp contDiff_neg), fun r ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h1 := (hPos_cd.differentiable one_ne_zero r).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ rhoNeg (-y)) (-deriv rhoNeg (-r)) r := by
      simpa only [Function.comp_def, mul_neg_one] using
        (hNeg_cd.differentiable one_ne_zero (-r)).hasDerivAt.comp r (hasDerivAt_neg r)
    have h12 :
        HasDerivAt (fun y : ℝ ↦ rhoPos y - rhoNeg (-y))
          (deriv rhoPos r - (-deriv rhoNeg (-r))) r := h1.sub h2
    have hderiv_eq : deriv ρ r = deriv rhoPos r + deriv rhoNeg (-r) := by
      rw [h12.deriv, sub_neg_eq_add]
    rw [hderiv_eq]
    calc |deriv rhoPos r + deriv rhoNeg (-r)|
        ≤ |deriv rhoPos r| + |deriv rhoNeg (-r)| := abs_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hPos_deriv r) (hNeg_deriv (-r))
      _ < ε := by linarith
  · have h1 := hPos_nonpos r hr.le
    obtain ⟨h2a, h2b⟩ := hNeg_bounds (-r) (neg_pos.mpr hr)
    have h2b' : rhoNeg (-r) < -ρ₀ r := by convert h2b using 2; simp
    dsimp [ρ]; rw [h1, zero_sub]; exact ⟨by linarith, by linarith⟩
  · have h2 := hNeg_nonpos (-r) (neg_nonpos.mpr hr.le)
    obtain ⟨h1a, h1b⟩ := hPos_bounds r hr
    dsimp [ρ]; rw [h2, sub_zero]; exact ⟨h1a, h1b⟩

end C1Bounding

/-! ## 2. Small-Gain Separation Functions -/

section SmallGainSeparation

private lemma continuous_unitBump : Continuous unitBump :=
  contDiff_unitBump.continuous

private noncomputable def unitTransitionNorm : ℝ := ∫ s in (-1 : ℝ)..1, unitBump s

private lemma unitTransitionNorm_pos : 0 < unitTransitionNorm :=
  intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    continuous_unitBump.continuousOn (fun s _ ↦ unitBump_nonneg s)
    ⟨0, by norm_num, by simp [unitBump_zero]⟩

private noncomputable def unitTransition (u : ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..u, unitBump s) / unitTransitionNorm

private lemma contDiff_of_hasDerivAt {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f x) x)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ F := by
  rw [show (∞ : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω) from rfl, contDiff_iff_forall_nat_le]
  intro m _
  induction m generalizing F f with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt)
  | succ m _ =>
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = ((m : ℕ) : ℕ∞ω) + 1 from by push_cast; rfl,
      contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f x),
      contDiff_const.smulRight (hf.of_le (by simp)), fun x ↦ (hF x).hasFDerivAt⟩

private lemma hasDerivAt_unitTransition (u : ℝ) :
    HasDerivAt unitTransition (unitBump u / unitTransitionNorm) u :=
  (intervalIntegral.integral_hasDerivAt_right
    (continuous_unitBump.intervalIntegrable (-1) u)
    (continuous_unitBump.stronglyMeasurableAtFilter _ _)
    continuous_unitBump.continuousAt).div_const unitTransitionNorm

private lemma contDiff_unitTransition : ContDiff ℝ ∞ unitTransition :=
  contDiff_of_hasDerivAt hasDerivAt_unitTransition
    (contDiff_unitBump.div_const unitTransitionNorm)

private lemma deriv_unitTransition_nonneg (u : ℝ) : 0 ≤ deriv unitTransition u := by
  rw [(hasDerivAt_unitTransition u).deriv]
  exact div_nonneg (unitBump_nonneg u) unitTransitionNorm_pos.le

private lemma deriv_unitTransition_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv unitTransition u := by
  rw [(hasDerivAt_unitTransition u).deriv]
  refine div_pos ?_ unitTransitionNorm_pos
  dsimp [unitBump]
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [Real.smoothTransition.zero_of_nonpos hu0, sub_zero]
    exact Real.smoothTransition.pos_of_pos (by linarith [hu.1])
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hu.2)

private lemma unitTransition_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : unitTransition u = 0 := by
  have h0 : ∫ s in (-1 : ℝ)..u, unitBump s = 0 := by
    rw [intervalIntegral.integral_of_ge hu]
    have hset : ∫ s in Ioc u (-1 : ℝ), unitBump s = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        unitBump_eq_zero_of_one_le_abs (le_abs.mpr (.inr (by linarith [hs.2])))
    rw [hset, neg_zero]
  simp [unitTransition, h0]

private lemma unitTransition_of_one_le {u : ℝ} (hu : 1 ≤ u) : unitTransition u = 1 := by
  have h0 : ∫ s in (1 : ℝ)..u, unitBump s = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      unitBump_eq_zero_of_one_le_abs (le_abs.mpr (.inl (by linarith [hs.1])))
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (continuous_unitBump.intervalIntegrable (-1) 1)
    (continuous_unitBump.intervalIntegrable 1 u)
  rw [h0, add_zero] at hadd; rw [unitTransition, ← hadd]; exact div_self unitTransitionNorm_pos.ne'

private lemma unitTransition_nonneg (u : ℝ) : 0 ≤ unitTransition u := by
  rcases le_total u (-1) with hu | hu
  · rw [unitTransition_of_le_neg_one hu]
  · exact div_nonneg (intervalIntegral.integral_nonneg hu fun s _ ↦ unitBump_nonneg s)
      unitTransitionNorm_pos.le

private lemma unitTransition_le_one (u : ℝ) : unitTransition u ≤ 1 := by
  rcases le_total 1 u with hu | hu
  · rw [unitTransition_of_one_le hu]
  · rcases le_total u (-1) with hu1 | hu1
    · rw [unitTransition_of_le_neg_one hu1]; exact zero_le_one
    · exact (div_le_one unitTransitionNorm_pos).mpr
        (intervalIntegral.integral_mono_interval le_rfl hu1 hu
          (MeasureTheory.ae_of_all _ fun s ↦ unitBump_nonneg s)
          (continuous_unitBump.intervalIntegrable (-1) 1))

private noncomputable def staircase (h : ℤ → ℝ) (t : ℝ) : ℝ :=
  h (⌊t⌋ - 1) + ∑ k ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), (h (k + 1) - h k) * unitTransition (t - k)

private lemma staircase_eqOn_Ioo (h : ℤ → ℝ) (m : ℤ) :
    EqOn (staircase h)
      (fun t ↦ h (m - 1) + ∑ k ∈ Finset.Icc (m - 1) (m + 1),
        (h (k + 1) - h k) * unitTransition (t - k))
      (Ioo ((m : ℝ) - 1) ((m : ℝ) + 1)) := fun t ht ↦ by
  rcases floor_eq_or_eq_sub_one ht with hfl | hfl
  · simp [staircase, hfl]
  · have htm : t < m := by
      have := Int.lt_floor_add_one t; rw [hfl] at this; push_cast at this; linarith
    have hleft :=
      unitTransition_of_one_le (by push_cast; linarith [ht.1] : 1 ≤ t - ((m - 2 : ℤ) : ℝ))
    have hright :=
      unitTransition_of_le_neg_one (by push_cast; linarith : t - ((m + 1 : ℤ) : ℝ) ≤ -1)
    have hIcc1 : Finset.Icc (m - 2) m = insert (m - 2) (insert (m - 1) {m}) := by
      simpa only [show (m - 1 - 1 : ℤ) = m - 2 by omega, show (m - 1 + 1 : ℤ) = m by omega] using
        icc_int_eq_triple (m - 1)
    simp only [staircase, hfl]
    rw [show Finset.Icc (m - 1 - 1) (m - 1 + 1) = Finset.Icc (m - 2) m by
        rw [show (m - 1 - 1 : ℤ) = m - 2 by omega, show (m - 1 + 1 : ℤ) = m by omega],
      hIcc1, icc_int_eq_triple m,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
      show (m - 1 - 1 : ℤ) = m - 2 by omega, show (m - 2 + 1 : ℤ) = m - 1 by omega,
      show (m - 1 + 1 : ℤ) = m by omega, hleft, hright]
    ring

private lemma contDiff_staircase (h : ℤ → ℝ) : ContDiff ℝ ∞ (staircase h) := by
  rw [contDiff_iff_contDiffAt]
  intro t; let m : ℤ := ⌊t⌋
  have hs_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ h (m - 1) +
      ∑ k ∈ Finset.Icc (m - 1) (m + 1), (h (k + 1) - h k) * unitTransition (y - k)) :=
    contDiff_const.add (ContDiff.sum fun k _ ↦
      contDiff_const.mul (contDiff_unitTransition.comp (contDiff_id.sub contDiff_const)))
  exact hs_cd.contDiffAt.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith [Int.floor_le t], Int.lt_floor_add_one t⟩)
      (staircase_eqOn_Ioo h m))

private lemma deriv_staircase_pos (h : ℤ → ℝ) (hmono : ∀ k : ℤ, h k < h (k + 1)) (t : ℝ) :
    0 < deriv (staircase h) t := by
  let m : ℤ := ⌊t⌋
  have ht_mem : t ∈ Ioo ((m : ℝ) - 1) ((m : ℝ) + 1) :=
    ⟨by linarith [Int.floor_le t], Int.lt_floor_add_one t⟩
  have hev : staircase h =ᶠ[𝓝 t]
      fun y ↦ h (m - 1) + ∑ k ∈ Finset.Icc (m - 1) (m + 1),
        (h (k + 1) - h k) * unitTransition (y - k) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) (staircase_eqOn_Ioo h m)
  rw [hev.deriv_eq]
  have hd : ∀ k ∈ Finset.Icc (m - 1) (m + 1),
      HasDerivAt (fun y : ℝ ↦ (h (k + 1) - h k) * unitTransition (y - k))
        ((h (k + 1) - h k) * deriv unitTransition (t - k)) t := fun k _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (k : ℝ)
    have h2 : HasDerivAt unitTransition (deriv unitTransition (t - k)) (t - k) :=
      contDiff_unitTransition.differentiable (by simp) (t - k) |>.hasDerivAt
    simpa only [Function.comp_def, mul_one] using (h2.comp t h1).const_mul (h (k + 1) - h k)
  rw [((HasDerivAt.fun_sum hd).const_add (h (m - 1))).deriv]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (sub_pos.mpr (hmono k)).le
    (deriv_unitTransition_nonneg _)) ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  exact mul_pos (sub_pos.mpr (hmono m))
    (deriv_unitTransition_pos ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩)

private lemma staircase_bounds (h : ℤ → ℝ) (hmono : ∀ k : ℤ, h k < h (k + 1)) (t : ℝ) :
    h ⌊t⌋ ≤ staircase h t ∧ staircase h t ≤ h (⌊t⌋ + 2) := by
  set m : ℤ := ⌊t⌋
  have h1 :=
    unitTransition_of_one_le (by push_cast; linarith [Int.floor_le t] : 1 ≤ t - ((m - 1 : ℤ) : ℝ))
  have h_le1 := unitTransition_le_one (t - (m : ℝ))
  have h_le2 := unitTransition_le_one (t - ((m + 1 : ℤ) : ℝ))
  have h_nn1 := unitTransition_nonneg (t - (m : ℝ))
  have h_nn2 := unitTransition_nonneg (t - ((m + 1 : ℤ) : ℝ))
  have hd1 : 0 ≤ h (m + 1) - h m := (sub_pos.mpr (hmono m)).le
  have hd2 : 0 ≤ h (m + 2) - h (m + 1) := by
    have := (sub_pos.mpr (hmono (m + 1))).le; rwa [show m + 1 + 1 = m + 2 by omega] at this
  have hexpand : staircase h t = h m + (h (m + 1) - h m) * unitTransition (t - (m : ℝ)) +
      (h (m + 2) - h (m + 1)) * unitTransition (t - ((m + 1 : ℤ) : ℝ)) := by
    change h (m - 1) + ∑ k ∈ Finset.Icc (m - 1) (m + 1),
      (h (k + 1) - h k) * unitTransition (t - k) = _
    rw [icc_int_eq_triple m, Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_singleton, show (m - 1 + 1 : ℤ) = m by omega,
      show (m + 1 + 1 : ℤ) = m + 2 by omega, h1, mul_one]
    ring
  rw [hexpand]; exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def forwardGrid (M : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => forwardGrid M n + 1 / (M ⌊forwardGrid M n⌋₊ : ℝ)

private lemma one_le_forwardGrid (M : ℕ → ℕ) (n : ℕ) : 1 ≤ forwardGrid M n := by
  induction n with
  | zero => simp [forwardGrid]
  | succ n ih =>
    simp only [forwardGrid]
    have hpos : (0 : ℝ) ≤ 1 / (M ⌊forwardGrid M n⌋₊ : ℝ) := by positivity
    linarith

private lemma forwardGrid_strictMono {M : ℕ → ℕ} (hM : ∀ n, 1 ≤ M n) :
    StrictMono (forwardGrid M) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [forwardGrid]
    have hpos : (0 : ℝ) < 1 / (M ⌊forwardGrid M n⌋₊ : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (by have := hM ⌊forwardGrid M n⌋₊; omega))
    linarith

private lemma exists_forwardGrid_eq_nat {M : ℕ → ℕ} (hM : ∀ n, 1 ≤ M n)
    (N : ℕ) (hN : 1 ≤ N) : ∃ n : ℕ, forwardGrid M n = N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hN with h1 | _
    · obtain rfl : N = 0 := by omega
      exact ⟨0, by simp [forwardGrid]⟩
    · obtain ⟨n, hn⟩ := ih (by omega)
      have hstep : ∀ j ≤ M N, forwardGrid M (n + j) = (N : ℝ) + (j : ℝ) / (M N : ℝ) := by
        intro j hj
        induction j with
        | zero => simp [hn]
        | succ j ihj =>
          have hcur := ihj (by omega)
          have hMN_pos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by have := hM N; omega)
          have hlt_N1 : (N : ℝ) + (j : ℝ) / (M N : ℝ) < (N : ℝ) + 1 := by
            rw [add_lt_add_iff_left, div_lt_one hMN_pos]; exact Nat.cast_lt.mpr (by omega)
          have hfl : ⌊(N : ℝ) + (j : ℝ) / (M N : ℝ)⌋₊ = N := by
            rw [Nat.floor_eq_iff (by positivity)]
            exact ⟨le_add_of_nonneg_right (by positivity), by simpa using hlt_N1⟩
          rw [show n + (j + 1) = (n + j) + 1 by omega, forwardGrid, hcur, hfl]; push_cast; ring
      refine ⟨n + M N, ?_⟩
      rw [hstep (M N) le_rfl, div_self (Nat.cast_ne_zero.mpr (by have := hM N; omega))]
      push_cast; ring

private lemma forwardGrid_three_le {M : ℕ → ℕ} (hM4 : ∀ n, 4 ≤ M n)
    {δ₀ : ℝ} (hδ₀ : 4 / (M 1 : ℝ) < δ₀) : forwardGrid M 3 ≤ 1 + δ₀ := by
  let q : ℝ := 1 / (M 1 : ℝ)
  have hM1_ge : (4 : ℝ) ≤ M 1 := by exact_mod_cast hM4 1
  have hq_pos : 0 < q := one_div_pos.mpr (by positivity)
  have hq_le : q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM1_ge
  have hfl0 : ⌊(1 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff zero_le_one]; norm_num
  have h1 : forwardGrid M 1 = 1 + q := by simp [forwardGrid, hfl0, q]
  have hfl1 : ⌊1 + q⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
  have h2 : forwardGrid M 2 = 1 + 2 * q := by
    rw [forwardGrid, h1, hfl1]; change 1 + q + q = 1 + 2 * q; ring
  have hfl2 : ⌊1 + 2 * q⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
  have h3 : forwardGrid M 3 = 1 + 3 * q := by
    rw [forwardGrid, h2, hfl2]; change 1 + 2 * q + q = 1 + 3 * q; ring
  have h4q : 4 * q = 4 / (M 1 : ℝ) := by dsimp [q]; ring
  linarith

private lemma forwardGrid_four_step_Icc {M : ℕ → ℕ} (hM4 : ∀ n, 4 ≤ M n)
    {δ : ℕ → ℝ} (hM1 : ∀ m, 4 / (M (m + 1) : ℝ) < δ m)
    (hM2 : ∀ m, 4 / (M (m + 2) : ℝ) < δ m) (k : ℕ) :
    ∃ m : ℕ, forwardGrid M k ∈ Icc ((m : ℝ) + 1) ((m : ℝ) + 3) ∧
      forwardGrid M (k + 4) ∈ Icc ((m : ℝ) + 1) ((m : ℝ) + 3) ∧
      forwardGrid M (k + 4) - forwardGrid M k < δ m := by
  let N : ℕ := ⌊forwardGrid M k⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using one_le_forwardGrid M k)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hge : (N : ℝ) ≤ forwardGrid M k := Nat.floor_le (zero_le_one.trans (one_le_forwardGrid M k))
  have hlt : forwardGrid M k < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hm] at hge hlt
  have hM1' : ∀ n, 1 ≤ M n := fun n ↦ Nat.le_trans (by decide) (hM4 n)
  have hstep_le : ∀ n : ℕ, forwardGrid M (n + 1) - forwardGrid M n ≤ 1 / 4 := fun n ↦ by
    simp only [forwardGrid, add_sub_cancel_left]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM4 _)
  have hmono : Monotone (forwardGrid M) := (forwardGrid_strictMono hM1').monotone
  have h4_lt : forwardGrid M (k + 4) < (m : ℝ) + 3 := by
    have hm_eq : ((m + 1 : ℕ) : ℝ) + 1 + 1 = (m : ℝ) + 3 := by push_cast; ring
    linarith [hstep_le k, hstep_le (k + 1), hstep_le (k + 2), hstep_le (k + 3)]
  have hstep_δ : ∀ j < 4, forwardGrid M (k + j + 1) - forwardGrid M (k + j) < δ m / 4 := by
    intro j hj
    have hlow : ((m + 1 : ℕ) : ℝ) ≤ forwardGrid M (k + j) :=
      hge.trans (hmono (Nat.le_add_right k j))
    have hhigh : forwardGrid M (k + j) < ((m + 1 + 2 : ℕ) : ℝ) := by
      have hm3 : (m : ℝ) + 3 = ((m + 1 + 2 : ℕ) : ℝ) := by push_cast; ring
      exact (hmono (by omega : k + j ≤ k + 4)).trans_lt (hm3 ▸ h4_lt)
    have hfl_ge : m + 1 ≤ ⌊forwardGrid M (k + j)⌋₊ := Nat.le_floor (by exact_mod_cast hlow)
    have hfl_lt : ⌊forwardGrid M (k + j)⌋₊ < m + 1 + 2 :=
      Nat.floor_lt' (by omega) |>.mpr (by exact_mod_cast hhigh)
    simp only [forwardGrid, add_sub_cancel_left]
    rcases (by omega : ⌊forwardGrid M (k + j)⌋₊ = m + 1 ∨ ⌊forwardGrid M (k + j)⌋₊ = m + 2)
      with hN' | hN1'
    · rw [hN']
      have hMpos : (0 : ℝ) < M (m + 1) := Nat.cast_pos.mpr (hM1' (m + 1))
      have h1 : (4 : ℝ) < δ m * M (m + 1) := (div_lt_iff₀ hMpos).mp (hM1 m)
      rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 4)]; linarith
    · rw [hN1']
      have hMpos : (0 : ℝ) < M (m + 2) := Nat.cast_pos.mpr (hM1' (m + 2))
      have h2 : (4 : ℝ) < δ m * M (m + 2) := (div_lt_iff₀ hMpos).mp (hM2 m)
      rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hsum : forwardGrid M (k + 4) - forwardGrid M k =
      (forwardGrid M (k + 1) - forwardGrid M k) +
      (forwardGrid M (k + 2) - forwardGrid M (k + 1)) +
      (forwardGrid M (k + 3) - forwardGrid M (k + 2)) +
      (forwardGrid M (k + 4) - forwardGrid M (k + 3)) := by ring
  have h0 : forwardGrid M (k + 1) - forwardGrid M k < δ m / 4 := by
    simpa only [add_zero] using hstep_δ 0 (by omega)
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hm1] at hge hlt
  refine ⟨m, ⟨hge, by linarith⟩, ⟨hge.trans (hmono (Nat.le_add_right k 4)), h4_lt.le⟩, ?_⟩
  linarith [h0, hstep_δ 1 (by omega), hstep_δ 2 (by omega), hstep_δ 3 (by omega)]

private lemma exists_compact_gap_uc {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hlt : ∀ r > 0, α r < β r) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), (∀ x ∈ Icc u v, ε ≤ β x - α x) ∧
      (∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |x - y| < δ → |α x - α y| < ε) := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, left_mem_Icc.mpr huv⟩
    ((hβ.sub hα).continuousOn (s := Icc u v))
  have hε : 0 < β x₀ - α x₀ := sub_pos.mpr (hlt x₀ (hu.trans_le hx₀.1))
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hα.continuousOn (s := Icc u v)))
    (β x₀ - α x₀) hε
  exact ⟨β x₀ - α x₀, hε, δ, hδ, fun x hx ↦ hmin hx,
    fun x hx y hy hxy ↦ by simpa only [Real.dist_eq] using hdist x hx y hy hxy⟩

private lemma exists_grid_rates (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) :
    ∃ M : ℕ → ℕ, (∀ n, 4 ≤ M n) ∧ (∀ m, 4 / (M (m + 1) : ℝ) < δ m) ∧
      (∀ m, 4 / (M (m + 2) : ℝ) < δ m) ∧ 4 / (M 1 : ℝ) < δ₀ := by
  have h_ex : ∀ n : ℕ, ∃ M : ℕ, 4 ≤ M ∧ (∀ m, n = m + 1 → 4 / (M : ℝ) < δ m) ∧
      (∀ m, n = m + 2 → 4 / (M : ℝ) < δ m) ∧ 4 / (M : ℝ) < δ₀ := fun n ↦ by
    let target : ℝ := min δ₀ (min (δ (n - 1)) (δ (n - 2)))
    have htarg : 0 < target := lt_min hδ₀ (lt_min (hδ (n - 1)) (hδ (n - 2)))
    obtain ⟨M, hM⟩ := exists_nat_gt (max 4 (4 / target))
    have hM4 : 4 ≤ M := Nat.le_of_lt (by exact_mod_cast (le_max_left 4 (4 / target)).trans_lt hM)
    have hM_targ : 4 / (M : ℝ) < target := by
      rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ htarg]
      exact (le_max_right 4 (4 / target)).trans_lt hM
    exact ⟨M, hM4,
      fun m hm ↦ by subst hm; exact hM_targ.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      fun m hm ↦ by subst hm; exact hM_targ.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      hM_targ.trans_le (min_le_left _ _)⟩
  choose M hM4 hM1 hM2 hM0 using h_ex
  exact ⟨M, hM4, fun m ↦ hM1 (m + 1) m rfl, fun m ↦ hM2 (m + 2) m rfl, hM0 1⟩

private lemma exists_smallGain_sequences {α β : ℝ → ℝ}
    (hα_cont : Continuous α) (hβ_cont : Continuous β) (hlt : ∀ r > 0, α r < β r) :
    ∃ a : ℤ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, a k < a (k + 1)) ∧
      Tendsto (fun n : ℕ ↦ a (n : ℤ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ a (-(n : ℤ))) atTop (𝓝 0) ∧
      (∀ k : ℤ, α (a (k + 4)) < β (a k)) := by
  have hpos_spec : ∀ m : ℕ, ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ x ∈ Icc ((m : ℝ) + 1) ((m : ℝ) + 3), ε ≤ β x - α x) ∧
      (∀ x ∈ Icc ((m : ℝ) + 1) ((m : ℝ) + 3), ∀ y ∈ Icc ((m : ℝ) + 1) ((m : ℝ) + 3),
        |x - y| < δ → |α x - α y| < ε) :=
    fun m ↦ exists_compact_gap_uc hα_cont hβ_cont hlt (by positivity) (by linarith)
  choose εp _ δp hδp_pos hεp_le hδp_lt using hpos_spec
  have hneg_spec : ∀ m : ℕ, ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ x ∈ Icc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 1)), ε ≤ β x - α x) ∧
      (∀ x ∈ Icc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 1)),
        ∀ y ∈ Icc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 1)), |x - y| < δ → |α x - α y| < ε) :=
    fun m ↦ exists_compact_gap_uc hα_cont hβ_cont hlt (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  choose εn _ δn hδn_pos hεn_le hδn_lt using hneg_spec
  have h1_gap : ∃ δ₀ > (0 : ℝ), δ₀ ≤ 1 / 2 ∧
      ∀ x ∈ Icc (1 - δ₀) (1 + δ₀), ∀ y ∈ Icc (1 - δ₀) (1 + δ₀), α y < β x := by
    let g := (β 1 - α 1) / 2
    have hg : 0 < g := half_pos (sub_pos.mpr (hlt 1 one_pos))
    obtain ⟨d₁, hd₁, hd₁_lt⟩ := Metric.continuousAt_iff.mp (hα_cont.continuousAt (x := 1)) g hg
    obtain ⟨d₂, hd₂, hd₂_lt⟩ := Metric.continuousAt_iff.mp (hβ_cont.continuousAt (x := 1)) g hg
    let δ₀ : ℝ := min (1 / 2) (min (d₁ / 2) (d₂ / 2))
    refine ⟨δ₀, lt_min (by norm_num) (lt_min (half_pos hd₁) (half_pos hd₂)), min_le_left _ _,
      fun x hx y hy ↦ ?_⟩
    have hx_d2 : dist x 1 < d₂ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ₀ ≤ d₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith [hx.1, hx.2]
    have hy_d1 : dist y 1 < d₁ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ₀ ≤ d₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> linarith [hy.1, hy.2]
    have hbx : β 1 - g < β x := by
      have := (abs_lt.mp (Real.dist_eq (β x) (β 1) ▸ hd₂_lt hx_d2)).1; linarith
    have hay : α y < α 1 + g := by
      have := (abs_lt.mp (Real.dist_eq (α y) (α 1) ▸ hd₁_lt hy_d1)).2; linarith
    have hg_eq : g = (β 1 - α 1) / 2 := rfl
    linarith
  obtain ⟨δ₀, hδ₀_pos, _, hδ₀_lt⟩ := h1_gap
  obtain ⟨Mp, hMp4, hMp1, hMp2, hMp0⟩ := exists_grid_rates δ₀ hδ₀_pos δp hδp_pos
  obtain ⟨Kp, hKp4, hKp1, hKp2, hKp0⟩ := exists_grid_rates δ₀ hδ₀_pos δn hδn_pos
  have hMp1' : ∀ m, 1 ≤ Mp m := fun m ↦ Nat.le_trans (by decide) (hMp4 m)
  have hKp1' : ∀ m, 1 ≤ Kp m := fun m ↦ Nat.le_trans (by decide) (hKp4 m)
  let a : ℤ → ℝ
    | Int.ofNat n => forwardGrid Mp n
    | Int.negSucc n => 1 / forwardGrid Kp (n + 1)
  have ha_pos : ∀ k : ℤ, 0 < a k := fun k ↦ by
    cases k with
    | ofNat n => exact zero_lt_one.trans_le (one_le_forwardGrid Mp n)
    | negSucc n => exact one_div_pos.mpr (zero_lt_one.trans_le (one_le_forwardGrid Kp (n + 1)))
  have ha_mono : ∀ k : ℤ, a k < a (k + 1) := fun k ↦ by
    cases k with
    | ofNat n => exact forwardGrid_strictMono hMp1' (Nat.lt_succ_self n)
    | negSucc n =>
      cases n with
      | zero =>
        have h1 : 1 < forwardGrid Kp 1 :=
          (forwardGrid_strictMono hKp1' zero_lt_one).trans_eq' (by simp [forwardGrid])
        change 1 / forwardGrid Kp 1 < forwardGrid Mp 0
        simpa [forwardGrid] using one_div_lt_one_div_of_lt zero_lt_one h1
      | succ n =>
        rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
        exact one_div_lt_one_div_of_lt (zero_lt_one.trans_le (one_le_forwardGrid Kp (n + 1)))
          (forwardGrid_strictMono hKp1' (Nat.lt_succ_self (n + 1)))
  have ha_top : Tendsto (fun n : ℕ ↦ a (n : ℤ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
    have hN1 : 1 ≤ N := Nat.one_le_cast.mp ((le_max_right B 1).trans hN)
    obtain ⟨n₀, hn₀⟩ := exists_forwardGrid_eq_nat hMp1' N hN1
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hle : forwardGrid Mp n₀ ≤ forwardGrid Mp n := (forwardGrid_strictMono hMp1').monotone hn
    exact ((le_max_left B 1).trans hN).trans (hn₀ ▸ hle)
  have ha_zero : Tendsto (fun n : ℕ ↦ a (-(n : ℤ))) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) 1)
    have hN1 : 1 ≤ N := Nat.one_le_cast.mp ((le_max_right (1 / ε) 1).trans_lt hN).le
    obtain ⟨n₀, hn₀⟩ := exists_forwardGrid_eq_nat hKp1' N hN1
    refine ⟨n₀, fun n hn ↦ ?_⟩
    cases n with
    | zero =>
      obtain rfl : n₀ = 0 := by omega
      have hN_eq : (N : ℝ) = 1 := by simpa [forwardGrid] using hn₀.symm
      have hlt1 : max (1 / ε) 1 < 1 := hN_eq ▸ hN
      have hε1 : 1 < ε := (div_lt_one hε).mp ((le_max_left (1 / ε) 1).trans_lt hlt1)
      simpa [a, forwardGrid, Real.dist_eq] using hε1
    | succ m =>
      have hle : forwardGrid Kp n₀ ≤ forwardGrid Kp (m + 1) :=
        (forwardGrid_strictMono hKp1').monotone hn
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have ha_eq : a (-((m + 1 : ℕ) : ℤ)) = 1 / forwardGrid Kp (m + 1) := by
        rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m by omega]
      rw [ha_eq, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr (hN_pos.trans_le (hn₀ ▸ hle)))]
      exact (one_div_le_one_div_of_le hN_pos (hn₀ ▸ hle)).trans_lt
        ((one_div_lt hN_pos hε).mpr ((le_max_left (1 / ε) 1).trans_lt hN))
  have ha_gap : ∀ k : ℤ, α (a (k + 4)) < β (a k) := fun k ↦ by
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      rw [show ((k : ℤ) + 4) = ((k + 4 : ℕ) : ℤ) by omega]
      obtain ⟨m, hk_mem, hk4_mem, hdiff⟩ := forwardGrid_four_step_Icc hMp4 hMp1 hMp2 k
      have hdiff_abs : |forwardGrid Mp (k + 4) - forwardGrid Mp k| < δp m := by
        rw [abs_of_pos (sub_pos.mpr (forwardGrid_strictMono hMp1'
          (Nat.lt_add_of_pos_right (by decide))))]
        exact hdiff
      change α (forwardGrid Mp (k + 4)) < β (forwardGrid Mp k)
      linarith [(abs_lt.mp (hδp_lt m _ hk4_mem _ hk_mem hdiff_abs)).2, hεp_le m _ hk_mem]
    · by_cases hk3 : -3 ≤ k
      · have hmono_a : Monotone a := strictMono_int_of_lt_succ ha_mono |>.monotone
        have hak_le1 : a k ≤ 1 :=
          (hmono_a (by omega : k ≤ (-1 : ℤ))).trans
            (div_le_self zero_le_one (one_le_forwardGrid Kp 1))
        have hak_ge : 1 - δ₀ ≤ a k := by
          have h1 : (1 / forwardGrid Kp 3 : ℝ) ≤ a k := hmono_a hk3
          have h2 : forwardGrid Kp 3 ≤ 1 + δ₀ := forwardGrid_three_le hKp4 hKp0
          have h3 : 1 - δ₀ ≤ 1 / forwardGrid Kp 3 := by
            rw [le_div_iff₀ (zero_lt_one.trans_le (one_le_forwardGrid Kp 3))]
            nlinarith [sq_pos_of_pos hδ₀_pos]
          exact h3.trans h1
        have hak4_ge : 1 - δ₀ ≤ a (k + 4) := by
          have h1 : forwardGrid Mp 1 ≤ a (k + 4) := hmono_a (by omega : (1 : ℤ) ≤ k + 4)
          exact (by linarith : 1 - δ₀ ≤ 1).trans ((one_le_forwardGrid Mp 1).trans h1)
        have hak4_le : a (k + 4) ≤ 1 + δ₀ := by
          have h1 : a (k + 4) ≤ forwardGrid Mp 3 := hmono_a (by omega : k + 4 ≤ (3 : ℤ))
          exact h1.trans (forwardGrid_three_le hMp4 hMp0)
        exact hδ₀_lt _ ⟨hak_ge, hak_le1.trans (by linarith)⟩ _ ⟨hak4_ge, hak4_le⟩
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = Int.negSucc (n + 3) := ⟨(-k - 4).toNat, by omega⟩
        have hak_eq : a (Int.negSucc (n + 3)) = 1 / forwardGrid Kp (n + 4) := rfl
        have hak4_eq : a (Int.negSucc (n + 3) + 4) = 1 / forwardGrid Kp n := by
          cases n with
          | zero => simp [a, forwardGrid]
          | succ m => rw [show Int.negSucc (m + 1 + 3) + 4 = Int.negSucc m by omega]
        rw [hak_eq, hak4_eq]
        obtain ⟨m, hn_mem_fg, hn4_mem_fg, hdiff⟩ := forwardGrid_four_step_Icc hKp4 hKp1 hKp2 n
        have hkn_pos : 0 < forwardGrid Kp n := zero_lt_one.trans_le (one_le_forwardGrid Kp n)
        have hlt_fg : forwardGrid Kp n < forwardGrid Kp (n + 4) :=
          forwardGrid_strictMono hKp1' (Nat.lt_add_of_pos_right (by decide))
        have hkn4_pos : 0 < forwardGrid Kp (n + 4) := hkn_pos.trans hlt_fg
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hn_mem : 1 / forwardGrid Kp n ∈ Icc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 1)) :=
          ⟨one_div_le_one_div_of_le hkn_pos hn_mem_fg.2,
            one_div_le_one_div_of_le hm1_pos hn_mem_fg.1⟩
        have hn4_mem :
            1 / forwardGrid Kp (n + 4) ∈ Icc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 1)) :=
          ⟨one_div_le_one_div_of_le hkn4_pos hn4_mem_fg.2,
            one_div_le_one_div_of_le hm1_pos hn4_mem_fg.1⟩
        have hdiff_abs : |1 / forwardGrid Kp n - 1 / forwardGrid Kp (n + 4)| < δn m := by
          rw [abs_of_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hkn_pos hlt_fg))]
          have hprod_ge : 1 ≤ forwardGrid Kp n * forwardGrid Kp (n + 4) := by
            nlinarith [one_le_forwardGrid Kp n, one_le_forwardGrid Kp (n + 4)]
          have heq_div : 1 / forwardGrid Kp n - 1 / forwardGrid Kp (n + 4) =
              (forwardGrid Kp (n + 4) - forwardGrid Kp n) /
                (forwardGrid Kp n * forwardGrid Kp (n + 4)) := by
            field_simp [hkn_pos.ne', hkn4_pos.ne']
          rw [heq_div]; exact (div_le_self (sub_pos.mpr hlt_fg).le hprod_ge).trans_lt hdiff
        linarith [(abs_lt.mp (hδn_lt m _ hn_mem _ hn4_mem hdiff_abs)).2, hεn_le m _ hn4_mem]
  exact ⟨a, ha_pos, ha_mono, ha_top, ha_zero, ha_gap⟩

private lemma exists_smooth_pos_between {α β : ℝ → ℝ}
    (hα_cont : Continuous α) (hβ_cont : Continuous β)
    (hα_mono : StrictMono α) (hβ_mono : StrictMono β) (hlt : ∀ r > 0, α r < β r) :
    ∃ phiPos : ℝ → ℝ, ContDiffOn ℝ 1 phiPos (Ioi 0) ∧ (∀ r > 0, 0 < deriv phiPos r) ∧
      (∀ r > 0, α r < phiPos r ∧ phiPos r < β r) := by
  obtain ⟨a, ha_pos, ha_mono, ha_top, ha_zero, ha_gap⟩ :=
    exists_smallGain_sequences hα_cont hβ_cont hlt
  let c : ℤ → ℝ := fun k ↦ (α (a (k + 2)) + β (a (k - 2))) / 2
  have hc_between : ∀ k : ℤ, α (a (k + 2)) < c k ∧ c k < β (a (k - 2)) := fun k ↦ by
    have hlt_k : α (a (k + 2)) < β (a (k - 2)) := by
      simpa only [show k - 2 + 4 = k + 2 by omega] using ha_gap (k - 2)
    constructor <;> dsimp [c] <;> linarith
  have hc_mono : ∀ k : ℤ, c k < c (k + 1) := fun k ↦ by
    have h1 : α (a (k + 2)) < α (a (k + 1 + 2)) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega]; exact hα_mono (ha_mono (k + 2))
    have h2 : β (a (k - 2)) < β (a (k + 1 - 2)) := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega]; exact hβ_mono (ha_mono (k - 2))
    dsimp [c]; linarith
  let F : ℝ → ℝ := staircase a
  let G : ℝ → ℝ := staircase c
  have hF_cd : ContDiff ℝ ∞ F := contDiff_staircase a
  have hG_cd : ContDiff ℝ ∞ G := contDiff_staircase c
  have hF_deriv : ∀ t : ℝ, 0 < deriv F t := deriv_staircase_pos a ha_mono
  have hG_deriv : ∀ t : ℝ, 0 < deriv G t := deriv_staircase_pos c hc_mono
  have hF_mono : StrictMono F := strictMonoOn_univ.mp
    (strictMonoOn_of_deriv_pos convex_univ hF_cd.continuous.continuousOn fun x _ ↦ hF_deriv x)
  have hF_pos : ∀ t : ℝ, 0 < F t :=
    fun t ↦ (ha_pos ⌊t⌋).trans_le (staircase_bounds a ha_mono t).1
  have hF_top : Tendsto F atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ha_top B
    refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
    have hfl : (N : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast ht)
    exact (hN N le_rfl).trans
      (((strictMono_int_of_lt_succ ha_mono).monotone hfl).trans (staircase_bounds a ha_mono t).1)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_zero ε hε
    refine eventually_atBot.mpr ⟨-((N + 2 : ℕ) : ℝ), fun t ht ↦ ?_⟩
    have hfl : ⌊t⌋ + 2 ≤ -(N : ℤ) := by
      have h2 : ⌊t⌋ ≤ -((N + 2 : ℕ) : ℤ) := by exact_mod_cast (Int.floor_le t).trans ht
      omega
    have hFt_le :=
      (staircase_bounds a ha_mono t).2.trans ((strictMono_int_of_lt_succ ha_mono).monotone hfl)
    have hN_lt : a (-(N : ℤ)) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (ha_pos _)] using hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hF_pos t)]; exact hFt_le.trans_lt hN_lt
  have hF_surj : ∀ r > 0, ∃ t : ℝ, F t = r := fun r hr ↦ by
    obtain ⟨t₁, ht₁⟩ := (Metric.tendsto_nhds.mp hF_bot r hr).exists
    obtain ⟨t₂, ht₂⟩ := tendsto_atTop_atTop.mp hF_top r
    have ht₁_le : F t₁ ≤ r :=
      (le_abs_self _).trans (by simpa only [Real.dist_eq, sub_zero] using ht₁.le)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (le_max_left t₁ t₂)
      hF_cd.continuous.continuousOn ⟨ht₁_le, ht₂ _ (le_max_right t₁ t₂)⟩
    exact ⟨t, ht⟩
  let Finv : ℝ → ℝ := Function.invFun F
  have hFinv_right : ∀ r > 0, F (Finv r) = r := fun r hr ↦ Function.invFun_eq (hF_surj r hr)
  have hFinv_left : ∀ t : ℝ, Finv (F t) = t := Function.leftInverse_invFun hF_mono.injective
  let phiPos : ℝ → ℝ := fun r ↦ G (Finv r)
  have hFinv_cd : ∀ r > 0, ContDiffAt ℝ 1 Finv r := fun r hr ↦ by
    let t : ℝ := Finv r
    have hFt : F t = r := hFinv_right r hr
    have hF_at : ContDiffAt ℝ 1 F t := hF_cd.contDiffAt.of_le (by decide)
    have hf' : HasFDerivAt F ((ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv F t) (hF_deriv t).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t :=
      (hF_cd.differentiable (by simp) t).hasDerivAt.hasFDerivAt_equiv (hF_deriv t).ne'
    rw [← hFt]
    exact (hF_at.to_localInverse hf' one_ne_zero).congr_of_eventuallyEq
      ((hF_at.hasStrictFDerivAt hf' one_ne_zero).localInverse_unique
        (Eventually.of_forall hFinv_left))
  have hphiPos_cd : ContDiffOn ℝ 1 phiPos (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun r hr ↦
      (hG_cd.contDiffAt.of_le (by decide)).comp r (hFinv_cd r hr)
  have hphiPos_deriv : ∀ r > 0, 0 < deriv phiPos r := fun r hr ↦ by
    let t : ℝ := Finv r
    have hFinv_hd : HasDerivAt Finv (deriv F t)⁻¹ r :=
      (hF_cd.differentiable (by simp) t).hasDerivAt.of_local_left_inverse
        (hFinv_cd r hr).continuousAt (hF_deriv t).ne'
        (eventually_of_mem (Ioi_mem_nhds hr) fun y hy ↦ hFinv_right y hy)
    have hG_hd : HasDerivAt G (deriv G t) t := (hG_cd.differentiable (by simp) t).hasDerivAt
    change 0 < deriv (G ∘ Finv) r
    rw [(hG_hd.comp r hFinv_hd).deriv]; exact mul_pos (hG_deriv t) (inv_pos.mpr (hF_deriv t))
  have hphiPos_bounds : ∀ r > 0, α r < phiPos r ∧ phiPos r < β r := fun r hr ↦ by
    let t : ℝ := Finv r; have hFt : F t = r := hFinv_right r hr; let m : ℤ := ⌊t⌋
    have hFb := staircase_bounds a ha_mono t; have hGb := staircase_bounds c hc_mono t
    have hcm2 : c (m + 2) < β (a m) := by
      simpa only [show m + 2 - 2 = m by omega] using (hc_between (m + 2)).2
    exact ⟨(hα_mono.monotone (hFt ▸ hFb.2)).trans_lt ((hc_between m).1.trans_le hGb.1),
      hGb.2.trans_lt (hcm2.trans_le (hβ_mono.monotone (hFt ▸ hFb.1)))⟩
  exact ⟨phiPos, hphiPos_cd, hphiPos_deriv, hphiPos_bounds⟩

private noncomputable def gluePosNeg (phiPos phiNeg : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then phiPos r else if r < 0 then -phiNeg (-r) else 0

private lemma gluePosNeg_pos {phiPos phiNeg : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    gluePosNeg phiPos phiNeg r = phiPos r := by
  dsimp [gluePosNeg]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

private lemma gluePosNeg_neg {phiPos phiNeg : ℝ → ℝ} {r : ℝ} (hr : r < 0) :
    gluePosNeg phiPos phiNeg r = -phiNeg (-r) := by
  dsimp [gluePosNeg]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hr h.not_gt]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

private lemma continuous_surjective_of_tendsto {γ : ℝ → ℝ}
    (hcont : Continuous γ) (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    Function.Surjective γ := fun y ↦ by
  obtain ⟨a, ha⟩ := (hbot.eventually_le_atBot y).exists
  obtain ⟨b, hby, hba⟩ := ((htop.eventually_ge_atTop y).and (eventually_ge_atTop a)).exists
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hba hcont.continuousOn ⟨ha, hby⟩
  exact ⟨x, hx⟩

private noncomputable def realOrderIso {γ : ℝ → ℝ}
    (hcont : Continuous γ) (hmono : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective γ hmono (continuous_surjective_of_tendsto hcont htop hbot)

private lemma continuous_realOrderIso_symm {γ : ℝ → ℝ}
    (hcont : Continuous γ) (hmono : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    Continuous (realOrderIso hcont hmono htop hbot).symm :=
  (realOrderIso hcont hmono htop hbot).toHomeomorph.continuous_symm

private lemma realOrderIso_symm_zero {γ : ℝ → ℝ}
    (hcont : Continuous γ) (hzero : γ 0 = 0) (hmono : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    (realOrderIso hcont hmono htop hbot).symm 0 = 0 := by
  let e := realOrderIso hcont hmono htop hbot
  have he0 : e 0 = 0 := hzero
  have h := e.symm_apply_apply 0
  rwa [he0] at h

private lemma tendsto_realOrderIso_symm_atTop {γ : ℝ → ℝ}
    (hcont : Continuous γ) (hmono : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    Tendsto (realOrderIso hcont hmono htop hbot).symm atTop atTop := by
  let e := realOrderIso hcont hmono htop hbot
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨e b, fun y hy ↦ ?_⟩
  simpa only [e.symm_apply_apply] using e.symm.monotone hy

private lemma tendsto_realOrderIso_symm_atBot {γ : ℝ → ℝ}
    (hcont : Continuous γ) (hmono : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    Tendsto (realOrderIso hcont hmono htop hbot).symm atBot atBot := by
  let e := realOrderIso hcont hmono htop hbot
  refine tendsto_atBot_atBot.mpr fun b ↦ ⟨e b, fun y hy ↦ ?_⟩
  simpa only [e.symm_apply_apply] using e.symm.monotone hy

private noncomputable def symmOdd (γ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then γ r else -γ (-r)

private lemma symmOdd_of_nonneg {γ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) : symmOdd γ r = γ r := by
  dsimp [symmOdd]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

private lemma symmOdd_of_neg {γ : ℝ → ℝ} {r : ℝ} (hr : r < 0) : symmOdd γ r = -γ (-r) := by
  dsimp [symmOdd]; exact ite_eq_right_iff.mpr fun h ↦ absurd hr h.not_gt

private lemma symmOdd_continuous {γ : ℝ → ℝ} (hγ : IsClassKInf γ) : Continuous (symmOdd γ) := by
  have hpos_cont : ContinuousOn (symmOdd γ) (Ici 0) :=
    hγ.isClassK.continuousOn.congr fun _ hr ↦ symmOdd_of_nonneg hr
  have hneg_cont : ContinuousOn (symmOdd γ) (Iic 0) := by
    refine ContinuousOn.congr ((hγ.isClassK.continuousOn.comp continuous_neg.continuousOn
      fun _ hr ↦ neg_nonneg.mpr (mem_Iic.mp hr)).neg) fun r hr ↦ ?_
    rcases eq_or_lt_of_le (mem_Iic.mp hr) with rfl | hlt
    · simp [symmOdd_of_nonneg le_rfl, hγ.isClassK.map_zero]
    · exact symmOdd_of_neg hlt
  rw [← continuousOn_univ, ← Ici_union_Iic]
  exact hpos_cont.union_of_isClosed hneg_cont isClosed_Ici isClosed_Iic

private lemma symmOdd_zero {γ : ℝ → ℝ} (hγ : IsClassKInf γ) : symmOdd γ 0 = 0 := by
  rw [symmOdd_of_nonneg le_rfl, hγ.isClassK.map_zero]

private lemma symmOdd_strictMono {γ : ℝ → ℝ} (hγ : IsClassKInf γ) : StrictMono (symmOdd γ) := by
  intro a b hab
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · rw [symmOdd_of_neg ha, symmOdd_of_neg hb, neg_lt_neg_iff]
    exact hγ.isClassK.strictMonoOn (neg_pos.mpr hb).le (neg_pos.mpr ha).le (neg_lt_neg hab)
  · rw [symmOdd_of_neg ha, symmOdd_of_nonneg hb]
    exact (neg_lt_zero.mpr (hγ.isClassK.pos (neg_pos.mpr ha))).trans_le (hγ.isClassK.nonneg hb)
  · linarith
  · rw [symmOdd_of_nonneg ha, symmOdd_of_nonneg hb]
    exact hγ.isClassK.strictMonoOn ha hb hab

private lemma symmOdd_tendsto_atTop {γ : ℝ → ℝ} (hγ : IsClassKInf γ) :
    Tendsto (symmOdd γ) atTop atTop :=
  hγ.tendsto_atTop.congr' <|
    eventually_ge_atTop (0 : ℝ) |>.mono fun _ hr ↦ (symmOdd_of_nonneg hr).symm

private lemma symmOdd_tendsto_atBot {γ : ℝ → ℝ} (hγ : IsClassKInf γ) :
    Tendsto (symmOdd γ) atBot atBot :=
  (tendsto_neg_atBot_iff.mpr (hγ.tendsto_atTop.comp tendsto_neg_atBot_atTop)).congr' <|
    eventually_lt_atBot (0 : ℝ) |>.mono fun _ hr ↦ (symmOdd_of_neg hr).symm

private lemma gluePosNeg_props {αPos βPos αNeg βNeg phiPos phiNeg : ℝ → ℝ}
    (hαPos_cont : Continuous αPos) (hαPos_zero : αPos 0 = 0) (hαPos_mono : StrictMono αPos)
    (hαPos_top : Tendsto αPos atTop atTop)
    (hβPos_cont : Continuous βPos) (hβPos_zero : βPos 0 = 0)
    (hαNeg_cont : Continuous αNeg) (hαNeg_zero : αNeg 0 = 0) (hαNeg_mono : StrictMono αNeg)
    (hαNeg_top : Tendsto αNeg atTop atTop)
    (hβNeg_cont : Continuous βNeg) (hβNeg_zero : βNeg 0 = 0)
    (hphiPos_cd : ContDiffOn ℝ 1 phiPos (Ioi 0)) (hphiNeg_cd : ContDiffOn ℝ 1 phiNeg (Ioi 0))
    (hphiPos_deriv : ∀ r > 0, 0 < deriv phiPos r) (hphiNeg_deriv : ∀ r > 0, 0 < deriv phiNeg r)
    (hphiPos_bounds : ∀ r > 0, αPos r < phiPos r ∧ phiPos r < βPos r)
    (hphiNeg_bounds : ∀ r > 0, αNeg r < phiNeg r ∧ phiNeg r < βNeg r) :
    (Continuous (gluePosNeg phiPos phiNeg) ∧ gluePosNeg phiPos phiNeg 0 = 0 ∧
      StrictMono (gluePosNeg phiPos phiNeg) ∧
      Tendsto (gluePosNeg phiPos phiNeg) atTop atTop ∧
      Tendsto (gluePosNeg phiPos phiNeg) atBot atBot) ∧
      ContDiffOn ℝ 1 (gluePosNeg phiPos phiNeg) {0}ᶜ ∧
      (∀ r ≠ 0, 0 < deriv (gluePosNeg phiPos phiNeg) r) := by
  let φ : ℝ → ℝ := gluePosNeg phiPos phiNeg
  have hφ_pos_eq : ∀ r > 0, φ =ᶠ[𝓝 r] phiPos := fun r hr ↦
    eventually_of_mem (Ioi_mem_nhds hr) fun y hy ↦ gluePosNeg_pos hy
  have hφ_neg_eq : ∀ r < 0, φ =ᶠ[𝓝 r] fun y ↦ -phiNeg (-y) := fun r hr ↦
    eventually_of_mem (Iio_mem_nhds hr) fun y hy ↦ gluePosNeg_neg hy
  have hφ_cd : ContDiffOn ℝ 1 φ {0}ᶜ := by
    rw [isOpen_compl_singleton.contDiffOn_iff]
    intro r hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact ((hphiNeg_cd.contDiffAt (Ioi_mem_nhds (neg_pos.mpr hlt))).comp r
        contDiff_neg.contDiffAt).neg.congr_of_eventuallyEq (hφ_neg_eq r hlt)
    · exact (hphiPos_cd.contDiffAt (Ioi_mem_nhds hgt)).congr_of_eventuallyEq (hφ_pos_eq r hgt)
  have hφ_deriv : ∀ r ≠ 0, 0 < deriv φ r := fun r hr ↦ by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [(hφ_neg_eq r hlt).deriv_eq]
      have hd : HasDerivAt phiNeg (deriv phiNeg (-r)) (-r) :=
        (hphiNeg_cd.contDiffAt (Ioi_mem_nhds (neg_pos.mpr hlt))).differentiableAt
          one_ne_zero |>.hasDerivAt
      have hd_comp : HasDerivAt (fun y : ℝ ↦ -phiNeg (-y)) (-(deriv phiNeg (-r) * -1)) r :=
        (hd.comp r (hasDerivAt_neg r)).neg
      rw [hd_comp.deriv, mul_neg_one, neg_neg]; exact hphiNeg_deriv (-r) (neg_pos.mpr hlt)
    · rw [(hφ_pos_eq r hgt).deriv_eq]; exact hphiPos_deriv r hgt
  have hφ₀ : φ 0 = 0 := by simp [φ, gluePosNeg]
  have hφ_mono : StrictMono φ := by
    have hpos_mono : StrictMonoOn φ (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (hφ_cd.continuousOn.mono fun r (hr : r ∈ Ioi 0) ↦ hr.ne')
        fun r hr ↦ hφ_deriv r (by rw [isOpen_Ioi.interior_eq] at hr; exact hr.ne')
    have hneg_mono : StrictMonoOn φ (Iio 0) :=
      strictMonoOn_of_deriv_pos (convex_Iio 0)
        (hφ_cd.continuousOn.mono fun r (hr : r ∈ Iio 0) ↦ hr.ne)
        fun r hr ↦ hφ_deriv r (by rw [isOpen_Iio.interior_eq] at hr; exact hr.ne)
    have hneg_lt0 : ∀ x < 0, φ x < 0 := fun x hx ↦ by
      rw [show φ x = -phiNeg (-x) from gluePosNeg_neg hx]
      have hα_pos : 0 < αNeg (-x) := hαNeg_zero ▸ hαNeg_mono (neg_pos.mpr hx)
      linarith [hα_pos.trans (hphiNeg_bounds (-x) (neg_pos.mpr hx)).1]
    have hpos_gt0 : ∀ y > 0, 0 < φ y := fun y hy ↦ by
      rw [show φ y = phiPos y from gluePosNeg_pos hy]
      have hα_pos : 0 < αPos y := hαPos_zero ▸ hαPos_mono hy
      exact hα_pos.trans (hphiPos_bounds y hy).1
    intro x y hxy
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact hneg_mono hx hy hxy
    · rw [hφ₀]; exact hneg_lt0 x hx
    · exact (hneg_lt0 x hx).trans (hpos_gt0 y hy)
    · exact absurd hxy (not_lt_of_gt hy)
    · exact absurd hxy (lt_irrefl 0)
    · rw [hφ₀]; exact hpos_gt0 y hy
    · exact absurd (hx.trans hxy) (not_lt_of_gt hy)
    · exact absurd hxy (not_lt_of_gt hx)
    · exact hpos_mono hx hy hxy
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · have hα_r : Tendsto αPos (𝓝[>] 0) (𝓝 0) := by
        simpa only [hαPos_zero] using
          (hαPos_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hβ_r : Tendsto βPos (𝓝[>] 0) (𝓝 0) := by
        simpa only [hβPos_zero] using
          (hβPos_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hright : Tendsto φ (𝓝[>] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hα_r hβ_r
          (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦ by
            dsimp [φ]; rw [gluePosNeg_pos hy]; exact (hphiPos_bounds y hy).1.le)
          (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦ by
            dsimp [φ]; rw [gluePosNeg_pos hy]; exact (hphiPos_bounds y hy).2.le)
      have hβ_l : Tendsto (fun y : ℝ ↦ -βNeg (-y)) (𝓝[<] 0) (𝓝 0) := by
        have hcont0 : ContinuousAt (fun y : ℝ ↦ -βNeg (-y)) 0 :=
          (hβNeg_cont.comp continuous_neg).neg.continuousAt
        have h0 : -βNeg (-0) = 0 := by simp [hβNeg_zero]
        dsimp only [ContinuousAt] at hcont0; rw [h0] at hcont0
        exact hcont0.mono_left nhdsWithin_le_nhds
      have hα_l : Tendsto (fun y : ℝ ↦ -αNeg (-y)) (𝓝[<] 0) (𝓝 0) := by
        have hcont0 : ContinuousAt (fun y : ℝ ↦ -αNeg (-y)) 0 :=
          (hαNeg_cont.comp continuous_neg).neg.continuousAt
        have h0 : -αNeg (-0) = 0 := by simp [hαNeg_zero]
        dsimp only [ContinuousAt] at hcont0; rw [h0] at hcont0
        exact hcont0.mono_left nhdsWithin_le_nhds
      have hleft : Tendsto φ (𝓝[<] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hβ_l hα_l
          (eventually_of_mem self_mem_nhdsWithin fun y (hy : y < 0) ↦ by
            dsimp [φ]; rw [gluePosNeg_neg hy]
            exact neg_le_neg (hphiNeg_bounds (-y) (neg_pos.mpr hy)).2.le)
          (eventually_of_mem self_mem_nhdsWithin fun y (hy : y < 0) ↦ by
            dsimp [φ]; rw [gluePosNeg_neg hy]
            exact neg_le_neg (hphiNeg_bounds (-y) (neg_pos.mpr hy)).1.le)
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hleft ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hright ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · rw [hφ₀]; exact h1 hx0 (hx.trans_le (min_le_left _ _))
      · simpa only [dist_self] using hε
      · rw [hφ₀]; exact h2 hx0 (hx.trans_le (min_le_right _ _))
    · exact (hφ_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hr)).continuousAt
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      dsimp [φ]; rw [gluePosNeg_pos hr]; exact (hphiPos_bounds r hr).1.le) hαPos_top
  have hφ_bot : Tendsto φ atBot atBot :=
    tendsto_atBot_mono' atBot (eventually_lt_atBot (0 : ℝ) |>.mono fun r hr ↦ by
      dsimp [φ]; rw [gluePosNeg_neg hr]
      exact neg_le_neg (hphiNeg_bounds (-r) (neg_pos.mpr hr)).1.le)
      (tendsto_neg_atBot_iff.mpr (hαNeg_top.comp tendsto_neg_atBot_atTop))
  exact ⟨⟨hφ_cont, hφ₀, hφ_mono, hφ_top, hφ_bot⟩, hφ_cd, hφ_deriv⟩

/-- **Smooth Small-Gain Separation Function**: given continuous, strictly increasing functions
`φ₁, φ₂ : ℝ → ℝ` with `φ₁ 0 = φ₂ 0 = 0`, diverging to `±∞` at `±∞`, and satisfying
`r < φ₁ (φ₂ r)` for `r < 0` and `φ₁ (φ₂ r) < r` for `r > 0`, there exists a continuous, strictly
increasing function `φ : ℝ → ℝ` with `φ 0 = 0`, `Tendsto φ atTop atTop`, `Tendsto φ atBot atBot`,
`ContDiffOn ℝ 1 φ {0}ᶜ`, and `0 < deriv φ r` for `r ≠ 0`, satisfying `r < φ₁ (φ r) ∧ φ r < φ₂ r`
for `r < 0` and `φ₂ r < φ r ∧ φ₁ (φ r) < r` for `r > 0`. -/
public theorem exists_c1_compl_zero_between_of_smallGain {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : Continuous φ₁) (hφ₁_zero : φ₁ 0 = 0) (hφ₁_mono : StrictMono φ₁)
    (hφ₁_top : Tendsto φ₁ atTop atTop) (hφ₁_bot : Tendsto φ₁ atBot atBot)
    (hφ₂_cont : Continuous φ₂) (hφ₂_zero : φ₂ 0 = 0) (hφ₂_mono : StrictMono φ₂)
    (hφ₂_top : Tendsto φ₂ atTop atTop) (hφ₂_bot : Tendsto φ₂ atBot atBot)
    (hneg : ∀ r < 0, r < φ₁ (φ₂ r)) (hpos : ∀ r > 0, φ₁ (φ₂ r) < r) :
    ∃ φ : ℝ → ℝ,
      Continuous φ ∧ φ 0 = 0 ∧ StrictMono φ ∧
      Tendsto φ atTop atTop ∧ Tendsto φ atBot atBot ∧
      ContDiffOn ℝ 1 φ {0}ᶜ ∧ (∀ r ≠ 0, 0 < deriv φ r) ∧
      (∀ r < 0, r < φ₁ (φ r) ∧ φ r < φ₂ r) ∧
      (∀ r > 0, φ₂ r < φ r ∧ φ₁ (φ r) < r) := by
  let e₁ := realOrderIso hφ₁_cont hφ₁_mono hφ₁_top hφ₁_bot
  let ψ₁ : ℝ → ℝ := e₁.symm
  have hψ₁_cont : Continuous ψ₁ := continuous_realOrderIso_symm hφ₁_cont hφ₁_mono hφ₁_top hφ₁_bot
  have hψ₁_zero : ψ₁ 0 = 0 := realOrderIso_symm_zero hφ₁_cont hφ₁_zero hφ₁_mono hφ₁_top hφ₁_bot
  have hψ₁_mono : StrictMono ψ₁ := e₁.symm.strictMono
  have he₁_symm : ∀ x, ψ₁ (φ₁ x) = x := fun x ↦ by
    dsimp [ψ₁, e₁, realOrderIso]
    exact (StrictMono.orderIsoOfSurjective φ₁ hφ₁_mono _).symm_apply_apply x
  have he₁_apply : ∀ y, φ₁ (ψ₁ y) = y := fun y ↦ by
    dsimp [ψ₁, e₁, realOrderIso]
    exact (StrictMono.orderIsoOfSurjective φ₁ hφ₁_mono _).apply_symm_apply y
  have hpos_lt : ∀ r > 0, φ₂ r < ψ₁ r := fun r hr ↦ by
    simpa only [he₁_symm] using hψ₁_mono (hpos r hr)
  have hneg_lt : ∀ r < 0, ψ₁ r < φ₂ r := fun r hr ↦ by
    simpa only [he₁_symm] using hψ₁_mono (hneg r hr)
  obtain ⟨phiPos, hphiPos_cd, hphiPos_deriv, hphiPos_bounds⟩ :=
    exists_smooth_pos_between hφ₂_cont hψ₁_cont hφ₂_mono hψ₁_mono hpos_lt
  let αNeg : ℝ → ℝ := fun r ↦ -φ₂ (-r)
  let βNeg : ℝ → ℝ := fun r ↦ -ψ₁ (-r)
  have hαNeg_cont : Continuous αNeg := (hφ₂_cont.comp continuous_neg).neg
  have hαNeg_zero : αNeg 0 = 0 := by simp [αNeg, hφ₂_zero]
  have hαNeg_mono : StrictMono αNeg := fun _ _ hab ↦ neg_lt_neg (hφ₂_mono (neg_lt_neg hab))
  have hαNeg_top : Tendsto αNeg atTop atTop :=
    tendsto_neg_atTop_iff.mpr (hφ₂_bot.comp tendsto_neg_atTop_atBot)
  have hβNeg_cont : Continuous βNeg := (hψ₁_cont.comp continuous_neg).neg
  have hβNeg_zero : βNeg 0 = 0 := by simp [βNeg, hψ₁_zero]
  have hβNeg_mono : StrictMono βNeg := fun _ _ hab ↦ neg_lt_neg (hψ₁_mono (neg_lt_neg hab))
  obtain ⟨phiNeg, hphiNeg_cd, hphiNeg_deriv, hphiNeg_bounds⟩ :=
    exists_smooth_pos_between hαNeg_cont hβNeg_cont hαNeg_mono hβNeg_mono
      fun r hr ↦ neg_lt_neg (hneg_lt (-r) (neg_lt_zero.mpr hr))
  obtain ⟨⟨hφ_cont, hφ_zero, hφ_mono, hφ_top, hφ_bot⟩, hφ_cd, hφ_deriv⟩ :=
    gluePosNeg_props hφ₂_cont hφ₂_zero hφ₂_mono hφ₂_top hψ₁_cont hψ₁_zero
      hαNeg_cont hαNeg_zero hαNeg_mono hαNeg_top hβNeg_cont hβNeg_zero
      hphiPos_cd hphiNeg_cd hphiPos_deriv hphiNeg_deriv hphiPos_bounds hphiNeg_bounds
  refine ⟨gluePosNeg phiPos phiNeg, hφ_cont, hφ_zero, hφ_mono, hφ_top, hφ_bot, hφ_cd, hφ_deriv,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hphiNeg_bounds (-r) (neg_pos.mpr hr)
    dsimp [αNeg, βNeg] at h1 h2
    simp only [neg_neg] at h1 h2
    rw [gluePosNeg_neg hr]
    refine ⟨?_, by linarith⟩
    have hψ_lt : ψ₁ r < -phiNeg (-r) := by linarith
    simpa only [he₁_apply] using hφ₁_mono hψ_lt
  · rw [gluePosNeg_pos hr]
    obtain ⟨h1, h2⟩ := hphiPos_bounds r hr
    refine ⟨h1, ?_⟩
    simpa only [he₁_apply] using hφ₁_mono h2

/-- **Odd Smooth Small-Gain Separation Function**: given `ODE.IsClassKInf` functions
`φ₁, φ₂ : ℝ → ℝ` satisfying `φ₁ (φ₂ r) < r` for all `r > 0`, there exists an odd continuous,
strictly increasing function `φ : ℝ → ℝ` (`∀ r, φ (-r) = -φ r`, `φ 0 = 0`, `Tendsto φ atTop atTop`,
`Tendsto φ atBot atBot`) with `ContDiffOn ℝ 1 φ {0}ᶜ` and `0 < deriv φ r` for `r ≠ 0`,
satisfying `φ₂ r < φ r ∧ φ₁ (φ r) < r` for all `r > 0`. -/
public theorem exists_odd_c1_compl_zero_between_of_smallGain {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsClassKInf φ₁) (hφ₂ : IsClassKInf φ₂) (hsg : ∀ r > 0, φ₁ (φ₂ r) < r) :
    ∃ φ : ℝ → ℝ, (∀ r, φ (-r) = -φ r) ∧
      Continuous φ ∧ φ 0 = 0 ∧ StrictMono φ ∧
      Tendsto φ atTop atTop ∧ Tendsto φ atBot atBot ∧
      ContDiffOn ℝ 1 φ {0}ᶜ ∧ (∀ r ≠ 0, 0 < deriv φ r) ∧
      (∀ r > 0, φ₂ r < φ r ∧ φ₁ (φ r) < r) := by
  let Φ₁ := symmOdd φ₁
  let Φ₂ := symmOdd φ₂
  have hΦ₁_cont := symmOdd_continuous hφ₁
  have hΦ₁_zero := symmOdd_zero hφ₁
  have hΦ₁_mono := symmOdd_strictMono hφ₁
  have hΦ₁_top := symmOdd_tendsto_atTop hφ₁
  have hΦ₁_bot := symmOdd_tendsto_atBot hφ₁
  have hΦ₂_cont := symmOdd_continuous hφ₂
  have hΦ₂_zero := symmOdd_zero hφ₂
  have hΦ₂_mono := symmOdd_strictMono hφ₂
  have hΦ₂_top := symmOdd_tendsto_atTop hφ₂
  have hΦ₂_bot := symmOdd_tendsto_atBot hφ₂
  let e₁ := realOrderIso hΦ₁_cont hΦ₁_mono hΦ₁_top hΦ₁_bot
  let ψ₁ : ℝ → ℝ := e₁.symm
  have hψ₁_cont : Continuous ψ₁ :=
    continuous_realOrderIso_symm hΦ₁_cont hΦ₁_mono hΦ₁_top hΦ₁_bot
  have hψ₁_zero : ψ₁ 0 = 0 :=
    realOrderIso_symm_zero hΦ₁_cont hΦ₁_zero hΦ₁_mono hΦ₁_top hΦ₁_bot
  have hψ₁_mono : StrictMono ψ₁ := e₁.symm.strictMono
  have he₁_symm : ∀ x, ψ₁ (Φ₁ x) = x := fun x ↦ by
    dsimp [ψ₁, e₁, realOrderIso]
    exact (StrictMono.orderIsoOfSurjective Φ₁ hΦ₁_mono _).symm_apply_apply x
  have he₁_apply : ∀ y, Φ₁ (ψ₁ y) = y := fun y ↦ by
    dsimp [ψ₁, e₁, realOrderIso]
    exact (StrictMono.orderIsoOfSurjective Φ₁ hΦ₁_mono _).apply_symm_apply y
  have hpos_lt : ∀ r > 0, Φ₂ r < ψ₁ r := fun r hr ↦ by
    have h1 : Φ₁ (Φ₂ r) < r := by
      simpa only [Φ₁, Φ₂, symmOdd_of_nonneg hr.le,
        symmOdd_of_nonneg (hφ₂.isClassK.pos hr).le] using hsg r hr
    simpa only [he₁_symm] using hψ₁_mono h1
  obtain ⟨phiPos, hphiPos_cd, hphiPos_deriv, hphiPos_bounds⟩ :=
    exists_smooth_pos_between hΦ₂_cont hψ₁_cont hΦ₂_mono hψ₁_mono hpos_lt
  obtain ⟨⟨hφ_cont, hφ_zero, hφ_mono, hφ_top, hφ_bot⟩, hφ_cd, hφ_deriv⟩ :=
    gluePosNeg_props hΦ₂_cont hΦ₂_zero hΦ₂_mono hΦ₂_top hψ₁_cont hψ₁_zero
      hΦ₂_cont hΦ₂_zero hΦ₂_mono hΦ₂_top hψ₁_cont hψ₁_zero
      hphiPos_cd hphiPos_cd hphiPos_deriv hphiPos_deriv hphiPos_bounds hphiPos_bounds
  let φ : ℝ → ℝ := gluePosNeg phiPos phiPos
  have hφ_odd : ∀ r : ℝ, φ (-r) = -φ r := fun r ↦ by
    dsimp [φ]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [gluePosNeg_pos (neg_pos.mpr hr), gluePosNeg_neg hr, neg_neg]
    · simp [gluePosNeg]
    · rw [gluePosNeg_neg (neg_lt_zero.mpr hr), gluePosNeg_pos hr, neg_neg]
  refine ⟨φ, hφ_odd, hφ_cont, hφ_zero, hφ_mono, hφ_top, hφ_bot, hφ_cd, hφ_deriv, fun r hr ↦ ?_⟩
  dsimp [φ]; rw [gluePosNeg_pos hr]
  obtain ⟨h1, h2⟩ := hphiPos_bounds r hr
  have h1' : φ₂ r < phiPos r := by simpa only [Φ₂, symmOdd_of_nonneg hr.le] using h1
  have hpos_phi : 0 < phiPos r := (hφ₂.isClassK.pos hr).trans h1'
  have h2' : Φ₁ (phiPos r) < r := (hΦ₁_mono h2).trans_eq (he₁_apply r)
  rw [show Φ₁ (phiPos r) = φ₁ (phiPos r) from symmOdd_of_nonneg hpos_phi.le] at h2'
  exact ⟨h1', h2'⟩

end SmallGainSeparation

/-! ## 3. Sharpness of the Strict Small-Gain Inequality -/

section Sharpness

/-- Sharpness of the strict small-gain condition: if `φ₁ : ℝ → ℝ` is monotone and
`r ≤ φ₁ (φ₂ r)` for some `r > 0`, then no function `φ : ℝ → ℝ` can satisfy
`φ₂ x < φ x ∧ φ₁ (φ x) < x` for all `x > 0`. -/
public theorem not_exists_smallGain_separation_of_le {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Monotone φ₁) {r : ℝ} (hr : 0 < r) (hle : r ≤ φ₁ (φ₂ r)) :
    ¬ ∃ φ : ℝ → ℝ, ∀ x > 0, φ₂ x < φ x ∧ φ₁ (φ x) < x := by
  rintro ⟨φ, hφ⟩
  obtain ⟨h1, h2⟩ := hφ r hr
  have h3 : φ₁ (φ₂ r) ≤ φ₁ (φ r) := hφ₁ h1.le
  linarith

end Sharpness

end PaperLib.ODE
