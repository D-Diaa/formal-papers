/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LeftRight

/-!
# Smooth Convex Confinement Wall Potential

Constructs the `C²` convex confinement wall `wallPhi` (`Φ`) on `(-1, 1)`, vanishing identically
on `[-1/2, 1/2]` and blowing up as `|u| → 1⁻`, together with its derivatives `wallPhiDeriv`
(`Φ'`), `wallPhiDeriv2` (`Φ''`), and its `C¹` zero-extended Boltzmann weight `wallExp`
(`u ↦ exp (-Φ u)` on `(-1, 1)`, `0` outside).

Main exports:
* `wallPhi`, `wallPhiDeriv`, `wallPhiDeriv2`, `wallExp`, `wallExpDeriv` (with `*_def` lemmas);
* `hasDerivAt_wallPhi`, `hasDerivAt_wallPhiDeriv`, `continuousOn_wallPhi`,
  `continuousOn_wallPhiDeriv`, `continuousOn_wallPhiDeriv2`, `convexOn_wallPhi`;
* `wallPhi_nonneg`, `wallPhiDeriv2_nonneg`, `abs_wallPhiDeriv_le_wallPhiDeriv2`;
* `tendsto_wallPhi_atTop_one`, `tendsto_wallPhi_atTop_neg_one`, `wallPhi_exp_bound`;
* `tendsto_exp_neg_wallPhi_one`, `tendsto_exp_neg_wallPhi_neg_one`,
  `tendsto_wallPhiDeriv_mul_exp_one`, `tendsto_wallPhiDeriv_mul_exp_neg_one`;
* `hasDerivAt_wallExp`, `continuous_wallExpDeriv`, `contDiff_one_wallExp`.
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace ProbabilityTheory

/-- Smooth convex confinement wall potential on `(-1, 1)`, vanishing on `[-1/2, 1/2]` and blowing
up as `|u| → 1⁻`, extended by `0` outside `(-1, 1)`. -/
def wallPhi (u : ℝ) : ℝ :=
  if |u| ≤ 1 / 2 then 0
  else if |u| < 1 then (|u| - 1 / 2) ^ 4 / (1 - |u|)
  else 0

/-- Definitional expansion of `ProbabilityTheory.wallPhi`. -/
theorem wallPhi_def (u : ℝ) :
    wallPhi u =
      if |u| ≤ 1 / 2 then 0
      else if |u| < 1 then (|u| - 1 / 2) ^ 4 / (1 - |u|)
      else 0 := (rfl)

/-- First derivative of `wallPhi` on `(-1, 1)`, extended by `0` outside `(-1, 1)`. -/
def wallPhiDeriv (u : ℝ) : ℝ :=
  if |u| ≤ 1 / 2 then 0
  else if |u| < 1 then
    (if 0 ≤ u then (1 : ℝ) else -1) *
      (4 * (|u| - 1 / 2) ^ 3 / (1 - |u|) + (|u| - 1 / 2) ^ 4 / (1 - |u|) ^ 2)
  else 0

/-- Definitional expansion of `ProbabilityTheory.wallPhiDeriv`. -/
theorem wallPhiDeriv_def (u : ℝ) :
    wallPhiDeriv u =
      if |u| ≤ 1 / 2 then 0
      else if |u| < 1 then
        (if 0 ≤ u then (1 : ℝ) else -1) *
          (4 * (|u| - 1 / 2) ^ 3 / (1 - |u|) + (|u| - 1 / 2) ^ 4 / (1 - |u|) ^ 2)
      else 0 := (rfl)

/-- Second derivative of `wallPhi` on `(-1, 1)`, extended by `0` outside `(-1, 1)`. -/
def wallPhiDeriv2 (u : ℝ) : ℝ :=
  if |u| ≤ 1 / 2 then 0
  else if |u| < 1 then
    12 * (|u| - 1 / 2) ^ 2 / (1 - |u|) +
      8 * (|u| - 1 / 2) ^ 3 / (1 - |u|) ^ 2 +
      2 * (|u| - 1 / 2) ^ 4 / (1 - |u|) ^ 3
  else 0

/-- Definitional expansion of `ProbabilityTheory.wallPhiDeriv2`. -/
theorem wallPhiDeriv2_def (u : ℝ) :
    wallPhiDeriv2 u =
      if |u| ≤ 1 / 2 then 0
      else if |u| < 1 then
        12 * (|u| - 1 / 2) ^ 2 / (1 - |u|) +
          8 * (|u| - 1 / 2) ^ 3 / (1 - |u|) ^ 2 +
          2 * (|u| - 1 / 2) ^ 4 / (1 - |u|) ^ 3
      else 0 := (rfl)

/-- Zero-extended exponential weight `u ↦ exp (-wallPhi u)` supported on `(-1, 1)`. -/
def wallExp (u : ℝ) : ℝ :=
  if |u| < 1 then Real.exp (-wallPhi u) else 0

/-- Definitional expansion of `ProbabilityTheory.wallExp`. -/
theorem wallExp_def (u : ℝ) :
    wallExp u = if |u| < 1 then Real.exp (-wallPhi u) else 0 := (rfl)

/-- Derivative of `wallExp` on `ℝ`, vanishing outside `(-1, 1)`. -/
def wallExpDeriv (u : ℝ) : ℝ :=
  if |u| < 1 then -wallPhiDeriv u * Real.exp (-wallPhi u) else 0

/-- Definitional expansion of `ProbabilityTheory.wallExpDeriv`. -/
theorem wallExpDeriv_def (u : ℝ) :
    wallExpDeriv u =
      if |u| < 1 then -wallPhiDeriv u * Real.exp (-wallPhi u) else 0 := (rfl)

/-- `wallPhi` vanishes on `[-1/2, 1/2]`. -/
theorem wallPhi_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) : wallPhi u = 0 := by
  simp only [wallPhi_def, hu, ↓reduceIte]

/-- `wallPhiDeriv` vanishes on `[-1/2, 1/2]`. -/
theorem wallPhiDeriv_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) : wallPhiDeriv u = 0 := by
  simp only [wallPhiDeriv_def, hu, ↓reduceIte]

/-- `wallPhiDeriv2` vanishes on `[-1/2, 1/2]`. -/
theorem wallPhiDeriv2_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) : wallPhiDeriv2 u = 0 := by
  simp only [wallPhiDeriv2_def, hu, ↓reduceIte]

/-- `wallPhi` is even. -/
@[simp] theorem wallPhi_neg (u : ℝ) : wallPhi (-u) = wallPhi u := by
  simp only [wallPhi_def, abs_neg]

/-- `wallPhiDeriv` is odd. -/
@[simp] theorem wallPhiDeriv_neg (u : ℝ) : wallPhiDeriv (-u) = -wallPhiDeriv u := by
  rw [wallPhiDeriv_def, wallPhiDeriv_def, abs_neg]
  by_cases h1 : |u| ≤ 1 / 2
  · simp only [h1, ↓reduceIte, neg_zero]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : |u| < 1
    · simp only [h2, ↓reduceIte]
      by_cases hpos : 0 ≤ u
      · have hne : u ≠ 0 := by intro h0; subst h0; exact h1 (by norm_num)
        have hn : ¬ (0 ≤ -u) := by
          have : 0 < u := lt_of_le_of_ne hpos hne.symm
          linarith
        simp only [hpos, hn, ↓reduceIte]; ring
      · have hn : 0 ≤ -u := by linarith
        simp only [hpos, hn, ↓reduceIte]; ring
    · simp only [h2, ↓reduceIte, neg_zero]

/-- `wallPhiDeriv2` is even. -/
@[simp] theorem wallPhiDeriv2_neg (u : ℝ) : wallPhiDeriv2 (-u) = wallPhiDeriv2 u := by
  simp only [wallPhiDeriv2_def, abs_neg]

@[simp] theorem wallPhi_zero : wallPhi 0 = 0 :=
  wallPhi_of_abs_le (by norm_num)

@[simp] theorem wallPhiDeriv_zero : wallPhiDeriv 0 = 0 :=
  wallPhiDeriv_of_abs_le (by norm_num)

@[simp] theorem wallPhiDeriv2_zero : wallPhiDeriv2 0 = 0 :=
  wallPhiDeriv2_of_abs_le (by norm_num)

/-- `wallExp` is even. -/
@[simp] theorem wallExp_neg (u : ℝ) : wallExp (-u) = wallExp u := by
  simp only [wallExp_def, abs_neg, wallPhi_neg]

/-- `wallExpDeriv` is odd. -/
@[simp] theorem wallExpDeriv_neg (u : ℝ) : wallExpDeriv (-u) = -wallExpDeriv u := by
  rw [wallExpDeriv_def, wallExpDeriv_def, abs_neg, wallPhiDeriv_neg, wallPhi_neg]
  by_cases h : |u| < 1
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte, neg_zero]

@[simp] theorem wallExp_zero : wallExp 0 = 1 := by
  simp only [wallExp_def, abs_zero, zero_lt_one, ↓reduceIte, wallPhi_zero, neg_zero,
    Real.exp_zero]

@[simp] theorem wallExpDeriv_zero : wallExpDeriv 0 = 0 := by
  simp only [wallExpDeriv_def, abs_zero, zero_lt_one, ↓reduceIte, wallPhiDeriv_zero, neg_zero,
    zero_mul]

/-- `wallPhi` is everywhere nonnegative. -/
theorem wallPhi_nonneg (u : ℝ) : 0 ≤ wallPhi u := by
  rw [wallPhi_def]
  by_cases h1 : |u| ≤ 1 / 2
  · simp only [h1, ↓reduceIte]; exact le_rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : |u| < 1
    · simp only [h2, ↓reduceIte]; exact div_nonneg (by positivity) (by linarith)
    · simp only [h2, ↓reduceIte]; exact le_rfl

/-- `wallPhiDeriv2` is everywhere nonnegative. -/
theorem wallPhiDeriv2_nonneg (u : ℝ) : 0 ≤ wallPhiDeriv2 u := by
  rw [wallPhiDeriv2_def]
  by_cases h1 : |u| ≤ 1 / 2
  · simp only [h1, ↓reduceIte]; exact le_rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : |u| < 1
    · simp only [h2, ↓reduceIte]
      have hs : 0 ≤ |u| - 1 / 2 := by linarith
      have hd : 0 < 1 - |u| := by linarith
      positivity
    · simp only [h2, ↓reduceIte]; exact le_rfl

/-- Pointwise dominance `|wallPhiDeriv u| ≤ wallPhiDeriv2 u` everywhere on `ℝ`. -/
theorem abs_wallPhiDeriv_le_wallPhiDeriv2 (u : ℝ) : |wallPhiDeriv u| ≤ wallPhiDeriv2 u := by
  rw [wallPhiDeriv_def, wallPhiDeriv2_def]
  by_cases h1 : |u| ≤ 1 / 2
  · simp only [h1, ↓reduceIte, abs_zero, le_rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : |u| < 1
    · simp only [h2, ↓reduceIte]
      set s := |u| - 1 / 2 with hs_eq
      set d := 1 - |u| with hd_eq
      have hs_pos : 0 < s := by linarith
      have hs_lt : s < 1 / 2 := by linarith
      have hd_pos : 0 < d := by linarith
      have hsgn : |if 0 ≤ u then (1 : ℝ) else -1| = 1 := by
        by_cases hp : 0 ≤ u <;> simp [hp]
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by positivity)]
      have h1' : 4 * s ^ 3 / d ≤ 12 * s ^ 2 / d :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg s]) hd_pos.le
      have h2' : s ^ 4 / d ^ 2 ≤ 8 * s ^ 3 / d ^ 2 :=
        div_le_div_of_nonneg_right
          (by rw [show s ^ 4 = s ^ 3 * s by ring]; nlinarith [pow_nonneg hs_pos.le 3])
          (sq_nonneg d)
      have h3' : 0 ≤ 2 * s ^ 4 / d ^ 3 := by positivity
      linarith
    · simp only [h2, ↓reduceIte, abs_zero, le_rfl]

/-- `wallExp` is everywhere nonnegative. -/
theorem wallExp_nonneg (u : ℝ) : 0 ≤ wallExp u := by
  rw [wallExp_def]; by_cases h : |u| < 1 <;> simp only [h, ↓reduceIte] <;> positivity

/-- `wallExp` is everywhere bounded above by `1`. -/
theorem wallExp_le_one (u : ℝ) : wallExp u ≤ 1 := by
  rw [wallExp_def]
  by_cases h : |u| < 1
  · simp only [h, ↓reduceIte]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (wallPhi_nonneg u))
  · simp only [h, ↓reduceIte]; exact zero_le_one

private lemma wallPhi_eq_right {r : ℝ} (h1 : 1 / 2 < r) (h2 : r < 1) :
    wallPhi r = (r - 1 / 2) ^ 4 / (1 - r) := by
  have habs : |r| = r := abs_of_nonneg (by linarith)
  simp only [wallPhi_def, habs, not_le.mpr h1, h2, ↓reduceIte]

private lemma wallPhiDeriv_eq_right {r : ℝ} (h1 : 1 / 2 < r) (h2 : r < 1) :
    wallPhiDeriv r = 4 * (r - 1 / 2) ^ 3 / (1 - r) + (r - 1 / 2) ^ 4 / (1 - r) ^ 2 := by
  have hr0 : 0 ≤ r := by linarith
  have habs : |r| = r := abs_of_nonneg hr0
  simp only [wallPhiDeriv_def, habs, not_le.mpr h1, h2, hr0, ↓reduceIte, one_mul]

private lemma wallPhiDeriv2_eq_right {r : ℝ} (h1 : 1 / 2 < r) (h2 : r < 1) :
    wallPhiDeriv2 r = 12 * (r - 1 / 2) ^ 2 / (1 - r) + 8 * (r - 1 / 2) ^ 3 / (1 - r) ^ 2 +
      2 * (r - 1 / 2) ^ 4 / (1 - r) ^ 3 := by
  have habs : |r| = r := abs_of_nonneg (by linarith)
  simp only [wallPhiDeriv2_def, habs, not_le.mpr h1, h2, ↓reduceIte]

private lemma hasDerivAt_sub_const_pow (c u : ℝ) (n : ℕ) :
    HasDerivAt (fun r : ℝ ↦ (r - c) ^ n) ((n : ℝ) * (u - c) ^ (n - 1)) u := by
  have hb : HasDerivAt (fun r : ℝ ↦ r - c) 1 u := (hasDerivAt_id u).sub_const c
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ n) ((n : ℝ) * (u - c) ^ (n - 1)) (u - c) :=
    hasDerivAt_pow n (u - c)
  have hc := hp.comp u hb
  rw [mul_one] at hc
  exact hc

private lemma hasDerivAt_wallPhi_right {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    HasDerivAt wallPhi (wallPhiDeriv u) u := by
  have hd : 1 - u ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 4) (4 * (u - 1 / 2) ^ 3) u := by
    have h := hasDerivAt_sub_const_pow (1 / 2 : ℝ) u 4
    norm_num at h
    exact h
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hq : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 4 / (1 - r)) (wallPhiDeriv u) u := by
    rw [wallPhiDeriv_eq_right hu1 hu2]
    convert h1.div h2 hd using 1
    field_simp [hd]; ring
  have hev : (fun r : ℝ ↦ (r - 1 / 2) ^ 4 / (1 - r)) =ᶠ[𝓝 u] wallPhi := by
    filter_upwards [Ioo_mem_nhds hu1 hu2] with r hr
    exact (wallPhi_eq_right hr.1 hr.2).symm
  exact hq.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_wallPhi_half : HasDerivAt wallPhi 0 (1 / 2 : ℝ) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun r : ℝ ↦ 4 * |r - 1 / 2| ^ 3) (𝓝 (1 / 2 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 4 * |r - 1 / 2| ^ 3) := by fun_prop
    simpa using hc.tendsto (1 / 2 : ℝ)
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ 4 * |r - 1 / 2| ^ 3) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4))] with r hr
  rw [Real.norm_eq_abs]
  have hhalf : wallPhi (1 / 2) = 0 := wallPhi_of_abs_le (by norm_num)
  by_cases hle : r ≤ 1 / 2
  · have h0 : wallPhi r = 0 := wallPhi_of_abs_le (abs_le.mpr ⟨by linarith [hr.1], hle⟩)
    simp only [slope_def_field, h0, hhalf, sub_self, zero_div, abs_zero]
    positivity
  · have hgt : 1 / 2 < r := not_le.mp hle
    have hne : r - 1 / 2 ≠ 0 := by linarith
    have hsl : slope wallPhi (1 / 2) r = (r - 1 / 2) ^ 3 / (1 - r) := by
      rw [slope_def_field, wallPhi_eq_right hgt (by linarith [hr.2]), hhalf, sub_zero]
      field_simp [hne, show (1 - r) ≠ 0 by linarith [hr.2]]
    rw [hsl, abs_of_nonneg (div_nonneg (by positivity) (by linarith [hr.2])),
      abs_of_nonneg (by linarith : 0 ≤ r - 1 / 2), div_le_iff₀ (by linarith [hr.2])]
    nlinarith [hr.2, pow_nonneg (by linarith : 0 ≤ r - 1 / 2) 3]

/-- `wallPhi` is differentiable on `(-1, 1)` with explicit derivative `wallPhiDeriv`. -/
theorem hasDerivAt_wallPhi {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt wallPhi (wallPhiDeriv u) u := by
  by_cases h1 : |u| < 1 / 2
  · rw [wallPhiDeriv_of_abs_le h1.le]
    have hmem : u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp h1
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
    exact wallPhi_of_abs_le (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
  · rcases lt_trichotomy u (1 / 2) with hlt | heq | hgt
    · rcases lt_trichotomy u (-(1 / 2 : ℝ)) with hlt2 | heq2 | hgt2
      · have hpos := hasDerivAt_wallPhi_right (u := -u) (by linarith) (by linarith [hu.1])
        have hcomp := hpos.comp u (hasDerivAt_neg u)
        have hcongr : wallPhi =ᶠ[𝓝 u] (wallPhi ∘ Neg.neg) :=
          Eventually.of_forall fun r ↦ (wallPhi_neg r).symm
        refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
        rw [wallPhiDeriv_neg]; ring
      · subst heq2
        have h0 : HasDerivAt wallPhi 0 (-(-(1 / 2 : ℝ))) := by
          rw [neg_neg]; exact hasDerivAt_wallPhi_half
        have hcomp := h0.comp (-(1 / 2 : ℝ)) (hasDerivAt_neg (-(1 / 2 : ℝ)))
        have hcongr : wallPhi =ᶠ[𝓝 (-(1 / 2 : ℝ))] (wallPhi ∘ Neg.neg) :=
          Eventually.of_forall fun r ↦ (wallPhi_neg r).symm
        rw [wallPhiDeriv_of_abs_le (by norm_num)]
        refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
        ring
      · exact absurd (abs_lt.mpr ⟨hgt2, hlt⟩) h1
    · subst heq
      rw [wallPhiDeriv_of_abs_le (by norm_num)]
      exact hasDerivAt_wallPhi_half
    · exact hasDerivAt_wallPhi_right hgt hu.2

private lemma hasDerivAt_wallPhiDeriv_right {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    HasDerivAt wallPhiDeriv (wallPhiDeriv2 u) u := by
  have hd : 1 - u ≠ 0 := by linarith
  have h_sub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have ht1 : HasDerivAt (fun r : ℝ ↦ 4 * (r - 1 / 2) ^ 3 / (1 - r))
      (12 * (u - 1 / 2) ^ 2 / (1 - u) + 4 * (u - 1 / 2) ^ 3 / (1 - u) ^ 2) u := by
    have h3 : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 3) (3 * (u - 1 / 2) ^ 2) u := by
      have h := hasDerivAt_sub_const_pow (1 / 2 : ℝ) u 3
      norm_num at h
      exact h
    have hn : HasDerivAt (fun r : ℝ ↦ 4 * (r - 1 / 2) ^ 3) (12 * (u - 1 / 2) ^ 2) u :=
      (h3.const_mul 4).congr_deriv (by ring)
    convert hn.div h_sub hd using 1; field_simp [hd]; ring
  have ht2 : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 4 / (1 - r) ^ 2)
      (4 * (u - 1 / 2) ^ 3 / (1 - u) ^ 2 + 2 * (u - 1 / 2) ^ 4 / (1 - u) ^ 3) u := by
    have hn : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 4) (4 * (u - 1 / 2) ^ 3) u := by
      have h := hasDerivAt_sub_const_pow (1 / 2 : ℝ) u 4
      norm_num at h
      exact h
    have hdn : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) (-2 * (1 - u)) u := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 - u)) (1 - u) := by
        simpa using hasDerivAt_pow 2 (1 - u)
      exact (hp.comp u h_sub).congr_deriv (by ring)
    convert hn.div hdn (pow_ne_zero 2 hd) using 1; field_simp [hd]; ring
  let g : ℝ → ℝ := fun r ↦ 4 * (r - 1 / 2) ^ 3 / (1 - r) + (r - 1 / 2) ^ 4 / (1 - r) ^ 2
  have hev : g =ᶠ[𝓝 u] wallPhiDeriv := by
    filter_upwards [Ioo_mem_nhds hu1 hu2] with r hr
    exact (wallPhiDeriv_eq_right hr.1 hr.2).symm
  rw [wallPhiDeriv2_eq_right hu1 hu2]
  exact ((ht1.add ht2).congr_deriv (by ring)).congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_wallPhiDeriv_half : HasDerivAt wallPhiDeriv 0 (1 / 2 : ℝ) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun r : ℝ ↦ 32 * |r - 1 / 2| ^ 2) (𝓝 (1 / 2 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 32 * |r - 1 / 2| ^ 2) := by fun_prop
    simpa using hc.tendsto (1 / 2 : ℝ)
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ 32 * |r - 1 / 2| ^ 2) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4))] with r hr
  rw [Real.norm_eq_abs]
  have hhalf : wallPhiDeriv (1 / 2) = 0 := wallPhiDeriv_of_abs_le (by norm_num)
  by_cases hle : r ≤ 1 / 2
  · have h0 : wallPhiDeriv r = 0 :=
      wallPhiDeriv_of_abs_le (abs_le.mpr ⟨by linarith [hr.1], hle⟩)
    simp only [slope_def_field, h0, hhalf, sub_self, zero_div, abs_zero]
    positivity
  · have hgt : 1 / 2 < r := not_le.mp hle
    set s := r - 1 / 2 with hs_eq
    set d := 1 - r with hd_eq
    have hne : s ≠ 0 := by linarith
    have hs0 : 0 ≤ s := by linarith
    have hs_le : s ≤ 1 / 4 := by linarith [hr.2]
    have hd_ge : 1 / 4 ≤ d := by linarith [hr.2]
    have hd0 : 0 < d := by linarith [hr.2]
    have hsl : slope wallPhiDeriv (1 / 2) r = 4 * s ^ 2 / d + s ^ 3 / d ^ 2 := by
      rw [slope_def_field, wallPhiDeriv_eq_right hgt (by linarith [hr.2]), hhalf, sub_zero]
      rw [← hs_eq, ← hd_eq]
      field_simp [hne, hd0.ne']
    rw [hsl, abs_of_nonneg (by positivity), abs_of_nonneg hs0]
    have h1 : 4 * s ^ 2 / d ≤ 16 * s ^ 2 := by
      rw [div_le_iff₀ hd0]; nlinarith [sq_nonneg s]
    have h2 : s ^ 3 / d ^ 2 ≤ 16 * s ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hd0)]
      have hd2 : (1 / 16 : ℝ) ≤ d ^ 2 := by nlinarith
      have hcb : s ^ 3 ≤ s ^ 2 := by
        rw [show s ^ 3 = s ^ 2 * s by ring]; nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg s]
    linarith

/-- `wallPhiDeriv` is differentiable on `(-1, 1)` with explicit derivative `wallPhiDeriv2`. -/
theorem hasDerivAt_wallPhiDeriv {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt wallPhiDeriv (wallPhiDeriv2 u) u := by
  by_cases h1 : |u| < 1 / 2
  · rw [wallPhiDeriv2_of_abs_le h1.le]
    have hmem : u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp h1
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
    exact wallPhiDeriv_of_abs_le (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
  · rcases lt_trichotomy u (1 / 2) with hlt | heq | hgt
    · rcases lt_trichotomy u (-(1 / 2 : ℝ)) with hlt2 | heq2 | hgt2
      · have hpos := hasDerivAt_wallPhiDeriv_right (u := -u) (by linarith) (by linarith [hu.1])
        have hcomp := (hpos.comp u (hasDerivAt_neg u)).neg
        have hcongr : wallPhiDeriv =ᶠ[𝓝 u] (-(wallPhiDeriv ∘ Neg.neg)) :=
          Eventually.of_forall fun r ↦ by simp
        refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
        rw [wallPhiDeriv2_neg]; ring
      · subst heq2
        have h0 : HasDerivAt wallPhiDeriv 0 (-(-(1 / 2 : ℝ))) := by
          rw [neg_neg]; exact hasDerivAt_wallPhiDeriv_half
        have hcomp := (h0.comp (-(1 / 2 : ℝ)) (hasDerivAt_neg (-(1 / 2 : ℝ)))).neg
        have hcongr : wallPhiDeriv =ᶠ[𝓝 (-(1 / 2 : ℝ))] (-(wallPhiDeriv ∘ Neg.neg)) :=
          Eventually.of_forall fun r ↦ by simp
        rw [wallPhiDeriv2_of_abs_le (by norm_num)]
        refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
        ring
      · exact absurd (abs_lt.mpr ⟨hgt2, hlt⟩) h1
    · subst heq
      rw [wallPhiDeriv2_of_abs_le (by norm_num)]
      exact hasDerivAt_wallPhiDeriv_half
    · exact hasDerivAt_wallPhiDeriv_right hgt hu.2

/-- `wallPhi` is continuous on `(-1, 1)`. -/
theorem continuousOn_wallPhi : ContinuousOn wallPhi (Ioo (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_wallPhi hu).continuousAt.continuousWithinAt

/-- `wallPhiDeriv` is continuous on `(-1, 1)`. -/
theorem continuousOn_wallPhiDeriv : ContinuousOn wallPhiDeriv (Ioo (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_wallPhiDeriv hu).continuousAt.continuousWithinAt

/-- `wallPhiDeriv2` is continuous on `(-1, 1)`. -/
theorem continuousOn_wallPhiDeriv2 : ContinuousOn wallPhiDeriv2 (Ioo (-1 : ℝ) 1) := by
  intro u hu
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h1 : |u| < 1 / 2
  · have hmem : u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp h1
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
    exact (wallPhiDeriv2_of_abs_le (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)).symm
  · by_cases hgt : 1 / 2 < |u|
    · have hlt : |u| < 1 := abs_lt.mpr hu
      let g : ℝ → ℝ := fun r ↦
        12 * (|r| - 1 / 2) ^ 2 / (1 - |r|) + 8 * (|r| - 1 / 2) ^ 3 / (1 - |r|) ^ 2 +
          2 * (|r| - 1 / 2) ^ 4 / (1 - |r|) ^ 3
      have hdn : 1 - |u| ≠ 0 := by linarith
      have hd_cont : ContinuousAt (fun r : ℝ ↦ 1 - |r|) u := by fun_prop
      have hg_cont : ContinuousAt g u := by
        refine ((ContinuousAt.div (by fun_prop) hd_cont hdn).add
          (ContinuousAt.div (by fun_prop) (hd_cont.pow 2) (pow_ne_zero 2 hdn))).add
          (ContinuousAt.div (by fun_prop) (hd_cont.pow 3) (pow_ne_zero 3 hdn))
      have hopen : IsOpen {r : ℝ | 1 / 2 < |r| ∧ |r| < 1} :=
        (isOpen_lt continuous_const continuous_abs).inter
          (isOpen_lt continuous_abs continuous_const)
      refine hg_cont.congr ?_
      filter_upwards [hopen.mem_nhds ⟨hgt, hlt⟩] with r hr
      simp only [g, wallPhiDeriv2_def, not_le.mpr hr.1, hr.2, ↓reduceIte]
    · have habs : |u| = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp h1)
      rw [ContinuousAt, wallPhiDeriv2_of_abs_le habs.le]
      have hlim : Tendsto (fun r : ℝ ↦ 100 * (|r| - 1 / 2) ^ 2) (𝓝 u) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ 100 * (|r| - 1 / 2) ^ 2) := by fun_prop
        simpa [habs] using hc.tendsto u
      refine squeeze_zero_norm' (a := fun r : ℝ ↦ 100 * (|r| - 1 / 2) ^ 2) ?_ hlim
      have hopen : IsOpen {r : ℝ | |r| < 3 / 4} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds (by linarith : |u| < 3 / 4)] with r hr
      rw [Real.norm_eq_abs, wallPhiDeriv2_def]
      by_cases hle : |r| ≤ 1 / 2
      · simp only [hle, ↓reduceIte, abs_zero]; positivity
      · have hlt : |r| < 1 := by linarith
        simp only [hle, hlt, ↓reduceIte]
        set s := |r| - 1 / 2 with hs_eq
        set d := 1 - |r| with hd_eq
        have hs0 : 0 ≤ s := by linarith
        have hs_le : s ≤ 1 / 4 := by linarith
        have hd_ge : 1 / 4 ≤ d := by linarith
        have hd0 : 0 < d := by linarith
        have hd2 : (1 / 16 : ℝ) ≤ d ^ 2 := by nlinarith
        rw [abs_of_nonneg (by positivity)]
        have t1 : 12 * s ^ 2 / d ≤ 48 * s ^ 2 := by
          rw [div_le_iff₀ hd0]; nlinarith [sq_nonneg s]
        have t2 : 8 * s ^ 3 / d ^ 2 ≤ 32 * s ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hd0)]
          have hcb : s ^ 3 ≤ s ^ 2 / 4 := by
            rw [show s ^ 3 = s ^ 2 * s by ring]; nlinarith [sq_nonneg s]
          nlinarith [sq_nonneg s]
        have t3 : 2 * s ^ 4 / d ^ 3 ≤ 20 * s ^ 2 := by
          rw [div_le_iff₀ (pow_pos hd0 3)]
          have h4 : s ^ 4 ≤ s ^ 2 / 16 := by
            have hsq_le : s ^ 2 ≤ 1 / 16 := by nlinarith
            rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]; nlinarith [sq_nonneg s]
          have hd3 : (1 / 64 : ℝ) ≤ d ^ 3 := by
            rw [show d ^ 3 = d ^ 2 * d by ring]; nlinarith
          nlinarith [sq_nonneg s]
        linarith

/-- `wallPhi` is convex on `(-1, 1)`. -/
theorem convexOn_wallPhi : ConvexOn ℝ (Ioo (-1 : ℝ) 1) wallPhi := by
  refine convexOn_of_deriv2_nonneg (convex_Ioo (-1 : ℝ) 1) continuousOn_wallPhi ?_ ?_ ?_
  · rw [isOpen_Ioo.interior_eq]
    exact fun u hu ↦ (hasDerivAt_wallPhi hu).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro u hu
    have hev : deriv wallPhi =ᶠ[𝓝 u] wallPhiDeriv := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
      exact (hasDerivAt_wallPhi hr).deriv
    exact ((hasDerivAt_wallPhiDeriv hu).congr_of_eventuallyEq hev).differentiableAt
      |>.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro u hu
    have hev : deriv wallPhi =ᶠ[𝓝 u] wallPhiDeriv := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
      exact (hasDerivAt_wallPhi hr).deriv
    have hd2 : deriv (deriv wallPhi) u = wallPhiDeriv2 u :=
      ((hasDerivAt_wallPhiDeriv hu).congr_of_eventuallyEq hev).deriv
    simpa [Function.iterate_succ, Function.iterate_zero, hd2] using wallPhiDeriv2_nonneg u

private lemma wallPhi_ge_near_bdry {u : ℝ} (hlo : 3 / 4 ≤ |u|) (hhi : |u| < 1) :
    (1 / 256 : ℝ) / (1 - |u|) ≤ wallPhi u := by
  have h1 : ¬ |u| ≤ 1 / 2 := by linarith
  simp only [wallPhi_def, h1, hhi, ↓reduceIte]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  calc (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ 4 := by norm_num
    _ ≤ (|u| - 1 / 2) ^ 4 := by gcongr; linarith

private lemma pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-x) ≤ (n.factorial : ℝ) := by
  have hle : x ^ n / (n.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx n
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : x ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
    rw [mul_comm]; exact (div_le_iff₀ hfac).mp hle
  calc x ^ n * Real.exp (-x)
      ≤ ((n.factorial : ℝ) * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (n.factorial : ℝ) * (Real.exp x * Real.exp (-x)) := by ring
    _ = (n.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `wallPhi u → +∞` as `u → 1⁻`. -/
theorem tendsto_wallPhi_atTop_one : Tendsto wallPhi (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 (1 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun u : ℝ ↦ 1 - u) := by fun_prop
        simpa using hc.tendsto (1 : ℝ)
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr hu
  have hlim : Tendsto (fun u : ℝ ↦ (1 / 256 : ℝ) / (1 - u)) (𝓝[<] (1 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 256)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with u hu
  have habs : |u| = u := abs_of_nonneg (by linarith [hu.1])
  have := wallPhi_ge_near_bdry (u := u) (by rw [habs]; exact hu.1.le) (by rw [habs]; exact hu.2)
  rwa [habs] at this

private lemma tendsto_neg_nhdsGT_neg_one :
    Tendsto (fun u : ℝ ↦ -u) (𝓝[>] (-1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact show -u < 1 by linarith [mem_Ioi.mp hu]

/-- `wallPhi u → +∞` as `u → (-1)⁺`. -/
theorem tendsto_wallPhi_atTop_neg_one : Tendsto wallPhi (𝓝[>] (-1 : ℝ)) atTop := by
  simpa [Function.comp_def, wallPhi_neg] using
    tendsto_wallPhi_atTop_one.comp tendsto_neg_nhdsGT_neg_one

private lemma wallPhiDeriv2_le_near_bdry {u : ℝ} (hlo : 3 / 4 ≤ |u|) (hhi : |u| < 1) :
    wallPhiDeriv2 u ≤ 5 / (1 - |u|) ^ 3 := by
  have h1 : ¬ |u| ≤ 1 / 2 := by linarith
  simp only [wallPhiDeriv2_def, h1, hhi, ↓reduceIte]
  set s := |u| - 1 / 2 with hs_eq
  set d := 1 - |u| with hd_eq
  have hs0 : 0 ≤ s := by linarith
  have hs_le : s ≤ 1 / 2 := by linarith
  have hd0 : 0 < d := by linarith
  have hd_le : d ≤ 1 / 4 := by linarith
  have h1' : 12 * s ^ 2 / d ≤ 3 / d ^ 3 := by
    rw [div_le_div_iff₀ hd0 (pow_pos hd0 3)]
    have hsq : 12 * s ^ 2 ≤ 3 := by nlinarith
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    calc 12 * s ^ 2 * d ^ 3 = (12 * s ^ 2) * (d ^ 2) * d := by ring
      _ ≤ 3 * 1 * d := by gcongr
      _ = 3 * d := by ring
  have h2' : 8 * s ^ 3 / d ^ 2 ≤ 1 / d ^ 3 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd0) (pow_pos hd0 3)]
    have hcb : 8 * s ^ 3 ≤ 1 := by
      have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith
      rw [show s ^ 3 = s ^ 2 * s by ring]; nlinarith
    calc 8 * s ^ 3 * d ^ 3 = (8 * s ^ 3) * d * d ^ 2 := by ring
      _ ≤ 1 * 1 * d ^ 2 := by gcongr; linarith
      _ = 1 * d ^ 2 := by ring
  have h3' : 2 * s ^ 4 / d ^ 3 ≤ 1 / d ^ 3 := by
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hd0.le 3)
    have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith
    rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]; nlinarith [sq_nonneg s]
  have : 3 / d ^ 3 + 1 / d ^ 3 + 1 / d ^ 3 = 5 / d ^ 3 := by ring
  linarith

private lemma exp_neg_wallPhi_le_pow {u : ℝ} (hlo : 3 / 4 ≤ |u|) (hhi : |u| < 1) (n : ℕ) :
    Real.exp (-wallPhi u) ≤ (n.factorial : ℝ) * (256 * (1 - |u|)) ^ n := by
  have hd : 0 < 1 - |u| := by linarith
  have hphi : (1 / 256 : ℝ) / (1 - |u|) ≤ wallPhi u := wallPhi_ge_near_bdry hlo hhi
  have hphi_pos : 0 < wallPhi u := lt_of_lt_of_le (by positivity) hphi
  have hpow := pow_mul_exp_neg_le_factorial hphi_pos.le n
  have hinv : (wallPhi u)⁻¹ ≤ 256 * (1 - |u|) := by
    have : (256 * (1 - |u|))⁻¹ ≤ wallPhi u := by convert hphi using 1; field_simp
    calc (wallPhi u)⁻¹ ≤ ((256 * (1 - |u|))⁻¹)⁻¹ := inv_anti₀ (by positivity) this
      _ = 256 * (1 - |u|) := inv_inv _
  calc Real.exp (-wallPhi u)
      = ((wallPhi u) ^ n * Real.exp (-wallPhi u)) * ((wallPhi u)⁻¹) ^ n := by
        rw [inv_pow]; field_simp [hphi_pos.ne']
    _ ≤ (n.factorial : ℝ) * (256 * (1 - |u|)) ^ n :=
        mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hinv n) (by positivity)
          (Nat.cast_nonneg _)

/-- Uniform exponential bound for `wallPhi` and its first two derivatives on `(-1, 1)`. -/
theorem wallPhi_exp_bound :
    ∃ C > 0, ∀ u ∈ Ioo (-1 : ℝ) 1,
      (1 + |wallPhiDeriv u| + wallPhiDeriv2 u) * Real.exp (-wallPhi u) ≤ C := by
  refine ⟨11 * 6 * 256 ^ 3, by positivity, fun u hu ↦ ?_⟩
  have hlt : |u| < 1 := abs_lt.mpr hu
  by_cases hmid : |u| ≤ 1 / 2
  · rw [wallPhi_of_abs_le hmid, wallPhiDeriv_of_abs_le hmid, wallPhiDeriv2_of_abs_le hmid]
    norm_num
  · by_cases h34 : |u| ≤ 3 / 4
    · have hd2 : wallPhiDeriv2 u ≤ 6 := by
        simp only [wallPhiDeriv2_def, hmid, hlt, ↓reduceIte]
        set s := |u| - 1 / 2 with hs_eq
        set d := 1 - |u| with hd_eq
        have hs0 : 0 ≤ s := by linarith
        have hs_le : s ≤ 1 / 4 := by linarith
        have hd_ge : 1 / 4 ≤ d := by linarith
        have hd0 : 0 < d := by linarith
        have t1 : 12 * s ^ 2 / d ≤ 3 := by
          rw [div_le_iff₀ hd0]; nlinarith [sq_nonneg s]
        have t2 : 8 * s ^ 3 / d ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hd0)]
          have hsq : s ^ 2 ≤ 1 / 16 := by nlinarith
          have hcb : s ^ 3 ≤ 1 / 64 := by rw [show s ^ 3 = s ^ 2 * s by ring]; nlinarith
          nlinarith
        have t3 : 2 * s ^ 4 / d ^ 3 ≤ 1 := by
          rw [div_le_iff₀ (pow_pos hd0 3)]
          have hsq : s ^ 2 ≤ 1 / 16 := by nlinarith
          have h4 : s ^ 4 ≤ 1 / 256 := by rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]; nlinarith
          have hd3 : (1 / 64 : ℝ) ≤ d ^ 3 := by
            have hd2' : (1 / 16 : ℝ) ≤ d ^ 2 := by nlinarith
            rw [show d ^ 3 = d ^ 2 * d by ring]; nlinarith
          nlinarith
        linarith
      have h1 : 1 + |wallPhiDeriv u| + wallPhiDeriv2 u ≤ 13 := by
        linarith [abs_wallPhiDeriv_le_wallPhiDeriv2 u]
      have hexp : Real.exp (-wallPhi u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (wallPhi_nonneg u))
      calc (1 + |wallPhiDeriv u| + wallPhiDeriv2 u) * Real.exp (-wallPhi u)
          ≤ 13 * 1 := mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)
        _ ≤ 11 * 6 * 256 ^ 3 := by norm_num
    · have hlo : 3 / 4 ≤ |u| := (not_le.mp h34).le
      have hd_pos : 0 < 1 - |u| := by linarith
      have hd_le : 1 - |u| ≤ 1 / 4 := by linarith
      have hd2 := wallPhiDeriv2_le_near_bdry hlo hlt
      have hsum : 1 + |wallPhiDeriv u| + wallPhiDeriv2 u ≤ 11 / (1 - |u|) ^ 3 := by
        have h1d : (1 : ℝ) ≤ 1 / (1 - |u|) ^ 3 := by
          rw [le_div_iff₀ (pow_pos hd_pos 3)]
          have : (1 - |u|) ^ 2 ≤ 1 / 16 := by nlinarith
          rw [show (1 - |u|) ^ 3 = (1 - |u|) ^ 2 * (1 - |u|) by ring]; nlinarith
        have := abs_wallPhiDeriv_le_wallPhiDeriv2 u
        have hsum' : 1 / (1 - |u|) ^ 3 + 2 * (5 / (1 - |u|) ^ 3) = 11 / (1 - |u|) ^ 3 := by ring
        linarith
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      have hexp := exp_neg_wallPhi_le_pow hlo hlt 3
      calc (1 + |wallPhiDeriv u| + wallPhiDeriv2 u) * Real.exp (-wallPhi u)
          ≤ (11 / (1 - |u|) ^ 3) * ((Nat.factorial 3 : ℝ) * (256 * (1 - |u|)) ^ 3) :=
            mul_le_mul hsum hexp (Real.exp_pos _).le (by positivity)
        _ = 11 * 6 * 256 ^ 3 := by rw [hfac3]; field_simp [hd_pos.ne']

/-- `exp (-wallPhi u) → 0` as `u → 1⁻`. -/
theorem tendsto_exp_neg_wallPhi_one :
    Tendsto (fun u ↦ Real.exp (-wallPhi u)) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_wallPhi_atTop_one)

/-- `exp (-wallPhi u) → 0` as `u → (-1)⁺`. -/
theorem tendsto_exp_neg_wallPhi_neg_one :
    Tendsto (fun u ↦ Real.exp (-wallPhi u)) (𝓝[>] (-1 : ℝ)) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_wallPhi_atTop_neg_one)

private lemma abs_wallPhiDeriv_mul_exp_le {u : ℝ} (hlo : 3 / 4 ≤ |u|) (hhi : |u| < 1) :
    |wallPhiDeriv u * Real.exp (-wallPhi u)| ≤ 120 * 256 ^ 4 * (1 - |u|) := by
  have hd : 0 < 1 - |u| := by linarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |wallPhiDeriv u| ≤ 5 / (1 - |u|) ^ 3 :=
    (abs_wallPhiDeriv_le_wallPhiDeriv2 u).trans (wallPhiDeriv2_le_near_bdry hlo hhi)
  have h2 := exp_neg_wallPhi_le_pow hlo hhi 4
  have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  calc |wallPhiDeriv u| * Real.exp (-wallPhi u)
      ≤ (5 / (1 - |u|) ^ 3) * ((Nat.factorial 4 : ℝ) * (256 * (1 - |u|)) ^ 4) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = 120 * 256 ^ 4 * (1 - |u|) := by rw [hfac4]; field_simp [hd.ne']; ring

/-- `wallPhiDeriv u * exp (-wallPhi u) → 0` as `u → 1⁻`. -/
theorem tendsto_wallPhiDeriv_mul_exp_one :
    Tendsto (fun u ↦ wallPhiDeriv u * Real.exp (-wallPhi u)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ 120 * 256 ^ 4 * (1 - u)) (𝓝 (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ 120 * 256 ^ 4 * (1 - u)) := by fun_prop
    simpa using hc.tendsto (1 : ℝ)
  refine squeeze_zero_norm' (a := fun u : ℝ ↦ 120 * 256 ^ 4 * (1 - u)) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with u hu
  have habs : |u| = u := abs_of_nonneg (by linarith [hu.1])
  have := abs_wallPhiDeriv_mul_exp_le (u := u) (by rw [habs]; exact hu.1.le)
    (by rw [habs]; exact hu.2)
  simpa [Real.norm_eq_abs, habs] using this

/-- `wallPhiDeriv u * exp (-wallPhi u) → 0` as `u → (-1)⁺`. -/
theorem tendsto_wallPhiDeriv_mul_exp_neg_one :
    Tendsto (fun u ↦ wallPhiDeriv u * Real.exp (-wallPhi u)) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
  have hc := (tendsto_wallPhiDeriv_mul_exp_one.comp tendsto_neg_nhdsGT_neg_one).neg
  simpa [Function.comp_def, wallPhiDeriv_neg, wallPhi_neg] using hc

private lemma hasDerivAt_wallExp_one : HasDerivAt wallExp 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun r : ℝ ↦ 2 * 256 ^ 2 * |r - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 2 * 256 ^ 2 * |r - 1|) := by fun_prop
    simpa using hc.tendsto (1 : ℝ)
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ 2 * 256 ^ 2 * |r - 1|) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 5 / 4))] with r hr
  rw [Real.norm_eq_abs]
  have h1 : wallExp 1 = 0 := by simp only [wallExp_def, abs_one, lt_self_iff_false, ↓reduceIte]
  by_cases hlt : r < 1
  · have habs : |r| = r := abs_of_nonneg (by linarith [hr.1])
    have hwe : wallExp r = Real.exp (-wallPhi r) := by
      simp only [wallExp_def, habs, hlt, ↓reduceIte]
    have hexp := exp_neg_wallPhi_le_pow (u := r) (by rw [habs]; exact hr.1.le)
      (by rw [habs]; exact hlt) 2
    rw [habs] at hexp
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [slope_def_field, hwe, h1, sub_zero, abs_div, abs_of_pos (Real.exp_pos _),
      show |r - 1| = 1 - r by rw [abs_of_neg (by linarith)]; ring,
      div_le_iff₀ (by linarith : 0 < 1 - r)]
    calc Real.exp (-wallPhi r)
        ≤ (Nat.factorial 2 : ℝ) * (256 * (1 - r)) ^ 2 := hexp
      _ = 2 * 256 ^ 2 * (1 - r) * (1 - r) := by rw [hfac2]; ring
  · have habs : |r| = r := abs_of_nonneg (by linarith [hr.1])
    have hwe : wallExp r = 0 := by simp only [wallExp_def, habs, hlt, ↓reduceIte]
    simp only [slope_def_field, hwe, h1, sub_self, zero_div, abs_zero]
    positivity

/-- `wallExp` is everywhere differentiable on `ℝ` with derivative `wallExpDeriv`. -/
theorem hasDerivAt_wallExp (u : ℝ) : HasDerivAt wallExp (wallExpDeriv u) u := by
  by_cases hlt : |u| < 1
  · have hu : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hlt
    have hd : HasDerivAt (fun r ↦ Real.exp (-wallPhi r))
        (-wallPhiDeriv u * Real.exp (-wallPhi u)) u := by
      simpa [mul_comm] using (hasDerivAt_wallPhi hu).neg.exp
    have hev : (fun r ↦ Real.exp (-wallPhi r)) =ᶠ[𝓝 u] wallExp := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
      simp only [wallExp_def, abs_lt.mpr hr, ↓reduceIte]
    simp only [wallExpDeriv_def, hlt, ↓reduceIte]
    exact hd.congr_of_eventuallyEq hev.symm
  · by_cases hgt : 1 < |u|
    · simp only [wallExpDeriv_def, hlt, ↓reduceIte]
      have hopen : IsOpen {r : ℝ | 1 < |r|} := isOpen_lt continuous_const continuous_abs
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with r hr
      simp only [wallExp_def, not_lt.mpr hr.le, ↓reduceIte]
    · have habs : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      simp only [wallExpDeriv_def, hlt, ↓reduceIte]
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · exact hasDerivAt_wallExp_one
      · have h1 : HasDerivAt wallExp 0 (-(-1 : ℝ)) := by
          rw [neg_neg]; exact hasDerivAt_wallExp_one
        have hcomp := h1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))
        have hcongr : wallExp =ᶠ[𝓝 (-1 : ℝ)] (wallExp ∘ Neg.neg) :=
          Eventually.of_forall fun r ↦ (wallExp_neg r).symm
        refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
        ring

/-- `wallExpDeriv` is continuous everywhere on `ℝ`. -/
theorem continuous_wallExpDeriv : Continuous wallExpDeriv := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hlt : |u| < 1
  · have hu : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hlt
    have hc1 : ContinuousAt wallPhiDeriv u :=
      continuousOn_wallPhiDeriv.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hc2 : ContinuousAt wallPhi u :=
      continuousOn_wallPhi.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hc : ContinuousAt (fun r ↦ -wallPhiDeriv r * Real.exp (-wallPhi r)) u :=
      hc1.neg.mul (Real.continuous_exp.continuousAt.comp hc2.neg)
    refine hc.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
    simp only [wallExpDeriv_def, abs_lt.mpr hr, ↓reduceIte]
  · by_cases hgt : 1 < |u|
    · have hopen : IsOpen {r : ℝ | 1 < |r|} := isOpen_lt continuous_const continuous_abs
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hopen.mem_nhds hgt] with r hr
      simp only [wallExpDeriv_def, not_lt.mpr hr.le, ↓reduceIte]
    · have habs : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have h0 : wallExpDeriv u = 0 := by simp only [wallExpDeriv_def, hlt, ↓reduceIte]
      rw [continuousAt_iff_continuous_left'_right']
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [ContinuousWithinAt, h0]
          have ht : Tendsto (fun r ↦ -(wallPhiDeriv r * Real.exp (-wallPhi r)))
              (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            simpa using tendsto_wallPhiDeriv_mul_exp_one.neg
          refine ht.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
          have hlt' : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
          simp only [wallExpDeriv_def, hlt', ↓reduceIte]; ring
        · rw [ContinuousWithinAt, h0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hn : ¬ |r| < 1 := not_lt.mpr ((mem_Ioi.mp hr).le.trans (le_abs_self r))
          simp only [wallExpDeriv_def, hn, ↓reduceIte]
      · refine ⟨?_, ?_⟩
        · rw [ContinuousWithinAt, h0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hr_lt : r < -1 := mem_Iio.mp hr
          have hn : ¬ |r| < 1 := by rw [abs_of_neg (by linarith)]; linarith
          simp only [wallExpDeriv_def, hn, ↓reduceIte]
        · rw [ContinuousWithinAt, h0]
          have ht : Tendsto (fun r ↦ -(wallPhiDeriv r * Real.exp (-wallPhi r)))
              (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
            simpa using tendsto_wallPhiDeriv_mul_exp_neg_one.neg
          refine ht.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with r hr
          have hlt' : |r| < 1 := abs_lt.mpr ⟨hr.1, by linarith [hr.2]⟩
          simp only [wallExpDeriv_def, hlt', ↓reduceIte]; ring

/-- The zero-extended exponential wall `wallExp` is `C¹` on all of `ℝ`. -/
theorem contDiff_one_wallExp : ContDiff ℝ 1 wallExp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_wallExp u).differentiableAt, ?_⟩
  have hderiv : deriv wallExp = wallExpDeriv := funext fun u ↦ (hasDerivAt_wallExp u).deriv
  rw [hderiv]
  exact continuous_wallExpDeriv

end ProbabilityTheory
