/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Half-Range Shifted Cosine and Sine Systems on an Interval

On a real interval `[a, b]` with `a < b`, the half-integer-frequency shifted cosine modes
`x ↦ cos (((k + 1/2) * π * (x - a)) / (b - a))` (`MeasureTheory.cosHalfShift a b k`) and shifted
sine
modes `x ↦ sin (((k + 1/2) * π * (x - a)) / (b - a))` (`MeasureTheory.sinHalfShift a b k`), indexed
by
`k : ℕ`, are the mixed Dirichlet–Neumann eigenfunctions of `-d²/dx²` on `(a, b)`:
`MeasureTheory.cosHalfShift` satisfies Neumann at `a` and Dirichlet at `b`, while
`MeasureTheory.sinHalfShift` satisfies Dirichlet at `a` and Neumann at `b`.

This file establishes their orthogonality and $L^2$ norms on `[a, b]`, their $L^2((a, b])$
completeness via odd/even reflection about `b` (`MeasureTheory.oddReflectRight` and
`MeasureTheory.evenReflectRight`) into `[a, 2b - a]`, the resulting orthonormal $L^2$ families and
`HilbertBasis` instances on `Lp ℝ 2 (volume.restrict (Set.Ioc a b))`, exact antiderivatives for
Volterra integration, and concrete nontrivial witnesses on `(0, 1]` and arbitrary `(a, b]`.

## Main declarations

* `MeasureTheory.cosHalfShift`, `MeasureTheory.cosHalfShift_def`,
  `MeasureTheory.continuous_cosHalfShift`,
  `MeasureTheory.sinHalfShift`, `MeasureTheory.sinHalfShift_def`,
  `MeasureTheory.continuous_sinHalfShift`:
  half-integer-frequency shifted cosine and sine modes on `[a, b]`.
* `MeasureTheory.oddReflectRight`, `MeasureTheory.oddReflectRight_def`,
  `MeasureTheory.oddReflectRight_of_le`,
  `MeasureTheory.oddReflectRight_of_lt`: odd reflection of a real function about `b`.
* `MeasureTheory.evenReflectRight`, `MeasureTheory.evenReflectRight_def`,
  `MeasureTheory.evenReflectRight_of_le`,
  `MeasureTheory.evenReflectRight_of_lt`: even reflection of a real function about `b`.
* `MeasureTheory.integral_cosHalfShift_mul_eq_zero`, `MeasureTheory.integral_cosHalfShift_sq`,
  `MeasureTheory.integral_sinHalfShift_mul_eq_zero`, `MeasureTheory.integral_sinHalfShift_sq`:
  orthogonality and exact $L^2$ norms on `[a, b]`.
* `MeasureTheory.ae_eq_zero_of_forall_integral_mul_cosHalfShift_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_forall_integral_mul_sinHalfShift_eq_zero`: $L^2((a, b])$ completeness
  via reflection about `b`.
* `MeasureTheory.memLp_cosHalfShift`, `MeasureTheory.memLp_sinHalfShift`,
  `MeasureTheory.cosHalfShiftLp`,
  `MeasureTheory.cosHalfShiftLp_def`, `MeasureTheory.sinHalfShiftLp`,
  `MeasureTheory.sinHalfShiftLp_def`,
  `MeasureTheory.coeFn_cosHalfShiftLp`, `MeasureTheory.coeFn_sinHalfShiftLp`,
  `MeasureTheory.orthonormal_cosHalfShiftLp`, `MeasureTheory.orthonormal_sinHalfShiftLp`,
  `MeasureTheory.orthogonal_span_range_cosHalfShiftLp_eq_bot`,
  `MeasureTheory.orthogonal_span_range_sinHalfShiftLp_eq_bot`, `MeasureTheory.cosHalfShiftBasis`,
  `MeasureTheory.sinHalfShiftBasis`, `MeasureTheory.cosHalfShiftBasis_apply`,
  `MeasureTheory.sinHalfShiftBasis_apply`,
  `MeasureTheory.coeFn_cosHalfShiftBasis`, `MeasureTheory.coeFn_sinHalfShiftBasis`,
  `MeasureTheory.cosHalfShiftBasis_repr_eq_integral`,
  `MeasureTheory.sinHalfShiftBasis_repr_eq_integral`:
  orthonormal $L^2$ vectors and `HilbertBasis` instances on
  `Lp ℝ 2 (volume.restrict (Set.Ioc a b))`.
* `MeasureTheory.integral_cosHalfShift_eq`, `MeasureTheory.integral_sinHalfShift_right_eq`: exact
  antiderivatives for Volterra integration.
* `MeasureTheory.norm_cosHalfShiftLp_zero_unit`, `MeasureTheory.inner_cosHalfShiftLp_zero_one_unit`,
  `MeasureTheory.integral_cosHalfShift_zero_one_unit`,
  `MeasureTheory.orthogonal_span_cosHalfShiftLp_succ_ne_bot`: concrete evaluation and sharpness
  witnesses.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Real Interval

namespace MeasureTheory

section Definitions

/-- The `k`-th half-integer-frequency shifted cosine mode on `[a, b]`,
`x ↦ cos (((k + 1/2) * π * (x - a)) / (b - a))`, satisfying Neumann boundary conditions at `a`
and Dirichlet boundary conditions at `b` when `a ≠ b`. -/
noncomputable def cosHalfShift (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.cos (((k : ℝ) + 1 / 2) * π * (x - a) / (b - a))

/-- Definitional expansion of `MeasureTheory.cosHalfShift`. -/
theorem cosHalfShift_def (a b : ℝ) (k : ℕ) (x : ℝ) :
    cosHalfShift a b k x = Real.cos (((k : ℝ) + 1 / 2) * π * (x - a) / (b - a)) :=
  rfl

/-- Continuity of `MeasureTheory.cosHalfShift a b k`. -/
@[continuity, fun_prop]
theorem continuous_cosHalfShift (a b : ℝ) (k : ℕ) : Continuous (cosHalfShift a b k) := by
  unfold cosHalfShift
  fun_prop

/-- The `k`-th half-integer-frequency shifted sine mode on `[a, b]`,
`x ↦ sin (((k + 1/2) * π * (x - a)) / (b - a))`, satisfying Dirichlet boundary conditions at `a`
and Neumann boundary conditions at `b` when `a ≠ b`. -/
noncomputable def sinHalfShift (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((k : ℝ) + 1 / 2) * π * (x - a) / (b - a))

/-- Definitional expansion of `MeasureTheory.sinHalfShift`. -/
theorem sinHalfShift_def (a b : ℝ) (k : ℕ) (x : ℝ) :
    sinHalfShift a b k x = Real.sin (((k : ℝ) + 1 / 2) * π * (x - a) / (b - a)) :=
  rfl

/-- Continuity of `MeasureTheory.sinHalfShift a b k`. -/
@[continuity, fun_prop]
theorem continuous_sinHalfShift (a b : ℝ) (k : ℕ) : Continuous (sinHalfShift a b k) := by
  unfold sinHalfShift
  fun_prop

/-- Odd reflection of `g : ℝ → ℝ` about `b`: equal to `g x` for `x ≤ b` and `-g (2 * b - x)` for
`b < x`. -/
noncomputable def oddReflectRight (b : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact (Iic b).piecewise g fun x ↦ -g (2 * b - x)

/-- Definitional expansion of `MeasureTheory.oddReflectRight`. -/
theorem oddReflectRight_def (b : ℝ) (g : ℝ → ℝ) :
    oddReflectRight b g =
      let := Classical.propDecidable
      (Iic b).piecewise g fun x ↦ -g (2 * b - x) := by
  classical
  rfl

/-- Evaluation of `MeasureTheory.oddReflectRight` to the left of and at `b`. -/
@[simp, grind =]
theorem oddReflectRight_of_le {b : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ b) :
    oddReflectRight b g x = g x := by
  classical
  rw [oddReflectRight, Set.piecewise_eq_of_mem _ _ _ hx]

/-- Evaluation of `MeasureTheory.oddReflectRight` strictly to the right of `b`. -/
@[simp, grind =]
theorem oddReflectRight_of_lt {b : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : b < x) :
    oddReflectRight b g x = -g (2 * b - x) := by
  classical
  rw [oddReflectRight, Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr hx)]

/-- Even reflection of `g : ℝ → ℝ` about `b`: equal to `g x` for `x ≤ b` and `g (2 * b - x)` for
`b < x`. -/
noncomputable def evenReflectRight (b : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact (Iic b).piecewise g fun x ↦ g (2 * b - x)

/-- Definitional expansion of `MeasureTheory.evenReflectRight`. -/
theorem evenReflectRight_def (b : ℝ) (g : ℝ → ℝ) :
    evenReflectRight b g =
      let := Classical.propDecidable
      (Iic b).piecewise g fun x ↦ g (2 * b - x) := by
  classical
  rfl

/-- Evaluation of `MeasureTheory.evenReflectRight` to the left of and at `b`. -/
@[simp, grind =]
theorem evenReflectRight_of_le {b : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ b) :
    evenReflectRight b g x = g x := by
  classical
  rw [evenReflectRight, Set.piecewise_eq_of_mem _ _ _ hx]

/-- Evaluation of `MeasureTheory.evenReflectRight` strictly to the right of `b`. -/
@[simp, grind =]
theorem evenReflectRight_of_lt {b : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : b < x) :
    evenReflectRight b g x = g (2 * b - x) := by
  classical
  rw [evenReflectRight, Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr hx)]

end Definitions

section Orthogonality

variable {a b : ℝ}

/-- Rescaling `x ↦ π * (x - a) / (b - a)` turns an interval integral over `a..b` into
`(b - a) / π` times the corresponding integral over `0..π`. -/
private theorem intervalIntegral_comp_pi_div (hab : a ≠ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f (π * (x - a) / (b - a)) = (b - a) / π * ∫ u in (0 : ℝ)..π, f u := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let c : ℝ := π / (b - a)
  have hc : c ≠ 0 := div_ne_zero Real.pi_ne_zero hba
  have hsub := intervalIntegral.integral_comp_mul_sub f (a := a) (b := b) hc (c * a)
  have hleft : c * a - c * a = 0 := sub_self _
  have hright : c * b - c * a = π := by
    simp only [c]
    rw [← mul_sub, div_mul_cancel₀ _ hba]
  have hf : ∀ x : ℝ, c * x - c * a = π * (x - a) / (b - a) := fun x ↦ by
    simp only [c]
    ring
  rw [hleft, hright] at hsub
  simp_rw [hf] at hsub
  rw [smul_eq_mul, inv_div] at hsub
  exact hsub

/-- On `[0, π]`, `∫ u in 0..π, cos (k * u)` equals `π` if `k = 0` and `0` otherwise. -/
private theorem integral_cos_int_zero_pi (k : ℤ) :
    ∫ u in (0 : ℝ)..π, Real.cos ((k : ℝ) * u) = if k = 0 then π else 0 := by
  split_ifs with hk
  · simp [hk]
  · have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u)
      (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0) (a := 0) (b := π)
    rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero] at h
    exact h

/-- Combined orthogonality and squared-$L^2$-norm formula for `MeasureTheory.cosHalfShift` on `[a,
b]`. -/
private theorem integral_cosHalfShift_mul (m n : ℕ) :
    ∫ x in a..b, cosHalfShift a b m x * cosHalfShift a b n x =
      if m = n then (b - a) / 2 else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hscale : ∫ x in a..b, cosHalfShift a b m x * cosHalfShift a b n x =
        (b - a) / π * ∫ u in (0 : ℝ)..π,
          Real.cos (((m : ℝ) + 1 / 2) * u) * Real.cos (((n : ℝ) + 1 / 2) * u) := by
      rw [← intervalIntegral_comp_pi_div hab]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [cosHalfShift_def]
      congr 2 <;> ring
    have htrig : ∀ u : ℝ,
        Real.cos (((m : ℝ) + 1 / 2) * u) * Real.cos (((n : ℝ) + 1 / 2) * u) =
          (Real.cos (((m + n + 1 : ℕ) : ℤ) * u) +
            Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * u)) / 2 := by
      intro u
      have h1 := Real.cos_add (((m : ℝ) + 1 / 2) * u) (((n : ℝ) + 1 / 2) * u)
      have h2 := Real.cos_sub (((m : ℝ) + 1 / 2) * u) (((n : ℝ) + 1 / 2) * u)
      have ha : (((m + n + 1 : ℕ) : ℤ) : ℝ) * u =
          ((m : ℝ) + 1 / 2) * u + ((n : ℝ) + 1 / 2) * u := by
        push_cast; ring
      have hs : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * u =
          ((m : ℝ) + 1 / 2) * u - ((n : ℝ) + 1 / 2) * u := by
        push_cast; ring
      rw [ha, hs, h1, h2]
      ring
    rw [hscale]
    simp_rw [htrig, intervalIntegral.integral_div]
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * u)) volume 0 π :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * u)) volume 0 π :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, integral_cos_int_zero_pi,
      integral_cos_int_zero_pi]
    have hadd : ((m + n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hadd, ↓reduceIte, zero_add]
    by_cases hmn : m = n
    · subst hmn
      simp [field]
    · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hsub]

/-- Combined orthogonality and squared-$L^2$-norm formula for `MeasureTheory.sinHalfShift` on `[a,
b]`. -/
private theorem integral_sinHalfShift_mul (m n : ℕ) :
    ∫ x in a..b, sinHalfShift a b m x * sinHalfShift a b n x =
      if m = n then (b - a) / 2 else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hscale : ∫ x in a..b, sinHalfShift a b m x * sinHalfShift a b n x =
        (b - a) / π * ∫ u in (0 : ℝ)..π,
          Real.sin (((m : ℝ) + 1 / 2) * u) * Real.sin (((n : ℝ) + 1 / 2) * u) := by
      rw [← intervalIntegral_comp_pi_div hab]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [sinHalfShift_def]
      congr 2 <;> ring
    have htrig : ∀ u : ℝ,
        Real.sin (((m : ℝ) + 1 / 2) * u) * Real.sin (((n : ℝ) + 1 / 2) * u) =
          (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * u) -
            Real.cos (((m + n + 1 : ℕ) : ℤ) * u)) / 2 := by
      intro u
      have h1 := Real.cos_sub (((m : ℝ) + 1 / 2) * u) (((n : ℝ) + 1 / 2) * u)
      have h2 := Real.cos_add (((m : ℝ) + 1 / 2) * u) (((n : ℝ) + 1 / 2) * u)
      have ha : (((m + n + 1 : ℕ) : ℤ) : ℝ) * u =
          ((m : ℝ) + 1 / 2) * u + ((n : ℝ) + 1 / 2) * u := by
        push_cast; ring
      have hs : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * u =
          ((m : ℝ) + 1 / 2) * u - ((n : ℝ) + 1 / 2) * u := by
        push_cast; ring
      rw [ha, hs, h1, h2]
      ring
    rw [hscale]
    simp_rw [htrig, intervalIntegral.integral_div]
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * u)) volume 0 π :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * u)) volume 0 π :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, integral_cos_int_zero_pi,
      integral_cos_int_zero_pi]
    have hadd : ((m + n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hadd, ↓reduceIte, sub_zero]
    by_cases hmn : m = n
    · subst hmn
      simp [field]
    · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hsub]

/-- **Orthogonality of the half-range shifted cosine system on `[a, b]`.** For `m ≠ n`, the modes
`MeasureTheory.cosHalfShift a b m` and `MeasureTheory.cosHalfShift a b n` are orthogonal on `[a,
b]`. -/
theorem integral_cosHalfShift_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in a..b, cosHalfShift a b m x * cosHalfShift a b n x = 0 := by
  rw [integral_cosHalfShift_mul, ite_eq_right hmn]

/-- **$L^2$ norm squared of a half-range shifted cosine mode on `[a, b]`.** For every `k : ℕ`,
`∫ x in a..b, cosHalfShift a b k x ^ 2 = (b - a) / 2`. -/
theorem integral_cosHalfShift_sq (k : ℕ) :
    ∫ x in a..b, cosHalfShift a b k x ^ 2 = (b - a) / 2 := by
  simp [sq, integral_cosHalfShift_mul]

/-- **Orthogonality of the half-range shifted sine system on `[a, b]`.** For `m ≠ n`, the modes
`MeasureTheory.sinHalfShift a b m` and `MeasureTheory.sinHalfShift a b n` are orthogonal on `[a,
b]`. -/
theorem integral_sinHalfShift_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in a..b, sinHalfShift a b m x * sinHalfShift a b n x = 0 := by
  rw [integral_sinHalfShift_mul, ite_eq_right hmn]

/-- **$L^2$ norm squared of a half-range shifted sine mode on `[a, b]`.** For every `k : ℕ`,
`∫ x in a..b, sinHalfShift a b k x ^ 2 = (b - a) / 2`. -/
theorem integral_sinHalfShift_sq (k : ℕ) :
    ∫ x in a..b, sinHalfShift a b k x ^ 2 = (b - a) / 2 := by
  simp [sq, integral_sinHalfShift_mul]

end Orthogonality

section Completeness

variable {a b : ℝ}

/-- A reflected extension of `g ∈ L²(a, b]` about `b` with sign `σ` belongs to `L²(a, 2b - a]`. -/
private theorem memLp_reflectRight (hab : a < b) {g h : ℝ → ℝ} (σ : ℝ)
    (hle : ∀ x, x ≤ b → h x = g x) (hlt : ∀ x, b < x → h x = σ * g (2 * b - x))
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    MemLp h 2 (volume.restrict (Ioc a (2 * b - a))) := by
  classical
  have heq : h = (Iic b).piecewise g fun x ↦ σ * g (2 * b - x) := by
    ext x
    by_cases hx : x ≤ b
    · rw [hle x hx, Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [hlt x (lt_of_not_ge hx), Set.piecewise_eq_of_notMem _ _ _ hx]
  have hset1 : Iic b ∩ Ioc a (2 * b - a) = Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  have hset2 : (Iic b)ᶜ ∩ Ioc a (2 * b - a) = Ioc b (2 * b - a) := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hab.trans hx.1, hx.2⟩⟩
  rw [heq]
  refine MemLp.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
  · rwa [Measure.restrict_restrict measurableSet_Iic, hset1]
  · rw [Measure.restrict_restrict measurableSet_Iic.compl, hset2]
    have hmp : MeasurePreserving (fun x ↦ 2 * b - x) (volume.restrict (Ioc b (2 * b - a)))
        (volume.restrict (Ico a b)) := by
      have := ((volume : Measure ℝ).measurePreserving_sub_left (2 * b)).restrict_preimage
        (measurableSet_Ico (a := a) (b := b))
      rwa [preimage_const_sub_Ico, show 2 * b - b = b by ring] at this
    have hg' : MemLp g 2 (volume.restrict (Ico a b)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (hg'.comp_measurePreserving hmp).const_mul σ

/-- Integrating a reflected extension of `g` against a continuous test function `F` over
`[a, 2b - a]` folds the right half `[b, 2b - a]` onto `[a, b]` via `x = 2b - y`. -/
private theorem integral_mul_reflectRight (hab : a < b) {g h : ℝ → ℝ} (σ : ℝ)
    (hle : ∀ x, x ≤ b → h x = g x) (hlt : ∀ x, b < x → h x = σ * g (2 * b - x))
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) {F : ℝ → ℝ} (hFc : Continuous F) :
    ∫ x in a..(2 * b - a), h x * F x = ∫ y in a..b, g y * (F y + σ * F (2 * b - y)) := by
  have hgi : IntervalIntegrable g volume a b := by
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 (hg.integrable one_le_two)
  have hgi' : IntervalIntegrable (fun x ↦ g (2 * b - x)) volume b (2 * b - a) := by
    simpa [show 2 * b - b = b by ring] using (hgi.comp_sub_left (2 * b)).symm
  have hleft : ∫ x in a..b, h x * F x = ∫ y in a..b, g y * F y := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    rw [hle x hx.2]
  have hright : ∫ x in b..(2 * b - a), h x * F x = ∫ y in a..b, g y * (σ * F (2 * b - y)) := by
    have hcongr : ∫ x in b..(2 * b - a), h x * F x =
        ∫ x in b..(2 * b - a), (σ * g (2 * b - x)) * F x := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [hlt x hx.1]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y ↦ (σ * g y) * F (2 * b - y)) (a := b) (b := 2 * b - a) (2 * b)
    simp only [sub_sub_cancel, show 2 * b - b = b by ring] at hsub
    rw [hcongr, hsub]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  have hint1 : IntervalIntegrable (fun y ↦ g y * F y) volume a b :=
    hgi.mul_continuousOn hFc.continuousOn
  have hint2 : IntervalIntegrable (fun y ↦ g y * (σ * F (2 * b - y))) volume a b :=
    hgi.mul_continuousOn
      ((continuous_const.mul (hFc.comp (continuous_const.sub continuous_id))).continuousOn)
  have hintL : IntervalIntegrable (fun x ↦ h x * F x) volume a b := by
    refine hint1.congr_ae ?_
    rw [uIoc_of_le hab.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hle x hx.2]
  have hintR : IntervalIntegrable (fun x ↦ h x * F x) volume b (2 * b - a) := by
    refine ((hgi'.const_mul σ).mul_continuousOn hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hlt x hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
    ← intervalIntegral.integral_add hint1 hint2]
  congr 1 with y
  ring

/-- Folding identity for the cosine modes of `[a, 2b - a]`: even modes cancel across `b`, while
odd modes `2k + 1` double `MeasureTheory.cosHalfShift a b k`. -/
private theorem cos_sub_cos_reflect (hab : a ≠ b) (m : ℕ) (y : ℝ) :
    Real.cos (m * π * (y - a) / ((2 * b - a) - a)) -
        Real.cos (m * π * ((2 * b - y) - a) / ((2 * b - a) - a)) =
      (1 - (-1 : ℝ) ^ m) * Real.cos (m * π * (y - a) / (2 * (b - a))) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have harg1 : m * π * (y - a) / ((2 * b - a) - a) = m * π * (y - a) / (2 * (b - a)) := by
    rw [show (2 * b - a) - a = 2 * (b - a) by ring]
  have harg2 : m * π * ((2 * b - y) - a) / ((2 * b - a) - a) =
      m * π - m * π * (y - a) / (2 * (b - a)) := by
    rw [show (2 * b - a) - a = 2 * (b - a) by ring]
    field_simp [hba]
    ring
  rw [harg1, harg2, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
  ring

/-- Folding identity for the sine modes of `[a, 2b - a]`: even modes cancel across `b`, while
odd modes `2k + 1` double `MeasureTheory.sinHalfShift a b k`. -/
private theorem sin_add_sin_reflect (hab : a ≠ b) (m : ℕ) (y : ℝ) :
    Real.sin (m * π * (y - a) / ((2 * b - a) - a)) +
        Real.sin (m * π * ((2 * b - y) - a) / ((2 * b - a) - a)) =
      (1 - (-1 : ℝ) ^ m) * Real.sin (m * π * (y - a) / (2 * (b - a))) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have harg1 : m * π * (y - a) / ((2 * b - a) - a) = m * π * (y - a) / (2 * (b - a)) := by
    rw [show (2 * b - a) - a = 2 * (b - a) by ring]
  have harg2 : m * π * ((2 * b - y) - a) / ((2 * b - a) - a) =
      m * π - m * π * (y - a) / (2 * (b - a)) := by
    rw [show (2 * b - a) - a = 2 * (b - a) by ring]
    field_simp [hba]
    ring
  rw [harg1, harg2, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub]
  ring

/-- **Completeness of the half-range shifted cosine system.** A function `g` square integrable on
`(a, b]` satisfying

`∫ x in a..b, g x * cosHalfShift a b k x = 0` for every `k : ℕ`

vanishes almost everywhere on `(a, b]`. For `a < b`, extending `g` oddly about `b` onto
`(a, 2b - a]` causes even cosine modes on `[a, 2b - a]` to cancel automatically and odd cosine
modes `2k + 1` to reduce to `2 * ∫ x in a..b, g x * cosHalfShift a b k x = 0`; completeness of the
full cosine system on `(a, 2b - a]` then yields the result. For `b ≤ a`, `(a, b]` is empty. -/
theorem ae_eq_zero_of_forall_integral_mul_cosHalfShift_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (h : ∀ k : ℕ, ∫ x in a..b, g x * cosHalfShift a b k x = 0) :
    g =ᵐ[volume.restrict (Ioc a b)] 0 := by
  by_cases hab : a < b
  · have hmem : MemLp (oddReflectRight b g) 2 (volume.restrict (Ioc a (2 * b - a))) :=
      memLp_reflectRight hab (-1) (fun _ hx ↦ oddReflectRight_of_le hx)
        (fun x hx ↦ by rw [oddReflectRight_of_lt hx, neg_one_mul]) hg
    have hortho : ∀ m : ℕ,
        ∫ x in a..(2 * b - a),
          oddReflectRight b g x * Real.cos (m * π * (x - a) / ((2 * b - a) - a)) = 0 := by
      intro m
      rw [integral_mul_reflectRight hab (-1) (fun _ hx ↦ oddReflectRight_of_le hx)
        (fun x hx ↦ by rw [oddReflectRight_of_lt hx, neg_one_mul]) hg
        (F := fun x : ℝ ↦ Real.cos (m * π * (x - a) / ((2 * b - a) - a)))
        (Real.continuous_cos.comp (by fun_prop))]
      have hfold : ∀ y : ℝ,
          g y * (Real.cos (m * π * (y - a) / ((2 * b - a) - a)) +
              (-1) * Real.cos (m * π * ((2 * b - y) - a) / ((2 * b - a) - a))) =
            (1 - (-1 : ℝ) ^ m) *
              (g y * Real.cos (m * π * (y - a) / (2 * (b - a)))) := fun y ↦ by
        rw [neg_one_mul, ← sub_eq_add_neg, cos_sub_cos_reflect hab.ne m y]
        ring
      simp_rw [hfold, intervalIntegral.integral_const_mul]
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · simp [pow_mul]
      · have harg : ∀ y : ℝ,
            Real.cos (((2 * j + 1 : ℕ) : ℝ) * π * (y - a) / (2 * (b - a))) =
              cosHalfShift a b j y := fun y ↦ by
          rw [cosHalfShift_def]
          congr 1
          push_cast
          field_simp [hab.ne']
        simp_rw [harg, h j, mul_zero]
    have hzero := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (by linarith : b ≤ 2 * b - a))
      (TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hmem hortho)
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    rwa [Pi.zero_apply, oddReflectRight_of_le hxm.2] at hx
  · simp [Ioc_eq_empty_of_le (le_of_not_gt hab), Filter.EventuallyEq]

/-- **Completeness of the half-range shifted sine system.** A function `g` square integrable on
`(a, b]` satisfying

`∫ x in a..b, g x * sinHalfShift a b k x = 0` for every `k : ℕ`

vanishes almost everywhere on `(a, b]`. For `a < b`, extending `g` evenly about `b` onto
`(a, 2b - a]` causes even sine modes on `[a, 2b - a]` to cancel automatically and odd sine modes
`2k + 1` to reduce to `2 * ∫ x in a..b, g x * sinHalfShift a b k x = 0`; completeness of the
full sine system on `(a, 2b - a]` then yields the result. For `b ≤ a`, `(a, b]` is empty. -/
theorem ae_eq_zero_of_forall_integral_mul_sinHalfShift_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (h : ∀ k : ℕ, ∫ x in a..b, g x * sinHalfShift a b k x = 0) :
    g =ᵐ[volume.restrict (Ioc a b)] 0 := by
  by_cases hab : a < b
  · have hmem : MemLp (evenReflectRight b g) 2 (volume.restrict (Ioc a (2 * b - a))) :=
      memLp_reflectRight hab 1 (fun _ hx ↦ evenReflectRight_of_le hx)
        (fun x hx ↦ by rw [evenReflectRight_of_lt hx, one_mul]) hg
    have hortho : ∀ m : ℕ, 0 < m →
        ∫ x in a..(2 * b - a),
          evenReflectRight b g x * Real.sin (m * π * (x - a) / ((2 * b - a) - a)) = 0 := by
      intro m _
      rw [integral_mul_reflectRight hab 1 (fun _ hx ↦ evenReflectRight_of_le hx)
        (fun x hx ↦ by rw [evenReflectRight_of_lt hx, one_mul]) hg
        (F := fun x : ℝ ↦ Real.sin (m * π * (x - a) / ((2 * b - a) - a)))
        (Real.continuous_sin.comp (by fun_prop))]
      have hfold : ∀ y : ℝ,
          g y * (Real.sin (m * π * (y - a) / ((2 * b - a) - a)) +
              1 * Real.sin (m * π * ((2 * b - y) - a) / ((2 * b - a) - a))) =
            (1 - (-1 : ℝ) ^ m) *
              (g y * Real.sin (m * π * (y - a) / (2 * (b - a)))) := fun y ↦ by
        rw [one_mul, sin_add_sin_reflect hab.ne m y]
        ring
      simp_rw [hfold, intervalIntegral.integral_const_mul]
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · simp [pow_mul]
      · have harg : ∀ y : ℝ,
            Real.sin (((2 * j + 1 : ℕ) : ℝ) * π * (y - a) / (2 * (b - a))) =
              sinHalfShift a b j y := fun y ↦ by
          rw [sinHalfShift_def]
          congr 1
          push_cast
          field_simp [hab.ne']
        simp_rw [harg, h j, mul_zero]
    have : IsFiniteMeasure (volume.restrict (Ioc a (2 * b - a))) :=
      isFiniteMeasure_restrict.2 (by simp)
    have hzero := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (by linarith : b ≤ 2 * b - a))
      (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hmem.integrable one_le_two) hortho)
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    rwa [Pi.zero_apply, evenReflectRight_of_le hxm.2] at hx
  · simp [Ioc_eq_empty_of_le (le_of_not_gt hab), Filter.EventuallyEq]

end Completeness

section HilbertBasis

/-- Every normalized half-range shifted cosine mode belongs to
`L²(volume.restrict (Set.Ioc a b))`. -/
theorem memLp_cosHalfShift {a b : ℝ} (k : ℕ) :
    MemLp (fun x ↦ Real.sqrt (2 / (b - a)) * cosHalfShift a b k x) 2
      (volume.restrict (Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound (by fun_prop) |Real.sqrt (2 / (b - a))| (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_mul, cosHalfShift_def]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Every normalized half-range shifted sine mode belongs to `L²(volume.restrict (Set.Ioc a b))`. -/
theorem memLp_sinHalfShift {a b : ℝ} (k : ℕ) :
    MemLp (fun x ↦ Real.sqrt (2 / (b - a)) * sinHalfShift a b k x) 2
      (volume.restrict (Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound (by fun_prop) |Real.sqrt (2 / (b - a))| (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_mul, sinHalfShift_def]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- The `k`-th $L^2$-normalized half-range shifted cosine mode in
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))`, for `hab : a < b`. -/
noncomputable def cosHalfShiftLp {a b : ℝ} (_hab : a < b) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioc a b)) :=
  (memLp_cosHalfShift k).toLp (fun x ↦ Real.sqrt (2 / (b - a)) * cosHalfShift a b k x)

/-- Definitional expansion of `MeasureTheory.cosHalfShiftLp`. -/
theorem cosHalfShiftLp_def {a b : ℝ} (hab : a < b) (k : ℕ) :
    cosHalfShiftLp hab k =
      (memLp_cosHalfShift k).toLp (fun x ↦ Real.sqrt (2 / (b - a)) * cosHalfShift a b k x) :=
  rfl

/-- Almost-everywhere representative of `MeasureTheory.cosHalfShiftLp`. -/
theorem coeFn_cosHalfShiftLp {a b : ℝ} (hab : a < b) (k : ℕ) :
    ⇑(cosHalfShiftLp hab k) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ Real.sqrt (2 / (b - a)) * cosHalfShift a b k x :=
  (memLp_cosHalfShift k).coeFn_toLp

/-- The `k`-th $L^2$-normalized half-range shifted sine mode in
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))`, for `hab : a < b`. -/
noncomputable def sinHalfShiftLp {a b : ℝ} (_hab : a < b) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ioc a b)) :=
  (memLp_sinHalfShift k).toLp (fun x ↦ Real.sqrt (2 / (b - a)) * sinHalfShift a b k x)

/-- Definitional expansion of `MeasureTheory.sinHalfShiftLp`. -/
theorem sinHalfShiftLp_def {a b : ℝ} (hab : a < b) (k : ℕ) :
    sinHalfShiftLp hab k =
      (memLp_sinHalfShift k).toLp (fun x ↦ Real.sqrt (2 / (b - a)) * sinHalfShift a b k x) :=
  rfl

/-- Almost-everywhere representative of `MeasureTheory.sinHalfShiftLp`. -/
theorem coeFn_sinHalfShiftLp {a b : ℝ} (hab : a < b) (k : ℕ) :
    ⇑(sinHalfShiftLp hab k) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ Real.sqrt (2 / (b - a)) * sinHalfShift a b k x :=
  (memLp_sinHalfShift k).coeFn_toLp

/-- Helper computing inner products of `L²(a, b]` functions represented as
`x ↦ √(2 / (b - a)) * φ m x`. -/
private theorem inner_scaled_mode_eq {a b : ℝ} (hab : a < b)
    {u v : Lp ℝ 2 (volume.restrict (Ioc a b))} {φ ψ : ℝ → ℝ}
    (hu : ⇑u =ᵐ[volume.restrict (Ioc a b)] fun x ↦ Real.sqrt (2 / (b - a)) * φ x)
    (hv : ⇑v =ᵐ[volume.restrict (Ioc a b)] fun x ↦ Real.sqrt (2 / (b - a)) * ψ x) :
    ⟪u, v⟫_ℝ = (2 / (b - a)) * ∫ x in a..b, φ x * ψ x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hu, hv] with x hx1 hx2
  rw [RCLike.inner_apply, conj_trivial, hx1, hx2]
  linear_combination (φ x * ψ x) * Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)

/-- **Orthonormality of `MeasureTheory.cosHalfShiftLp`.** For `a < b`, the vectors
`MeasureTheory.cosHalfShiftLp hab k` (`k : ℕ`) form an orthonormal family in
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))`. -/
theorem orthonormal_cosHalfShiftLp {a b : ℝ} (hab : a < b) :
    Orthonormal ℝ (cosHalfShiftLp hab) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_scaled_mode_eq hab (coeFn_cosHalfShiftLp hab m) (coeFn_cosHalfShiftLp hab n),
    integral_cosHalfShift_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    field_simp [(sub_pos.mpr hab).ne']
  · simp [hmn]

/-- **Orthonormality of `MeasureTheory.sinHalfShiftLp`.** For `a < b`, the vectors
`MeasureTheory.sinHalfShiftLp hab k` (`k : ℕ`) form an orthonormal family in
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))`. -/
theorem orthonormal_sinHalfShiftLp {a b : ℝ} (hab : a < b) :
    Orthonormal ℝ (sinHalfShiftLp hab) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_scaled_mode_eq hab (coeFn_sinHalfShiftLp hab m) (coeFn_sinHalfShiftLp hab n),
    integral_sinHalfShift_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    field_simp [(sub_pos.mpr hab).ne']
  · simp [hmn]

/-- Helper expressing `⟪v, f⟫_ℝ` as `Real.sqrt (2 / (b - a)) * ∫ x in a..b, f x * φ x` when
`v =ᵐ fun x ↦ √(2 / (b - a)) * φ x`. -/
private theorem inner_eq_sqrt_mul_integral {a b : ℝ} (hab : a < b)
    {v : Lp ℝ 2 (volume.restrict (Ioc a b))} {φ : ℝ → ℝ}
    (hv : ⇑v =ᵐ[volume.restrict (Ioc a b)] fun x ↦ Real.sqrt (2 / (b - a)) * φ x)
    (f : Lp ℝ 2 (volume.restrict (Ioc a b))) :
    ⟪v, f⟫_ℝ = Real.sqrt (2 / (b - a)) * ∫ x in a..b, f x * φ x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hv] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]
  ring

/-- Helper extracting orthogonality of `f` to an `L²(a, b]` function represented as
`x ↦ √(2 / (b - a)) * φ x` into a vanishing interval integral. -/
private theorem integral_mul_eq_zero_of_mem_orthogonal {a b : ℝ} (hab : a < b)
    {v : Lp ℝ 2 (volume.restrict (Ioc a b))} {φ : ℝ → ℝ}
    (hv : ⇑v =ᵐ[volume.restrict (Ioc a b)] fun x ↦ Real.sqrt (2 / (b - a)) * φ x)
    {f : Lp ℝ 2 (volume.restrict (Ioc a b))} (hfv : ⟪v, f⟫_ℝ = 0) :
    ∫ x in a..b, f x * φ x = 0 := by
  rw [inner_eq_sqrt_mul_integral hab hv f] at hfv
  exact (mul_eq_zero.1 hfv).resolve_left
    (Real.sqrt_pos.2 (div_pos two_pos (sub_pos.mpr hab))).ne'

/-- The orthogonal complement of the span of `MeasureTheory.cosHalfShiftLp hab` in
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))` is trivial. -/
theorem orthogonal_span_range_cosHalfShiftLp_eq_bot {a b : ℝ} (hab : a < b) :
    (Submodule.span ℝ (Set.range (cosHalfShiftLp hab)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hzero := ae_eq_zero_of_forall_integral_mul_cosHalfShift_eq_zero (Lp.memLp f) fun k ↦
    integral_mul_eq_zero_of_mem_orthogonal hab (coeFn_cosHalfShiftLp hab k)
      ((Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩))
  exact Lp.ext (hzero.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- The orthogonal complement of the span of `MeasureTheory.sinHalfShiftLp hab` in
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))` is trivial. -/
theorem orthogonal_span_range_sinHalfShiftLp_eq_bot {a b : ℝ} (hab : a < b) :
    (Submodule.span ℝ (Set.range (sinHalfShiftLp hab)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hzero := ae_eq_zero_of_forall_integral_mul_sinHalfShift_eq_zero (Lp.memLp f) fun k ↦
    integral_mul_eq_zero_of_mem_orthogonal hab (coeFn_sinHalfShiftLp hab k)
      ((Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩))
  exact Lp.ext (hzero.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- **Half-range shifted cosine `HilbertBasis` on `(a, b]`.** For `hab : a < b`, the orthonormal
modes `MeasureTheory.cosHalfShiftLp hab k` form a `HilbertBasis` of
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))`. -/
noncomputable def cosHalfShiftBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioc a b))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cosHalfShiftLp hab)
    (orthogonal_span_range_cosHalfShiftLp_eq_bot hab)

/-- The `k`-th basis vector of `MeasureTheory.cosHalfShiftBasis hab` is
`MeasureTheory.cosHalfShiftLp hab k`. -/
@[simp, grind =]
theorem cosHalfShiftBasis_apply {a b : ℝ} (hab : a < b) (k : ℕ) :
    cosHalfShiftBasis hab k = cosHalfShiftLp hab k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- Almost-everywhere representative of the `k`-th vector of `MeasureTheory.cosHalfShiftBasis hab`.
-/
theorem coeFn_cosHalfShiftBasis {a b : ℝ} (hab : a < b) (k : ℕ) :
    ⇑(cosHalfShiftBasis hab k) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ Real.sqrt (2 / (b - a)) * cosHalfShift a b k x := by
  rw [cosHalfShiftBasis_apply]
  exact coeFn_cosHalfShiftLp hab k

/-- **Half-range shifted sine `HilbertBasis` on `(a, b]`.** For `hab : a < b`, the orthonormal
modes `MeasureTheory.sinHalfShiftLp hab k` form a `HilbertBasis` of
`Lp ℝ 2 (volume.restrict (Set.Ioc a b))`. -/
noncomputable def sinHalfShiftBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioc a b))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sinHalfShiftLp hab)
    (orthogonal_span_range_sinHalfShiftLp_eq_bot hab)

/-- The `k`-th basis vector of `MeasureTheory.sinHalfShiftBasis hab` is
`MeasureTheory.sinHalfShiftLp hab k`. -/
@[simp, grind =]
theorem sinHalfShiftBasis_apply {a b : ℝ} (hab : a < b) (k : ℕ) :
    sinHalfShiftBasis hab k = sinHalfShiftLp hab k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- Almost-everywhere representative of the `k`-th vector of `MeasureTheory.sinHalfShiftBasis hab`.
-/
theorem coeFn_sinHalfShiftBasis {a b : ℝ} (hab : a < b) (k : ℕ) :
    ⇑(sinHalfShiftBasis hab k) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ Real.sqrt (2 / (b - a)) * sinHalfShift a b k x := by
  rw [sinHalfShiftBasis_apply]
  exact coeFn_sinHalfShiftLp hab k

/-- Integral representation of the `k`-th expansion coefficient in
`MeasureTheory.cosHalfShiftBasis hab`. -/
theorem cosHalfShiftBasis_repr_eq_integral {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioc a b))) (k : ℕ) :
    (cosHalfShiftBasis hab).repr f k =
      Real.sqrt (2 / (b - a)) * ∫ x in a..b, f x * cosHalfShift a b k x := by
  rw [HilbertBasis.repr_apply_apply]
  exact inner_eq_sqrt_mul_integral hab (coeFn_cosHalfShiftBasis hab k) f

/-- Integral representation of the `k`-th expansion coefficient in
`MeasureTheory.sinHalfShiftBasis hab`. -/
theorem sinHalfShiftBasis_repr_eq_integral {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioc a b))) (k : ℕ) :
    (sinHalfShiftBasis hab).repr f k =
      Real.sqrt (2 / (b - a)) * ∫ x in a..b, f x * sinHalfShift a b k x := by
  rw [HilbertBasis.repr_apply_apply]
  exact inner_eq_sqrt_mul_integral hab (coeFn_sinHalfShiftBasis hab k) f

end HilbertBasis

section Antiderivatives

/-- **Volterra antiderivative of `MeasureTheory.cosHalfShift`.** For `a ≠ b`, integrating
`cosHalfShift a b k` from `a` to `x` yields
`((b - a) / (((k : ℝ) + 1 / 2) * π)) * sinHalfShift a b k x`. -/
theorem integral_cosHalfShift_eq {a b : ℝ} (hab : a ≠ b) (k : ℕ) (x : ℝ) :
    ∫ t in a..x, cosHalfShift a b k t =
      ((b - a) / (((k : ℝ) + 1 / 2) * π)) * sinHalfShift a b k x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hkpos : ((k : ℝ) + 1 / 2) * π ≠ 0 :=
    mul_ne_zero (by positivity) Real.pi_ne_zero
  let ω : ℝ := ((k : ℝ) + 1 / 2) * π / (b - a)
  let F : ℝ → ℝ := fun t ↦ ((b - a) / (((k : ℝ) + 1 / 2) * π)) * sinHalfShift a b k t
  have hderiv : ∀ t ∈ [[a, x]], HasDerivAt F (cosHalfShift a b k t) t := by
    intro t _
    have hinner : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    have hsin : HasDerivAt (fun s ↦ sinHalfShift a b k s) (Real.cos (ω * (t - a)) * ω) t := by
      have harg : (fun s ↦ sinHalfShift a b k s) = fun s ↦ Real.sin (ω * (s - a)) := by
        ext s
        simp only [sinHalfShift_def, ω]
        congr 1
        ring
      rw [harg]
      exact (Real.hasDerivAt_sin (ω * (t - a))).comp t hinner
    have hmul : HasDerivAt F
        (((b - a) / (((k : ℝ) + 1 / 2) * π)) * (Real.cos (ω * (t - a)) * ω)) t :=
      hsin.const_mul _
    convert hmul using 1
    rw [cosHalfShift_def]
    have hconst : ((b - a) / (((k : ℝ) + 1 / 2) * π)) * ω = 1 := by
      simp only [ω]
      field_simp [hba, hkpos]
    have harg : ω * (t - a) = ((k : ℝ) + 1 / 2) * π * (t - a) / (b - a) := by
      simp only [ω]
      ring
    rw [harg]
    calc
      Real.cos (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a))
        = Real.cos (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a)) * 1 := (mul_one _).symm
      _ = Real.cos (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a)) *
            (((b - a) / (((k : ℝ) + 1 / 2) * π)) * ω) := by rw [hconst]
      _ = ((b - a) / (((k : ℝ) + 1 / 2) * π)) *
            (Real.cos (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a)) * ω) := by ring
  have hint : IntervalIntegrable (cosHalfShift a b k) volume a x :=
    (continuous_cosHalfShift a b k).intervalIntegrable a x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFa : F a = 0 := by
    simp [F, sinHalfShift_def]
  rw [hFa, sub_zero]

/-- **Right-endpoint Volterra antiderivative of `MeasureTheory.sinHalfShift`.** For `a ≠ b`,
integrating
`sinHalfShift a b k` from `x` to `b` yields
`((b - a) / (((k : ℝ) + 1 / 2) * π)) * cosHalfShift a b k x`. -/
theorem integral_sinHalfShift_right_eq {a b : ℝ} (hab : a ≠ b) (k : ℕ) (x : ℝ) :
    ∫ t in x..b, sinHalfShift a b k t =
      ((b - a) / (((k : ℝ) + 1 / 2) * π)) * cosHalfShift a b k x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hkpos : ((k : ℝ) + 1 / 2) * π ≠ 0 :=
    mul_ne_zero (by positivity) Real.pi_ne_zero
  let ω : ℝ := ((k : ℝ) + 1 / 2) * π / (b - a)
  let F : ℝ → ℝ := fun t ↦ -(((b - a) / (((k : ℝ) + 1 / 2) * π)) * cosHalfShift a b k t)
  have hderiv : ∀ t ∈ [[x, b]], HasDerivAt F (sinHalfShift a b k t) t := by
    intro t _
    have hinner : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    have hcos : HasDerivAt (fun s ↦ cosHalfShift a b k s) (-Real.sin (ω * (t - a)) * ω) t := by
      have harg : (fun s ↦ cosHalfShift a b k s) = fun s ↦ Real.cos (ω * (s - a)) := by
        ext s
        simp only [cosHalfShift_def, ω]
        congr 1
        ring
      rw [harg]
      exact (Real.hasDerivAt_cos (ω * (t - a))).comp t hinner
    have hmul : HasDerivAt F
        (-(((b - a) / (((k : ℝ) + 1 / 2) * π)) * (-Real.sin (ω * (t - a)) * ω))) t :=
      (hcos.const_mul _).neg
    convert hmul using 1
    rw [sinHalfShift_def]
    have hconst : ((b - a) / (((k : ℝ) + 1 / 2) * π)) * ω = 1 := by
      simp only [ω]
      field_simp [hba, hkpos]
    have harg : ω * (t - a) = ((k : ℝ) + 1 / 2) * π * (t - a) / (b - a) := by
      simp only [ω]
      ring
    rw [harg]
    calc
      Real.sin (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a))
        = Real.sin (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a)) * 1 := (mul_one _).symm
      _ = Real.sin (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a)) *
            (((b - a) / (((k : ℝ) + 1 / 2) * π)) * ω) := by rw [hconst]
      _ = -(((b - a) / (((k : ℝ) + 1 / 2) * π)) *
            (-Real.sin (((k : ℝ) + 1 / 2) * π * (t - a) / (b - a)) * ω)) := by ring
  have hint : IntervalIntegrable (sinHalfShift a b k) volume x b :=
    (continuous_sinHalfShift a b k).intervalIntegrable x b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcosb : cosHalfShift a b k b = 0 := by
    rw [cosHalfShift_def]
    have harg : ((k : ℝ) + 1 / 2) * π * (b - a) / (b - a) = k * π + π / 2 := by
      field_simp [hba]
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring
  have hFb : F b = 0 := by simp [F, hcosb]
  rw [hFb, zero_sub, neg_neg]

end Antiderivatives

section Witnesses

/-- **Positive unit-interval witness (norm):** the fundamental half-range cosine mode on `(0, 1]`
has $L^2((0, 1])$ norm `1`. -/
theorem norm_cosHalfShiftLp_zero_unit :
    ‖cosHalfShiftLp zero_lt_one 0‖ = 1 :=
  (orthonormal_cosHalfShiftLp zero_lt_one).norm_eq_one 0

/-- **Positive unit-interval witness (orthogonality):** the modes `0` and `1` of
`MeasureTheory.cosHalfShiftLp` on `(0, 1]` are orthogonal. -/
theorem inner_cosHalfShiftLp_zero_one_unit :
    ⟪cosHalfShiftLp zero_lt_one 0, cosHalfShiftLp zero_lt_one 1⟫_ℝ = 0 :=
  (orthonormal_cosHalfShiftLp zero_lt_one).inner_eq_zero Nat.zero_ne_one

/-- **Positive unit-interval witness (Volterra integral):** integrating the fundamental
half-range cosine mode `cosHalfShift 0 1 0` over `[0, 1]` evaluates to `2 / π`. -/
theorem integral_cosHalfShift_zero_one_unit :
    ∫ t in (0 : ℝ)..1, cosHalfShift 0 1 0 t = 2 / π := by
  rw [integral_cosHalfShift_eq zero_ne_one]
  norm_num [sinHalfShift_def]
  rw [show (1 / 2 : ℝ) * π = π / 2 by ring, Real.sin_pi_div_two]
  ring

/-- **Negative sharpness witness:** omitting the fundamental mode `MeasureTheory.cosHalfShiftLp hab
0`
leaves a nontrivial orthogonal complement in `Lp ℝ 2 (volume.restrict (Set.Ioc a b))`. -/
theorem orthogonal_span_cosHalfShiftLp_succ_ne_bot {a b : ℝ} (hab : a < b) :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦ cosHalfShiftLp hab (k + 1)))ᗮ ≠ ⊥ := by
  intro hbot
  have hmem : cosHalfShiftLp hab 0 ∈
      (Submodule.span ℝ (Set.range fun k : ℕ ↦ cosHalfShiftLp hab (k + 1)))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨k, rfl⟩
      exact (orthonormal_cosHalfShiftLp hab).inner_eq_zero (Nat.zero_ne_add_one k)
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul r _ _ hx => rw [inner_smul_right, hx, mul_zero]
  rw [hbot, Submodule.mem_bot] at hmem
  have hnorm : ‖cosHalfShiftLp hab 0‖ = 1 := (orthonormal_cosHalfShiftLp hab).norm_eq_one 0
  rw [hmem, norm_zero] at hnorm
  exact zero_ne_one hnorm

end Witnesses

end MeasureTheory
