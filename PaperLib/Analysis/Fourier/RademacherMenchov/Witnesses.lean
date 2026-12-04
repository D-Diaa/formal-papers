/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RademacherMenchov.Convergence
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Positive and Sharpness Witnesses for the Rademacher–Menchov Theorem

This file provides two concrete witnesses illustrating the scope and sharpness of the
Rademacher–Menchov theory:

1. **Positive witness on `Set.Icc (0 : ℝ) 1`:** the `L²([0, 1])`-orthonormal Dirichlet sine system
   `sineIcc k x = √2 * Real.sin ((k + 1) * Real.pi * x)` with coefficients `c k = 1 / (k + 1)`
   satisfies `Summable (fun k ↦ Real.log (k + 2) ^ 2 * ‖c k‖ ^ 2)` while failing the linear-weight
   criterion `Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)`, so the series converges almost
   everywhere on `Set.Icc (0 : ℝ) 1`.
2. **Menchov sharpness witness on `ℤ × Bool`:** splitting `θ(t) = 1 - 2 * t` and
   `η(t) = 2 * √(t * (1 - t))` on `UnitAddCircle` in Fourier space defines an orthonormal sequence
   `menchovWitness` in `L²(ℤ × Bool, Measure.count)` whose dyadic maximal `L²` integral over
   `m ≤ 2 ^ K` with constant unit coefficients grows at least like
   `(1 / (8 * Real.pi ^ 2)) * (K + 1) ^ 2 * 2 ^ K` for every `K : ℕ`, ruling out any uniform
   constant independent of `K`.

## Main declarations

* `MeasureTheory.sineIcc`, `MeasureTheory.memLp_sineIcc`,
  `MeasureTheory.orthonormal_sineIcc_toLp`,
  `MeasureTheory.summable_log_sq_mul_inv_succ_sq`,
  `MeasureTheory.not_summable_nat_mul_inv_succ_sq`,
  `MeasureTheory.rademacherMenchov_ae_tendsto_sineIcc_inv_succ`.
* `MeasureTheory.sawtoothCircle`, `MeasureTheory.sawtoothCompCircle`,
  `MeasureTheory.menchovWitness`, `MeasureTheory.memLp_menchovWitness`,
  `MeasureTheory.orthonormal_menchovWitness`,
  `MeasureTheory.lintegral_dyadicMax_sq_menchovWitness_ge`,
  `MeasureTheory.not_exists_uniform_dyadicMax_sq_bound`.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace MeasureTheory

section PositiveWitness

/-- The `k`-th `L²([0, 1])`-normalized Dirichlet sine mode
`x ↦ √2 * sin ((k + 1) * π * x)`. -/
@[expose] noncomputable def sineIcc (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((k + 1 : ℕ) * Real.pi * x)

@[simp, grind =]
theorem sineIcc_apply (k : ℕ) (x : ℝ) :
    sineIcc k x = Real.sqrt 2 * Real.sin ((k + 1 : ℕ) * Real.pi * x) :=
  rfl

/-- Each mode `sineIcc k` lies in `L²(volume.restrict (Set.Icc 0 1))`. -/
theorem memLp_sineIcc (k : ℕ) : MemLp (sineIcc k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hcont : Continuous (sineIcc k) := by
    rw [show sineIcc k = fun x ↦ Real.sqrt 2 * Real.sin ((k + 1 : ℕ) * Real.pi * x) from
      funext (sineIcc_apply k)]
    fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt 2) (Eventually.of_forall fun x ↦ ?_)
  rw [sineIcc_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

private lemma integral_cos_int_mul_pi_zero_one {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (m * Real.pi * x) = 0 := by
  have hm' : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) hm' (a := 0) (b := 1)
  rw [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero,
    Real.sin_int_mul_pi, smul_zero] at h
  exact h

/-- The Dirichlet sine modes `sineIcc` form an orthonormal sequence in
`Lp ℝ 2 (volume.restrict (Set.Icc 0 1))`. -/
theorem orthonormal_sineIcc_toLp :
    Orthonormal ℝ (fun k : ℕ ↦ (memLp_sineIcc k).toLp (sineIcc k)) := by
  rw [orthonormal_toLp_iff]
  constructor
  · intro k
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ x : ℝ, ‖sineIcc k x‖ ^ 2 =
        1 - Real.cos (((2 * (k + 1) : ℕ) : ℤ) * Real.pi * x) := by
      intro x
      rw [sineIcc_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      have hcos : Real.cos (((2 * (k + 1) : ℕ) : ℤ) * Real.pi * x) =
          1 - 2 * Real.sin ((k + 1 : ℕ) * Real.pi * x) ^ 2 := by
        have harg : (((2 * (k + 1) : ℕ) : ℤ) : ℝ) * Real.pi * x =
            ((k + 1 : ℕ) * Real.pi * x) + ((k + 1 : ℕ) * Real.pi * x) := by
          push_cast
          ring
        rw [harg, Real.cos_add, ← sq, ← sq, Real.cos_sq']
        ring
      linarith
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ Real.cos (((2 * (k + 1) : ℕ) : ℤ) * Real.pi * x)) volume 0 1 :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one, integral_cos_int_mul_pi_zero_one (m := ((2 * (k + 1) : ℕ) : ℤ))
        (by omega), sub_zero]
  · intro j k hjk
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ x : ℝ, ⟪sineIcc j x, sineIcc k x⟫_ℝ =
        Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x) -
          Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
      intro x
      rw [RCLike.inner_apply', conj_trivial]
      simp only [sineIcc_apply]
      have hsq : Real.sqrt 2 * Real.sin ((j + 1 : ℕ) * Real.pi * x) *
          (Real.sqrt 2 * Real.sin ((k + 1 : ℕ) * Real.pi * x)) =
          2 * (Real.sin ((j + 1 : ℕ) * Real.pi * x) *
            Real.sin ((k + 1 : ℕ) * Real.pi * x)) := by
        calc
          Real.sqrt 2 * Real.sin ((j + 1 : ℕ) * Real.pi * x) *
              (Real.sqrt 2 * Real.sin ((k + 1 : ℕ) * Real.pi * x))
              = (Real.sqrt 2 * Real.sqrt 2) *
                  (Real.sin ((j + 1 : ℕ) * Real.pi * x) *
                    Real.sin ((k + 1 : ℕ) * Real.pi * x)) := by ring
          _ = 2 * (Real.sin ((j + 1 : ℕ) * Real.pi * x) *
                Real.sin ((k + 1 : ℕ) * Real.pi * x)) := by
            rw [Real.mul_self_sqrt zero_le_two]
      rw [hsq]
      have h1 := Real.cos_sub ((j + 1 : ℕ) * Real.pi * x) ((k + 1 : ℕ) * Real.pi * x)
      have h2 := Real.cos_add ((j + 1 : ℕ) * Real.pi * x) ((k + 1 : ℕ) * Real.pi * x)
      have hs1 : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x =
          (j + 1 : ℕ) * Real.pi * x - (k + 1 : ℕ) * Real.pi * x := by
        push_cast; ring
      have hs2 : (((j + k + 2 : ℕ) : ℤ) : ℝ) * Real.pi * x =
          (j + 1 : ℕ) * Real.pi * x + (k + 1 : ℕ) * Real.pi * x := by
        push_cast; ring
      rw [hs1, hs2, h1, h2]
      ring
    simp_rw [hpt]
    have hi1 : IntervalIntegrable
        (fun x : ℝ ↦ Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2,
      integral_cos_int_mul_pi_zero_one (m := (j : ℤ) - (k : ℤ)) (by omega),
      integral_cos_int_mul_pi_zero_one (m := ((j + k + 2 : ℕ) : ℤ)) (by omega), sub_zero]

/-- The coefficients `c k = 1 / (k + 1)` satisfy the Rademacher–Menchov logarithmic weight
summability condition `Summable (fun k ↦ Real.log (k + 2) ^ 2 * ‖1 / ((k : ℝ) + 1)‖ ^ 2)`. -/
theorem summable_log_sq_mul_inv_succ_sq :
    Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖1 / ((k : ℝ) + 1)‖ ^ 2 := by
  have hp : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have hs : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at hs
    refine hs.congr fun k ↦ ?_
    rw [one_div, ← Real.rpow_neg (by positivity)]
    push_cast
    rfl
  have hle : ∀ k : ℕ,
      Real.log ((k : ℝ) + 2) ^ 2 * ‖1 / ((k : ℝ) + 1)‖ ^ 2 ≤
        (16 * Real.sqrt 2) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro k
    have hx : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog := log_sq_le_of_pos hx (by positivity : (0 : ℝ) < 1 / 4)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow : ((k : ℝ) + 2) ^ (2 * (1 / 4 : ℝ)) ≤
        Real.sqrt 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have h2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        ((k : ℝ) + 2) ^ (2 * (1 / 4 : ℝ)) = ((k : ℝ) + 2) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ (2 * ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) := by gcongr
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow zero_le_two hk1.le
        _ = Real.sqrt 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hnorm : ‖1 / ((k : ℝ) + 1)‖ ^ 2 = ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_pow,
        ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_neg hk1.le]
      norm_num
    have hlog' : Real.log ((k : ℝ) + 2) ^ 2 ≤
        16 * Real.sqrt 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have h16 : (1 / (1 / 4 : ℝ)) ^ 2 = (16 : ℝ) := by norm_num
      rw [h16] at hlog
      calc
        Real.log ((k : ℝ) + 2) ^ 2 ≤ 16 * ((k : ℝ) + 2) ^ (2 * (1 / 4 : ℝ)) := hlog
        _ ≤ 16 * (Real.sqrt 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) := by gcongr
        _ = 16 * Real.sqrt 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
    rw [hnorm]
    calc
      Real.log ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ (-(2 : ℝ))
          ≤ (16 * Real.sqrt 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
        gcongr
      _ = (16 * Real.sqrt 2) * (((k : ℝ) + 1) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
        ring
      _ = (16 * Real.sqrt 2) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hk1]
        norm_num
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) hle (hp.mul_left _)

/-- **Separation of Hypotheses:** the sequence `c k = 1 / (k + 1)` does not satisfy the linear
weight summability hypothesis `Summable (fun k : ℕ ↦ (k : ℝ) * ‖1 / ((k : ℝ) + 1)‖ ^ 2)`. -/
theorem not_summable_nat_mul_inv_succ_sq :
    ¬ Summable fun k : ℕ ↦ (k : ℝ) * ‖1 / ((k : ℝ) + 1)‖ ^ 2 := by
  intro hs
  rw [← summable_nat_add_iff 1] at hs
  have hle : ∀ k : ℕ, (1 / 4 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * ‖1 / (((k + 1 : ℕ) : ℝ) + 1)‖ ^ 2 := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by linarith
    have hnorm : ‖1 / (((k + 1 : ℕ) : ℝ) + 1)‖ ^ 2 =
        1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_pow, one_div]
    rw [hnorm]
    calc
      (1 / 4 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))
          = ((k + 1 : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
        field_simp
        ring
      _ ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by ring
  have hharm : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) := by
    rw [← summable_nat_add_iff 1]
    have h4 := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hs
    have hmul := h4.mul_left (4 : ℝ)
    refine hmul.congr fun k ↦ ?_
    ring
  exact Real.not_summable_one_div_natCast hharm

/-- **Nontrivial Positive Witness (`c k = 1 / (k + 1)` on `Set.Icc 0 1`):**
the orthonormal sine series `∑ (1 / (k + 1)) * sineIcc k x` converges almost everywhere on
`Set.Icc (0 : ℝ) 1` even though `(k : ℝ) * ‖c k‖ ^ 2` diverges. -/
theorem rademacherMenchov_ae_tendsto_sineIcc_inv_succ :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∃ L : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) * sineIcc k x)
        atTop (𝓝 L) := by
  have hae_repr : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ k : ℕ, ((memLp_sineIcc k).toLp (sineIcc k) : ℝ → ℝ) x = sineIcc k x :=
    ae_all_iff.mpr fun k ↦ (memLp_sineIcc k).coeFn_toLp
  have hconv :=
    rademacherMenchov_ae_tendsto orthonormal_sineIcc_toLp summable_log_sq_mul_inv_succ_sq
  filter_upwards [hconv, hae_repr] with x ⟨L, hL⟩ hrepr
  refine ⟨L, ?_⟩
  have hfun :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) * sineIcc k x) =
        fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          (1 / ((k : ℝ) + 1)) * ((memLp_sineIcc k).toLp (sineIcc k) : ℝ → ℝ) x := by
    ext N
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrepr k]
  rwa [hfun]

end PositiveWitness

section SharpnessWitness

/-- Periodic sawtooth function `t ↦ 1 - 2 * t` on `(0, 1]` lifted to `UnitAddCircle`. -/
@[expose] noncomputable def sawtoothCircle : UnitAddCircle → ℂ :=
  AddCircle.liftIoc 1 0 fun t ↦ ((1 - 2 * t : ℝ) : ℂ)

@[simp, grind =]
theorem sawtoothCircle_apply (x : UnitAddCircle) :
    sawtoothCircle x = AddCircle.liftIoc 1 0 (fun t : ℝ ↦ ((1 - 2 * t : ℝ) : ℂ)) x :=
  rfl

/-- Orthogonal complement profile `t ↦ 2 * √(t * (1 - t))` on `(0, 1]` lifted to
`UnitAddCircle`. -/
@[expose] noncomputable def sawtoothCompCircle : UnitAddCircle → ℂ :=
  AddCircle.liftIoc 1 0 fun t ↦ ((2 * Real.sqrt (t * (1 - t)) : ℝ) : ℂ)

@[simp, grind =]
theorem sawtoothCompCircle_apply (x : UnitAddCircle) :
    sawtoothCompCircle x =
      AddCircle.liftIoc 1 0 (fun t : ℝ ↦ ((2 * Real.sqrt (t * (1 - t)) : ℝ) : ℂ)) x :=
  rfl

private lemma memLp_sawtoothCircle :
    MemLp sawtoothCircle 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  refine (MemLp.memLp_liftIoc ?_).haarAddCircle
  have hcont : Continuous (fun t : ℝ ↦ ((1 - 2 * t : ℝ) : ℂ)) := by fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [zero_add] at ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

private lemma memLp_sawtoothCompCircle :
    MemLp sawtoothCompCircle 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  refine (MemLp.memLp_liftIoc ?_).haarAddCircle
  have hcont : Continuous (fun t : ℝ ↦ ((2 * Real.sqrt (t * (1 - t)) : ℝ) : ℂ)) := by fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [zero_add] at ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hprod : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
  have hsq : (2 * Real.sqrt (t * (1 - t))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod]
    nlinarith [sq_nonneg (1 - 2 * t)]
  constructor
  · linarith [Real.sqrt_nonneg (t * (1 - t))]
  · exact (abs_le_of_sq_le_sq' hsq zero_le_one).2

private lemma sawtooth_unit_identity (x : UnitAddCircle) :
    conj (sawtoothCircle x) * sawtoothCircle x +
      conj (sawtoothCompCircle x) * sawtoothCompCircle x = 1 := by
  have hx : x = ((AddCircle.equivIoc 1 0 x : ℝ) : UnitAddCircle) := AddCircle.coe_equivIoc.symm
  have hmem := (AddCircle.equivIoc 1 0 x).2
  set t : ℝ := (AddCircle.equivIoc 1 0 x : ℝ)
  have h1 : sawtoothCircle x = ((1 - 2 * t : ℝ) : ℂ) := by
    nth_rw 1 [hx]
    rw [sawtoothCircle_apply, AddCircle.liftIoc_coe_apply hmem]
  have h2 : sawtoothCompCircle x = ((2 * Real.sqrt (t * (1 - t)) : ℝ) : ℂ) := by
    nth_rw 1 [hx]
    rw [sawtoothCompCircle_apply, AddCircle.liftIoc_coe_apply hmem]
  rw [h1, h2, Complex.conj_ofReal, Complex.conj_ofReal]
  norm_cast
  rw [zero_add] at hmem
  have hprod : 0 ≤ t * (1 - t) := mul_nonneg hmem.1.le (sub_nonneg.mpr hmem.2)
  calc
    (1 - 2 * t) * (1 - 2 * t) + 2 * Real.sqrt (t * (1 - t)) * (2 * Real.sqrt (t * (1 - t)))
        = (1 - 2 * t) ^ 2 + 4 * (Real.sqrt (t * (1 - t)) ^ 2) := by ring
    _ = (1 - 2 * t) ^ 2 + 4 * (t * (1 - t)) := by rw [Real.sq_sqrt hprod]
    _ = 1 := by ring

private lemma memLp_sawtoothMulFourier (k : ℕ) :
    MemLp (fun x ↦ sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) 2
      (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  memLp_sawtoothCircle.of_le
    (memLp_sawtoothCircle.aestronglyMeasurable.mul
      (fourier (T := (1 : ℝ)) (k : ℤ)).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, show ‖fourier (T := (1 : ℝ)) (k : ℤ) x‖ = 1 from Circle.norm_coe _,
        mul_one])

private lemma memLp_sawtoothCompMulFourier (k : ℕ) :
    MemLp (fun x ↦ sawtoothCompCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) 2
      (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  memLp_sawtoothCompCircle.of_le
    (memLp_sawtoothCompCircle.aestronglyMeasurable.mul
      (fourier (T := (1 : ℝ)) (k : ℤ)).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, show ‖fourier (T := (1 : ℝ)) (k : ℤ) x‖ = 1 from Circle.norm_coe _,
        mul_one])

/-- Menchov-type orthonormal kernel sequence on `ℤ × Bool` equipped with counting measure. -/
@[expose] noncomputable def menchovWitness (k : ℕ) : ℤ × Bool → ℂ
  | (n, false) => fourierCoeff (fun x ↦ sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) n
  | (n, true) =>
    fourierCoeff (fun x ↦ sawtoothCompCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) n

@[simp, grind =]
theorem menchovWitness_false (k : ℕ) (n : ℤ) :
    menchovWitness k (n, false) =
      fourierCoeff (fun x ↦ sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) n :=
  rfl

@[simp, grind =]
theorem menchovWitness_true (k : ℕ) (n : ℤ) :
    menchovWitness k (n, true) =
      fourierCoeff (fun x ↦ sawtoothCompCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) n :=
  rfl

private lemma fourierCoeff_sawtoothCircle {r : ℤ} (hr : r ≠ 0) :
    fourierCoeff sawtoothCircle r = -Complex.I / ((Real.pi : ℂ) * r) := by
  rw [show sawtoothCircle = AddCircle.liftIoc 1 0 (fun t : ℝ ↦ ((1 - 2 * t : ℝ) : ℂ)) from
      funext sawtoothCircle_apply, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul, smul_eq_mul]
  let c : ℂ := -2 * Real.pi * Complex.I * r
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hr)
  let u : ℝ → ℂ := fun t ↦ ((1 - 2 * t : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun _ ↦ (-2 : ℂ)
  let v : ℝ → ℂ := fun t ↦ Complex.exp (c * t) / c
  let v' : ℝ → ℂ := fun t ↦ Complex.exp (c * t)
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
    intro t _
    have hd := (hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_id' t).ofReal_comp.const_mul (2 : ℂ))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [u]
      push_cast
      rfl
    · simp [u']
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t :=
      ((hasDerivAt_id' t).ofReal_comp.const_mul c).congr_deriv (by simp)
    have h2 := (Complex.hasDerivAt_exp (c * t)).comp t h1
    simpa only [v, v', Function.comp_def, mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hu_int : IntervalIntegrable u' volume 0 1 := continuous_const.intervalIntegrable _ _
  have hv_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
  have he1 : Complex.exp c = 1 := by
    have harg : c = ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hv_int_val : ∫ x in (0 : ℝ)..1, u' x * v x = 0 := by
    have hconst : ∫ x in (0 : ℝ)..1, u' x * v x =
        ((-2 : ℂ) / c) * ∫ x in (0 : ℝ)..1, Complex.exp (c * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [u', v]
      ring
    have hexp : ∫ x in (0 : ℝ)..1, Complex.exp (c * x) = 0 := by
      rw [integral_exp_mul_complex hc]
      simp [he1]
    rw [hconst, hexp, mul_zero]
  refine Eq.trans (b := ∫ x in (0 : ℝ)..1, u x * v' x) ?_ ?_
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply]
    dsimp only [u, v', c]
    push_cast
    simp only [zero_add, sub_zero, div_one]
    ring_nf
  · rw [hibp, hv_int_val, sub_zero]
    dsimp only [u, v]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero, he1]
    dsimp only [c]
    have hpi : (Real.pi : ℂ) * r ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Int.cast_ne_zero.mpr hr)
    push_cast
    field_simp
    rw [Complex.I_sq]
    norm_num

private def sumIntEquivIntBool : ℤ ⊕ ℤ ≃ ℤ × Bool where
  toFun
    | Sum.inl n => (n, false)
    | Sum.inr n => (n, true)
  invFun
    | (n, false) => Sum.inl n
    | (n, true) => Sum.inr n
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨n, b⟩; cases b <;> rfl

private lemma summable_prod_bool {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ℤ × Bool → E}
    (h0 : Summable fun n : ℤ ↦ f (n, false))
    (h1 : Summable fun n : ℤ ↦ f (n, true)) :
    Summable f := by
  rw [← sumIntEquivIntBool.summable_iff]
  exact Summable.sum _ h0 h1

private lemma tsum_prod_bool {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T2Space E] {f : ℤ × Bool → E}
    (h0 : Summable fun n : ℤ ↦ f (n, false))
    (h1 : Summable fun n : ℤ ↦ f (n, true)) :
    ∑' p : ℤ × Bool, f p = (∑' n : ℤ, f (n, false)) + ∑' n : ℤ, f (n, true) := by
  rw [← sumIntEquivIntBool.tsum_eq]
  exact Summable.tsum_sum h0 h1

/-- Each Menchov witness sequence belongs to `L²(ℤ × Bool, Measure.count)`. -/
theorem memLp_menchovWitness (k : ℕ) :
    MemLp (menchovWitness k) 2 (Measure.count : Measure (ℤ × Bool)) := by
  let u := (memLp_sawtoothMulFourier k).toLp
    (fun x ↦ sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x)
  let v := (memLp_sawtoothCompMulFourier k).toLp
    (fun x ↦ sawtoothCompCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x)
  have hu_repr : ∀ n : ℤ, fourierBasis.repr u n = menchovWitness k (n, false) := by
    intro n
    rw [fourierBasis_repr, menchovWitness_false]
    exact congrFun (fourierCoeff_congr_ae (memLp_sawtoothMulFourier k).coeFn_toLp) n
  have hv_repr : ∀ n : ℤ, fourierBasis.repr v n = menchovWitness k (n, true) := by
    intro n
    rw [fourierBasis_repr, menchovWitness_true]
    exact congrFun (fourierCoeff_congr_ae (memLp_sawtoothCompMulFourier k).coeFn_toLp) n
  have hsu : Summable fun n : ℤ ↦ ‖menchovWitness k (n, false)‖ ^ 2 := by
    have hs := (lp.memℓp (fourierBasis.repr u)).summable zero_lt_two
    refine hs.congr fun n ↦ ?_
    simp only [← hu_repr n]
    norm_cast
  have hsv : Summable fun n : ℤ ↦ ‖menchovWitness k (n, true)‖ ^ 2 := by
    have hs := (lp.memℓp (fourierBasis.repr v)).summable zero_lt_two
    refine hs.congr fun n ↦ ?_
    simp only [← hv_repr n]
    norm_cast
  have hsum_all : Summable fun p : ℤ × Bool ↦ ‖menchovWitness k p‖ ^ 2 :=
    summable_prod_bool hsu hsv
  rw [memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_count]
  have hof : (∑' p : ℤ × Bool, ‖‖menchovWitness k p‖ ^ 2‖ₑ) =
      ENNReal.ofReal (∑' p : ℤ × Bool, ‖menchovWitness k p‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_all]
    refine tsum_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hof]
  exact ENNReal.ofReal_lt_top

/-- The Menchov kernel sequence `menchovWitness` embeds as an orthonormal sequence in
`Lp ℂ 2 (Measure.count : Measure (ℤ × Bool))`. -/
theorem orthonormal_menchovWitness :
    Orthonormal ℂ (fun k : ℕ ↦ (memLp_menchovWitness k).toLp (menchovWitness k)) := by
  rw [orthonormal_toLp_iff]
  have hinner : ∀ j k : ℕ,
      ∫ p : ℤ × Bool, ⟪menchovWitness j p, menchovWitness k p⟫_ℂ ∂Measure.count =
        if j = k then (1 : ℂ) else 0 := by
    intro j k
    let u : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := fun i ↦
      (memLp_sawtoothMulFourier i).toLp
        (fun x ↦ sawtoothCircle x * fourier (T := (1 : ℝ)) (i : ℤ) x)
    let v : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := fun i ↦
      (memLp_sawtoothCompMulFourier i).toLp
        (fun x ↦ sawtoothCompCircle x * fourier (T := (1 : ℝ)) (i : ℤ) x)
    have hu_repr : ∀ i : ℕ, ∀ n : ℤ,
        fourierBasis.repr (u i) n = menchovWitness i (n, false) := by
      intro i n
      rw [fourierBasis_repr, menchovWitness_false]
      exact congrFun (fourierCoeff_congr_ae (memLp_sawtoothMulFourier i).coeFn_toLp) n
    have hv_repr : ∀ i : ℕ, ∀ n : ℤ,
        fourierBasis.repr (v i) n = menchovWitness i (n, true) := by
      intro i n
      rw [fourierBasis_repr, menchovWitness_true]
      exact congrFun (fourierCoeff_congr_ae (memLp_sawtoothCompMulFourier i).coeFn_toLp) n
    have hsu_sum :
        Summable fun n : ℤ ↦ ⟪menchovWitness j (n, false), menchovWitness k (n, false)⟫_ℂ := by
      have h1 : Summable fun n : ℤ ↦ ⟪fourierBasis.repr (u j) n, fourierBasis.repr (u k) n⟫_ℂ :=
        lp.summable_inner (fourierBasis.repr (u j)) (fourierBasis.repr (u k))
      exact h1.congr fun n ↦ by rw [hu_repr j n, hu_repr k n]
    have hsv_sum :
        Summable fun n : ℤ ↦ ⟪menchovWitness j (n, true), menchovWitness k (n, true)⟫_ℂ := by
      have h1 : Summable fun n : ℤ ↦ ⟪fourierBasis.repr (v j) n, fourierBasis.repr (v k) n⟫_ℂ :=
        lp.summable_inner (fourierBasis.repr (v j)) (fourierBasis.repr (v k))
      exact h1.congr fun n ↦ by rw [hv_repr j n, hv_repr k n]
    have hint_eq :
        ∫ p : ℤ × Bool, ⟪menchovWitness j p, menchovWitness k p⟫_ℂ ∂Measure.count =
          ∑' p : ℤ × Bool, ⟪menchovWitness j p, menchovWitness k p⟫_ℂ := by
      have hint_count : Integrable (fun p : ℤ × Bool ↦
          ⟪menchovWitness j p, menchovWitness k p⟫_ℂ) Measure.count := by
        refine (L2.integrable_inner ((memLp_menchovWitness j).toLp (menchovWitness j))
          ((memLp_menchovWitness k).toLp (menchovWitness k))).congr ?_
        filter_upwards [(memLp_menchovWitness j).coeFn_toLp,
          (memLp_menchovWitness k).coeFn_toLp] with p hj hk
        rw [hj, hk]
      rw [integral_countable hint_count]
      refine tsum_congr fun p ↦ ?_
      simp [measureReal_def]
    have hu_inner :
        (∑' n : ℤ, ⟪menchovWitness j (n, false), menchovWitness k (n, false)⟫_ℂ) =
          ⟪u j, u k⟫_ℂ := by
      have h1 : (∑' n : ℤ, ⟪fourierBasis.repr (u j) n, fourierBasis.repr (u k) n⟫_ℂ) =
          ⟪fourierBasis.repr (u j), fourierBasis.repr (u k)⟫_ℂ :=
        (lp.inner_eq_tsum (fourierBasis.repr (u j)) (fourierBasis.repr (u k))).symm
      rw [fourierBasis.repr.inner_map_map] at h1
      simpa only [hu_repr] using h1
    have hv_inner :
        (∑' n : ℤ, ⟪menchovWitness j (n, true), menchovWitness k (n, true)⟫_ℂ) =
          ⟪v j, v k⟫_ℂ := by
      have h1 : (∑' n : ℤ, ⟪fourierBasis.repr (v j) n, fourierBasis.repr (v k) n⟫_ℂ) =
          ⟪fourierBasis.repr (v j), fourierBasis.repr (v k)⟫_ℂ :=
        (lp.inner_eq_tsum (fourierBasis.repr (v j)) (fourierBasis.repr (v k))).symm
      rw [fourierBasis.repr.inner_map_map] at h1
      simpa only [hv_repr] using h1
    have huv_sum : ⟪u j, u k⟫_ℂ + ⟪v j, v k⟫_ℂ =
        ⟪fourierLp (T := (1 : ℝ)) 2 (j : ℤ), fourierLp (T := (1 : ℝ)) 2 (k : ℤ)⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def, L2.inner_def]
      have hu_ae :
          (fun x ↦ ⟪u j x, u k x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun x ↦ conj (sawtoothCircle x * fourier (T := (1 : ℝ)) (j : ℤ) x) *
              (sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) := by
        filter_upwards [(memLp_sawtoothMulFourier j).coeFn_toLp,
          (memLp_sawtoothMulFourier k).coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      have hv_ae :
          (fun x ↦ ⟪v j x, v k x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun x ↦ conj (sawtoothCompCircle x * fourier (T := (1 : ℝ)) (j : ℤ) x) *
              (sawtoothCompCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) := by
        filter_upwards [(memLp_sawtoothCompMulFourier j).coeFn_toLp,
          (memLp_sawtoothCompMulFourier k).coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      have hf_ae :
          (fun x ↦ ⟪fourierLp (T := (1 : ℝ)) 2 (j : ℤ) x,
              fourierLp (T := (1 : ℝ)) 2 (k : ℤ) x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun x ↦ conj (fourier (T := (1 : ℝ)) (j : ℤ) x) *
              fourier (T := (1 : ℝ)) (k : ℤ) x := by
        filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 (j : ℤ),
          coeFn_fourierLp (T := (1 : ℝ)) 2 (k : ℤ)] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae hu_ae, integral_congr_ae hv_ae, integral_congr_ae hf_ae,
        ← integral_add ((L2.integrable_inner (u j) (u k)).congr hu_ae)
          ((L2.integrable_inner (v j) (v k)).congr hv_ae)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hid := sawtooth_unit_identity x
      calc
        conj (sawtoothCircle x * fourier (j : ℤ) x) * (sawtoothCircle x * fourier (k : ℤ) x) +
            conj (sawtoothCompCircle x * fourier (j : ℤ) x) *
              (sawtoothCompCircle x * fourier (k : ℤ) x)
            = (conj (sawtoothCircle x) * sawtoothCircle x +
                conj (sawtoothCompCircle x) * sawtoothCompCircle x) *
                (conj (fourier (j : ℤ) x) * fourier (k : ℤ) x) := by
          simp only [map_mul]
          ring
        _ = conj (fourier (j : ℤ) x) * fourier (k : ℤ) x := by rw [hid, one_mul]
    rw [hint_eq, tsum_prod_bool hsu_sum hsv_sum, hu_inner, hv_inner, huv_sum]
    have hortho := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) (j : ℤ) (k : ℤ)
    simp only [Nat.cast_inj] at hortho
    exact hortho
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hkk := congrArg (RCLike.re (K := ℂ)) (hinner k k)
    simp only [↓reduceIte, RCLike.one_re] at hkk
    have hint : Integrable (fun p : ℤ × Bool ↦
        ⟪menchovWitness k p, menchovWitness k p⟫_ℂ) Measure.count := by
      refine (L2.integrable_inner ((memLp_menchovWitness k).toLp (menchovWitness k))
        ((memLp_menchovWitness k).toLp (menchovWitness k))).congr ?_
      filter_upwards [(memLp_menchovWitness k).coeFn_toLp] with p hp
      rw [hp]
    have hre : RCLike.re (∫ p : ℤ × Bool,
        ⟪menchovWitness k p, menchovWitness k p⟫_ℂ ∂Measure.count) =
        ∫ p : ℤ × Bool, ‖menchovWitness k p‖ ^ 2 ∂Measure.count := by
      rw [← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.reCLM hint]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp [inner_self_eq_norm_sq_to_K]
      norm_cast
    linarith
  · simpa [hjk] using hinner j k

private lemma harmonic_dyadic_lower_bound : ∀ j : ℕ,
    ((j : ℝ) + 2) / 2 ≤ ∑ r ∈ (Finset.Ico 1 (2 ^ j + 1) : Finset ℕ), (1 / (r : ℝ)) := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hle1 : 1 ≤ 2 ^ j + 1 := Nat.le_add_left 1 (2 ^ j)
    have hle2 : 2 ^ j + 1 ≤ 2 ^ (j + 1) + 1 :=
      Nat.add_le_add_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) 1
    rw [← Finset.sum_Ico_consecutive (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ)) hle1 hle2]
    have hblock : (1 / 2 : ℝ) ≤
        ∑ r ∈ (Finset.Ico (2 ^ j + 1) (2 ^ (j + 1) + 1) : Finset ℕ), (1 / (r : ℝ)) := by
      have hterm : ∀ r ∈ (Finset.Ico (2 ^ j + 1) (2 ^ (j + 1) + 1) : Finset ℕ),
          (1 / ((2 ^ (j + 1) : ℕ) : ℝ)) ≤ 1 / (r : ℝ) := by
        intro r hr
        have hr1 : 1 ≤ r := le_trans (Nat.le_add_left 1 (2 ^ j)) (Finset.mem_Ico.mp hr).1
        have hpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr1)
        exact one_div_le_one_div_of_le hpos
          (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2)
      calc
        (1 / 2 : ℝ) = ((2 ^ j : ℕ) : ℝ) * (1 / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
          push_cast
          rw [pow_succ]
          field_simp
        _ = ∑ _ ∈ (Finset.Ico (2 ^ j + 1) (2 ^ (j + 1) + 1) : Finset ℕ),
              (1 / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 2
          rw [pow_succ]
          omega
        _ ≤ ∑ r ∈ (Finset.Ico (2 ^ j + 1) (2 ^ (j + 1) + 1) : Finset ℕ), (1 / (r : ℝ)) :=
          Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma menchovWitness_false_eq_shift (k n : ℕ) (hkn : k < n) :
    menchovWitness k ((n : ℤ), false) = -Complex.I / ((Real.pi : ℂ) * ((n - k : ℕ) : ℂ)) := by
  rw [menchovWitness_false]
  have hfc :
      fourierCoeff (fun x ↦ sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x) (n : ℤ) =
        fourierCoeff sawtoothCircle ((n : ℤ) - k) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeff_eq_intervalIntegral _ _ 0]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [smul_eq_mul]
    calc
      fourier (T := (1 : ℝ)) (-(n : ℤ)) x *
          (sawtoothCircle x * fourier (T := (1 : ℝ)) (k : ℤ) x)
          = (fourier (T := (1 : ℝ)) (-(n : ℤ)) x * fourier (T := (1 : ℝ)) (k : ℤ) x) *
              sawtoothCircle x := by ring
      _ = fourier (T := (1 : ℝ)) (-(n : ℤ) + k) x * sawtoothCircle x := by rw [← fourier_add]
      _ = fourier (T := (1 : ℝ)) (-((n : ℤ) - k)) x * sawtoothCircle x := by
        rw [show -(n : ℤ) + (k : ℤ) = -((n : ℤ) - (k : ℤ)) by ring]
  have hne : ((n : ℤ) - k) ≠ 0 := by omega
  rw [hfc, fourierCoeff_sawtoothCircle hne]
  congr 2
  exact_mod_cast (Int.ofNat_sub hkn.le).symm

private lemma menchovWitness_toLp_apply (k : ℕ) (p : ℤ × Bool) :
    ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) p = menchovWitness k p := by
  by_contra hne
  have hzero :
      (Measure.count : Measure (ℤ × Bool))
        {q | ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) q ≠
          menchovWitness k q} = 0 :=
    ae_iff.mp (memLp_menchovWitness k).coeFn_toLp
  have hle : (Measure.count : Measure (ℤ × Bool)) {p} ≤ 0 := by
    rw [← hzero]
    exact measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [Measure.count_singleton] at hle
  exact absurd hle (by simp)

private lemma menchovWitness_partialSum_enorm (n : ℕ) :
    ENNReal.ofReal ((1 / Real.pi) * ∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ))) =
      ‖∑ k ∈ Finset.range n, (1 : ℂ) *
        ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) ((n : ℤ), false)‖ₑ := by
  have hsum :
      (∑ k ∈ Finset.range n, (1 : ℂ) *
        ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) ((n : ℤ), false)) =
        (-Complex.I / (Real.pi : ℂ)) *
          ((∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ)) : ℝ) : ℂ) := by
    have h1 :
        (∑ k ∈ Finset.range n, (1 : ℂ) *
          ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
            ((n : ℤ), false)) =
          ∑ k ∈ Finset.range n, (-Complex.I / ((Real.pi : ℂ) * ((n - k : ℕ) : ℂ))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [one_mul, menchovWitness_toLp_apply k _,
        menchovWitness_false_eq_shift k n (Finset.mem_range.mp hk)]
    rw [h1]
    have hflip :
        (∑ k ∈ Finset.range n, (-Complex.I / ((Real.pi : ℂ) * ((n - k : ℕ) : ℂ)))) =
          ∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (-Complex.I / ((Real.pi : ℂ) * (r : ℂ))) := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico]
        have hkn := Finset.mem_range.mp hk
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1' := Finset.mem_range.mp hk₁
        have h2' := Finset.mem_range.mp hk₂
        omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        refine ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    rw [hflip, Complex.ofReal_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    ring
  rw [hsum, eNorm_mul, ← ofReal_norm, ← ofReal_norm]
  have hn1 : ‖(-Complex.I / (Real.pi : ℂ))‖ = 1 / Real.pi := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hn2 : ‖((∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ)) : ℝ) : ℂ)‖ =
      ∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hn1, hn2, ENNReal.ofReal_mul (by positivity)]

/-- **Sharpness of `(K + 1) ^ 2` in `lintegral_dyadicMax_sq_le`:**
for the orthonormal Menchov sequence on `(ℤ × Bool, Measure.count)` and constant unit coefficients
`c = 1`, the maximal partial-sum `L²` integral over `m ≤ 2 ^ K` is bounded below by
`(1 / (8 * π ^ 2)) * (K + 1) ^ 2 * 2 ^ K` for every `K : ℕ`. -/
theorem lintegral_dyadicMax_sq_menchovWitness_ge (K : ℕ) :
    ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * ((K : ℝ) + 1) ^ 2 * (2 ^ K : ℝ)) ≤
      ∫⁻ p, (⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.range m,
        (1 : ℂ) * ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) p‖ₑ) ^ 2
        ∂(Measure.count : Measure (ℤ × Bool)) := by
  rw [lintegral_count]
  rcases K with rfl | K
  · have hpt := menchovWitness_partialSum_enorm 1
    have hle1 :
        ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 ^ 0 : ℝ)) ≤
          (⨆ m ≤ 2 ^ 0, ‖∑ k ∈ Finset.range m, (1 : ℂ) *
            ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
              ((1 : ℤ), false)‖ₑ) ^ 2 := by
      have hterm :
          ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 ^ 0 : ℝ)) ≤
            ‖∑ k ∈ Finset.range 1, (1 : ℂ) *
              ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
                ((1 : ℤ), false)‖ₑ ^ 2 := by
        have hpt' : ENNReal.ofReal ((1 / Real.pi) *
            ∑ r ∈ (Finset.Ico 1 (1 + 1) : Finset ℕ), (1 / (r : ℝ))) =
            ‖∑ k ∈ Finset.range 1, (1 : ℂ) *
              ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
                ((1 : ℤ), false)‖ₑ := by
          simpa using hpt
        rw [← hpt']
        have hsum1 : ∑ r ∈ (Finset.Ico 1 (1 + 1) : Finset ℕ), (1 / (r : ℝ)) = 1 := by norm_num
        rw [hsum1, mul_one, ← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h8 : (1 / (8 * Real.pi ^ 2)) * ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 ^ 0 : ℝ) =
            (1 / 8 : ℝ) * (1 / Real.pi) ^ 2 := by
          push_cast
          ring
        rw [h8]
        nlinarith [sq_nonneg (1 / Real.pi)]
      exact hterm.trans (pow_le_pow_left' (le_iSup₂ (f := fun m (_ : m ≤ 2 ^ 0) ↦
        ‖∑ k ∈ Finset.range m, (1 : ℂ) *
          ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
            ((1 : ℤ), false)‖ₑ) 1 le_rfl) 2)
    exact hle1.trans (le_tsum (fun p : ℤ × Bool ↦ (⨆ m ≤ 2 ^ 0, ‖∑ k ∈ Finset.range m,
      (1 : ℂ) * ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) p‖ₑ) ^ 2)
      ((1 : ℤ), false))
  · let S : Finset (ℤ × Bool) :=
      (Finset.Ico (2 ^ K) (2 ^ (K + 1))).map
        ⟨fun n : ℕ ↦ ((n : ℤ), false), fun _ _ h ↦ by simpa using h⟩
    have hcard : S.card = 2 ^ K := by
      rw [Finset.card_map, Nat.card_Ico, pow_succ]
      omega
    have hterm : ∀ p ∈ S,
        ENNReal.ofReal ((((K : ℝ) + 2) / (2 * Real.pi)) ^ 2) ≤
          (⨆ m ≤ 2 ^ (K + 1), ‖∑ k ∈ Finset.range m, (1 : ℂ) *
            ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) p‖ₑ) ^ 2 := by
      intro p hp
      rw [Finset.mem_map] at hp
      rcases hp with ⟨n, hn, rfl⟩
      have hn_mem := Finset.mem_Ico.mp hn
      have hharm : ((K : ℝ) + 2) / 2 ≤
          ∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ)) := by
        refine (harmonic_dyadic_lower_bound K).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (Nat.succ_le_succ hn_mem.1))
          (fun _ _ _ ↦ by positivity)
      have hreal : ((K : ℝ) + 2) / (2 * Real.pi) ≤
          (1 / Real.pi) * ∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ)) := by
        calc
          ((K : ℝ) + 2) / (2 * Real.pi) = (1 / Real.pi) * (((K : ℝ) + 2) / 2) := by ring
          _ ≤ (1 / Real.pi) * ∑ r ∈ (Finset.Ico 1 (n + 1) : Finset ℕ), (1 / (r : ℝ)) := by
            gcongr
      have hsq : ENNReal.ofReal ((((K : ℝ) + 2) / (2 * Real.pi)) ^ 2) ≤
          ‖∑ k ∈ Finset.range n, (1 : ℂ) *
            ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
              ((n : ℤ), false)‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_pow (by positivity), ← menchovWitness_partialSum_enorm n]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hreal) 2
      refine hsq.trans (pow_le_pow_left' ?_ 2)
      exact le_iSup₂ (f := fun m (_ : m ≤ 2 ^ (K + 1)) ↦
        ‖∑ k ∈ Finset.range m, (1 : ℂ) *
          ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ)
            ((n : ℤ), false)‖ₑ) n hn_mem.2.le
    calc
      ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * (((K + 1 : ℕ) : ℝ) + 1) ^ 2 *
          (2 ^ (K + 1) : ℝ))
          = (2 ^ K : ℝ≥0∞) * ENNReal.ofReal ((((K : ℝ) + 2) / (2 * Real.pi)) ^ 2) := by
        have hnat : (2 ^ K : ℝ≥0∞) = ENNReal.ofReal ((2 ^ K : ℕ) : ℝ) := by simp
        rw [hnat, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [pow_succ]
        ring
      _ = ∑ _ ∈ S, ENNReal.ofReal ((((K : ℝ) + 2) / (2 * Real.pi)) ^ 2) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        norm_cast
      _ ≤ ∑ p ∈ S, (⨆ m ≤ 2 ^ (K + 1), ‖∑ k ∈ Finset.range m, (1 : ℂ) *
          ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) p‖ₑ) ^ 2 :=
        Finset.sum_le_sum hterm
      _ ≤ ∑' p : ℤ × Bool, (⨆ m ≤ 2 ^ (K + 1), ‖∑ k ∈ Finset.range m, (1 : ℂ) *
          ((memLp_menchovWitness k).toLp (menchovWitness k) : ℤ × Bool → ℂ) p‖ₑ) ^ 2 :=
        sum_le_tsum S

/-- **No Uniform Maximal Constant:** there is no finite constant `C < ∞` bounding the dyadic
maximal `L²` integral uniformly in the block depth `K`. -/
theorem not_exists_uniform_dyadicMax_sq_bound :
    ¬ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (D : Type) [MeasurableSpace D] (μ : Measure D) (ψ : ℕ → Lp ℂ 2 μ),
        Orthonormal ℂ ψ → ∀ (c : ℕ → ℂ) (K : ℕ),
          ∫⁻ x, (⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.range m, c k * (ψ k : D → ℂ) x‖ₑ) ^ 2 ∂μ ≤
            C * ∑ k ∈ Finset.range (2 ^ K), ‖c k‖ₑ ^ 2 := by
  rintro ⟨C, hC_top, hbound⟩
  have hK_le : ∀ K : ℕ, (1 / (8 * Real.pi ^ 2)) * ((K : ℝ) + 1) ^ 2 ≤ C.toReal := by
    intro K
    have hb := hbound (ℤ × Bool) (Measure.count : Measure (ℤ × Bool))
      (fun k ↦ (memLp_menchovWitness k).toLp (menchovWitness k)) orthonormal_menchovWitness
      (fun _ ↦ (1 : ℂ)) K
    have hsum : (∑ _ ∈ Finset.range (2 ^ K), ‖(1 : ℂ)‖ₑ ^ 2) = (2 ^ K : ℝ≥0∞) := by
      simp
    rw [hsum] at hb
    have hcomb := (lintegral_dyadicMax_sq_menchovWitness_ge K).trans hb
    have h2K_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hC_top (by finiteness)) hcomb
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul] at htoReal
    have h2K_eq : ((2 ^ K : ℝ≥0∞).toReal) = (2 ^ K : ℝ) := by norm_cast
    rw [h2K_eq] at htoReal
    exact le_of_mul_le_mul_right htoReal h2K_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (8 * Real.pi ^ 2 * max C.toReal 0))
  have h1 := hK_le K
  have hsq_lt : 8 * Real.pi ^ 2 * max C.toReal 0 < ((K : ℝ) + 1) ^ 2 := by
    have hnonneg : 0 ≤ Real.sqrt (8 * Real.pi ^ 2 * max C.toReal 0) := Real.sqrt_nonneg _
    have hK' : Real.sqrt (8 * Real.pi ^ 2 * max C.toReal 0) < (K : ℝ) + 1 := by linarith
    have hsq := pow_lt_pow_left₀ hK' hnonneg two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hcontra : C.toReal < (1 / (8 * Real.pi ^ 2)) * ((K : ℝ) + 1) ^ 2 := by
    calc
      C.toReal ≤ max C.toReal 0 := le_max_left _ _
      _ = (1 / (8 * Real.pi ^ 2)) * (8 * Real.pi ^ 2 * max C.toReal 0) := by
        field_simp
      _ < (1 / (8 * Real.pi ^ 2)) * ((K : ℝ) + 1) ^ 2 := by gcongr
  linarith

end SharpnessWitness

end MeasureTheory
