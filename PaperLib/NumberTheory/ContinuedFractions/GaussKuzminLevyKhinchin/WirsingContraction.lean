/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Algebra.GeneralisedGaussKuzmin.TransferOperator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Defs

import PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution
import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wirsing Weighted Derivative Contraction for the Gauss--Kuzmin Transfer Operator

This module proves Eduard Wirsing's `C¹` weighted derivative contraction theorem for the
Gauss--Kuzmin Markov operator `GenContFract.gaussMarkovOp` and transfer operator
`GenContFract.gaussTransferOp` on `[0, 1]` with explicit geometric contraction rate `1 / 3`
(sharpening the Lipschitz rate `23 / 24`) under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.ContinuedFractions.wirsingWeightShift`: Wirsing's shift parameter
  `a = 13 / 10`.
* `PaperLib.NumberTheory.ContinuedFractions.wirsingDerivWeight`: weight `x ↦ (a + x)²` on
  `[0, 1]`.
* `PaperLib.NumberTheory.ContinuedFractions.gaussMarkovOpDeriv`: formal termwise derivative
  series for `GenContFract.gaussMarkovOp u`.

## Main results

* `PaperLib.NumberTheory.ContinuedFractions.hasDerivWithinAt_gaussMarkovOp`,
  `PaperLib.NumberTheory.ContinuedFractions.gaussMarkovOpDeriv_eq_abel`: termwise differentiation
  of `GenContFract.gaussMarkovOp u` on `[0, 1]` and Abel summation by parts.
* `PaperLib.NumberTheory.ContinuedFractions.wirsing_gaussMarkovOp_derivative_contraction`,
  `PaperLib.NumberTheory.ContinuedFractions.wirsing_gaussMarkovOp_iterate_derivative_contraction`:
  one-step and iterated `(1 / 3)^n` contraction of the weighted derivative seminorm.
* `PaperLib.NumberTheory.ContinuedFractions.wirsing_gaussMarkovOp_iterate_sup_decay`,
  `PaperLib.NumberTheory.ContinuedFractions.wirsing_gaussTransferOp_iterate_sup_decay`,
  `PaperLib.NumberTheory.ContinuedFractions.wirsing_lebesgue_cdf_geometric_decay`: geometric
  `(1 / 3)^n` convergence of Markov iterates, transfer operator iterates, and Lebesgue CDFs.

## References

* E. Wirsing, *On the theorem of Gauss-Kusmin-Lévy and a Frobenius-type theorem for function
  spaces*, Acta Arithmetica 24 (1974), no. 5, 507–528, doi:10.4064/aa-24-5-507-528.
* M. Iosifescu and C. Kraaikamp, *Metrical Theory of Continued Fractions*, Kluwer Academic
  Publishers, 2002, doi:10.1007/978-94-015-9940-5.
* A. Ya. Khinchin, *Continued Fractions*, Mathematical Association of America, 1963,
  ISBN 978-0-88385-926-1, doi:10.5948/upo9780883859261.

## Tags

continued fractions, Gauss-Kuzmin theorem, Wirsing contraction, transfer operator
-/

public section

namespace PaperLib.NumberTheory.ContinuedFractions

open MeasureTheory Filter Set NNReal
open scoped Topology

/-! ## Section 1: Wirsing Weight Shift and Explicit Derivative Series -/

/-- Wirsing's shift parameter `a = 13 / 10` for the weighted derivative seminorm
`(a + x)² |u'(x)|` on `[0, 1]`. -/
@[expose] noncomputable def wirsingWeightShift : ℝ := 13 / 10

/-- Definitional unfolding of `wirsingWeightShift`. -/
theorem wirsingWeightShift_def : wirsingWeightShift = 13 / 10 := by rfl

/-- Positivity of `wirsingWeightShift`. -/
@[simp] theorem wirsingWeightShift_pos : 0 < wirsingWeightShift := by
  rw [wirsingWeightShift_def]; norm_num

/-- Wirsing's weight `x ↦ (wirsingWeightShift + x) ^ 2` on `[0, 1]`. -/
@[expose] noncomputable def wirsingDerivWeight (x : ℝ) : ℝ := (wirsingWeightShift + x) ^ 2

/-- Definitional unfolding of `wirsingDerivWeight`. -/
theorem wirsingDerivWeight_def : wirsingDerivWeight = fun x ↦ (wirsingWeightShift + x) ^ 2 := by
  rfl

/-- Pointwise evaluation of `wirsingDerivWeight`. -/
@[simp] theorem wirsingDerivWeight_apply (x : ℝ) :
    wirsingDerivWeight x = (wirsingWeightShift + x) ^ 2 := by rfl

/-- Termwise formal derivative series for `GenContFract.gaussMarkovOp u` at `x` given `u` and
its derivative `u'`. -/
noncomputable def gaussMarkovOpDeriv (u u' : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ,
    (((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
        u (1 / (1 + (j : ℝ) + x)) -
      ((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
        u' (1 / (1 + (j : ℝ) + x)))

/-- Definitional unfolding of `gaussMarkovOpDeriv`. -/
theorem gaussMarkovOpDeriv_def :
    gaussMarkovOpDeriv = fun u u' x ↦
      ∑' j : ℕ,
        (((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
            u (1 / (1 + (j : ℝ) + x)) -
          ((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
            u' (1 / (1 + (j : ℝ) + x))) := by rfl

/-- Pointwise evaluation of `gaussMarkovOpDeriv`. -/
@[simp] theorem gaussMarkovOpDeriv_apply (u u' : ℝ → ℝ) (x : ℝ) :
    gaussMarkovOpDeriv u u' x =
      ∑' j : ℕ,
        (((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
            u (1 / (1 + (j : ℝ) + x)) -
          ((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
            u' (1 / (1 + (j : ℝ) + x))) := by rfl

/-! ## Section 2: C^1 Extension, Termwise Differentiation, and Abel Summation by Parts -/

private noncomputable def uExt (u u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then u 0 + u' 0 * t else if t ≤ 1 then u t else u 1 + u' 1 * (t - 1)

private noncomputable def uDerivExt (u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then u' 0 else if t ≤ 1 then u' t else u' 1

private lemma uExt_eq_on_Icc (u u' : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uExt u u' t = u t := by
  dsimp [uExt]; split_ifs <;> linarith [ht.1, ht.2]

private lemma uDerivExt_eq_on_Icc (u' : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uDerivExt u' t = u' t := by
  dsimp [uDerivExt]; split_ifs <;> linarith [ht.1, ht.2]

private lemma div_add_mem_Icc (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 : ℝ) / (1 + (j : ℝ) + x) ∈ Icc (0 : ℝ) 1 := by
  simpa using GenContFract.div_add_natCast_add_mem_Icc (N := 1) le_rfl j hx

private lemma hasDerivAt_uExt {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x) (t : ℝ) :
    HasDerivAt (uExt u u') (uDerivExt u' t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hlin : HasDerivAt (fun s : ℝ ↦ u 0 + u' 0 * s) (u' 0) t :=
      (hasDerivAt_const_mul (u' 0)).const_add (u 0)
    have heq : uExt u u' =ᶠ[𝓝 t] fun s : ℝ ↦ u 0 + u' 0 * s := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      have hs' : s < 0 := mem_Iio.mp hs
      dsimp [uExt]; split_ifs; linarith
    have hd_eq : uDerivExt u' t = u' 0 := by
      dsimp [uDerivExt]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h)]
    rw [hd_eq]; exact hlin.congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt (uExt u u') (u' 0) (Iic 0) 0 := by
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ u 0 + u' 0 * s) (u' 0) (Iic 0) 0 :=
        ((hasDerivAt_const_mul (u' 0)).const_add (u 0)).hasDerivWithinAt
      refine hlin.congr (fun s hs ↦ ?_) (by rw [uExt_eq_on_Icc u u' (by norm_num)]; ring)
      rcases lt_or_eq_of_le (mem_Iic.mp hs) with hlt | rfl
      · dsimp [uExt]; split_ifs <;> linarith
      · rw [uExt_eq_on_Icc u u' (by norm_num)]; ring
    have hright : HasDerivWithinAt (uExt u u') (u' 0) (Icc 0 1) 0 :=
      (hu 0 (by norm_num)).congr (fun s hs ↦ uExt_eq_on_Icc u u' hs)
        (uExt_eq_on_Icc u u' (by norm_num))
    have hnhds : Iic (0 : ℝ) ∪ Icc (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := by
      refine mem_nhds_iff.mpr ⟨Iio (1 : ℝ), ?_, isOpen_Iio, by norm_num⟩
      intro s hs; rcases le_or_gt s 0 with h | h <;> [exact Or.inl h; exact Or.inr ⟨h.le, hs.le⟩]
    rw [uDerivExt_eq_on_Icc u' (by norm_num)]
    exact (hleft.union hright).hasDerivAt hnhds
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hu_at : HasDerivAt u (u' t) t :=
        ((hu t ⟨ht0.le, ht1.le⟩).mono Ioo_subset_Icc_self).hasDerivAt (Ioo_mem_nhds ht0 ht1)
      have heq : uExt u u' =ᶠ[𝓝 t] u := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact uExt_eq_on_Icc u u' ⟨hs.1.le, hs.2.le⟩
      rw [uDerivExt_eq_on_Icc u' ⟨ht0.le, ht1.le⟩]
      exact hu_at.congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt (uExt u u') (u' 1) (Icc 0 1) 1 :=
        (hu 1 (by norm_num)).congr (fun s hs ↦ uExt_eq_on_Icc u u' hs)
          (uExt_eq_on_Icc u u' (by norm_num))
      have hright : HasDerivWithinAt (uExt u u') (u' 1) (Ici 1) 1 := by
        have hlin0 : HasDerivAt (fun s : ℝ ↦ u 1 + u' 1 * (s - 1)) (u' 1) 1 :=
          ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (u' 1)).congr_deriv
            (mul_one _)).const_add (u 1)
        refine hlin0.hasDerivWithinAt.congr (fun s hs ↦ ?_)
          (by rw [uExt_eq_on_Icc u u' (by norm_num)]; ring)
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
        · rw [uExt_eq_on_Icc u u' (by norm_num)]; ring
        · dsimp [uExt]; split_ifs <;> linarith
      have hnhds : Icc (0 : ℝ) 1 ∪ Ici (1 : ℝ) ∈ 𝓝 (1 : ℝ) := by
        refine mem_nhds_iff.mpr ⟨Ioi (0 : ℝ), ?_, isOpen_Ioi, by norm_num⟩
        intro s hs; rcases le_or_gt s 1 with h | h <;> [exact Or.inl ⟨hs.le, h⟩; exact Or.inr h.le]
      rw [uDerivExt_eq_on_Icc u' (by norm_num)]
      exact (hleft.union hright).hasDerivAt hnhds
    · have hlin : HasDerivAt (fun s : ℝ ↦ u 1 + u' 1 * (s - 1)) (u' 1) t :=
        ((((hasDerivAt_id t).sub_const 1).const_mul (u' 1)).congr_deriv
          (mul_one _)).const_add (u 1)
      have heq : uExt u u' =ᶠ[𝓝 t] fun s : ℝ ↦ u 1 + u' 1 * (s - 1) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs' : 1 < s := mem_Ioi.mp hs
        dsimp [uExt]; split_ifs <;> linarith
      have hd_eq : uDerivExt u' t = u' 1 := by
        dsimp [uDerivExt]; split_ifs <;> linarith
      rw [hd_eq]; exact hlin.congr_of_eventuallyEq heq

private lemma summable_one_div_add_one_sq :
    Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
  have hs := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  exact hs.congr fun j ↦ by simp only [Function.comp_apply, Nat.cast_succ]

private lemma markovWeightDeriv_eq (j : ℕ) {x : ℝ} (h1 : 1 + (j : ℝ) + x ≠ 0)
    (h2 : 2 + (j : ℝ) + x ≠ 0) :
    (j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2 =
      ((j : ℝ) ^ 2 + (j : ℝ) - (1 + x) ^ 2) /
        ((1 + (j : ℝ) + x) ^ 2 * (2 + (j : ℝ) + x) ^ 2) := by
  field_simp; ring

private lemma markovWeightDeriv_abs_le (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    |(j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2| ≤
      32 / ((j : ℝ) + 1) ^ 2 := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1_ge : ((j : ℝ) + 1) / 2 ≤ 1 + (j : ℝ) + x := by linarith [hx.1]
  have h2_ge : (j : ℝ) + 1 ≤ 2 + (j : ℝ) + x := by linarith [hx.1]
  have h1_pos : 0 < 1 + (j : ℝ) + x := by linarith [hx.1]
  have h2_pos : 0 < 2 + (j : ℝ) + x := by linarith [hx.1]
  have hnum : |(j : ℝ) ^ 2 + (j : ℝ) - (1 + x) ^ 2| ≤ 8 * ((j : ℝ) + 1) ^ 2 := by
    have h1x : |(1 + x) ^ 2| ≤ 7 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hx.1, hx.2]
    have hj_sq : |(j : ℝ) ^ 2 + (j : ℝ)| ≤ ((j : ℝ) + 1) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    exact (abs_sub _ _).trans (by nlinarith)
  have hden : ((j : ℝ) + 1) ^ 4 / 4 ≤ (1 + (j : ℝ) + x) ^ 2 * (2 + (j : ℝ) + x) ^ 2 := by
    have := mul_le_mul (pow_le_pow_left₀ (by positivity) h1_ge 2)
      (pow_le_pow_left₀ (by positivity) h2_ge 2) (by positivity) (by positivity)
    linarith
  rw [markovWeightDeriv_eq j h1_pos.ne' h2_pos.ne', abs_div,
    abs_of_pos (by positivity : 0 < (1 + (j : ℝ) + x) ^ 2 * (2 + (j : ℝ) + x) ^ 2)]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
  have hj1ne : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj1ne]; ring

private lemma hasDerivAt_markovTerm (j : ℕ) {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    HasDerivAt
      (fun z : ℝ ↦ ((1 + z) / ((1 + (j : ℝ) + z) * (2 + (j : ℝ) + z))) *
        uExt u u' (1 / (1 + (j : ℝ) + z)))
      (((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
          uExt u u' (1 / (1 + (j : ℝ) + x)) -
        ((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
          uDerivExt u' (1 / (1 + (j : ℝ) + x))) x := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1ne : 1 + (j : ℝ) + x ≠ 0 := by linarith [hx.1]
  have h2ne : 2 + (j : ℝ) + x ≠ 0 := by linarith [hx.1]
  have hd1 := (hasDerivAt_id x).const_add (1 + (j : ℝ))
  have hd2 := (hasDerivAt_id x).const_add (2 + (j : ℝ))
  have hinv1 : HasDerivAt (fun z : ℝ ↦ 1 / (1 + (j : ℝ) + z))
      (-(1 / (1 + (j : ℝ) + x) ^ 2)) x := by
    simp_rw [one_div]; exact (hd1.inv h1ne).congr_deriv (by dsimp only [id_eq]; ring)
  have hinv2 : HasDerivAt (fun z : ℝ ↦ 1 / (2 + (j : ℝ) + z))
      (-(1 / (2 + (j : ℝ) + x) ^ 2)) x := by
    simp_rw [one_div]; exact (hd2.inv h2ne).congr_deriv (by dsimp only [id_eq]; ring)
  have hw : HasDerivAt
      (fun z : ℝ ↦ (1 + z) / ((1 + (j : ℝ) + z) * (2 + (j : ℝ) + z)))
      ((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) x := by
    have hsub := (hinv2.const_mul ((j : ℝ) + 1)).sub (hinv1.const_mul (j : ℝ))
    have hcongr : (fun z : ℝ ↦ (1 + z) / ((1 + (j : ℝ) + z) * (2 + (j : ℝ) + z))) =ᶠ[𝓝 x]
        fun z : ℝ ↦ ((j : ℝ) + 1) * (1 / (2 + (j : ℝ) + z)) -
          (j : ℝ) * (1 / (1 + (j : ℝ) + z)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      have hz1 : 1 + (j : ℝ) + z ≠ 0 := by linarith [hz.1]
      have hz2 : 2 + (j : ℝ) + z ≠ 0 := by linarith [hz.1]
      field_simp [hz1, hz2]; ring
    exact (hsub.congr_of_eventuallyEq hcongr).congr_deriv (by ring)
  have hcomp : HasDerivAt (uExt u u' ∘ fun z : ℝ ↦ 1 / (1 + (j : ℝ) + z))
      (uDerivExt u' (1 / (1 + (j : ℝ) + x)) * (-(1 / (1 + (j : ℝ) + x) ^ 2))) x :=
    HasDerivAt.comp x (hasDerivAt_uExt hu (1 / (1 + (j : ℝ) + x))) hinv1
  refine (hw.mul hcomp).congr_deriv ?_
  dsimp [Function.comp]; field_simp [h1ne, h2ne]; ring

/-- `GenContFract.gaussMarkovOp u` is differentiable within `[0, 1]` with continuous derivative
`gaussMarkovOpDeriv u u'` whenever `u` has continuous derivative `u'` within `[0, 1]`. -/
theorem hasDerivWithinAt_gaussMarkovOp {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1)) :
    (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (GenContFract.gaussMarkovOp u)
          (gaussMarkovOpDeriv u u' x) (Icc (0 : ℝ) 1) x) ∧
      ContinuousOn (gaussMarkovOpDeriv u u') (Icc (0 : ℝ) 1) := by
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun x hx ↦ (hu x hx).continuousWithinAt
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x_u, _, hx_u_max⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont.abs
  obtain ⟨x_d, _, hx_d_max⟩ := isCompact_Icc.exists_isMaxOn hne hu'.abs
  set M_u : ℝ := |u x_u|
  set M_d : ℝ := |u' x_d|
  have hMu_nonneg : 0 ≤ M_u := abs_nonneg _
  have hu_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ M_u := fun t ht ↦ hx_u_max ht
  have hu'_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |u' t| ≤ M_d := fun t ht ↦ hx_d_max ht
  set M_ext : ℝ := M_u + |u' 1|
  have huExt_bdd : ∀ t ∈ Icc (0 : ℝ) 2, |uExt u u' t| ≤ M_ext := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · rw [uExt_eq_on_Icc u u' ⟨ht.1, ht1⟩]
      exact (hu_bdd t ⟨ht.1, ht1⟩).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have hext : uExt u u' t = u 1 + u' 1 * (t - 1) := by
        dsimp [uExt]; split_ifs <;> linarith [ht.1]
      rw [hext]
      have ht1_le : |t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.2]
      have hadd := abs_add_le (u 1) (u' 1 * (t - 1))
      rw [abs_mul] at hadd
      nlinarith [hu_bdd 1 (by norm_num), abs_nonneg (u' 1)]
  have huDeriv_bdd : ∀ t ∈ Icc (0 : ℝ) 2, |uDerivExt u' t| ≤ M_d := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · rw [uDerivExt_eq_on_Icc u' ⟨ht.1, ht1⟩]; exact hu'_bdd t ⟨ht.1, ht1⟩
    · have hext : uDerivExt u' t = u' 1 := by
        dsimp [uDerivExt]; split_ifs <;> linarith [ht.1]
      rw [hext]; exact hu'_bdd 1 (by norm_num)
  set C : ℝ := 32 * M_ext + 20 * M_d
  set v : ℕ → ℝ := fun j ↦ C / ((j : ℝ) + 1) ^ 2
  have hv_sum : Summable v := by
    simpa [v, div_eq_mul_inv] using summable_one_div_add_one_sq.mul_left C
  let g : ℕ → ℝ → ℝ := fun j z ↦
    ((1 + z) / ((1 + (j : ℝ) + z) * (2 + (j : ℝ) + z))) * uExt u u' (1 / (1 + (j : ℝ) + z))
  let g' : ℕ → ℝ → ℝ := fun j x ↦
    ((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
        uExt u u' (1 / (1 + (j : ℝ) + x)) -
      ((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
        uDerivExt u' (1 / (1 + (j : ℝ) + x))
  have hg'_bound : ∀ j : ℕ, ∀ x ∈ Ioo (-1 / 2 : ℝ) (3 / 2), ‖g' j x‖ ≤ v j := by
    intro j x hx
    rw [Real.norm_eq_abs]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h1_ge : ((j : ℝ) + 1) / 2 ≤ 1 + (j : ℝ) + x := by linarith [hx.1]
    have h2_ge : (j : ℝ) + 1 ≤ 2 + (j : ℝ) + x := by linarith [hx.1]
    have h1_pos : 0 < 1 + (j : ℝ) + x := by linarith [hx.1]
    have h2_pos : 0 < 2 + (j : ℝ) + x := by linarith [hx.1]
    have harg_mem : 1 / (1 + (j : ℝ) + x) ∈ Icc (0 : ℝ) 2 :=
      ⟨by positivity, (div_le_iff₀ h1_pos).mpr (by linarith [hx.1])⟩
    have ht1 : |((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 -
        ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) * uExt u u' (1 / (1 + (j : ℝ) + x))| ≤
        (32 * M_ext) / ((j : ℝ) + 1) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (markovWeightDeriv_abs_le j hx) (huExt_bdd _ harg_mem) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h1x_abs : |1 + x| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hden2 : ((j : ℝ) + 1) ^ 4 / 8 ≤ (1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x) := by
      have h1cu : ((j : ℝ) + 1) ^ 3 / 8 ≤ (1 + (j : ℝ) + x) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) h1_ge 3; linarith
      have := mul_le_mul h1cu h2_ge (by positivity) (by positivity)
      linarith
    have hwt2 : |(1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))| ≤
        20 / ((j : ℝ) + 1) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))]
      refine (div_le_div₀ (by positivity) h1x_abs (by positivity) hden2).trans ?_
      rw [show (5 / 2 : ℝ) / (((j : ℝ) + 1) ^ 4 / 8) = 20 / ((j : ℝ) + 1) ^ 4 by
        have hj1ne : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hj1ne]; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4))
    have ht2 : |((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
        uDerivExt u' (1 / (1 + (j : ℝ) + x))| ≤ (20 * M_d) / ((j : ℝ) + 1) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hwt2 (huDeriv_bdd _ harg_mem) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [v, C]; ring))
  have hg0_sum : Summable (fun j : ℕ ↦ g j 0) := by
    refine Summable.of_norm_bounded (summable_one_div_add_one_sq.mul_left M_ext) fun j ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [g]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have harg := div_add_mem_Icc j (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    have hwt : |(1 + (0 : ℝ)) / ((1 + (j : ℝ) + 0) * (2 + (j : ℝ) + 0))| ≤
        1 / ((j : ℝ) + 1) ^ 2 := by
      rw [add_zero, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    rw [abs_mul, uExt_eq_on_Icc u u' harg]
    have h1 : (1 / ((j : ℝ) + 1) ^ 2) * M_u ≤ (1 / ((j : ℝ) + 1) ^ 2) * M_ext :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (u' 1))) (by positivity)
    exact ((mul_le_mul hwt (hu_bdd _ harg) (abs_nonneg _) (by positivity)).trans h1).trans_eq
      (mul_comm _ _)
  have hderiv_raw : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (GenContFract.gaussMarkovOp u) (gaussMarkovOpDeriv u u' x)
        (Icc (0 : ℝ) 1) x := by
    intro x hx
    have htsum := hasDerivAt_tsum_of_isPreconnected hv_sum isOpen_Ioo isPreconnected_Ioo
      (fun j y hy ↦ hasDerivAt_markovTerm j hu hy) hg'_bound
      (y₀ := (0 : ℝ)) ⟨by norm_num, by norm_num⟩ hg0_sum (y := x)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h_eq_fn : ∀ z ∈ Icc (0 : ℝ) 1, (∑' j : ℕ, g j z) = GenContFract.gaussMarkovOp u z := by
      intro z hz
      rw [GenContFract.gaussMarkovOp_def, GenContFract.genGaussMarkovOp_apply]
      refine tsum_congr fun j ↦ ?_
      dsimp [g]; rw [uExt_eq_on_Icc u u' (div_add_mem_Icc j hz)]
      congr 1
      · push_cast; ring
      · congr 1; push_cast; ring
    have h_eq_deriv : (∑' j : ℕ, g' j x) = gaussMarkovOpDeriv u u' x := by
      rw [gaussMarkovOpDeriv_apply]
      refine tsum_congr fun j ↦ ?_
      have harg := div_add_mem_Icc j hx
      dsimp [g']; rw [uExt_eq_on_Icc u u' harg, uDerivExt_eq_on_Icc u' harg]
    rw [h_eq_deriv] at htsum
    exact htsum.hasDerivWithinAt.congr (fun z hz ↦ (h_eq_fn z hz).symm) (h_eq_fn x hx).symm
  refine ⟨hderiv_raw, ?_⟩
  let f_term : ℕ → ℝ → ℝ := fun j x ↦
    ((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
        u (1 / (1 + (j : ℝ) + x)) -
      ((1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) *
        u' (1 / (1 + (j : ℝ) + x))
  have hf_cont : ∀ j : ℕ, ContinuousOn (f_term j) (Icc (0 : ℝ) 1) := fun j ↦ by
    dsimp only [f_term]
    have hc1 : ContinuousOn (fun x : ℝ ↦ 1 + (j : ℝ) + x) (Icc 0 1) :=
      continuousOn_const.add continuousOn_id
    have hc2 : ContinuousOn (fun x : ℝ ↦ 2 + (j : ℝ) + x) (Icc 0 1) :=
      continuousOn_const.add continuousOn_id
    have hne1 : ∀ x ∈ Icc (0 : ℝ) 1, 1 + (j : ℝ) + x ≠ 0 :=
      fun x hx ↦ by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
    have hne2 : ∀ x ∈ Icc (0 : ℝ) 1, 2 + (j : ℝ) + x ≠ 0 :=
      fun x hx ↦ by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
    have harg_maps : MapsTo (fun x : ℝ ↦ 1 / (1 + (j : ℝ) + x)) (Icc 0 1) (Icc 0 1) :=
      fun x hx ↦ div_add_mem_Icc j hx
    have harg_cont : ContinuousOn (fun x : ℝ ↦ 1 / (1 + (j : ℝ) + x)) (Icc 0 1) :=
      continuousOn_const.div hc1 hne1
    have hw'_cont : ContinuousOn
        (fun x : ℝ ↦ (j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2)
        (Icc 0 1) :=
      (continuousOn_const.div (hc1.pow 2) fun x hx ↦ pow_ne_zero 2 (hne1 x hx)).sub
        (continuousOn_const.div (hc2.pow 2) fun x hx ↦ pow_ne_zero 2 (hne2 x hx))
    have hwt2_cont : ContinuousOn
        (fun x : ℝ ↦ (1 + x) / ((1 + (j : ℝ) + x) ^ 3 * (2 + (j : ℝ) + x))) (Icc 0 1) :=
      (continuousOn_const.add continuousOn_id).div ((hc1.pow 3).mul hc2)
        fun x hx ↦ mul_ne_zero (pow_ne_zero 3 (hne1 x hx)) (hne2 x hx)
    exact (hw'_cont.mul (hu_cont.comp harg_cont harg_maps)).sub
      (hwt2_cont.mul (hu'.comp harg_cont harg_maps))
  have hf_bdd : ∀ j : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f_term j x‖ ≤ v j := fun j x hx ↦ by
    have harg := div_add_mem_Icc j hx
    have heq : f_term j x = g' j x := by
      dsimp [f_term, g']; rw [uExt_eq_on_Icc u u' harg, uDerivExt_eq_on_Icc u' harg]
    rw [heq]; exact hg'_bound j x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simpa only [gaussMarkovOpDeriv_def] using continuousOn_tsum hf_cont hv_sum hf_bdd

private lemma abel_sum_by_parts (f a : ℕ → ℝ) (hf0 : f 0 = 0) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (f j - f (j + 1)) * a j =
      -(∑ m ∈ Finset.range M, f (m + 1) * (a m - a (m + 1))) - f (M + 1) * a M := by
  induction M with
  | zero => simp [hf0]
  | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- **Abel Summation Identity for `gaussMarkovOpDeriv`**: for `u` differentiable on `[0, 1]` with
continuous derivative `u'`, `gaussMarkovOpDeriv u u' x` admits Wirsing's difference-series
representation for every `x ∈ [0, 1]`. -/
theorem gaussMarkovOpDeriv_eq_abel {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussMarkovOpDeriv u u' x =
      -(∑' m : ℕ, ((m + 1 : ℝ) / (2 + (m : ℝ) + x) ^ 2) *
          (u (1 / (1 + (m : ℝ) + x)) - u (1 / (2 + (m : ℝ) + x)))) -
        ∑' n : ℕ, ((1 + x) / ((1 + (n : ℝ) + x) ^ 3 * (2 + (n : ℝ) + x))) *
          u' (1 / (1 + (n : ℝ) + x)) := by
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun y hy ↦ (hu y hy).continuousWithinAt
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x_u, _, hx_u_max⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont.abs
  obtain ⟨x_d, _, hx_d_max⟩ := isCompact_Icc.exists_isMaxOn hne hu'.abs
  set M_u : ℝ := |u x_u|
  set M_d : ℝ := |u' x_d|
  have hMd_nonneg : 0 ≤ M_d := abs_nonneg _
  have hu_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |u y| ≤ M_u := fun y hy ↦ hx_u_max hy
  have hu'_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |u' y| ≤ M_d := fun y hy ↦ hx_d_max hy
  have hx_open : x ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx0 : 0 ≤ x := hx.1
  let T₁ : ℕ → ℝ := fun j ↦
    ((j : ℝ) / (1 + (j : ℝ) + x) ^ 2 - ((j : ℝ) + 1) / (2 + (j : ℝ) + x) ^ 2) *
      u (1 / (1 + (j : ℝ) + x))
  let T₂ : ℕ → ℝ := fun n ↦
    ((1 + x) / ((1 + (n : ℝ) + x) ^ 3 * (2 + (n : ℝ) + x))) * u' (1 / (1 + (n : ℝ) + x))
  have hT₁_sum : Summable T₁ := by
    refine Summable.of_norm_bounded (summable_one_div_add_one_sq.mul_left (32 * M_u)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (markovWeightDeriv_abs_le j hx_open) (hu_bdd _ (div_add_mem_Icc j hx))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hT₂_sum : Summable T₂ := by
    refine Summable.of_norm_bounded (summable_one_div_add_one_sq.mul_left (2 * M_d)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hwt : |(1 + x) / ((1 + (n : ℝ) + x) ^ 3 * (2 + (n : ℝ) + x))| ≤
        2 / ((n : ℝ) + 1) ^ 2 := by
      rw [abs_of_pos (by positivity)]
      have hden : ((n : ℝ) + 1) ^ 2 ≤ (1 + (n : ℝ) + x) ^ 3 * (2 + (n : ℝ) + x) := by
        have h1 : ((n : ℝ) + 1) ^ 2 ≤ (1 + (n : ℝ) + x) ^ 3 :=
          (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 3)).trans
            (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        have h2 : (1 : ℝ) ≤ 2 + (n : ℝ) + x := by linarith
        exact le_trans (by linarith) (mul_le_mul h1 h2 (by positivity) (by positivity))
      exact div_le_div₀ (by positivity) (by linarith [hx.2]) (by positivity) hden
    exact (mul_le_mul hwt (hu'_bdd _ (div_add_mem_Icc n hx)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [gaussMarkovOpDeriv_apply]
  change (∑' j : ℕ, (T₁ j - T₂ j)) = _
  rw [hT₁_sum.tsum_sub hT₂_sum]
  congr 1
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) / (1 + (j : ℝ) + x) ^ 2
  let a : ℕ → ℝ := fun j ↦ u (1 / (1 + (j : ℝ) + x))
  let D : ℕ → ℝ := fun m ↦ f (m + 1) * (a m - a (m + 1))
  have hf_le : ∀ k : ℕ, |f (k + 1)| ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hf_eq : f (k + 1) = ((k : ℝ) + 1) / (2 + (k : ℝ) + x) ^ 2 := by
      dsimp [f]; push_cast; ring_nf
    rw [hf_eq, abs_of_pos (by positivity)]
    have hstep : ((k : ℝ) + 1) / (2 + (k : ℝ) + x) ^ 2 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    refine hstep.trans_eq ?_
    have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1ne]
  have hD_sum : Summable D := by
    refine Summable.of_norm_bounded (summable_one_div_add_one_sq.mul_left M_d) fun m ↦ ?_
    rw [Real.norm_eq_abs]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1_pos : 0 < 1 + (m : ℝ) + x := by linarith
    have h2_pos : 0 < 2 + (m : ℝ) + x := by linarith
    have harg1 : 1 / (2 + (m : ℝ) + x) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one h2_pos).mpr (by linarith)⟩
    have hle : 1 / (2 + (m : ℝ) + x) ≤ 1 / (1 + (m : ℝ) + x) :=
      one_div_le_one_div_of_le h1_pos (by linarith)
    have hdiff_le : 1 / (1 + (m : ℝ) + x) - 1 / (2 + (m : ℝ) + x) ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
      rw [show 1 / (1 + (m : ℝ) + x) - 1 / (2 + (m : ℝ) + x) =
          1 / ((1 + (m : ℝ) + x) * (2 + (m : ℝ) + x)) by
        field_simp [h1_pos.ne', h2_pos.ne']; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hmvt : |a m - a (m + 1)| ≤ M_d * (1 / ((m : ℝ) + 1) ^ 2) := by
      have hsub := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy ↦ hu y hy) (fun y hy ↦ by simpa [Real.norm_eq_abs] using hu'_bdd y hy)
        harg1 (div_add_mem_Icc m hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hsub
      have ha0 : u (1 / (1 + (m : ℝ) + x)) = a m := rfl
      have ha1 : a (m + 1) = u (1 / (2 + (m : ℝ) + x)) := by
        dsimp [a]; congr 2; push_cast; ring
      rw [ha0, ← ha1] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left hdiff_le hMd_nonneg)
    dsimp [D]; rw [abs_mul]
    have h1 := mul_le_mul (hf_le m) hmvt (abs_nonneg _) (by positivity)
    have h2 : (1 / ((m : ℝ) + 1)) * (M_d * (1 / ((m : ℝ) + 1) ^ 2)) ≤
        (1 / ((m : ℝ) + 1)) * (M_d * (1 / ((m : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)) hMd_nonneg)
        (by positivity)
    refine (h1.trans h2).trans_eq ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  have hlim_bd : Tendsto (fun M : ℕ ↦ f (M + 1) * a M) atTop (𝓝 0) := by
    have htend_inv : Tendsto (fun M : ℕ ↦ M_u * (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul M_u
    refine squeeze_zero_norm ?_ htend_inv
    intro M; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hf_le M) (hu_bdd _ (div_add_mem_Icc M hx)) (abs_nonneg _)
      (by positivity)).trans_eq (mul_comm _ _)
  have hlim_L : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + 1), T₁ j) atTop (𝓝 (∑' j, T₁ j)) :=
    (hT₁_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hlim_R : Tendsto
      (fun M : ℕ ↦ -(∑ m ∈ Finset.range M, D m) - f (M + 1) * a M)
      atTop (𝓝 (-(∑' m : ℕ, D m) - 0)) :=
    (hD_sum.hasSum.tendsto_sum_nat.neg).sub hlim_bd
  have h_eq_sums : ∀ M : ℕ,
      (∑ j ∈ Finset.range (M + 1), T₁ j) = -(∑ m ∈ Finset.range M, D m) - f (M + 1) * a M :=
    fun M ↦ by
      have hT₁_eq : ∀ j : ℕ, T₁ j = (f j - f (j + 1)) * a j := fun j ↦ by
        dsimp [T₁, f, a]; push_cast; ring_nf
      simp_rw [hT₁_eq]; exact abel_sum_by_parts f a (by simp [f]) M
  have heq := tendsto_nhds_unique hlim_L (hlim_R.congr (fun M ↦ (h_eq_sums M).symm))
  rw [sub_zero] at heq
  rw [heq]; congr 1
  refine tsum_congr fun m ↦ ?_
  dsimp [D, f, a]; push_cast; ring_nf

/-! ## Section 3: Weighted Monotonicity Bound and Pure-Natural Certificate -/

private noncomputable def wirsingMKernel (m : ℕ) (x : ℝ) : ℝ :=
  ((m : ℝ) + 1) / ((2 + (m : ℝ) + x) ^ 2 * (wirsingWeightShift * (2 + (m : ℝ) + x) + 1) *
    (wirsingWeightShift * (1 + (m : ℝ) + x) + 1))

private noncomputable def wirsingNKernel (n : ℕ) (x : ℝ) : ℝ :=
  (1 + x) / ((1 + (n : ℝ) + x) * (2 + (n : ℝ) + x) *
    (wirsingWeightShift * (1 + (n : ℝ) + x) + 1) ^ 2)

private lemma summable_wirsingMKernel {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Summable (fun m : ℕ ↦ wirsingMKernel m x) := by
  set a : ℝ := wirsingWeightShift
  have ha : 0 < a := wirsingWeightShift_pos
  have hx0 : 0 ≤ x := hx.1
  refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [wirsingMKernel]; positivity) (fun m ↦ ?_)
    (summable_one_div_add_one_sq.mul_left (1 / a ^ 2))
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h12 : ((m : ℝ) + 1) ^ 2 ≤ (2 + (m : ℝ) + x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h23 : a ^ 2 * ((m : ℝ) + 1) ^ 2 ≤
      (a * (2 + (m : ℝ) + x) + 1) * (a * (1 + (m : ℝ) + x) + 1) := by
    have := mul_le_mul (by nlinarith : a * ((m : ℝ) + 1) ≤ a * (2 + (m : ℝ) + x) + 1)
      (by nlinarith : a * ((m : ℝ) + 1) ≤ a * (1 + (m : ℝ) + x) + 1)
      (by positivity) (by positivity)
    linarith
  have hpow : a ^ 2 * ((m : ℝ) + 1) ^ 3 ≤ a ^ 2 * ((m : ℝ) + 1) ^ 4 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 4)) (sq_nonneg a)
  have hden : a ^ 2 * ((m : ℝ) + 1) ^ 3 ≤
      (2 + (m : ℝ) + x) ^ 2 * (a * (2 + (m : ℝ) + x) + 1) * (a * (1 + (m : ℝ) + x) + 1) := by
    have := mul_le_mul h12 h23 (by positivity) (by positivity); linarith
  dsimp [wirsingMKernel]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ha.ne', hm1]

private lemma summable_wirsingNKernel {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ wirsingNKernel n x) := by
  set a : ℝ := wirsingWeightShift
  have ha : 0 < a := wirsingWeightShift_pos
  have hx0 : 0 ≤ x := hx.1
  refine Summable.of_nonneg_of_le (fun n ↦ by dsimp [wirsingNKernel]; positivity) (fun n ↦ ?_)
    (summable_one_div_add_one_sq.mul_left ((1 + x) / a ^ 2))
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1sq : ((n : ℝ) + 1) ^ 2 ≤ (1 + (n : ℝ) + x) * (2 + (n : ℝ) + x) := by
    have := mul_le_mul (by linarith : (n : ℝ) + 1 ≤ 1 + (n : ℝ) + x)
      (by linarith : (1 : ℝ) ≤ 2 + (n : ℝ) + x) (by positivity) (by positivity)
    nlinarith
  have h3sq : a ^ 2 ≤ (a * (1 + (n : ℝ) + x) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hden : a ^ 2 * ((n : ℝ) + 1) ^ 2 ≤
      (1 + (n : ℝ) + x) * (2 + (n : ℝ) + x) * (a * (1 + (n : ℝ) + x) + 1) ^ 2 := by
    have := mul_le_mul h1sq h3sq (by positivity) (by positivity); linarith
  dsimp [wirsingNKernel]
  refine (div_le_div_of_nonneg_left (by linarith) (by positivity) hden).trans_eq ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ha.ne', hn1]

private lemma abs_sub_le_inv_diff_of_weighted_deriv {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    {K : ℝ} (hK : ∀ t ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + t) ^ 2 * |u' t| ≤ K)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) (hy : y₁ ≤ y₂) :
    |u y₂ - u y₁| ≤ K * (1 / (wirsingWeightShift + y₁) - 1 / (wirsingWeightShift + y₂)) := by
  set a : ℝ := wirsingWeightShift
  have ha : 0 < a := wirsingWeightShift_pos
  have hderiv_inv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun s : ℝ ↦ K / (a + s)) (-K / (a + t) ^ 2)
        (interior (Icc (0 : ℝ) 1)) t := fun t ht ↦ by
    have ht_pos : 0 < a + t := by linarith [(interior_subset ht).1]
    have hdiv := (hasDerivAt_const t K).div ((hasDerivAt_id t).const_add a) ht_pos.ne'
    exact hdiv.hasDerivWithinAt.congr_deriv (by dsimp only [id_eq]; ring)
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hinv_cont : ContinuousOn (fun s : ℝ ↦ K / (a + s)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun t ht ↦ by linarith [ht.1]
  have hu_le : ∀ t ∈ Icc (0 : ℝ) 1, |u' t| ≤ K / (a + t) ^ 2 := fun t ht ↦
    (le_div_iff₀' (by have ht0 : 0 ≤ t := ht.1; positivity : 0 < (a + t) ^ 2)).mpr (hK t ht)
  have hplus_anti : AntitoneOn (fun s : ℝ ↦ u s + K / (a + s)) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (hu_cont.add hinv_cont)
      (fun t ht ↦ ((hu t (interior_subset ht)).mono interior_subset).add (hderiv_inv t ht))
      fun t ht ↦ by rw [neg_div]; linarith [(abs_le.mp (hu_le t (interior_subset ht))).2]
  have hminus_anti : AntitoneOn (fun s : ℝ ↦ K / (a + s) - u s) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (hinv_cont.sub hu_cont)
      (fun t ht ↦ (hderiv_inv t ht).sub ((hu t (interior_subset ht)).mono interior_subset))
      fun t ht ↦ by rw [neg_div]; linarith [(abs_le.mp (hu_le t (interior_subset ht))).1]
  have h1 := hplus_anti hy₁ hy₂ hy
  have h2 := hminus_anti hy₁ hy₂ hy
  have hKeq : K * (1 / (a + y₁) - 1 / (a + y₂)) = K / (a + y₁) - K / (a + y₂) := by ring
  rw [hKeq, abs_le]; constructor <;> linarith

private lemma wirsing_tail_hasSum (c : ℝ) :
    HasSum (fun m : ℕ ↦ c * (1 / ((m : ℝ) + 13) ^ 2 - 1 / ((m : ℝ) + 14) ^ 2))
      (c / 13 ^ 2) := by
  have hbase : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 13) ^ 2 - 1 / ((m : ℝ) + 14) ^ 2)
      (1 / 13 ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ M : ℕ,
          ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 13) ^ 2 - 1 / ((m : ℝ) + 14) ^ 2) =
            1 / (13 : ℝ) ^ 2 - 1 / ((M : ℝ) + 13) ^ 2 := fun M ↦ by
        have hcongr : ∀ m : ℕ, 1 / ((m : ℝ) + 13) ^ 2 - 1 / ((m : ℝ) + 14) ^ 2 =
            1 / ((m : ℝ) + 13) ^ 2 - 1 / (((m + 1 : ℕ) : ℝ) + 13) ^ 2 := fun m ↦ by
          push_cast; ring_nf
        simp_rw [hcongr]
        rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 13) ^ 2) M, Nat.cast_zero, zero_add]
      simp_rw [hsum]
      have hlim : Tendsto (fun M : ℕ ↦ 1 / ((M : ℝ) + 13) ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_right atTop (13 : ℝ) tendsto_natCast_atTop_atTop))
      simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / (13 : ℝ) ^ 2)).sub hlim
    · intro m
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  simpa only [mul_one_div] using hbase.mul_left c

private def wirsingScale : ℕ := 100000

private def wirsingCeilDiv (num den : ℕ) : ℕ := (wirsingScale * num + den - 1) / den

private def wirsingSumNat : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => wirsingSumNat k f + f k

private def wirsingMTermNum (m : ℕ) : ℕ := 24 ^ 2 * 240 ^ 2 * (m + 1)

private def wirsingMTermDen (j m : ℕ) : ℕ :=
  (24 * m + 48 + j) ^ 2 * (13 * (24 * m + 48 + j) + 240) * (13 * (24 * m + 24 + j) + 240)

private def wirsingNTermNum (j : ℕ) : ℕ := 24 * 240 ^ 2 * (25 + j)

private def wirsingNTermDen (j n : ℕ) : ℕ :=
  (24 * n + 24 + j) * (24 * n + 48 + j) * (13 * (24 * n + 24 + j) + 240) ^ 2

private def wirsingTotalNat (j : ℕ) : ℕ :=
  wirsingSumNat 13 (fun m ↦ wirsingCeilDiv (wirsingMTermNum m) (wirsingMTermDen j m)) +
    wirsingCeilDiv 50 28561 +
    wirsingSumNat 13 (fun n ↦ wirsingCeilDiv (wirsingNTermNum j) (wirsingNTermDen j n)) +
    wirsingCeilDiv (25 * (25 + j)) (12 * 14 * 28561)

private lemma wirsingTotalNat_all_le :
    (List.range 24).all (fun j ↦
      decide (3 * (161 + 5 * j) ^ 2 * wirsingTotalNat j ≤ 120 ^ 2 * wirsingScale)) = true := by
  decide

private lemma wirsingTotalNat_le {j : ℕ} (hj : j < 24) :
    3 * (161 + 5 * j) ^ 2 * wirsingTotalNat j ≤ 120 ^ 2 * wirsingScale :=
  of_decide_eq_true (List.all_eq_true.mp wirsingTotalNat_all_le j (List.mem_range.mpr hj))

private lemma div_le_wirsingCeilDiv {num den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ ((wirsingCeilDiv num den : ℕ) : ℝ) / (wirsingScale : ℝ) := by
  have hdm := Nat.div_add_mod (wirsingScale * num + den - 1) den
  rw [Nat.mul_comm den] at hdm
  have hmod := Nat.mod_lt (wirsingScale * num + den - 1) hden
  have hle : wirsingScale * num ≤ wirsingCeilDiv num den * den := by dsimp [wirsingCeilDiv]; omega
  rw [div_le_div_iff₀ (by exact_mod_cast hden) (by norm_num [wirsingScale])]
  exact_mod_cast le_trans (le_of_eq (Nat.mul_comm num wirsingScale)) hle

private lemma wirsingSumNat_cast (k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range k, ((f i : ℕ) : ℝ) = ((wirsingSumNat k f : ℕ) : ℝ) := by
  induction k with
  | zero => simp [wirsingSumNat]
  | succ k ih => rw [Finset.sum_range_succ, ih, wirsingSumNat, Nat.cast_add]

private lemma exists_nat24_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j < 24 ∧ ((j : ℝ) / 24 ≤ x ∧ x ≤ ((j : ℝ) + 1) / 24) := by
  by_cases hx1 : x = 1
  · exact ⟨23, by decide, by rw [hx1]; norm_num⟩
  · have hlt : 24 * x < 24 := by linarith [lt_of_le_of_ne hx.2 hx1]
    have hfl_lt : Nat.floor (24 * x) < 24 := (Nat.floor_lt (by linarith [hx.1])).mpr hlt
    refine ⟨Nat.floor (24 * x), hfl_lt, ?_⟩
    have hfl_le : (Nat.floor (24 * x) : ℝ) ≤ 24 * x := Nat.floor_le (by linarith [hx.1])
    have hlt_succ : 24 * x < (Nat.floor (24 * x) : ℝ) + 1 := Nat.lt_floor_add_one (24 * x)
    constructor <;> linarith

private lemma wirsing_kernel_sum_le_one_third {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (wirsingWeightShift + x) ^ 2 *
        ((∑' m : ℕ, wirsingMKernel m x) + ∑' n : ℕ, wirsingNKernel n x) ≤ (1 / 3 : ℝ) := by
  set a : ℝ := wirsingWeightShift
  have ha : 0 < a := wirsingWeightShift_pos
  have ha_eq : a = 13 / 10 := wirsingWeightShift_def
  have hx0 : 0 ≤ x := hx.1
  have htm_sum := summable_wirsingMKernel hx
  have htn_sum := summable_wirsingNKernel hx
  obtain ⟨j, hj_lt, hj0, hj1⟩ := exists_nat24_Icc hx
  set x₀ : ℝ := (j : ℝ) / 24
  set x₁ : ℝ := ((j : ℝ) + 1) / 24
  have hx₀0 : 0 ≤ x₀ := by dsimp [x₀]; positivity
  have hx₁0 : 0 ≤ x₁ := by positivity
  have hsplit_m : ∑' m : ℕ, wirsingMKernel m x =
      (∑ m ∈ Finset.range 13, wirsingMKernel m x) + ∑' m : ℕ, wirsingMKernel (m + 13) x :=
    (htm_sum.sum_add_tsum_nat_add 13).symm
  have hsplit_n : ∑' n : ℕ, wirsingNKernel n x =
      (∑ n ∈ Finset.range 13, wirsingNKernel n x) + ∑' n : ℕ, wirsingNKernel (n + 13) x :=
    (htn_sum.sum_add_tsum_nat_add 13).symm
  have hinv_cube_le : ∀ m : ℕ,
      1 / ((m : ℝ) + 14) ^ 3 ≤
        (1 / 2 : ℝ) * (1 / ((m : ℝ) + 13) ^ 2 - 1 / ((m : ℝ) + 14) ^ 2) := fun m ↦ by
    set k : ℝ := (m : ℝ) + 14
    have hk : 14 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (m : ℝ) + 13 = k - 1 by ring]
    have hpos1 : 0 < k - 1 := by linarith
    have hpos2 : 0 < k := by linarith
    field_simp [hpos1.ne', hpos2.ne']; nlinarith
  have htail_m : ∑' m : ℕ, wirsingMKernel (m + 13) x ≤ 1 / (2 * a ^ 2 * 13 ^ 2) := by
    have hsum_tail := (_root_.summable_nat_add_iff 13).mpr htm_sum
    have hmaj := wirsing_tail_hasSum (1 / (2 * a ^ 2))
    have hle_term : ∀ m : ℕ, wirsingMKernel (m + 13) x ≤
        (1 / (2 * a ^ 2)) * (1 / ((m : ℝ) + 13) ^ 2 - 1 / ((m : ℝ) + 14) ^ 2) := fun m ↦ by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_num : ((m + 13 : ℕ) : ℝ) + 1 = (m : ℝ) + 14 := by push_cast; ring
      have hm1 : 1 + ((m + 13 : ℕ) : ℝ) + x = (m : ℝ) + 14 + x := by push_cast; ring
      have hm2 : 2 + ((m + 13 : ℕ) : ℝ) + x = (m : ℝ) + 15 + x := by push_cast; ring
      have h12 := pow_le_pow_left₀ (by positivity)
        (by linarith : (m : ℝ) + 14 ≤ (m : ℝ) + 15 + x) 2
      have h23 : a ^ 2 * ((m : ℝ) + 14) ^ 2 ≤
          (a * ((m : ℝ) + 15 + x) + 1) * (a * ((m : ℝ) + 14 + x) + 1) := by
        have := mul_le_mul (by nlinarith : a * ((m : ℝ) + 14) ≤ a * ((m : ℝ) + 15 + x) + 1)
          (by nlinarith : a * ((m : ℝ) + 14) ≤ a * ((m : ℝ) + 14 + x) + 1)
          (by positivity) (by positivity)
        linarith
      have hden : a ^ 2 * ((m : ℝ) + 14) ^ 4 ≤
          ((m : ℝ) + 15 + x) ^ 2 * (a * ((m : ℝ) + 15 + x) + 1) *
            (a * ((m : ℝ) + 14 + x) + 1) := by
        have := mul_le_mul h12 h23 (by positivity) (by positivity); linarith
      dsimp [wirsingMKernel]; change _ ≤ _
      rw [hm_num, hm1, hm2]
      refine (div_le_div₀ (by positivity) le_rfl (by positivity) hden).trans ?_
      rw [show ((m : ℝ) + 14) / (a ^ 2 * ((m : ℝ) + 14) ^ 4) =
          (1 / a ^ 2) * (1 / ((m : ℝ) + 14) ^ 3) by
        have h14 : (m : ℝ) + 14 ≠ 0 := by positivity
        field_simp [ha.ne', h14]]
      exact (mul_le_mul_of_nonneg_left (hinv_cube_le m) (by positivity)).trans_eq (by ring)
    exact (hsum_tail.tsum_le_tsum hle_term hmaj.summable).trans_eq (by rw [hmaj.tsum_eq]; ring)
  have htail_n : ∑' n : ℕ, wirsingNKernel (n + 13) x ≤ (1 + x₁) / (2 * a ^ 2 * 14 * 13 ^ 2) := by
    have hsum_tail := (_root_.summable_nat_add_iff 13).mpr htn_sum
    have hmaj := wirsing_tail_hasSum ((1 + x₁) / (2 * a ^ 2 * 14))
    have hle_term : ∀ n : ℕ, wirsingNKernel (n + 13) x ≤
        ((1 + x₁) / (2 * a ^ 2 * 14)) *
          (1 / ((n : ℝ) + 13) ^ 2 - 1 / ((n : ℝ) + 14) ^ 2) := fun n ↦ by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn1 : 1 + ((n + 13 : ℕ) : ℝ) + x = (n : ℝ) + 14 + x := by push_cast; ring
      have hn2 : 2 + ((n + 13 : ℕ) : ℝ) + x = (n : ℝ) + 15 + x := by push_cast; ring
      have h12 : 14 * ((n : ℝ) + 14) ≤ ((n : ℝ) + 14 + x) * ((n : ℝ) + 15 + x) := by
        have := mul_le_mul (by linarith : (n : ℝ) + 14 ≤ (n : ℝ) + 14 + x)
          (by linarith : (14 : ℝ) ≤ (n : ℝ) + 15 + x) (by positivity) (by positivity)
        linarith
      have h3sq : a ^ 2 * ((n : ℝ) + 14) ^ 2 ≤ (a * ((n : ℝ) + 14 + x) + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity)
          (by nlinarith : a * ((n : ℝ) + 14) ≤ a * ((n : ℝ) + 14 + x) + 1) 2
        linarith
      have hden : a ^ 2 * 14 * ((n : ℝ) + 14) ^ 3 ≤
          ((n : ℝ) + 14 + x) * ((n : ℝ) + 15 + x) * (a * ((n : ℝ) + 14 + x) + 1) ^ 2 := by
        have := mul_le_mul h12 h3sq (by positivity) (by positivity); linarith
      dsimp [wirsingNKernel]; rw [hn1, hn2]
      have hstep : (1 + x) / (((n : ℝ) + 14 + x) * ((n : ℝ) + 15 + x) *
          (a * ((n : ℝ) + 14 + x) + 1) ^ 2) ≤ (1 + x₁) / (a ^ 2 * 14 * ((n : ℝ) + 14) ^ 3) :=
        div_le_div₀ (by linarith) (by linarith) (by positivity) hden
      refine hstep.trans ?_
      rw [show (1 + x₁) / (a ^ 2 * 14 * ((n : ℝ) + 14) ^ 3) =
          ((1 + x₁) / (a ^ 2 * 14)) * (1 / ((n : ℝ) + 14) ^ 3) by
        have h14 : (n : ℝ) + 14 ≠ 0 := by positivity
        field_simp [ha.ne', h14]]
      exact (mul_le_mul_of_nonneg_left (hinv_cube_le n) (by positivity)).trans_eq (by ring)
    exact (hsum_tail.tsum_le_tsum hle_term hmaj.summable).trans_eq (by rw [hmaj.tsum_eq]; ring)
  have hhead_m : ∑ m ∈ Finset.range 13, wirsingMKernel m x ≤
      ((wirsingSumNat 13 (fun m ↦ wirsingCeilDiv (wirsingMTermNum m)
        (wirsingMTermDen j m)) : ℕ) : ℝ) / (wirsingScale : ℝ) := by
    rw [← wirsingSumNat_cast, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hj0R : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h1sq := pow_le_pow_left₀ (by positivity) (by linarith : 2 + (m : ℝ) + x₀ ≤
      2 + (m : ℝ) + x) 2
    have h23 := mul_le_mul (by nlinarith : a * (2 + (m : ℝ) + x₀) + 1 ≤ a * (2 + (m : ℝ) + x) + 1)
      (by nlinarith : a * (1 + (m : ℝ) + x₀) + 1 ≤ a * (1 + (m : ℝ) + x) + 1)
      (by positivity) (by positivity)
    have hden : (2 + (m : ℝ) + x₀) ^ 2 * (a * (2 + (m : ℝ) + x₀) + 1) *
        (a * (1 + (m : ℝ) + x₀) + 1) ≤
        (2 + (m : ℝ) + x) ^ 2 * (a * (2 + (m : ℝ) + x) + 1) *
          (a * (1 + (m : ℝ) + x) + 1) := by
      have := mul_le_mul h1sq h23 (by positivity) (by positivity); linarith
    have hfrac : wirsingMKernel m x ≤
        ((wirsingMTermNum m : ℕ) : ℝ) / ((wirsingMTermDen j m : ℕ) : ℝ) := by
      rw [show ((wirsingMTermNum m : ℕ) : ℝ) / ((wirsingMTermDen j m : ℕ) : ℝ) =
          ((m : ℝ) + 1) / ((2 + (m : ℝ) + x₀) ^ 2 * (a * (2 + (m : ℝ) + x₀) + 1) *
            (a * (1 + (m : ℝ) + x₀) + 1)) by
        dsimp [wirsingMTermNum, wirsingMTermDen, x₀]; push_cast [ha_eq]; field_simp; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact hfrac.trans (div_le_wirsingCeilDiv (by dsimp [wirsingMTermDen]; positivity))
  have hhead_n : ∑ n ∈ Finset.range 13, wirsingNKernel n x ≤
      ((wirsingSumNat 13 (fun n ↦ wirsingCeilDiv (wirsingNTermNum j)
        (wirsingNTermDen j n)) : ℕ) : ℝ) / (wirsingScale : ℝ) := by
    rw [← wirsingSumNat_cast, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hj0R : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h12 := mul_le_mul (by linarith : 1 + (n : ℝ) + x₀ ≤ 1 + (n : ℝ) + x)
      (by linarith : 2 + (n : ℝ) + x₀ ≤ 2 + (n : ℝ) + x) (by positivity) (by positivity)
    have h3sq := pow_le_pow_left₀ (by positivity)
      (by nlinarith : a * (1 + (n : ℝ) + x₀) + 1 ≤ a * (1 + (n : ℝ) + x) + 1) 2
    have hden := mul_le_mul h12 h3sq (by positivity) (by positivity)
    have hfrac : wirsingNKernel n x ≤
        ((wirsingNTermNum j : ℕ) : ℝ) / ((wirsingNTermDen j n : ℕ) : ℝ) := by
      rw [show ((wirsingNTermNum j : ℕ) : ℝ) / ((wirsingNTermDen j n : ℕ) : ℝ) =
          (1 + x₁) / ((1 + (n : ℝ) + x₀) * (2 + (n : ℝ) + x₀) *
            (a * (1 + (n : ℝ) + x₀) + 1) ^ 2) by
        dsimp [wirsingNTermNum, wirsingNTermDen, x₀, x₁]; push_cast [ha_eq]; field_simp; ring]
      exact div_le_div₀ (by linarith) (by linarith) (by positivity) hden
    exact hfrac.trans (div_le_wirsingCeilDiv (by dsimp [wirsingNTermDen]; positivity))
  have htm_ceil : 1 / (2 * a ^ 2 * 13 ^ 2) ≤
      ((wirsingCeilDiv 50 28561 : ℕ) : ℝ) / (wirsingScale : ℝ) := by
    rw [show 1 / (2 * a ^ 2 * 13 ^ 2) = ((50 : ℕ) : ℝ) / ((28561 : ℕ) : ℝ) by
      rw [ha_eq]; norm_num]
    exact div_le_wirsingCeilDiv (by decide)
  have htn_ceil : (1 + x₁) / (2 * a ^ 2 * 14 * 13 ^ 2) ≤
      ((wirsingCeilDiv (25 * (25 + j)) (12 * 14 * 28561) : ℕ) : ℝ) / (wirsingScale : ℝ) := by
    rw [show (1 + x₁) / (2 * a ^ 2 * 14 * 13 ^ 2) =
        ((25 * (25 + j) : ℕ) : ℝ) / ((12 * 14 * 28561 : ℕ) : ℝ) by
      dsimp [x₁]; push_cast [ha_eq]; ring]
    exact div_le_wirsingCeilDiv (by decide)
  have hax : (a + x) ^ 2 ≤ (a + x₁) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsum_m_nn : 0 ≤ ∑' m : ℕ, wirsingMKernel m x :=
    tsum_nonneg fun m ↦ by dsimp [wirsingMKernel]; positivity
  have hsum_n_nn : 0 ≤ ∑' n : ℕ, wirsingNKernel n x :=
    tsum_nonneg fun n ↦ by dsimp [wirsingNKernel]; positivity
  have hnat_R : (3 : ℝ) * (((161 + 5 * j : ℕ) : ℝ) ^ 2) * ((wirsingTotalNat j : ℕ) : ℝ) ≤
      (120 : ℝ) ^ 2 * (wirsingScale : ℝ) := by
    exact_mod_cast wirsingTotalNat_le hj_lt
  have hax₁_eq : (a + x₁) ^ 2 = ((161 + 5 * j : ℕ) : ℝ) ^ 2 / (120 : ℝ) ^ 2 := by
    dsimp [x₁]; push_cast [ha_eq]; ring
  calc
    (a + x) ^ 2 * ((∑' m : ℕ, wirsingMKernel m x) + ∑' n : ℕ, wirsingNKernel n x)
      ≤ (a + x₁) ^ 2 * ((∑' m : ℕ, wirsingMKernel m x) + ∑' n : ℕ, wirsingNKernel n x) :=
        mul_le_mul_of_nonneg_right hax (add_nonneg hsum_m_nn hsum_n_nn)
    _ ≤ (a + x₁) ^ 2 * (((wirsingTotalNat j : ℕ) : ℝ) / (wirsingScale : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have htot : ((wirsingTotalNat j : ℕ) : ℝ) / (wirsingScale : ℝ) =
            ((wirsingSumNat 13 (fun m ↦ wirsingCeilDiv (wirsingMTermNum m)
                (wirsingMTermDen j m)) : ℕ) : ℝ) / (wirsingScale : ℝ) +
              ((wirsingCeilDiv 50 28561 : ℕ) : ℝ) / (wirsingScale : ℝ) +
              ((wirsingSumNat 13 (fun n ↦ wirsingCeilDiv (wirsingNTermNum j)
                (wirsingNTermDen j n)) : ℕ) : ℝ) / (wirsingScale : ℝ) +
              ((wirsingCeilDiv (25 * (25 + j)) (12 * 14 * 28561) : ℕ) : ℝ) /
                (wirsingScale : ℝ) := by
          dsimp [wirsingTotalNat]; push_cast; ring
        rw [htot]
        linarith [hsplit_m, hsplit_n, hhead_m, htail_m, hhead_n, htail_n, htm_ceil, htn_ceil]
    _ ≤ (1 / 3 : ℝ) := by
        rw [hax₁_eq, div_mul_div_comm,
          div_le_iff₀ (by norm_num [wirsingScale] : (0 : ℝ) < 120 ^ 2 * wirsingScale)]
        linarith [hnat_R]

/-! ## Section 4: One-Step and Iterated `(1 / 3)^n` Wirsing Contraction Theorems -/

/-- **One-Step Wirsing Weighted Derivative Contraction**: for any `u` differentiable on `[0, 1]`
with continuous derivative `u'` bounded in Wirsing's weighted norm `(a + t)² |u'(t)| ≤ K`,
`gaussMarkovOpDeriv u u'` satisfies `(a + x)² |gaussMarkovOpDeriv u u' x| ≤ (1 / 3) * K`
everywhere on `[0, 1]`. -/
theorem wirsing_gaussMarkovOp_derivative_contraction {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1)) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + t) ^ 2 * |u' t| ≤ K) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      (wirsingWeightShift + x) ^ 2 * |gaussMarkovOpDeriv u u' x| ≤ (1 / 3 : ℝ) * K := by
  set a : ℝ := wirsingWeightShift
  have ha : 0 < a := wirsingWeightShift_pos
  have hK0 : 0 ≤ K :=
    le_trans (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hK 0 (by norm_num))
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  rw [gaussMarkovOpDeriv_eq_abel hu hu' hx]
  have htm_sum := summable_wirsingMKernel hx
  have htn_sum := summable_wirsingNKernel hx
  let A_fn : ℕ → ℝ := fun m ↦
    ((m : ℝ) + 1) / (2 + (m : ℝ) + x) ^ 2 *
      (u (1 / (1 + (m : ℝ) + x)) - u (1 / (2 + (m : ℝ) + x)))
  let B_fn : ℕ → ℝ := fun n ↦
    ((1 + x) / ((1 + (n : ℝ) + x) ^ 3 * (2 + (n : ℝ) + x))) * u' (1 / (1 + (n : ℝ) + x))
  have hA_le : ∀ m : ℕ, ‖A_fn m‖ ≤ K * wirsingMKernel m x := fun m ↦ by
    rw [Real.norm_eq_abs]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1_pos : 0 < 1 + (m : ℝ) + x := by linarith
    have h2_pos : 0 < 2 + (m : ℝ) + x := by linarith
    have harg1 : 1 / (2 + (m : ℝ) + x) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one h2_pos).mpr (by linarith)⟩
    have hle : 1 / (2 + (m : ℝ) + x) ≤ 1 / (1 + (m : ℝ) + x) :=
      one_div_le_one_div_of_le h1_pos (by linarith)
    have hdiff := abs_sub_le_inv_diff_of_weighted_deriv hu hK harg1 (div_add_mem_Icc m hx) hle
    have hA_pos : 0 < a * (1 + (m : ℝ) + x) + 1 := by positivity
    have hB_pos : 0 < a * (2 + (m : ℝ) + x) + 1 := by positivity
    have hb1 : a + 1 / (1 + (m : ℝ) + x) = (a * (1 + (m : ℝ) + x) + 1) / (1 + (m : ℝ) + x) := by
      field_simp [h1_pos.ne']
    have hb2 : a + 1 / (2 + (m : ℝ) + x) = (a * (2 + (m : ℝ) + x) + 1) / (2 + (m : ℝ) + x) := by
      field_simp [h2_pos.ne']
    have hinv_alg : 1 / (a + 1 / (2 + (m : ℝ) + x)) - 1 / (a + 1 / (1 + (m : ℝ) + x)) =
        1 / ((a * (2 + (m : ℝ) + x) + 1) * (a * (1 + (m : ℝ) + x) + 1)) := by
      rw [hb1, hb2, one_div_div, one_div_div]; field_simp [hA_pos.ne', hB_pos.ne']; ring
    change |u (1 / (1 + (m : ℝ) + x)) - u (1 / (2 + (m : ℝ) + x))| ≤
        K * (1 / (a + 1 / (2 + (m : ℝ) + x)) - 1 / (a + 1 / (1 + (m : ℝ) + x))) at hdiff
    rw [hinv_alg] at hdiff
    dsimp [A_fn, wirsingMKernel]
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq ?_
    dsimp [a]; field_simp [h2_pos.ne', hA_pos.ne', hB_pos.ne']
  have hB_le : ∀ n : ℕ, ‖B_fn n‖ ≤ K * wirsingNKernel n x := fun n ↦ by
    rw [Real.norm_eq_abs]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1_pos : 0 < 1 + (n : ℝ) + x := by linarith
    have h2_pos : 0 < 2 + (n : ℝ) + x := by linarith
    have hpos_wt : 0 < (a + 1 / (1 + (n : ℝ) + x)) ^ 2 := by positivity
    have hu'_le : |u' (1 / (1 + (n : ℝ) + x))| ≤ K / (a + 1 / (1 + (n : ℝ) + x)) ^ 2 :=
      (le_div_iff₀' hpos_wt).mpr (hK _ (div_add_mem_Icc n hx))
    have hb1 : a + 1 / (1 + (n : ℝ) + x) = (a * (1 + (n : ℝ) + x) + 1) / (1 + (n : ℝ) + x) := by
      field_simp [h1_pos.ne']
    have hA_pos : 0 < a * (1 + (n : ℝ) + x) + 1 := by positivity
    have halg : (1 + x) / ((1 + (n : ℝ) + x) ^ 3 * (2 + (n : ℝ) + x)) *
        (K / (a + 1 / (1 + (n : ℝ) + x)) ^ 2) = K * wirsingNKernel n x := by
      dsimp [wirsingNKernel]
      change _ = K * ((1 + x) / ((1 + (n : ℝ) + x) * (2 + (n : ℝ) + x) *
        (a * (1 + (n : ℝ) + x) + 1) ^ 2))
      rw [hb1, div_pow, div_div_eq_mul_div]
      field_simp [h1_pos.ne', h2_pos.ne', hA_pos.ne']
    dsimp [B_fn]; rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu'_le (by positivity)).trans_eq halg
  have hA_sum : Summable (fun m ↦ ‖A_fn m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hA_le (htm_sum.mul_left K)
  have hB_sum : Summable (fun n ↦ ‖B_fn n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hB_le (htn_sum.mul_left K)
  have hA_abs : |∑' m : ℕ, A_fn m| ≤ K * ∑' m : ℕ, wirsingMKernel m x := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hA_sum).trans
      ((hA_sum.tsum_le_tsum hA_le (htm_sum.mul_left K)).trans_eq tsum_mul_left)
  have hB_abs : |∑' n : ℕ, B_fn n| ≤ K * ∑' n : ℕ, wirsingNKernel n x := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hB_sum).trans
      ((hB_sum.tsum_le_tsum hB_le (htn_sum.mul_left K)).trans_eq tsum_mul_left)
  have hcomb : |-(∑' m : ℕ, A_fn m) - ∑' n : ℕ, B_fn n| ≤
      K * ((∑' m : ℕ, wirsingMKernel m x) + ∑' n : ℕ, wirsingNKernel n x) := by
    have htri := abs_sub (-(∑' m : ℕ, A_fn m)) (∑' n : ℕ, B_fn n)
    rw [abs_neg] at htri; linarith [hA_abs, hB_abs]
  refine (mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)).trans ?_
  rw [show (a + x) ^ 2 * (K * ((∑' m : ℕ, wirsingMKernel m x) + ∑' n : ℕ, wirsingNKernel n x)) =
      K * ((a + x) ^ 2 * ((∑' m : ℕ, wirsingMKernel m x) + ∑' n : ℕ, wirsingNKernel n x)) by
    ring]
  exact (mul_le_mul_of_nonneg_left (wirsing_kernel_sum_le_one_third hx) hK0).trans_eq (mul_comm _ _)

/-- **Iterated Wirsing `C¹` Contraction**: for every `n : ℕ`, the `n`-th iterate
`(GenContFract.gaussMarkovOp)^[n] u` is differentiable on `[0, 1]` with continuous derivative `v'`
satisfying `(a + x)² |v'(x)| ≤ (1 / 3)^n * K`. -/
theorem wirsing_gaussMarkovOp_iterate_derivative_contraction (n : ℕ) {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1)) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + t) ^ 2 * |u' t| ≤ K) :
    ∃ v' : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ((GenContFract.gaussMarkovOp)^[n] u) (v' x) (Icc (0 : ℝ) 1) x) ∧
      ContinuousOn v' (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + x) ^ 2 * |v' x| ≤ (1 / 3 : ℝ) ^ n * K := by
  induction n with
  | zero => exact ⟨u', hu, hu', fun x hx ↦ by simpa using hK x hx⟩
  | succ m ih =>
    obtain ⟨v', hv', hv'_cont, hv'_bd⟩ := ih
    obtain ⟨hstep_deriv, hstep_cont⟩ := hasDerivWithinAt_gaussMarkovOp hv' hv'_cont
    have hstep_bd := wirsing_gaussMarkovOp_derivative_contraction hv' hv'_cont hv'_bd
    refine ⟨gaussMarkovOpDeriv ((GenContFract.gaussMarkovOp)^[m] u) v', ?_, hstep_cont, ?_⟩
    · intro x hx; rw [Function.iterate_succ_apply']; exact hstep_deriv x hx
    · intro x hx
      exact (hstep_bd x hx).trans_eq (by rw [pow_succ']; ring)

private lemma gaussMeasure_integral_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂GenContFract.gaussMeasure =
      ∫ x in Icc (0 : ℝ) 1, f x * GenContFract.gaussDensity x := by
  let w : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (GenContFract.gaussDensity x)
  have hw_meas : Measurable w := GenContFract.measurable_gaussDensity.real_toNNReal
  have hw_eq : (fun x ↦ ENNReal.ofReal (GenContFract.genGaussDensity 1 x)) =
      fun x ↦ (w x : ENNReal) := by
    ext x; rw [← GenContFract.gaussDensity_def]; rfl
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def, hw_eq,
    integral_withDensity_eq_integral_smul (f := w) hw_meas f]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hpos : 0 ≤ GenContFract.gaussDensity x := GenContFract.gaussDensity_nonneg hx.1
  simp [w, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hpos, mul_comm]

private theorem wirsing_gaussMarkovOp_iterate_integral_eq (n : ℕ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    ∫ x, ((GenContFract.gaussMarkovOp)^[n] u) x ∂GenContFract.gaussMeasure =
      ∫ x, u x ∂GenContFract.gaussMeasure := by
  rw [gaussMeasure_integral_eq, gaussMeasure_integral_eq]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', GenContFract.gaussMarkovOp_def]
    have hcont : ContinuousOn ((GenContFract.genGaussMarkovOp 1)^[m] u) (Icc (0 : ℝ) 1) :=
      GenContFract.continuousOn_iterate_genGaussMarkovOp le_rfl m hu
    have hstep := GenContFract.setIntegral_genGaussMarkovOp_mul_density_of_continuousOn
      (N := 1) le_rfl hcont
    rw [Nat.cast_one, ← funext GenContFract.gaussDensity_def] at hstep
    rw [GenContFract.gaussMarkovOp_def] at ih
    exact hstep.trans ih

/-- **Wirsing `(1 / 3)^n` Lipschitz and Supremum Contraction**: for `u` differentiable on `[0, 1]`
with continuous derivative `u'` satisfying `(wirsingWeightShift + t)² |u'(t)| ≤ K`, the `n`-th
iterate `(gaussMarkovOp)^[n] u` is Lipschitz with constant `(1 / 3)^n * (K / a²)` and satisfies
`|(gaussMarkovOp^[n] u)(x) - ∫ u dμ_G| ≤ (1 / 3)^n * (K / a²)` uniformly on `[0, 1]`. -/
theorem wirsing_gaussMarkovOp_iterate_sup_decay (n : ℕ) {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (0 : ℝ) 1) x)
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1)) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + t) ^ 2 * |u' t| ≤ K) :
    LipschitzOnWith (Real.toNNReal ((1 / 3 : ℝ) ^ n * (K / wirsingWeightShift ^ 2)))
        ((GenContFract.gaussMarkovOp)^[n] u) (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |((GenContFract.gaussMarkovOp)^[n] u) x - ∫ y, u y ∂GenContFract.gaussMeasure| ≤
          (1 / 3 : ℝ) ^ n * (K / wirsingWeightShift ^ 2) := by
  obtain ⟨v', hv', _, hv'_bd⟩ := wirsing_gaussMarkovOp_iterate_derivative_contraction n hu hu' hK
  set u_n : ℝ → ℝ := (GenContFract.gaussMarkovOp)^[n] u
  set a : ℝ := wirsingWeightShift
  have ha : 0 < a := wirsingWeightShift_pos
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hK 0 (by norm_num))
  set L : ℝ := (1 / 3 : ℝ) ^ n * (K / a ^ 2)
  have hL0 : 0 ≤ L := by positivity
  have hv'_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖v' t‖ ≤ L := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hle1 : |v' t| ≤ ((a + t) ^ 2 * |v' t|) / a ^ 2 := (le_div_iff₀ ha2).mpr (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1]) (abs_nonneg _))
    exact (hle1.trans (div_le_div_of_nonneg_right (hv'_bd t ht) ha2.le)).trans_eq
      (by dsimp [L]; ring)
  have hlip : LipschitzOnWith (Real.toNNReal L) u_n (Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.coe_toNNReal L hL0, Real.dist_eq, Real.dist_eq]
    have hsub := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hv' t ht) hv'_le hy hx
    simpa only [Real.norm_eq_abs] using hsub
  refine ⟨hlip, ?_⟩
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hun_cont : ContinuousOn u_n (Icc (0 : ℝ) 1) := fun t ht ↦ (hv' t ht).continuousWithinAt
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn hne hun_cont
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := isCompact_Icc.exists_isMaxOn hne hun_cont
  set I : ℝ := ∫ y, u y ∂GenContFract.gaussMeasure
  have hI_eq : I = ∫ y in Icc (0 : ℝ) 1, u_n y * GenContFract.gaussDensity y := by
    dsimp [I, u_n]
    rw [← wirsing_gaussMarkovOp_iterate_integral_eq n hu_cont, gaussMeasure_integral_eq]
  have hdens_cont : ContinuousOn GenContFract.gaussDensity (Icc (0 : ℝ) 1) := by
    rw [funext GenContFract.gaussDensity_def]
    exact GenContFract.continuousOn_genGaussDensity_unit zero_lt_one
  have hint_prod : IntegrableOn (fun y ↦ u_n y * GenContFract.gaussDensity y)
      (Icc (0 : ℝ) 1) volume := (hun_cont.mul hdens_cont).integrableOn_Icc
  have hint_dens : IntegrableOn GenContFract.gaussDensity (Icc (0 : ℝ) 1) volume := by
    simpa only [funext GenContFract.gaussDensity_def] using
      GenContFract.integrableOn_genGaussDensity_unit zero_lt_one
  have hmin_le_I : u_n y_min ≤ I := by
    have hmono := setIntegral_mono_on (hint_dens.const_mul (u_n y_min)) hint_prod measurableSet_Icc
      fun y hy ↦ mul_le_mul_of_nonneg_right (hy_min hy) (GenContFract.gaussDensity_nonneg hy.1)
    rwa [integral_const_mul, GenContFract.setIntegral_gaussDensity_unit, mul_one, ← hI_eq] at hmono
  have hI_le_max : I ≤ u_n y_max := by
    have hmono := setIntegral_mono_on hint_prod (hint_dens.const_mul (u_n y_max)) measurableSet_Icc
      fun y hy ↦ mul_le_mul_of_nonneg_right (hy_max hy) (GenContFract.gaussDensity_nonneg hy.1)
    rwa [integral_const_mul, GenContFract.setIntegral_gaussDensity_unit, mul_one, ← hI_eq] at hmono
  have hy₀ : ∃ y₀ ∈ Icc (0 : ℝ) 1, u_n y₀ = I := by
    rcases le_total y_min y_max with hle | hle
    · have hsub : Icc y_min y_max ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hy_min_mem.1 hy_max_mem.2
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
        intermediate_value_Icc hle (hun_cont.mono hsub) ⟨hmin_le_I, hI_le_max⟩
      exact ⟨y₀, hsub hy₀_mem, hy₀_eq⟩
    · have hsub : Icc y_max y_min ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hy_max_mem.1 hy_min_mem.2
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
        intermediate_value_Icc' hle (hun_cont.mono hsub) ⟨hmin_le_I, hI_le_max⟩
      exact ⟨y₀, hsub hy₀_mem, hy₀_eq⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hy₀
  intro x hx
  have hdist := hlip.dist_le_mul x hx y₀ hy₀_mem
  have hxy : dist x y₀ ≤ 1 := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy₀_mem.1, hy₀_mem.2]
  rw [← hy₀_eq, ← Real.dist_eq]
  exact hdist.trans ((mul_le_mul_of_nonneg_left hxy (NNReal.coe_nonneg _)).trans_eq
    (by rw [mul_one, Real.coe_toNNReal L hL0]))

/-- **Wirsing `(1 / 3)^n` Decay for the Perron--Frobenius Transfer Operator**: for `f`
differentiable on `[0, 1]` with continuous derivative `f'` satisfying
`(wirsingWeightShift + t)² |f(t) + (1 + t) f'(t)| ≤ K`, `gaussTransferOp^[n] f` converges to
`(∫_{[0, 1]} f) * gaussDensity` at rate `(1 / 3)^n * (K / a²) * gaussDensity x`. -/
theorem wirsing_gaussTransferOp_iterate_sup_decay (n : ℕ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc (0 : ℝ) 1) x)
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1)) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1,
      (wirsingWeightShift + t) ^ 2 * |f t + (1 + t) * f' t| ≤ K)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |((GenContFract.gaussTransferOp)^[n] f) x -
        (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x| ≤
      (1 / 3 : ℝ) ^ n * (K / wirsingWeightShift ^ 2) * GenContFract.gaussDensity x := by
  let u : ℝ → ℝ := fun t ↦ (1 + t) * f t
  let u' : ℝ → ℝ := fun t ↦ f t + (1 + t) * f' t
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ 1 + s) 1 (Icc (0 : ℝ) 1) t :=
      ((hasDerivAt_id t).const_add (1 : ℝ)).hasDerivWithinAt
    exact (hlin.mul (hf t ht)).congr_deriv (by dsimp [u']; ring)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hu' : ContinuousOn u' (Icc (0 : ℝ) 1) :=
    hf_cont.add ((continuousOn_const.add continuousOn_id).mul hf')
  have hdecay := (wirsing_gaussMarkovOp_iterate_sup_decay n hu hu' hK).2 x hx
  have hconj : ((GenContFract.gaussTransferOp)^[n] f) x =
      ((GenContFract.gaussMarkovOp)^[n] u) x * (1 + x)⁻¹ := by
    rw [GenContFract.gaussTransferOp_def, GenContFract.gaussMarkovOp_def]
    simpa [u, GenContFract.genGaussKernel_def] using
      GenContFract.iterate_genGaussTransferOp_eq (N := 1) le_rfl n f hx
  have hmean : ∫ y, u y ∂GenContFract.gaussMeasure =
      (Real.log 2)⁻¹ * ∫ y in Icc (0 : ℝ) 1, f y := by
    rw [gaussMeasure_integral_eq]
    have hcongr : EqOn (fun y ↦ u y * GenContFract.gaussDensity y)
        (fun y ↦ (Real.log 2)⁻¹ * f y) (Icc (0 : ℝ) 1) := fun y hy ↦ by
      have h1y : 1 + y ≠ 0 := by linarith [hy.1]
      dsimp [u]; rw [GenContFract.gaussDensity_eq]; field_simp [h1y]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
  have hdiff : ((GenContFract.gaussTransferOp)^[n] f) x -
      (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x =
      (((GenContFract.gaussMarkovOp)^[n] u) x - ∫ y, u y ∂GenContFract.gaussMeasure) *
        (1 + x)⁻¹ := by
    rw [hconj, hmean, GenContFract.gaussDensity_eq, mul_inv]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hinv : (1 + x)⁻¹ ≤ GenContFract.gaussDensity x := by
    rw [GenContFract.gaussDensity_eq]
    exact inv_anti₀ (mul_pos hlog2_pos (by linarith [hx.1])) (by nlinarith [hx.1])
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hK 0 (by norm_num))
  have hx0 : 0 ≤ x := hx.1
  have h1x_nn : 0 ≤ (1 + x)⁻¹ := by positivity
  rw [hdiff, abs_mul, abs_of_nonneg h1x_nn]
  exact (mul_le_mul_of_nonneg_right hdecay h1x_nn).trans
    (mul_le_mul_of_nonneg_left hinv (by positivity))

/-- **Wirsing `(1 / 3)^n` Gauss--Kuzmin Theorem for the Lebesgue CDF**: uniform geometric
convergence `(529 / 169) * (1 / 3)^n * log(1 + t)` for `vol({y ∈ [0, 1] : T^n(y) ≤ t})`
to `GenContFract.gaussCDF t`. -/
theorem wirsing_lebesgue_cdf_geometric_decay (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |volume.real {y ∈ Icc (0 : ℝ) 1 | (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} -
        GenContFract.gaussCDF t| ≤
      (529 / 169 : ℝ) * (1 / 3 : ℝ) ^ n * Real.log (1 + t) := by
  have hset : {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} =
      ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 t) ∩ Icc (0 : ℝ) 1 := by
    have hnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ (GenContFract.gaussMap : ℝ → ℝ)^[n] y := by
      cases n with
      | zero => exact fun _ hy ↦ hy.1
      | succ m => intro y _; rw [Function.iterate_succ_apply']; exact GenContFract.gaussMap_nonneg _
    ext y; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨hy, hle⟩ ↦ ⟨⟨hnn y hy, hle⟩, hy⟩, fun ⟨⟨_, hle⟩, hy⟩ ↦ ⟨hy, hle⟩⟩
  have hmeas_Icc : MeasurableSet (Icc (0 : ℝ) t) := measurableSet_Icc
  have hvol_eq : volume.real {y ∈ Icc (0 : ℝ) 1 | (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} =
      ∫ x in Icc (0 : ℝ) t, ((GenContFract.gaussTransferOp)^[n] (fun _ ↦ 1)) x := by
    rw [hset]
    have hpre := GenContFract.setIntegral_preimage_iterate_genGaussMap (N := 1) le_rfl n hmeas_Icc
      (f := fun _ : ℝ ↦ (1 : ℝ)) (Mf := 1) aestronglyMeasurable_const fun _ _ ↦ by norm_num
    have hmap : (GenContFract.gaussMap : ℝ → ℝ) = GenContFract.genGaussMap 1 :=
      funext GenContFract.gaussMap_def
    simp only [Nat.cast_one, ← hmap, ← GenContFract.gaussTransferOp_def,
      setIntegral_const, smul_eq_mul, mul_one] at hpre
    rw [inter_eq_left.mpr (Icc_subset_Icc le_rfl ht.2)] at hpre
    simpa [Measure.real_def, Measure.restrict_apply MeasurableSet.univ] using hpre
  have hcdf_eq : GenContFract.gaussCDF t = ∫ x in Icc (0 : ℝ) t, GenContFract.gaussDensity x := by
    have h := GenContFract.setIntegral_genGaussDensity_Icc zero_lt_one le_rfl ht.1
    simpa [GenContFract.gaussDensity_def, GenContFract.gaussCDF_def] using h.symm
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hcont_fn : ContinuousOn ((GenContFract.gaussTransferOp)^[n] (fun _ ↦ 1)) (Icc 0 1) := by
    rw [GenContFract.gaussTransferOp_def]
    exact GenContFract.continuousOn_iterate_genGaussTransferOp le_rfl n continuousOn_const
  have hcont_dens : ContinuousOn GenContFract.gaussDensity (Icc (0 : ℝ) 1) := by
    rw [funext GenContFract.gaussDensity_def]
    exact GenContFract.continuousOn_genGaussDensity_unit zero_lt_one
  have hint_fn : IntegrableOn ((GenContFract.gaussTransferOp)^[n] (fun _ ↦ 1)) (Icc (0 : ℝ) t) :=
    (hcont_fn.mono hsub).integrableOn_Icc
  have hint_dens : IntegrableOn GenContFract.gaussDensity (Icc (0 : ℝ) t) :=
    (hcont_dens.mono hsub).integrableOn_Icc
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (1 + x)⁻¹) (Icc (0 : ℝ) t) :=
    ((continuousOn_const.add continuousOn_id).inv₀
      fun x hx ↦ ne_of_gt (by linarith [hx.1] : (0 : ℝ) < 1 + x)).integrableOn_Icc
  have hpw : ∀ x ∈ Icc (0 : ℝ) t,
      ‖((GenContFract.gaussTransferOp)^[n] (fun _ ↦ 1)) x - GenContFract.gaussDensity x‖ ≤
        ((529 / 169 : ℝ) * (1 / 3 : ℝ) ^ n) * (1 + x)⁻¹ := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx.1
    rw [Real.norm_eq_abs]
    have hconj : ((GenContFract.gaussTransferOp)^[n] (fun _ ↦ (1 : ℝ))) x =
        ((GenContFract.gaussMarkovOp)^[n] (fun y : ℝ ↦ 1 + y)) x * (1 + x)⁻¹ := by
      rw [GenContFract.gaussTransferOp_def, GenContFract.gaussMarkovOp_def]
      simpa [GenContFract.genGaussKernel_def] using
        GenContFract.iterate_genGaussTransferOp_eq (N := 1) le_rfl n (fun _ ↦ 1) (hsub hx)
    have hmean_id : ∫ y, (1 + y) ∂GenContFract.gaussMeasure = (Real.log 2)⁻¹ := by
      rw [gaussMeasure_integral_eq]
      have hcongr : EqOn (fun y ↦ (1 + y) * GenContFract.gaussDensity y)
          (fun _ ↦ (Real.log 2)⁻¹) (Icc (0 : ℝ) 1) := fun y hy ↦ by
        have h1y : 1 + y ≠ 0 := by linarith [hy.1]
        dsimp only; rw [GenContFract.gaussDensity_eq]; field_simp [h1y]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real_def,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    have hu_deriv : ∀ y ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ 1 + s) 1 (Icc (0 : ℝ) 1) y :=
      fun y _ ↦ ((hasDerivAt_id y).const_add (1 : ℝ)).hasDerivWithinAt
    have hK_u : ∀ s ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + s) ^ 2 * |(1 : ℝ)| ≤ (529 / 100 : ℝ) :=
      fun s hs ↦ by rw [abs_one, mul_one, wirsingWeightShift_def]; nlinarith [hs.1, hs.2]
    have hdec := (wirsing_gaussMarkovOp_iterate_sup_decay n hu_deriv continuousOn_const hK_u).2
      x (hsub hx)
    rw [hmean_id] at hdec
    have hdiff : ((GenContFract.gaussTransferOp)^[n] (fun _ ↦ (1 : ℝ))) x -
        GenContFract.gaussDensity x =
        (((GenContFract.gaussMarkovOp)^[n] (fun y : ℝ ↦ 1 + y)) x - (Real.log 2)⁻¹) *
          (1 + x)⁻¹ := by
      rw [hconj, GenContFract.gaussDensity_eq, mul_inv]; ring
    have h1x_nn : 0 ≤ (1 + x)⁻¹ := by positivity
    rw [hdiff, abs_mul, abs_of_nonneg h1x_nn]
    exact (mul_le_mul_of_nonneg_right hdec h1x_nn).trans_eq (by rw [wirsingWeightShift_def]; ring)
  have hint_log : ∫ x in Icc (0 : ℝ) t, (1 + x)⁻¹ = Real.log (1 + t) := by
    rw [GenContFract.setIntegral_inv_add_Icc zero_lt_one le_rfl ht.1, add_zero, Real.log_one,
      sub_zero]
  rw [hvol_eq, hcdf_eq, ← integral_sub hint_fn hint_dens, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on (hint_fn.sub hint_dens).norm
    (hint_inv.const_mul ((529 / 169 : ℝ) * (1 / 3 : ℝ) ^ n)) hmeas_Icc hpw).trans_eq ?_
  rw [integral_const_mul, hint_log]

/-- Non-degenerate witness for Wirsing's `C¹` contraction: on `u(x) = x`,
`(a + x)² |u'(x)| ≤ 529 / 100`, giving `(1 / 3)^n * (529 / 169)` supremum decay toward
`∫ y, y ∂gaussMeasure` and strictly sharper step-1 contraction rate `1 / 3 < 23 / 24`. -/
private theorem wirsing_contraction_witness (n : ℕ) :
    (∀ x ∈ Icc (0 : ℝ) 1,
        |((GenContFract.gaussMarkovOp)^[n] (fun t : ℝ ↦ t)) x -
            ∫ y, y ∂GenContFract.gaussMeasure| ≤
          (1 / 3 : ℝ) ^ n * (529 / 169 : ℝ)) ∧
      ((1 / 3 : ℝ) < (23 / 24 : ℝ)) := by
  have hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Icc (0 : ℝ) 1) x :=
    fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, (wirsingWeightShift + t) ^ 2 * |(1 : ℝ)| ≤ (529 / 100 : ℝ) :=
    fun t ht ↦ by rw [abs_one, mul_one, wirsingWeightShift_def]; nlinarith [ht.1, ht.2]
  have hdecay := (wirsing_gaussMarkovOp_iterate_sup_decay n hu continuousOn_const hK).2
  refine ⟨fun x hx ↦ ?_, by norm_num⟩
  have h1 := hdecay x hx
  have hconst : (529 / 100 : ℝ) / wirsingWeightShift ^ 2 = 529 / 169 := by
    rw [wirsingWeightShift_def]; norm_num
  rwa [hconst] at h1

end PaperLib.NumberTheory.ContinuedFractions
