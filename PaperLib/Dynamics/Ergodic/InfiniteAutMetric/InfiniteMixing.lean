/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.InfiniteAutMetric.HalmosMetric

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weak Metric and Infinite Mixing on `MeasureAlgebraAut μ`

This module defines the weak double-series metric `MeasureTheory.MeasureAlgebraAut.weakDist` and
the infinite-mixing predicate `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing` on measure-algebra
automorphisms of $\sigma$-finite measure spaces, together with continuity of `weakDist` with respect
to `HalmosAut`, conjugacy invariance, sequential density criteria, triviality of invariant sets,
and aperiodicity of realizations.

## Main declarations

- `MeasureTheory.MeasureAlgebraAut.weakDist`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_def`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_summable`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_nonneg`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_self`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_comm`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_triangle`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_le`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_le_admissibleHalmosDist`,
  `MeasureTheory.MeasureAlgebraAut.continuous_weakDist_halmosAut`.
- `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing`,
  `MeasureTheory.MeasureAlgebraAut.isInfiniteMixing_def`,
  `MeasureTheory.MeasureAlgebraAut.isInfiniteMixing_iff`,
  `MeasureTheory.MeasureAlgebraAut.isInfiniteMixing_inv_iff`,
  `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing.conj`,
  `MeasureTheory.MeasureAlgebraAut.isInfiniteMixing_conj_iff`,
  `MeasureTheory.MeasureAlgebraAut.isInfiniteMixing_iff_dense`,
  `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing.eq_bot_of_invariant`,
  `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing.measure_eq_zero_of_invariant`,
  `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing.isAperiodic_of_realization`.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

namespace MeasureAlgebraAut

section WeakAndInfiniteMixing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weak double-series pseudometric/metric `d_w(Φ, Ψ)` on `MeasureAlgebraAut μ` relative to an
admissible dense sequence `A : MeasureAlgebra.AdmissibleDenseSeq μ`. -/
noncomputable def weakDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) : ℝ :=
  ∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
    |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
      ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal|

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.weakDist`. -/
theorem weakDist_def (A : MeasureAlgebra.AdmissibleDenseSeq μ) (Φ Ψ : MeasureAlgebraAut μ) :
    weakDist A Φ Ψ = ∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
      |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
        ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| :=
  rfl

/-- Nonnegativity of each summand in `weakDist`. -/
theorem weakDist_term_nonneg (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) (p : ℕ × ℕ) :
    0 ≤ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
      |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
        ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| := by
  positivity

private lemma weakDist_term_le_prod (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) (p : ℕ × ℕ) :
    (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
      |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
        ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| ≤
      (2 : ℝ)⁻¹ ^ (p.1 + 1) * ((2 : ℝ)⁻¹ ^ (p.2 + 1) * (A.seq p.2).measure.toReal) := by
  have hp2 : (A.seq p.2).measure < ⊤ := A.measure_lt_top p.2
  have h1 : ((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal ≤ (A.seq p.2).measure.toReal :=
    ENNReal.toReal_mono hp2.ne (MeasureAlgebra.measure_mono inf_le_right)
  have h2 : ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal ≤ (A.seq p.2).measure.toReal :=
    ENNReal.toReal_mono hp2.ne (MeasureAlgebra.measure_mono inf_le_right)
  have habs : |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
      ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| ≤ (A.seq p.2).measure.toReal := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := (Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure)],
      by linarith [ENNReal.toReal_nonneg (a := (Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure)]⟩
  calc (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
        |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
          ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal|
      ≤ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * (A.seq p.2).measure.toReal :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (p.1 + 1) * ((2 : ℝ)⁻¹ ^ (p.2 + 1) * (A.seq p.2).measure.toReal) := by
        rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add, mul_assoc]

/-- Summability of `fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)`. -/
theorem summable_half_pow_succ : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) := by
  have heq : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i := by
    ext i; rw [pow_succ']
  rw [heq]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

/-- Exact value `∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) = 1`. -/
theorem tsum_half_pow_succ : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) = 1 := by
  have heq : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i : ℕ ↦ (2 : ℝ)⁻¹ * ((1 : ℝ) / 2) ^ i := by
    ext i; rw [pow_succ']; norm_num
  rw [heq, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- Summability of the defining series of `MeasureTheory.MeasureAlgebraAut.weakDist`. -/
theorem weakDist_summable (A : MeasureAlgebra.AdmissibleDenseSeq μ) (Φ Ψ : MeasureAlgebraAut μ) :
    Summable (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
      |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
        ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal|) :=
  Summable.of_nonneg_of_le (weakDist_term_nonneg A Φ Ψ) (weakDist_term_le_prod A Φ Ψ)
    (Summable.mul_of_nonneg summable_half_pow_succ A.summable_half_weight
      (fun _ ↦ by positivity) (fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg))

/-- Nonnegativity of `weakDist`. -/
theorem weakDist_nonneg (A : MeasureAlgebra.AdmissibleDenseSeq μ) (Φ Ψ : MeasureAlgebraAut μ) :
    0 ≤ weakDist A Φ Ψ :=
  tsum_nonneg (weakDist_term_nonneg A Φ Ψ)

/-- Distance from an automorphism to itself in `weakDist` is zero. -/
@[simp]
theorem weakDist_self (A : MeasureAlgebra.AdmissibleDenseSeq μ) (Φ : MeasureAlgebraAut μ) :
    weakDist A Φ Φ = 0 := by
  simp [weakDist_def]

/-- Symmetry of `weakDist`. -/
theorem weakDist_comm (A : MeasureAlgebra.AdmissibleDenseSeq μ) (Φ Ψ : MeasureAlgebraAut μ) :
    weakDist A Φ Ψ = weakDist A Ψ Φ := by
  simp only [weakDist_def, abs_sub_comm]

/-- Triangle inequality for `weakDist`. -/
theorem weakDist_triangle (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ Θ : MeasureAlgebraAut μ) :
    weakDist A Φ Θ ≤ weakDist A Φ Ψ + weakDist A Ψ Θ := by
  rw [weakDist_def, weakDist_def, weakDist_def,
    ← (weakDist_summable A Φ Ψ).tsum_add (weakDist_summable A Ψ Θ)]
  refine (weakDist_summable A Φ Θ).tsum_le_tsum (fun p ↦ ?_)
    ((weakDist_summable A Φ Ψ).add (weakDist_summable A Ψ Θ))
  calc (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
        |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
          ((Θ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal|
      ≤ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
        (|((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
            ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| +
          |((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
            ((Θ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
          |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
            ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| +
        (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
          |((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
            ((Θ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| := by
        ring

/-- Uniform upper bound `weakDist A Φ Ψ ≤ ∑' j, 2⁻¹ ^ (j + 1) * (A.seq j).measure.toReal`. -/
theorem weakDist_le (A : MeasureAlgebra.AdmissibleDenseSeq μ) (Φ Ψ : MeasureAlgebraAut μ) :
    weakDist A Φ Ψ ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (A.seq j).measure.toReal := by
  have hsum_prod : Summable (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + 1) *
      ((2 : ℝ)⁻¹ ^ (p.2 + 1) * (A.seq p.2).measure.toReal)) :=
    Summable.mul_of_nonneg summable_half_pow_succ A.summable_half_weight
      (fun _ ↦ by positivity) (fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have hprod : ∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + 1) *
      ((2 : ℝ)⁻¹ ^ (p.2 + 1) * (A.seq p.2).measure.toReal) =
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (A.seq j).measure.toReal := by
    rw [← tsum_mul_tsum_of_summable_norm summable_half_pow_succ.norm A.summable_half_weight.norm,
      tsum_half_pow_succ, one_mul]
  rw [← hprod, weakDist_def]
  exact (weakDist_summable A Φ Ψ).tsum_le_tsum (weakDist_term_le_prod A Φ Ψ) hsum_prod

/-- Domination of `weakDist` by `admissibleHalmosDist`:
`weakDist A Φ Ψ ≤ admissibleHalmosDist A Φ Ψ`. -/
theorem weakDist_le_admissibleHalmosDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    weakDist A Φ Ψ ≤ admissibleHalmosDist A Φ Ψ := by
  have hle_prod : ∀ p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
      |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
        ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal| ≤
      ((2 : ℝ)⁻¹ ^ (p.1 + 1) * ((Φ⁻¹ (A.seq p.1) ∆ Ψ⁻¹ (A.seq p.1)).measure).toReal) *
        (2 : ℝ)⁻¹ ^ (p.2 + 1) := by
    intro p
    have hinf := MeasureAlgebra.toReal_inf_sub_le_symmDiff
      (x := Φ⁻¹ (A.seq p.1)) (y := Ψ⁻¹ (A.seq p.1)) (z := A.seq p.2)
      (by simpa using A.measure_lt_top p.1) (by simpa using A.measure_lt_top p.1)
      (A.measure_lt_top p.2)
    calc (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
          |((Φ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal -
            ((Ψ⁻¹ (A.seq p.1) ⊓ A.seq p.2).measure).toReal|
        ≤ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * ((Φ⁻¹ (A.seq p.1) ∆ Ψ⁻¹ (A.seq p.1)).measure).toReal :=
          mul_le_mul_of_nonneg_left hinf (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ (p.1 + 1) * ((Φ⁻¹ (A.seq p.1) ∆ Ψ⁻¹ (A.seq p.1)).measure).toReal) *
            (2 : ℝ)⁻¹ ^ (p.2 + 1) := by
          rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add]; ring
  have hsum_inv : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
      ((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun i ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg)
        (by positivity)).trans (admissibleHalmosDist_term_le A Φ Ψ i))
      (A.summable_weight.mul_left 2)
  have hsum_prod : Summable (fun p : ℕ × ℕ ↦
      ((2 : ℝ)⁻¹ ^ (p.1 + 1) * ((Φ⁻¹ (A.seq p.1) ∆ Ψ⁻¹ (A.seq p.1)).measure).toReal) *
        (2 : ℝ)⁻¹ ^ (p.2 + 1)) :=
    Summable.mul_of_nonneg hsum_inv summable_half_pow_succ
      (fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg) (fun _ ↦ by positivity)
  have htsum_le : weakDist A Φ Ψ ≤ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) *
      ((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal := by
    have hprod : ∑' p : ℕ × ℕ,
        ((2 : ℝ)⁻¹ ^ (p.1 + 1) * ((Φ⁻¹ (A.seq p.1) ∆ Ψ⁻¹ (A.seq p.1)).measure).toReal) *
          (2 : ℝ)⁻¹ ^ (p.2 + 1) =
        ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) *
          ((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal := by
      rw [← tsum_mul_tsum_of_summable_norm hsum_inv.norm summable_half_pow_succ.norm,
        tsum_half_pow_succ, mul_one]
    rw [← hprod, weakDist_def]
    exact (weakDist_summable A Φ Ψ).tsum_le_tsum hle_prod hsum_prod
  refine htsum_le.trans (hsum_inv.tsum_le_tsum (fun i ↦ ?_) (admissibleHalmosDist_summable A Φ Ψ))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) (by positivity)

/-- Continuity of `weakDist A` on `HalmosAut A × HalmosAut A` when `μ` is $\sigma$-finite. -/
theorem continuous_weakDist_halmosAut [SigmaFinite μ] (A : MeasureAlgebra.AdmissibleDenseSeq μ) :
    Continuous (fun p : HalmosAut A × HalmosAut A ↦ weakDist A p.1.toAut p.2.toAut) := by
  rw [Metric.continuous_iff]
  intro ⟨Φ₀, Ψ₀⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨Φ, Ψ⟩ hdist ↦ ?_⟩
  have h1 : dist Φ Φ₀ < ε / 2 := (le_max_left _ _).trans_lt hdist
  have h2 : dist Ψ Ψ₀ < ε / 2 := (le_max_right _ _).trans_lt hdist
  have ht1 := weakDist_triangle A Φ.toAut Φ₀.toAut Ψ.toAut
  have ht2 := weakDist_triangle A Φ₀.toAut Ψ.toAut Ψ₀.toAut
  have ht3 := weakDist_triangle A Φ₀.toAut Ψ₀.toAut Ψ.toAut
  have ht4 := weakDist_triangle A Φ₀.toAut Φ.toAut Ψ.toAut
  have hw1 : weakDist A Φ.toAut Φ₀.toAut < ε / 2 :=
    (weakDist_le_admissibleHalmosDist A Φ.toAut Φ₀.toAut).trans_lt h1
  have hw2 : weakDist A Ψ.toAut Ψ₀.toAut < ε / 2 :=
    (weakDist_le_admissibleHalmosDist A Ψ.toAut Ψ₀.toAut).trans_lt h2
  rw [weakDist_comm A Ψ₀.toAut Ψ.toAut] at ht3
  rw [weakDist_comm A Φ₀.toAut Φ.toAut] at ht4
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- An automorphism `Φ : MeasureAlgebraAut μ` is **infinite mixing** if for all finite-measure
elements `a, b : MeasureAlgebra μ`, `((Φ⁻¹ ^ n) a ⊓ b).measure.toReal → 0` as `n → ∞`. -/
def IsInfiniteMixing (Φ : MeasureAlgebraAut μ) : Prop :=
  ∀ a b : MeasureAlgebra μ, a.measure < ⊤ → b.measure < ⊤ →
    Tendsto (fun n : ℕ ↦ (((Φ⁻¹ ^ n) a ⊓ b).measure).toReal) atTop (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.IsInfiniteMixing`. -/
theorem isInfiniteMixing_def (Φ : MeasureAlgebraAut μ) :
    IsInfiniteMixing Φ ↔
      ∀ a b : MeasureAlgebra μ, a.measure < ⊤ → b.measure < ⊤ →
        Tendsto (fun n : ℕ ↦ (((Φ⁻¹ ^ n) a ⊓ b).measure).toReal) atTop (𝓝 0) :=
  Iff.rfl

/-- Forward-iterate characterization of `IsInfiniteMixing`: `((Φ ^ n) b ⊓ a).measure.toReal → 0`
as `n → ∞` for all finite-measure `a, b`. -/
theorem isInfiniteMixing_iff {Φ : MeasureAlgebraAut μ} :
    IsInfiniteMixing Φ ↔
      ∀ a b : MeasureAlgebra μ, a.measure < ⊤ → b.measure < ⊤ →
        Tendsto (fun n : ℕ ↦ (((Φ ^ n) b ⊓ a).measure).toReal) atTop (𝓝 0) := by
  have heq : ∀ (a b : MeasureAlgebra μ) (n : ℕ),
      (((Φ⁻¹ ^ n) a ⊓ b).measure).toReal = (((Φ ^ n) b ⊓ a).measure).toReal := fun a b n ↦ by
    have hpow : (Φ⁻¹ ^ n) a = (Φ ^ n)⁻¹ a := by rw [inv_pow]
    rw [hpow, ← (Φ ^ n).measure_apply, map_inf, apply_inv_apply, inf_comm]
  simp only [isInfiniteMixing_def, heq]

/-- Inversion invariance of `IsInfiniteMixing`: `IsInfiniteMixing Φ⁻¹ ↔ IsInfiniteMixing Φ`. -/
@[simp]
theorem isInfiniteMixing_inv_iff {Φ : MeasureAlgebraAut μ} :
    IsInfiniteMixing Φ⁻¹ ↔ IsInfiniteMixing Φ := by
  rw [isInfiniteMixing_iff]
  simp only [isInfiniteMixing_def]
  exact ⟨fun h a b ha hb ↦ h b a hb ha, fun h a b ha hb ↦ h b a hb ha⟩

private lemma conj_inv_pow (R Φ : MeasureAlgebraAut μ) (n : ℕ) :
    ((R * Φ * R⁻¹)⁻¹ ^ n) = R * Φ⁻¹ ^ n * R⁻¹ := by
  have h1 : (R * Φ * R⁻¹)⁻¹ = R * Φ⁻¹ * R⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  rw [h1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Conjugacy preservation of `IsInfiniteMixing`: if `Φ` is infinite mixing, so is `R * Φ * R⁻¹`.
-/
theorem IsInfiniteMixing.conj {Φ : MeasureAlgebraAut μ} (hΦ : IsInfiniteMixing Φ)
    (R : MeasureAlgebraAut μ) : IsInfiniteMixing (R * Φ * R⁻¹) := by
  intro a b ha hb
  have hRa : (R a).measure < ⊤ := by simpa using ha
  have hRb : (R b).measure < ⊤ := by simpa using hb
  have hlim := hΦ (R a) (R b) hRa hRb
  have heq : (fun n : ℕ ↦ ((((R * Φ * R⁻¹)⁻¹ ^ n) a ⊓ b).measure).toReal) =
      fun n : ℕ ↦ (((Φ⁻¹ ^ n) (R a) ⊓ R b).measure).toReal := by
    ext n
    rw [conj_inv_pow R Φ n, mul_apply, mul_apply]
    have hstep : R⁻¹ ((Φ⁻¹ ^ n) (R a)) ⊓ b = R⁻¹ ((Φ⁻¹ ^ n) (R a) ⊓ R b) := by
      rw [map_inf R⁻¹, inv_apply_apply]
    rw [hstep, measure_apply R⁻¹]
  rw [heq]
  exact hlim

/-- Conjugacy equivalence for `IsInfiniteMixing`. -/
@[simp]
theorem isInfiniteMixing_conj_iff {Φ : MeasureAlgebraAut μ} (R : MeasureAlgebraAut μ) :
    IsInfiniteMixing (R * Φ * R⁻¹) ↔ IsInfiniteMixing Φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj R⟩
  have h' := h.conj R⁻¹
  simpa [mul_assoc] using h'

/-- Characterization of `IsInfiniteMixing Φ` via convergence on pairs from an admissible dense
sequence `A : MeasureAlgebra.AdmissibleDenseSeq μ`. -/
theorem isInfiniteMixing_iff_dense (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    {Φ : MeasureAlgebraAut μ} :
    IsInfiniteMixing Φ ↔
      ∀ i j : ℕ, Tendsto (fun n : ℕ ↦ (((Φ⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure).toReal)
        atTop (𝓝 0) := by
  refine ⟨fun h i j ↦ h (A.seq i) (A.seq j) (A.measure_lt_top i) (A.measure_lt_top j), ?_⟩
  intro h a b ha hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := A.dense a ha (ε / 3) (by positivity)
  obtain ⟨j, hj⟩ := A.dense b hb (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (h i j)) (ε / 3) (by positivity))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hΦn_a : ((Φ⁻¹ ^ n) a).measure < ⊤ := by simpa using ha
  have hΦn_i : ((Φ⁻¹ ^ n) (A.seq i)).measure < ⊤ := by simpa using A.measure_lt_top i
  have hinf := MeasureAlgebra.toReal_inf_symmDiff_le hΦn_a hΦn_i hb (A.measure_lt_top j)
  have hmap : (((Φ⁻¹ ^ n) a ∆ (Φ⁻¹ ^ n) (A.seq i)).measure).toReal =
      ((a ∆ A.seq i).measure).toReal := by
    rw [← map_symmDiff, measure_apply]
  have hij := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hij
  linarith

/-- Any finite-measure `Φ`-invariant element `a` under an infinite-mixing automorphism `Φ` must
equal `⊥`. -/
theorem IsInfiniteMixing.eq_bot_of_invariant {Φ : MeasureAlgebraAut μ} (hΦ : IsInfiniteMixing Φ)
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) (hinv : Φ a = a) : a = ⊥ := by
  have hinv' : Φ⁻¹ a = a := by
    calc Φ⁻¹ a = Φ⁻¹ (Φ a) := by rw [hinv]
      _ = a := inv_apply_apply Φ a
  have hpow : ∀ n : ℕ, (Φ⁻¹ ^ n) a = a := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply, ih, hinv']
  have htend : Tendsto (fun _ : ℕ ↦ a.measure.toReal) atTop (𝓝 0) := by
    simpa only [hpow, inf_idem] using hΦ a a ha ha
  have h0 : a.measure.toReal = 0 := tendsto_const_nhds_iff.mp htend
  rw [ENNReal.toReal_eq_zero_iff] at h0
  exact MeasureAlgebra.measure_eq_zero_iff.mp (h0.resolve_right ha.ne)

/-- Any finite-measure `Φ`-invariant element `a` under an infinite-mixing automorphism `Φ` has
zero measure. -/
theorem IsInfiniteMixing.measure_eq_zero_of_invariant {Φ : MeasureAlgebraAut μ}
    (hΦ : IsInfiniteMixing Φ) {a : MeasureAlgebra μ} (ha : a.measure < ⊤) (hinv : Φ a = a) :
    a.measure = 0 := by
  rw [hΦ.eq_bot_of_invariant ha hinv, MeasureAlgebra.measure_bot]

/-- Every $\sigma$-finite point-map realization `T : X → X` of an infinite-mixing automorphism
is aperiodic (`MeasureTheory.IsAperiodic T μ`). -/
theorem IsInfiniteMixing.isAperiodic_of_realization [SigmaFinite μ]
    [MeasurableSpace.CountablySeparated X] {T : X → X}
    (hTm : Measurable T) (_hTmp : MeasurePreserving T μ μ)
    {Φ : MeasureAlgebraAut μ} (hΦ : IsInfiniteMixing Φ)
    (hreal : ∀ (A : Set X) (hA : MeasurableSet A),
      Φ⁻¹ (MeasureAlgebra.mk μ A hA) = MeasureAlgebra.mk μ (T ⁻¹' A) (hTm hA)) :
    IsAperiodic T μ := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  rw [isAperiodic_def, show {x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} =
      ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : X | T^[n] x = x} from by ext x; simp]
  refine measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦ ?_
  have hn_pos : 0 < n := hn
  by_contra hpos
  have hmeas_ne : μ {x | T^[n] x = x} ≠ 0 := hpos
  let P : Set X := {x | T^[n] x = x}
  have hPm : MeasurableSet P := by
    rw [show P = ⋂ k : ℕ, {x : X | f (T^[n] x) k = f x k} from by
      ext x
      simp only [P, mem_ofPred_eq, mem_iInter]
      exact ⟨fun hx k ↦ by rw [hx], fun hk ↦ hf_inj (funext hk)⟩]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
      ((measurable_pi_apply k).comp (hf_meas.comp (hTm.iterate n)))
      ((measurable_pi_apply k).comp hf_meas)
  have hP_union : P = ⋃ k, P ∩ spanningSets μ k := by
    rw [← inter_iUnion, iUnion_spanningSets μ, inter_univ]
  have hex_k : ∃ k, 0 < μ (P ∩ spanningSets μ k) := by
    by_contra hall
    push Not at hall
    have h0 : μ P = 0 := by
      rw [hP_union]
      exact measure_iUnion_null fun k ↦ le_bot_iff.mp (hall k)
    exact hmeas_ne h0
  obtain ⟨k, hk⟩ := hex_k
  let B : Set X := P ∩ spanningSets μ k
  have hBm : MeasurableSet B := hPm.inter (measurableSet_spanningSets μ k)
  have hB_fin : μ B < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ k)
  let b : MeasureAlgebra μ := MeasureAlgebra.mk μ B hBm
  have hb_fin : b.measure < ⊤ := by rw [MeasureAlgebra.measure_mk]; exact hB_fin
  have hinv_pow : ∀ (m : ℕ) (A : Set X) (hA : MeasurableSet A),
      (Φ⁻¹ ^ m) (MeasureAlgebra.mk μ A hA) =
        MeasureAlgebra.mk μ (T^[m] ⁻¹' A) ((hTm.iterate m) hA) := by
    intro m
    induction m with
    | zero => intro A hA; simp
    | succ m ih =>
      intro A hA
      rw [pow_succ', mul_apply, hreal A hA, ih (T ⁻¹' A) (hTm hA)]
      congr 1; ext x; simp only [mem_preimage, Function.iterate_succ_apply']
  have hB_sub : ∀ m : ℕ, B ⊆ T^[m * n] ⁻¹' B := by
    intro m x hx
    have hxP : T^[n] x = x := hx.1
    have hfix : T^[m * n] x = x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hxP]
    change T^[m * n] x ∈ B
    rwa [hfix]
  have hsub_tend : Tendsto (fun m : ℕ ↦ (((Φ⁻¹ ^ (m * n)) b ⊓ b).measure).toReal)
      atTop (𝓝 0) := by
    refine (hΦ b b hb_fin hb_fin).comp ?_
    exact tendsto_atTop_atTop.mpr
      fun N ↦ ⟨N, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hn_pos)⟩
  have hconst : (fun m : ℕ ↦ (((Φ⁻¹ ^ (m * n)) b ⊓ b).measure).toReal) =
      fun _ : ℕ ↦ (μ B).toReal := by
    ext m
    rw [hinv_pow (m * n) B hBm, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
      inter_eq_self_of_subset_right (hB_sub m)]
  rw [hconst] at hsub_tend
  have h0 : (μ B).toReal = 0 := tendsto_const_nhds_iff.mp hsub_tend
  rw [ENNReal.toReal_eq_zero_iff] at h0
  exact hk.ne' (h0.resolve_right hB_fin.ne)

end WeakAndInfiniteMixing

end MeasureAlgebraAut

end MeasureTheory
