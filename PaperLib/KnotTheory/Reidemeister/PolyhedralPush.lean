/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.KnotTheory.Reidemeister.PLAmbientIsotopy

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Topology.PL.Algebra
import PaperLib.Topology.PL.Lattice

/-!
# Polyhedral Octahedron Gauge and Push Ambient Isotopies

This module constructs the asymmetric polyhedral octahedron gauge `octahedronGauge` adapted to a
basis of a finite-dimensional real normed space `V` and realizes the corresponding push map both as
a compactly supported jointly piecewise-linear ambient isotopy (`octahedronPushJointPL`) and as a
compactly supported slicewise piecewise-linear ambient isotopy (`octahedronPushSlicePL`) with
identical final homeomorphisms.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Chapter 1.
* J. F. P. Hudson, *Piecewise Linear Topology*, W. A. Benjamin (1969), Chapter 6.
-/

public section

open Set Function Filter Topology Metric Module TauCeti
open scoped NNReal unitInterval

namespace PaperLib.KnotTheory

/-! ### 1. Polyhedral Octahedron Gauge -/

section OctahedronGauge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The asymmetric **polyhedral octahedron gauge** associated to a basis `b : Fin d → V` (`d ≥ 2`)
and positive parameters `δ₁, δ₂`:
`μ(w) = |y₀| + max(y₁ / (1 + δ₁), -y₁ / δ₁) + δ₂⁻¹ ∑_{k ≥ 2} |yₖ|`
for `y = b.repr w`. It satisfies `μ(b 1) = (1 + δ₁)⁻¹ < 1`. -/
@[expose] noncomputable def octahedronGauge {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (w : V) : ℝ :=
  |b.repr w ⟨0, by omega⟩| +
    max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) +
    δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0

/-- Evaluation formula for `octahedronGauge`. -/
theorem octahedronGauge_def {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (w : V) :
    octahedronGauge b hd δ₁ δ₂ w =
      |b.repr w ⟨0, by omega⟩| +
        max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) +
        δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0 :=
  rfl

/-- `octahedronGauge` is nonnegative for `δ₁ > 0`, `δ₂ > 0`. -/
theorem octahedronGauge_nonneg {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (w : V) :
    0 ≤ octahedronGauge b hd δ₁ δ₂ w := by
  have h1 : 0 ≤ max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) := by
    by_cases hy : 0 ≤ b.repr w ⟨1, by omega⟩
    · exact le_max_of_le_left (div_nonneg hy (by positivity))
    · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr (le_of_not_ge hy)) hδ₁.le)
  have h2 : 0 ≤ δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0 := by
    refine mul_nonneg (inv_nonneg.mpr hδ₂.le) (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs <;> positivity
  dsimp [octahedronGauge]
  linarith [abs_nonneg (b.repr w ⟨0, by omega⟩)]

/-- `octahedronGauge` is subadditive for `δ₂ > 0`. -/
theorem octahedronGauge_add_le {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ : ℝ) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (u v : V) :
    octahedronGauge b hd δ₁ δ₂ (u + v) ≤
      octahedronGauge b hd δ₁ δ₂ u + octahedronGauge b hd δ₁ δ₂ v := by
  dsimp [octahedronGauge]
  simp only [map_add, Finsupp.coe_add, Pi.add_apply]
  have h0 : |b.repr u ⟨0, by omega⟩ + b.repr v ⟨0, by omega⟩| ≤
      |b.repr u ⟨0, by omega⟩| + |b.repr v ⟨0, by omega⟩| := abs_add_le _ _
  have h1 :
      max ((b.repr u ⟨1, by omega⟩ + b.repr v ⟨1, by omega⟩) / (1 + δ₁))
        (-(b.repr u ⟨1, by omega⟩ + b.repr v ⟨1, by omega⟩) / δ₁) ≤
      max (b.repr u ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr u ⟨1, by omega⟩ / δ₁) +
      max (b.repr v ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr v ⟨1, by omega⟩ / δ₁) := by
    refine max_le ?_ ?_
    · rw [add_div]
      exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · rw [neg_add, add_div]
      exact add_le_add (le_max_right _ _) (le_max_right _ _)
  have h2 :
      δ₂⁻¹ * (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr u k + b.repr v k| else 0) ≤
      δ₂⁻¹ * (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr u k| else 0) +
      δ₂⁻¹ * (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr v k| else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.mpr hδ₂.le)
    split_ifs
    · exact abs_add_le _ _
    · norm_num
  linarith

/-- Positive homogeneity of `octahedronGauge`. -/
theorem octahedronGauge_smul {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) (w : V) :
    octahedronGauge b hd δ₁ δ₂ (r • w) = r * octahedronGauge b hd δ₁ δ₂ w := by
  dsimp [octahedronGauge]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hr]
  have hmax :
      max (r * b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-(r * b.repr w ⟨1, by omega⟩) / δ₁) =
      r * max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) := by
    rw [mul_max_of_nonneg _ _ hr, mul_div_assoc, neg_mul_eq_mul_neg, mul_div_assoc]
  have hsum :
      (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then r * |b.repr w k| else 0) =
      r * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hmax, hsum]
  ring

/-- Value of `octahedronGauge` on the push basis vector `b ⟨1, _⟩`. -/
@[simp, grind =]
theorem octahedronGauge_basis_one {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (δ₂ : ℝ) :
    octahedronGauge b hd δ₁ δ₂ (b ⟨1, by omega⟩) = (1 + δ₁)⁻¹ := by
  dsimp [octahedronGauge]
  have hne0 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h0 : b.repr (b ⟨1, by omega⟩) ⟨0, by omega⟩ = 0 := by
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · exact absurd h hne0
    · rfl
  have h1 : b.repr (b ⟨1, by omega⟩) ⟨1, by omega⟩ = 1 := by
    simp [Basis.repr_self]
  have hsum : (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then
      |b.repr (b ⟨1, by omega⟩) k| else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · have hne : (⟨1, by omega⟩ : Fin d) ≠ k := by
        intro heq
        have : (1 : ℕ) = (k : ℕ) := congrArg Fin.val heq
        omega
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs with h
      · exact absurd h hne
      · exact abs_zero
    · rfl
  rw [h0, h1, hsum, abs_zero, zero_add, mul_zero, add_zero, one_div]
  refine max_eq_left ?_
  have ha : -1 / δ₁ < 0 := div_neg_of_neg_of_pos (by norm_num) hδ₁
  have hb : 0 < (1 + δ₁)⁻¹ := inv_pos.mpr (by linarith)
  linarith

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_sub_le_iff]
  constructor
  · refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · have ha : a - c ≤ max |a - c| |b - d| := (le_abs_self _).trans (le_max_left _ _)
      linarith [le_max_left c d]
    · have hb : b - d ≤ max |a - c| |b - d| := (le_abs_self _).trans (le_max_right _ _)
      linarith [le_max_right c d]
  · refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · have hc : c - a ≤ max |a - c| |b - d| :=
        (neg_le_abs (a - c)).trans_eq' (by ring) |>.trans (le_max_left _ _)
      linarith [le_max_left a b]
    · have hd : d - b ≤ max |a - c| |b - d| :=
        (neg_le_abs (b - d)).trans_eq' (by ring) |>.trans (le_max_right _ _)
      linarith [le_max_right a b]

private lemma octahedronGauge_h1_dist_le
    {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₁ : ℝ)
    (L1 : ℝ≥0) (hL1 : LipschitzWith L1 (fun w : V ↦ b.repr w ⟨1, by omega⟩))
    (u v : V) :
    dist (max (b.repr u ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr u ⟨1, by omega⟩ / δ₁))
         (max (b.repr v ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr v ⟨1, by omega⟩ / δ₁)) ≤
      ((max (NNReal.mk |(1 + δ₁)⁻¹| (abs_nonneg _) * L1)
            (NNReal.mk |(-δ₁)⁻¹| (abs_nonneg _) * L1) : ℝ≥0) : ℝ) * dist u v := by
  let L1a : ℝ≥0 := NNReal.mk |(1 + δ₁)⁻¹| (abs_nonneg _) * L1
  let L1b : ℝ≥0 := NNReal.mk |(-δ₁)⁻¹| (abs_nonneg _) * L1
  have h1a : dist (b.repr u ⟨1, by omega⟩ / (1 + δ₁)) (b.repr v ⟨1, by omega⟩ / (1 + δ₁)) ≤
      (L1a : ℝ) * dist u v := by
    rw [Real.dist_eq, ← sub_div, div_eq_mul_inv, abs_mul]
    have hL1a : (L1a : ℝ) = |(1 + δ₁)⁻¹| * (L1 : ℝ) := rfl
    rw [hL1a, mul_assoc]
    calc |b.repr u ⟨1, by omega⟩ - b.repr v ⟨1, by omega⟩| * |(1 + δ₁)⁻¹|
        = |(1 + δ₁)⁻¹| * dist (b.repr u ⟨1, by omega⟩) (b.repr v ⟨1, by omega⟩) := by
          rw [Real.dist_eq, mul_comm]
      _ ≤ |(1 + δ₁)⁻¹| * ((L1 : ℝ) * dist u v) := by
          gcongr; exact hL1.dist_le_mul u v
  have h1b : dist (-b.repr u ⟨1, by omega⟩ / δ₁) (-b.repr v ⟨1, by omega⟩ / δ₁) ≤
      (L1b : ℝ) * dist u v := by
    rw [Real.dist_eq, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
    have heq : -b.repr u ⟨1, by omega⟩ - -b.repr v ⟨1, by omega⟩ =
        -(b.repr u ⟨1, by omega⟩ - b.repr v ⟨1, by omega⟩) := by ring
    rw [heq, abs_mul, abs_neg, mul_comm]
    have habs_inv : |δ₁⁻¹| = |(-δ₁)⁻¹| := by rw [inv_neg, abs_neg]
    have hL1b : (L1b : ℝ) = |(-δ₁)⁻¹| * (L1 : ℝ) := rfl
    rw [habs_inv, hL1b, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL1.dist_le_mul u v) (abs_nonneg _)
  rw [Real.dist_eq, NNReal.coe_max, max_mul_of_nonneg _ _ dist_nonneg]
  refine (abs_max_sub_max_le _ _ _ _).trans (max_le_max ?_ ?_)
  · exact (Real.dist_eq _ _).symm.trans_le h1a
  · exact (Real.dist_eq _ _).symm.trans_le h1b

private lemma octahedronGauge_h2_dist_le
    {d : ℕ} (b : Basis (Fin d) ℝ V) (δ₂ : ℝ)
    (Lc : Fin d → ℝ≥0) (hLc : ∀ k : Fin d, LipschitzWith (Lc k) (fun w : V ↦ b.repr w k))
    (u v : V) :
    dist (δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr u k| else 0)
         (δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr v k| else 0) ≤
      ((NNReal.mk |δ₂⁻¹| (abs_nonneg _) * ∑ k : Fin d, Lc k : ℝ≥0) : ℝ) * dist u v := by
  have habs : ∀ k : Fin d, dist |b.repr u k| |b.repr v k| ≤ (Lc k : ℝ) * dist u v := fun k ↦ by
    rw [Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by simpa [Real.dist_eq] using (hLc k).dist_le_mul u v)
  rw [Real.dist_eq, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  have hsum : |∑ k : Fin d, ((if (2 : ℕ) ≤ (k : ℕ) then |b.repr u k| else 0) -
      (if (2 : ℕ) ≤ (k : ℕ) then |b.repr v k| else 0))| ≤
      (∑ k : Fin d, (Lc k : ℝ)) * dist u v := by
    calc |∑ k : Fin d, ((if (2 : ℕ) ≤ (k : ℕ) then |b.repr u k| else 0) -
            (if (2 : ℕ) ≤ (k : ℕ) then |b.repr v k| else 0))|
        ≤ ∑ k : Fin d, |(if (2 : ℕ) ≤ (k : ℕ) then |b.repr u k| else 0) -
            (if (2 : ℕ) ≤ (k : ℕ) then |b.repr v k| else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, (Lc k : ℝ) * dist u v := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs
          · simpa [Real.dist_eq] using habs k
          · rw [sub_self, abs_zero]; positivity
      _ = (∑ k : Fin d, (Lc k : ℝ)) * dist u v := by rw [← Finset.sum_mul]
  have hcoe : ((NNReal.mk |δ₂⁻¹| (abs_nonneg _) * ∑ k : Fin d, Lc k : ℝ≥0) : ℝ) =
      |δ₂⁻¹| * ∑ k : Fin d, (Lc k : ℝ) := by simp
  rw [hcoe, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

/-- `octahedronGauge` is globally Lipschitz on finite-dimensional `V`. -/
theorem octahedronGauge_lipschitzWith [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₁ δ₂ : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (octahedronGauge b hd δ₁ δ₂) := by
  have hcoord : ∀ k : Fin d, ∃ L : ℝ≥0, LipschitzWith L (fun w : V ↦ b.repr w k) := fun k ↦
    ⟨‖(b.coord k).toContinuousLinearMap‖₊,
      (b.coord k).toContinuousLinearMap.lipschitzWith⟩
  choose Lc hLc using hcoord
  let L0 := Lc ⟨0, by omega⟩
  let L1a : ℝ≥0 := NNReal.mk |(1 + δ₁)⁻¹| (abs_nonneg _) * Lc ⟨1, by omega⟩
  let L1b : ℝ≥0 := NNReal.mk |(-δ₁)⁻¹| (abs_nonneg _) * Lc ⟨1, by omega⟩
  let L2 : ℝ≥0 := NNReal.mk |δ₂⁻¹| (abs_nonneg _) * ∑ k : Fin d, Lc k
  refine ⟨L0 + max L1a L1b + L2, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  have h0 : dist |b.repr u ⟨0, by omega⟩| |b.repr v ⟨0, by omega⟩| ≤
      (L0 : ℝ) * dist u v := by
    rw [Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by simpa [Real.dist_eq] using (hLc ⟨0, by omega⟩).dist_le_mul u v)
  have h1 := octahedronGauge_h1_dist_le b hd δ₁ (Lc ⟨1, by omega⟩) (hLc ⟨1, by omega⟩) u v
  have h2 := octahedronGauge_h2_dist_le b δ₂ Lc hLc u v
  dsimp [octahedronGauge]
  rw [add_mul, add_mul]
  exact (dist_add_add_le _ _ _ _).trans
    (add_le_add ((dist_add_add_le _ _ _ _).trans (add_le_add h0 h1)) h2)

/-- Continuity of `octahedronGauge` on finite-dimensional `V`. -/
theorem continuous_octahedronGauge [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₁ δ₂ : ℝ) :
    Continuous (octahedronGauge b hd δ₁ δ₂) :=
  (octahedronGauge_lipschitzWith b hd δ₁ δ₂).choose_spec.continuous

/-- `octahedronGauge` is globally piecewise affine on finite-dimensional `V`. -/
theorem isPiecewiseAffineOn_octahedronGauge [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₁ δ₂ : ℝ) :
    IsPiecewiseAffineOn (octahedronGauge b hd δ₁ δ₂) univ := by
  have hcoord : ∀ k : Fin d, IsPiecewiseAffineOn (fun w : V ↦ b.repr w k) univ := fun k ↦
    isPiecewiseAffineOn_continuousAffineMap
      (b.coord k).toContinuousLinearMap.toContinuousAffineMap univ
  have h0 : IsPiecewiseAffineOn (fun w : V ↦ |b.repr w ⟨0, by omega⟩|) univ :=
    (hcoord ⟨0, by omega⟩).abs
  have h1a : IsPiecewiseAffineOn (fun w : V ↦ (1 + δ₁)⁻¹ * b.repr w ⟨1, by omega⟩) univ :=
    (hcoord ⟨1, by omega⟩).const_smul (1 + δ₁)⁻¹
  have h1b : IsPiecewiseAffineOn (fun w : V ↦ (-δ₁)⁻¹ * b.repr w ⟨1, by omega⟩) univ :=
    (hcoord ⟨1, by omega⟩).const_smul (-δ₁)⁻¹
  have h1 : IsPiecewiseAffineOn
      (fun w : V ↦ max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁))
      univ := by
    refine (h1a.sup h1b).congr fun w _ ↦ ?_
    simp [div_eq_mul_inv, mul_comm, inv_neg]
  have hsum : IsPiecewiseAffineOn
      (fun w : V ↦ ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0) univ := by
    refine IsPiecewiseAffineOn.sum fun k _ ↦ ?_
    by_cases hk : (2 : ℕ) ≤ (k : ℕ)
    · simp only [hk, ite_true]
      exact (hcoord k).abs
    · simp only [hk, ite_false]
      exact isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ V (0 : ℝ)) univ
  have h2 : IsPiecewiseAffineOn
      (fun w : V ↦ δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0) univ :=
    hsum.const_smul δ₂⁻¹
  exact (h0.add h1).add h2

/-- The unit ball of `octahedronGauge` is compact on finite-dimensional `V` when `δ₁, δ₂ > 0`. -/
theorem isCompact_octahedronGauge_ball [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    IsCompact {w : V | octahedronGauge b hd δ₁ δ₂ w ≤ 1} := by
  let R : ℝ := max (1 + δ₁) (max δ₂ 1)
  have hR : 0 < R := by positivity
  let C : Set V := b.equivFun ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (-R) R)
  have hC_cpt : IsCompact C :=
    b.equivFunL.toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := -R) (b := R))
  have hsub : {w : V | octahedronGauge b hd δ₁ δ₂ w ≤ 1} ⊆ C := by
    intro w hw k _
    rw [mem_Icc, ← abs_le, Basis.equivFun_apply]
    have hsum_nn : 0 ≤ δ₂⁻¹ * (∑ j : Fin d, if (2 : ℕ) ≤ (j : ℕ) then |b.repr w j| else 0) := by
      refine mul_nonneg (inv_nonneg.mpr hδ₂.le) (Finset.sum_nonneg fun j _ ↦ ?_)
      split_ifs <;> positivity
    have hmax_nn : 0 ≤ max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) := by
      by_cases hy : 0 ≤ b.repr w ⟨1, by omega⟩
      · exact le_max_of_le_left (div_nonneg hy (by positivity))
      · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr (le_of_not_ge hy)) hδ₁.le)
    have h0_nn : 0 ≤ |b.repr w ⟨0, by omega⟩| := abs_nonneg _
    dsimp [octahedronGauge] at hw
    by_cases hk0 : (k : ℕ) = 0
    · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk']
      have hbd : |b.repr w ⟨0, by omega⟩| ≤ 1 := by linarith
      exact hbd.trans ((le_max_right δ₂ 1).trans (le_max_right (1 + δ₁) _))
    · by_cases hk1 : (k : ℕ) = 1
      · have hk' : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk']
        have hbd : max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) ≤ 1 := by
          linarith
        have hp : b.repr w ⟨1, by omega⟩ ≤ 1 + δ₁ := by
          have := (le_max_left _ _).trans hbd
          rwa [div_le_one (by positivity)] at this
        have hn : -(1 + δ₁) ≤ b.repr w ⟨1, by omega⟩ := by
          have h1 : -b.repr w ⟨1, by omega⟩ / δ₁ ≤ 1 := (le_max_right _ _).trans hbd
          rw [div_le_one hδ₁] at h1
          linarith
        exact (abs_le.mpr ⟨hn, hp⟩).trans (le_max_left _ _)
      · have hk2 : (2 : ℕ) ≤ (k : ℕ) := by omega
        have hterm : |b.repr w k| ≤ ∑ j : Fin d, if (2 : ℕ) ≤ (j : ℕ) then |b.repr w j| else 0 := by
          have hle := Finset.single_le_sum (f := fun j : Fin d ↦
              if (2 : ℕ) ≤ (j : ℕ) then |b.repr w j| else 0)
            (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ k)
          simpa [hk2] using hle
        have hsum_le :
            δ₂⁻¹ * (∑ j : Fin d, if (2 : ℕ) ≤ (j : ℕ) then |b.repr w j| else 0) ≤ 1 := by
          linarith
        have hsum_le' : (∑ j : Fin d, if (2 : ℕ) ≤ (j : ℕ) then |b.repr w j| else 0) ≤ δ₂ := by
          rw [inv_mul_eq_div, div_le_one hδ₂] at hsum_le
          exact hsum_le
        exact (hterm.trans hsum_le').trans ((le_max_left δ₂ 1).trans (le_max_right (1 + δ₁) _))
  exact hC_cpt.of_isClosed_subset
    (isClosed_le (continuous_octahedronGauge b hd δ₁ δ₂) continuous_const) hsub

end OctahedronGauge

/-! ### 2. 1D Piecewise-Linear Bijection and Octahedron Push Isotopies -/

section OctahedronPush

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def push1D (δ₁ α a s : ℝ) : ℝ :=
  s + α * max (a - max (s / (1 + δ₁)) (-s / δ₁)) 0

private noncomputable def push1DInv (δ₁ α a y : ℝ) : ℝ :=
  let a' := max a 0
  if y ≤ -δ₁ * a' then y
  else if y ≤ α * a' then (y - α * a') / (1 + α / δ₁)
  else if y ≤ (1 + δ₁) * a' then (y - α * a') / (1 - α / (1 + δ₁))
  else y

private lemma push1DInv_push1D {δ₁ α : ℝ} (hδ₁ : 0 < δ₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (a s : ℝ) :
    push1DInv δ₁ α a (push1D δ₁ α a s) = s := by
  dsimp [push1DInv, push1D]
  have h1 : 0 < 1 + α / δ₁ := by positivity
  have h2 : 0 < 1 - α / (1 + δ₁) := by
    have : α / (1 + δ₁) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have h1' : δ₁ + α ≠ 0 := by linarith
  have h2' : 1 + δ₁ - α ≠ 0 := by linarith
  by_cases ha : a ≤ 0
  · have ha' : max a 0 = 0 := max_eq_right ha
    have hneg : a - max (s / (1 + δ₁)) (-s / δ₁) ≤ 0 := by
      have hm : 0 ≤ max (s / (1 + δ₁)) (-s / δ₁) := by
        by_cases hs : 0 ≤ s
        · exact le_max_of_le_left (div_nonneg hs (by positivity))
        · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr (le_of_not_ge hs)) hδ₁.le)
      linarith
    rw [ha', max_eq_right hneg, mul_zero, add_zero]
    split_ifs <;> first | rfl | linarith
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have ha' : max a 0 = a := max_eq_left ha_pos.le
    rw [ha']
    by_cases hs1 : s ≤ -δ₁ * a
    · have hle : a - max (s / (1 + δ₁)) (-s / δ₁) ≤ 0 := by
        have hneg : a ≤ -s / δ₁ := by rw [le_div_iff₀ hδ₁]; linarith
        exact sub_nonpos.mpr (hneg.trans (le_max_right _ _))
      rw [max_eq_right hle, mul_zero, add_zero]
      split_ifs
      rfl
    · by_cases hs0 : s ≤ 0
      · have hs1' : -δ₁ * a < s := lt_of_not_ge hs1
        have hm : max (s / (1 + δ₁)) (-s / δ₁) = -s / δ₁ := by
          refine max_eq_right ?_
          have : s / (1 + δ₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 (by positivity)
          have : 0 ≤ -s / δ₁ := div_nonneg (neg_nonneg.mpr hs0) hδ₁.le
          linarith
        have hpos : 0 ≤ a - (-s / δ₁) := by
          have : -s / δ₁ < a := by rw [div_lt_iff₀ hδ₁]; linarith
          linarith
        rw [hm, max_eq_left hpos]
        have hy_gt : -δ₁ * a < s + α * (a - -s / δ₁) := by
          have : 0 ≤ α * (a - -s / δ₁) := mul_nonneg hα0 hpos
          linarith
        have hy_le : s + α * (a - -s / δ₁) ≤ α * a := by
          have : (1 + α / δ₁) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hs0
          linarith [show s + α * (a - -s / δ₁) = α * a + (1 + α / δ₁) * s by field_simp; ring]
        split_ifs
        · linarith
        · field_simp [h1', hδ₁.ne']; ring
      · have hs0' : 0 < s := lt_of_not_ge hs0
        have hm : max (s / (1 + δ₁)) (-s / δ₁) = s / (1 + δ₁) := by
          refine max_eq_left ?_
          have : 0 ≤ s / (1 + δ₁) := div_nonneg hs0'.le (by positivity)
          have : -s / δ₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0'.le) hδ₁.le
          linarith
        rw [hm]
        by_cases hs2 : s ≤ (1 + δ₁) * a
        · have hpos : 0 ≤ a - s / (1 + δ₁) := by
            have : s / (1 + δ₁) ≤ a := (div_le_iff₀ (by positivity)).mpr (by linarith)
            linarith
          rw [max_eq_left hpos]
          have hy_val : s + α * (a - s / (1 + δ₁)) = α * a + (1 - α / (1 + δ₁)) * s := by
            field_simp; ring
          have hy_gt1 : -δ₁ * a < s + α * (a - s / (1 + δ₁)) := by
            rw [hy_val]
            have : 0 ≤ α * a := mul_nonneg hα0 ha_pos.le
            have : 0 < (1 - α / (1 + δ₁)) * s := mul_pos h2 hs0'
            have : -δ₁ * a < 0 := by nlinarith
            linarith
          have hy_gt2 : α * a < s + α * (a - s / (1 + δ₁)) := by
            rw [hy_val]; nlinarith
          have hy_le : s + α * (a - s / (1 + δ₁)) ≤ (1 + δ₁) * a := by
            rw [hy_val]
            have : (1 - α / (1 + δ₁)) * s ≤ (1 - α / (1 + δ₁)) * ((1 + δ₁) * a) :=
              mul_le_mul_of_nonneg_left hs2 h2.le
            have hsimp : α * a + (1 - α / (1 + δ₁)) * ((1 + δ₁) * a) = (1 + δ₁) * a := by
              field_simp; ring
            linarith
          split_ifs <;> first | linarith | (field_simp [h2']; ring)
        · have hs2' : (1 + δ₁) * a < s := lt_of_not_ge hs2
          have hneg : a - s / (1 + δ₁) ≤ 0 := by
            have : a < s / (1 + δ₁) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
            linarith
          rw [max_eq_right hneg, mul_zero, add_zero]
          have hy2' : α * a < s :=
            lt_of_le_of_lt (mul_le_of_le_one_left ha_pos.le hα1) (by nlinarith)
          split_ifs <;> first | rfl | linarith

private lemma push1D_push1DInv {δ₁ α : ℝ} (hδ₁ : 0 < δ₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (a y : ℝ) :
    push1D δ₁ α a (push1DInv δ₁ α a y) = y := by
  dsimp [push1DInv, push1D]
  have h1 : 0 < 1 + α / δ₁ := by positivity
  have h2 : 0 < 1 - α / (1 + δ₁) := by
    have : α / (1 + δ₁) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have h1' : δ₁ + α ≠ 0 := by linarith
  have h2' : 1 + δ₁ - α ≠ 0 := by linarith
  by_cases ha : a ≤ 0
  · have ha' : max a 0 = 0 := max_eq_right ha
    rw [ha']
    have hneg : ∀ s : ℝ, a - max (s / (1 + δ₁)) (-s / δ₁) ≤ 0 := fun s ↦ by
      have hm : 0 ≤ max (s / (1 + δ₁)) (-s / δ₁) := by
        by_cases hs : 0 ≤ s
        · exact le_max_of_le_left (div_nonneg hs (by positivity))
        · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr (le_of_not_ge hs)) hδ₁.le)
      linarith
    split_ifs
    · rw [max_eq_right (hneg y), mul_zero, add_zero]
    · exfalso; linarith
    · exfalso; linarith
    · rw [max_eq_right (hneg y), mul_zero, add_zero]
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have ha' : max a 0 = a := max_eq_left ha_pos.le
    rw [ha']
    by_cases hy1 : y ≤ -δ₁ * a
    · split_ifs
      have hle : a - max (y / (1 + δ₁)) (-y / δ₁) ≤ 0 := by
        have hneg : a ≤ -y / δ₁ := by rw [le_div_iff₀ hδ₁]; linarith
        exact sub_nonpos.mpr (hneg.trans (le_max_right _ _))
      rw [max_eq_right hle, mul_zero, add_zero]
    · by_cases hy2 : y ≤ α * a
      · split_ifs
        let s := (y - α * a) / (1 + α / δ₁)
        have hs0 : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy2) h1.le
        have hs1 : -δ₁ * a < s := by
          rw [lt_div_iff₀ h1]
          have hcalc : (-δ₁ * a) * (1 + α / δ₁) = -δ₁ * a - α * a := by field_simp; ring
          linarith [lt_of_not_ge hy1]
        have hm : max (s / (1 + δ₁)) (-s / δ₁) = -s / δ₁ := by
          refine max_eq_right ?_
          have : s / (1 + δ₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 (by positivity)
          have : 0 ≤ -s / δ₁ := div_nonneg (neg_nonneg.mpr hs0) hδ₁.le
          linarith
        have hpos : 0 ≤ a - (-s / δ₁) := by
          have : -s / δ₁ < a := by rw [div_lt_iff₀ hδ₁]; linarith
          linarith
        change s + α * max (a - max (s / (1 + δ₁)) (-s / δ₁)) 0 = y
        rw [hm, max_eq_left hpos]
        dsimp [s]; field_simp [h1']; ring
      · by_cases hy3 : y ≤ (1 + δ₁) * a
        · split_ifs
          let s := (y - α * a) / (1 - α / (1 + δ₁))
          have hs0 : 0 < s := div_pos (sub_pos.mpr (lt_of_not_ge hy2)) h2
          have hs2 : s ≤ (1 + δ₁) * a := by
            rw [div_le_iff₀ h2]
            have hcalc : ((1 + δ₁) * a) * (1 - α / (1 + δ₁)) = (1 + δ₁) * a - α * a := by
              field_simp
            linarith
          have hm : max (s / (1 + δ₁)) (-s / δ₁) = s / (1 + δ₁) := by
            refine max_eq_left ?_
            have : 0 ≤ s / (1 + δ₁) := div_nonneg hs0.le (by positivity)
            have : -s / δ₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0.le) hδ₁.le
            linarith
          have hpos : 0 ≤ a - s / (1 + δ₁) := by
            have : s / (1 + δ₁) ≤ a := (div_le_iff₀ (by positivity)).mpr (by linarith)
            linarith
          change s + α * max (a - max (s / (1 + δ₁)) (-s / δ₁)) 0 = y
          rw [hm, max_eq_left hpos]
          dsimp [s]; field_simp [h2']; ring
        · split_ifs
          have hy3' : (1 + δ₁) * a < y := lt_of_not_ge hy3
          have hy_nn : 0 ≤ y := by nlinarith
          have hm : max (y / (1 + δ₁)) (-y / δ₁) = y / (1 + δ₁) := by
            refine max_eq_left ?_
            have : 0 ≤ y / (1 + δ₁) := div_nonneg hy_nn (by positivity)
            have : -y / δ₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy_nn) hδ₁.le
            linarith
          have hle : a - y / (1 + δ₁) ≤ 0 := by
            have : a < y / (1 + δ₁) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
            linarith
          rw [hm, max_eq_right hle, mul_zero, add_zero]

private lemma continuous_push1DInv {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    Continuous (fun q : I × ℝ × ℝ ↦ push1DInv δ₁ (q.1 : ℝ) q.2.1 q.2.2) := by
  let a' : I × ℝ × ℝ → ℝ := fun q ↦ max q.2.1 0
  have ha' : Continuous a' := (continuous_fst.comp continuous_snd).max continuous_const
  have ha'_nn : ∀ q, 0 ≤ a' q := fun q ↦ le_max_right _ _
  let y : I × ℝ × ℝ → ℝ := fun q ↦ q.2.2
  have hy : Continuous y := continuous_snd.comp continuous_snd
  let α : I × ℝ × ℝ → ℝ := fun q ↦ (q.1 : ℝ)
  have hα : Continuous α := continuous_subtype_val.comp continuous_fst
  let f₃ : I × ℝ × ℝ → ℝ := fun q ↦ (y q - α q * a' q) / (1 - α q / (1 + δ₁))
  have hf₃ : Continuous f₃ := by
    refine (hy.sub (hα.mul ha')).div (continuous_const.sub (hα.div_const _)) fun q ↦ ?_
    have hlt : (q.1 : ℝ) / (1 + δ₁) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [q.1.2.2])
    exact ne_of_gt (sub_pos.mpr hlt)
  let g₃ : I × ℝ × ℝ → ℝ := fun q ↦ if y q ≤ (1 + δ₁) * a' q then f₃ q else y q
  have hg₃ : Continuous g₃ := by
    refine Continuous.if_le hf₃ hy hy (continuous_const.mul ha') fun q hq ↦ ?_
    dsimp [f₃]
    have hne : 1 + δ₁ - α q ≠ 0 := by linarith [q.1.2.2]
    rw [hq]
    field_simp [hne]
  let f₂ : I × ℝ × ℝ → ℝ := fun q ↦ (y q - α q * a' q) / (1 + α q / δ₁)
  have hf₂ : Continuous f₂ := by
    refine (hy.sub (hα.mul ha')).div (continuous_const.add (hα.div_const _)) fun q ↦ ?_
    have hpos : 0 < 1 + (q.1 : ℝ) / δ₁ := by have := q.1.2.1; positivity
    exact ne_of_gt hpos
  let g₂ : I × ℝ × ℝ → ℝ := fun q ↦ if y q ≤ α q * a' q then f₂ q else g₃ q
  have hg₂ : Continuous g₂ := by
    refine Continuous.if_le hf₂ hg₃ hy (hα.mul ha') fun q hq ↦ ?_
    have hle : α q * a' q ≤ (1 + δ₁) * a' q :=
      mul_le_mul_of_nonneg_right (by linarith [q.1.2.2]) (ha'_nn q)
    have hq' : y q ≤ (1 + δ₁) * a' q := hq.le.trans hle
    dsimp [g₃, f₂, f₃]
    split_ifs
    rw [hq, sub_self, zero_div, zero_div]
  let g₁ : I × ℝ × ℝ → ℝ := fun q ↦ if y q ≤ -δ₁ * a' q then y q else g₂ q
  have hg₁ : Continuous g₁ := by
    refine Continuous.if_le hy hg₂ hy (continuous_const.mul ha') fun q hq ↦ ?_
    have hle : -δ₁ * a' q ≤ α q * a' q := by
      have : -δ₁ ≤ α q := by linarith [q.1.2.1]
      exact mul_le_mul_of_nonneg_right this (ha'_nn q)
    have hq' : y q ≤ α q * a' q := hq.le.trans hle
    dsimp [g₂, f₂]
    split_ifs
    rw [hq]
    have hne : δ₁ + α q ≠ 0 := by linarith [q.1.2.1]
    field_simp [hne]; ring
  exact hg₁

private noncomputable def offAxisGauge {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₂ : ℝ) (w : V) : ℝ :=
  |b.repr w ⟨0, by omega⟩| +
    δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0

private lemma continuous_sum_fin {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s _ ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; simp [Finset.sum_insert, ‹a ∉ s›]
      rw [heq]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma continuous_offAxisGauge [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₂ : ℝ) :
    Continuous (offAxisGauge b hd δ₂) := by
  have hc : ∀ k : Fin d, Continuous (fun w : V ↦ b.repr w k) := fun k ↦
    (b.coord k).toContinuousLinearMap.continuous
  refine (hc ⟨0, by omega⟩).abs.add (continuous_const.mul (continuous_sum_fin _ fun k ↦ ?_))
  split_ifs
  · exact (hc k).abs
  · exact continuous_const

private lemma octahedronGauge_eq_offAxisGauge_add {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (w : V) :
    octahedronGauge b hd δ₁ δ₂ w =
      offAxisGauge b hd δ₂ w +
        max (b.repr w ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr w ⟨1, by omega⟩ / δ₁) := by
  dsimp [octahedronGauge, offAxisGauge]
  ring

private lemma offAxisGauge_add_smul_basis_one {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₂ r : ℝ) (w : V) :
    offAxisGauge b hd δ₂ (w + r • b ⟨1, by omega⟩) = offAxisGauge b hd δ₂ w := by
  dsimp [offAxisGauge]
  have hne0 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h0 : b.repr (w + r • b ⟨1, by omega⟩) ⟨0, by omega⟩ = b.repr w ⟨0, by omega⟩ := by
    simp [Basis.repr_self]
  have hsum : (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then
      |b.repr (w + r • b ⟨1, by omega⟩) k| else 0) =
      ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr w k| else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · have hne : (⟨1, by omega⟩ : Fin d) ≠ k := by
        intro heq
        have : (1 : ℕ) = (k : ℕ) := congrArg Fin.val heq
        omega
      simp [Basis.repr_self, hne]
    · rfl
  rw [h0, hsum]

private lemma repr_basis_one_add_smul {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (r : ℝ) (w : V) :
    b.repr (w + r • b ⟨1, by omega⟩) ⟨1, by omega⟩ = b.repr w ⟨1, by omega⟩ + r := by
  simp [Basis.repr_self]

private lemma homeomorph_pushParam [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (m₀ : V)
    (α : I → ℝ) (a : I × V → ℝ)
    (hα : Continuous α) (ha : Continuous a)
    (hα_mem : ∀ t, α t ∈ Icc (0 : ℝ) 1)
    (ha_shift : ∀ (t : I) (x : V) (r : ℝ), a (t, x + r • b ⟨1, by omega⟩) = a (t, x)) :
    IsHomeomorph (fun p : I × V ↦
      (p.1,
        p.2 + (α p.1 * max (a p -
          max (b.repr (p.2 - m₀) ⟨1, by omega⟩ / (1 + δ₁))
            (-b.repr (p.2 - m₀) ⟨1, by omega⟩ / δ₁)) (0 : ℝ)) • b ⟨1, by omega⟩)) := by
  let v := b ⟨1, by omega⟩
  let ycoord : V → ℝ := fun x ↦ b.repr (x - m₀) ⟨1, by omega⟩
  have hycoord : Continuous ycoord :=
    (b.coord ⟨1, by omega⟩).toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const)
  let fwd : I × V → I × V := fun p ↦
    (p.1, p.2 + (α p.1 * max (a p - max (ycoord p.2 / (1 + δ₁)) (-ycoord p.2 / δ₁)) (0 : ℝ)) • v)
  let bwd : I × V → I × V := fun p ↦
    (p.1, p.2 + (push1DInv δ₁ (α p.1) (a p) (ycoord p.2) - ycoord p.2) • v)
  have hcont_fwd : Continuous fwd := by
    refine continuous_fst.prodMk (continuous_snd.add (Continuous.smul ?_ continuous_const))
    refine (hα.comp continuous_fst).mul ((ha.sub ?_).max continuous_const)
    exact ((hycoord.comp continuous_snd).div_const _).max
      (((hycoord.comp continuous_snd).neg).div_const _)
  have hcont_bwd : Continuous bwd := by
    refine continuous_fst.prodMk (continuous_snd.add (Continuous.smul ?_ continuous_const))
    let q : I × V → I × ℝ × ℝ := fun p ↦ (⟨α p.1, hα_mem p.1⟩, a p, ycoord p.2)
    have hq : Continuous q :=
      ((hα.comp continuous_fst).subtype_mk _).prodMk (ha.prodMk (hycoord.comp continuous_snd))
    exact ((continuous_push1DInv hδ₁).comp hq).sub (hycoord.comp continuous_snd)
  let H : (I × V) ≃ₜ (I × V) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨t, x⟩ ↦ by
        ext
        · rfl
        · dsimp [fwd, bwd]
          set d₁ := α t * max (a (t, x) - max (ycoord x / (1 + δ₁)) (-ycoord x / δ₁)) 0
          have ha_eq : a (t, x + d₁ • v) = a (t, x) := ha_shift t x d₁
          have hy_eq : ycoord (x + d₁ • v) = push1D δ₁ (α t) (a (t, x)) (ycoord x) := by
            dsimp [ycoord, push1D, v]
            rw [add_sub_right_comm, repr_basis_one_add_smul b hd]
          rw [ha_eq, hy_eq, push1DInv_push1D hδ₁ (hα_mem t).1 (hα_mem t).2]
          have hd₁ : d₁ + (ycoord x - push1D δ₁ (α t) (a (t, x)) (ycoord x)) = 0 := by
            dsimp [d₁, push1D]; ring
          rw [add_assoc, ← add_smul, hd₁, zero_smul, add_zero]
      right_inv := fun ⟨t, y⟩ ↦ by
        ext
        · rfl
        · dsimp [fwd, bwd]
          set d₂ := push1DInv δ₁ (α t) (a (t, y)) (ycoord y) - ycoord y
          have ha_eq : a (t, y + d₂ • v) = a (t, y) := ha_shift t y d₂
          have hy_eq : ycoord (y + d₂ • v) = push1DInv δ₁ (α t) (a (t, y)) (ycoord y) := by
            dsimp [ycoord, v]
            rw [add_sub_right_comm, repr_basis_one_add_smul b hd]
            ring
          rw [ha_eq, hy_eq]
          have hinv := push1D_push1DInv hδ₁ (hα_mem t).1 (hα_mem t).2 (a (t, y)) (ycoord y)
          dsimp [push1D] at hinv
          have hd₂ : d₂ + α t * max (a (t, y) -
              max (push1DInv δ₁ (α t) (a (t, y)) (ycoord y) / (1 + δ₁))
                (-push1DInv δ₁ (α t) (a (t, y)) (ycoord y) / δ₁)) 0 = 0 := by
            linarith
          rw [add_assoc, ← add_smul, hd₂, zero_smul, add_zero]
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }
  exact Homeomorph.isHomeomorph H

/-- Underlying point map of the jointly PL polyhedral octahedron push isotopy. -/
@[expose] noncomputable def octahedronPushFun {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (m₀ : V) (t : ℝ) (x : V) : V :=
  x + max (t - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0 • b ⟨1, by omega⟩

/-- Evaluation formula for `octahedronPushFun`. -/
theorem octahedronPushFun_def {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (m₀ : V) (t : ℝ) (x : V) :
    octahedronPushFun b hd δ₁ δ₂ m₀ t x =
      x + max (t - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0 • b ⟨1, by omega⟩ :=
  rfl

private lemma isPiecewiseAffineOn_octahedronGauge_shift_prod [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₁ δ₂ : ℝ) (m₀ : V) :
    IsPiecewiseAffineOn (fun p : ℝ × V ↦ octahedronGauge b hd δ₁ δ₂ (p.2 - m₀)) univ := by
  let π₂ : (ℝ × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ ℝ V
  have hcoord : ∀ k : Fin d, IsPiecewiseAffineOn (fun p : ℝ × V ↦ b.repr (p.2 - m₀) k) univ := by
    intro k
    let fLin : (ℝ × V) →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap ∘L π₂
    let fAff : (ℝ × V) →ᴬ[ℝ] ℝ :=
      fLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × V) (-b.repr m₀ k)
    refine (isPiecewiseAffineOn_continuousAffineMap fAff univ).congr fun p _ ↦ ?_
    simp [fAff, fLin, π₂, sub_eq_add_neg]
  have h0 : IsPiecewiseAffineOn (fun p : ℝ × V ↦ |b.repr (p.2 - m₀) ⟨0, by omega⟩|) univ :=
    (hcoord ⟨0, by omega⟩).abs
  have h1a : IsPiecewiseAffineOn
      (fun p : ℝ × V ↦ (1 + δ₁)⁻¹ * b.repr (p.2 - m₀) ⟨1, by omega⟩) univ :=
    (hcoord ⟨1, by omega⟩).const_smul (1 + δ₁)⁻¹
  have h1b : IsPiecewiseAffineOn
      (fun p : ℝ × V ↦ (-δ₁)⁻¹ * b.repr (p.2 - m₀) ⟨1, by omega⟩) univ :=
    (hcoord ⟨1, by omega⟩).const_smul (-δ₁)⁻¹
  have h1 : IsPiecewiseAffineOn
      (fun p : ℝ × V ↦
        max (b.repr (p.2 - m₀) ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr (p.2 - m₀) ⟨1, by omega⟩ / δ₁))
      univ := by
    refine (h1a.sup h1b).congr fun p _ ↦ ?_
    simp only [div_eq_mul_inv, inv_neg]
    congr 1 <;> ring
  have hsum : IsPiecewiseAffineOn
      (fun p : ℝ × V ↦ ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr (p.2 - m₀) k| else 0)
      univ := by
    refine IsPiecewiseAffineOn.sum fun k _ ↦ ?_
    by_cases hk : (2 : ℕ) ≤ (k : ℕ)
    · simp only [hk, ite_true]
      exact (hcoord k).abs
    · simp only [hk, ite_false]
      exact isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ (ℝ × V) (0 : ℝ)) univ
  have h2 : IsPiecewiseAffineOn
      (fun p : ℝ × V ↦
        δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr (p.2 - m₀) k| else 0) univ :=
    hsum.const_smul δ₂⁻¹
  exact ((h0.add h1).add h2).congr fun p _ ↦ (octahedronGauge_def b hd δ₁ δ₂ (p.2 - m₀)).symm

private lemma isPiecewiseAffineOn_octahedronGauge_shift [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) (δ₁ δ₂ : ℝ) (m₀ : V) :
    IsPiecewiseAffineOn (fun x : V ↦ octahedronGauge b hd δ₁ δ₂ (x - m₀)) univ := by
  have hcoord : ∀ k : Fin d, IsPiecewiseAffineOn (fun x : V ↦ b.repr (x - m₀) k) univ := by
    intro k
    let fAff : V →ᴬ[ℝ] ℝ :=
      (b.coord k).toContinuousLinearMap.toContinuousAffineMap +
        ContinuousAffineMap.const ℝ V (-b.repr m₀ k)
    refine (isPiecewiseAffineOn_continuousAffineMap fAff univ).congr fun x _ ↦ ?_
    simp [fAff, sub_eq_add_neg]
  have h0 : IsPiecewiseAffineOn (fun x : V ↦ |b.repr (x - m₀) ⟨0, by omega⟩|) univ :=
    (hcoord ⟨0, by omega⟩).abs
  have h1a : IsPiecewiseAffineOn
      (fun x : V ↦ (1 + δ₁)⁻¹ * b.repr (x - m₀) ⟨1, by omega⟩) univ :=
    (hcoord ⟨1, by omega⟩).const_smul (1 + δ₁)⁻¹
  have h1b : IsPiecewiseAffineOn
      (fun x : V ↦ (-δ₁)⁻¹ * b.repr (x - m₀) ⟨1, by omega⟩) univ :=
    (hcoord ⟨1, by omega⟩).const_smul (-δ₁)⁻¹
  have h1 : IsPiecewiseAffineOn
      (fun x : V ↦
        max (b.repr (x - m₀) ⟨1, by omega⟩ / (1 + δ₁)) (-b.repr (x - m₀) ⟨1, by omega⟩ / δ₁))
      univ := by
    refine (h1a.sup h1b).congr fun x _ ↦ ?_
    simp only [div_eq_mul_inv, inv_neg]
    congr 1 <;> ring
  have hsum : IsPiecewiseAffineOn
      (fun x : V ↦ ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr (x - m₀) k| else 0) univ := by
    refine IsPiecewiseAffineOn.sum fun k _ ↦ ?_
    by_cases hk : (2 : ℕ) ≤ (k : ℕ)
    · simp only [hk, ite_true]
      exact (hcoord k).abs
    · simp only [hk, ite_false]
      exact isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ V (0 : ℝ)) univ
  have h2 : IsPiecewiseAffineOn
      (fun x : V ↦
        δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |b.repr (x - m₀) k| else 0) univ :=
    hsum.const_smul δ₂⁻¹
  exact ((h0.add h1).add h2).congr fun x _ ↦ (octahedronGauge_def b hd δ₁ δ₂ (x - m₀)).symm

/-- Compactly supported **jointly piecewise-linear octahedron push ambient isotopy**
`H_PL(t, x) = x + max(t - μ(x - m₀), 0) • b₁`. -/
@[expose] noncomputable def octahedronPushJointPL [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ : V) : PLAmbientIsotopy V where
  toAmbientIsotopy :=
    { toContinuousMap :=
        { toFun := fun p ↦ octahedronPushFun b hd δ₁ δ₂ m₀ (p.1 : ℝ) p.2
          continuous_toFun := by
            refine continuous_snd.add (Continuous.smul ?_ continuous_const)
            exact ((continuous_subtype_val.comp continuous_fst).sub
              ((continuous_octahedronGauge b hd δ₁ δ₂).comp
                (continuous_snd.sub continuous_const))).max continuous_const }
      isHomeomorph_total' := by
        have hhom := homeomorph_pushParam b hd hδ₁ m₀ (fun _ ↦ 1)
          (fun p ↦ (p.1 : ℝ) - offAxisGauge b hd δ₂ (p.2 - m₀))
          continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub
            ((continuous_offAxisGauge b hd δ₂).comp (continuous_snd.sub continuous_const)))
          (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
          (fun t x r ↦ by
            rw [add_sub_right_comm, offAxisGauge_add_smul_basis_one])
        have hfun : (fun p : I × V ↦ (p.1, octahedronPushFun b hd δ₁ δ₂ m₀ (p.1 : ℝ) p.2)) =
            (fun p : I × V ↦
              (p.1,
                p.2 + (1 * max ((p.1 : ℝ) - offAxisGauge b hd δ₂ (p.2 - m₀) -
                  max (b.repr (p.2 - m₀) ⟨1, by omega⟩ / (1 + δ₁))
                    (-b.repr (p.2 - m₀) ⟨1, by omega⟩ / δ₁)) (0 : ℝ)) • b ⟨1, by omega⟩)) := by
          ext ⟨t, x⟩
          · rfl
          · simp [octahedronPushFun, octahedronGauge_eq_offAxisGauge_add, sub_sub]
        rwa [hfun]
      map_zero_left' x := by
        dsimp [octahedronPushFun]
        have hnn := octahedronGauge_nonneg b hd hδ₁ hδ₂ (x - m₀)
        rw [max_eq_right (by linarith), zero_smul, add_zero] }
  isPLOn_toFun := by
    have hproj : IsPiecewiseAffineOn
        (fun p : ℝ × V ↦ (Set.projIcc 0 1 zero_le_one p.1 : ℝ)) univ := by
      let π₁ : (ℝ × V) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ V
      have h1 : IsPiecewiseAffineOn (fun p : ℝ × V ↦ π₁ p) univ :=
        isPiecewiseAffineOn_continuousAffineMap π₁.toContinuousAffineMap univ
      exact h1.coe_projIcc zero_le_one
    have hμ : IsPiecewiseAffineOn
        (fun p : ℝ × V ↦ octahedronGauge b hd δ₁ δ₂ (p.2 - m₀)) univ :=
      isPiecewiseAffineOn_octahedronGauge_shift_prod b hd δ₁ δ₂ m₀
    have hcoeff : IsPLOn
        (fun p : ℝ × V ↦ max ((Set.projIcc 0 1 zero_le_one p.1 : ℝ) -
          octahedronGauge b hd δ₁ δ₂ (p.2 - m₀)) 0) univ :=
      (hproj.sub hμ).posPart.isPLOn
    have hvec : IsPLOn (fun p : ℝ × V ↦
        max ((Set.projIcc 0 1 zero_le_one p.1 : ℝ) -
          octahedronGauge b hd δ₁ δ₂ (p.2 - m₀)) 0 • b ⟨1, by omega⟩) univ := by
      have hlin : IsPLOn (fun r : ℝ ↦ r • b ⟨1, by omega⟩) univ :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b ⟨1, by omega⟩)).isPLOn univ
      exact hlin.comp hcoeff (subset_univ _)
    have hsnd : IsPLOn (fun p : ℝ × V ↦ p.2) univ :=
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ ℝ V).toContinuousAffineMap univ).isPLOn
    exact (hsnd.add hvec).mono (subset_univ _)
  hasCompactSupport := by
    let B : Set V := {w : V | octahedronGauge b hd δ₁ δ₂ w ≤ 1}
    have hB : IsCompact B := isCompact_octahedronGauge_ball b hd hδ₁ hδ₂
    refine ⟨(fun w ↦ w + m₀) '' B, hB.image (continuous_id.add continuous_const), fun t x hx ↦ ?_⟩
    have hxB : 1 < octahedronGauge b hd δ₁ δ₂ (x - m₀) := by
      by_contra hle
      exact hx ⟨x - m₀, not_lt.mp hle, sub_add_cancel x m₀⟩
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change octahedronPushFun b hd δ₁ δ₂ m₀ (t : ℝ) x = x
    dsimp [octahedronPushFun]
    rw [max_eq_right (by linarith), zero_smul, add_zero]

/-- Evaluation of `octahedronPushJointPL` at `(t, x)`. -/
@[simp, grind =]
theorem octahedronPushJointPL_apply [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ : V) (t : I) (x : V) :
    (octahedronPushJointPL b hd hδ₁ hδ₂ m₀) (t, x) =
      octahedronPushFun b hd δ₁ δ₂ m₀ (t : ℝ) x :=
  rfl

/-- Underlying point map of the slicewise PL polyhedral octahedron push isotopy. -/
@[expose] noncomputable def octahedronPushSliceFun {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (m₀ : V) (t : ℝ) (x : V) : V :=
  x + (t * max (1 - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0) • b ⟨1, by omega⟩

/-- Definitional expansion of `octahedronPushSliceFun`. -/
theorem octahedronPushSliceFun_def {d : ℕ} (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d)
    (δ₁ δ₂ : ℝ) (m₀ : V) (t : ℝ) (x : V) :
    octahedronPushSliceFun b hd δ₁ δ₂ m₀ t x =
      x + (t * max (1 - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0) • b ⟨1, by omega⟩ :=
  rfl

/-- Compactly supported **slicewise piecewise-linear octahedron push ambient isotopy**
`H_sl(t, x) = x + t * max(1 - μ(x - m₀), 0) • b₁`. -/
@[expose] noncomputable def octahedronPushSlicePL [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ : V) : SlicePLAmbientIsotopy V :=
  let iso : TauCeti.AmbientIsotopy V :=
    { toContinuousMap :=
        { toFun := fun p ↦ octahedronPushSliceFun b hd δ₁ δ₂ m₀ (p.1 : ℝ) p.2
          continuous_toFun := by
            refine continuous_snd.add (Continuous.smul ?_ continuous_const)
            refine (continuous_subtype_val.comp continuous_fst).mul ?_
            exact (continuous_const.sub ((continuous_octahedronGauge b hd δ₁ δ₂).comp
              (continuous_snd.sub continuous_const))).max continuous_const }
      isHomeomorph_total' := by
        have hhom := homeomorph_pushParam b hd hδ₁ m₀ (fun t ↦ (t : ℝ))
          (fun p ↦ 1 - offAxisGauge b hd δ₂ (p.2 - m₀))
          continuous_subtype_val
          (continuous_const.sub
            ((continuous_offAxisGauge b hd δ₂).comp (continuous_snd.sub continuous_const)))
          (fun t ↦ t.2)
          (fun t x r ↦ by
            rw [add_sub_right_comm, offAxisGauge_add_smul_basis_one])
        have hfun : (fun p : I × V ↦ (p.1, octahedronPushSliceFun b hd δ₁ δ₂ m₀ (p.1 : ℝ) p.2)) =
            (fun p : I × V ↦
              (p.1,
                p.2 + ((p.1 : ℝ) * max (1 - offAxisGauge b hd δ₂ (p.2 - m₀) -
                  max (b.repr (p.2 - m₀) ⟨1, by omega⟩ / (1 + δ₁))
                    (-b.repr (p.2 - m₀) ⟨1, by omega⟩ / δ₁)) (0 : ℝ)) • b ⟨1, by omega⟩)) := by
          ext ⟨t, x⟩
          · rfl
          · simp [octahedronPushSliceFun, octahedronGauge_eq_offAxisGauge_add, sub_sub]
        rwa [hfun]
      map_zero_left' x := by
        dsimp [octahedronPushSliceFun]
        simp }
  let K : Set V := (fun w ↦ w + m₀) '' {w : V | octahedronGauge b hd δ₁ δ₂ w ≤ 1}
  have hK : IsCompact K :=
    (isCompact_octahedronGauge_ball b hd hδ₁ hδ₂).image (continuous_id.add continuous_const)
  have hout : ∀ (t : I) (x : V), x ∉ K → iso.toContinuousMap (t, x) = x := fun t x hx ↦ by
    have hxB : 1 < octahedronGauge b hd δ₁ δ₂ (x - m₀) := by
      by_contra hle
      exact hx ⟨x - m₀, not_lt.mp hle, sub_add_cancel x m₀⟩
    change octahedronPushSliceFun b hd δ₁ δ₂ m₀ (t : ℝ) x = x
    dsimp [octahedronPushSliceFun]
    rw [max_eq_right (by linarith), mul_zero, zero_smul, add_zero]
  have hPL : ∀ t : I, IsPLOn (iso.homeomorph t) univ := fun t ↦ by
    have hμ : IsPiecewiseAffineOn (fun x : V ↦ octahedronGauge b hd δ₁ δ₂ (x - m₀)) univ :=
      isPiecewiseAffineOn_octahedronGauge_shift b hd δ₁ δ₂ m₀
    have h1 : IsPiecewiseAffineOn (fun _ : V ↦ (1 : ℝ)) univ :=
      isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ V (1 : ℝ)) univ
    have hcoeff : IsPLOn
        (fun x : V ↦ (t : ℝ) * max (1 - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0) univ :=
      (((h1.sub hμ).posPart).const_smul (t : ℝ)).isPLOn
    have hvec : IsPLOn
        (fun x : V ↦ ((t : ℝ) * max (1 - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0) •
          b ⟨1, by omega⟩) univ := by
      have hlin : IsPLOn (fun r : ℝ ↦ r • b ⟨1, by omega⟩) univ :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b ⟨1, by omega⟩)).isPLOn univ
      exact hlin.comp hcoeff (subset_univ _)
    refine ((isPLOn_id univ).add hvec).congr fun x _ ↦ ?_
    rw [TauCeti.AmbientIsotopy.homeomorph_apply]
    rfl
  { toAmbientIsotopy := iso
    isPLOn_slice := hPL
    hasCompactSupport := ⟨K, hK, hout⟩
    incrementalLip := fun t₀ ε hε ↦ by
      have hPL_inv : IsPLOn (iso.homeomorph t₀).symm univ :=
        isPLOn_homeomorph_symm_of_hasCompactSupport _ (hPL t₀) hK fun x hx ↦ by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply]
          exact hout t₀ x hx
      have hout_inv : ∀ y ∉ K, (iso.homeomorph t₀).symm y = y := fun y hy ↦
        (iso.homeomorph t₀).symm_apply_eq.mpr
          (by rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact (hout t₀ y hy).symm)
      rcases isPLOn_lipschitzWith_of_hasCompactSupport hPL_inv hK hout_inv with ⟨L_inv, hL_inv⟩
      rcases octahedronGauge_lipschitzWith b hd δ₁ δ₂ with ⟨L_μ, hL_μ⟩
      let L_v : ℝ := L_μ * ‖b ⟨1, by omega⟩‖ * L_inv
      have hL_v_nn : 0 ≤ L_v :=
        mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)) (NNReal.coe_nonneg _)
      refine ⟨(ε : ℝ) / (L_v + 1), by positivity, fun t ht ↦ ?_⟩
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      set x₁ := (iso.homeomorph t₀).symm y₁
      set x₂ := (iso.homeomorph t₀).symm y₂
      have hy₁ : iso.homeomorph t₀ x₁ = y₁ := (iso.homeomorph t₀).apply_symm_apply y₁
      have hy₂ : iso.homeomorph t₀ x₂ = y₂ := (iso.homeomorph t₀).apply_symm_apply y₂
      let φ : V → ℝ := fun x ↦ max (1 - octahedronGauge b hd δ₁ δ₂ (x - m₀)) 0
      have hφ_lip : LipschitzWith L_μ φ := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [Real.dist_eq]
        refine (abs_max_sub_max_le (1 - octahedronGauge b hd δ₁ δ₂ (u - m₀)) 0
          (1 - octahedronGauge b hd δ₁ δ₂ (v - m₀)) 0).trans
          (max_le ?_ (by rw [sub_self, abs_zero]; positivity))
        have heq : (1 - octahedronGauge b hd δ₁ δ₂ (u - m₀)) -
            (1 - octahedronGauge b hd δ₁ δ₂ (v - m₀)) =
            -(octahedronGauge b hd δ₁ δ₂ (u - m₀) - octahedronGauge b hd δ₁ δ₂ (v - m₀)) := by ring
        rw [heq, abs_neg, ← Real.dist_eq]
        simpa [dist_eq_norm] using hL_μ.dist_le_mul (u - m₀) (v - m₀)
      have hdiff1 : iso.homeomorph t x₁ - y₁ = ((t : ℝ) - (t₀ : ℝ)) • (φ x₁ • b ⟨1, by omega⟩) := by
        rw [← hy₁, TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
        change octahedronPushSliceFun b hd δ₁ δ₂ m₀ (t : ℝ) x₁ -
          octahedronPushSliceFun b hd δ₁ δ₂ m₀ (t₀ : ℝ) x₁ = _
        dsimp [octahedronPushSliceFun, φ]
        rw [mul_smul (t : ℝ), mul_smul (t₀ : ℝ)]
        module
      have hdiff2 : iso.homeomorph t x₂ - y₂ = ((t : ℝ) - (t₀ : ℝ)) • (φ x₂ • b ⟨1, by omega⟩) := by
        rw [← hy₂, TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
        change octahedronPushSliceFun b hd δ₁ δ₂ m₀ (t : ℝ) x₂ -
          octahedronPushSliceFun b hd δ₁ δ₂ m₀ (t₀ : ℝ) x₂ = _
        dsimp [octahedronPushSliceFun, φ]
        rw [mul_smul (t : ℝ), mul_smul (t₀ : ℝ)]
        module
      rw [dist_eq_norm, hdiff1, hdiff2, ← smul_sub, ← sub_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, ← Real.dist_eq, ← Subtype.dist_eq, ← Real.dist_eq]
      have hdt : dist t t₀ < (ε : ℝ) / (L_v + 1) := ht
      calc dist t t₀ * (dist (φ x₁) (φ x₂) * ‖b ⟨1, by omega⟩‖)
          ≤ dist t t₀ * (((L_μ : ℝ) * dist x₁ x₂) * ‖b ⟨1, by omega⟩‖) := by
            gcongr; exact hφ_lip.dist_le_mul x₁ x₂
        _ ≤ dist t t₀ * (((L_μ : ℝ) * ((L_inv : ℝ) * dist y₁ y₂)) * ‖b ⟨1, by omega⟩‖) := by
            gcongr; exact hL_inv.dist_le_mul y₁ y₂
        _ = (dist t t₀ * L_v) * dist y₁ y₂ := by dsimp [L_v]; ring
        _ ≤ (ε : ℝ) * dist y₁ y₂ := by
            gcongr
            have h1 : dist t t₀ * L_v ≤ dist t t₀ * (L_v + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
            have h2 : dist t t₀ * (L_v + 1) ≤ (ε : ℝ) := by
              have hpos : (0 : ℝ) < L_v + 1 := by positivity
              exact (le_div_iff₀ hpos).mp hdt.le
            exact h1.trans h2 }

/-- Evaluation of `octahedronPushSlicePL` at `(t, x)`. -/
@[simp, grind =]
theorem octahedronPushSlicePL_apply [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ : V) (t : I) (x : V) :
    (octahedronPushSlicePL b hd hδ₁ hδ₂ m₀) (t, x) =
      octahedronPushSliceFun b hd δ₁ δ₂ m₀ (t : ℝ) x :=
  rfl

/-- `octahedronPushJointPL` and `octahedronPushSlicePL` have identical final homeomorphisms. -/
theorem octahedronPushJointPL_final_eq [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ x : V) :
    (octahedronPushJointPL b hd hδ₁ hδ₂ m₀).toAmbientIsotopy.final x =
      (octahedronPushSlicePL b hd hδ₁ hδ₂ m₀).toAmbientIsotopy.final x := by
  rw [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.final_apply,
    ← PLAmbientIsotopy.coe_apply, ← SlicePLAmbientIsotopy.coe_apply,
    octahedronPushJointPL_apply, octahedronPushSlicePL_apply]
  simp [octahedronPushFun, octahedronPushSliceFun]

/-- `octahedronPushJointPL` fixes `{x | μ(x - m₀) ≥ 1}` pointwise at all times `t ∈ [0, 1]`. -/
theorem octahedronPushJointPL_apply_of_one_le [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ : V) (t : I) {x : V} (hx : 1 ≤ octahedronGauge b hd δ₁ δ₂ (x - m₀)) :
    (octahedronPushJointPL b hd hδ₁ hδ₂ m₀).toAmbientIsotopy.toContinuousMap (t, x) = x := by
  rw [← PLAmbientIsotopy.coe_apply, octahedronPushJointPL_apply]
  dsimp [octahedronPushFun]
  have hle : (t : ℝ) - octahedronGauge b hd δ₁ δ₂ (x - m₀) ≤ 0 := by linarith [t.2.2]
  rw [max_eq_right hle, zero_smul, add_zero]

/-- `octahedronPushSlicePL` fixes `{x | μ(x - m₀) ≥ 1}` pointwise at all times `t ∈ [0, 1]`. -/
theorem octahedronPushSlicePL_apply_of_one_le [FiniteDimensional ℝ V] {d : ℕ}
    (b : Basis (Fin d) ℝ V) (hd : 2 ≤ d) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (m₀ : V) (t : I) {x : V} (hx : 1 ≤ octahedronGauge b hd δ₁ δ₂ (x - m₀)) :
    (octahedronPushSlicePL b hd hδ₁ hδ₂ m₀).toAmbientIsotopy.toContinuousMap (t, x) = x := by
  rw [← SlicePLAmbientIsotopy.coe_apply, octahedronPushSlicePL_apply]
  dsimp [octahedronPushSliceFun]
  rw [max_eq_right (by linarith), mul_zero, zero_smul, add_zero]

end OctahedronPush

end PaperLib.KnotTheory
