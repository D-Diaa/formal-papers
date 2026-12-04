/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.HilbertMetric
public import PaperLib.Analysis.Matrix.MixedNormDuality
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Mixed $\ell^p \to \ell^q$ Power Iteration for Nonnegative Matrices

This module proves the Gautier–Tudisco–Hein (2019, Theorem 3.3) uniqueness and global convergence
theorem for the nonlinear $\ell^p \to \ell^q$ power iteration on nonnegative matrices (`1 < q ≤ p`)
when either $p > q$ or $A^{\mathsf{T}} A$ is irreducible, entirely under standard Lean axioms, along
with one-dimensional non-vacuity and two-dimensional reducible sharpness witnesses.

## Main declarations

- `Matrix.gth_nonneg_mixedNorm_power_iteration`: when $A \ge 0$, every row of $A^{\mathsf{T}} A$
  contains a positive entry, $1 < q \le p$, and either $p > q$ or $A^{\mathsf{T}} A$ is
  irreducible, $f_A(x) = \|A x\|_q / \|x\|_p$ has a unique normalized entrywise positive critical
  point $x^+$, and the power sequence $y_0 = x_0 / \|x_0\|_p$, $y_{k+1} = T_{A,p,q}(y_k)$ converges
  to $x^+$ for every entrywise positive starting vector $x_0$.
- `Matrix.gth_finOne_witness`: one-dimensional witness showing joint consistency of all hypotheses.
- `Matrix.gth_reducible_finTwo_counterexample`: two-dimensional witness showing non-uniqueness when
  $p = q = 2$ and $A^{\mathsf{T}} A = I_2$ is reducible.
-/

public section

open Filter Finset Set Topology
open scoped Matrix

namespace Matrix

section PowerIterationConvergence

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma dualExp_sub_one {p : ℝ} (hp : 1 < p) : p / (p - 1) - 1 = 1 / (p - 1) := by
  have h : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp; ring

private lemma dualExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]; linarith

omit [Fintype n] in
private lemma exists_entry_pos_of_mulVec_pos {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k) (j : n) :
    ∃ i : m, 0 < A i j := by
  obtain ⟨k, hjk⟩ := hATA j
  have hsum : 0 < ∑ i : m, A i j * A i k := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hjk
  obtain ⟨i, _, hi⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ ↦ mul_nonneg (hA i j) (hA i k)).mp hsum
  exact ⟨i, lt_of_le_of_ne (hA i j) fun h0 ↦ by simp [← h0] at hi⟩

omit [Fintype n] in
private lemma diag_ATA_pos {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k) (j : n) :
    0 < (Aᵀ * A) j j := by
  obtain ⟨i, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j
  have hle : A i j * A i j ≤ ∑ r : m, A r j * A r j :=
    Finset.single_le_sum (fun r _ ↦ mul_nonneg (hA r j) (hA r j)) (Finset.mem_univ i)
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using (mul_pos hAi hAi).trans_le hle

omit [Fintype m] in
private lemma mulVec_pos_nonneg {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : m) : 0 ≤ (A *ᵥ x) i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)

private lemma mulVec_ne_zero_of_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {x : n → ℝ} (hx : ∀ j, 0 < x j) : A *ᵥ x ≠ 0 := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  obtain ⟨i₀, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j₀
  have hpos : 0 < (A *ᵥ x) i₀ := by
    have hle : A i₀ j₀ * x j₀ ≤ ∑ j : n, A i₀ j * x j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA i₀ j) (hx j).le) (Finset.mem_univ j₀)
    exact (mul_pos hAi (hx j₀)).trans_le hle
  exact fun h0 ↦ hpos.ne' (congrFun h0 i₀)

private lemma transpose_mulVec_duality_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {q : ℝ} (hq : 1 < q) {x : n → ℝ} (hx : ∀ j, 0 < x j) (j : n) :
    0 < (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hAx_ne : A *ᵥ x ≠ 0 := mulVec_ne_zero_of_pos hA hATA hx
  have hAx_nn : ∀ i, 0 ≤ (A *ᵥ x) i := fun i ↦ mulVec_pos_nonneg hA (fun l ↦ (hx l).le) i
  have hAx_norm : 0 < lpNormReal q (A *ᵥ x) := lpNormReal_pos hq0 hAx_ne
  obtain ⟨i₀, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j
  have hAxi₀ : 0 < (A *ᵥ x) i₀ := by
    have hle : A i₀ j * x j ≤ ∑ l : n, A i₀ l * x l :=
      Finset.single_le_sum (fun l _ ↦ mul_nonneg (hA i₀ l) (hx l).le) (Finset.mem_univ j)
    exact (mul_pos hAi (hx j)).trans_le hle
  have hJ_pos : 0 < lpDualityMap q (A *ᵥ x) i₀ := by
    rw [lpDualityMap_pos_apply hq hAx_ne hAx_nn i₀]
    exact div_pos (Real.rpow_pos_of_pos hAxi₀ _) (Real.rpow_pos_of_pos hAx_norm _)
  have hJ_nn : ∀ i, 0 ≤ lpDualityMap q (A *ᵥ x) i := fun i ↦ by
    rw [lpDualityMap_pos_apply hq hAx_ne hAx_nn i]
    exact div_nonneg (Real.rpow_nonneg (hAx_nn i) _) (Real.rpow_nonneg (lpNormReal_nonneg _ _) _)
  have hle : A i₀ j * lpDualityMap q (A *ᵥ x) i₀ ≤
      ∑ i : m, Aᵀ j i * lpDualityMap q (A *ᵥ x) i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hA i j) (hJ_nn i)) (Finset.mem_univ i₀)
  exact (mul_pos hAi hJ_pos).trans_le hle

private lemma salient_posCone (α : Type*) :
    ((PointedCone.positive ℝ (α → ℝ) : ConvexCone ℝ (α → ℝ))).Salient := by
  intro x hx hx0 hnx
  apply hx0
  ext j
  exact le_antisymm (neg_nonneg.mp (hnx j)) (hx j)

private lemma isClosed_posCone (α : Type*) :
    IsClosed (PointedCone.positive ℝ (α → ℝ) : Set (α → ℝ)) := by
  have hset : (PointedCone.positive ℝ (α → ℝ) : Set (α → ℝ)) = ⋂ j : α, {x | 0 ≤ x j} := by
    ext x; simp [Pi.le_def]
  rw [hset]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

omit [Fintype n] in
private lemma samePart_posCone [Finite n] [Nonempty n] {u v : n → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    PaperLib.PointedCone.SamePart (PointedCone.positive ℝ (n → ℝ)) u v := by
  let := Fintype.ofFinite n
  let a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j / v j
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ v j / u j
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have ha : 0 < a := (div_pos (hu j₀) (hv j₀)).trans_le
    (Finset.le_sup' (fun j ↦ u j / v j) (Finset.mem_univ j₀))
  have hb : 0 < b := (div_pos (hv j₀) (hu j₀)).trans_le
    (Finset.le_sup' (fun j ↦ v j / u j) (Finset.mem_univ j₀))
  refine ⟨fun j ↦ (hu j).le, fun j ↦ (hv j).le, a, b, ha, hb, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hle : v j / u j ≤ b := Finset.le_sup' (fun k ↦ v k / u k) (Finset.mem_univ j)
    exact sub_nonneg.mpr ((div_le_iff₀ (hu j)).mp hle)
  · have hle : u j / v j ≤ a := Finset.le_sup' (fun k ↦ u k / v k) (Finset.mem_univ j)
    exact sub_nonneg.mpr ((div_le_iff₀ (hv j)).mp hle)

omit [Fintype n] in
private lemma posCone_gauges [Finite n] [Nonempty n] {u v : n → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    let C := PointedCone.positive ℝ (n → ℝ)
    let α := C.coneLowerGauge u v
    let β := C.coneUpperGauge u v
    0 < α ∧ α ≤ β ∧ (∀ j, α * v j ≤ u j ∧ u j ≤ β * v j) ∧
      C.hilbertDist u v = Real.log (β / α) := by
  let := Fintype.ofFinite n
  let C := PointedCone.positive ℝ (n → ℝ)
  have hC : (C : ConvexCone ℝ (n → ℝ)).Salient := salient_posCone n
  have hcl : IsClosed (C : Set (n → ℝ)) := isClosed_posCone n
  have huv : PaperLib.PointedCone.SamePart C u v := samePart_posCone hu hv
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hu0 : u ≠ 0 := fun h0 ↦ (hu j₀).ne' (congrFun h0 j₀)
  refine ⟨PointedCone.coneLowerGauge_pos hC huv hu0,
    PointedCone.coneLowerGauge_le_coneUpperGauge hC huv hu0, fun j ↦ ⟨?_, ?_⟩, ?_⟩
  · exact sub_nonneg.mp (PointedCone.sub_coneLowerGauge_smul_mem hC hcl huv hu0 j)
  · exact sub_nonneg.mp (PointedCone.coneUpperGauge_smul_sub_mem hcl huv.dominates_symm j)
  · rw [PointedCone.hilbertDist_def]

private lemma unnormStep_formula [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {x : n → ℝ} (hx : ∀ j, 0 < x j) :
    let v₀ : n → ℝ := Aᵀ *ᵥ (fun i ↦ (A *ᵥ x) i ^ (q - 1))
    (∀ j, 0 < v₀ j) ∧
      gthPowerStep A p q x =
        (lpNormReal (p / (p - 1)) v₀ ^ (1 / (p - 1)))⁻¹ •
          fun j ↦ v₀ j ^ (1 / (p - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_dual : 1 < p / (p - 1) := dualExp_gt_one hp
  have hAx_ne := mulVec_ne_zero_of_pos hA hATA hx
  have hAx_nn (i : m) : 0 ≤ (A *ᵥ x) i := mulVec_pos_nonneg hA (fun l ↦ (hx l).le) i
  have hAx_norm : 0 < lpNormReal q (A *ᵥ x) := lpNormReal_pos hq0 hAx_ne
  let d : ℝ := lpNormReal q (A *ᵥ x) ^ (q - 1)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hAx_norm _
  let v₀ : n → ℝ := Aᵀ *ᵥ (fun i ↦ (A *ᵥ x) i ^ (q - 1))
  have hJq : lpDualityMap q (A *ᵥ x) = d⁻¹ • fun i ↦ (A *ᵥ x) i ^ (q - 1) := by
    ext i
    rw [lpDualityMap_pos_apply hq hAx_ne hAx_nn i, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hmul : Aᵀ *ᵥ lpDualityMap q (A *ᵥ x) = d⁻¹ • v₀ := by
    rw [hJq, Matrix.mulVec_smul]
  have hv_pos := transpose_mulVec_duality_pos hA hATA hq hx
  have hv₀_pos (j : n) : 0 < v₀ j := by
    have hsm : (d⁻¹ • v₀) j = d⁻¹ * v₀ j := rfl
    have hlt : 0 < d⁻¹ * v₀ j := hsm ▸ hmul ▸ hv_pos j
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hd_pos)).mp hlt
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ (hv₀_pos j₀).ne' (congrFun h0 j₀)
  have hgth : gthPowerStep A p q x = lpDualityMap (p / (p - 1)) v₀ := by
    rw [gthPowerStep_def, hmul, lpDualityMap_smul hp_dual (inv_pos.mpr hd_pos)]
  refine ⟨hv₀_pos, ?_⟩
  ext j
  rw [hgth, lpDualityMap_pos_apply hp_dual hv₀_ne (fun l ↦ (hv₀_pos l).le) j, dualExp_sub_one hp,
    Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

private lemma hilbertDist_gthPowerStep_le [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u v : n → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    (PointedCone.positive ℝ (n → ℝ)).hilbertDist
        (gthPowerStep A p q u) (gthPowerStep A p q v) ≤
      ((q - 1) / (p - 1)) * (PointedCone.positive ℝ (n → ℝ)).hilbertDist u v := by
  let C := PointedCone.positive ℝ (n → ℝ)
  have hC : (C : ConvexCone ℝ (n → ℝ)).Salient := salient_posCone n
  obtain ⟨hα, hαβ, hbounds, hdist⟩ := posCone_gauges hu hv
  let α := C.coneLowerGauge u v
  let β := C.coneUpperGauge u v
  have hβ : 0 < β := hα.trans_le hαβ
  let Fu : n → ℝ := fun j ↦ (Aᵀ *ᵥ (fun i ↦ (A *ᵥ u) i ^ (q - 1))) j ^ (1 / (p - 1))
  let Fv : n → ℝ := fun j ↦ (Aᵀ *ᵥ (fun i ↦ (A *ᵥ v) i ^ (q - 1))) j ^ (1 / (p - 1))
  have hu_step := unnormStep_formula hA hATA hp hq hu
  have hv_step := unnormStep_formula hA hATA hp hq hv
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp_dual : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) hp1
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hFv_pos (j : n) : 0 < Fv j := Real.rpow_pos_of_pos (hv_step.1 j) _
  have hFv_ne : Fv ≠ 0 := fun h0 ↦ (hFv_pos j₀).ne' (congrFun h0 j₀)
  have hAx_lo (i : m) : α * (A *ᵥ v) i ≤ (A *ᵥ u) i := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm α (A i j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbounds j).1 (hA i j)
  have hAx_hi (i : m) : (A *ᵥ u) i ≤ β * (A *ᵥ v) i := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm β (A i j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbounds j).2 (hA i j)
  have hAxv_nn (i : m) : 0 ≤ (A *ᵥ v) i := mulVec_pos_nonneg hA (fun j ↦ (hv j).le) i
  have hAxu_nn (i : m) : 0 ≤ (A *ᵥ u) i := mulVec_pos_nonneg hA (fun j ↦ (hu j).le) i
  let θ : ℝ := (q - 1) / (p - 1)
  have hθ_eq : θ = (q - 1) * (1 / (p - 1)) := by rw [mul_one_div]
  have hFu_lo : Fu - α ^ θ • Fv ∈ C := fun j ↦ sub_nonneg.mpr <| by
    have hV_lo : α ^ (q - 1) * (Aᵀ *ᵥ (fun i ↦ (A *ᵥ v) i ^ (q - 1))) j ≤
        (Aᵀ *ᵥ (fun i ↦ (A *ᵥ u) i ^ (q - 1))) j := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (α ^ (q - 1)) (Aᵀ j i), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hA i j)
      rw [← Real.mul_rpow hα.le (hAxv_nn i)]
      exact Real.rpow_le_rpow (mul_nonneg hα.le (hAxv_nn i)) (hAx_lo i) hq1.le
    have hr := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hα.le _) (hv_step.1 j).le) hV_lo (one_div_pos.mpr hp1).le
    rw [Real.mul_rpow (Real.rpow_nonneg hα.le _) (hv_step.1 j).le,
      ← Real.rpow_mul hα.le, ← hθ_eq] at hr
    exact hr
  have hFu_hi : β ^ θ • Fv - Fu ∈ C := fun j ↦ sub_nonneg.mpr <| by
    have hV_hi : (Aᵀ *ᵥ (fun i ↦ (A *ᵥ u) i ^ (q - 1))) j ≤
        β ^ (q - 1) * (Aᵀ *ᵥ (fun i ↦ (A *ᵥ v) i ^ (q - 1))) j := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (β ^ (q - 1)) (Aᵀ j i), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hA i j)
      rw [← Real.mul_rpow hβ.le (hAxv_nn i)]
      exact Real.rpow_le_rpow (hAxu_nn i) (hAx_hi i) hq1.le
    have hr := Real.rpow_le_rpow (hu_step.1 j).le hV_hi (one_div_pos.mpr hp1).le
    rw [Real.mul_rpow (Real.rpow_nonneg hβ.le _) (hv_step.1 j).le,
      ← Real.rpow_mul hβ.le, ← hθ_eq] at hr
    exact hr
  have hF_dist := (PointedCone.coneLowerGauge_le_coneUpperGauge_of_brackets hC
    (fun j ↦ (hFv_pos j).le) hFv_ne (Real.rpow_pos_of_pos hα θ) hFu_lo hFu_hi).2.2.2
  have hu_c : 0 < (lpNormReal (p / (p - 1)) (Aᵀ *ᵥ fun i ↦ (A *ᵥ u) i ^ (q - 1)) ^
      (1 / (p - 1)))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos
    (lpNormReal_pos hp_dual (fun h0 ↦ (hu_step.1 j₀).ne' (congrFun h0 j₀))) _)
  have hv_c : 0 < (lpNormReal (p / (p - 1)) (Aᵀ *ᵥ fun i ↦ (A *ᵥ v) i ^ (q - 1)) ^
      (1 / (p - 1)))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos
    (lpNormReal_pos hp_dual (fun h0 ↦ (hv_step.1 j₀).ne' (congrFun h0 j₀))) _)
  rw [hu_step.2, hv_step.2, PointedCone.hilbertDist_smul C hu_c hv_c]
  refine hF_dist.trans_eq ?_
  rw [← Real.div_rpow hβ.le hα.le, Real.log_rpow (div_pos hβ hα), hdist]

private lemma hilbertDist_sandwich [Nonempty n] {p : ℝ} (hp : 0 < p) {u v : n → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (hun : lpNormReal p u = 1) (hvn : lpNormReal p v = 1) :
    ∀ j, Real.exp (-(PointedCone.positive ℝ (n → ℝ)).hilbertDist u v) * v j ≤ u j ∧
      u j ≤ Real.exp ((PointedCone.positive ℝ (n → ℝ)).hilbertDist u v) * v j := by
  let C := PointedCone.positive ℝ (n → ℝ)
  obtain ⟨hα, hαβ, hbounds, hdist⟩ := posCone_gauges hu hv
  let α := C.coneLowerGauge u v
  let β := C.coneUpperGauge u v
  have hβ : 0 < β := hα.trans_le hαβ
  have hα_le1 : α ≤ 1 := by
    have hnorm := lpNormReal_mono_of_nonneg hp
      (fun j ↦ mul_nonneg hα.le (hv j).le) (fun j ↦ (hbounds j).1)
    have hsm : lpNormReal p (α • v) = α * lpNormReal p v := by
      rw [lpNormReal_smul hp, abs_of_pos hα]
    change lpNormReal p (α • v) ≤ lpNormReal p u at hnorm
    rwa [hsm, hun, hvn, mul_one] at hnorm
  have h1_leβ : 1 ≤ β := by
    have hnorm := lpNormReal_mono_of_nonneg hp (fun j ↦ (hu j).le) (fun j ↦ (hbounds j).2)
    have hsm : lpNormReal p (β • v) = β * lpNormReal p v := by
      rw [lpNormReal_smul hp, abs_of_pos hβ]
    change lpNormReal p u ≤ lpNormReal p (β • v) at hnorm
    rwa [hsm, hun, hvn, mul_one] at hnorm
  have hexp_pos : Real.exp (C.hilbertDist u v) = β / α := by
    rw [hdist, Real.exp_log (div_pos hβ hα)]
  have hexp_neg : Real.exp (-C.hilbertDist u v) = α / β := by
    rw [Real.exp_neg, hexp_pos, inv_div]
  intro j
  rw [hexp_neg, hexp_pos]
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (div_le_self hα.le h1_leβ) (hv j).le).trans (hbounds j).1
  · exact (hbounds j).2.trans (mul_le_mul_of_nonneg_right (le_div_self hβ.le hα hα_le1) (hv j).le)

private lemma eq_of_hilbertDist_eq_zero [Nonempty n] {p : ℝ} (hp : 0 < p) {u v : n → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (hun : lpNormReal p u = 1) (hvn : lpNormReal p v = 1)
    (hd : (PointedCone.positive ℝ (n → ℝ)).hilbertDist u v = 0) : u = v := by
  ext j
  have h := hilbertDist_sandwich hp hu hv hun hvn j
  rw [hd, neg_zero, Real.exp_zero, one_mul] at h
  exact le_antisymm h.2 h.1

private lemma tendsto_of_hilbertDist_tendsto_zero [Nonempty n] {p : ℝ} (hp : 0 < p)
    {y : ℕ → n → ℝ} (hy_pos : ∀ k j, 0 < y k j) (hy_norm : ∀ k, lpNormReal p (y k) = 1)
    {x : n → ℝ} (hx_pos : ∀ j, 0 < x j) (hx_norm : lpNormReal p x = 1)
    (htend : Tendsto (fun k ↦ (PointedCone.positive ℝ (n → ℝ)).hilbertDist (y k) x)
      atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  have hlo (k : ℕ) :
      Real.exp (-(PointedCone.positive ℝ (n → ℝ)).hilbertDist (y k) x) * x j ≤ y k j :=
    (hilbertDist_sandwich hp (hy_pos k) hx_pos (hy_norm k) hx_norm j).1
  have hhi (k : ℕ) :
      y k j ≤ Real.exp ((PointedCone.positive ℝ (n → ℝ)).hilbertDist (y k) x) * x j :=
    (hilbertDist_sandwich hp (hy_pos k) hx_pos (hy_norm k) hx_norm j).2
  have h1 : Tendsto
      (fun k ↦ Real.exp (-(PointedCone.positive ℝ (n → ℝ)).hilbertDist (y k) x) * x j)
      atTop (𝓝 (x j)) := by
    simpa [Real.exp_zero, one_mul] using
      ((Real.continuous_exp.continuousAt.tendsto.comp htend.neg).mul_const (x j))
  have h2 : Tendsto
      (fun k ↦ Real.exp ((PointedCone.positive ℝ (n → ℝ)).hilbertDist (y k) x) * x j)
      atTop (𝓝 (x j)) := by
    simpa [Real.exp_zero, one_mul] using
      ((Real.continuous_exp.continuousAt.tendsto.comp htend).mul_const (x j))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hlo hhi

omit [Fintype n] in
private lemma continuousAt_hilbertDist_pos [Finite n] [Nonempty n] {x w : n → ℝ}
    (hx : ∀ j, 0 < x j) (hw : ∀ j, 0 < w j) :
    ContinuousAt (fun y : n → ℝ ↦ (PointedCone.positive ℝ (n → ℝ)).hilbertDist y x) w := by
  let := Fintype.ofFinite n
  let C := PointedCone.positive ℝ (n → ℝ)
  have hC : (C : ConvexCone ℝ (n → ℝ)).Salient := salient_posCone n
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := (Real.exp (ε / 2) - 1) / (Real.exp (ε / 2) + 1)
  have he1 : 1 < Real.exp (ε / 2) := Real.one_lt_exp_iff.mpr (half_pos hε)
  have hδ0 : 0 < δ := div_pos (sub_pos.mpr he1) (by linarith)
  have h1δ : 0 < 1 - δ := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hlog : Real.log ((1 + δ) / (1 - δ)) = ε / 2 := by
    have hdiv : (1 + δ) / (1 - δ) = Real.exp (ε / 2) := by
      dsimp [δ]; field_simp [(show Real.exp (ε / 2) + 1 ≠ 0 by linarith)]; ring
    rw [hdiv, Real.log_exp]
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hw j
  refine ⟨δ * m₀, mul_pos hδ0 hm₀, fun {y} hy ↦ ?_⟩
  have hcoord (j : n) : |y j - w j| < δ * w j := by
    rw [dist_pi_lt_iff (mul_pos hδ0 hm₀)] at hy
    calc |y j - w j| < δ * m₀ := hy j
      _ ≤ δ * w j := mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ j)) hδ0.le
  have hy_pos (j : n) : 0 < y j := by
    have := abs_sub_lt_iff.mp (hcoord j)
    nlinarith [hw j]
  have hy_lo : y - (1 - δ) • w ∈ C := fun j ↦ sub_nonneg.mpr <| by
    change (1 - δ) * w j ≤ y j
    have := (abs_lt.mp (hcoord j)).1; linarith
  have hy_hi : (1 + δ) • w - y ∈ C := fun j ↦ sub_nonneg.mpr <| by
    change y j ≤ (1 + δ) * w j
    have := (abs_lt.mp (hcoord j)).2; linarith
  have hw0 : w ≠ 0 := fun h0 ↦ (hw j₀).ne' (congrFun h0 j₀)
  have hdw_le : C.hilbertDist y w ≤ Real.log ((1 + δ) / (1 - δ)) :=
    (PointedCone.coneLowerGauge_le_coneUpperGauge_of_brackets hC (fun j ↦ (hw j).le) hw0 h1δ
      hy_lo hy_hi).2.2.2
  have htri1 : C.hilbertDist y x - C.hilbertDist w x ≤ C.hilbertDist y w := by
    linarith [PointedCone.hilbertDist_triangle hC (samePart_posCone hy_pos hw)
      (samePart_posCone hw hx)]
  have htri2 : C.hilbertDist w x - C.hilbertDist y x ≤ C.hilbertDist y w := by
    rw [PointedCone.hilbertDist_comm hC (samePart_posCone hy_pos hw)]
    linarith [PointedCone.hilbertDist_triangle hC (samePart_posCone hw hy_pos)
      (samePart_posCone hy_pos hx)]
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma continuousAt_gthPowerStep_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {w : n → ℝ} (hw : ∀ j, 0 < w j) :
    ContinuousAt (gthPowerStep A p q) w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp_dual : 1 < p / (p - 1) := dualExp_gt_one hp
  let F₀ : (n → ℝ) → (n → ℝ) := fun y ↦ Aᵀ *ᵥ (fun i ↦ (A *ᵥ y) i ^ (q - 1))
  let G : (n → ℝ) → (n → ℝ) := fun y j ↦
    (F₀ y j) ^ (1 / (p - 1)) / (lpNormReal (p / (p - 1)) (F₀ y)) ^ (1 / (p - 1))
  have hopen : IsOpen {y : n → ℝ | ∀ j, 0 < y j} := by
    have hset : {y : n → ℝ | ∀ j, 0 < y j} = ⋂ j : n, {y | 0 < y j} := by ext; simp
    rw [hset]; exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  have hev : gthPowerStep A p q =ᶠ[𝓝 w] G := by
    filter_upwards [hopen.mem_nhds hw] with y hy
    rw [(unnormStep_formula hA hATA hp hq hy).2]
    ext j
    simp only [G, F₀, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  refine ContinuousAt.congr ?_ hev.symm
  have hF₀_cont : Continuous F₀ := by
    refine continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine continuous_const.mul ?_
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hq1.le)
    exact continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply k)
  have hden_ne : lpNormReal (p / (p - 1)) (F₀ w) ^ (1 / (p - 1)) ≠ 0 := by
    have hw_pos := (unnormStep_formula hA hATA hp hq hw).1
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hw_ne : F₀ w ≠ 0 := fun h0 ↦ (hw_pos j₀).ne' (congrFun h0 j₀)
    exact (Real.rpow_pos_of_pos (lpNormReal_pos (zero_lt_one.trans hp_dual) hw_ne) _).ne'
  refine continuousAt_pi.mpr fun j ↦ ContinuousAt.div ?_ ?_ hden_ne
  · exact ((continuous_apply j).comp hF₀_cont).continuousAt.rpow_const
      (Or.inr (one_div_pos.mpr hp1).le)
  · exact ((continuous_lpNormReal (zero_lt_one.trans hp_dual)).comp hF₀_cont).continuousAt
      |>.rpow_const (Or.inr (one_div_pos.mpr hp1).le)

private lemma continuousAt_iterate_gthPowerStep_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∀ t : ℕ, ∀ {w : n → ℝ}, (∀ j, 0 < w j) →
      (∀ j, 0 < (gthPowerStep A p q)^[t] w j) ∧
        ContinuousAt ((gthPowerStep A p q)^[t]) w
  | 0, w, hw => ⟨hw, continuousAt_id⟩
  | t + 1, w, hw => by
      have ih := continuousAt_iterate_gthPowerStep_pos hA hATA hp hq t hw
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        exact (gthPowerStep_pos_of_pos hA hATA hp hq ih.1).1
      · rw [Function.iterate_succ']
        exact (continuousAt_gthPowerStep_pos hA hATA hp hq ih.1).comp ih.2

private lemma hilbertDist_iterate_lt_of_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    (hirr : (Aᵀ * A).IsIrreducible) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℕ, 0 < K ∧ ∀ {u v : n → ℝ}, (∀ j, 0 < u j) → (∀ j, 0 < v j) →
      0 < (PointedCone.positive ℝ (n → ℝ)).hilbertDist u v →
      (PointedCone.positive ℝ (n → ℝ)).hilbertDist ((gthPowerStep A p p)^[K] u)
        ((gthPowerStep A p p)^[K] v) <
        (PointedCone.positive ℝ (n → ℝ)).hilbertDist u v := by
  classical
  let B : Matrix n n ℝ := Aᵀ * A
  have hB_nn (i j : n) : 0 ≤ B i j := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA r i) (hA r j)
  have hB_diag (j : n) : 0 < B j j := diag_ATA_pos hA hATA j
  have hpow_step : ∀ d k (i j : n), 0 < (B ^ k) i j → 0 < (B ^ (k + d)) i j := by
    intro d
    induction d with
    | zero => exact fun k i j h ↦ h
    | succ d ih =>
      intro k i j h
      have hkd := ih k i j h
      rw [← add_assoc, pow_succ', Matrix.mul_apply]
      have hterm : 0 < B i i * (B ^ (k + d)) i j := mul_pos (hB_diag i) hkd
      exact hterm.trans_le (Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (hB_nn i l) (Matrix.pow_apply_nonneg hB_nn (k + d) l j))
        (Finset.mem_univ i))
  have hexists := (Matrix.isIrreducible_iff_exists_pow_pos hB_nn).mp hirr
  choose k_of hk_pos hk_pow using hexists
  let K : ℕ := Finset.univ.sup' Finset.univ_nonempty fun p : n × n ↦ k_of p.1 p.2
  have hK_pos : 0 < K := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact (hk_pos j₀ j₀).trans_le
      (Finset.le_sup' (fun p : n × n ↦ k_of p.1 p.2) (Finset.mem_univ (j₀, j₀)))
  have hBK_pos (i j : n) : 0 < (B ^ K) i j := by
    have hle : k_of i j ≤ K :=
      Finset.le_sup' (fun p : n × n ↦ k_of p.1 p.2) (Finset.mem_univ (i, j))
    have heq : k_of i j + (K - k_of i j) = K := Nat.add_sub_of_le hle
    exact heq ▸ hpow_step (K - k_of i j) (k_of i j) i j (hk_pow i j)
  refine ⟨K, hK_pos, ?_⟩
  let F : (n → ℝ) → (n → ℝ) := fun z j ↦ (Aᵀ *ᵥ (fun i ↦ (A *ᵥ z) i ^ (p - 1))) j ^ (1 / (p - 1))
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hF_nn (z : n → ℝ) (hz : ∀ j, 0 ≤ z j) (j : n) : 0 ≤ F z j :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hA i j) (Real.rpow_nonneg (mulVec_pos_nonneg hA hz i) _)) _
  have hF_smul (c : ℝ) (hc : 0 ≤ c) (z : n → ℝ) (hz : ∀ j, 0 ≤ z j) :
      F (c • z) = c • F z := by
    ext j
    dsimp [F]
    have hinner : Aᵀ *ᵥ (fun i ↦ (A *ᵥ (c • z)) i ^ (p - 1)) =
        c ^ (p - 1) • Aᵀ *ᵥ (fun i ↦ (A *ᵥ z) i ^ (p - 1)) := by
      rw [Matrix.mulVec_smul]
      ext l
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc (mulVec_pos_nonneg hA hz i)]
      ring
    have hsum_nn : 0 ≤ (Aᵀ *ᵥ fun i ↦ (A *ᵥ z) i ^ (p - 1)) j := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hA i j) (Real.rpow_nonneg (mulVec_pos_nonneg hA hz i) _)
    rw [hinner, Pi.smul_apply, smul_eq_mul,
      Real.mul_rpow (Real.rpow_nonneg hc _) hsum_nn,
      ← Real.rpow_mul hc, mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hF_mono {x y : n → ℝ} (hx : ∀ j, 0 ≤ x j) (hxy : ∀ j, x j ≤ y j) (j : n) :
      F x j ≤ F y j := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hA i j) (Real.rpow_nonneg (mulVec_pos_nonneg hA hx i) _))
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (mulVec_pos_nonneg hA hx i) (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hxy k) (hA i k)) hp1.le) (hA i j)) (one_div_pos.mpr hp1).le
  have hF_strict {x y : n → ℝ} (hx : ∀ l, 0 ≤ x l) (hxy : ∀ l, x l ≤ y l)
      {j l₀ : n} (hBjl : 0 < B j l₀) (hlt : x l₀ < y l₀) : F x j < F y j := by
    have hsum_pos : 0 < ∑ i : m, A i j * A i l₀ := by
      simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using hBjl
    obtain ⟨i₀, _, hi₀⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun i _ ↦ mul_nonneg (hA i j) (hA i l₀)).mp hsum_pos
    have hAij : 0 < A i₀ j := lt_of_le_of_ne (hA i₀ j) fun h0 ↦ by simp [← h0] at hi₀
    have hAil : 0 < A i₀ l₀ := lt_of_le_of_ne (hA i₀ l₀) fun h0 ↦ by simp [← h0] at hi₀
    have hAx_lt : (A *ᵥ x) i₀ < (A *ᵥ y) i₀ := by
      refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hxy k) (hA i₀ k))
        ⟨l₀, Finset.mem_univ l₀, mul_lt_mul_of_pos_left hlt hAil⟩
    have hV_lt : (Aᵀ *ᵥ (fun i ↦ (A *ᵥ x) i ^ (p - 1))) j <
        (Aᵀ *ᵥ (fun i ↦ (A *ᵥ y) i ^ (p - 1))) j := by
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mulVec_pos_nonneg hA hx i) (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hxy k) (hA i k)) hp1.le) (hA i j))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow
          (mulVec_pos_nonneg hA hx i₀) hAx_lt hp1) hAij⟩
    exact Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hA i j) (Real.rpow_nonneg (mulVec_pos_nonneg hA hx i) _))
      hV_lt (one_div_pos.mpr hp1)
  have hF_iter_pos : ∀ (t : ℕ) {z : n → ℝ}, (∀ j, 0 < z j) →
      (∀ j, 0 < F^[t] z j) ∧ ∃ c : ℝ, 0 < c ∧ (gthPowerStep A p p)^[t] z = c • F^[t] z := by
    intro t
    induction t with
    | zero => exact fun {z} hz ↦ ⟨hz, 1, one_pos, (one_smul ℝ z).symm⟩
    | succ t ih =>
      intro z hz
      obtain ⟨hFt_pos, c, hc, hT⟩ := ih hz
      have hstep := unnormStep_formula hA hATA hp hp hFt_pos
      have hp_dual : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) hp1
      obtain ⟨j₀⟩ := ‹Nonempty n›
      have hv_ne : Aᵀ *ᵥ (fun i ↦ (A *ᵥ (F^[t] z)) i ^ (p - 1)) ≠ 0 :=
        fun h0 ↦ (hstep.1 j₀).ne' (congrFun h0 j₀)
      let c' := (lpNormReal (p / (p - 1))
        (Aᵀ *ᵥ fun i ↦ (A *ᵥ (F^[t] z)) i ^ (p - 1)) ^ (1 / (p - 1)))⁻¹
      have hc' : 0 < c' := inv_pos.mpr (Real.rpow_pos_of_pos (lpNormReal_pos hp_dual hv_ne) _)
      refine ⟨fun j ↦ ?_, c', hc', ?_⟩
      · rw [Function.iterate_succ_apply']
        exact Real.rpow_pos_of_pos (hstep.1 j) _
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT,
          gthPowerStep_smul A hp hc]
        exact hstep.2
  intro u v hu hv hduv
  let C := PointedCone.positive ℝ (n → ℝ)
  have hC : (C : ConvexCone ℝ (n → ℝ)).Salient := salient_posCone n
  obtain ⟨hα, hαβ, hbounds, hdist⟩ := posCone_gauges hu hv
  let α := C.coneLowerGauge u v
  let β := C.coneUpperGauge u v
  have hβ : 0 < β := hα.trans_le hαβ
  have hα_lt_β : α < β := by
    by_contra hle
    have heq : C.coneUpperGauge u v = C.coneLowerGauge u v := le_antisymm (not_lt.mp hle) hαβ
    rw [hdist, heq, div_self hα.ne', Real.log_one] at hduv
    exact lt_irrefl 0 hduv
  have hex_hi : ∃ j_hi : n, u j_hi < β * v j_hi := by
    by_contra hnot
    push Not at hnot
    have heq : u = β • v := funext fun j ↦ le_antisymm (hbounds j).2 (hnot j)
    rw [heq, PointedCone.hilbertDist_smul_left C hβ, PointedCone.hilbertDist_self] at hduv
    exact lt_irrefl 0 hduv
  have hex_lo : ∃ j_lo : n, α * v j_lo < u j_lo := by
    by_contra hnot
    push Not at hnot
    have heq : u = α • v := funext fun j ↦ le_antisymm (hnot j) (hbounds j).1
    rw [heq, PointedCone.hilbertDist_smul_left C hα, PointedCone.hilbertDist_self] at hduv
    exact lt_irrefl 0 hduv
  obtain ⟨j_hi, hj_hi⟩ := hex_hi
  obtain ⟨j_lo, hj_lo⟩ := hex_lo
  have hprop_hi : ∀ t : ℕ, (∀ j, F^[t] u j ≤ β * F^[t] v j) ∧
      (∀ j, 0 < (B ^ t) j j_hi → F^[t] u j < β * F^[t] v j) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun j ↦ (hbounds j).2, fun j hj ↦ ?_⟩
      simp only [pow_zero, Matrix.one_apply] at hj
      split_ifs at hj with heq
      · exact heq ▸ hj_hi
      · exact (lt_irrefl 0 hj).elim
    | succ t ih =>
      have hFu_nn (j : n) : 0 ≤ F^[t] u j := ((hF_iter_pos t hu).1 j).le
      have hFv_nn (j : n) : 0 ≤ F^[t] v j := ((hF_iter_pos t hv).1 j).le
      have hsm_v : F (β • F^[t] v) = β • F (F^[t] v) := hF_smul β hβ.le (F^[t] v) hFv_nn
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← smul_eq_mul,
          ← Pi.smul_apply, ← hsm_v]
        exact hF_mono hFu_nn (fun k ↦ ih.1 k) j
      · rw [pow_succ', Matrix.mul_apply] at hj
        obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
          mul_nonneg (hB_nn j k) (Matrix.pow_apply_nonneg hB_nn t k j_hi)).mp hj
        have hBjk : 0 < B j k := lt_of_le_of_ne (hB_nn j k) fun h0 ↦ by simp [← h0] at hk
        have hBt : 0 < (B ^ t) k j_hi := lt_of_le_of_ne (Matrix.pow_apply_nonneg hB_nn t k j_hi)
          fun h0 ↦ by simp [← h0] at hk
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← smul_eq_mul,
          ← Pi.smul_apply, ← hsm_v]
        exact hF_strict hFu_nn (fun l ↦ ih.1 l) hBjk (ih.2 k hBt)
  have hprop_lo : ∀ t : ℕ, (∀ j, α * F^[t] v j ≤ F^[t] u j) ∧
      (∀ j, 0 < (B ^ t) j j_lo → α * F^[t] v j < F^[t] u j) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun j ↦ (hbounds j).1, fun j hj ↦ ?_⟩
      simp only [pow_zero, Matrix.one_apply] at hj
      split_ifs at hj with heq
      · exact heq ▸ hj_lo
      · exact (lt_irrefl 0 hj).elim
    | succ t ih =>
      have hFu_nn (j : n) : 0 ≤ F^[t] u j := ((hF_iter_pos t hu).1 j).le
      have hFv_nn (j : n) : 0 ≤ F^[t] v j := ((hF_iter_pos t hv).1 j).le
      have hsm_v : F (α • F^[t] v) = α • F (F^[t] v) := hF_smul α hα.le (F^[t] v) hFv_nn
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← smul_eq_mul,
          ← Pi.smul_apply, ← hsm_v]
        exact hF_mono (fun l ↦ mul_nonneg hα.le (hFv_nn l)) (fun k ↦ ih.1 k) j
      · rw [pow_succ', Matrix.mul_apply] at hj
        obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
          mul_nonneg (hB_nn j k) (Matrix.pow_apply_nonneg hB_nn t k j_lo)).mp hj
        have hBjk : 0 < B j k := lt_of_le_of_ne (hB_nn j k) fun h0 ↦ by simp [← h0] at hk
        have hBt : 0 < (B ^ t) k j_lo := lt_of_le_of_ne (Matrix.pow_apply_nonneg hB_nn t k j_lo)
          fun h0 ↦ by simp [← h0] at hk
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← smul_eq_mul,
          ← Pi.smul_apply, ← hsm_v]
        exact hF_strict (fun l ↦ mul_nonneg hα.le (hFv_nn l)) (fun l ↦ ih.1 l) hBjk (ih.2 k hBt)
  obtain ⟨hFu_pos, cu, hcu, hTu⟩ := hF_iter_pos K hu
  obtain ⟨hFv_pos, cv, hcv, hTv⟩ := hF_iter_pos K hv
  let α' : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ F^[K] u j / F^[K] v j
  let β' : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ F^[K] u j / F^[K] v j
  have hα_lt_α' : α < α' := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    (lt_div_iff₀ (hFv_pos j)).mpr ((hprop_lo K).2 j (hBK_pos j j_lo))
  have hβ'_lt_β : β' < β := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
    (div_lt_iff₀ (hFv_pos j)).mpr ((hprop_hi K).2 j (hBK_pos j j_hi))
  have hα'_pos : 0 < α' := hα.trans hα_lt_α'
  have hlo' : F^[K] u - α' • F^[K] v ∈ C := fun j ↦ sub_nonneg.mpr <|
    (le_div_iff₀ (hFv_pos j)).mp
      (Finset.inf'_le (fun k ↦ F^[K] u k / F^[K] v k) (Finset.mem_univ j))
  have hhi' : β' • F^[K] v - F^[K] u ∈ C := fun j ↦ sub_nonneg.mpr <|
    (div_le_iff₀ (hFv_pos j)).mp
      (Finset.le_sup' (fun k ↦ F^[K] u k / F^[K] v k) (Finset.mem_univ j))
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hFv_ne : F^[K] v ≠ 0 := fun h0 ↦ (hFv_pos j₀).ne' (congrFun h0 j₀)
  have hFK_dist := (PointedCone.coneLowerGauge_le_coneUpperGauge_of_brackets hC
    (fun j ↦ (hFv_pos j).le) hFv_ne hα'_pos hlo' hhi').2.2.2
  rw [hTu, hTv, PointedCone.hilbertDist_smul C hcu hcv]
  have hα'_le_β' : α' ≤ β' :=
    (Finset.inf'_le (fun k ↦ F^[K] u k / F^[K] v k) (Finset.mem_univ j₀)).trans
      (Finset.le_sup' (fun k ↦ F^[K] u k / F^[K] v k) (Finset.mem_univ j₀))
  have hβ'_pos : 0 < β' := hα'_pos.trans_le hα'_le_β'
  refine hFK_dist.trans_lt ?_
  rw [hdist]
  refine Real.log_lt_log (div_pos hβ'_pos hα'_pos) ?_
  calc β' / α' < β' / α := div_lt_div_of_pos_left hβ'_pos hα hα_lt_α'
    _ < β / α := div_lt_div_of_pos_right hβ'_lt_β hα

private lemma exists_max_unitSphere_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hq : 1 < q) (hpq : q ≤ p) (hirr : q < p ∨ (Aᵀ * A).IsIrreducible) :
    ∃ xPlus : n → ℝ, (∀ j, 0 < xPlus j) ∧ lpNormReal p xPlus = 1 ∧
      IsMaxOn (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
        {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ lpNormReal p y = 1} xPlus := by
  have hp : 1 < p := hq.trans_le hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let S : Set (n → ℝ) := {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ lpNormReal p y = 1}
  have hS_eq : S = (⋂ j : n, {y : n → ℝ | (0 : ℝ) ≤ y j}) ∩ lpNormReal p ⁻¹' {(1 : ℝ)} := by
    ext y; simp [S]
  have hS_closed : IsClosed S :=
    hS_eq ▸ (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_singleton.preimage (continuous_lpNormReal hp0))
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (0 : n → ℝ) 1) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj : |y j| ^ p ≤ 1 := by
      calc |y j| ^ p ≤ ∑ k : n, |y k| ^ p :=
            Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
        _ = lpNormReal p y ^ p := (lpNormReal_rpow_eq_sum hp0 y).symm
        _ = 1 := by rw [hy.2, Real.one_rpow]
    have hpow1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hj (one_div_pos.mpr hp0).le
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.one_rpow] at hpow1
    simpa [Real.norm_eq_abs] using hpow1
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hones_ne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact fun h0 ↦ one_ne_zero (congrFun h0 j₀)
  have hones_norm : 0 < lpNormReal p (fun _ : n ↦ (1 : ℝ)) := lpNormReal_pos hp0 hones_ne
  let u₀ : n → ℝ := (lpNormReal p (fun _ : n ↦ (1 : ℝ)))⁻¹ • fun _ : n ↦ (1 : ℝ)
  have hu₀_pos (j : n) : 0 < u₀ j := mul_pos (inv_pos.mpr hones_norm) one_pos
  have hu₀_mem : u₀ ∈ S := ⟨fun j ↦ (hu₀_pos j).le, by
    rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hones_norm), inv_mul_cancel₀ hones_norm.ne']⟩
  let f : (n → ℝ) → ℝ := fun y ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y
  have hf_cont : ContinuousOn f S := by
    refine ContinuousOn.div ?_ (continuous_lpNormReal hp0).continuousOn fun y hy ↦ by
      rw [hy.2]; exact one_ne_zero
    refine (continuous_lpNormReal hq0).continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    exact (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)).continuousOn
  obtain ⟨xPlus, hx_mem, hx_max⟩ := hS_comp.exists_isMaxOn ⟨u₀, hu₀_mem⟩ hf_cont
  have hM_pos : 0 < f xPlus := by
    have hu₀_val : 0 < f u₀ :=
      div_pos (lpNormReal_pos hq0 (mulVec_ne_zero_of_pos hA hATA hu₀_pos))
        (by rw [hu₀_mem.2]; exact one_pos)
    exact hu₀_val.trans_le (hx_max hu₀_mem)
  have hM_eq : f xPlus ^ q = ∑ i : m, (A *ᵥ xPlus) i ^ q := by
    have hfx : f xPlus = lpNormReal q (A *ᵥ xPlus) := by dsimp [f]; rw [hx_mem.2, div_one]
    rw [hfx, lpNormReal_rpow_eq_sum hq0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (mulVec_pos_nonneg hA hx_mem.1 i)]
  have hx_pos : ∀ j, 0 < xPlus j := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₁, hj₁⟩ := hnot
    have hj₁_eq : xPlus j₁ = 0 := le_antisymm hj₁ (hx_mem.1 j₁)
    have htest (j₀ : n) (hj₀ : xPlus j₀ = 0) (t : ℝ) (ht : 0 < t) :
        ∑ i : m, ((A *ᵥ xPlus) i + A i j₀ * t) ^ q ≤ f xPlus ^ q * (1 + t ^ p) ^ (q / p) := by
      classical
      let e : n → ℝ := fun k ↦ if k = j₀ then t else 0
      have hxt_nn (k : n) : 0 ≤ (xPlus + e) k := by
        dsimp [e]; split_ifs with hk
        · rw [hk, hj₀, zero_add]; exact ht.le
        · rw [add_zero]; exact hx_mem.1 k
      have hnormp : lpNormReal p (xPlus + e) ^ p = 1 + t ^ p := by
        rw [lpNormReal_rpow_eq_sum hp0]
        have hterm (k : n) : |(xPlus + e) k| ^ p =
            xPlus k ^ p + (if k = j₀ then t ^ p else 0) := by
          rw [abs_of_nonneg (hxt_nn k)]
          dsimp [e]; split_ifs with hk
          · rw [hk, hj₀, zero_add, Real.zero_rpow hp0.ne', zero_add]
          · rw [add_zero, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hx1 : ∑ k : n, xPlus k ^ p = 1 := by
          have := lpNormReal_rpow_eq_sum hp0 xPlus
          rw [hx_mem.2, Real.one_rpow] at this
          simpa only [abs_of_nonneg (hx_mem.1 _)] using this.symm
        rw [hx1]
      have hnorm_pos : 0 < lpNormReal p (xPlus + e) := by
        refine lpNormReal_pos hp0 fun h0 ↦ ht.ne' ?_
        simpa [e, hj₀] using congrFun h0 j₀
      let y := (lpNormReal p (xPlus + e))⁻¹ • (xPlus + e)
      have hy_mem : y ∈ S := ⟨fun k ↦ mul_nonneg (inv_pos.mpr hnorm_pos).le (hxt_nn k), by
        rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hfy : f (xPlus + e) ≤ f xPlus := by
        have hhom : f y = f (xPlus + e) := by
          dsimp [f]
          rw [Matrix.mulVec_smul, lpNormReal_smul hq0, lpNormReal_smul hp0,
            abs_of_pos (inv_pos.mpr hnorm_pos), mul_div_mul_left _ _ (inv_pos.mpr hnorm_pos).ne']
        exact hhom ▸ hx_max hy_mem
      have hmul : lpNormReal q (A *ᵥ (xPlus + e)) ≤ f xPlus * lpNormReal p (xPlus + e) :=
        (div_le_iff₀ hnorm_pos).mp hfy
      have hpow := Real.rpow_le_rpow (lpNormReal_nonneg _ _) hmul hq0.le
      have hnormq : lpNormReal p (xPlus + e) ^ q = (1 + t ^ p) ^ (q / p) := by
        rw [← hnormp, ← Real.rpow_mul (lpNormReal_nonneg _ _), mul_div_cancel₀ _ hp0.ne']
      rw [Real.mul_rpow hM_pos.le (lpNormReal_nonneg _ _), hnormq,
        lpNormReal_rpow_eq_sum hq0] at hpow
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hpow
      have heq : (A *ᵥ (xPlus + e)) i = (A *ᵥ xPlus) i + A i j₀ * t := by
        simp [e, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      rw [abs_of_nonneg (mulVec_pos_nonneg hA hxt_nn i), heq]
    by_cases hqp : q < p
    · classical
      obtain ⟨i₀, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j₁
      let c : ℝ := A i₀ j₁
      have hc : 0 < c := hAi
      have hrpow_super (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
          a ^ q + b ^ q ≤ (a + b) ^ q := by
        rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
        · have ha0 : a = 0 := le_antisymm (by linarith) ha
          have hb0 : b = 0 := le_antisymm (by linarith) hb
          simp [ha0, hb0, Real.zero_rpow hq0.ne']
        · have h1 : (a / (a + b)) ^ q ≤ a / (a + b) :=
            Real.rpow_le_self_of_le_one (div_nonneg ha hab_pos.le)
              ((div_le_one hab_pos).mpr (le_add_of_nonneg_right hb)) hq.le
          have h2 : (b / (a + b)) ^ q ≤ b / (a + b) :=
            Real.rpow_le_self_of_le_one (div_nonneg hb hab_pos.le)
              ((div_le_one hab_pos).mpr (le_add_of_nonneg_left ha)) hq.le
          have hr : (a / (a + b)) ^ q + (b / (a + b)) ^ q ≤ 1 := by
            linarith [(add_div a b (a + b)).symm ▸ div_self hab_pos.ne']
          rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
            div_le_one (Real.rpow_pos_of_pos hab_pos q)] at hr
          exact hr
      have hbound (t : ℝ) (ht0 : 0 < t) : c ^ q * t ^ q ≤ f xPlus ^ q * t ^ p := by
        have ht_big := htest j₁ hj₁_eq t ht0
        have h1tp : (1 + t ^ p) ^ (q / p) ≤ 1 + t ^ p := by
          have h1le : (1 : ℝ) ≤ 1 + t ^ p := le_add_of_nonneg_right (Real.rpow_nonneg ht0.le p)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le h1le ((div_le_one hp0).mpr hpq)
        have hrhs : f xPlus ^ q * (1 + t ^ p) ^ (q / p) ≤ f xPlus ^ q + f xPlus ^ q * t ^ p := by
          linarith [mul_le_mul_of_nonneg_left h1tp (Real.rpow_nonneg hM_pos.le q)]
        have hrow (i : m) : (A *ᵥ xPlus) i ^ q ≤ ((A *ᵥ xPlus) i + A i j₁ * t) ^ q :=
          Real.rpow_le_rpow (mulVec_pos_nonneg hA hx_mem.1 i)
            (le_add_of_nonneg_right (mul_nonneg (hA i j₁) ht0.le)) hq0.le
        have hrow_i₀ : (A *ᵥ xPlus) i₀ ^ q + c ^ q * t ^ q ≤
            ((A *ᵥ xPlus) i₀ + c * t) ^ q := by
          rw [← Real.mul_rpow hc.le ht0.le]
          exact hrpow_super _ _ (mulVec_pos_nonneg hA hx_mem.1 i₀) (mul_pos hc ht0).le
        have hsum_erase : (∑ i ∈ Finset.univ.erase i₀, (A *ᵥ xPlus) i ^ q) +
            ((A *ᵥ xPlus) i₀ ^ q + c ^ q * t ^ q) ≤
            ∑ i : m, ((A *ᵥ xPlus) i + A i j₁ * t) ^ q := by
          rw [← Finset.add_sum_erase _ (fun i ↦ ((A *ᵥ xPlus) i + A i j₁ * t) ^ q)
            (Finset.mem_univ i₀)]
          exact add_le_add (Finset.sum_le_sum fun i _ ↦ hrow i) hrow_i₀ |>.trans_eq (add_comm _ _)
        have hsum_lhs : (∑ i ∈ Finset.univ.erase i₀, (A *ᵥ xPlus) i ^ q) +
            (A *ᵥ xPlus) i₀ ^ q = f xPlus ^ q := by
          rw [add_comm, Finset.add_sum_erase _ (fun i ↦ (A *ᵥ xPlus) i ^ q)
            (Finset.mem_univ i₀), hM_eq]
        linarith
      let r : ℝ := c ^ q / (2 * f xPlus ^ q)
      have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos hc q)
        (mul_pos two_pos (Real.rpow_pos_of_pos hM_pos q))
      let t : ℝ := r ^ (1 / (p - q))
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
      have hbd := hbound t ht_pos
      have hdiv_rpow : t ^ p / t ^ q = r := by
        rw [← Real.rpow_sub ht_pos]
        dsimp [t]
        rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel (sub_pos.mpr hqp).ne', Real.rpow_one]
      have hcontra : c ^ q ≤ f xPlus ^ q * r := by
        rw [← hdiv_rpow, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos ht_pos q)]
        linarith
      have hhalf : f xPlus ^ q * r = c ^ q / 2 := by
        dsimp [r]; field_simp [(Real.rpow_pos_of_pos hM_pos q).ne']
      linarith [Real.rpow_pos_of_pos hc q]
    · have hqp_eq : q = p := le_antisymm hpq (not_lt.mp hqp)
      subst hqp_eq
      have hirrB : (Aᵀ * A).IsIrreducible := hirr.resolve_left (lt_irrefl q)
      classical
      let B : Matrix n n ℝ := Aᵀ * A
      have hB_nn (i j : n) : 0 ≤ B i j := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA r i) (hA r j)
      have hx_ne : xPlus ≠ 0 := fun h0 ↦ by
        have h1 := hx_mem.2
        rw [h0, (lpNormReal_eq_zero_iff hp0).mpr rfl] at h1
        exact zero_ne_one h1
      have hex_pos : ∃ j₂ : n, 0 < xPlus j₂ := by
        by_contra hnot; push Not at hnot
        exact hx_ne (funext fun j ↦ le_antisymm (hnot j) (hx_mem.1 j))
      obtain ⟨j₂, hj₂⟩ := hex_pos
      obtain ⟨k, hk_pos, hk_pow⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hB_nn).mp hirrB j₁ j₂
      have hedge : ∀ (k : ℕ) (u v : n), 0 < k → xPlus u = 0 → 0 < xPlus v → 0 < (B ^ k) u v →
          ∃ a b : n, xPlus a = 0 ∧ 0 < xPlus b ∧ 0 < B a b := by
        intro k
        induction k with
        | zero => exact fun u v hk _ _ _ ↦ (lt_irrefl 0 hk).elim
        | succ k ih =>
          intro u v _ hu0 hvpos hBuv
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
          · exact ⟨u, v, hu0, hvpos, by simpa using hBuv⟩
          · rw [pow_succ', Matrix.mul_apply] at hBuv
            obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun w _ ↦
              mul_nonneg (hB_nn u w) (Matrix.pow_apply_nonneg hB_nn k w v)).mp hBuv
            have hBuw : 0 < B u w := lt_of_le_of_ne (hB_nn u w) fun h0 ↦ by simp [← h0] at hw
            have hBkwv : 0 < (B ^ k) w v := lt_of_le_of_ne
              (Matrix.pow_apply_nonneg hB_nn k w v) fun h0 ↦ by simp [← h0] at hw
            rcases lt_or_ge 0 (xPlus w) with hw_pos | hw_le
            · exact ⟨u, w, hu0, hw_pos, hBuw⟩
            · exact ih w v hk0 (le_antisymm hw_le (hx_mem.1 w)) hvpos hBkwv
      obtain ⟨a, b, ha0, hbpos, hBab⟩ := hedge k j₁ j₂ hk_pos hj₁_eq hj₂ hk_pow
      have hsum_ab : 0 < ∑ i : m, A i a * A i b := by
        simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using hBab
      obtain ⟨i₀, _, hi₀⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun i _ ↦ mul_nonneg (hA i a) (hA i b)).mp hsum_ab
      have hAia : 0 < A i₀ a := lt_of_le_of_ne (hA i₀ a) fun h0 ↦ by simp [← h0] at hi₀
      have hAib : 0 < A i₀ b := lt_of_le_of_ne (hA i₀ b) fun h0 ↦ by simp [← h0] at hi₀
      let a₀ : ℝ := (A *ᵥ xPlus) i₀
      have ha₀ : 0 < a₀ := (mul_pos hAib hbpos).trans_le
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA i₀ k) (hx_mem.1 k)) (Finset.mem_univ b))
      let c : ℝ := A i₀ a
      have hc : 0 < c := hAia
      have htangent (t : ℝ) (ht : 0 < t) :
          q * a₀ ^ (q - 1) * (c * t) ≤ (a₀ + c * t) ^ q - a₀ ^ q := by
        have hmvt : ∃ ξ ∈ Ioo a₀ (a₀ + c * t),
            q * ξ ^ (q - 1) = ((a₀ + c * t) ^ q - a₀ ^ q) / ((a₀ + c * t) - a₀) :=
          exists_hasDerivAt_eq_slope (fun s ↦ s ^ q) (fun s ↦ q * s ^ (q - 1))
            (by linarith [mul_pos hc ht]) (continuousOn_id.rpow_const fun s hs ↦
              Or.inl (ha₀.trans_le hs.1).ne')
            fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (ha₀.trans hs.1).ne')
        obtain ⟨ξ, hξ, hslope⟩ := hmvt
        have hξ_ge : q * a₀ ^ (q - 1) ≤ q * ξ ^ (q - 1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha₀.le hξ.1.le (sub_pos.mpr hq).le) hq0.le
        rw [show a₀ + c * t - a₀ = c * t by ring] at hslope
        rw [hslope, le_div_iff₀ (mul_pos hc ht)] at hξ_ge
        exact hξ_ge
      have hbound2 (t : ℝ) (ht : 0 < t) : q * a₀ ^ (q - 1) * c ≤ f xPlus ^ q * t ^ (q - 1) := by
        have ht_big := htest a ha0 t ht
        rw [div_self hq0.ne', Real.rpow_one] at ht_big
        have hrow (i : m) : (A *ᵥ xPlus) i ^ q ≤ ((A *ᵥ xPlus) i + A i a * t) ^ q :=
          Real.rpow_le_rpow (mulVec_pos_nonneg hA hx_mem.1 i)
            (le_add_of_nonneg_right (mul_nonneg (hA i a) ht.le)) hq0.le
        have hdiff : a₀ ^ q + q * a₀ ^ (q - 1) * (c * t) ≤ (a₀ + c * t) ^ q := by
          linarith [htangent t ht]
        have hsum_erase : (∑ i ∈ Finset.univ.erase i₀, (A *ᵥ xPlus) i ^ q) +
            (a₀ ^ q + q * a₀ ^ (q - 1) * (c * t)) ≤
            ∑ i : m, ((A *ᵥ xPlus) i + A i a * t) ^ q := by
          rw [← Finset.add_sum_erase _ (fun i ↦ ((A *ᵥ xPlus) i + A i a * t) ^ q)
            (Finset.mem_univ i₀)]
          exact (add_le_add (Finset.sum_le_sum fun i _ ↦ hrow i) hdiff).trans_eq (add_comm _ _)
        have hsum_lhs :
            (∑ i ∈ Finset.univ.erase i₀, (A *ᵥ xPlus) i ^ q) + a₀ ^ q = f xPlus ^ q := by
          dsimp [a₀]
          rw [add_comm, Finset.add_sum_erase _ (fun i ↦ (A *ᵥ xPlus) i ^ q)
            (Finset.mem_univ i₀), hM_eq]
        have hlt : q * a₀ ^ (q - 1) * (c * t) ≤ f xPlus ^ q * t ^ q := by linarith
        have hpow_sub : t ^ q / t = t ^ (q - 1) := by
          conv_lhs => arg 2; rw [← Real.rpow_one t]
          rw [← Real.rpow_sub ht]
        rw [← hpow_sub, mul_div_assoc', le_div_iff₀ ht]
        linarith
      let d : ℝ := q * a₀ ^ (q - 1) * c
      have hd_pos : 0 < d := mul_pos (mul_pos hq0 (Real.rpow_pos_of_pos ha₀ _)) hc
      let t : ℝ := (d / (2 * f xPlus ^ q)) ^ (1 / (q - 1))
      have ht_pos : 0 < t := Real.rpow_pos_of_pos
        (div_pos hd_pos (mul_pos two_pos (Real.rpow_pos_of_pos hM_pos q))) _
      have hcontra := hbound2 t ht_pos
      have hval : f xPlus ^ q * t ^ (q - 1) = d / 2 := by
        dsimp [t]
        rw [← Real.rpow_mul (div_pos hd_pos (mul_pos two_pos (Real.rpow_pos_of_pos hM_pos q))).le,
          one_div_mul_cancel (sub_pos.mpr hq).ne', Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hM_pos q).ne']
      linarith
  exact ⟨xPlus, hx_pos, hx_mem.2, hx_max⟩

/-- **Gautier–Tudisco–Hein (2019, Theorem 3.3)**: For a nonnegative matrix `A` whose Gram matrix
`Aᵀ * A` has at least one positive entry per row, exponents `1 < q ≤ p`, and either `q < p` or
`Aᵀ * A` irreducible, the mixed quotient `f_A(y) = lpNormReal q (A *ᵥ y) / lpNormReal p y` has a
unique normalized entrywise positive critical point `xPlus` (`lpNormReal p xPlus = 1`), every
positive critical point normalizes to `xPlus`, and the nonlinear power iteration
`y_{k+1} = gthPowerStep A p q y_k` initialized at `y_0 = (lpNormReal p x₀)⁻¹ • x₀` converges to
`xPlus` for every entrywise positive starting vector `x₀`. -/
theorem gth_nonneg_mixedNorm_power_iteration [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hq : 1 < q) (hpq : q ≤ p) (hirr : q < p ∨ (Aᵀ * A).IsIrreducible) :
    ∃! xPlus : n → ℝ, (∀ j, 0 < xPlus j) ∧ lpNormReal p xPlus = 1 ∧
      HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
        (0 : (n → ℝ) →L[ℝ] ℝ) xPlus ∧
      (∀ x : n → ℝ, (∀ j, 0 < x j) →
        HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
          (0 : (n → ℝ) →L[ℝ] ℝ) x →
        (lpNormReal p x)⁻¹ • x = xPlus) ∧
      ∀ x₀ : n → ℝ, (∀ j, 0 < x₀ j) →
        Tendsto (fun k ↦ (gthPowerStep A p q)^[k] ((lpNormReal p x₀)⁻¹ • x₀)) atTop (𝓝 xPlus) := by
  have hp : 1 < p := hq.trans_le hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨xPlus, hx_pos, hx_norm, hx_max⟩ := exists_max_unitSphere_pos hA hATA hq hpq hirr
  let f : (n → ℝ) → ℝ := fun y ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y
  have hx_crit : HasFDerivAt f (0 : (n → ℝ) →L[ℝ] ℝ) xPlus := by
    have hq0_pos : 0 < q := zero_lt_one.trans hq
    have hopen : IsOpen {y : n → ℝ | ∀ j, 0 < y j} := by
      have hset : {y : n → ℝ | ∀ j, 0 < y j} = ⋂ j : n, {y | 0 < y j} := by ext; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
    have hlocal : IsLocalMax f xPlus := by
      rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
      refine ⟨{y : n → ℝ | ∀ j, 0 < y j}, hopen.mem_nhds hx_pos, fun y hy ↦ ?_⟩
      obtain ⟨j₀⟩ := ‹Nonempty n›
      have hy_ne : y ≠ 0 := fun h0 ↦ (hy j₀).ne' (congrFun h0 j₀)
      have hy_norm : 0 < lpNormReal p y := lpNormReal_pos hp0 hy_ne
      let y' : n → ℝ := (lpNormReal p y)⁻¹ • y
      have hy'_mem : y' ∈ {z : n → ℝ | (∀ j, 0 ≤ z j) ∧ lpNormReal p z = 1} :=
        ⟨fun j ↦ mul_nonneg (inv_pos.mpr hy_norm).le (hy j).le, by
          rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hy_norm), inv_mul_cancel₀ hy_norm.ne']⟩
      have hhom : f y' = f y := by
        dsimp [f]
        rw [Matrix.mulVec_smul, lpNormReal_smul hq0_pos, lpNormReal_smul hp0,
          abs_of_pos (inv_pos.mpr hy_norm), mul_div_mul_left _ _ (inv_pos.mpr hy_norm).ne']
      exact hhom ▸ hx_max hy'_mem
    have hderiv := hasFDerivAt_mixedNormRatio hA hATA hp hq hx_pos
    have hzero : _ = (0 : (n → ℝ) →L[ℝ] ℝ) := hlocal.hasFDerivAt_eq_zero hderiv
    exact hderiv.congr_fderiv hzero
  have hx_fix : gthPowerStep A p q xPlus = xPlus := by
    have h := (hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep hA hATA hp hq hx_pos).mp hx_crit
    rwa [hx_norm, inv_one, one_smul] at h
  let C := PointedCone.positive ℝ (n → ℝ)
  have hC : (C : ConvexCone ℝ (n → ℝ)).Salient := salient_posCone n
  have huniq : ∀ x : n → ℝ, (∀ j, 0 < x j) → HasFDerivAt f (0 : (n → ℝ) →L[ℝ] ℝ) x →
      (lpNormReal p x)⁻¹ • x = xPlus := by
    intro x hx hcrit
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hx_ne : x ≠ 0 := fun h0 ↦ (hx j₀).ne' (congrFun h0 j₀)
    have hxp_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx_ne
    let x' : n → ℝ := (lpNormReal p x)⁻¹ • x
    have hx'_pos (j : n) : 0 < x' j := mul_pos (inv_pos.mpr hxp_pos) (hx j)
    have hx'_norm : lpNormReal p x' = 1 := by
      rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hxp_pos), inv_mul_cancel₀ hxp_pos.ne']
    have hx'_fix : gthPowerStep A p q x' = x' := by
      have h := (hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep hA hATA hp hq hx).mp hcrit
      rw [gthPowerStep_smul A hq (inv_pos.mpr hxp_pos), h]
    by_cases hqp : q < p
    · let θ : ℝ := (q - 1) / (p - 1)
      have hθ_lt : θ < 1 := (div_lt_one (sub_pos.mpr hp)).mpr (by linarith)
      have hcontr := hilbertDist_gthPowerStep_le hA hATA hp hq hx'_pos hx_pos
      rw [hx'_fix, hx_fix] at hcontr
      have hd_nn : 0 ≤ C.hilbertDist x' xPlus :=
        PointedCone.hilbertDist_nonneg hC (samePart_posCone hx'_pos hx_pos)
      have hd0 : C.hilbertDist x' xPlus = 0 := by nlinarith
      exact eq_of_hilbertDist_eq_zero hp0 hx'_pos hx_pos hx'_norm hx_norm hd0
    · have hqp_eq : q = p := le_antisymm hpq (not_lt.mp hqp)
      subst hqp_eq
      have hirrB : (Aᵀ * A).IsIrreducible := hirr.resolve_left (lt_irrefl q)
      obtain ⟨K, _, hK_lt⟩ := hilbertDist_iterate_lt_of_pos hA hATA hirrB hq
      by_contra hne
      have hd_ne : C.hilbertDist x' xPlus ≠ 0 := fun hd0 ↦
        hne (eq_of_hilbertDist_eq_zero hp0 hx'_pos hx_pos hx'_norm hx_norm hd0)
      have hd_pos : 0 < C.hilbertDist x' xPlus := lt_of_le_of_ne
        (PointedCone.hilbertDist_nonneg hC (samePart_posCone hx'_pos hx_pos)) hd_ne.symm
      have hlt := hK_lt hx'_pos hx_pos hd_pos
      rw [Function.iterate_fixed hx'_fix, Function.iterate_fixed hx_fix] at hlt
      exact lt_irrefl _ hlt
  have hconv : ∀ x₀ : n → ℝ, (∀ j, 0 < x₀ j) →
      Tendsto (fun k ↦ (gthPowerStep A p q)^[k] ((lpNormReal p x₀)⁻¹ • x₀))
        atTop (𝓝 xPlus) := by
    intro x₀ hx₀
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ (hx₀ j₀).ne' (congrFun h0 j₀)
    have hx₀_norm : 0 < lpNormReal p x₀ := lpNormReal_pos hp0 hx₀_ne
    let y₀ : n → ℝ := (lpNormReal p x₀)⁻¹ • x₀
    let y : ℕ → n → ℝ := fun k ↦ (gthPowerStep A p q)^[k] y₀
    have hy₀_pos (j : n) : 0 < y₀ j := mul_pos (inv_pos.mpr hx₀_norm) (hx₀ j)
    have hy₀_norm : lpNormReal p y₀ = 1 := by
      rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hx₀_norm), inv_mul_cancel₀ hx₀_norm.ne']
    have hy_succ (k : ℕ) : y (k + 1) = gthPowerStep A p q (y k) :=
      Function.iterate_succ_apply' (gthPowerStep A p q) k y₀
    have hy_prop (k : ℕ) : (∀ j, 0 < y k j) ∧ lpNormReal p (y k) = 1 := by
      induction k with
      | zero => exact ⟨hy₀_pos, hy₀_norm⟩
      | succ k ih =>
        rw [hy_succ k]
        exact gthPowerStep_pos_of_pos hA hATA hp hq ih.1
    by_cases hqp : q < p
    · let θ : ℝ := (q - 1) / (p - 1)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_pos.mpr hq).le (sub_pos.mpr hp).le
      have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hp)).mpr (by linarith)
      have hdist_le (k : ℕ) : C.hilbertDist (y k) xPlus ≤ θ ^ k * C.hilbertDist y₀ xPlus := by
        induction k with
        | zero => simp [y]
        | succ k ih =>
          have hstep := hilbertDist_gthPowerStep_le hA hATA hp hq (hy_prop k).1 hx_pos
          rw [← hy_succ k, hx_fix] at hstep
          calc C.hilbertDist (y (k + 1)) xPlus
              ≤ θ * C.hilbertDist (y k) xPlus := hstep
            _ ≤ θ * (θ ^ k * C.hilbertDist y₀ xPlus) := mul_le_mul_of_nonneg_left ih hθ0
            _ = θ ^ (k + 1) * C.hilbertDist y₀ xPlus := by rw [pow_succ']; ring
      have hzero : Tendsto (fun k ↦ θ ^ k * C.hilbertDist y₀ xPlus) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const
          (C.hilbertDist y₀ xPlus)
      have htend_d : Tendsto (fun k ↦ C.hilbertDist (y k) xPlus) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ PointedCone.hilbertDist_nonneg hC
          (samePart_posCone (hy_prop k).1 hx_pos)) hdist_le hzero
      exact tendsto_of_hilbertDist_tendsto_zero hp0 (fun k ↦ (hy_prop k).1)
        (fun k ↦ (hy_prop k).2) hx_pos hx_norm htend_d
    · have hqp_eq : q = p := le_antisymm hpq (not_lt.mp hqp)
      subst hqp_eq
      have hirrB : (Aᵀ * A).IsIrreducible := hirr.resolve_left (lt_irrefl q)
      obtain ⟨K, hK_pos, hK_lt⟩ := hilbertDist_iterate_lt_of_pos hA hATA hirrB hq
      let d : ℕ → ℝ := fun k ↦ C.hilbertDist (y k) xPlus
      have hd_nn (k : ℕ) : 0 ≤ d k :=
        PointedCone.hilbertDist_nonneg hC (samePart_posCone (hy_prop k).1 hx_pos)
      have hd_anti : Antitone d := antitone_nat_of_succ_le fun k ↦ by
        have hstep := hilbertDist_gthPowerStep_le hA hATA hp hq (hy_prop k).1 hx_pos
        rw [← hy_succ k, hx_fix, div_self (sub_pos.mpr hq).ne', one_mul] at hstep
        exact hstep
      let L : ℝ := ⨅ k : ℕ, d k
      have hL_tend : Tendsto d atTop (𝓝 L) :=
        tendsto_atTop_ciInf hd_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact hd_nn k⟩
      have hL_zero : L = 0 := by
        by_contra hne
        have hL_nn : 0 ≤ L := le_ciInf hd_nn
        have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
        let B_box : Set (n → ℝ) := Set.pi Set.univ fun j ↦
          Set.Icc (Real.exp (-d 0) * xPlus j) (Real.exp (d 0) * xPlus j)
        have hB_comp : IsCompact B_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
        have hy_mem (k : ℕ) : y k ∈ B_box := fun j _ ↦ by
          have hk0 : d k ≤ d 0 := hd_anti (Nat.zero_le k)
          have hsw := hilbertDist_sandwich hp0 (hy_prop k).1 hx_pos (hy_prop k).2 hx_norm j
          refine ⟨?_, ?_⟩
          · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hk0))
              (hx_pos j).le).trans hsw.1
          · exact hsw.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk0) (hx_pos j).le)
        obtain ⟨w, hw_mem, φ, hφ_mono, hφ_tend⟩ := hB_comp.tendsto_subseq hy_mem
        have hw_pos (j : n) : 0 < w j :=
          (mul_pos (Real.exp_pos _) (hx_pos j)).trans_le (hw_mem j (Set.mem_univ j)).1
        have hdw : Tendsto (fun k ↦ d (φ k)) atTop (𝓝 (C.hilbertDist w xPlus)) :=
          (continuousAt_hilbertDist_pos hx_pos hw_pos).tendsto.comp hφ_tend
        have hdw_eq : C.hilbertDist w xPlus = L :=
          tendsto_nhds_unique hdw (hL_tend.comp hφ_mono.tendsto_atTop)
        have hiter_cont := (continuousAt_iterate_gthPowerStep_pos hA hATA hp hq K hw_pos).2
        have hTK_tend : Tendsto (fun k ↦ y (φ k + K)) atTop (𝓝 ((gthPowerStep A q q)^[K] w)) := by
          have heq : (fun k ↦ y (φ k + K)) = (fun k ↦ (gthPowerStep A q q)^[K] (y (φ k))) := by
            funext k; dsimp [y]; rw [add_comm, Function.iterate_add_apply]
          rw [heq]
          exact hiter_cont.tendsto.comp hφ_tend
        have hTK_pos : ∀ j, 0 < (gthPowerStep A q q)^[K] w j :=
          (continuousAt_iterate_gthPowerStep_pos hA hATA hp hq K hw_pos).1
        have hdTK : Tendsto (fun k ↦ d (φ k + K)) atTop
            (𝓝 (C.hilbertDist ((gthPowerStep A q q)^[K] w) xPlus)) :=
          (continuousAt_hilbertDist_pos hx_pos hTK_pos).tendsto.comp hTK_tend
        have hshift_tend : Tendsto (fun k ↦ φ k + K) atTop atTop :=
          tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) K) hφ_mono.tendsto_atTop
        have hdTK_eq : C.hilbertDist ((gthPowerStep A q q)^[K] w) xPlus = L :=
          tendsto_nhds_unique hdTK (hL_tend.comp hshift_tend)
        have hlt := hK_lt hw_pos hx_pos (hdw_eq.symm ▸ hL_pos)
        rw [Function.iterate_fixed hx_fix, hdTK_eq, hdw_eq] at hlt
        exact lt_irrefl _ hlt
      rw [hL_zero] at hL_tend
      exact tendsto_of_hilbertDist_tendsto_zero hp0 (fun k ↦ (hy_prop k).1)
        (fun k ↦ (hy_prop k).2) hx_pos hx_norm hL_tend
  refine ⟨xPlus, ⟨hx_pos, hx_norm, hx_crit, huniq, hconv⟩, ?_⟩
  intro x ⟨hx, hnorm, hcrit, _, _⟩
  have h := huniq x hx hcrit
  rwa [hnorm, inv_one, one_smul] at h

/-- Non-vacuity witness: on `Fin 1`, the identity matrix `A = 1` with `p = 3` and `q = 2`
satisfies all hypotheses of `Matrix.gth_nonneg_mixedNorm_power_iteration`, with unique positive
unit critical point `fun _ ↦ 1` and constant power iterates. -/
theorem gth_finOne_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let p : ℝ := 3
    let q : ℝ := 2
    let xPlus : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i j, 0 ≤ A i j) ∧ (∀ j, ∃ k, 0 < (Aᵀ * A) j k) ∧ (1 < q ∧ q ≤ p ∧ q < p) ∧
      (∀ j, 0 < xPlus j) ∧ lpNormReal p xPlus = 1 ∧
      HasFDerivAt (fun y : Fin 1 → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
        (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) xPlus ∧
      ∀ x₀ : Fin 1 → ℝ, (∀ j, 0 < x₀ j) → ∀ k : ℕ,
        (gthPowerStep A p q)^[k] ((lpNormReal p x₀)⁻¹ • x₀) = xPlus := by
  intro A p q xPlus
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    dsimp [A]; rw [Matrix.one_apply]; split_ifs <;> norm_num
  have hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k := fun j ↦ ⟨j, by simp [A]⟩
  have hxPlus_pos : ∀ j, 0 < xPlus j := fun _ ↦ one_pos
  have hxPlus_norm : lpNormReal p xPlus = 1 := by
    simp [lpNormReal_def, xPlus]
  have hstep_xPlus : gthPowerStep A p q xPlus = xPlus := by
    ext j
    have hv : Aᵀ *ᵥ lpDualityMap q (A *ᵥ xPlus) = xPlus := by
      rw [Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec]
      ext i
      have hx0 : xPlus ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i)
      rw [lpDualityMap_pos_apply (by norm_num : (1 : ℝ) < q) hx0 (fun _ ↦ zero_le_one) i]
      simp [lpNormReal_def, xPlus]
    rw [gthPowerStep_def, hv]
    have hx0 : xPlus ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 j)
    rw [lpDualityMap_pos_apply (by norm_num : 1 < p / (p - 1)) hx0 (fun _ ↦ zero_le_one) j]
    simp [lpNormReal_def, xPlus]
  have hcrit : HasFDerivAt (fun y : Fin 1 → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
      (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) xPlus :=
    (hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep hA hATA (by norm_num) (by norm_num)
      hxPlus_pos).mpr (by rwa [hxPlus_norm, inv_one, one_smul])
  refine ⟨hA, hATA, ⟨by norm_num, by norm_num, by norm_num⟩, hxPlus_pos, hxPlus_norm, hcrit, ?_⟩
  intro x₀ hx₀ k
  have hx₀_eq : (lpNormReal p x₀)⁻¹ • x₀ = xPlus := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hnorm : lpNormReal p x₀ = x₀ 0 := by
      rw [lpNormReal_def, Fin.sum_univ_one, abs_of_pos (hx₀ 0),
        ← Real.rpow_mul (hx₀ 0).le, mul_one_div_cancel (by norm_num : p ≠ 0), Real.rpow_one]
    rw [Pi.smul_apply, smul_eq_mul, hnorm, inv_mul_cancel₀ (hx₀ 0).ne']
  rw [hx₀_eq]
  exact Function.iterate_fixed hstep_xPlus k

/-- Reducible sharpness counterexample: for `A = 1` on `Fin 2` and `p = q = 2`, every row of
`Aᵀ * A = 1` has a positive entry, `(Aᵀ * A)` is not irreducible, and `![3 / 5, 4 / 5]` and
`![5 / 13, 12 / 13]` are two distinct normalized positive critical fixed points of
`gthPowerStep`. -/
theorem gth_reducible_finTwo_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p : ℝ := 2
    let u₁ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let u₂ : Fin 2 → ℝ := ![5 / 13, 12 / 13]
    (∀ i j, 0 ≤ A i j) ∧ (∀ j, ∃ k, 0 < (Aᵀ * A) j k) ∧ ¬ (Aᵀ * A).IsIrreducible ∧
      u₁ ≠ u₂ ∧
      ((∀ j, 0 < u₁ j) ∧ lpNormReal p u₁ = 1 ∧
        HasFDerivAt (fun y : Fin 2 → ℝ ↦ lpNormReal p (A *ᵥ y) / lpNormReal p y)
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) u₁ ∧
        gthPowerStep A p p u₁ = u₁) ∧
      ((∀ j, 0 < u₂ j) ∧ lpNormReal p u₂ = 1 ∧
        HasFDerivAt (fun y : Fin 2 → ℝ ↦ lpNormReal p (A *ᵥ y) / lpNormReal p y)
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) u₂ ∧
        gthPowerStep A p p u₂ = u₂) := by
  intro A p u₁ u₂
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    dsimp [A]; rw [Matrix.one_apply]; split_ifs <;> norm_num
  have hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k := fun j ↦ ⟨j, by simp [A]⟩
  have hirr_not : ¬ (Aᵀ * A).IsIrreducible := by
    rw [Matrix.transpose_one, Matrix.one_mul]
    intro hirr
    obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr 0 1
    simp only [A, one_pow] at hk
    exact (by norm_num : ¬ (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hk
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [u₁, u₂] at h0
  have hunit (u : Fin 2 → ℝ) (hu0 : 0 < u 0) (hu1 : 0 < u 1) (hsq : u 0 ^ 2 + u 1 ^ 2 = 1) :
      (∀ j, 0 < u j) ∧ lpNormReal p u = 1 ∧
        HasFDerivAt (fun y : Fin 2 → ℝ ↦ lpNormReal p (A *ᵥ y) / lpNormReal p y)
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) u ∧
        gthPowerStep A p p u = u := by
    have hu_pos : ∀ j, 0 < u j := Fin.forall_fin_two.mpr ⟨hu0, hu1⟩
    have hu_norm : lpNormReal p u = 1 := by
      rw [lpNormReal_def, Fin.sum_univ_two, abs_of_pos hu0, abs_of_pos hu1]
      norm_num [p, hsq]
    have hu_ne : u ≠ 0 := fun h0 ↦ hu0.ne' (congrFun h0 0)
    have hstep : gthPowerStep A p p u = u := by
      ext j
      have hp_eq : p / (p - 1) = p := by norm_num [p]
      have hJ : lpDualityMap p u = u := by
        ext i
        rw [lpDualityMap_pos_apply (by norm_num : 1 < p) hu_ne (fun l ↦ (hu_pos l).le) i,
          hu_norm]
        norm_num [p]
      rw [gthPowerStep_def, Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mulVec, hJ,
        hp_eq, hJ]
    have hcrit : HasFDerivAt (fun y : Fin 2 → ℝ ↦ lpNormReal p (A *ᵥ y) / lpNormReal p y)
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) u :=
      (hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep hA hATA (by norm_num) (by norm_num)
        hu_pos).mpr (by rwa [hu_norm, inv_one, one_smul])
    exact ⟨hu_pos, hu_norm, hcrit, hstep⟩
  refine ⟨hA, hATA, hirr_not, hne, ?_, ?_⟩
  · exact hunit u₁ (by norm_num [u₁]) (by norm_num [u₁]) (by norm_num [u₁])
  · exact hunit u₂ (by norm_num [u₂]) (by norm_num [u₂]) (by norm_num [u₂])

end PowerIterationConvergence

end Matrix
