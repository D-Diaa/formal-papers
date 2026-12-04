/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate Progress and the Deterministic Zero-Chain Hard Instance

Coordinate progress functionals `zeroChainProg`, deterministic (`IsFirstOrderZeroChain`) and
probabilistic (`IsFirstOrderProbZeroChain`) zero-chain predicates on `EuclideanSpace ℝ (Fin T)`, the
$C^2$ scalar link functions `zeroChainPsi` and `zeroChainPhi` with sharp derivative bounds, and the
deterministic nonconvex chain objective `zeroChainFn` with explicit gradient `zeroChainGrad`,
Hessian rows `zeroChainHessRow`, global $\ell_1$ and $\ell_2$ smoothness, uniform and local
gradient bounds, large-gradient guarantees prior to chain completion, and sharpness witnesses.

## Main declarations

* `Optimization.zeroChainProg`, `Optimization.IsFirstOrderZeroChain`,
  `Optimization.IsFirstOrderProbZeroChain`:
  $\alpha$-threshold coordinate progress and deterministic / probability-$p$ zero-chains.
* `Optimization.zeroChainPsi`, `Optimization.zeroChainPhi`, `Optimization.zeroChainPsiDeriv`,
  `Optimization.zeroChainPsiDeriv2`, `Optimization.zeroChainPhiDeriv`,
  `Optimization.zeroChainPhiDeriv2`: scalar link functions $\Psi, \Phi$ and derivative bounds.
* `Optimization.zeroChainFn`, `Optimization.zeroChainGrad`, `Optimization.zeroChainHessRow`,
  `Optimization.zeroChainDelta0`, `Optimization.zeroChainEll1`, `Optimization.zeroChainGammaInf`:
  deterministic chain instance $F_T$ and gradient $\nabla F_T$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Coordinate progress and zero-chain predicates -/
section Progress
/-- The `α`-threshold coordinate progress `prog_α(x) ∈ {0, ..., T}` of
`x : EuclideanSpace ℝ (Fin T)`, equal to the largest `1`-indexed coordinate `i.val + 1` with
`α < |x i|`, or `0` if none exists. -/
def zeroChainProg {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) : ℕ :=
  (insert 0 ((Finset.univ.filter fun i : Fin T ↦ α < |x i|).image fun i ↦ i.val + 1)).max'
    (Finset.insert_nonempty _ _)
theorem zeroChainProg_def {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg α x =
      (insert 0 ((Finset.univ.filter fun i : Fin T ↦ α < |x i|).image fun i ↦ i.val + 1)).max'
        (Finset.insert_nonempty _ _) := rfl
@[simp, grind =] theorem zeroChainProg_fin_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    zeroChainProg α x = 0 := by simp [zeroChainProg_def]

/-- If every coordinate satisfies `|x i| ≤ α`, then `zeroChainProg α x = 0`. -/
theorem zeroChainProg_eq_zero_of_forall_abs_le {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (h : ∀ i : Fin T, |x i| ≤ α) : zeroChainProg α x = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [zeroChainProg_def]; refine Finset.max'_le _ _ _ fun k hk ↦ ?_
  rcases Finset.mem_insert.1 hk with rfl | hk'
  · exact le_rfl
  · rcases Finset.mem_image.1 hk' with ⟨i, hi, rfl⟩
    exact absurd (Finset.mem_filter.1 hi).2 (not_lt.2 (h i))

/-- For `0 ≤ α`, the zero vector has coordinate progress `0`. -/
@[simp] theorem zeroChainProg_zero_right {T : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    zeroChainProg α (0 : EuclideanSpace ℝ (Fin T)) = 0 :=
  zeroChainProg_eq_zero_of_forall_abs_le fun _ ↦ by simp [hα]

/-- Coordinate progress never exceeds the ambient dimension `T`. -/
theorem zeroChainProg_le {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) : zeroChainProg α x ≤
    T := by
  rw [zeroChainProg_def]; refine Finset.max'_le _ _ _ fun k hk ↦ ?_
  rcases Finset.mem_insert.1 hk with rfl | hk'
  · exact Nat.zero_le T
  · rcases Finset.mem_image.1 hk' with ⟨i, _, rfl⟩; exact Nat.succ_le_of_lt i.isLt

/-- If `α < |x i|`, then `i.val < zeroChainProg α x`. -/
theorem lt_zeroChainProg_of_lt_abs {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : α < |x i|) : i.val < zeroChainProg α x := by
  rw [zeroChainProg_def]; refine Nat.lt_of_succ_le (Finset.le_max' _ _ (Finset.mem_insert_of_mem
      ?_))
  exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩, rfl⟩

/-- Every coordinate with `zeroChainProg α x ≤ i.val` satisfies `|x i| ≤ α`. -/
theorem abs_le_of_zeroChainProg_le {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : zeroChainProg α x ≤ i.val) : |x i| ≤ α := by
  by_contra hlt; exact absurd (lt_zeroChainProg_of_lt_abs (not_le.1 hlt)) (not_lt.2 h)

/-- When `0 < zeroChainProg α x`, the attaining `1`-indexed coordinate satisfies `α < |x i|`. -/
theorem exists_abs_gt_of_zeroChainProg_pos {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (h : 0 < zeroChainProg α x) : ∃ i : Fin T, i.val + 1 = zeroChainProg α x ∧ α < |x i| := by
  have hmem := Finset.max'_mem
    (insert 0 ((Finset.univ.filter fun j : Fin T ↦ α < |x j|).image fun j ↦ j.val + 1))
    (Finset.insert_nonempty _ _)
  rw [← zeroChainProg_def] at hmem; rcases Finset.mem_insert.1 hmem with h0 | himg
  · omega
  · rcases Finset.mem_image.1 himg with ⟨i, hi, hi_eq⟩
    exact ⟨i, hi_eq, (Finset.mem_filter.1 hi).2⟩

/-- Explicit evaluation at the predecessor index `zeroChainProg α x - 1` when
`0 < zeroChainProg α x`. -/
theorem lt_abs_zeroChainProg_sub_one {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (h : 0 < zeroChainProg α x) :
    α < |x ⟨zeroChainProg α x - 1, by have := zeroChainProg_le α x; omega⟩| := by
  obtain ⟨i, hi_eq, hi_gt⟩ := exists_abs_gt_of_zeroChainProg_pos h
  have hfin : i = ⟨zeroChainProg α x - 1, by have := zeroChainProg_le α x; omega⟩ := by
    ext; dsimp; omega
  rwa [← hfin]

/-- Threshold coordinate progress `α ↦ zeroChainProg α x` is antitone. -/
theorem zeroChainProg_antitone {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    Antitone fun α : ℝ ↦ zeroChainProg α x := fun _ _ hα ↦ by
  dsimp only; rw [zeroChainProg_def, zeroChainProg_def]
  refine Finset.max'_subset (Finset.insert_nonempty _ _)
    (Finset.insert_subset_insert 0 (Finset.image_subset_image fun i hi ↦ ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hα.trans_lt hi

/-- Support inclusion implies `zeroChainProg 0 x ≤ zeroChainProg 0 y`. -/
theorem zeroChainProg_zero_le_of_support_subset {T : ℕ} {x y : EuclideanSpace ℝ (Fin T)}
    (h : Function.support (x : Fin T → ℝ) ⊆ Function.support (y : Fin T → ℝ)) :
    zeroChainProg 0 x ≤ zeroChainProg 0 y := by
  rw [zeroChainProg_def, zeroChainProg_def]
  refine Finset.max'_subset (Finset.insert_nonempty _ _)
    (Finset.insert_subset_insert 0 (Finset.image_subset_image fun i hi ↦ ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_pos] at hi ⊢; exact h hi

/-- Nonzero scalar multiplication preserves `zeroChainProg 0`. -/
theorem zeroChainProg_zero_smul_eq {T : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg 0 (c • x) = zeroChainProg 0 x := by
  apply le_antisymm <;> refine zeroChainProg_zero_le_of_support_subset fun i hi ↦ ?_
  · simp only [Function.mem_support, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    exact right_ne_zero_of_mul hi
  · simp only [Function.mem_support, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_ne_zero hc hi

/-- Rescaling by `lam⁻¹` (`0 < lam`) shifts the progress threshold from `α` to `α * lam`. -/
theorem zeroChainProg_inv_smul_eq {T : ℕ} (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin T)) : zeroChainProg α (lam⁻¹ • x) = zeroChainProg (α * lam) x := by
  have hflt : (Finset.univ.filter fun i : Fin T ↦ α < |(lam⁻¹ • x) i|) =
      Finset.univ.filter fun i : Fin T ↦ α * lam < |x i| := by
    ext i; rw [Finset.mem_filter, Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hlam, lt_div_iff₀ hlam]
  rw [zeroChainProg_def, zeroChainProg_def, hflt]

/-- Deterministic first-order zero-chain predicate
`∀ x, zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1`. -/
def IsFirstOrderZeroChain {T : ℕ}
    (G : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin T), zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1
theorem isFirstOrderZeroChain_def {T : ℕ}
    (G : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) :
    IsFirstOrderZeroChain G =
      ∀ x : EuclideanSpace ℝ (Fin T), zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1 := rfl
theorem isFirstOrderZeroChain_iff {T : ℕ}
    {G : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)} :
    IsFirstOrderZeroChain G ↔
      ∀ x : EuclideanSpace ℝ (Fin T), zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1 := Iff.rfl

/-- Probability-`p` zero-chain predicate (at coordinate-progress threshold `1 / 4`) under
`μ : Measure Ξ`. -/
def IsFirstOrderProbZeroChain {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (p : ℝ) (μ : Measure Ξ)
    (g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)) : Prop :=
  0 ≤ p ∧ ∀ x : EuclideanSpace ℝ (Fin T),
    μ {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ ENNReal.ofReal p ∧
      μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0
theorem isFirstOrderProbZeroChain_def {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (p : ℝ)
    (μ : Measure Ξ) (g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)) :
    IsFirstOrderProbZeroChain p μ g = (0 ≤ p ∧ ∀ x : EuclideanSpace ℝ (Fin T),
      μ {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ ENNReal.ofReal p ∧
        μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0) := rfl
theorem isFirstOrderProbZeroChain_iff {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {p : ℝ} {μ : Measure Ξ} {g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)} :
    IsFirstOrderProbZeroChain p μ g ↔ 0 ≤ p ∧ ∀ x : EuclideanSpace ℝ (Fin T),
      μ {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ ENNReal.ofReal p ∧
        μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0 := Iff.rfl

/-- Real-valued probability characterization of `IsFirstOrderProbZeroChain` for finite measures. -/
theorem isFirstOrderProbZeroChain_iff_real {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {p : ℝ}
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)} :
    IsFirstOrderProbZeroChain p μ g ↔ ∀ x : EuclideanSpace ℝ (Fin T),
      μ.real {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ p ∧
        μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0 := by
  rw [isFirstOrderProbZeroChain_iff]; refine ⟨fun ⟨hp, h⟩ x ↦ ⟨?_, (h x).2⟩, fun h ↦ ?_⟩
  · rw [Measure.real, ← ENNReal.toReal_ofReal hp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x).1
  · refine ⟨measureReal_nonneg.trans (h 0).1, fun x ↦ ⟨?_, (h x).2⟩⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (h x).1
end Progress

/-! ### Scalar link functions `Ψ` and `Φ` and uniform derivative bounds -/

section LinkFunctions

/-- One-sided $C^2$ link function `Ψ(t) = 0` for `t ≤ 1 / 2` and `exp (1 - (2 * t - 1)⁻¹ ^ 2)`
for `1 / 2 < t`. -/
def zeroChainPsi (t : ℝ) : ℝ := if t ≤ 1 / 2 then 0 else Real.exp (1 - (2 * t - 1)⁻¹ ^ 2)

/-- First derivative of `Optimization.zeroChainPsi`. -/
def zeroChainPsiDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0 else 4 / (2 * t - 1) ^ 3 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2)

/-- Second derivative of `Optimization.zeroChainPsi`. -/
def zeroChainPsiDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0
  else (16 - 24 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2)
theorem zeroChainPsi_def (t : ℝ) :
    zeroChainPsi t = if t ≤ 1 / 2 then 0 else Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := rfl
theorem zeroChainPsiDeriv_def (t : ℝ) : zeroChainPsiDeriv t =
    if t ≤ 1 / 2 then 0 else 4 / (2 * t - 1) ^ 3 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := rfl
theorem zeroChainPsiDeriv2_def (t : ℝ) : zeroChainPsiDeriv2 t = if t ≤ 1 / 2 then 0
    else (16 - 24 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := rfl
theorem zeroChainPsi_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsi t = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd ht h
theorem zeroChainPsi_of_half_lt {t : ℝ} (ht : 1 / 2 < t) :
    zeroChainPsi t = Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht)
theorem zeroChainPsiDeriv_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsiDeriv t = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd ht h
theorem zeroChainPsiDeriv_of_half_lt {t : ℝ} (ht : 1 / 2 < t) :
    zeroChainPsiDeriv t = 4 / (2 * t - 1) ^ 3 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht)
theorem zeroChainPsiDeriv2_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsiDeriv2 t = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd ht h
theorem zeroChainPsiDeriv2_of_half_lt {t : ℝ} (ht : 1 / 2 < t) : zeroChainPsiDeriv2 t =
    (16 - 24 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht)
@[simp, grind =] theorem zeroChainPsi_zero : zeroChainPsi 0 = 0 :=
  zeroChainPsi_of_le_half (by norm_num)
@[simp, grind =] theorem zeroChainPsi_one : zeroChainPsi 1 = 1 := by
  rw [zeroChainPsi_of_half_lt (by norm_num)]; norm_num
@[simp, grind =] theorem zeroChainPsi_neg_one : zeroChainPsi (-1) = 0 :=
  zeroChainPsi_of_le_half (by norm_num)
/-- Nonnegativity of `zeroChainPsi`. -/
theorem zeroChainPsi_nonneg (t : ℝ) : 0 ≤ zeroChainPsi t := by
  rw [zeroChainPsi_def]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
/-- Strict upper bound `zeroChainPsi t < exp 1`. -/
theorem zeroChainPsi_lt_exp_one (t : ℝ) : zeroChainPsi t < Real.exp 1 := by
  rw [zeroChainPsi_def]; split_ifs with ht
  · exact Real.exp_pos 1
  · exact Real.exp_lt_exp.2 (by linarith [sq_pos_of_pos (inv_pos.2 (by linarith : 0 < 2 * t - 1))])
/-- For `1 < t`, `1 < zeroChainPsi t`. -/
theorem one_lt_zeroChainPsi_of_one_lt {t : ℝ} (ht : 1 < t) : 1 < zeroChainPsi t := by
  rw [zeroChainPsi_of_half_lt (by linarith)]
  have hinv : (2 * t - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpos : 0 ≤ (2 * t - 1)⁻¹ := inv_nonneg.2 (by linarith)
  simpa using Real.exp_lt_exp.2 (show (0 : ℝ) < 1 - (2 * t - 1)⁻¹ ^ 2 by nlinarith)
/-- At least one of `zeroChainPsi (-s)` and `zeroChainPsi s` vanishes, so their sum is `< exp 1`. -/
theorem zeroChainPsi_neg_add_lt_exp_one (s : ℝ) :
    zeroChainPsi (-s) + zeroChainPsi s < Real.exp 1 := by
  by_cases hs : s ≤ 1 / 2
  · rw [zeroChainPsi_of_le_half hs, add_zero]; exact zeroChainPsi_lt_exp_one (-s)
  · rw [zeroChainPsi_of_le_half (by linarith), zero_add]; exact zeroChainPsi_lt_exp_one s
/-- Nonnegativity of `zeroChainPsiDeriv`. -/
theorem zeroChainPsiDeriv_nonneg (t : ℝ) : 0 ≤ zeroChainPsiDeriv t := by
  rw [zeroChainPsiDeriv_def]; split_ifs with ht
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) (Real.exp_pos _).le
/-- Sharp uniform upper bound `zeroChainPsiDeriv t ≤ √(54 / exp 1)`. -/
theorem zeroChainPsiDeriv_le (t : ℝ) : zeroChainPsiDeriv t ≤ Real.sqrt (54 / Real.exp 1) := by
  by_cases ht : t ≤ 1 / 2
  · rw [zeroChainPsiDeriv_of_le_half ht]; exact Real.sqrt_nonneg _
  · rw [zeroChainPsiDeriv_of_half_lt (not_le.1 ht)]
    have hu : 0 < 2 * t - 1 := by linarith
    set w := (2 * t - 1)⁻¹ ^ 2; set r := 2 * w / 3
    have hre : r * Real.exp (1 - r) ≤ 1 := by
      have h1 : r ≤ Real.exp (r - 1) := by linarith [Real.add_one_le_exp (r - 1)]
      calc r * Real.exp (1 - r)
        _ ≤ Real.exp (r - 1) * Real.exp (1 - r) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    refine Real.le_sqrt_of_sq_le ?_
    have halg : (4 / (2 * t - 1) ^ 3 * Real.exp (1 - w)) ^ 2 =
        54 / Real.exp 1 * (r * Real.exp (1 - r)) ^ 3 := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_pow, ← Real.exp_nat_mul]; push_cast
      rw [show Real.exp (2 * (1 - w)) = Real.exp (-1) * Real.exp (3 * (1 - r)) by
        rw [← Real.exp_add]; congr 1; dsimp [r]; ring, Real.exp_neg, div_eq_mul_inv (54 : ℝ)]
      dsimp [r, w]; field_simp [hu.ne', (Real.exp_pos 1).ne']; ring
    rw [halg]
    exact mul_le_of_le_one_right (div_nonneg (by norm_num) (Real.exp_pos 1).le)
      (pow_le_one₀ (by positivity) hre)
private lemma exp_neg_le_pow_div {k : ℕ} {w : ℝ} (hk : 0 < k) (hw : 0 < w) :
    Real.exp (-w) ≤ (k : ℝ) ^ k / w ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : w / k ≤ Real.exp (w / k) := by linarith [Real.add_one_le_exp (w / k)]
  have hpow : (w / k) ^ k ≤ Real.exp w := by
    calc (w / k) ^ k ≤ Real.exp (w / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp w := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)] at hpow
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos w) (pow_pos hw k)]; linarith
private lemma hasDerivAt_zero_of_right_bound {f : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hleft : ∀ s ≤ (1 / 2 : ℝ), f s = 0)
    (hright : ∀ h : ℝ, 0 < h → h < 1 → |h⁻¹ * f (1 / 2 + h)| ≤ K * h) :
    HasDerivAt f 0 (1 / 2) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ := min 1 (ε / (K + 1))
  have hδ : 0 < δ := by positivity
  have hKδ : K * δ < ε := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (K + 1))) hK.le
    have heq : (K + 1) * (ε / (K + 1)) = ε := by field_simp [(by linarith : K + 1 ≠ 0)]
    linarith [show 0 < ε / (K + 1) by positivity]
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [Real.dist_eq, sub_zero, hleft (1 / 2) le_rfl, sub_zero, smul_eq_mul]
  rcases le_or_gt h 0 with hh0 | hh0
  · rw [hleft (1 / 2 + h) (by linarith), mul_zero, abs_zero]; exact hε
  · have hh_lt : h < δ := (le_abs_self h).trans_lt hh
    exact (hright h hh0 (hh_lt.trans_le (min_le_left _ _))).trans_lt
      ((mul_lt_mul_of_pos_left hh_lt hK).trans hKδ)

/-- Pointwise first derivative of `Optimization.zeroChainPsi`. -/
theorem hasDerivAt_zeroChainPsi (t : ℝ) : HasDerivAt zeroChainPsi (zeroChainPsiDeriv t) t := by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · rw [zeroChainPsiDeriv_of_le_half ht.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using zeroChainPsi_of_le_half hs.le
  · rw [zeroChainPsiDeriv_of_le_half le_rfl]
    refine hasDerivAt_zero_of_right_bound (K := 64 * Real.exp 1) (by positivity)
      (fun _ hs ↦ zeroChainPsi_of_le_half hs) fun h hh0 hh1 ↦ ?_
    rw [zeroChainPsi_of_half_lt (by linarith), show 2 * (1 / 2 + h) - 1 = 2 * h by ring]
    set w := (2 * h)⁻¹ ^ 2
    have hkw := exp_neg_le_pow_div (k := 2) (by decide) (by positivity : 0 < w); norm_num at hkw
    have hexp : Real.exp (1 - w) ≤ Real.exp 1 * (4 / w ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add]; exact mul_le_mul_of_nonneg_left hkw (Real.exp_pos 1).le
    rw [abs_of_nonneg (by positivity)]
    have hle : h⁻¹ * Real.exp (1 - w) ≤ 64 * Real.exp 1 * h ^ 3 := by
      calc h⁻¹ * Real.exp (1 - w)
        _ ≤ h⁻¹ * (Real.exp 1 * (4 / w ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hh0.le)
        _ = 64 * Real.exp 1 * h ^ 3 := by dsimp [w]; field_simp [hh0.ne']; ring
    exact hle.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hh0.le hh1.le (by decide)) (by positivity))
  · rw [zeroChainPsiDeriv_of_half_lt ht]
    have hu_pos : 0 < 2 * t - 1 := by linarith
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (2 * s - 1)⁻¹) (-2 / (2 * t - 1) ^ 2) t :=
      (hd_lin.fun_inv hu_pos.ne').congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ 1 - (2 * s - 1)⁻¹ ^ 2) (4 / (2 * t - 1) ^ 3) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hd_inv.fun_pow 2)).congr_deriv
        (by push_cast; field_simp [hu_pos.ne']; ring)
    refine (show HasDerivAt (fun s : ℝ ↦ Real.exp (1 - (2 * s - 1)⁻¹ ^ 2)) _ t from by
      simpa [mul_comm] using hd_sq.exp).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using zeroChainPsi_of_half_lt hs

/-- Pointwise second derivative of `Optimization.zeroChainPsi`. -/
theorem hasDerivAt_zeroChainPsiDeriv (t : ℝ) :
    HasDerivAt zeroChainPsiDeriv (zeroChainPsiDeriv2 t) t := by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · rw [zeroChainPsiDeriv2_of_le_half ht.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using zeroChainPsiDeriv_of_le_half hs.le
  · rw [zeroChainPsiDeriv2_of_le_half le_rfl]
    refine hasDerivAt_zero_of_right_bound (K := 32768 * Real.exp 1) (by positivity)
      (fun _ hs ↦ zeroChainPsiDeriv_of_le_half hs) fun h hh0 hh1 ↦ ?_
    rw [zeroChainPsiDeriv_of_half_lt (by linarith), show 2 * (1 / 2 + h) - 1 = 2 * h by ring]
    set w := (2 * h)⁻¹ ^ 2
    have hkw := exp_neg_le_pow_div (k := 4) (by decide) (by positivity : 0 < w); norm_num at hkw
    have hexp : Real.exp (1 - w) ≤ Real.exp 1 * (256 / w ^ 4) := by
      rw [sub_eq_add_neg, Real.exp_add]; exact mul_le_mul_of_nonneg_left hkw (Real.exp_pos 1).le
    rw [abs_of_nonneg (by positivity)]
    have hle : h⁻¹ * (4 / (2 * h) ^ 3 * Real.exp (1 - w)) ≤ 32768 * Real.exp 1 * h ^ 4 := by
      calc h⁻¹ * (4 / (2 * h) ^ 3 * Real.exp (1 - w))
        _ ≤ h⁻¹ * (4 / (2 * h) ^ 3 * (Real.exp 1 * (256 / w ^ 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp (by positivity)) (inv_nonneg.2 hh0.le)
        _ = 32768 * Real.exp 1 * h ^ 4 := by dsimp [w]; field_simp [hh0.ne']; ring
    exact hle.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hh0.le hh1.le (by decide)) (by positivity))
  · rw [zeroChainPsiDeriv2_of_half_lt ht]
    have hu_pos : 0 < 2 * t - 1 := by linarith
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
    have hd_pow3 : HasDerivAt (fun s : ℝ ↦ (2 * s - 1) ^ 3) (6 * (2 * t - 1) ^ 2) t :=
      (hd_lin.fun_pow 3).congr_deriv (by push_cast; ring)
    have hd_rat : HasDerivAt (fun s : ℝ ↦ 4 / (2 * s - 1) ^ 3) (-24 / (2 * t - 1) ^ 4) t :=
      ((hasDerivAt_const t (4 : ℝ)).div hd_pow3 (pow_ne_zero 3 hu_pos.ne')).congr_deriv
        (by field_simp [hu_pos.ne']; ring)
    have hd_psi := hasDerivAt_zeroChainPsi t; rw [zeroChainPsiDeriv_of_half_lt ht] at hd_psi
    refine ((hd_rat.fun_mul hd_psi).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [zeroChainPsi_of_half_lt ht]; field_simp [hu_pos.ne']; ring
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [zeroChainPsiDeriv_of_half_lt hs, zeroChainPsi_of_half_lt hs]
private lemma cubic_le_exp (u : ℝ) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  let g1 : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2)
  let g : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)
  have hg1_d : ∀ s : ℝ, HasDerivAt g1 (Real.exp s - (1 + s)) s := fun s ↦
    ((Real.hasDerivAt_exp s).fun_sub ((((hasDerivAt_const s (1 : ℝ)).fun_add
      (hasDerivAt_id s)).fun_add ((hasDerivAt_pow 2 s).div_const 2)))).congr_deriv
      (by push_cast; ring)
  have hg_d : ∀ s : ℝ, HasDerivAt g (g1 s) s := fun s ↦
    ((Real.hasDerivAt_exp s).fun_sub (((((hasDerivAt_const s (1 : ℝ)).fun_add
      (hasDerivAt_id s)).fun_add ((hasDerivAt_pow 2 s).div_const 2)).fun_add
      ((hasDerivAt_pow 3 s).div_const 6)))).congr_deriv
      (by change Real.exp s - _ = Real.exp s - (1 + s + s ^ 2 / 2); push_cast; ring)
  have hg1_mono : Monotone g1 := monotone_of_deriv_nonneg (fun s ↦ (hg1_d s).differentiableAt)
    fun s ↦ by rw [(hg1_d s).deriv]; linarith [Real.add_one_le_exp s]
  have hg1_0 : g1 0 = 0 := by simp [g1]
  have hg_0 : g 0 = 0 := by simp [g]
  rcases le_total 0 u with hu | hu
  · have h0 : g 0 ≤ g u := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hg_d s).deriv, ← hg1_0]; exact hg1_mono hs.le)
      (by simp) hu hu
    dsimp [g] at h0 hg_0; linarith
  · have h0 : g 0 ≤ g u := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Iic] at hs; rw [(hg_d s).deriv, ← hg1_0]; exact hg1_mono hs.le)
      hu (by simp) hu
    dsimp [g] at h0 hg_0; linarith

/-- Uniform second-derivative bound `|zeroChainPsiDeriv2 t| ≤ 65 / 2`. -/
theorem abs_zeroChainPsiDeriv2_le (t : ℝ) : |zeroChainPsiDeriv2 t| ≤ 65 / 2 := by
  by_cases ht : t ≤ 1 / 2
  · rw [zeroChainPsiDeriv2_of_le_half ht, abs_zero]; norm_num
  · rw [zeroChainPsiDeriv2_of_half_lt (not_le.1 ht)]
    have hu : 0 < 2 * t - 1 := by linarith
    set w := (2 * t - 1)⁻¹ ^ 2; have hw : 0 < w := sq_pos_of_pos (inv_pos.2 hu)
    rw [show (16 - 24 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 * Real.exp (1 - w) =
      8 * (2 * w ^ 3 - 3 * w ^ 2) * Real.exp (1 - w) by dsimp [w]; field_simp [hu.ne']; ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (Real.exp_pos (1 - w))]
    have he_lo : (271828 : ℝ) / 100000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rcases le_or_gt w (3 / 2) with hw1 | hw1
    · rw [abs_of_nonpos (by nlinarith : 2 * w ^ 3 - 3 * w ^ 2 ≤ 0)]
      have hpoly : -(2 * w ^ 3 - 3 * w ^ 2) ≤ 1 := by
        have := mul_nonneg (sq_nonneg (w - 1)) (by linarith : 0 ≤ 2 * w + 1); nlinarith
      have hexp_le : Real.exp (1 - w) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      nlinarith [Real.exp_pos (1 - w)]
    · rw [abs_of_nonneg (by nlinarith : 0 ≤ 2 * w ^ 3 - 3 * w ^ 2)]
      suffices 16 * (2 * w ^ 3 - 3 * w ^ 2) ≤ 65 * Real.exp (w - 1) by
        rw [show Real.exp (1 - w) = (Real.exp (w - 1))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (w - 1))]; linarith
      rcases le_or_gt w (5 / 2) with hw2 | hw2
      · set u := w - 2
        have hu_lo : -1 / 2 ≤ u := by dsimp [u]; linarith
        have hu_hi : u ≤ 1 / 2 := by dsimp [u]; linarith
        have hpu_pos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
          have := mul_nonneg (by linarith : 0 ≤ u + 1 / 2) (sq_nonneg (2 - u)); nlinarith
        have hexp_w : ((271828 : ℝ) / 100000) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ≤
            Real.exp (w - 1) := by
          rw [show w - 1 = 1 + u by dsimp [u]; ring, Real.exp_add]
          exact mul_le_mul he_lo.le (cubic_le_exp u) hpu_pos.le (Real.exp_pos 1).le
        rw [show 16 * (2 * w ^ 3 - 3 * w ^ 2) = 64 + 192 * u + 144 * u ^ 2 + 32 * u ^ 3 by
          dsimp [u]; ring]
        have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 / 4 := ⟨sq_nonneg u, by nlinarith⟩
        have hu3_lo : -1 / 8 ≤ u ^ 3 := by
          have := mul_nonneg (by linarith : 0 ≤ u + 1 / 2)
            (by positivity : 0 ≤ (u - 1 / 4) ^ 2 + 3 / 16); nlinarith
        have hu3_hi : u ^ 3 ≤ 1 / 8 := by
          have := mul_nonneg (by linarith : 0 ≤ 1 / 2 - u)
            (by positivity : 0 ≤ (u + 1 / 4) ^ 2 + 3 / 16); nlinarith
        linarith
      · set u := w - 37 / 10; have hu_lo : -6 / 5 ≤ u := by dsimp [u]; linarith
        have hm_val : (1481 : ℝ) / 2000 ≤ Real.exp (-3 / 10) := by
          linarith [cubic_le_exp (-3 / 10 : ℝ)]
        have he3_val : ((271828 : ℝ) / 100000) ^ 3 ≤ Real.exp 3 := by
          rw [show Real.exp 3 = Real.exp 1 ^ 3 by simp [← Real.exp_nat_mul]]
          exact pow_le_pow_left₀ (by norm_num) he_lo.le 3
        have hc0 : (14873 : ℝ) / 1000 ≤ Real.exp (27 / 10) := by
          rw [show (27 : ℝ) / 10 = 3 + (-3 / 10) by norm_num, Real.exp_add]
          linarith [mul_le_mul he3_val hm_val (by norm_num) (Real.exp_pos 3).le]
        have hpu_pos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
          have := mul_nonneg (by linarith : 0 ≤ u + 6 / 5)
            (by positivity : 0 ≤ (u + 9 / 10) ^ 2 + 89 / 100); nlinarith
        have hexp_w : ((14873 : ℝ) / 1000) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ≤
            Real.exp (w - 1) := by
          rw [show w - 1 = 27 / 10 + u by dsimp [u]; ring, Real.exp_add]
          exact mul_le_mul hc0 (cubic_le_exp u) hpu_pos.le (Real.exp_pos _).le
        have hpoly : 16 * (2 * w ^ 3 - 3 * w ^ 2) ≤
            65 * (((14873 : ℝ) / 1000) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) := by
          rw [show w = u + 37 / 10 by dsimp [u]; ring]
          nlinarith [sq_nonneg u, sq_nonneg (u + 19 / 100)]
        linarith

/-- Scaled cumulative Gaussian link `Φ(t) = √e * (√(π / 2) + ∫ τ in 0..t, exp (-(τ ^ 2 / 2)))`. -/
def zeroChainPhi (t : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2)))

/-- First derivative `Φ'(t) = exp ((1 - t ^ 2) / 2)` of `Optimization.zeroChainPhi`. -/
def zeroChainPhiDeriv (t : ℝ) : ℝ := Real.exp ((1 - t ^ 2) / 2)

/-- Second derivative `Φ''(t) = -t * exp ((1 - t ^ 2) / 2)` of `Optimization.zeroChainPhi`. -/
def zeroChainPhiDeriv2 (t : ℝ) : ℝ := -t * Real.exp ((1 - t ^ 2) / 2)
theorem zeroChainPhi_def (t : ℝ) : zeroChainPhi t = Real.sqrt (Real.exp 1) *
    (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2))) := rfl
theorem zeroChainPhiDeriv_def (t : ℝ) : zeroChainPhiDeriv t = Real.exp ((1 - t ^ 2) / 2) := rfl
theorem zeroChainPhiDeriv2_def (t : ℝ) :
    zeroChainPhiDeriv2 t = -t * Real.exp ((1 - t ^ 2) / 2) := rfl
@[simp, grind =] theorem zeroChainPhi_zero :
    zeroChainPhi 0 = Real.sqrt (Real.exp 1) * Real.sqrt (Real.pi / 2) := by simp [zeroChainPhi_def]
@[simp, grind =] theorem zeroChainPhiDeriv_neg (t : ℝ) :
    zeroChainPhiDeriv (-t) = zeroChainPhiDeriv t := by simp [zeroChainPhiDeriv_def]
@[simp, grind =] theorem zeroChainPhiDeriv_one : zeroChainPhiDeriv 1 = 1 := by
  simp [zeroChainPhiDeriv_def]
@[grind =] theorem zeroChainPhiDeriv_neg_one : zeroChainPhiDeriv (-1) = 1 := by
  simp [zeroChainPhiDeriv_def]
private lemma sqrt_exp_one_eq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
  rw [show Real.exp 1 = Real.exp (1 / 2) ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
    Real.sqrt_sq (Real.exp_pos _).le]
private lemma two_mul_sqrt_pi_div_two : 2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
  have hsq : (2 * Real.sqrt (Real.pi / 2)) ^ 2 = 2 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Improper Gaussian integral representation `Φ(t) = √e * ∫ τ in Iic t, exp (-(τ ^ 2 / 2))`. -/
theorem zeroChainPhi_eq_mul_integral_Iic (t : ℝ) :
    zeroChainPhi t = Real.sqrt (Real.exp 1) * ∫ τ in Iic t, Real.exp (-(τ ^ 2 / 2)) := by
  rw [zeroChainPhi_def]; congr 1; let g : ℝ → ℝ := fun τ ↦ Real.exp (-(τ ^ 2 / 2))
  have hg_eq : g = fun τ ↦ Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by ext τ; dsimp [g]; ring_nf
  have hint : Integrable g volume := hg_eq ▸ integrable_exp_neg_mul_sq (by norm_num)
  have hfull : ∫ τ : ℝ, g τ = Real.sqrt (2 * Real.pi) := by
    rw [hg_eq, integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
  have heven : ∫ τ in Iic (0 : ℝ), g τ = ∫ τ in Ioi (0 : ℝ), g τ := by
    have hneg := integral_comp_neg_Iic (0 : ℝ) g; simp only [neg_zero] at hneg
    have hcongr : ∫ τ in Iic (0 : ℝ), g (-τ) = ∫ τ in Iic (0 : ℝ), g τ :=
      setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ by dsimp [g]; ring_nf
    rw [← hcongr, hneg]
  have hiic0 : ∫ τ in Iic (0 : ℝ), g τ = Real.sqrt (Real.pi / 2) := by
    have hunion : ∫ τ : ℝ, g τ = (∫ τ in Iic (0 : ℝ), g τ) + ∫ τ in Ioi (0 : ℝ), g τ := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
    linarith [two_mul_sqrt_pi_div_two]
  rw [← hiic0]; rcases le_or_gt 0 t with ht | ht
  · rw [intervalIntegral.integral_of_le ht, ← setIntegral_union
      (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
      Iic_union_Ioc_eq_Iic ht]
  · rw [intervalIntegral.integral_of_ge ht.le]
    have hsplit : ∫ τ in Iic (0 : ℝ), g τ = (∫ τ in Iic t, g τ) + ∫ τ in Ioc t 0, g τ := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic ht.le]
    linarith

/-- Pointwise first derivative of `Optimization.zeroChainPhi`. -/
theorem hasDerivAt_zeroChainPhi (t : ℝ) : HasDerivAt zeroChainPhi (zeroChainPhiDeriv t) t := by
  have hcont : Continuous fun τ : ℝ ↦ Real.exp (-(τ ^ 2 / 2)) := by fun_prop
  have hd_int : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, Real.exp (-(τ ^ 2 / 2)))
      (Real.exp (-(t ^ 2 / 2))) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).hasDerivAt
  have hd := (hd_int.const_add (Real.sqrt (Real.pi / 2))).const_mul (Real.sqrt (Real.exp 1))
  rw [funext fun s ↦ (zeroChainPhi_def s).symm] at hd; refine hd.congr_deriv ?_
  rw [sqrt_exp_one_eq, ← Real.exp_add, zeroChainPhiDeriv_def]; congr 1; ring

/-- Pointwise second derivative of `Optimization.zeroChainPhi`. -/
theorem hasDerivAt_zeroChainPhiDeriv (t : ℝ) :
    HasDerivAt zeroChainPhiDeriv (zeroChainPhiDeriv2 t) t := by
  have hquad : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) / 2) (-t) t :=
    (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).div_const 2).congr_deriv
      (by push_cast; ring)
  exact hquad.exp.congr_deriv (by rw [zeroChainPhiDeriv2_def]; ring)

/-- Reflection identity `Φ(t) + Φ(-t) = √(2 * π * exp 1)`. -/
theorem zeroChainPhi_add_neg (t : ℝ) :
    zeroChainPhi t + zeroChainPhi (-t) = Real.sqrt (2 * Real.pi * Real.exp 1) := by
  rw [zeroChainPhi_def, zeroChainPhi_def]
  have hneg : ∫ τ in (0 : ℝ)..(-t), Real.exp (-(τ ^ 2 / 2)) =
      -∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t)
      (fun τ : ℝ ↦ Real.exp (-(τ ^ 2 / 2)))
    simp only [neg_neg, neg_zero] at h
    have hcongr : (∫ τ in (0 : ℝ)..(-t), Real.exp (-((-τ) ^ 2 / 2))) =
        ∫ τ in (0 : ℝ)..(-t), Real.exp (-(τ ^ 2 / 2)) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
    rw [← hcongr, h, intervalIntegral.integral_symm]
  rw [hneg]
  calc Real.sqrt (Real.exp 1) *
        (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2))) +
      Real.sqrt (Real.exp 1) *
        (Real.sqrt (Real.pi / 2) + -∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2)))
    _ = Real.sqrt (Real.exp 1) * (2 * Real.sqrt (Real.pi / 2)) := by ring
    _ = Real.sqrt (2 * Real.pi * Real.exp 1) := by
        rw [two_mul_sqrt_pi_div_two, ← Real.sqrt_mul (Real.exp_pos 1).le, mul_comm]

/-- Strict positivity `0 < Φ(t)`. -/
theorem zeroChainPhi_pos (t : ℝ) : 0 < zeroChainPhi t := by
  rw [zeroChainPhi_eq_mul_integral_Iic]; refine mul_pos (Real.sqrt_pos.2 (Real.exp_pos 1)) ?_
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(τ ^ 2 / 2))
  have hint : Integrable g volume := by
    rw [show g = fun τ ↦ Real.exp (-(1 / 2 : ℝ) * τ ^ 2) by ext τ; dsimp [g]; ring_nf]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hsub : Ioc (t - 1) t ⊆ Iic t := fun _ hτ ↦ hτ.2
  have hle : ∫ τ in Ioc (t - 1) t, g τ ≤ ∫ τ in Iic t, g τ :=
    setIntegral_mono_set hint.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  set c := Real.exp (-((|t| + 1) ^ 2 / 2))
  have hlow : ∀ τ ∈ Ioc (t - 1) t, c ≤ g τ := fun τ hτ ↦ by
    dsimp [c, g]
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
    have h1 : |τ| ≤ |t| + 1 :=
      abs_le.2 ⟨by linarith [neg_le_abs t, hτ.1], by linarith [le_abs_self t, hτ.2]⟩
    nlinarith [abs_nonneg τ, sq_abs τ]
  have hconst : ∫ _ in Ioc (t - 1) t, c ≤ ∫ τ in Ioc (t - 1) t, g τ :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint.integrableOn.mono_set hsub) measurableSet_Ioc hlow
  have hval : ∫ _ in Ioc (t - 1) t, c = c := by
    simp [Real.volume_real_Ioc_of_le (by linarith : t - 1 ≤ t)]
  linarith [Real.exp_pos (-((|t| + 1) ^ 2 / 2))]

/-- Strict upper bound `Φ(t) < √(2 * π * exp 1)`. -/
theorem zeroChainPhi_lt (t : ℝ) : zeroChainPhi t < Real.sqrt (2 * Real.pi * Real.exp 1) := by
  linarith [zeroChainPhi_add_neg t, zeroChainPhi_pos (-t)]

/-- Strict positivity `0 < Φ'(t)`. -/
theorem zeroChainPhiDeriv_pos (t : ℝ) : 0 < zeroChainPhiDeriv t := Real.exp_pos _

/-- Uniform upper bound `Φ'(t) ≤ √(exp 1)`. -/
theorem zeroChainPhiDeriv_le (t : ℝ) : zeroChainPhiDeriv t ≤ Real.sqrt (Real.exp 1) := by
  rw [zeroChainPhiDeriv_def, sqrt_exp_one_eq]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])

/-- On `[-1, 1]`, `1 ≤ Φ'(t)`. -/
theorem one_le_zeroChainPhiDeriv_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : 1 ≤ zeroChainPhiDeriv t := by
  rw [zeroChainPhiDeriv_def]
  simpa using Real.exp_le_exp.2 (show (0 : ℝ) ≤ (1 - t ^ 2) / 2 by nlinarith [abs_le.1 ht])

/-- On `(-1, 1)`, `1 < Φ'(t)` strictly. -/
theorem one_lt_zeroChainPhiDeriv_of_abs_lt {t : ℝ} (ht : |t| < 1) : 1 < zeroChainPhiDeriv t := by
  rw [zeroChainPhiDeriv_def]
  simpa using Real.exp_lt_exp.2 (show (0 : ℝ) < (1 - t ^ 2) / 2 by nlinarith [abs_lt.1 ht])

/-- Sharp uniform second-derivative bound `|Φ''(t)| ≤ 1`. -/
theorem abs_zeroChainPhiDeriv2_le (t : ℝ) : |zeroChainPhiDeriv2 t| ≤ 1 := by
  rw [zeroChainPhiDeriv2_def, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hsq : (|t| * Real.exp ((1 - t ^ 2) / 2)) ^ 2 ≤ 1 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul,
      show (2 : ℕ) * ((1 - t ^ 2) / 2) = 1 - t ^ 2 by push_cast; ring]
    have h1 : t ^ 2 ≤ Real.exp (t ^ 2 - 1) := by linarith [Real.add_one_le_exp (t ^ 2 - 1)]
    calc t ^ 2 * Real.exp (1 - t ^ 2)
      _ ≤ Real.exp (t ^ 2 - 1) * Real.exp (1 - t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [abs_nonneg t, Real.exp_pos ((1 - t ^ 2) / 2)]

end LinkFunctions

/-! ### Deterministic chain hard instance `F_T` and its gradient `∇ F_T` -/

section ChainFunction

/-- Absolute initial-gap constant `Δ₀ = 12` for `Optimization.zeroChainFn`. -/
def zeroChainDelta0 : ℝ := 12
theorem zeroChainDelta0_def : zeroChainDelta0 = 12 := rfl
/-- Absolute gradient Lipschitz constant `ℓ₁ = 152` for `Optimization.zeroChainFn`. -/
def zeroChainEll1 : ℝ := 152
theorem zeroChainEll1_def : zeroChainEll1 = 152 := rfl
/-- Absolute coordinatewise gradient bound `γ_∞ = 23` for `Optimization.zeroChainGrad`. -/
def zeroChainGammaInf : ℝ := 23
theorem zeroChainGammaInf_def : zeroChainGammaInf = 23 := rfl

/-- Predecessor coordinate `x_{i-1}` with boundary convention `x_0 = 1` when `i.val = 0`. -/
def zeroChainPrev {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) : ℝ :=
  if _ : i.val = 0 then 1 else x ⟨i.val - 1, by omega⟩
theorem zeroChainPrev_def {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainPrev x i = if _ : i.val = 0 then 1 else x ⟨i.val - 1, by omega⟩ := rfl
theorem zeroChainPrev_of_val_eq_zero {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) {i : Fin T}
    (hi : i.val = 0) : zeroChainPrev x i = 1 := by simp [zeroChainPrev_def, hi]
theorem zeroChainPrev_of_val_ne_zero {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) {i : Fin T}
    (hi : i.val ≠ 0) : zeroChainPrev x i = x ⟨i.val - 1, by omega⟩ := by
  simp [zeroChainPrev_def, hi]

/-- Deterministic nonconvex chain function `F_T : EuclideanSpace ℝ (Fin T) → ℝ` with `x_0 = 1`. -/
def zeroChainFn (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ i : Fin T, (zeroChainPsi (-zeroChainPrev x i) * zeroChainPhi (-x i) -
    zeroChainPsi (zeroChainPrev x i) * zeroChainPhi (x i))
theorem zeroChainFn_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainFn T x = ∑ i : Fin T, (zeroChainPsi (-zeroChainPrev x i) * zeroChainPhi (-x i) -
      zeroChainPsi (zeroChainPrev x i) * zeroChainPhi (x i)) := rfl
@[simp, grind =] theorem zeroChainFn_zero_dim (x : EuclideanSpace ℝ (Fin 0)) :
    zeroChainFn 0 x = 0 := by simp [zeroChainFn_def]

/-- Explicit decomposition of `zeroChainFn (n + 1)` into `-Ψ(1) Φ(x 0)` plus adjacent link terms. -/
theorem zeroChainFn_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    zeroChainFn (n + 1) x = -zeroChainPsi 1 * zeroChainPhi (x 0) +
      ∑ k : Fin n, (zeroChainPsi (-x k.castSucc) * zeroChainPhi (-x k.succ) -
        zeroChainPsi (x k.castSucc) * zeroChainPhi (x k.succ)) := by
  rw [zeroChainFn_def, Fin.sum_univ_succ]
  simp only [zeroChainPrev_def, Fin.val_zero, ↓reduceDIte, zeroChainPsi_neg_one, zero_mul,
    zero_sub, neg_mul, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; rfl

/-- Explicit Euclidean gradient `∇ F_T(x)` of `Optimization.zeroChainFn`. -/
def zeroChainGrad (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun i : Fin T ↦
    -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv (x i) - if h : i.val + 1 < T then
        zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0
theorem zeroChainGrad_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainGrad T x = WithLp.toLp 2 fun i : Fin T ↦
      -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i) - if h : i.val + 1 < T then
          zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
            zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0 := rfl
@[simp, grind =] theorem zeroChainGrad_apply (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainGrad T x i = -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv (x i) - if h : i.val + 1 < T then
        zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0 := rfl

/-- Explicit `i`-th Hessian row `∇(∇_i F_T)(x)` of `Optimization.zeroChainFn`, expressed in the
orthonormal standard basis `EuclideanSpace.single`. -/
def zeroChainHessRow (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    EuclideanSpace ℝ (Fin T) :=
  (if _ : i.val = 0 then 0
    else ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i)) • EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ)) +
    ((-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv2 (x i) + if hn : i.val + 1 < T then
          zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, hn⟩) -
            zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, hn⟩) else 0) •
      EuclideanSpace.single i (1 : ℝ)) +
    (if hn : i.val + 1 < T then ((zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
      zeroChainPhiDeriv (x ⟨i.val + 1, hn⟩)) •
        EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0)
theorem zeroChainHessRow_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainHessRow T x i =
      (if _ : i.val = 0 then 0
        else ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
            zeroChainPhiDeriv (x i)) •
          EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ)) +
        ((-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
            zeroChainPhiDeriv2 (x i) + if hn : i.val + 1 < T then
              zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, hn⟩) -
                zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, hn⟩) else 0) •
          EuclideanSpace.single i (1 : ℝ)) +
        (if hn : i.val + 1 < T then ((zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
          zeroChainPhiDeriv (x ⟨i.val + 1, hn⟩)) •
            EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0) := rfl

/-! #### Lower bound and optimality gap -/
private lemma neg_twelve_le_zeroChainFn (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    -zeroChainDelta0 * T ≤ zeroChainFn T x := by
  rw [zeroChainFn_def, zeroChainDelta0_def, show (-12 : ℝ) * T = ∑ _ : Fin T, (-12 : ℝ) by
    simp [mul_comm]]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : 0 ≤ zeroChainPsi (-zeroChainPrev x i) * zeroChainPhi (-x i) :=
    mul_nonneg (zeroChainPsi_nonneg _) (zeroChainPhi_pos _).le
  have h2 : zeroChainPsi (zeroChainPrev x i) * zeroChainPhi (x i) ≤
      Real.exp 1 * Real.sqrt (2 * Real.pi * Real.exp 1) :=
    mul_le_mul (zeroChainPsi_lt_exp_one _).le (zeroChainPhi_lt (x i)).le
      (zeroChainPhi_pos _).le (Real.exp_pos 1).le
  have hsq : (Real.exp 1 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 < 12 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 1 ^ 3 < 2.72 ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    nlinarith [Real.pi_pos, Real.pi_lt_d4, Real.exp_pos 1]
  nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (2 * Real.pi * Real.exp 1)]
private lemma zeroChainFn_zero_nonpos (T : ℕ) :
    zeroChainFn T (0 : EuclideanSpace ℝ (Fin T)) ≤ 0 := by
  rw [zeroChainFn_def]; refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : i.val = 0
  · simp only [zeroChainPrev_of_val_eq_zero _ hi, zeroChainPsi_neg_one, zero_mul, zeroChainPsi_one,
      one_mul, zero_sub, PiLp.zero_apply, neg_nonpos]; exact (zeroChainPhi_pos 0).le
  · simp [zeroChainPrev_of_val_ne_zero _ hi]

/-- The deterministic chain function `zeroChainFn T` is bounded below on `ℝ^T`. -/
theorem bddBelow_range_zeroChainFn (T : ℕ) : BddBelow (range (zeroChainFn T)) :=
  ⟨-zeroChainDelta0 * T, by rintro _ ⟨x, rfl⟩; exact neg_twelve_le_zeroChainFn T x⟩

/-- Pointwise optimality-gap bound `zeroChainFn T 0 - zeroChainFn T x ≤ 12 * T`. -/
theorem zeroChainFn_zero_sub_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainFn T 0 - zeroChainFn T x ≤ zeroChainDelta0 * T := by
  linarith [zeroChainFn_zero_nonpos T, neg_twelve_le_zeroChainFn T x]

/-- Initial optimality gap bound `zeroChainFn T 0 - sInf (range (zeroChainFn T)) ≤ 12 * T`. -/
theorem zeroChainFn_zero_sub_sInf_le (T : ℕ) :
    zeroChainFn T 0 - sInf (range (zeroChainFn T)) ≤ zeroChainDelta0 * T := by
  have hlow : zeroChainFn T 0 - zeroChainDelta0 * T ≤ sInf (range (zeroChainFn T)) :=
    le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; linarith [zeroChainFn_zero_sub_le T x])
  linarith

/-! #### Fréchet derivatives of `zeroChainFn` and `zeroChainGrad` -/
private lemma hasFDerivAt_coord {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv (by ext v; simp [PiLp.inner_apply])
private lemma hasFDerivAt_comp_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E → ℝ) {φ : ℝ → ℝ} {d : ℝ} {a' x : E}
    (hφ : HasDerivAt φ d (a x)) (ha : HasFDerivAt a (innerSL ℝ a') x) :
    HasFDerivAt (fun y ↦ φ (a y)) (innerSL ℝ (d • a')) x :=
  (hφ.comp_hasFDerivAt x ha).congr_fderiv (by ext v; simp)
private lemma hasFDerivAt_comp_neg_scalar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E → ℝ) {φ : ℝ → ℝ} {d : ℝ} {a' x : E}
    (hφ : HasDerivAt φ d (-a x)) (ha : HasFDerivAt a (innerSL ℝ a') x) :
    HasFDerivAt (fun y ↦ φ (-a y)) (innerSL ℝ ((-d) • a')) x :=
  hasFDerivAt_comp_scalar a
    (by simpa [Function.comp_def] using hφ.comp (a x) (hasDerivAt_neg (a x))) ha
private lemma hasFDerivAt_mul_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {f' g' x : E}
    (hf : HasFDerivAt f (innerSL ℝ f') x) (hg : HasFDerivAt g (innerSL ℝ g') x) :
    HasFDerivAt (fun y ↦ f y * g y) (innerSL ℝ (g x • f' + f x • g')) x :=
  (hf.fun_mul hg).congr_fderiv (by ext v; simp; ring)
private def prevVec {T : ℕ} (i : Fin T) : EuclideanSpace ℝ (Fin T) :=
  if _ : i.val = 0 then 0 else EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) 1
private lemma hasFDerivAt_prev {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainPrev y i)
      (innerSL ℝ (prevVec i)) x := by
  unfold zeroChainPrev prevVec; by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]; simpa using hasFDerivAt_const (1 : ℝ) x
  · simp only [hi, ↓reduceDIte]; exact hasFDerivAt_coord ⟨i.val - 1, by omega⟩ x
private lemma inner_single_one {T : ℕ} (i : Fin T) (v : EuclideanSpace ℝ (Fin T)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by rw [real_inner_comm]; simp [PiLp.inner_apply]
private lemma inner_prevVec {T : ℕ} (i : Fin T) (v : EuclideanSpace ℝ (Fin T)) :
    ⟪prevVec i, v⟫ = if _ : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩ := by
  unfold prevVec; split_ifs; exacts [inner_zero_left v, inner_single_one _ v]

/-- Global Fréchet derivative of `Optimization.zeroChainFn` with gradient `zeroChainGrad`. -/
theorem hasFDerivAt_zeroChainFn (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (zeroChainFn T) (innerSL ℝ (zeroChainGrad T x)) x := by
  have hterm : ∀ i : Fin T, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin T) ↦
        zeroChainPsi (-zeroChainPrev y i) * zeroChainPhi (-y i) -
          zeroChainPsi (zeroChainPrev y i) * zeroChainPhi (y i))
      (innerSL ℝ
        ((-(zeroChainPsiDeriv (-zeroChainPrev x i) * zeroChainPhi (-x i) +
              zeroChainPsiDeriv (zeroChainPrev x i) * zeroChainPhi (x i))) • prevVec i +
          (-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
            zeroChainPhiDeriv (x i)) • EuclideanSpace.single i (1 : ℝ))) x := fun i ↦ by
    have ha := hasFDerivAt_prev i x; have hb := hasFDerivAt_coord i x
    have h1 := hasFDerivAt_mul_innerSL
      (hasFDerivAt_comp_neg_scalar (fun y ↦ zeroChainPrev y i)
        (hasDerivAt_zeroChainPsi (-zeroChainPrev x i)) ha)
      (hasFDerivAt_comp_neg_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
        (hasDerivAt_zeroChainPhi (-x i)) hb)
    have h2 := hasFDerivAt_mul_innerSL
      (hasFDerivAt_comp_scalar (fun y ↦ zeroChainPrev y i)
        (hasDerivAt_zeroChainPsi (zeroChainPrev x i)) ha)
      (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
        (hasDerivAt_zeroChainPhi (x i)) hb)
    exact (h1.fun_sub h2).congr_fderiv (by ext v; simp [zeroChainPhiDeriv_neg]; ring)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  rw [show (fun y : EuclideanSpace ℝ (Fin T) ↦ ∑ i : Fin T,
    (zeroChainPsi (-zeroChainPrev y i) * zeroChainPhi (-y i) -
      zeroChainPsi (zeroChainPrev y i) * zeroChainPhi (y i))) = zeroChainFn T from rfl] at hsum
  refine hsum.congr_fderiv ?_; ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, inner_single_one, inner_prevVec, Finset.sum_add_distrib]
  have hs1 : ∀ (g : Fin T → ℝ),
      ∑ i : Fin T, g i * (if _ : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩) =
        ∑ j : Fin T, (if h : j.val + 1 < T then g ⟨j.val + 1, h⟩ else 0) * v j := by
    intro g; cases T with
    | zero => simp
    | succ n =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; rfl
  rw [hs1, ← Finset.sum_add_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, zeroChainGrad_apply]
  by_cases hj : j.val + 1 < T
  · have hp : zeroChainPrev x ⟨j.val + 1, hj⟩ = x j := by simp [zeroChainPrev_def]
    simp only [hj, ↓reduceDIte, hp]; ring
  · simp only [hj, ↓reduceDIte]; ring

/-- Global Fréchet derivative of the `i`-th gradient coordinate `y ↦ zeroChainGrad T y i`. -/
theorem hasFDerivAt_zeroChainGrad_coord (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainGrad T y i)
      (innerSL ℝ (zeroChainHessRow T x i)) x := by
  have ha := hasFDerivAt_prev i x; have hb := hasFDerivAt_coord i x
  have hpsi_sum : HasFDerivAt
      (fun y ↦ -(zeroChainPsi (-zeroChainPrev y i) + zeroChainPsi (zeroChainPrev y i)))
      (innerSL ℝ ((zeroChainPsiDeriv (-zeroChainPrev x i) -
        zeroChainPsiDeriv (zeroChainPrev x i)) • prevVec i)) x := by
    have h1 := hasFDerivAt_comp_neg_scalar (fun y ↦ zeroChainPrev y i)
      (hasDerivAt_zeroChainPsi (-zeroChainPrev x i)) ha
    have h2 := hasFDerivAt_comp_scalar (fun y ↦ zeroChainPrev y i)
      (hasDerivAt_zeroChainPsi (zeroChainPrev x i)) ha
    exact ((h1.fun_add h2).const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring) |>.congr_fderiv (by ext v; simp; ring)
  have hpart1 := hasFDerivAt_mul_innerSL hpsi_sum
    (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
      (hasDerivAt_zeroChainPhiDeriv (x i)) hb)
  have hpart2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin T) ↦ if h : i.val + 1 < T then
        zeroChainPsiDeriv (-y i) * zeroChainPhi (-y ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (y i) * zeroChainPhi (y ⟨i.val + 1, h⟩) else 0)
      (innerSL ℝ (if h : i.val + 1 < T then
        (-(zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) -
            zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩))) •
          EuclideanSpace.single i (1 : ℝ) +
          (-(zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
            zeroChainPhiDeriv (x ⟨i.val + 1, h⟩)) •
            EuclideanSpace.single (⟨i.val + 1, h⟩ : Fin T) (1 : ℝ) else 0)) x := by
    by_cases hn : i.val + 1 < T
    · simp only [hn, ↓reduceDIte]; set k : Fin T := ⟨i.val + 1, hn⟩
      have hc := hasFDerivAt_coord k x
      have hm1 := hasFDerivAt_mul_innerSL
        (hasFDerivAt_comp_neg_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
          (hasDerivAt_zeroChainPsiDeriv (-x i)) hb)
        (hasFDerivAt_comp_neg_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y k)
          (hasDerivAt_zeroChainPhi (-x k)) hc)
      have hm2 := hasFDerivAt_mul_innerSL
        (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
          (hasDerivAt_zeroChainPsiDeriv (x i)) hb)
        (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y k)
          (hasDerivAt_zeroChainPhi (x k)) hc)
      exact (hm1.fun_add hm2).congr_fderiv (by ext v; simp [zeroChainPhiDeriv_neg]; ring)
    · simp only [hn, ↓reduceDIte]; simpa using hasFDerivAt_const (0 : ℝ) x
  have hcomb := hpart1.fun_sub hpart2
  rw [show (fun y : EuclideanSpace ℝ (Fin T) ↦
    -(zeroChainPsi (-zeroChainPrev y i) + zeroChainPsi (zeroChainPrev y i)) *
      zeroChainPhiDeriv (y i) - if h : i.val + 1 < T then
        zeroChainPsiDeriv (-y i) * zeroChainPhi (-y ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (y i) * zeroChainPhi (y ⟨i.val + 1, h⟩) else 0) =
    fun y ↦ zeroChainGrad T y i from rfl] at hcomb
  refine hcomb.congr_fderiv ?_; ext v; rw [zeroChainHessRow_def]
  have hpv : ⟪if _ : i.val = 0 then (0 : EuclideanSpace ℝ (Fin T))
      else ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
          zeroChainPhiDeriv (x i)) •
        EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ), v⟫ =
      ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i)) * ⟪prevVec i, v⟫ := by
    rw [inner_prevVec]; split_ifs <;> simp [real_inner_smul_left, inner_single_one]
  by_cases hn : i.val + 1 < T <;>
    simp only [hn, ↓reduceDIte, sub_apply, innerSL_apply_apply, inner_add_left, hpv,
      real_inner_smul_left, inner_single_one, inner_zero_left, add_zero] <;> ring

/-- Global differentiability of `y ↦ zeroChainGrad T y i`. -/
theorem differentiable_zeroChainGrad_coord (T : ℕ) (i : Fin T) :
    Differentiable ℝ fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainGrad T y i :=
  fun x ↦ (hasFDerivAt_zeroChainGrad_coord T x i).differentiableAt

/-! #### Local and global Hessian bounds and smoothness -/
private lemma abs_offDiag_le (u v : ℝ) :
    |(zeroChainPsiDeriv (-u) - zeroChainPsiDeriv u) * zeroChainPhiDeriv v| ≤ Real.sqrt 54 := by
  have hsub : |zeroChainPsiDeriv (-u) - zeroChainPsiDeriv u| ≤ Real.sqrt (54 / Real.exp 1) := by
    by_cases hu : u ≤ 1 / 2
    · rw [zeroChainPsiDeriv_of_le_half hu, sub_zero, abs_of_nonneg (zeroChainPsiDeriv_nonneg _)]
      exact zeroChainPsiDeriv_le (-u)
    · rw [zeroChainPsiDeriv_of_le_half (by linarith), zero_sub, abs_neg,
        abs_of_nonneg (zeroChainPsiDeriv_nonneg _)]
      exact zeroChainPsiDeriv_le u
  rw [abs_mul, abs_of_pos (zeroChainPhiDeriv_pos v)]
  exact (mul_le_mul hsub (zeroChainPhiDeriv_le v) (zeroChainPhiDeriv_pos v).le
    (Real.sqrt_nonneg _)).trans_eq
    (by rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (Real.exp_pos 1).ne'])
private lemma abs_psiDeriv2_pair_le (u v : ℝ) :
    |zeroChainPsiDeriv2 (-u) * zeroChainPhi (-v) - zeroChainPsiDeriv2 u * zeroChainPhi v| ≤
      65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1) := by
  by_cases hu : u ≤ 1 / 2
  · rw [zeroChainPsiDeriv2_of_le_half hu, zero_mul, sub_zero, abs_mul,
      abs_of_pos (zeroChainPhi_pos (-v))]
    exact mul_le_mul (abs_zeroChainPsiDeriv2_le (-u)) (zeroChainPhi_lt (-v)).le
      (zeroChainPhi_pos _).le (by norm_num)
  · rw [zeroChainPsiDeriv2_of_le_half (by linarith), zero_mul, zero_sub, abs_neg, abs_mul,
      abs_of_pos (zeroChainPhi_pos v)]
    exact mul_le_mul (abs_zeroChainPsiDeriv2_le u) (zeroChainPhi_lt v).le
      (zeroChainPhi_pos _).le (by norm_num)
private lemma norm_single_one {T : ℕ} (i : Fin T) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]

/-- When `|x i| ≤ 1 / 2`, the Euclidean norm of `zeroChainHessRow T x i` is at most `79 / 10`. -/
theorem norm_zeroChainHessRow_le_of_abs_le_half {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hxi : |x i| ≤ 1 / 2) : ‖zeroChainHessRow T x i‖ ≤ 79 / 10 := by
  have hd1_p := zeroChainPsiDeriv_of_le_half (abs_le.1 hxi).2
  have hd1_n := zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hxi).1] : -x i ≤ 1 / 2)
  have hd2_p := zeroChainPsiDeriv2_of_le_half (abs_le.1 hxi).2
  have hd2_n := zeroChainPsiDeriv2_of_le_half (by linarith [(abs_le.1 hxi).1] : -x i ≤ 1 / 2)
  have hcDiag_sq : (-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv2 (x i)) ^ 2 ≤ Real.exp 1 ^ 2 := by
    have habs : |-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv2 (x i)| ≤ Real.exp 1 := by
      rw [abs_mul, abs_neg,
        abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _))]
      exact (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (abs_zeroChainPhiDeriv2_le _)
        (abs_nonneg _) (Real.exp_pos 1).le).trans_eq (mul_one _)
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
  have hcPrev_sq : (((zeroChainPsiDeriv (-zeroChainPrev x i) -
      zeroChainPsiDeriv (zeroChainPrev x i)) * zeroChainPhiDeriv (x i))) ^ 2 ≤ 54 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_offDiag_le (zeroChainPrev x i) (x i)) 2
    rwa [sq_abs, Real.sq_sqrt (by norm_num)] at this
  have hsq_bound : ‖zeroChainHessRow T x i‖ ^ 2 ≤ 54 + Real.exp 1 ^ 2 := by
    rw [zeroChainHessRow_def]
    have ht2 : (if hn : i.val + 1 < T then
        zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, hn⟩) -
          zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, hn⟩) else 0) = 0 := by
      split_ifs <;> simp [hd2_p, hd2_n]
    have ht3 : (if hn : i.val + 1 < T then
        ((zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
            zeroChainPhiDeriv (x ⟨i.val + 1, hn⟩)) •
          EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0) = 0 := by
      split_ifs <;> simp [hd1_p, hd1_n]
    rw [ht2, add_zero, ht3, add_zero]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, zero_add, norm_smul, Real.norm_eq_abs, norm_single_one,
        mul_one, sq_abs]
      linarith
    · simp only [hi0, ↓reduceDIte]
      set j0 : Fin T := ⟨i.val - 1, by omega⟩
      have hne : j0 ≠ i := by intro h; have := congr_arg Fin.val h; dsimp [j0] at this; omega
      have horth : ⟪((zeroChainPsiDeriv (-zeroChainPrev x i) -
          zeroChainPsiDeriv (zeroChainPrev x i)) * zeroChainPhiDeriv (x i)) •
            EuclideanSpace.single j0 (1 : ℝ),
          (-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
            zeroChainPhiDeriv2 (x i)) • EuclideanSpace.single i (1 : ℝ)⟫ = 0 := by
        simp [real_inner_smul_left, real_inner_smul_right, inner_single_one,
          EuclideanSpace.single, hne]
      rw [norm_add_sq_real, horth]
      simp only [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one, mul_zero, add_zero, sq_abs]
      linarith
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
  nlinarith [norm_nonneg (zeroChainHessRow T x i)]

/-- When `|x i| ≤ 1 / 2`, the Fréchet derivative of `y ↦ zeroChainGrad T y i` at `x` has operator
norm at most `79 / 10`. -/
theorem norm_fderiv_zeroChainGrad_coord_le_of_abs_le_half {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hxi : |x i| ≤ 1 / 2) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainGrad T y i) x‖ ≤ 79 / 10 := by
  rw [(hasFDerivAt_zeroChainGrad_coord T x i).fderiv]
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans
    (norm_zeroChainHessRow_le_of_abs_le_half hxi)
  simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm _ v
private lemma diag_plus_two_off_le :
    2 * Real.sqrt 54 + (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤
      zeroChainEll1 := by
  rw [zeroChainEll1_def]
  have h2sqrt54 : 2 * Real.sqrt 54 < 147 / 10 := by
    have hsq : (2 * Real.sqrt 54) ^ 2 < (147 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 54]
  have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h65 : 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1) < 13458 / 100 := by
    have hsq : (65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 < (13458 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_pos, Real.exp_pos 1]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi * Real.exp 1)]
  linarith
private lemma abs_zeroChainGrad_sub_le_tri {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |zeroChainGrad T x i - zeroChainGrad T y i| ≤
      Real.sqrt 54 * (if _ : i.val = 0 then 0 else |x ⟨i.val - 1, by omega⟩ -
          y ⟨i.val - 1, by omega⟩|) +
        (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) * |x i - y i| +
        Real.sqrt 54 * (if hn : i.val + 1 < T then
          |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0) := by
  let φ : ℝ → ℝ := fun s ↦ zeroChainGrad T (y + s • (x - y)) i
  set C := Real.sqrt 54 * (if _ : i.val = 0 then 0 else |x ⟨i.val - 1, by omega⟩ -
        y ⟨i.val - 1, by omega⟩|) +
      (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) * |x i - y i| +
      Real.sqrt 54 * (if hn : i.val + 1 < T then |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0)
  have hderiv : ∀ s : ℝ, HasDerivAt φ ⟪zeroChainHessRow T (y + s • (x - y)) i, x - y⟫ s :=
    fun s ↦ by
      have hseg : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) s := by
        simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
      simpa [φ, Function.comp_def] using
        (hasFDerivAt_zeroChainGrad_coord T (y + s • (x - y)) i).comp_hasDerivAt s hseg
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖⟪zeroChainHessRow T (y + s • (x - y)) i, x - y⟫‖ ≤ C := by
    intro s _; set z := y + s • (x - y)
    rw [Real.norm_eq_abs, zeroChainHessRow_def, inner_add_left, inner_add_left]
    have hp1 : |⟪if _ : i.val = 0 then (0 : EuclideanSpace ℝ (Fin T))
        else ((zeroChainPsiDeriv (-zeroChainPrev z i) - zeroChainPsiDeriv (zeroChainPrev z i)) *
            zeroChainPhiDeriv (z i)) •
          EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ), x - y⟫| ≤
        Real.sqrt 54 * (if _ : i.val = 0 then 0 else
          |x ⟨i.val - 1, by omega⟩ - y ⟨i.val - 1, by omega⟩|) := by
      split_ifs with hi0
      · simp
      · rw [real_inner_smul_left, inner_single_one, PiLp.sub_apply, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_offDiag_le _ _) (abs_nonneg _)
    have hp2 : |⟪(-(zeroChainPsi (-zeroChainPrev z i) + zeroChainPsi (zeroChainPrev z i)) *
          zeroChainPhiDeriv2 (z i) + if hn : i.val + 1 < T then
            zeroChainPsiDeriv2 (-z i) * zeroChainPhi (-z ⟨i.val + 1, hn⟩) -
              zeroChainPsiDeriv2 (z i) * zeroChainPhi (z ⟨i.val + 1, hn⟩) else 0) •
        EuclideanSpace.single i (1 : ℝ), x - y⟫| ≤
        (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) * |x i - y i| := by
      rw [real_inner_smul_left, inner_single_one, PiLp.sub_apply, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · rw [abs_mul, abs_neg,
          abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _))]
        exact (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (abs_zeroChainPhiDeriv2_le _)
          (abs_nonneg _) (Real.exp_pos 1).le).trans_eq (mul_one _)
      · split_ifs with hn
        · exact abs_psiDeriv2_pair_le (z i) (z ⟨i.val + 1, hn⟩)
        · rw [abs_zero]; positivity
    have hp3 : |⟪if hn : i.val + 1 < T then
        ((zeroChainPsiDeriv (-z i) - zeroChainPsiDeriv (z i)) *
            zeroChainPhiDeriv (z ⟨i.val + 1, hn⟩)) •
          EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0, x - y⟫| ≤
        Real.sqrt 54 * (if hn : i.val + 1 < T then
          |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0) := by
      split_ifs with hn
      · rw [real_inner_smul_left, inner_single_one, PiLp.sub_apply, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_offDiag_le _ _) (abs_nonneg _)
      · simp
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    exact add_le_add (add_le_add hp1 hp2) hp3
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h1 : φ 1 = zeroChainGrad T x i := by
    change zeroChainGrad T (y + (1 : ℝ) • (x - y)) i = _; rw [one_smul, add_sub_cancel]
  have h0 : φ 0 = zeroChainGrad T y i := by
    change zeroChainGrad T (y + (0 : ℝ) • (x - y)) i = _; rw [zero_smul, add_zero]
  rw [h1, h0] at hmvt; simpa [Real.norm_eq_abs] using hmvt
private lemma sum_shift_prev_le {T : ℕ} {f : Fin T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin T, (if _ : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩) ≤ ∑ i : Fin T, f i := by
  cases T with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have heq : (∑ k : Fin n, if _ : (k.succ).val = 0 then 0
        else f ⟨(k.succ).val - 1, by omega⟩) = ∑ k : Fin n, f k.castSucc :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_succ]; rfl
    rw [heq]; simp [hf (Fin.last n)]
private lemma sum_shift_next_le {T : ℕ} {f : Fin T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin T, (if hn : i.val + 1 < T then f ⟨i.val + 1, hn⟩ else 0) ≤ ∑ i : Fin T, f i := by
  cases T with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have heq : (∑ k : Fin n, if hn : (k.castSucc).val + 1 < n + 1 then
        f ⟨(k.castSucc).val + 1, hn⟩ else 0) = ∑ k : Fin n, f k.succ :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_castSucc]; rfl
    rw [heq]; simp [hf 0]

/-- Global $\ell_1$-Lipschitz continuity of `zeroChainGrad T` with constant `zeroChainEll1`. -/
theorem l1_lipschitz_zeroChainGrad (T : ℕ) (x y : EuclideanSpace ℝ (Fin T)) :
    ∑ i : Fin T, |zeroChainGrad T x i - zeroChainGrad T y i| ≤
      zeroChainEll1 * ∑ i : Fin T, |x i - y i| := by
  set M := Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ abs_zeroChainGrad_sub_le_tri x y i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hp := mul_le_mul_of_nonneg_left
    (sum_shift_prev_le (f := fun j ↦ |x j - y j|) fun _ ↦ abs_nonneg _) (Real.sqrt_nonneg 54)
  have hn := mul_le_mul_of_nonneg_left
    (sum_shift_next_le (f := fun j ↦ |x j - y j|) fun _ ↦ abs_nonneg _) (Real.sqrt_nonneg 54)
  have hS : 0 ≤ ∑ j : Fin T, |x j - y j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [diag_plus_two_off_le]

/-- Coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`) of `zeroChainFn T` with gradient
`zeroChainGrad T` and smoothness constant `zeroChainEll1 = 152`. -/
theorem hasLipschitzGrad_zeroChainFn (T : ℕ) :
    TauCeti.HasLipschitzGrad zeroChainEll1 (zeroChainFn T) (zeroChainGrad T) := by
  refine ⟨by rw [zeroChainEll1_def]; norm_num, hasFDerivAt_zeroChainFn T, fun x y ↦ ?_⟩
  set a := Real.sqrt 54; set b := Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg 54; have hb : 0 ≤ b := by positivity
  have hab : 2 * a + b ≤ zeroChainEll1 := diag_plus_two_off_le
  have hrow : ∀ i : Fin T, ((zeroChainGrad T x - zeroChainGrad T y) i) ^ 2 ≤
      zeroChainEll1 * (a * (if _ : i.val = 0 then 0 else (x ⟨i.val - 1, by omega⟩ -
          y ⟨i.val - 1, by omega⟩) ^ 2) + b * (x i - y i) ^ 2 +
        a * (if hn : i.val + 1 < T then (x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩) ^ 2 else 0)) := by
    intro i; rw [PiLp.sub_apply]
    set u := if _ : i.val = 0 then (0 : ℝ)
      else |x ⟨i.val - 1, by omega⟩ - y ⟨i.val - 1, by omega⟩|
    set v := |x i - y i|
    set w := if hn : i.val + 1 < T then |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0
    have h1 : (zeroChainGrad T x i - zeroChainGrad T y i) ^ 2 ≤ (a * u + b * v + a * w) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_zeroChainGrad_sub_le_tri x y i) 2
      rwa [sq_abs] at this
    have hcs : (a * u + b * v + a * w) ^ 2 ≤
        (2 * a + b) * (a * u ^ 2 + b * v ^ 2 + a * w ^ 2) := by
      have : 0 ≤ a ^ 2 * (u - w) ^ 2 + a * b * (u - v) ^ 2 + a * b * (w - v) ^ 2 := by positivity
      linarith
    have hu2 : u ^ 2 = if _ : i.val = 0 then 0 else (x ⟨i.val - 1, by omega⟩ -
        y ⟨i.val - 1, by omega⟩) ^ 2 := by dsimp [u]; split_ifs <;> simp [sq_abs]
    have hw2 : w ^ 2 = if hn : i.val + 1 < T then (x ⟨i.val + 1, hn⟩ -
        y ⟨i.val + 1, hn⟩) ^ 2 else 0 := by dsimp [w]; split_ifs <;> simp [sq_abs]
    rw [hu2, sq_abs, hw2] at hcs
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hab (by
      refine add_nonneg (add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb (sq_nonneg _)))
        (mul_nonneg ha ?_) <;> split_ifs <;> positivity)))
  have hnorm_sq : ‖zeroChainGrad T x - zeroChainGrad T y‖ ^ 2 ≤
      (zeroChainEll1 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hp := mul_le_mul_of_nonneg_left
      (sum_shift_prev_le (f := fun j ↦ (x j - y j) ^ 2) fun _ ↦ sq_nonneg _) ha
    have hn := mul_le_mul_of_nonneg_left
      (sum_shift_next_le (f := fun j ↦ (x j - y j) ^ 2) fun _ ↦ sq_nonneg _) ha
    have hS : 0 ≤ ∑ j : Fin T, (x j - y j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmid : a * ∑ i : Fin T, (if _ : i.val = 0 then 0 else
          (x ⟨i.val - 1, by omega⟩ - y ⟨i.val - 1, by omega⟩) ^ 2) +
        b * ∑ i : Fin T, (x i - y i) ^ 2 +
        a * ∑ i : Fin T, (if hn : i.val + 1 < T then
          (x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩) ^ 2 else 0) ≤
        zeroChainEll1 * ∑ j : Fin T, (x j - y j) ^ 2 := by nlinarith
    rw [show ∑ j : Fin T, ((x - y) j) ^ 2 = ∑ j : Fin T, (x j - y j) ^ 2 by simp]
    exact hsum.trans ((mul_le_mul_of_nonneg_left hmid
      (by rw [zeroChainEll1_def]; norm_num)).trans_eq (by ring))
  have hnonneg_rhs : 0 ≤ zeroChainEll1 * ‖x - y‖ := by rw [zeroChainEll1_def]; positivity
  nlinarith [norm_nonneg (zeroChainGrad T x - zeroChainGrad T y)]

/-! #### Uniform and local gradient magnitude bounds -/

/-- Local coordinate gradient bound: when `|x i| ≤ 1 / 2`,
`|zeroChainGrad T x i| ≤ exp (3 / 2)`. -/
theorem abs_zeroChainGrad_le_of_abs_le_half {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hxi : |x i| ≤ 1 / 2) : |zeroChainGrad T x i| ≤ Real.exp (3 / 2) := by
  rw [zeroChainGrad_apply]
  have hp := zeroChainPsiDeriv_of_le_half (abs_le.1 hxi).2
  have hn := zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hxi).1] : -x i ≤ 1 / 2)
  have htail0 : (if h : i.val + 1 < T then
      zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
        zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0) = 0 := by
    split_ifs <;> simp [hp, hn]
  rw [htail0, sub_zero, abs_mul, abs_neg,
    abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _)),
    abs_of_pos (zeroChainPhiDeriv_pos (x i))]
  exact (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (zeroChainPhiDeriv_le (x i))
    (zeroChainPhiDeriv_pos _).le (Real.exp_pos 1).le).trans_eq
    (by rw [sqrt_exp_one_eq, ← Real.exp_add]; norm_num)

/-- Uniform $\ell_\infty$ gradient bound `|zeroChainGrad T x i| ≤ 23`. -/
theorem abs_zeroChainGrad_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |zeroChainGrad T x i| ≤ zeroChainGammaInf := by
  rw [zeroChainGrad_apply, zeroChainGammaInf_def]
  have h1 : |-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv (x i)| ≤ 9 / 2 := by
    rw [abs_mul, abs_neg,
      abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _)),
      abs_of_pos (zeroChainPhiDeriv_pos (x i))]
    have hprod : (zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i) ≤ Real.exp (3 / 2) :=
      (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (zeroChainPhiDeriv_le (x i))
        (zeroChainPhiDeriv_pos _).le (Real.exp_pos 1).le).trans_eq
        (by rw [sqrt_exp_one_eq, ← Real.exp_add]; norm_num)
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (3 / 2) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) by push_cast; ring,
        Real.exp_nat_mul]
      linarith [pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : 3 ≠ 0)]
    nlinarith [Real.exp_pos (3 / 2)]
  have h2 : |if h : i.val + 1 < T then
      zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
        zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0| ≤ 37 / 2 := by
    split_ifs with h
    · set v := x ⟨i.val + 1, h⟩
      have hcancel : Real.sqrt (54 / Real.exp 1) * Real.sqrt (2 * Real.pi * Real.exp 1) =
          Real.sqrt (108 * Real.pi) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [(Real.exp_pos 1).ne']; ring
      have hpair : zeroChainPsiDeriv (-x i) * zeroChainPhi (-v) +
          zeroChainPsiDeriv (x i) * zeroChainPhi v ≤ Real.sqrt (108 * Real.pi) := by
        by_cases hx : x i ≤ 1 / 2
        · rw [zeroChainPsiDeriv_of_le_half hx, zero_mul, add_zero, ← hcancel]
          exact mul_le_mul (zeroChainPsiDeriv_le (-x i)) (zeroChainPhi_lt (-v)).le
            (zeroChainPhi_pos _).le (Real.sqrt_nonneg _)
        · rw [zeroChainPsiDeriv_of_le_half (by linarith), zero_mul, zero_add, ← hcancel]
          exact mul_le_mul (zeroChainPsiDeriv_le (x i)) (zeroChainPhi_lt v).le
            (zeroChainPhi_pos _).le (Real.sqrt_nonneg _)
      rw [abs_of_nonneg (add_nonneg
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le))]
      have hsq : Real.sqrt (108 * Real.pi) ^ 2 < (37 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith [Real.pi_lt_d4]
      nlinarith [Real.sqrt_nonneg (108 * Real.pi)]
    · rw [abs_zero]; norm_num
  linarith [abs_sub (-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv (x i))
    (if h : i.val + 1 < T then
      zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
        zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0)]

/-! #### Zero-chain progress bounds and large-gradient lower bounds -/

/-- Every gradient coordinate strictly beyond `zeroChainProg (1 / 2) x + 1` vanishes. -/
theorem zeroChainGrad_eq_zero_of_coordProg_half_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : zeroChainProg (1 / 2) x + 1 ≤ i.val) : zeroChainGrad T x i = 0 := by
  rw [zeroChainGrad_apply, zeroChainPrev_of_val_ne_zero x (by omega)]
  have hprev : |x ⟨i.val - 1, by omega⟩| ≤ 1 / 2 :=
    abs_le_of_zeroChainProg_le (show zeroChainProg (1 / 2) x ≤
      (⟨i.val - 1, by omega⟩ : Fin T).val by
      dsimp; omega)
  have hcur : |x i| ≤ 1 / 2 := abs_le_of_zeroChainProg_le (by omega)
  rw [zeroChainPsi_of_le_half (abs_le.1 hprev).2,
    zeroChainPsi_of_le_half (by linarith [(abs_le.1 hprev).1]),
    zeroChainPsiDeriv_of_le_half (abs_le.1 hcur).2,
    zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hcur).1])]
  split_ifs <;> ring

/-- Every Hessian row strictly beyond `zeroChainProg (1 / 2) x + 1` vanishes identically. -/
theorem zeroChainHessRow_eq_zero_of_coordProg_half_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : zeroChainProg (1 / 2) x + 1 ≤ i.val) : zeroChainHessRow T x i = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  rw [zeroChainHessRow_def, zeroChainPrev_of_val_ne_zero x hi0]
  have hprev : |x ⟨i.val - 1, by omega⟩| ≤ 1 / 2 :=
    abs_le_of_zeroChainProg_le (show zeroChainProg (1 / 2) x ≤
      (⟨i.val - 1, by omega⟩ : Fin T).val by
      dsimp; omega)
  have hcur : |x i| ≤ 1 / 2 := abs_le_of_zeroChainProg_le (by omega)
  rw [zeroChainPsi_of_le_half (abs_le.1 hprev).2,
    zeroChainPsi_of_le_half (by linarith [(abs_le.1 hprev).1]),
    zeroChainPsiDeriv_of_le_half (abs_le.1 hprev).2,
    zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hprev).1]),
    zeroChainPsiDeriv_of_le_half (abs_le.1 hcur).2,
    zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hcur).1]),
    zeroChainPsiDeriv2_of_le_half (abs_le.1 hcur).2,
    zeroChainPsiDeriv2_of_le_half (by linarith [(abs_le.1 hcur).1])]
  by_cases hn : i.val + 1 < T <;> simp [hi0, hn]

/-- Strong zero-chain bound `zeroChainProg 0 (zeroChainGrad T x) ≤ zeroChainProg (1 / 2) x + 1`. -/
theorem coordProg_zeroChainGrad_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg 0 (zeroChainGrad T x) ≤ zeroChainProg (1 / 2) x + 1 := by
  rw [zeroChainProg_def]; refine Finset.max'_le _ _ _ fun k hk ↦ ?_
  rcases Finset.mem_insert.1 hk with rfl | hk'
  · exact Nat.zero_le _
  · rcases Finset.mem_image.1 hk' with ⟨i, hi, rfl⟩
    have hpos : 0 < |zeroChainGrad T x i| := (Finset.mem_filter.1 hi).2
    by_contra hlt; rw [zeroChainGrad_eq_zero_of_coordProg_half_lt (by omega), abs_zero] at hpos
    exact lt_irrefl 0 hpos

/-- The deterministic chain gradient `zeroChainGrad T` is a first-order zero-chain. -/
theorem isFirstOrderZeroChain_zeroChainGrad (T : ℕ) :
    IsFirstOrderZeroChain (zeroChainGrad T) := fun x ↦
  (coordProg_zeroChainGrad_le T x).trans
    (Nat.add_le_add_right (zeroChainProg_antitone x (by norm_num : (0 : ℝ) ≤ 1 / 2)) 1)
private lemma abs_zeroChainGrad_eq {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |zeroChainGrad T x i| =
      (zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i) + if h : i.val + 1 < T then
          zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
            zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0 := by
  rw [zeroChainGrad_apply]
  set A := (zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
    zeroChainPhiDeriv (x i)
  set B := if h : i.val + 1 < T then
      zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
        zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0
  have hA : 0 ≤ A := mul_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _))
    (zeroChainPhiDeriv_pos _).le
  have hB : 0 ≤ B := by
    dsimp [B]; split_ifs
    · exact add_nonneg (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
    · exact le_rfl
  rw [show -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
    zeroChainPhiDeriv (x i) - B = -(A + B) by dsimp [A]; ring,
    abs_neg, abs_of_nonneg (add_nonneg hA hB)]
private lemma abs_coord_le_norm {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i), norm_nonneg v]
private lemma one_lt_psi_sum_of_one_lt_abs {u : ℝ} (hu : 1 < |u|) :
    1 < zeroChainPsi (-u) + zeroChainPsi u := by
  rcases lt_abs.1 hu with hgt | hlt
  · linarith [zeroChainPsi_nonneg (-u), one_lt_zeroChainPsi_of_one_lt hgt]
  · linarith [zeroChainPsi_nonneg u, one_lt_zeroChainPsi_of_one_lt (show 1 < -u by linarith)]

/-- When `zeroChainProg 1 x < T`, the gradient coordinate at `zeroChainProg 1 x` has magnitude `≥
1`. -/
theorem one_le_abs_zeroChainGrad_of_coordProg_one_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainProg 1 x < T) : 1 ≤ |zeroChainGrad T x ⟨zeroChainProg 1 x, h⟩| := by
  set j : Fin T := ⟨zeroChainProg 1 x, h⟩; rw [abs_zeroChainGrad_eq]
  have hphi : 1 ≤ zeroChainPhiDeriv (x j) :=
    one_le_zeroChainPhiDeriv_of_abs_le (abs_le_of_zeroChainProg_le (le_refl (zeroChainProg 1 x)))
  have hpsi : 1 ≤ zeroChainPsi (-zeroChainPrev x j) + zeroChainPsi (zeroChainPrev x j) := by
    by_cases hj0 : j.val = 0
    · simp [zeroChainPrev_of_val_eq_zero x hj0]
    · rw [zeroChainPrev_of_val_ne_zero x hj0]
      exact (one_lt_psi_sum_of_one_lt_abs (lt_abs_zeroChainProg_sub_one (Nat.pos_of_ne_zero
          hj0))).le
  have htail : 0 ≤ (if hn : j.val + 1 < T then
      zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.val + 1, hn⟩) +
        zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.val + 1, hn⟩) else 0) := by
    split_ifs
    · exact add_nonneg (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
    · exact le_rfl
  nlinarith

/-- When `zeroChainProg 1 x < T`, the Euclidean gradient norm satisfies `1 ≤ ‖zeroChainGrad T x‖`.
-/
theorem one_le_norm_zeroChainGrad_of_coordProg_one_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainProg 1 x < T) : 1 ≤ ‖zeroChainGrad T x‖ :=
  (one_le_abs_zeroChainGrad_of_coordProg_one_lt h).trans
    (abs_coord_le_norm (zeroChainGrad T x) ⟨zeroChainProg 1 x, h⟩)

/-- For any threshold `α < 1`, if `zeroChainProg α x < T`, then `zeroChainProg 1 x < T` and the
gradient
coordinate at `zeroChainProg 1 x` has magnitude strictly greater than `1`. -/
theorem one_lt_abs_zeroChainGrad_of_coordProg_lt {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (hα : α < 1) (h : zeroChainProg α x < T) :
    1 < |zeroChainGrad T x ⟨zeroChainProg 1 x, (zeroChainProg_antitone x hα.le).trans_lt h⟩| := by
  have hj_lt : zeroChainProg 1 x < T := (zeroChainProg_antitone x hα.le).trans_lt h
  set j : Fin T := ⟨zeroChainProg 1 x, hj_lt⟩; rw [abs_zeroChainGrad_eq]
  set B := if hn : j.val + 1 < T then
      zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.val + 1, hn⟩) +
        zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.val + 1, hn⟩) else 0
  have hB : 0 ≤ B := by
    dsimp [B]; split_ifs
    · exact add_nonneg (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
    · exact le_rfl
  have hxj : |x j| ≤ 1 := abs_le_of_zeroChainProg_le (le_refl (zeroChainProg 1 x))
  have hphi : 1 ≤ zeroChainPhiDeriv (x j) := one_le_zeroChainPhiDeriv_of_abs_le hxj
  by_cases hj0 : j.val = 0
  · rw [zeroChainPrev_of_val_eq_zero x hj0, zeroChainPsi_neg_one, zeroChainPsi_one, zero_add,
      one_mul]
    rcases hxj.lt_or_eq with hxj_lt | hxj_eq
    · linarith [one_lt_zeroChainPhiDeriv_of_abs_lt hxj_lt]
    · have hprog_pos : 0 < zeroChainProg α x := by
        have hlt := lt_zeroChainProg_of_lt_abs (α := α) (x := x) (i := j) (by linarith)
        rwa [hj0] at hlt
      have hn : j.val + 1 < T := by omega
      have hB_pos : 0 < B := by
        rw [show B = zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.val + 1, hn⟩) +
          zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.val + 1, hn⟩) by simp [B, hn]]
        have hd1 : zeroChainPsiDeriv 1 = 4 := by
          rw [zeroChainPsiDeriv_of_half_lt (by norm_num)]; norm_num
        rcases eq_or_eq_neg_of_abs_eq hxj_eq with hx1 | hx1 <;> [rw [hx1, hd1];
          rw [hx1, neg_neg, hd1]] <;>
          linarith [zeroChainPhi_pos (x ⟨j.val + 1, hn⟩), zeroChainPhi_pos (-x ⟨j.val + 1, hn⟩),
            mul_nonneg (zeroChainPsiDeriv_nonneg (-1)) (zeroChainPhi_pos (-x ⟨j.val + 1, hn⟩)).le,
            mul_nonneg (zeroChainPsiDeriv_nonneg (-1)) (zeroChainPhi_pos (x ⟨j.val + 1, hn⟩)).le]
      linarith
  · rw [zeroChainPrev_of_val_ne_zero x hj0]
    have hpsi_gt :=
      one_lt_psi_sum_of_one_lt_abs (lt_abs_zeroChainProg_sub_one (Nat.pos_of_ne_zero hj0))
    nlinarith

/-- For any threshold `α < 1`, if `zeroChainProg α x < T`, then `1 < ‖zeroChainGrad T x‖`
strictly. -/
theorem one_lt_norm_zeroChainGrad_of_coordProg_lt {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (hα : α < 1) (h : zeroChainProg α x < T) : 1 < ‖zeroChainGrad T x‖ :=
  (one_lt_abs_zeroChainGrad_of_coordProg_lt hα h).trans_le
    (abs_coord_le_norm (zeroChainGrad T x)
      ⟨zeroChainProg 1 x, (zeroChainProg_antitone x hα.le).trans_lt h⟩)

/-- Whenever `zeroChainProg 0 x < T`, `1 < ‖zeroChainGrad T x‖` strictly. -/
theorem one_lt_norm_zeroChainGrad_of_coordProg_zero_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainProg 0 x < T) : 1 < ‖zeroChainGrad T x‖ :=
  one_lt_norm_zeroChainGrad_of_coordProg_lt (by norm_num : (0 : ℝ) < 1) h

/-! #### Boundary sharpness witnesses -/

/-- Sharpness at `α = 1`: for `T = 1` and `x = (1)`, `zeroChainProg 1 x = 0 < 1`, while
`zeroChainGrad 1 x 0 = -1` and `‖zeroChainGrad 1 x‖ = 1`. -/
theorem zeroChainGrad_fin1_one_eq :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    zeroChainProg 1 x = 0 ∧ zeroChainGrad 1 x 0 = -1 ∧ ‖zeroChainGrad 1 x‖ = 1 := by
  intro x
  have hprog : zeroChainProg 1 x = 0 := zeroChainProg_eq_zero_of_forall_abs_le fun _ ↦ by simp [x]
  have hgrad : zeroChainGrad 1 x 0 = -1 := by simp [zeroChainGrad_apply, zeroChainPrev_def, x]
  have hsq : ‖zeroChainGrad 1 x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, hgrad]; norm_num
  exact ⟨hprog, hgrad, by nlinarith [norm_nonneg (zeroChainGrad 1 x)]⟩

/-- Sharpness of active coordinate `zeroChainProg 1 x`: for `T = 3` and `x = (1 / 10, 1 / 10, 0)`,
`zeroChainProg 1 x = 0 < 3` and `zeroChainProg 0 x = 2 < 3`, yet `zeroChainGrad 3 x 2 = 0`. -/
theorem zeroChainGrad_fin3_counterexample :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 10, 1 / 10, 0]
    zeroChainProg 1 x = 0 ∧ zeroChainProg 0 x = 2 ∧ zeroChainGrad 3 x 2 = 0 ∧
      1 < |zeroChainGrad 3 x 0| := by
  intro x
  have hprog1 : zeroChainProg 1 x = 0 :=
    zeroChainProg_eq_zero_of_forall_abs_le fun i ↦ by fin_cases i <;> simp [x] <;> norm_num
  have hprog_half : zeroChainProg (1 / 2) x = 0 :=
    zeroChainProg_eq_zero_of_forall_abs_le fun i ↦ by fin_cases i <;> simp [x] <;> norm_num
  have hprog0 : zeroChainProg 0 x = 2 := by
    apply le_antisymm
    · rw [zeroChainProg_def]; refine Finset.max'_le _ _ _ fun k hk ↦ ?_
      rcases Finset.mem_insert.1 hk with rfl | hk'
      · omega
      · rcases Finset.mem_image.1 hk' with ⟨i, hi, rfl⟩
        have hgt := (Finset.mem_filter.1 hi).2
        fin_cases i <;> [decide; decide; simp [x] at hgt]
    · exact lt_zeroChainProg_of_lt_abs (i := (1 : Fin 3)) (by simp [x])
  exact ⟨hprog1, hprog0, zeroChainGrad_eq_zero_of_coordProg_half_lt (by rw [hprog_half]; decide),
    by simpa [hprog1] using (one_lt_abs_zeroChainGrad_of_coordProg_lt (x := x)
      (by norm_num : (0 : ℝ) < 1) (by rw [hprog0]; decide))⟩
end ChainFunction
end Optimization

end
