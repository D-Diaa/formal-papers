/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Schur Multiplier Algebras, Hilbert–Schmidt Criteria, and Composition Operators

Develops operator theory and Banach algebra structure on `Complex.WeightedHardySpace w`
($H^2(w)$):

1. **Schur convolution condition and multiplier algebra**: defines `Complex.IsSchurWeight w C`
   ($\sup_n \sum_{k=0}^n w_n / (w_k w_{n-k}) \le C$), constructs the bounded pointwise product
   `Complex.WeightedHardySpace.mul` with `‖mul hS f g‖ ≤ √C * ‖f‖ * ‖g‖`, multiplier
   operators `Complex.WeightedHardySpace.mulOp`, the adjoint action on reproducing kernels,
   uniform/Hilbert-norm lower bounds, automatic summability $\sum_{n=0}^\infty w_n^{-1} \le C$,
   closed-graph boundedness `mulOpOfMapsTo`, and the multiplier equivalence `multiplier_tfae`.
2. **Schur witnesses and Hardy counterexample**: shows that $w_n = (n + 1)^2$ satisfies
   `IsSchurWeight _ 8`, that the constant-$1$ Hardy weight fails `IsSchurWeight`, and that
   `Complex.DiskHardySpace 2` ($H^2(\mathbb{D})$) is not closed under pointwise multiplication
   using `(1 - z) ^ (-1 / 4)`.
3. **Hilbert–Schmidt and complex symmetric weighted composition operators**: characterizes
   `ContinuousLinearMap.IsHilbertSchmidt` and `hilbertSchmidtNorm ^ 2` via monomial norms,
   constructs bounded weighted composition operators `weightedCompOp` via the sequential closed
   graph theorem, characterizes their adjoints on reproducing kernels, Hilbert–Schmidt membership,
   and `schwarzConj`-symmetry via the kernel equation, and establishes `schwarzConj`-symmetry,
   Hilbert–Schmidt norm `(1 - ‖a‖ ^ 2)⁻¹`, and the dilation rigidity converse for composition
   operators.

## Main declarations

* `Complex.IsSchurWeight`, `Complex.isSchurWeight_def`, `Complex.isSchurWeight_iff`,
  `Complex.IsSchurWeight.pos`, `Complex.IsSchurWeight.nonneg`,
  `Complex.IsSchurWeight.const_pos`, `Complex.IsSchurWeight.inv_zero_le`:
  Schur convolution condition and basic bounds.
* `Complex.WeightedHardySpace.mul`, `Complex.WeightedHardySpace.mul_apply`,
  `Complex.WeightedHardySpace.coeff_mul`, `Complex.WeightedHardySpace.norm_mul_le`,
  `Complex.WeightedHardySpace.mul_comm`, `Complex.WeightedHardySpace.mul_assoc`,
  `Complex.WeightedHardySpace.mul_monomial_zero`,
  `Complex.WeightedHardySpace.monomial_zero_mul`, `Complex.WeightedHardySpace.mul_add`,
  `Complex.WeightedHardySpace.add_mul`, `Complex.WeightedHardySpace.smul_mul`,
  `Complex.WeightedHardySpace.mul_smul`:
  commutative unital algebra multiplication on `WeightedHardySpace w`.
* `Complex.WeightedHardySpace.mulOp`, `Complex.WeightedHardySpace.mulOp_apply`,
  `Complex.WeightedHardySpace.norm_mulOp_le`,
  `Complex.WeightedHardySpace.adjoint_mulOp_reproducingKernel`,
  `Complex.WeightedHardySpace.norm_apply_le_norm_mulOp`,
  `Complex.WeightedHardySpace.inv_sqrt_mul_norm_le_norm_mulOp`,
  `Complex.WeightedHardySpace.mulOp_monomial_zero`, `Complex.WeightedHardySpace.mulOp_mul`,
  `Complex.WeightedHardySpace.summable_inv_of_isSchurWeight`,
  `Complex.WeightedHardySpace.tsum_inv_le_of_isSchurWeight`,
  `Complex.WeightedHardySpace.mulOpOfMapsTo`,
  `Complex.WeightedHardySpace.multiplier_tfae`:
  multiplier operators, norm bounds, inverse-weight summability, and multiplier TFAE.
* `Complex.isSchurWeight_sq_add_one`, `Complex.not_isSchurWeight_const_one`,
  `Complex.DiskHardySpace.not_algebra_witness`:
  positive Schur weight witness $w_n = (n + 1)^2$ and $H^2(\mathbb{D})$ non-algebra witness.
* `Complex.WeightedHardySpace.hilbertSchmidtEnergy_hilbertBasis`,
  `Complex.WeightedHardySpace.isHilbertSchmidt_iff_summable_inv_mul_norm_sq`,
  `Complex.WeightedHardySpace.hilbertSchmidtNorm_sq_eq_tsum`,
  `Complex.WeightedHardySpace.weightedCompOp`,
  `Complex.WeightedHardySpace.weightedCompOp_apply_of_mem`,
  `Complex.WeightedHardySpace.weightedCompOp_apply_of_notMem`,
  `Complex.WeightedHardySpace.adjoint_weightedCompOp_reproducingKernel`,
  `Complex.WeightedHardySpace.isHilbertSchmidt_weightedCompOp_iff`,
  `Complex.WeightedHardySpace.isCSymmetric_schwarzConj_weightedCompOp_iff`:
  Hilbert–Schmidt characterization and weighted composition operators.
* `Complex.WeightedHardySpace.dilationCompOp`,
  `Complex.WeightedHardySpace.dilationCompOp_apply_of_mem`,
  `Complex.WeightedHardySpace.coeff_dilationCompOp`,
  `Complex.WeightedHardySpace.norm_dilationCompOp_le`,
  `Complex.WeightedHardySpace.isCSymmetric_schwarzConj_dilationCompOp`,
  `Complex.WeightedHardySpace.isHilbertSchmidt_dilationCompOp_of_norm_lt_one`,
  `Complex.WeightedHardySpace.hilbertSchmidtNorm_sq_dilationCompOp`,
  `Complex.WeightedHardySpace.not_isHilbertSchmidt_dilationCompOp_of_norm_eq_one`,
  `Complex.WeightedHardySpace.eq_mul_id_of_isCSymmetric_compOp`:
  dilation composition operators, exact Hilbert–Schmidt norms, and `schwarzConj`-symmetry
  rigidity.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open PaperLib
open scoped ENNReal InnerProductSpace

namespace Complex

/-! ### Schur Convolution Condition -/

section SchurWeight

/-- A positive weight sequence `w : ℕ → ℝ` satisfies the Schur (Shields–Wallen) convolution
condition with constant `C > 0` if `∑ k ∈ Finset.range (n + 1), w n / (w k * w (n - k)) ≤ C` for
every `n : ℕ`. -/
def IsSchurWeight (w : ℕ → ℝ) (C : ℝ) : Prop :=
  (∀ n : ℕ, 0 < w n) ∧ 0 < C ∧
    ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), w n / (w k * w (n - k))) ≤ C

/-- Definitional expansion of `Complex.IsSchurWeight`. -/
theorem isSchurWeight_def (w : ℕ → ℝ) (C : ℝ) :
    IsSchurWeight w C = ((∀ n : ℕ, 0 < w n) ∧ 0 < C ∧
      ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), w n / (w k * w (n - k))) ≤ C) :=
  rfl

/-- Characterization of `Complex.IsSchurWeight`. -/
@[simp, grind =]
theorem isSchurWeight_iff (w : ℕ → ℝ) (C : ℝ) :
    IsSchurWeight w C ↔ (∀ n : ℕ, 0 < w n) ∧ 0 < C ∧
      ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), w n / (w k * w (n - k))) ≤ C :=
  Iff.rfl

/-- Every entry of a Schur weight is strictly positive. -/
theorem IsSchurWeight.pos {w : ℕ → ℝ} {C : ℝ} (hS : IsSchurWeight w C) (n : ℕ) : 0 < w n :=
  hS.1 n

/-- Every entry of a Schur weight is nonnegative. -/
theorem IsSchurWeight.nonneg {w : ℕ → ℝ} {C : ℝ} (hS : IsSchurWeight w C) (n : ℕ) : 0 ≤ w n :=
  (hS.pos n).le

/-- The Schur constant `C` of `IsSchurWeight w C` is strictly positive. -/
theorem IsSchurWeight.const_pos {w : ℕ → ℝ} {C : ℝ} (hS : IsSchurWeight w C) : 0 < C :=
  hS.2.1

/-- Setting `n = 0` in the Schur convolution condition yields `(w 0)⁻¹ ≤ C`. -/
theorem IsSchurWeight.inv_zero_le {w : ℕ → ℝ} {C : ℝ} (hS : IsSchurWeight w C) :
    (w 0)⁻¹ ≤ C := by
  have h0 := hS.2.2 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero] at h0
  rwa [div_mul_cancel_left₀ (hS.pos 0).ne'] at h0

end SchurWeight

namespace WeightedHardySpace

/-! ### Closed-Graph Helper for Weighted Composition and Multiplier Maps -/

section ClosedGraphHelper

private lemma seqClosedGraph_weightedComp {w : ℕ → ℝ} [IsDiscWeight w]
    (ψ φ : ℂ → ℂ) (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (L : WeightedHardySpace w →ₗ[ℂ] WeightedHardySpace w)
    (hL : ∀ f : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, L f z = ψ z * f (φ z)) :
    ∀ (u : ℕ → WeightedHardySpace w) (f g : WeightedHardySpace w),
      Tendsto u atTop (𝓝 f) → Tendsto (L ∘ u) atTop (𝓝 g) → g = L f := by
  intro u f g hu hLu
  refine ext fun z hz ↦ ?_
  have hlim_lhs : Tendsto (fun n : ℕ ↦ L (u n) z) atTop (𝓝 (g z)) := by
    simpa only [Function.comp_def, evalCLM_apply] using
      ((evalCLM w hz).continuous.tendsto g).comp hLu
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ψ z * u n (φ z)) atTop (𝓝 (ψ z * f (φ z))) :=
    tendsto_const_nhds.mul
      (by simpa only [Function.comp_def, evalCLM_apply] using
        ((evalCLM w (hφ hz)).continuous.tendsto f).comp hu)
  have hlim_eq : (fun n : ℕ ↦ L (u n) z) = fun n : ℕ ↦ ψ z * u n (φ z) :=
    funext fun n ↦ hL (u n) z hz
  rw [hlim_eq] at hlim_lhs
  exact (tendsto_nhds_unique hlim_lhs hlim_rhs).trans (hL f z hz).symm

end ClosedGraphHelper

/-! ### Schur Multiplier Algebra on `WeightedHardySpace w` -/

section SchurAlgebra

variable {w : ℕ → ℝ} [IsDiscWeight w] {C : ℝ}

private lemma taylorCoeff_pointwise_mul (f g : WeightedHardySpace w) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ f z * g z) 0 / (n.factorial : ℂ) =
      ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := by
  have hfc : ContDiffAt ℂ n f 0 :=
    (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
  have hgc : ContDiffAt ℂ n g 0 :=
    (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
  change iteratedDeriv n ((f : ℂ → ℂ) * (g : ℂ → ℂ)) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hfc hgc, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℂ) * (n.factorial : ℂ)⁻¹ =
      (k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹ := by
    have hnat : ((n.choose k * k.factorial * (n - k).factorial : ℕ) : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hne_c : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hne_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne_nk : ((n - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    push_cast at hnat
    rw [← hnat]
    field_simp [hne_c, hne_k, hne_nk]
  rw [f.coeff_eq_iteratedDeriv, g.coeff_eq_iteratedDeriv]
  simp only [div_eq_mul_inv]
  linear_combination (iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0) * hchoose

private lemma schur_cauchy_bound (hS : IsSchurWeight w C)
    (f g : WeightedHardySpace w) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)‖ ^ 2 * w n ≤
      C * ∑ k ∈ Finset.range (n + 1),
        (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) := by
  let a : ℕ → ℝ := fun k ↦ (Real.sqrt (w k))⁻¹ * (Real.sqrt (w (n - k)))⁻¹
  let b : ℕ → ℝ := fun k ↦
    (‖f.coeff k‖ * Real.sqrt (w k)) * (‖g.coeff (n - k)‖ * Real.sqrt (w (n - k)))
  have hnorm_sum :
      ‖∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)‖ ≤
        ∑ k ∈ Finset.range (n + 1), a k * b k := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hsk : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (IsDiscWeight.pos k)).ne'
    have hsnk : Real.sqrt (w (n - k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (IsDiscWeight.pos (n - k))).ne'
    rw [norm_mul]
    dsimp only [a, b]
    field_simp [hsk, hsnk]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) a b
  have ha_sq : ∑ k ∈ Finset.range (n + 1), a k ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (w k * w (n - k))⁻¹ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a]
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (IsDiscWeight.nonneg k),
      Real.sq_sqrt (IsDiscWeight.nonneg (n - k)), ← mul_inv]
  have hb_sq : ∑ k ∈ Finset.range (n + 1), b k ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg k),
      Real.sq_sqrt (IsDiscWeight.nonneg (n - k))]
  have hsq :
      ‖∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)‖ ^ 2 ≤
        (∑ k ∈ Finset.range (n + 1), (w k * w (n - k))⁻¹) *
          ∑ k ∈ Finset.range (n + 1),
            (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) := by
    calc
      ‖∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)‖ ^ 2
          ≤ (∑ k ∈ Finset.range (n + 1), a k * b k) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      _ ≤ (∑ k ∈ Finset.range (n + 1), a k ^ 2) * ∑ k ∈ Finset.range (n + 1), b k ^ 2 := hcs
      _ = _ := by rw [ha_sq, hb_sq]
  have hwn_mul :
      w n * (∑ k ∈ Finset.range (n + 1), (w k * w (n - k))⁻¹) =
        ∑ k ∈ Finset.range (n + 1), w n / (w k * w (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1),
      (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg k))
        (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg (n - k)))
  calc
    ‖∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)‖ ^ 2 * w n
        = w n * ‖∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)‖ ^ 2 := mul_comm _ _
    _ ≤ w n * ((∑ k ∈ Finset.range (n + 1), (w k * w (n - k))⁻¹) *
          ∑ k ∈ Finset.range (n + 1),
            (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k))) :=
          mul_le_mul_of_nonneg_left hsq (IsDiscWeight.nonneg n)
    _ = (∑ k ∈ Finset.range (n + 1), w n / (w k * w (n - k))) *
          ∑ k ∈ Finset.range (n + 1),
            (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) := by
          rw [← mul_assoc, hwn_mul]
    _ ≤ C * ∑ k ∈ Finset.range (n + 1),
          (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) :=
          mul_le_mul_of_nonneg_right (hS.2.2 n) hsum_nn

private lemma summable_schur_double_sum (f g : WeightedHardySpace w) :
    Summable fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) := by
  have hf_norm : Summable fun k : ℕ ↦ ‖‖f.coeff k‖ ^ 2 * w k‖ :=
    f.summable_norm_sq_mul.congr fun k ↦
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg k))).symm
  have hg_norm : Summable fun m : ℕ ↦ ‖‖g.coeff m‖ ^ 2 * w m‖ :=
    g.summable_norm_sq_mul.congr fun m ↦
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg m))).symm
  exact (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).congr fun n ↦
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg k))
        (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg (n - k))))

private lemma tsum_schur_double_sum (f g : WeightedHardySpace w) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k))) =
      ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have hf_norm : Summable fun k : ℕ ↦ ‖‖f.coeff k‖ ^ 2 * w k‖ :=
    f.summable_norm_sq_mul.congr fun k ↦
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg k))).symm
  have hg_norm : Summable fun m : ℕ ↦ ‖‖g.coeff m‖ ^ 2 * w m‖ :=
    g.summable_norm_sq_mul.congr fun m ↦
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg m))).symm
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm,
    norm_sq_eq_tsum f, norm_sq_eq_tsum g]

/-- Square-summability of the Taylor coefficients of the pointwise product `f * g`. -/
theorem summable_mul_coeff (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) :
    Summable fun n : ℕ ↦
      ‖iteratedDeriv n (fun z : ℂ ↦ f z * g z) 0 / (n.factorial : ℂ)‖ ^ 2 * w n := by
  refine ((summable_schur_double_sum f g).mul_left C).of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n)) fun n ↦ ?_
  rw [taylorCoeff_pointwise_mul]
  exact schur_cauchy_bound hS f g n

/-- Pointwise multiplication of elements of `WeightedHardySpace w` under a Schur weight
condition `IsSchurWeight w C`. -/
def mul (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) : WeightedHardySpace w :=
  ofHolomorphicOn (fun z : ℂ ↦ f z * g z) (f.differentiableOn.mul g.differentiableOn)
    (summable_mul_coeff hS f g)

/-- Pointwise evaluation of `WeightedHardySpace.mul` on all of `ℂ`. -/
@[simp, grind =]
theorem mul_apply (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) (z : ℂ) :
    mul hS f g z = f z * g z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [mul, ofHolomorphicOn_apply_of_mem _ _ _ hz]
  · rw [mul, ofHolomorphicOn_apply_of_notMem _ _ _ hz, f.eq_zero_of_notMem hz, zero_mul]

/-- Cauchy-product formula for the Taylor coefficients of `mul hS f g`. -/
@[simp, grind =]
theorem coeff_mul (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) (n : ℕ) :
    (mul hS f g).coeff n =
      ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := by
  rw [mul, coeff_ofHolomorphicOn, taylorCoeff_pointwise_mul]

/-- Submultiplicative algebra norm inequality `‖mul hS f g‖ ≤ √C * ‖f‖ * ‖g‖`. -/
theorem norm_mul_le (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) :
    ‖mul hS f g‖ ≤ Real.sqrt C * ‖f‖ * ‖g‖ := by
  have hsq : ‖mul hS f g‖ ^ 2 ≤ (Real.sqrt C * ‖f‖ * ‖g‖) ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hle : (∑' n : ℕ, ‖(mul hS f g).coeff n‖ ^ 2 * w n) ≤
        ∑' n : ℕ, C * ∑ k ∈ Finset.range (n + 1),
          (‖f.coeff k‖ ^ 2 * w k) * (‖g.coeff (n - k)‖ ^ 2 * w (n - k)) := by
      refine (mul hS f g).summable_norm_sq_mul.tsum_le_tsum (fun n ↦ ?_)
        ((summable_schur_double_sum f g).mul_left C)
      rw [coeff_mul]
      exact schur_cauchy_bound hS f g n
    refine hle.trans_eq ?_
    rw [tsum_mul_left, tsum_schur_double_sum, mul_pow, mul_pow, Real.sq_sqrt hS.const_pos.le,
      mul_assoc]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Commutativity of `WeightedHardySpace.mul`. -/
protected theorem mul_comm (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) :
    mul hS f g = mul hS g f :=
  ext fun z _ ↦ by simp; ring

/-- Associativity of `WeightedHardySpace.mul`. -/
protected theorem mul_assoc (hS : IsSchurWeight w C) (f g h : WeightedHardySpace w) :
    mul hS (mul hS f g) h = mul hS f (mul hS g h) :=
  ext fun z _ ↦ by simp; ring

/-- `monomial w 0` is a right multiplicative identity for `WeightedHardySpace.mul`. -/
@[simp]
theorem mul_monomial_zero (hS : IsSchurWeight w C) (f : WeightedHardySpace w) :
    mul hS f (monomial w 0) = f :=
  ext fun z hz ↦ by simp [monomial_apply_of_mem w 0 hz]

/-- `monomial w 0` is a left multiplicative identity for `WeightedHardySpace.mul`. -/
@[simp]
theorem monomial_zero_mul (hS : IsSchurWeight w C) (f : WeightedHardySpace w) :
    mul hS (monomial w 0) f = f :=
  ext fun z hz ↦ by simp [monomial_apply_of_mem w 0 hz]

/-- Left distributivity of `WeightedHardySpace.mul` over addition. -/
protected theorem mul_add (hS : IsSchurWeight w C) (f g h : WeightedHardySpace w) :
    mul hS f (g + h) = mul hS f g + mul hS f h :=
  ext fun z _ ↦ by simp; ring

/-- Right distributivity of `WeightedHardySpace.mul` over addition. -/
protected theorem add_mul (hS : IsSchurWeight w C) (f g h : WeightedHardySpace w) :
    mul hS (f + g) h = mul hS f h + mul hS g h :=
  ext fun z _ ↦ by simp; ring

/-- Scalar multiplication commutes with the left factor of `WeightedHardySpace.mul`. -/
protected theorem smul_mul (hS : IsSchurWeight w C) (c : ℂ) (f g : WeightedHardySpace w) :
    mul hS (c • f) g = c • mul hS f g :=
  ext fun z _ ↦ by simp; ring

/-- Scalar multiplication commutes with the right factor of `WeightedHardySpace.mul`. -/
protected theorem mul_smul (hS : IsSchurWeight w C) (c : ℂ) (f g : WeightedHardySpace w) :
    mul hS f (c • g) = c • mul hS f g :=
  ext fun z _ ↦ by simp; ring

/-- Multiplication operator $M_f(g) = f \cdot g$ on `WeightedHardySpace w` under a Schur
weight `hS : IsSchurWeight w C`. -/
def mulOp (hS : IsSchurWeight w C) (f : WeightedHardySpace w) :
    WeightedHardySpace w →L[ℂ] WeightedHardySpace w :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ mul hS f g
      map_add' := fun g h ↦ WeightedHardySpace.mul_add hS f g h
      map_smul' := fun c g ↦ WeightedHardySpace.mul_smul hS c f g }
    (Real.sqrt C * ‖f‖) (fun g ↦ norm_mul_le hS f g)

/-- Evaluation of `WeightedHardySpace.mulOp`. -/
@[simp, grind =]
theorem mulOp_apply (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) :
    mulOp hS f g = mul hS f g :=
  rfl

/-- Operator norm upper bound `‖mulOp hS f‖ ≤ √C * ‖f‖`. -/
theorem norm_mulOp_le (hS : IsSchurWeight w C) (f : WeightedHardySpace w) :
    ‖mulOp hS f‖ ≤ Real.sqrt C * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) _

/-- Reproducing kernels are eigenvectors of the adjoint multiplication operator:
`(mulOp hS f).adjoint (reproducingKernel w hu) = star (f u) • reproducingKernel w hu`. -/
theorem adjoint_mulOp_reproducingKernel (hS : IsSchurWeight w C) (f : WeightedHardySpace w)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    (mulOp hS f).adjoint (reproducingKernel w hu) = star (f u) • reproducingKernel w hu := by
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel_left, mulOp_apply,
    mul_apply, inner_smul_left, starRingEnd_apply, star_star, inner_reproducingKernel_left]

/-- Pointwise supremum lower bound `‖f u‖ ≤ ‖mulOp hS f‖` for `u ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_norm_mulOp (hS : IsSchurWeight w C) (f : WeightedHardySpace w)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ‖f u‖ ≤ ‖mulOp hS f‖ := by
  have hk_pos : 0 < ‖reproducingKernel w hu‖ :=
    norm_pos_iff.mpr (reproducingKernel_ne_zero w hu)
  refine le_of_mul_le_mul_right ?_ hk_pos
  calc
    ‖f u‖ * ‖reproducingKernel w hu‖
        = ‖star (f u) • reproducingKernel w hu‖ := by rw [norm_smul, norm_star]
    _ = ‖(mulOp hS f).adjoint (reproducingKernel w hu)‖ := by
          rw [adjoint_mulOp_reproducingKernel]
    _ ≤ ‖(mulOp hS f).adjoint‖ * ‖reproducingKernel w hu‖ := (mulOp hS f).adjoint.le_opNorm _
    _ = ‖mulOp hS f‖ * ‖reproducingKernel w hu‖ := by rw [ContinuousLinearMap.adjoint.norm_map]

/-- Lower bound `(Real.sqrt (w 0))⁻¹ * ‖f‖ ≤ ‖mulOp hS f‖`, showing equivalence of `‖mulOp hS f‖`
and `‖f‖`. -/
theorem inv_sqrt_mul_norm_le_norm_mulOp (hS : IsSchurWeight w C)
    (f : WeightedHardySpace w) :
    (Real.sqrt (w 0))⁻¹ * ‖f‖ ≤ ‖mulOp hS f‖ := by
  have hsqrt : 0 < Real.sqrt (w 0) := Real.sqrt_pos.mpr (IsDiscWeight.pos 0)
  have hle : ‖f‖ ≤ ‖mulOp hS f‖ * Real.sqrt (w 0) := by
    calc
      ‖f‖ = ‖mulOp hS f (monomial w 0)‖ := by rw [mulOp_apply, mul_monomial_zero]
      _ ≤ ‖mulOp hS f‖ * ‖monomial w 0‖ := (mulOp hS f).le_opNorm _
      _ = ‖mulOp hS f‖ * Real.sqrt (w 0) := by rw [norm_monomial]
  calc
    (Real.sqrt (w 0))⁻¹ * ‖f‖
        ≤ (Real.sqrt (w 0))⁻¹ * (‖mulOp hS f‖ * Real.sqrt (w 0)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrt.le)
    _ = ‖mulOp hS f‖ := by field_simp [hsqrt.ne']

/-- The multiplication operator by `monomial w 0` is the identity operator. -/
@[simp]
theorem mulOp_monomial_zero (hS : IsSchurWeight w C) :
    mulOp hS (monomial w 0) = 1 :=
  ContinuousLinearMap.ext fun g ↦ by simp

/-- Homomorphism property `mulOp hS (mul hS f g) = mulOp hS f ∘L mulOp hS g`. -/
theorem mulOp_mul (hS : IsSchurWeight w C) (f g : WeightedHardySpace w) :
    mulOp hS (mul hS f g) = mulOp hS f ∘L mulOp hS g :=
  ContinuousLinearMap.ext fun h ↦ by simp [WeightedHardySpace.mul_assoc]

private lemma sum_range_inv_le_of_isSchurWeight (hS : IsSchurWeight w C) (N : ℕ) :
    ∑ n ∈ Finset.range N, (w n)⁻¹ ≤ C := by
  let hN : WeightedHardySpace w :=
    ∑ n ∈ Finset.range N, ((w n : ℂ)⁻¹) • monomial w n
  let SN : ℝ := ∑ n ∈ Finset.range N, (w n)⁻¹
  have hSN_nn : 0 ≤ SN := Finset.sum_nonneg fun n _ ↦ inv_nonneg.mpr (IsDiscWeight.nonneg n)
  have hcoeff : ∀ k : ℕ, hN.coeff k = if k < N then (w k : ℂ)⁻¹ else 0 := fun k ↦ by
    change coeffCLM w k hN = _
    dsimp only [hN]
    rw [map_sum]
    have hterm : ∀ n ∈ Finset.range N,
        coeffCLM w k (((w n : ℂ)⁻¹) • monomial w n) =
          if n = k then (w k : ℂ)⁻¹ else 0 := fun n _ ↦ by
      rw [map_smul, coeffCLM_apply, coeff_monomial, smul_eq_mul]
      by_cases hnk : n = k
      · subst hnk; simp
      · have hkn : k ≠ n := Ne.symm hnk
        simp [hnk, hkn]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hnorm_sq : ‖hN‖ ^ 2 = SN := by
    rw [norm_sq_eq_tsum]
    have hfin : (∑' k : ℕ, ‖hN.coeff k‖ ^ 2 * w k) =
        ∑ k ∈ Finset.range N, ‖hN.coeff k‖ ^ 2 * w k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [hcoeff k, ite_eq_right (not_lt.mpr hk), norm_zero, sq, zero_mul, zero_mul]
    rw [hfin]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff k, ite_eq_left (Finset.mem_range.mp hk), norm_inv,
      Complex.norm_of_nonneg (IsDiscWeight.nonneg k)]
    field_simp [(IsDiscWeight.pos k).ne']
  have hnorm_eq : ‖hN‖ = Real.sqrt SN := by rw [← Real.sqrt_sq (norm_nonneg hN), hnorm_sq]
  have hr_le : ∀ r : ℝ, 0 < r → r < 1 →
      ∑ n ∈ Finset.range N, (w n)⁻¹ * r ^ n ≤ Real.sqrt C * Real.sqrt SN := by
    intro r hr0 hr1
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]
      exact hr1
    have hval : hN (r : ℂ) = (((∑ n ∈ Finset.range N, (w n)⁻¹ * r ^ n : ℝ) : ℂ)) := by
      have hsum_apply : ∀ (s : Finset ℕ) (z : ℂ),
          (∑ n ∈ s, ((w n : ℂ)⁻¹) • monomial w n) z =
            ∑ n ∈ s, ((w n : ℂ)⁻¹) * monomial w n z := fun s z ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
            smul_apply]
      rw [hsum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [monomial_apply_of_mem w n hr_ball]
      push_cast
      rfl
    have hpos_sum : 0 ≤ ∑ n ∈ Finset.range N, (w n)⁻¹ * r ^ n :=
      Finset.sum_nonneg fun n _ ↦
        mul_nonneg (inv_nonneg.mpr (IsDiscWeight.nonneg n)) (pow_nonneg hr0.le n)
    calc
      ∑ n ∈ Finset.range N, (w n)⁻¹ * r ^ n
          = ‖hN (r : ℂ)‖ := by rw [hval, Complex.norm_of_nonneg hpos_sum]
      _ ≤ ‖mulOp hS hN‖ := norm_apply_le_norm_mulOp hS hN hr_ball
      _ ≤ Real.sqrt C * ‖hN‖ := norm_mulOp_le hS hN
      _ = Real.sqrt C * Real.sqrt SN := by rw [hnorm_eq]
  have htend : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, (w n)⁻¹ * r ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 SN) := by
    have hcont : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, (w n)⁻¹ * r ^ n := by fun_prop
    simpa [SN] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hSN_le_sqrt : SN ≤ Real.sqrt C * Real.sqrt SN := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hr_le r hr.1 hr.2
  rcases eq_or_lt_of_le hSN_nn with hzero | hpos
  · change SN ≤ C
    rw [← hzero]
    exact hS.const_pos.le
  · have hsq_le : SN ^ 2 ≤ C * SN := by
      calc
        SN ^ 2 ≤ (Real.sqrt C * Real.sqrt SN) ^ 2 := pow_le_pow_left₀ hSN_nn hSN_le_sqrt 2
        _ = C * SN := by rw [mul_pow, Real.sq_sqrt hS.const_pos.le, Real.sq_sqrt hSN_nn]
    exact le_of_mul_le_mul_right (by simpa only [sq] using hsq_le) hpos

/-- Any admissible disc weight satisfying `IsSchurWeight w C` has summable reciprocals
`(w n)⁻¹`. -/
theorem summable_inv_of_isSchurWeight (hS : IsSchurWeight w C) :
    Summable fun n : ℕ ↦ (w n)⁻¹ :=
  summable_of_sum_range_le (fun n ↦ inv_nonneg.mpr (IsDiscWeight.nonneg n))
    (sum_range_inv_le_of_isSchurWeight hS)

/-- Under `IsSchurWeight w C`, the reciprocal weights satisfy `∑' n : ℕ, (w n)⁻¹ ≤ C`. -/
theorem tsum_inv_le_of_isSchurWeight (hS : IsSchurWeight w C) :
    ∑' n : ℕ, (w n)⁻¹ ≤ C :=
  (summable_inv_of_isSchurWeight hS).tsum_le_of_sum_range_le
    (sum_range_inv_le_of_isSchurWeight hS)

/-- Closed-graph upgrade: any function `f : ℂ → ℂ` preserving `WeightedHardySpace w` under
pointwise multiplication induces a bounded linear multiplication operator. -/
def mulOpOfMapsTo (f : ℂ → ℂ)
    (hmaps : ∀ g : WeightedHardySpace w,
      ∃ h : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, h z = f z * g z) :
    WeightedHardySpace w →L[ℂ] WeightedHardySpace w :=
  let L : WeightedHardySpace w →ₗ[ℂ] WeightedHardySpace w :=
    { toFun := fun g ↦ (hmaps g).choose
      map_add' := fun g₁ g₂ ↦ ext fun z hz ↦ by
        rw [add_apply, (hmaps (g₁ + g₂)).choose_spec z hz, (hmaps g₁).choose_spec z hz,
          (hmaps g₂).choose_spec z hz, add_apply, _root_.mul_add]
      map_smul' := fun c g ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, (hmaps (c • g)).choose_spec z hz,
          (hmaps g).choose_spec z hz, smul_apply]
        ring }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) (by
    exact seqClosedGraph_weightedComp f id (mapsTo_id _) L
      fun g z hz ↦ (hmaps g).choose_spec z hz)

/-- Pointwise evaluation of `WeightedHardySpace.mulOpOfMapsTo`. -/
@[simp, grind =]
theorem mulOpOfMapsTo_apply (f : ℂ → ℂ)
    (hmaps : ∀ g : WeightedHardySpace w,
      ∃ h : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, h z = f z * g z)
    (g : WeightedHardySpace w) (z : ℂ) :
    mulOpOfMapsTo f hmaps g z = f z * g z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact (hmaps g).choose_spec z hz
  · rw [(mulOpOfMapsTo f hmaps g).eq_zero_of_notMem hz, g.eq_zero_of_notMem hz, mul_zero]

/-- **Multiplier characterization** under a Schur weight `IsSchurWeight w C`: for a holomorphic
function `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1`, multiplying into `WeightedHardySpace w`,
defining a bounded multiplier operator, and belonging to `WeightedHardySpace w` on the disc
are all equivalent. -/
theorem multiplier_tfae (hS : IsSchurWeight w C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    [ ∀ g : WeightedHardySpace w,
        ∃ h : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, h z = f z * g z,
      ∃ T : WeightedHardySpace w →L[ℂ] WeightedHardySpace w,
        ∀ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, T g z = f z * g z,
      ∃ F : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, F z = f z ].TFAE := by
  tfae_have 1 → 2 := fun h ↦
    ⟨mulOpOfMapsTo f h, fun g z _ ↦ mulOpOfMapsTo_apply f h g z⟩
  tfae_have 2 → 1 := fun ⟨T, hT⟩ g ↦ ⟨T g, hT g⟩
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨F, hF⟩ := h (monomial w 0)
    exact ⟨F, fun z hz ↦ by simpa [monomial_apply_of_mem w 0 hz] using hF z hz⟩
  tfae_have 3 → 2 := by
    rintro ⟨F, hF⟩
    have hev : (F : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hF
    have hsum : Summable fun n : ℕ ↦
        ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * w n :=
      F.summable_norm_sq_mul.congr fun n ↦ by
        rw [F.coeff_eq_iteratedDeriv, hev.iteratedDeriv_eq n]
    let F' : WeightedHardySpace w := ofHolomorphicOn f hf hsum
    refine ⟨mulOp hS F', fun g z hz ↦ ?_⟩
    rw [mulOp_apply, mul_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz]
  tfae_finish

end SchurAlgebra

end WeightedHardySpace

/-! ### Schur Witnesses and Hardy Non-Algebra Counterexample -/

section SchurWitnesses

private lemma sum_range_inv_sq_add_one_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, inv_one]
    have hterm : ∀ m ∈ Finset.range M,
        ((((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
          ((m : ℝ) + 1)⁻¹ - (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := fun m _ ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hdiff : ((m : ℝ) + 1)⁻¹ - (((m + 1 : ℕ) : ℝ) + 1)⁻¹ =
          (((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1))⁻¹ := by
        push_cast
        field_simp [hm1.ne']
        ring
      rw [hdiff]
      refine inv_anti₀ (mul_pos hm1 hm2) ?_
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ hm2.le
      push_cast
      linarith
    have htele : ∑ m ∈ Finset.range M, (((m : ℝ) + 1)⁻¹ - (((m + 1 : ℕ) : ℝ) + 1)⁻¹) =
        1 - ((M : ℝ) + 1)⁻¹ := by
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) M
    have hbound : ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
        1 - ((M : ℝ) + 1)⁻¹ :=
      (Finset.sum_le_sum hterm).trans_eq htele
    have hinv_nn : (0 : ℝ) ≤ ((M : ℝ) + 1)⁻¹ := by positivity
    linarith

/-- Positive Schur witness: `w n = (n + 1) ^ 2` satisfies `IsSchurWeight _ 8`. -/
theorem isSchurWeight_sq_add_one : IsSchurWeight (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) 8 := by
  refine ⟨fun n ↦ by positivity, by norm_num, fun n ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2) ≤
        2 * (((k : ℝ) + 1) ^ 2)⁻¹ + 2 * ((((n - k : ℕ) : ℝ) + 1) ^ 2)⁻¹ := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set a : ℝ := (k : ℝ) + 1
    set b : ℝ := ((n - k : ℕ) : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hn_le : (n : ℝ) + 1 ≤ a + b := by
      dsimp only [a, b]
      rw [Nat.cast_sub hkn]
      linarith
    have hdiv_sq : ((n : ℝ) + 1) ^ 2 / (a ^ 2 * b ^ 2) ≤ (a⁻¹ + b⁻¹) ^ 2 := by
      have h1 : ((n : ℝ) + 1) ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hn_le 2
      have h2 : (a + b) ^ 2 / (a ^ 2 * b ^ 2) = (a⁻¹ + b⁻¹) ^ 2 := by
        field_simp [ha.ne', hb.ne']
        ring
      calc
        ((n : ℝ) + 1) ^ 2 / (a ^ 2 * b ^ 2)
            ≤ (a + b) ^ 2 / (a ^ 2 * b ^ 2) :=
              div_le_div_of_nonneg_right h1 (by positivity)
        _ = (a⁻¹ + b⁻¹) ^ 2 := h2
    have htwo : (a⁻¹ + b⁻¹) ^ 2 ≤ 2 * (a ^ 2)⁻¹ + 2 * (b ^ 2)⁻¹ := by
      rw [← inv_pow, ← inv_pow]
      nlinarith [sq_nonneg (a⁻¹ - b⁻¹)]
    exact hdiv_sq.trans htwo
  have hsum_le :
      (∑ k ∈ Finset.range (n + 1),
        ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2)) ≤
        4 * ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have hrefl : ∑ k ∈ Finset.range (n + 1), ((((n - k : ℕ) : ℝ) + 1) ^ 2)⁻¹ =
        ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 2)⁻¹ := by
      simpa [Nat.add_sub_cancel_right] using
        Finset.sum_range_reflect (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) (n + 1)
    calc
      (∑ k ∈ Finset.range (n + 1),
          ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2))
          ≤ ∑ k ∈ Finset.range (n + 1),
              (2 * (((k : ℝ) + 1) ^ 2)⁻¹ + 2 * ((((n - k : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
            Finset.sum_le_sum hterm
      _ = 2 * (∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 2)⁻¹) +
            2 * ∑ k ∈ Finset.range (n + 1), ((((n - k : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 2)⁻¹ := by
            rw [hrefl]; ring
  exact hsum_le.trans (by linarith [sum_range_inv_sq_add_one_le_two (n + 1)])

/-- Negative Schur witness: the constant Hardy weight `w n = 1` does not satisfy
`IsSchurWeight _ C` for any `C : ℝ`. -/
theorem not_isSchurWeight_const_one : ∀ C : ℝ, ¬ IsSchurWeight (fun _ ↦ (1 : ℝ)) C := by
  intro C hS
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle := hS.2.2 n
  simp only [mul_one, div_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  push_cast at hle
  linarith

namespace DiskHardySpace

/-- Witness that `DiskHardySpace 2` ($H^2(\mathbb{D})$) is not an algebra under pointwise
multiplication: `f(z) = (1 - z)^(-1/4)` belongs to `DiskHardySpace 2`, whereas `f^2` does not. -/
theorem not_algebra_witness :
    ∃ f : DiskHardySpace 2,
      ¬ ∃ g : DiskHardySpace 2, ∀ z ∈ ball (0 : ℂ) 1, g z = f z * f z := by
  refine ⟨DiskHardySpace.powerSubOne 2 ((1 / 4 : ℝ) : ℂ) (by norm_num), ?_⟩
  rintro ⟨g, hg⟩
  have hhalf : ∀ z ∈ ball (0 : ℂ) 1, g z = (1 - z) ^ (-((1 / (2 : ℝ) : ℝ) : ℂ)) := by
    intro z hz
    have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [← h, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    rw [hg z hz, DiskHardySpace.powerSubOne_apply_of_mem _ _ hz, ← Complex.cpow_add _ _ hne]
    congr 1
    push_cast
    ring
  have hbound :
      DiskHardySpace.SatisfiesHardyBound 2
        (fun z : ℂ ↦ (1 - z) ^ (-((1 / (2 : ℝ) : ℝ) : ℂ))) := by
    refine ⟨‖g‖ ^ 2, fun r hr ↦ ?_⟩
    have hmean_eq :
        DiskHardySpace.radialMean 2 (fun z : ℂ ↦ (1 - z) ^ (-((1 / (2 : ℝ) : ℝ) : ℂ))) r =
          DiskHardySpace.radialMean 2 g r := by
      simp only [DiskHardySpace.radialMean_def]
      congr 1
      funext θ
      have hpt : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr.2
      rw [hhalf _ hpt]
    rw [hmean_eq]
    exact (g.radialMean_le_norm_rpow hr).trans_eq (by norm_num)
  exact DiskHardySpace.not_satisfiesHardyBound_powerSubOne 2 hbound

end DiskHardySpace

end SchurWitnesses

/-! ### Hilbert–Schmidt Characterization and Weighted Composition Operators -/

namespace WeightedHardySpace

section HilbertSchmidtAndComposition

variable {w : ℕ → ℝ} [IsDiscWeight w]

private lemma hilbertBasis_eq_smul_monomial (n : ℕ) :
    hilbertBasis w n = ((Real.sqrt (w n) : ℂ)⁻¹) • monomial w n := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_hilbertBasis, coeff_smul, coeff_monomial]
  split_ifs with h
  · subst h; simp
  · simp

private lemma norm_sq_hilbertBasis_apply {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (T : WeightedHardySpace w →L[ℂ] K) (n : ℕ) :
    ‖T (hilbertBasis w n)‖ ^ 2 = (w n)⁻¹ * ‖T (monomial w n)‖ ^ 2 := by
  rw [hilbertBasis_eq_smul_monomial, map_smul, norm_smul, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (IsDiscWeight.nonneg n)]

/-- Explicit series formula for the Hilbert–Schmidt energy of `T : WeightedHardySpace w →L[ℂ] K`
in `hilbertBasis w`. -/
theorem hilbertSchmidtEnergy_hilbertBasis {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (T : WeightedHardySpace w →L[ℂ] K) :
    T.hilbertSchmidtEnergy (hilbertBasis w) =
      ∑' n : ℕ, ENNReal.ofReal ((w n)⁻¹ * ‖T (monomial w n)‖ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine tsum_congr fun n ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_hilbertBasis_apply]

/-- An operator `T : WeightedHardySpace w →L[ℂ] K` into a complex inner product space is
Hilbert–Schmidt iff `n ↦ (w n)⁻¹ * ‖T (monomial w n)‖ ^ 2` is summable. -/
theorem isHilbertSchmidt_iff_summable_inv_mul_norm_sq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (T : WeightedHardySpace w →L[ℂ] K) :
    T.IsHilbertSchmidt ↔ Summable fun n : ℕ ↦ (w n)⁻¹ * ‖T (monomial w n)‖ ^ 2 := by
  rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top (hilbertBasis w),
    T.hilbertSchmidtEnergy_ne_top_iff_summable (hilbertBasis w)]
  simp_rw [norm_sq_hilbertBasis_apply]

/-- Squared Hilbert–Schmidt norm formula `T.hilbertSchmidtNorm ^ 2 = ∑' n, (w n)⁻¹ * ‖T (e_n)‖ ^ 2`
for Hilbert–Schmidt operators out of `WeightedHardySpace w`. -/
theorem hilbertSchmidtNorm_sq_eq_tsum {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {T : WeightedHardySpace w →L[ℂ] K}
    (hT : T.IsHilbertSchmidt) :
    T.hilbertSchmidtNorm ^ 2 = ∑' n : ℕ, (w n)⁻¹ * ‖T (monomial w n)‖ ^ 2 := by
  rw [← hT.tsum_norm_sq_apply (hilbertBasis w)]
  simp_rw [norm_sq_hilbertBasis_apply]

/-- Weighted composition operator $(W_{\psi,\varphi} f)(z) = \psi(z)\,f(\varphi(z))$ on
`WeightedHardySpace w`, upgraded to a bounded linear operator via `ofSeqClosedGraph`. -/
def weightedCompOp (ψ φ : ℂ → ℂ) (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f (φ z)) :
    WeightedHardySpace w →L[ℂ] WeightedHardySpace w :=
  let L : WeightedHardySpace w →ₗ[ℂ] WeightedHardySpace w :=
    { toFun := fun f ↦ (hmaps f).choose
      map_add' := fun f₁ f₂ ↦ ext fun z hz ↦ by
        rw [add_apply, (hmaps (f₁ + f₂)).choose_spec z hz, (hmaps f₁).choose_spec z hz,
          (hmaps f₂).choose_spec z hz, add_apply, _root_.mul_add]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, (hmaps (c • f)).choose_spec z hz,
          (hmaps f).choose_spec z hz, smul_apply]
        ring }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) (by
    exact seqClosedGraph_weightedComp ψ φ hφ L fun f z hz ↦ (hmaps f).choose_spec z hz)

/-- Interior evaluation of `WeightedHardySpace.weightedCompOp` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem weightedCompOp_apply_of_mem (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f (φ z))
    (f : WeightedHardySpace w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompOp ψ φ hφ hmaps f z = ψ z * f (φ z) :=
  (hmaps f).choose_spec z hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `weightedCompOp ψ φ hφ hmaps f` vanishes. -/
@[grind =]
theorem weightedCompOp_apply_of_notMem (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f (φ z))
    (f : WeightedHardySpace w) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    weightedCompOp ψ φ hφ hmaps f z = 0 :=
  (weightedCompOp ψ φ hφ hmaps f).eq_zero_of_notMem hz

/-- Action of the adjoint of `weightedCompOp` on reproducing kernel elements:
`(weightedCompOp ψ φ hφ hmaps).adjoint (reproducingKernel w hu) =`
`star (ψ u) • reproducingKernel w (hφ hu)`. -/
theorem adjoint_weightedCompOp_reproducingKernel (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f (φ z))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    (weightedCompOp ψ φ hφ hmaps).adjoint (reproducingKernel w hu) =
      star (ψ u) • reproducingKernel w (hφ hu) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel_left,
    weightedCompOp_apply_of_mem _ _ _ _ _ hu, inner_smul_left, starRingEnd_apply, star_star,
    inner_reproducingKernel_left]

/-- A weighted composition operator `weightedCompOp ψ φ hφ hmaps` is Hilbert–Schmidt iff
`∑' n, (w n)⁻¹ * ‖weightedCompOp ψ φ hφ hmaps (monomial w n)‖ ^ 2` converges. -/
theorem isHilbertSchmidt_weightedCompOp_iff (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f (φ z)) :
    (weightedCompOp ψ φ hφ hmaps).IsHilbertSchmidt ↔
      Summable fun n : ℕ ↦ (w n)⁻¹ * ‖weightedCompOp ψ φ hφ hmaps (monomial w n)‖ ^ 2 :=
  isHilbertSchmidt_iff_summable_inv_mul_norm_sq _

/-- Kernel characterization of `schwarzConj`-symmetry for weighted composition operators. -/
theorem isCSymmetric_schwarzConj_weightedCompOp_iff (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f (φ z)) :
    (weightedCompOp ψ φ hφ hmaps).IsCSymmetric (schwarzConj w) ↔
      ∀ u ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        ψ z * weightedKernelSeries w (u * φ z) = ψ u * weightedKernelSeries w (φ u * z) := by
  let W := weightedCompOp ψ φ hφ hmaps
  have hker_eval : ∀ {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1),
      reproducingKernel w ha b = weightedKernelSeries w (star a * b) := by
    intro a b ha hb
    rw [reproducingKernel_apply_of_mem w ha hb, weightedKernelSeries_def]
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_inv_mul, Complex.star_def]
  have hker_lhs : ∀ {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      W (schwarzConj w (reproducingKernel w hu)) z = ψ z * weightedKernelSeries w (u * φ z) := by
    intro u hu z hz
    rw [schwarzConj_reproducingKernel, weightedCompOp_apply_of_mem _ _ _ _ _ hz,
      hker_eval _ (hφ hz), star_star]
  have hker_rhs : ∀ {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      schwarzConj w (W.adjoint (reproducingKernel w hu)) z =
        ψ u * weightedKernelSeries w (φ u * z) := by
    intro u hu z hz
    rw [adjoint_weightedCompOp_reproducingKernel, map_smulₛₗ, schwarzConj_reproducingKernel,
      smul_apply, hker_eval _ hz, starRingEnd_apply, star_star, star_star]
  constructor
  · intro hsym u hu z hz
    have hinter := (isConjugation_schwarzConj.isCSymmetric_iff_intertwine.mp hsym)
      (reproducingKernel w hu)
    have hval := congrArg (fun f : WeightedHardySpace w ↦ f z) hinter
    rwa [hker_lhs hu hz, hker_rhs hu hz] at hval
  · intro hkern
    have hon_ker : ∀ {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1),
        W (reproducingKernel w hv) =
          InnerProductSpace.conjOp (schwarzConj w) W.adjoint (reproducingKernel w hv) := by
      intro v hv
      have hsv : star v ∈ ball (0 : ℂ) 1 := by simpa using hv
      refine ext fun z hz ↦ ?_
      rw [InnerProductSpace.conjOp_apply]
      have hswap : W (schwarzConj w (reproducingKernel w hsv)) z =
          schwarzConj w (W.adjoint (reproducingKernel w hsv)) z := by
        rw [hker_lhs hsv hz, hker_rhs hsv hz]
        exact hkern (star v) hsv z hz
      simpa only [schwarzConj_reproducingKernel, star_star] using hswap
    have hon_span : ∀ f ∈ Submodule.span ℂ
        {reproducingKernel w hv | (v : ℂ) (hv : v ∈ ball (0 : ℂ) 1)},
        W f = InnerProductSpace.conjOp (schwarzConj w) W.adjoint f := by
      intro f hf
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun c x _ hx ↦ by simp [hx]) hf
      rintro _ ⟨v, hv, rfl⟩
      exact hon_ker hv
    exact ContinuousLinearMap.ext <| congrFun <|
      Continuous.ext_on dense_span_reproducingKernel W.continuous
        (InnerProductSpace.conjOp (schwarzConj w) W.adjoint).continuous hon_span

end HilbertSchmidtAndComposition

/-! ### Dilation Composition Operators and Symmetry Rigidity -/

section DilationComposition

private lemma iteratedDeriv_comp_mul_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∀ (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv k (fun w : ℂ ↦ f (a * w)) z = a ^ k * iteratedDeriv k f (a * z)
  | 0, _, _ => by simp
  | k + 1, z, hz => by
    have haz : a * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt (mem_ball_zero_iff.mp hz)
    have heq : iteratedDeriv k (fun w : ℂ ↦ f (a * w)) =ᶠ[𝓝 z]
        fun w ↦ a ^ k * iteratedDeriv k f (a * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        iteratedDeriv_comp_mul_ball hf ha k hw
    have hdk_on : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
      intro m
      induction m with
      | zero => simpa using hf
      | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv isOpen_ball
    have hdk : DifferentiableAt ℂ (iteratedDeriv k f) (a * z) :=
      (hdk_on k).differentiableAt (isOpen_ball.mem_nhds haz)
    have hmuld : DifferentiableAt ℂ (fun w : ℂ ↦ a * w) z :=
      (differentiableAt_const a).mul differentiableAt_id
    have hcomp_d : DifferentiableAt ℂ (fun w : ℂ ↦ iteratedDeriv k f (a * w)) z :=
      hdk.comp z hmuld
    rw [iteratedDeriv_succ, heq.deriv_eq, deriv_const_mul _ hcomp_d,
      show (fun w : ℂ ↦ iteratedDeriv k f (a * w)) =
        iteratedDeriv k f ∘ fun w : ℂ ↦ a * w from rfl,
      deriv_comp z hdk hmuld, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
      ← iteratedDeriv_succ, pow_succ]
    ring

private lemma differentiableOn_dilation {w : ℕ → ℝ} [IsDiscWeight w] (a : ℂ) (ha : ‖a‖ ≤ 1)
    (f : WeightedHardySpace w) :
    DifferentiableOn ℂ (fun z : ℂ ↦ f (a * z)) (ball (0 : ℂ) 1) :=
  f.differentiableOn.comp ((differentiableOn_const a).mul differentiableOn_id)
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt (mem_ball_zero_iff.mp hz)

private lemma weighted_coeff_dilation_le {w : ℕ → ℝ} [IsDiscWeight w]
    (a : ℂ) (ha : ‖a‖ ≤ 1) (f : WeightedHardySpace w) (n : ℕ) :
    ‖iteratedDeriv n (fun z : ℂ ↦ f (a * z)) 0 / (n.factorial : ℂ)‖ ^ 2 * w n ≤
      ‖f.coeff n‖ ^ 2 * w n := by
  rw [iteratedDeriv_comp_mul_ball f.differentiableOn ha n (mem_ball_self zero_lt_one),
    mul_zero, mul_div_assoc, ← f.coeff_eq_iteratedDeriv, norm_mul, norm_pow, mul_pow]
  have hpow_le : (‖a‖ ^ n) ^ 2 ≤ 1 :=
    pow_le_one₀ (pow_nonneg (norm_nonneg a) n) (pow_le_one₀ (norm_nonneg a) ha)
  calc
    (‖a‖ ^ n) ^ 2 * ‖f.coeff n‖ ^ 2 * w n
        = (‖a‖ ^ n) ^ 2 * (‖f.coeff n‖ ^ 2 * w n) := by ring
    _ ≤ 1 * (‖f.coeff n‖ ^ 2 * w n) :=
        mul_le_mul_of_nonneg_right hpow_le
          (mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n))
    _ = ‖f.coeff n‖ ^ 2 * w n := one_mul _

private lemma summable_coeff_dilation {w : ℕ → ℝ} [IsDiscWeight w]
    (a : ℂ) (ha : ‖a‖ ≤ 1) (f : WeightedHardySpace w) :
    Summable fun n : ℕ ↦
      ‖iteratedDeriv n (fun z : ℂ ↦ f (a * z)) 0 / (n.factorial : ℂ)‖ ^ 2 * w n :=
  f.summable_norm_sq_mul.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n))
    (weighted_coeff_dilation_le a ha f)

private lemma norm_ofHolomorphicOn_dilation_le {w : ℕ → ℝ} [IsDiscWeight w]
    (a : ℂ) (ha : ‖a‖ ≤ 1) (f : WeightedHardySpace w) :
    ‖ofHolomorphicOn (fun z : ℂ ↦ f (a * z))
        (differentiableOn_dilation a ha f) (summable_coeff_dilation a ha f)‖ ≤ ‖f‖ := by
  have hsq :
      ‖ofHolomorphicOn (fun z : ℂ ↦ f (a * z))
          (differentiableOn_dilation a ha f) (summable_coeff_dilation a ha f)‖ ^ 2 ≤
        ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    refine (summable_coeff_dilation a ha f).congr
      (fun n ↦ by rw [coeff_ofHolomorphicOn]) |>.tsum_le_tsum
      (fun n ↦ by
        rw [coeff_ofHolomorphicOn]
        exact weighted_coeff_dilation_le a ha f n)
      f.summable_norm_sq_mul
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Dilation composition operator `(C_{a id} f)(z) = f(a z)` on `WeightedHardySpace w` for
`‖a‖ ≤ 1`. -/
def dilationCompOp (w : ℕ → ℝ) [IsDiscWeight w] (a : ℂ) (ha : ‖a‖ ≤ 1) :
    WeightedHardySpace w →L[ℂ] WeightedHardySpace w :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofHolomorphicOn (fun z : ℂ ↦ f (a * z))
        (by exact differentiableOn_dilation a ha f) (by exact summable_coeff_dilation a ha f)
      map_add' := fun f g ↦ ext fun z hz ↦ by
        rw [add_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
          ofHolomorphicOn_apply_of_mem _ _ _ hz,
          ofHolomorphicOn_apply_of_mem _ _ _ hz, add_apply]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
          ofHolomorphicOn_apply_of_mem _ _ _ hz, smul_apply] }
    1 (fun f ↦ by rw [one_mul]; exact norm_ofHolomorphicOn_dilation_le a ha f)

variable {w : ℕ → ℝ} [IsDiscWeight w]

/-- Interior evaluation of `WeightedHardySpace.dilationCompOp` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem dilationCompOp_apply_of_mem (a : ℂ) (ha : ‖a‖ ≤ 1) (f : WeightedHardySpace w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dilationCompOp w a ha f z = f (a * z) :=
  ofHolomorphicOn_apply_of_mem (fun z : ℂ ↦ f (a * z))
    (differentiableOn_dilation a ha f) (summable_coeff_dilation a ha f) hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `dilationCompOp w a ha f` vanishes. -/
@[grind =]
theorem dilationCompOp_apply_of_notMem (a : ℂ) (ha : ‖a‖ ≤ 1) (f : WeightedHardySpace w)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    dilationCompOp w a ha f z = 0 :=
  ofHolomorphicOn_apply_of_notMem (fun z : ℂ ↦ f (a * z))
    (differentiableOn_dilation a ha f) (summable_coeff_dilation a ha f) hz

/-- Dilation scales the `n`-th Taylor coefficient by `a ^ n`. -/
@[simp, grind =]
theorem coeff_dilationCompOp (a : ℂ) (ha : ‖a‖ ≤ 1) (f : WeightedHardySpace w)
    (n : ℕ) :
    (dilationCompOp w a ha f).coeff n = a ^ n * f.coeff n := by
  change (ofHolomorphicOn (fun z : ℂ ↦ f (a * z))
      (by exact differentiableOn_dilation a ha f)
      (by exact summable_coeff_dilation a ha f)).coeff n = _
  rw [coeff_ofHolomorphicOn,
    iteratedDeriv_comp_mul_ball f.differentiableOn ha n (mem_ball_self zero_lt_one),
    mul_zero, mul_div_assoc, f.coeff_eq_iteratedDeriv]

/-- `dilationCompOp w a ha` is a contraction on `WeightedHardySpace w`. -/
theorem norm_dilationCompOp_le (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ‖dilationCompOp w a ha‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every dilation composition operator `dilationCompOp w a ha` (`‖a‖ ≤ 1`) is
`schwarzConj w`-symmetric. -/
theorem isCSymmetric_schwarzConj_dilationCompOp (a : ℂ) (ha : ‖a‖ ≤ 1) :
    (dilationCompOp w a ha).IsCSymmetric (schwarzConj w) := by
  rw [isConjugation_schwarzConj.isCSymmetric_iff_inner]
  intro f g
  rw [inner_def, inner_def]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_schwarzConj, coeff_schwarzConj, Complex.star_def, Complex.conj_conj,
    Complex.conj_conj, coeff_dilationCompOp, coeff_dilationCompOp]
  ring

private lemma dilationCompOp_monomial (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    dilationCompOp w a ha (monomial w n) = a ^ n • monomial w n := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_dilationCompOp, coeff_smul, coeff_monomial]
  split_ifs with hnk
  · subst hnk; simp
  · simp

private lemma inv_mul_norm_sq_dilationCompOp_monomial (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    (w n)⁻¹ * ‖dilationCompOp w a ha (monomial w n)‖ ^ 2 = (‖a‖ ^ 2) ^ n := by
  rw [dilationCompOp_monomial, norm_smul, norm_pow, mul_pow, norm_monomial,
    Real.sq_sqrt (IsDiscWeight.nonneg n), ← pow_mul, _root_.mul_comm n 2, pow_mul]
  field_simp [(IsDiscWeight.pos n).ne']

/-- For `‖a‖ < 1`, `dilationCompOp w a ha` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_dilationCompOp_of_norm_lt_one {a : ℂ} (ha : ‖a‖ ≤ 1) (hlt : ‖a‖ < 1) :
    (dilationCompOp w a ha).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_summable_inv_mul_norm_sq]
  simp_rw [inv_mul_norm_sq_dilationCompOp_monomial]
  exact summable_geometric_of_lt_one (sq_nonneg ‖a‖) (by nlinarith [norm_nonneg a])

/-- Exact squared Hilbert–Schmidt norm `(dilationCompOp w a ha).hilbertSchmidtNorm ^ 2 =
(1 - ‖a‖ ^ 2)⁻¹` for `‖a‖ < 1`. -/
theorem hilbertSchmidtNorm_sq_dilationCompOp {a : ℂ} (ha : ‖a‖ ≤ 1) (hlt : ‖a‖ < 1) :
    (dilationCompOp w a ha).hilbertSchmidtNorm ^ 2 = (1 - ‖a‖ ^ 2)⁻¹ := by
  rw [hilbertSchmidtNorm_sq_eq_tsum (isHilbertSchmidt_dilationCompOp_of_norm_lt_one ha hlt)]
  simp_rw [inv_mul_norm_sq_dilationCompOp_monomial]
  exact tsum_geometric_of_lt_one (sq_nonneg ‖a‖) (by nlinarith [norm_nonneg a])

/-- For `‖a‖ = 1`, `dilationCompOp w a ha` is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_dilationCompOp_of_norm_eq_one {a : ℂ} (ha : ‖a‖ ≤ 1)
    (heq : ‖a‖ = 1) :
    ¬ (dilationCompOp w a ha).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_summable_inv_mul_norm_sq]
  simp_rw [inv_mul_norm_sq_dilationCompOp_monomial, heq, one_pow]
  intro hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Converse rigidity: if a holomorphic self-map `φ : ℂ → ℂ` of `Metric.ball (0 : ℂ) 1`
induces a `schwarzConj w`-symmetric composition operator on `WeightedHardySpace w`, then
`φ z = deriv φ 0 * z` on `Metric.ball (0 : ℂ) 1` and `‖deriv φ 0‖ ≤ 1`. -/
theorem eq_mul_id_of_isCSymmetric_compOp {φ : ℂ → ℂ}
    (hφDiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : WeightedHardySpace w,
      ∃ g : WeightedHardySpace w, ∀ z ∈ ball (0 : ℂ) 1, g z = (1 : ℂ) * f (φ z))
    (hsym : (weightedCompOp (fun _ ↦ 1) φ hφ hmaps).IsCSymmetric (schwarzConj w)) :
    (∀ z ∈ ball (0 : ℂ) 1, φ z = deriv φ 0 * z) ∧ ‖deriv φ 0‖ ≤ 1 := by
  have hker := (isCSymmetric_schwarzConj_weightedCompOp_iff (fun _ ↦ 1) φ hφ hmaps).mp hsym
  have hφ0_diff : DifferentiableAt ℂ φ 0 :=
    hφDiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hderiv_eq : ∀ u ∈ ball (0 : ℂ) 1,
      deriv (weightedKernelSeries w) (u * φ 0) * (u * deriv φ 0) =
        ((w 1 : ℂ)⁻¹) * φ u := fun u hu ↦ by
    have hev : (fun z : ℂ ↦ weightedKernelSeries w (φ u * z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ ↦ weightedKernelSeries w (u * φ z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      simpa using (hker u hu z hz).symm
    have huφ0 : u * φ 0 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul]
      have h0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hφ (mem_ball_self zero_lt_one))
      exact (mul_le_of_le_one_left (norm_nonneg (φ 0)) (mem_ball_zero_iff.mp hu).le).trans_lt h0
    have hS_diff_lhs : DifferentiableAt ℂ (weightedKernelSeries w) (u * φ 0) :=
      (IsDiscWeight.differentiableOn_weightedKernelSeries (w := w)).differentiableAt
        (isOpen_ball.mem_nhds huφ0)
    have hS_diff_rhs : DifferentiableAt ℂ (weightedKernelSeries w) 0 :=
      (IsDiscWeight.differentiableOn_weightedKernelSeries (w := w)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hlhs : HasDerivAt (fun z : ℂ ↦ weightedKernelSeries w (u * φ z))
        (deriv (weightedKernelSeries w) (u * φ 0) * (u * deriv φ 0)) 0 := by
      have hcomp := hS_diff_lhs.hasDerivAt.comp (0 : ℂ)
        ((hφ0_diff.hasDerivAt).const_mul u)
      simpa [Function.comp_def] using hcomp
    have hrhs : HasDerivAt (fun z : ℂ ↦ weightedKernelSeries w (φ u * z))
        (((w 1 : ℂ)⁻¹) * φ u) 0 := by
      have hmul : HasDerivAt (fun z : ℂ ↦ φ u * z) (φ u) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (φ u)
      have hS0 : HasDerivAt (weightedKernelSeries w) ((w 1 : ℂ)⁻¹) (φ u * 0) := by
        simpa [mul_zero, IsDiscWeight.deriv_weightedKernelSeries_zero (w := w)] using
          hS_diff_rhs.hasDerivAt
      simpa [Function.comp_def] using hS0.comp (0 : ℂ) hmul
    exact (hlhs.congr_of_eventuallyEq hev).unique hrhs
  have hw1_ne : ((w 1 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (IsDiscWeight.pos 1).ne')
  have hφ0 : φ 0 = 0 := by
    have h0 := hderiv_eq 0 (mem_ball_self zero_lt_one)
    simp only [zero_mul, mul_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hw1_ne
  have hlin : ∀ z ∈ ball (0 : ℂ) 1, φ z = deriv φ 0 * z := fun z hz ↦ by
    have hz' := hderiv_eq z hz
    rw [hφ0, mul_zero, IsDiscWeight.deriv_weightedKernelSeries_zero (w := w)] at hz'
    have hz_mul : ((w 1 : ℂ)⁻¹) * (deriv φ 0 * z) = ((w 1 : ℂ)⁻¹) * φ z := by
      rw [← hz']
      ring
    exact (mul_left_cancel₀ hw1_ne hz_mul).symm
  refine ⟨hlin, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  let t : ℝ := (1 + ‖deriv φ 0‖⁻¹) / 2
  have hinv_lt : ‖deriv φ 0‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hinv_pos : 0 < ‖deriv φ 0‖⁻¹ := inv_pos.mpr (zero_lt_one.trans hgt)
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < 1 := by dsimp [t]; linarith
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht_pos.le]
    exact ht_lt
  have hnorm_lt : ‖φ (t : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hφ ht_ball)
  rw [hlin (t : ℂ) ht_ball, norm_mul, Complex.norm_of_nonneg ht_pos.le] at hnorm_lt
  have hprod : 1 < ‖deriv φ 0‖ * t := by
    dsimp [t]
    rw [mul_div_assoc', _root_.mul_add, mul_one, mul_inv_cancel₀ (zero_lt_one.trans hgt).ne']
    linarith
  linarith

end DilationComposition

end WeightedHardySpace

end Complex
