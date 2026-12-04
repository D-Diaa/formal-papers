/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# De Giorgi's 1968 Elliptic-System Unbounded Counterexample

This module constructs De Giorgi's 1968 counterexample showing that interior boundedness,
continuity, and $C^{0,\alpha}$ regularity fail for strongly elliptic linear divergence-form
systems in every dimension $n \ge 3$, proved unconditionally under standard Lean axioms. Explicitly,
for the bounded symmetric uniformly elliptic fourth-order tensor
`A_{iα,jβ}(x) = δ_{ij} δ_{αβ} + B_{iα}(x) B_{jβ}(x)` with
`B_{iα}(x) = (n - 2) δ_{iα} + n x_i x_α / ‖x‖²` (`x ≠ 0`) and `B_{iα}(0) = 0`, the radial vector
field `u(x) = ‖x‖^(-γ) x` at `γ = (n / 2) (1 - (4 (n - 1)² + 1)^(-1/2)) ∈ (1, n / 2)` belongs to
$H^1(B_1(0); \mathbb{R}^n)$, solves the weak divergence-form system against every smooth
compactly supported vector field on $B_1(0)$, and admits no bounded (hence no continuous or
Hölder) almost-everywhere representative on any neighbourhood of the origin.

## Main definitions

* `PaperLib.PDE.deGiorgiExponent`: De Giorgi's singular exponent
  `γ(n) = (n / 2) (1 - (4 (n - 1)² + 1)^(-1/2))`.
* `PaperLib.PDE.deGiorgiAuxMatrix`: the symmetric auxiliary matrix
  `B_{iα}(x) = (n - 2) δ_{iα} + n x_i x_α / ‖x‖²` away from the origin (`0` at `x = 0`).
* `PaperLib.PDE.deGiorgiSystemTensor`: the fourth-order symmetric elliptic system tensor
  `A_{iα,jβ}(x) = δ_{ij} δ_{αβ} + B_{iα}(x) B_{jβ}(x)`.
* `PaperLib.PDE.deGiorgiCounterexample`: De Giorgi's singular radial vector field
  `u(x) = ‖x‖^(-γ(n)) • x`.

## Main results

* `PaperLib.PDE.one_lt_deGiorgiExponent`, `PaperLib.PDE.deGiorgiExponent_lt_half`,
  `PaperLib.PDE.deGiorgiExponent_eq_zero`: strict range `1 < γ(n) < n / 2` and characteristic
  quadratic identity `γ (γ - n) + (n - 1)² (n - 2 γ)² = 0` for `n ≥ 3`.
* `PaperLib.PDE.deGiorgiSystemTensor_symm`, `PaperLib.PDE.deGiorgiSystemTensor_elliptic`: symmetry
  and strong Legendre uniform ellipticity with explicit constants `1` and `1 + n² (n - 1)`.
* `PaperLib.PDE.deGiorgiCounterexample_memLp_two`,
  `PaperLib.PDE.fderiv_deGiorgiCounterexample_memLp_two`: $H^1(B_1(0); \mathbb{R}^n)$ membership.
* `PaperLib.PDE.deGiorgiCounterexample_div_flux_eq_zero`,
  `PaperLib.PDE.deGiorgiCounterexample_isWeakSystemSolution`: pointwise divergence-free flux on
  `ℝⁿ \ {0}` and weak system solution identity on `B₁(0)`.
* `PaperLib.PDE.deGiorgiCounterexample_unbounded`,
  `PaperLib.PDE.not_exists_bdd_ae_eq_deGiorgiCounterexample`: unboundedness and failure of any
  bounded almost-everywhere representative on every open ball `B_r(0)`.

## References

* E. De Giorgi, *Un esempio di estremali discontinue per un problema variazionale di tipo
  ellittico*, Boll. Unione Mat. Ital. (4) **1** (1968), 135–137.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Annals of Mathematics Studies 105, Princeton University Press, 1983, Chapter II, Section 1,
  ISBN 0-691-08330-4.
* E. Giusti, *Direct Methods in the Calculus of Variations*, World Scientific, 2003, Chapter 9,
  Section 9.1, ISBN 981-238-043-4.

## Tags

elliptic systems, De Giorgi counterexample, regularity, Sobolev spaces, weak solutions
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### De Giorgi's 1968 elliptic-system unbounded counterexample ($n \ge 3$) -/

section DeGiorgiCounterexample

/-- De Giorgi's singular exponent `γ(n) = (n / 2) (1 - (4 (n - 1)² + 1)^(-1/2))`. -/
def deGiorgiExponent (n : ℕ) : ℝ :=
  (n : ℝ) / 2 * (1 - (Real.sqrt (4 * ((n : ℝ) - 1) ^ 2 + 1))⁻¹)

/-- Unfolding equation for `PaperLib.PDE.deGiorgiExponent`. -/
lemma deGiorgiExponent_def (n : ℕ) :
    deGiorgiExponent n = (n : ℝ) / 2 * (1 - (Real.sqrt (4 * ((n : ℝ) - 1) ^ 2 + 1))⁻¹) := by
  rw [deGiorgiExponent]

/-- For every dimension `n ≥ 3`, De Giorgi's exponent satisfies `1 < γ(n)`. -/
theorem one_lt_deGiorgiExponent {n : ℕ} (hn : 3 ≤ n) : 1 < deGiorgiExponent n := by
  rw [deGiorgiExponent_def]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  set D : ℝ := Real.sqrt (4 * ((n : ℝ) - 1) ^ 2 + 1)
  have hD_sq : D ^ 2 = 4 * ((n : ℝ) - 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hD_gt : (n : ℝ) / ((n : ℝ) - 2) < D := by
    rw [← sq_lt_sq₀ (by positivity) hD_pos.le, hD_sq, div_pow, div_lt_iff₀ (by positivity)]
    nlinarith
  have hinv_lt : D⁻¹ < ((n : ℝ) - 2) / (n : ℝ) := by
    rw [inv_lt_comm₀ hD_pos (by positivity), inv_div]
    exact hD_gt
  have hsub : 2 / (n : ℝ) < 1 - D⁻¹ := by
    have h1 : 1 - ((n : ℝ) - 2) / (n : ℝ) = 2 / (n : ℝ) := by field_simp; ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hsub (by positivity : (0 : ℝ) < (n : ℝ) / 2)
  have hcancel : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp
  linarith

/-- For every dimension `n ≥ 3`, De Giorgi's exponent is positive. -/
theorem deGiorgiExponent_pos {n : ℕ} (hn : 3 ≤ n) : 0 < deGiorgiExponent n :=
  zero_lt_one.trans (one_lt_deGiorgiExponent hn)

/-- For every dimension `n ≥ 3`, De Giorgi's exponent satisfies `γ(n) < n / 2`. -/
theorem deGiorgiExponent_lt_half {n : ℕ} (hn : 3 ≤ n) : deGiorgiExponent n < (n : ℝ) / 2 := by
  rw [deGiorgiExponent_def]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_pos : 0 < (Real.sqrt (4 * ((n : ℝ) - 1) ^ 2 + 1))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  nlinarith

/-- Characteristic quadratic identity `γ (γ - n) + (n - 1)² (n - 2 γ)² = 0` for `n ≥ 3`. -/
theorem deGiorgiExponent_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    deGiorgiExponent n * (deGiorgiExponent n - n) +
      ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2 * deGiorgiExponent n) ^ 2 = 0 := by
  rw [deGiorgiExponent_def]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set D : ℝ := Real.sqrt (4 * ((n : ℝ) - 1) ^ 2 + 1)
  have hD_sq : D ^ 2 = 4 * ((n : ℝ) - 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : (n : ℝ) - 2 * ((n : ℝ) / 2 * (1 - D⁻¹)) = (n : ℝ) * D⁻¹ := by ring
  have h2 : (n : ℝ) / 2 * (1 - D⁻¹) * ((n : ℝ) / 2 * (1 - D⁻¹) - (n : ℝ)) =
      -((n : ℝ) ^ 2 / 4) * (1 - (D ^ 2)⁻¹) := by field_simp; ring
  have h3 : (1 : ℝ) - (D ^ 2)⁻¹ = 4 * ((n : ℝ) - 1) ^ 2 * (D ^ 2)⁻¹ := by
    field_simp [hD_ne]
    linarith [hD_sq]
  rw [h1, h2, h3]
  field_simp [hD_ne]
  ring

/-- Auxiliary matrix `B_{iα}(x) = (n - 2) δ_{iα} + n x_i x_α / ‖x‖²` (`x ≠ 0`), `0` at `x = 0`. -/
def deGiorgiAuxMatrix (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i α : Fin n) : ℝ :=
  if x = 0 then 0
  else ((n : ℝ) - 2) * (if i = α then 1 else 0) + (n : ℝ) * x i * x α / ‖x‖ ^ 2

/-- Unfolding equation for `PaperLib.PDE.deGiorgiAuxMatrix`. -/
lemma deGiorgiAuxMatrix_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i α : Fin n) :
    deGiorgiAuxMatrix n x i α =
      if x = 0 then 0
      else ((n : ℝ) - 2) * (if i = α then 1 else 0) + (n : ℝ) * x i * x α / ‖x‖ ^ 2 := by
  rw [deGiorgiAuxMatrix]

/-- De Giorgi's auxiliary matrix vanishes at the origin. -/
@[simp]
lemma deGiorgiAuxMatrix_zero (n : ℕ) (i α : Fin n) : deGiorgiAuxMatrix n 0 i α = 0 := by
  simp [deGiorgiAuxMatrix_def]

/-- Evaluation of `PaperLib.PDE.deGiorgiAuxMatrix` away from the origin. -/
lemma deGiorgiAuxMatrix_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (i α : Fin n) :
    deGiorgiAuxMatrix n x i α =
      ((n : ℝ) - 2) * (if i = α then 1 else 0) + (n : ℝ) * x i * x α / ‖x‖ ^ 2 := by
  simp [deGiorgiAuxMatrix_def, hx]

/-- Symmetry `B_{iα}(x) = B_{αi}(x)` of De Giorgi's auxiliary matrix. -/
lemma deGiorgiAuxMatrix_symm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i α : Fin n) :
    deGiorgiAuxMatrix n x i α = deGiorgiAuxMatrix n x α i := by
  simp only [deGiorgiAuxMatrix_def, eq_comm, mul_right_comm]

/-- De Giorgi's fourth-order symmetric elliptic system tensor
`A_{iαjβ}(x) = δ_{ij} δ_{αβ} + B_{iα}(x) B_{jβ}(x)`. -/
def deGiorgiSystemTensor (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i α j β : Fin n) : ℝ :=
  (if i = j ∧ α = β then 1 else 0) +
    deGiorgiAuxMatrix n x i α * deGiorgiAuxMatrix n x j β

/-- Unfolding equation for `PaperLib.PDE.deGiorgiSystemTensor`. -/
lemma deGiorgiSystemTensor_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i α j β : Fin n) :
    deGiorgiSystemTensor n x i α j β =
      (if i = j ∧ α = β then 1 else 0) +
        deGiorgiAuxMatrix n x i α * deGiorgiAuxMatrix n x j β := by
  rw [deGiorgiSystemTensor]

/-- Evaluation of De Giorgi's system tensor at the origin. -/
@[simp]
lemma deGiorgiSystemTensor_zero (n : ℕ) (i α j β : Fin n) :
    deGiorgiSystemTensor n 0 i α j β = if i = j ∧ α = β then 1 else 0 := by
  simp [deGiorgiSystemTensor_def]

/-- De Giorgi's 1968 singular vector field `u(x) = ‖x‖^(-γ(n)) • x` on `ℝⁿ`. -/
def deGiorgiCounterexample (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖x‖ ^ (-deGiorgiExponent n) • x

/-- Unfolding equation for `PaperLib.PDE.deGiorgiCounterexample`. -/
lemma deGiorgiCounterexample_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    deGiorgiCounterexample n x = ‖x‖ ^ (-deGiorgiExponent n) • x := by
  rw [deGiorgiCounterexample]

/-- De Giorgi's singular vector field vanishes at the origin. -/
@[simp]
lemma deGiorgiCounterexample_zero (n : ℕ) : deGiorgiCounterexample n 0 = 0 := by
  simp [deGiorgiCounterexample_def]

/-- Coordinate evaluation of De Giorgi's singular vector field `u(x)_i = ‖x‖^(-γ(n)) x_i`. -/
@[simp]
lemma deGiorgiCounterexample_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    deGiorgiCounterexample n x i = ‖x‖ ^ (-deGiorgiExponent n) * x i := by
  rw [deGiorgiCounterexample_def]
  rfl

/-- Norm of De Giorgi's singular vector field away from the origin:
`‖u(x)‖ = ‖x‖ ^ (1 - γ(n))`. -/
lemma norm_deGiorgiCounterexample {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖deGiorgiCounterexample n x‖ = ‖x‖ ^ (1 - deGiorgiExponent n) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [deGiorgiCounterexample_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _), ← Real.rpow_add_one hnorm_pos.ne']
  congr 1
  ring

/-- Measurability of De Giorgi's singular vector field `u`. -/
@[fun_prop]
lemma measurable_deGiorgiCounterexample (n : ℕ) : Measurable (deGiorgiCounterexample n) := by
  have heq : deGiorgiCounterexample n = fun x ↦ ‖x‖ ^ (-deGiorgiExponent n) • x :=
    funext (deGiorgiCounterexample_def n)
  rw [heq]
  exact (continuous_norm.measurable.pow_const _).smul measurable_id

/-- Symmetry `A_{iαjβ}(x) = A_{jβiα}(x)` of De Giorgi's system tensor. -/
theorem deGiorgiSystemTensor_symm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i α j β : Fin n) :
    deGiorgiSystemTensor n x i α j β = deGiorgiSystemTensor n x j β i α := by
  simp only [deGiorgiSystemTensor_def, mul_comm, eq_comm]

private lemma sum_sq_deGiorgiAuxMatrix_le {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ α : Fin n, deGiorgiAuxMatrix n x i α ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hx : x = 0
  · subst hx
    simp only [deGiorgiAuxMatrix_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    nlinarith
  · have hnorm_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hx)).ne'
    have hsum : ∑ i : Fin n, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
    have hterm : ∀ i α : Fin n, deGiorgiAuxMatrix n x i α ^ 2 =
        ((n : ℝ) - 2) ^ 2 * (if i = α then 1 else 0) +
          2 * (n : ℝ) * ((n : ℝ) - 2) * (if i = α then x i ^ 2 / ‖x‖ ^ 2 else 0) +
          (n : ℝ) ^ 2 / (‖x‖ ^ 2) ^ 2 * (x i ^ 2 * x α ^ 2) := fun i α ↦ by
      rw [deGiorgiAuxMatrix_of_ne_zero hx]
      split_ifs with h
      · subst h; ring
      · ring
    refine le_of_eq ?_
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ i : Fin n, ∑ α : Fin n, (if i = α then (1 : ℝ) else 0) = (n : ℝ) := by
      simp [Finset.sum_ite_eq]
    have hs2 : ∑ i : Fin n, ∑ α : Fin n, (if i = α then x i ^ 2 / ‖x‖ ^ 2 else (0 : ℝ)) = 1 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, hsum,
        div_self hnorm_ne]
    rw [hs1, hs2, ← Finset.sum_mul, hsum]
    field_simp [hnorm_ne]
    ring

/-- **Strong Legendre ellipticity and uniform upper bound for De Giorgi's system tensor.**
For every dimension `n ≥ 3`, point `x ∈ ℝⁿ`, and matrix `ξ : Fin n → Fin n → ℝ`,
`∑_{i,α} ξ_{iα}² ≤ ∑_{i,α,j,β} A_{iαjβ}(x) ξ_{iα} ξ_{jβ} ≤ (1 + n²(n - 1)) ∑_{i,α} ξ_{iα}²`. -/
theorem deGiorgiSystemTensor_elliptic {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (ξ : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ α : Fin n, ξ i α ^ 2) ≤
        ∑ i : Fin n, ∑ α : Fin n, ∑ j : Fin n, ∑ β : Fin n,
          deGiorgiSystemTensor n x i α j β * ξ i α * ξ j β ∧
      ∑ i : Fin n, ∑ α : Fin n, ∑ j : Fin n, ∑ β : Fin n,
          deGiorgiSystemTensor n x i α j β * ξ i α * ξ j β ≤
        (1 + (n : ℝ) ^ 2 * ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ α : Fin n, ξ i α ^ 2 := by
  -- Step 1: Decompose the quadratic form into `‖ξ‖_F² + ⟨B(x), ξ⟩_F²`.
  have hform : ∑ i : Fin n, ∑ α : Fin n, ∑ j : Fin n, ∑ β : Fin n,
      deGiorgiSystemTensor n x i α j β * ξ i α * ξ j β =
      (∑ i : Fin n, ∑ α : Fin n, ξ i α ^ 2) +
        (∑ i : Fin n, ∑ α : Fin n, deGiorgiAuxMatrix n x i α * ξ i α) ^ 2 := by
    have hexp : ∀ i α j β : Fin n, deGiorgiSystemTensor n x i α j β * ξ i α * ξ j β =
        (if i = j ∧ α = β then ξ i α * ξ j β else 0) +
          (deGiorgiAuxMatrix n x i α * ξ i α) * (deGiorgiAuxMatrix n x j β * ξ j β) :=
      fun i α j β ↦ by rw [deGiorgiSystemTensor_def]; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      have h1 : ∀ j : Fin n, ∑ β : Fin n, (if i = j ∧ α = β then ξ i α * ξ j β else 0) =
          if i = j then ξ i α * ξ j α else 0 := fun j ↦ by by_cases hij : i = j <;> simp [hij]
      simp_rw [h1]
      simp [sq]
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  -- Step 2: Deduce the lower bound by nonnegativity and the upper bound by Cauchy–Schwarz.
  rw [hform]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  have hcs : (∑ i : Fin n, ∑ α : Fin n, deGiorgiAuxMatrix n x i α * ξ i α) ^ 2 ≤
      (∑ i : Fin n, ∑ α : Fin n, deGiorgiAuxMatrix n x i α ^ 2) *
        (∑ i : Fin n, ∑ α : Fin n, ξ i α ^ 2) := by
    simpa only [Fintype.sum_prod_type] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun p ↦ deGiorgiAuxMatrix n x p.1 p.2) (fun p ↦ ξ p.1 p.2)
  have hξ_nonneg : 0 ≤ ∑ i : Fin n, ∑ α : Fin n, ξ i α ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hcs.trans (mul_le_mul_of_nonneg_right (sum_sq_deGiorgiAuxMatrix_le hn x) hξ_nonneg)]

/-! #### Differentiability, Sobolev $H^1(B_1(0))$ membership, and divergence-free flux -/

private lemma contDiffAt_norm_rpow {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- Smoothness of De Giorgi's singular vector field away from the origin. -/
@[fun_prop]
lemma contDiffAt_deGiorgiCounterexample (n : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (deGiorgiCounterexample n) x := by
  have heq : deGiorgiCounterexample n = fun y ↦ ‖y‖ ^ (-deGiorgiExponent n) • y :=
    funext (deGiorgiCounterexample_def n)
  rw [heq]
  exact (contDiffAt_norm_rpow hx (-deGiorgiExponent n)).smul contDiffAt_id

private lemma hasFDerivAt_deGiorgiCounterexample {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    HasFDerivAt (deGiorgiCounterexample n)
      (‖x‖ ^ (-deGiorgiExponent n) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        ((-deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2)) • innerSL ℝ x).smulRight x) x := by
  have hsmul := (hasFDerivAt_norm_rpow_of_ne (-deGiorgiExponent n) hx).fun_smul
    (hasFDerivAt_id x)
  have heq : deGiorgiCounterexample n = fun y ↦ ‖y‖ ^ (-deGiorgiExponent n) • y :=
    funext (deGiorgiCounterexample_def n)
  rw [heq]
  exact hsmul

private lemma fderiv_deGiorgiCounterexample_coord {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (j β : Fin n) :
    fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) =
      ‖x‖ ^ (-deGiorgiExponent n) * (if j = β then 1 else 0) -
        deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2) * x j * x β := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ deGiorgiCounterexample n y j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (‖x‖ ^ (-deGiorgiExponent n) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
          ((-deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2)) • innerSL ℝ x).smulRight x))
      x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x (hasFDerivAt_deGiorgiCounterexample hx)
  rw [hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, add_apply, smul_apply]
  split_ifs with h
  · subst h; ring
  · ring

private lemma norm_fderiv_deGiorgiCounterexample_le {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖fderiv ℝ (deGiorgiCounterexample n) x‖ ≤
      (1 + deGiorgiExponent n) * ‖x‖ ^ (-deGiorgiExponent n) := by
  have hγ_pos : 0 < deGiorgiExponent n := deGiorgiExponent_pos hn
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [(hasFDerivAt_deGiorgiCounterexample hx).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have h1 : ‖‖x‖ ^ (-deGiorgiExponent n) • v‖ = ‖x‖ ^ (-deGiorgiExponent n) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
  have h2 : ‖((-deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2)) * ⟪x, v⟫_ℝ) • x‖ ≤
      deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hγ_pos,
      abs_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
    have hpow : ‖x‖ ^ (-deGiorgiExponent n - 2) * ‖x‖ * ‖x‖ = ‖x‖ ^ (-deGiorgiExponent n) := by
      rw [mul_assoc, ← sq, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnorm_pos]
      ring_nf
    calc deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2) * |⟪x, v⟫_ℝ| * ‖x‖
        ≤ deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2) * (‖x‖ * ‖v‖) * ‖x‖ := by
          gcongr
          exact abs_real_inner_le_norm x v
      _ = deGiorgiExponent n * (‖x‖ ^ (-deGiorgiExponent n - 2) * ‖x‖ * ‖x‖) * ‖v‖ := by ring
      _ = deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n) * ‖v‖ := by rw [hpow]
  calc _ ≤ ‖‖x‖ ^ (-deGiorgiExponent n) • v‖ +
        ‖((-deGiorgiExponent n * ‖x‖ ^ (-deGiorgiExponent n - 2)) * ⟪x, v⟫_ℝ) • x‖ :=
        norm_add_le _ _
    _ ≤ (1 + deGiorgiExponent n) * ‖x‖ ^ (-deGiorgiExponent n) * ‖v‖ := by linarith

private lemma ae_ne_zero_volume {n : ℕ} (hn : 3 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rw [ae_iff]
  simp

private lemma aestronglyMeasurable_ball_of_continuousOn_compl_zero {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (hn : 3 ≤ n) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContinuousOn f {0}ᶜ) :
    AEStronglyMeasurable f (volume.restrict (ball 0 1)) := by
  have hrestrict : volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {0}ᶜ) =
      volume.restrict (ball 0 1) := Measure.restrict_congr_set <| by
    filter_upwards [ae_ne_zero_volume hn] with x hx
    simp [hx]
  rw [← hrestrict]
  exact (hf.mono inter_subset_right).aestronglyMeasurable
    (measurableSet_ball.inter isOpen_compl_singleton.measurableSet)

/-- For every dimension `n ≥ 3`, De Giorgi's counterexample belongs to `L²(B_1(0))`. -/
theorem deGiorgiCounterexample_memLp_two {n : ℕ} (hn : 3 ≤ n) :
    MemLp (deGiorgiCounterexample n) 2 (volume.restrict (ball 0 1)) := by
  have hmeas : AEStronglyMeasurable (deGiorgiCounterexample n) (volume.restrict (ball 0 1)) :=
    (measurable_deGiorgiCounterexample n).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) <
      2 - 2 * deGiorgiExponent n := by
    rw [finrank_euclideanSpace_fin]
    linarith [deGiorgiExponent_lt_half hn]
  have hint :=
    integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume) hs (R := 1)
  refine hint.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hn)] with x hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_deGiorgiCounterexample hx,
    ← Real.rpow_natCast (‖x‖ ^ _) 2, ← Real.rpow_mul hnorm_pos.le]
  exact le_of_eq (congrArg (‖x‖ ^ ·) (by ring))

/-- For every dimension `n ≥ 3`, the Fréchet derivative of De Giorgi's counterexample belongs to
`L²(B_1(0))`. -/
theorem fderiv_deGiorgiCounterexample_memLp_two {n : ℕ} (hn : 3 ≤ n) :
    MemLp (fderiv ℝ (deGiorgiCounterexample n)) 2 (volume.restrict (ball 0 1)) := by
  set γ := deGiorgiExponent n
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ‖x‖ ^ (-γ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      ((-γ * ‖x‖ ^ (-γ - 2)) • innerSL ℝ x).smulRight x
  have hg_cont : ContinuousOn g ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
    have h1 := (contDiffAt_norm_rpow hx (-γ)).continuousAt
    have h2 := (contDiffAt_norm_rpow hx (-γ - 2)).continuousAt
    have h3 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-γ * ‖y‖ ^ (-γ - 2)) • innerSL ℝ y) x :=
      (continuousAt_const.mul h2).smul (innerSL ℝ).continuous.continuousAt
    exact ((h1.smul continuousAt_const).add
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).continuous₂.continuousAt.comp
          (h3.prodMk continuousAt_id))).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fderiv ℝ (deGiorgiCounterexample n))
      (volume.restrict (ball 0 1)) := by
    refine (aestronglyMeasurable_ball_of_continuousOn_compl_zero hn hg_cont).congr ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hn)] with x hx
    exact (hasFDerivAt_deGiorgiCounterexample hx).fderiv.symm
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -2 * γ := by
    rw [finrank_euclideanSpace_fin]
    linarith [deGiorgiExponent_lt_half hn]
  have hint := (integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
    hs (R := 1)).const_mul ((1 + γ) ^ 2)
  refine hint.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hn)] with x hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_deGiorgiCounterexample_le hn hx) 2).trans_eq
    ?_
  rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-γ)) 2, ← Real.rpow_mul hnorm_pos.le]
  congr 2
  ring

private def deGiorgiFlux (n : ℕ) (i α : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, ∑ β : Fin n, deGiorgiSystemTensor n y i α j β *
    fderiv ℝ (fun z ↦ deGiorgiCounterexample n z j) y (EuclideanSpace.single β 1)

private lemma deGiorgiFlux_eq_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (i α : Fin n) :
    deGiorgiFlux n i α x =
      (1 + ((n : ℝ) - 2) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * deGiorgiExponent n))) *
          ‖x‖ ^ (-deGiorgiExponent n) * (if i = α then 1 else 0) +
        ((n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * deGiorgiExponent n)) - deGiorgiExponent n) *
          ‖x‖ ^ (-deGiorgiExponent n - 2) * x i * x α := by
  dsimp only [deGiorgiFlux]
  set γ := deGiorgiExponent n
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnorm_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hnorm_pos).ne'
  have hsum : ∑ j : Fin n, x j ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hpow_div : ‖x‖ ^ (-γ) / ‖x‖ ^ 2 = ‖x‖ ^ (-γ - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_neg hnorm_pos.le,
      ← Real.rpow_add hnorm_pos]
    congr 1
  have hpow_mul : ‖x‖ ^ (-γ - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-γ) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnorm_pos]
    congr 1
    ring
  have hS : ∑ j : Fin n, ∑ β : Fin n, deGiorgiAuxMatrix n x j β *
      fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ) * ‖x‖ ^ (-γ) := by
    have hterm : ∀ j β : Fin n,
        deGiorgiAuxMatrix n x j β *
            fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) =
          ((n : ℝ) - 2) * ‖x‖ ^ (-γ) * (if j = β then 1 else 0) +
            (-γ * ((n : ℝ) - 2) * ‖x‖ ^ (-γ - 2) + (n : ℝ) * (‖x‖ ^ (-γ) / ‖x‖ ^ 2)) *
              (if j = β then x j ^ 2 else 0) +
            (-γ * (n : ℝ) * ‖x‖ ^ (-γ - 2) / ‖x‖ ^ 2) * (x j ^ 2 * x β ^ 2) := fun j β ↦ by
      rw [deGiorgiAuxMatrix_of_ne_zero hx, fderiv_deGiorgiCounterexample_coord hx]
      split_ifs with h
      · subst h; simp only [γ]; ring
      · simp only [γ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ j : Fin n, ∑ β : Fin n, (if j = β then (1 : ℝ) else 0) = (n : ℝ) := by
      simp [Finset.sum_ite_eq]
    have hs2 : ∑ j : Fin n, ∑ β : Fin n, (if j = β then x j ^ 2 else (0 : ℝ)) = ‖x‖ ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum]
    rw [hs1, hs2, ← Finset.sum_mul, hsum, hpow_div]
    calc ((n : ℝ) - 2) * ‖x‖ ^ (-γ) * (n : ℝ) +
          (-γ * ((n : ℝ) - 2) * ‖x‖ ^ (-γ - 2) + (n : ℝ) * ‖x‖ ^ (-γ - 2)) * ‖x‖ ^ 2 +
          -γ * (n : ℝ) * ‖x‖ ^ (-γ - 2) / ‖x‖ ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2)
        = ((n : ℝ) - 2) * (n : ℝ) * ‖x‖ ^ (-γ) +
          (-γ * ((n : ℝ) - 2) + (n : ℝ) - γ * (n : ℝ)) * (‖x‖ ^ (-γ - 2) * ‖x‖ ^ 2) := by
            field_simp [hnorm_ne]; ring
      _ = ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ) * ‖x‖ ^ (-γ) := by rw [hpow_mul]; ring
  have hsplit : ∑ j : Fin n, ∑ β : Fin n, deGiorgiSystemTensor n x i α j β *
      fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) =
      fderiv ℝ (fun y ↦ deGiorgiCounterexample n y i) x (EuclideanSpace.single α 1) +
        deGiorgiAuxMatrix n x i α *
          ∑ j : Fin n, ∑ β : Fin n, deGiorgiAuxMatrix n x j β *
            fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) := by
    simp_rw [deGiorgiSystemTensor_def, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    congr 1
    have h1 : ∀ j : Fin n,
        ∑ β : Fin n, (if i = j ∧ α = β then (1 : ℝ) else 0) *
          fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) =
        if i = j then fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x
          (EuclideanSpace.single α 1) else 0 := fun j ↦ by by_cases hij : i = j <;> simp [hij]
    simp_rw [h1]
    simp
  rw [hsplit, hS, fderiv_deGiorgiCounterexample_coord hx, deGiorgiAuxMatrix_of_ne_zero hx]
  have hdiv : (n : ℝ) * x i * x α / ‖x‖ ^ 2 *
      (((n : ℝ) - 1) * ((n : ℝ) - 2 * γ) * ‖x‖ ^ (-γ)) =
      (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * γ)) * ‖x‖ ^ (-γ - 2) * x i * x α := by
    rw [← hpow_div]
    ring
  rw [add_mul, hdiv]
  ring

/-- **Classical divergence-free flux of De Giorgi's counterexample away from the origin.**
For every dimension `n ≥ 3`, every nonzero `x ∈ ℝⁿ`, and every component `i : Fin n`, the classical
divergence of the system flux `F_{iα}(y) = ∑_{j,β} A_{iαjβ}(y) ∂_β u_j(y)` vanishes at `x`. -/
theorem deGiorgiCounterexample_div_flux_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i : Fin n) :
    let F : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i α y ↦
      ∑ j : Fin n, ∑ β : Fin n, deGiorgiSystemTensor n y i α j β *
        fderiv ℝ (fun z ↦ deGiorgiCounterexample n z j) y (EuclideanSpace.single β 1)
    ∑ α : Fin n, fderiv ℝ (fun y ↦ F i α y) x (EuclideanSpace.single α 1) = 0 := by
  intro F
  change ∑ α : Fin n, fderiv ℝ (deGiorgiFlux n i α) x (EuclideanSpace.single α 1) = 0
  set γ := deGiorgiExponent n
  set c₀ := ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ)
  set A₁ := 1 + ((n : ℝ) - 2) * c₀
  set A₂ := (n : ℝ) * c₀ - γ
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsum : ∑ α : Fin n, x α ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hpow : ‖x‖ ^ (-γ - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (-γ - 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnorm_pos]
    congr 1
    ring
  -- Step 1: Differentiate the explicit radial representation of `F i α` at `x ≠ 0`.
  have hfderiv_F : ∀ α : Fin n,
      fderiv ℝ (deGiorgiFlux n i α) x (EuclideanSpace.single α 1) =
        A₁ * (-γ * ‖x‖ ^ (-γ - 2) * x α) * (if i = α then 1 else 0) +
          A₂ * (((-γ - 2) * ‖x‖ ^ (-γ - 4) * x α) * (x i * x α) +
            ‖x‖ ^ (-γ - 2) * ((if i = α then 1 else 0) * x α + x i)) := fun α ↦ by
    set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      A₁ * ‖y‖ ^ (-γ) * (if i = α then 1 else 0) + A₂ * (‖y‖ ^ (-γ - 2) * (y i * y α))
    have hev : deGiorgiFlux n i α =ᶠ[𝓝 x] G := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      simpa only [G, A₁, A₂, c₀, γ, mul_assoc] using deGiorgiFlux_eq_of_ne_zero hy i α
    rw [hev.fderiv_eq]
    have hd1 := hasFDerivAt_norm_rpow_of_ne (-γ) hx
    have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-γ - 2))
        (((-γ - 2) * ‖x‖ ^ (-γ - 4)) • innerSL ℝ x) x := by
      have h := hasFDerivAt_norm_rpow_of_ne (-γ - 2) hx
      rwa [show -γ - 2 - 2 = -γ - 4 by ring] at h
    have hd_coord : ∀ k : Fin n,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hd : HasFDerivAt G _ x :=
      ((hd1.const_mul A₁).mul_const (if i = α then (1 : ℝ) else 0)).add
        ((hd2.mul ((hd_coord i).mul (hd_coord α))).const_mul A₂)
    rw [hd.fderiv]
    simp only [add_apply, smul_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
      PiLp.proj_apply, PiLp.single_apply, Pi.mul_apply, smul_eq_mul, ↓reduceIte, mul_one]
    ring
  -- Step 2: Sum over `α : Fin n` and cancel via the characteristic quadratic identity for `γ`.
  simp_rw [hfderiv_F, Finset.sum_add_distrib]
  have hs1 : ∑ α : Fin n, A₁ * (-γ * ‖x‖ ^ (-γ - 2) * x α) * (if i = α then 1 else 0) =
      A₁ * (-γ * ‖x‖ ^ (-γ - 2) * x i) := by simp [mul_ite]
  have hs2 : ∑ α : Fin n, A₂ * (((-γ - 2) * ‖x‖ ^ (-γ - 4) * x α) * (x i * x α) +
      ‖x‖ ^ (-γ - 2) * ((if i = α then 1 else 0) * x α + x i)) =
      A₂ * (((n : ℝ) - 1 - γ) * ‖x‖ ^ (-γ - 2) * x i) := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have ht1 : ∑ α : Fin n, ((-γ - 2) * ‖x‖ ^ (-γ - 4) * x α) * (x i * x α) =
        (-γ - 2) * ‖x‖ ^ (-γ - 2) * x i := by
      have heq : ∀ α : Fin n, ((-γ - 2) * ‖x‖ ^ (-γ - 4) * x α) * (x i * x α) =
          ((-γ - 2) * ‖x‖ ^ (-γ - 4) * x i) * x α ^ 2 := fun _ ↦ by ring
      simp_rw [heq, ← Finset.mul_sum, hsum]
      calc (-γ - 2) * ‖x‖ ^ (-γ - 4) * x i * ‖x‖ ^ 2
          = (-γ - 2) * (‖x‖ ^ (-γ - 4) * ‖x‖ ^ 2) * x i := by ring
        _ = (-γ - 2) * ‖x‖ ^ (-γ - 2) * x i := by rw [hpow]
    have ht2 : ∑ α : Fin n, ‖x‖ ^ (-γ - 2) * ((if i = α then 1 else 0) * x α) =
        ‖x‖ ^ (-γ - 2) * x i := by simp [mul_ite]
    have ht3 : ∑ _α : Fin n, ‖x‖ ^ (-γ - 2) * x i = (n : ℝ) * (‖x‖ ^ (-γ - 2) * x i) := by simp
    rw [ht1, ht2, ht3]
    ring
  rw [hs1, hs2]
  have hchar : A₁ * (-γ) + A₂ * ((n : ℝ) - 1 - γ) = 0 := by
    have hzero := deGiorgiExponent_eq_zero hn
    dsimp only [A₁, A₂, c₀, γ]
    linarith [show (1 + ((n : ℝ) - 2) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * deGiorgiExponent n))) *
        (-deGiorgiExponent n) +
        ((n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * deGiorgiExponent n)) - deGiorgiExponent n) *
        ((n : ℝ) - 1 - deGiorgiExponent n) =
        deGiorgiExponent n * (deGiorgiExponent n - n) +
          ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2 * deGiorgiExponent n) ^ 2 by ring]
  calc _ = (A₁ * (-γ) + A₂ * ((n : ℝ) - 1 - γ)) * (‖x‖ ^ (-γ - 2) * x i) := by ring
    _ = 0 := by rw [hchar, zero_mul]

private lemma deGiorgiFlux_contDiffAt_and_bound {n : ℕ} (i α : Fin n) :
    let γ := deGiorgiExponent n
    let c₀ := ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ)
    let C_F := |1 + ((n : ℝ) - 2) * c₀| + |(n : ℝ) * c₀ - γ|
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ContDiffAt ℝ ∞ (deGiorgiFlux n i α) x) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → |deGiorgiFlux n i α x| ≤ C_F * ‖x‖ ^ (-γ) := by
  intro γ c₀ C_F
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (1 + ((n : ℝ) - 2) * c₀) * ‖y‖ ^ (-γ) * (if i = α then 1 else 0) +
        ((n : ℝ) * c₀ - γ) * ‖y‖ ^ (-γ - 2) * y i * y α
    have hev : deGiorgiFlux n i α =ᶠ[𝓝 x] G := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact deGiorgiFlux_eq_of_ne_zero hy i α
    exact (((contDiffAt_const.mul (contDiffAt_norm_rpow hx (-γ))).mul
      contDiffAt_const).add
        ((((contDiffAt_const.mul (contDiffAt_norm_rpow hx (-γ - 2))).mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt)).mul
          (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffAt)).congr_of_eventuallyEq hev
  · rw [deGiorgiFlux_eq_of_ne_zero hx i α]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxα : |x α| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x α
    have hpow : ‖x‖ ^ (-γ - 2) * ‖x‖ * ‖x‖ = ‖x‖ ^ (-γ) := by
      rw [mul_assoc, ← sq, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnorm_pos]
      congr 1
      ring
    have h1 : |(1 + ((n : ℝ) - 2) * c₀) * ‖x‖ ^ (-γ) * (if i = α then 1 else 0)| ≤
        |1 + ((n : ℝ) - 2) * c₀| * ‖x‖ ^ (-γ) := by
      split_ifs
      · rw [mul_one, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
      · simp only [mul_zero, abs_zero]
        exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hnorm_pos.le _)
    have h2 : |((n : ℝ) * c₀ - γ) * ‖x‖ ^ (-γ - 2) * x i * x α| ≤
        |(n : ℝ) * c₀ - γ| * ‖x‖ ^ (-γ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
      calc |(n : ℝ) * c₀ - γ| * ‖x‖ ^ (-γ - 2) * |x i| * |x α|
          ≤ |(n : ℝ) * c₀ - γ| * ‖x‖ ^ (-γ - 2) * ‖x‖ * ‖x‖ := by gcongr
        _ = |(n : ℝ) * c₀ - γ| * (‖x‖ ^ (-γ - 2) * ‖x‖ * ‖x‖) := by ring
        _ = |(n : ℝ) * c₀ - γ| * ‖x‖ ^ (-γ) := by rw [hpow]
    calc _ ≤ |(1 + ((n : ℝ) - 2) * c₀) * ‖x‖ ^ (-γ) * (if i = α then 1 else 0)| +
            |((n : ℝ) * c₀ - γ) * ‖x‖ ^ (-γ - 2) * x i * x α| := abs_add_le _ _
      _ ≤ C_F * ‖x‖ ^ (-γ) := by dsimp only [C_F]; linarith

private lemma abs_fderiv_single_le_norm_gradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : Fin n) :
    |fderiv ℝ f x (EuclideanSpace.single α 1)| ≤ ‖∇ f x‖ := by
  rw [← inner_gradient_left]
  exact (abs_real_inner_le_norm _ _).trans (by simp)

private lemma integrableOn_deGiorgiFlux_sum {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    IntegrableOn
      (fun x ↦ ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1))
      (ball 0 1) volume := by
  obtain ⟨M₀, -, -, hψ_grad⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hsupp
  set γ := deGiorgiExponent n
  set c₀ := ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ)
  set C_F := |1 + ((n : ℝ) - 2) * c₀| + |(n : ℝ) * c₀ - γ|
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -γ := by
    rw [finrank_euclideanSpace_fin]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [deGiorgiExponent_lt_half hn]
  have hdom := (integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
    hs (R := 1)).const_mul ((n : ℝ) * C_F * M₀)
  have hcont : ContinuousOn
      (fun x ↦ ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    (tendsto_finsetSum _ fun α _ ↦
      ((deGiorgiFlux_contDiffAt_and_bound i α).1 x hx).continuousAt.mul
        (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt)).mono_left
      nhdsWithin_le_nhds
  have hmeas := aestronglyMeasurable_ball_of_continuousOn_compl_zero hn hcont
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hn)] with x hx
  rw [Real.norm_eq_abs]
  calc |∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)|
      ≤ ∑ α : Fin n, |deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin n, (C_F * ‖x‖ ^ (-γ)) * M₀ := Finset.sum_le_sum fun α _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((deGiorgiFlux_contDiffAt_and_bound i α).2 x hx)
          ((abs_fderiv_single_le_norm_gradient ψ x α).trans (hψ_grad x)) (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
    _ = (n : ℝ) * C_F * M₀ * ‖x‖ ^ (-γ) := by simp; ring

/-- Integration-by-parts identity for De Giorgi's flux against `χ * ψ` when `χ` vanishes on a
closed ball around the origin. -/
private lemma deGiorgi_radial_cutoff_ibp {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {ψ χ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ball 0 1) (hχ : ContDiff ℝ ∞ χ) {ε : ℝ} (hε : 0 < ε)
    (hχ0 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, χ x = 0) :
    (∫ x in ball 0 1,
        χ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
      (∫ x, ψ x *
        ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)) = 0 := by
  have hF_cd := fun α ↦ (deGiorgiFlux_contDiffAt_and_bound i α).1
  have hχ_ev0 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε,
      χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := fun x hx ↦
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hχ0 y (ball_subset_closedBall hy)
  have hχ_fd0 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε, fderiv ℝ χ x = 0 := fun x hx ↦ by
    rw [(hχ_ev0 x hx).fderiv_eq, fderiv_const_apply]
  -- Step 1: Integrate `deGiorgiFlux n i α * ∂_α(χ * ψ)` by parts using `χ * ψ = 0` near `0`.
  have hφ_cd : ContDiff ℝ 1 (fun x ↦ χ x * ψ x) := (hχ.mul hψ).of_le (by simp)
  have hφ_supp : HasCompactSupport (fun x ↦ χ x * ψ x) := hsupp.mul_left
  have hts_compl : ∀ x ∈ tsupport (fun y ↦ χ y * ψ y), x ≠ 0 := by
    intro x hx h0
    subst h0
    have hev : (fun y ↦ χ y * ψ y) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (0 : ℝ) :=
      (hχ_ev0 0 (mem_ball_self hε)).mono fun y hy ↦ by simp [hy]
    exact notMem_tsupport_iff_eventuallyEq.2 hev hx
  have hibp : ∀ α : Fin n,
      ∫ x, deGiorgiFlux n i α x * fderiv ℝ (fun y ↦ χ y * ψ y) x (EuclideanSpace.single α 1) =
        -∫ x, fderiv ℝ (deGiorgiFlux n i α) x (EuclideanSpace.single α 1) * (χ x * ψ x) := by
    intro α
    simpa only [ContinuousLinearMap.mul_apply'] using
      integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
        (ContinuousLinearMap.mul ℝ ℝ)
        (fun x hx ↦ ((hF_cd α x (hts_compl x hx)).of_le (by simp))) hφ_cd hφ_supp
        (EuclideanSpace.single α 1)
  have hdiv_zero :
      ∑ α : Fin n,
        ∫ x, fderiv ℝ (deGiorgiFlux n i α) x (EuclideanSpace.single α 1) * (χ x * ψ x) = 0 := by
    have hint_rhs : ∀ α : Fin n, Integrable
        (fun x ↦ fderiv ℝ (deGiorgiFlux n i α) x (EuclideanSpace.single α 1) * (χ x * ψ x)) := by
      intro α
      refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun x ↦ ?_)
        hφ_supp.mul_left
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε
      · exact (continuousAt_const (y := (0 : ℝ))).congr <|
          (hχ_ev0 x hx).mono fun y hy ↦ by simp [hy]
      · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ mem_ball_self hε)
        exact (((hF_cd α x hx0).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          continuousAt_const).mul (hχ.continuous.mul hψ.continuous).continuousAt
    rw [← integral_finsetSum _ fun α _ ↦ hint_rhs α]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul]
    by_cases hx0 : x = 0
    · subst hx0
      simp [hχ0 0 (mem_closedBall_self hε.le)]
    · rw [show ∑ α : Fin n, fderiv ℝ (deGiorgiFlux n i α) x (EuclideanSpace.single α 1) = 0 from
        deGiorgiCounterexample_div_flux_eq_zero hn hx0 i, zero_mul, Pi.zero_apply]
  -- Step 2: Expand `∂_α(χ * ψ) = χ ∂_αψ + ψ ∂_αχ` and restrict the `χ` integral to `B₁(0)`.
  have hexpand : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ α : Fin n,
        deGiorgiFlux n i α x * fderiv ℝ (fun y ↦ χ y * ψ y) x (EuclideanSpace.single α 1)) =
        χ x * (∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
          ψ x * (∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)) := by
    intro x
    have hfd : fderiv ℝ (fun y ↦ χ y * ψ y) x =
        χ x • fderiv ℝ ψ x + ψ x • fderiv ℝ χ x := by
      have hd := ((hχ.differentiable (by simp) x).hasFDerivAt).fun_mul
        ((hψ.differentiable (by simp) x).hasFDerivAt)
      rw [hd.fderiv]
    simp_rw [hfd, add_apply, smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hint1 : Integrable (fun x ↦
      χ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun x ↦ ?_)
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
        by_contra hnot
        simp [fderiv_of_notMem_tsupport ℝ hnot] at hx)
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε
    · exact (continuousAt_const (y := (0 : ℝ))).congr <|
        (hχ_ev0 x hx).mono fun y hy ↦ by simp [hy]
    · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ mem_ball_self hε)
      exact hχ.continuous.continuousAt.mul (tendsto_finsetSum _ fun α _ ↦
        (hF_cd α x hx0).continuousAt.mul
          (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt))
  have hint2 : Integrable (fun x ↦
      ψ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun x ↦ ?_)
      hsupp.mul_right
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε
    · exact (continuousAt_const (y := (0 : ℝ))).congr <|
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by simp [hχ_fd0 y hy]
    · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ mem_ball_self hε)
      exact hψ.continuous.continuousAt.mul (tendsto_finsetSum _ fun α _ ↦
        (hF_cd α x hx0).continuousAt.mul
          (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt))
  have hI1_eq :
      (∫ x in ball 0 1,
        χ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
      ∫ x, χ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [fderiv_of_notMem_tsupport ℝ fun hmem ↦ hx (hts hmem)]
  have hsum_lhs :
      ∫ x, ∑ α : Fin n,
        deGiorgiFlux n i α x * fderiv ℝ (fun y ↦ χ y * ψ y) x (EuclideanSpace.single α 1) = 0 := by
    have hint_α : ∀ α : Fin n, Integrable
        (fun x ↦ deGiorgiFlux n i α x *
          fderiv ℝ (fun y ↦ χ y * ψ y) x (EuclideanSpace.single α 1)) :=
      fun α ↦ Continuous.integrable_of_hasCompactSupport
        (continuous_iff_continuousAt.2 fun x ↦ by
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε
          · exact (continuousAt_const (y := (0 : ℝ))).congr <|
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
                have hfd0 : fderiv ℝ (fun z ↦ χ z * ψ z) y = 0 := by
                  have hev : (fun z ↦ χ z * ψ z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
                    (hχ_ev0 y hy).mono fun z hz ↦ by simp [hz]
                  rw [hev.fderiv_eq, fderiv_const_apply]
                simp [hfd0]
          · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ mem_ball_self hε)
            exact (hF_cd α x hx0).continuousAt.mul
              (((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt))
        (hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single α 1)).mul_left
    rw [integral_finsetSum _ fun α _ ↦ hint_α α]
    simp_rw [hibp, Finset.sum_neg_distrib, hdiv_zero, neg_zero]
  rw [hI1_eq, ← integral_add hint1 hint2]
  simpa only [hexpand] using hsum_lhs

private lemma exists_radial_annulus_cutoff (n : ℕ) :
    ∃ c_cut ≥ 0, ∀ ε > 0, ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, χ x = 0) ∧
      (∀ x, 2 * ε < ‖x‖ → χ x = 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε, fderiv ℝ χ x = 0) ∧
      (∀ x, 2 * ε < ‖x‖ → fderiv ℝ χ x = 0) ∧
      (∀ x α, |fderiv ℝ χ x (EuclideanSpace.single α 1)| ≤ c_cut / ε) := by
  obtain ⟨c_cut, hc_cut_nonneg, hcut⟩ :=
    exists_cutoff_fderiv_bound (E := EuclideanSpace ℝ (Fin n))
  refine ⟨c_cut, hc_cut_nonneg, fun ε hε ↦ ?_⟩
  obtain ⟨ρ, ρ', hρ_cd, hρ_range, hρ_one, hρ_zero, hρ_fd, hρ_bd⟩ := hcut 0 ε hε
  refine ⟨fun x ↦ 1 - ρ x, contDiff_const.sub (hρ_cd ⊤), fun x ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x α ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hρ_range x
    exact ⟨by linarith, by linarith⟩
  · simp [hρ_one x hx]
  · simp [hρ_zero x (by simpa [dist_zero_right] using hx)]
  · have hev : (fun y ↦ 1 - ρ y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
        simp [hρ_one y (ball_subset_closedBall hy)]
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hev : (fun y ↦ 1 - ρ y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
        fun y hy ↦ by simp [hρ_zero y (by simpa [dist_zero_right] using hy)]
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hfd : HasFDerivAt (fun y ↦ 1 - ρ y) (-ρ' x) x :=
      (hasFDerivAt_const (1 : ℝ) x).sub (hρ_fd x) |>.congr_fderiv (by simp)
    rw [hfd.fderiv, neg_apply, abs_neg]
    calc |ρ' x (EuclideanSpace.single α 1)|
        = ‖ρ' x (EuclideanSpace.single α 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ρ' x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) α (1 : ℝ)‖ := (ρ' x).le_opNorm _
      _ ≤ (c_cut * ε⁻¹) * 1 := by
          gcongr
          · exact hρ_bd x
          · simp
      _ = c_cut / ε := by ring

private lemma norm_annulus_cutoff_flux_integral_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {ψ χ : EuclideanSpace ℝ (Fin n) → ℝ} {M₀ c_cut ε : ℝ} (hM₀ : 0 ≤ M₀) (hc_cut : 0 ≤ c_cut)
    (hε : 0 < ε) (hψ_bd : ∀ x, |ψ x| ≤ M₀)
    (hχ_fd0_in : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε, fderiv ℝ χ x = 0)
    (hχ_fd0_out : ∀ x, 2 * ε < ‖x‖ → fderiv ℝ χ x = 0)
    (hχ_fd_bd : ∀ x α, |fderiv ℝ χ x (EuclideanSpace.single α 1)| ≤ c_cut / ε) :
    let γ := deGiorgiExponent n
    let c₀ := ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ)
    let C_F := |1 + ((n : ℝ) - 2) * c₀| + |(n : ℝ) * c₀ - γ|
    let V₁ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    ‖∫ x, ψ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)‖ ≤
      M₀ * (n : ℝ) * C_F * c_cut * ((2 : ℝ) ^ n * V₁) * ε ^ ((n : ℝ) - 1 - γ) := by
  intro γ c₀ C_F V₁
  have hγ_pos : 0 < γ := deGiorgiExponent_pos hn
  have hF_bd := fun α ↦ (deGiorgiFlux_contDiffAt_and_bound i α).2
  have hI2_ball :
      (∫ x, ψ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)) =
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ε),
        ψ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hx
      simp [hχ_fd0_out x hx]).symm
  rw [hI2_ball]
  have hpt_bd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ε),
      ‖ψ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)‖ ≤
        M₀ * (n : ℝ) * C_F * c_cut * ε ^ (-γ - 1) := fun x _ ↦ by
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε
    · simp only [hχ_fd0_in x hx, zero_apply, mul_zero, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _)
    · have hx_ge : ε ≤ ‖x‖ := not_lt.1 (mem_ball_zero_iff.not.1 hx)
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hε.trans_le hx_ge).ne'
      have hrpow_le : ‖x‖ ^ (-γ) ≤ ε ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hε hx_ge (neg_nonpos.2 hγ_pos.le)
      rw [Real.norm_eq_abs, abs_mul]
      have hsum_bd :
          |∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)| ≤
            (n : ℝ) * (C_F * ε ^ (-γ)) * (c_cut / ε) := by
        calc |∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)|
            ≤ ∑ α : Fin n, |deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin n, (C_F * ε ^ (-γ)) * (c_cut / ε) := Finset.sum_le_sum fun α _ ↦ by
              rw [abs_mul]
              exact mul_le_mul ((hF_bd α x hx0).trans
                (mul_le_mul_of_nonneg_left hrpow_le (by positivity))) (hχ_fd_bd x α)
                (abs_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _))
          _ = (n : ℝ) * (C_F * ε ^ (-γ)) * (c_cut / ε) := by simp; ring
      have hpow_eq : ε ^ (-γ) / ε = ε ^ (-γ - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one ε, ← Real.rpow_add hε]
        ring_nf
      calc |ψ x| * |∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ χ x (EuclideanSpace.single α 1)|
          ≤ M₀ * ((n : ℝ) * (C_F * ε ^ (-γ)) * (c_cut / ε)) :=
            mul_le_mul (hψ_bd x) hsum_bd (abs_nonneg _) hM₀
        _ = M₀ * (n : ℝ) * C_F * c_cut * (ε ^ (-γ) / ε) := by ring
        _ = M₀ * (n : ℝ) * C_F * c_cut * ε ^ (-γ - 1) := by rw [hpow_eq]
  have hvol : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ε)) =
      (2 * ε) ^ n * V₁ := by
    dsimp only [V₁]
    rw [measureReal_def, Measure.addHaar_closedBall' volume 0 (by positivity),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      measureReal_def]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hpt_bd).trans_eq ?_
  rw [hvol, mul_pow, ← Real.rpow_natCast ε n]
  have hpow_comb : ε ^ (-γ - 1) * ε ^ (n : ℝ) = ε ^ ((n : ℝ) - 1 - γ) := by
    rw [← Real.rpow_add hε]
    ring_nf
  calc M₀ * (n : ℝ) * C_F * c_cut * ε ^ (-γ - 1) * ((2 : ℝ) ^ n * ε ^ (n : ℝ) * V₁)
      = M₀ * (n : ℝ) * C_F * c_cut * ((2 : ℝ) ^ n * V₁) * (ε ^ (-γ - 1) * ε ^ (n : ℝ)) := by
        ring
    _ = M₀ * (n : ℝ) * C_F * c_cut * ((2 : ℝ) ^ n * V₁) * ε ^ ((n : ℝ) - 1 - γ) := by
        rw [hpow_comb]

private lemma deGiorgiCounterexample_weak_component {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ball 0 1) :
    ∫ x in ball 0 1,
      ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1) = 0 := by
  set γ := deGiorgiExponent n
  set c₀ := ((n : ℝ) - 1) * ((n : ℝ) - 2 * γ)
  set C_F := |1 + ((n : ℝ) - 2) * c₀| + |(n : ℝ) * c₀ - γ|
  obtain ⟨M₀, hM₀_nonneg, hψ_bd, -⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hsupp
  obtain ⟨c_cut, hc_cut_nonneg, hcut_eps⟩ := exists_radial_annulus_cutoff n
  -- Step 1: Form excised radial cutoffs `χ_k` vanishing on `closedBall 0 (ε_k)`.
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 4)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ inv_pos.2 (by positivity)
  choose χ hχ_cd hχ_range hχ_zero hχ_one hχ_fd0_in hχ_fd0_out hχ_fd_bd using
    fun k ↦ hcut_eps (ε k) (hε_pos k)
  let I₁ : ℕ → ℝ := fun k ↦
    ∫ x in ball 0 1,
      χ k x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)
  let I₂ : ℕ → ℝ := fun k ↦
    ∫ x, ψ x * ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ (χ k) x (EuclideanSpace.single α 1)
  have hIBP : ∀ k, I₁ k + I₂ k = 0 := fun k ↦
    deGiorgi_radial_cutoff_ibp hn i hψ hsupp hts (hχ_cd k) (hε_pos k) (hχ_zero k)
  -- Step 2: Pass `I₁ k` to the limit via dominated convergence.
  have hI₁_tendsto : Tendsto I₁ atTop
      (𝓝 (∫ x in ball 0 1,
        ∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1))) := by
    have hint_sum := integrableOn_deGiorgiFlux_sum hn i hψ hsupp
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |∑ α : Fin n, deGiorgiFlux n i α x * fderiv ℝ ψ x (EuclideanSpace.single α 1)|)
      (fun k ↦ ((hχ_cd k).continuous.aestronglyMeasurable).mul hint_sum.aestronglyMeasurable)
      hint_sum.norm (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_range k x).1]
      exact (mul_le_mul_of_nonneg_right (hχ_range k x).2 (abs_nonneg _)).trans (by rw [one_mul])
    · filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hn)] with x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖x‖)
      have hev : ∀ᶠ k in atTop, χ k x = 1 := by
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        refine hχ_one k x ?_
        have hlt : 2 / ‖x‖ < (k : ℝ) + 4 := by
          have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hmul : 2 < ((k : ℝ) + 4) * ‖x‖ := (div_lt_iff₀ (norm_pos_iff.2 hx)).1 hlt
        dsimp only [ε]
        rw [mul_inv_lt_iff₀ (by positivity)]
        linarith
      exact Tendsto.congr' (hev.mono fun k hk ↦ by simp [hk]) tendsto_const_nhds
  -- Step 3: Show the annulus error `I₂ k` decays as `O((ε k)^(n - 1 - γ)) → 0`.
  have hI₂_tendsto : Tendsto I₂ atTop (𝓝 0) := by
    set V₁ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    set K_err := M₀ * (n : ℝ) * C_F * c_cut * ((2 : ℝ) ^ n * V₁)
    have hexp_pos : 0 < (n : ℝ) - 1 - γ := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [deGiorgiExponent_lt_half hn]
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow_tendsto : Tendsto (fun k ↦ K_err * (ε k) ^ ((n : ℝ) - 1 - γ)) atTop (𝓝 0) := by
      have h1 := ((Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)).tendsto.comp
        hε_tendsto).const_mul K_err
      simpa only [Function.comp_apply, Real.zero_rpow hexp_pos.ne', mul_zero] using h1
    refine squeeze_zero_norm (fun k ↦ ?_) hpow_tendsto
    exact norm_annulus_cutoff_flux_integral_le hn i hM₀_nonneg hc_cut_nonneg (hε_pos k) hψ_bd
      (hχ_fd0_in k) (hχ_fd0_out k) (hχ_fd_bd k)
  -- Step 4: Conclude by uniqueness of limits since `I₁ k = -I₂ k`.
  have hI₁_zero : Tendsto I₁ atTop (𝓝 0) := by
    have hneg : I₁ = fun k ↦ -I₂ k := funext fun k ↦ by linarith [hIBP k]
    rw [hneg]
    simpa only [neg_zero] using hI₂_tendsto.neg
  exact tendsto_nhds_unique hI₁_tendsto hI₁_zero

/-- **De Giorgi's 1968 weak elliptic system solution.** In every dimension `n ≥ 3`,
`u(x) = ‖x‖^(-γ(n)) x` is a weak solution in `H¹(B_1(0))` of the strongly elliptic symmetric
system `-∂_α (A_{iαjβ}(x) ∂_β u_j) = 0` on `B_1(0)`: the energy pairing vanishes against every
smooth vector test field `φ ∈ C_c^∞(B_1(0); ℝⁿ)`. -/
theorem deGiorgiCounterexample_isWeakSystemSolution {n : ℕ} (hn : 3 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (hts : tsupport φ ⊆ ball 0 1) :
    ∫ x in ball 0 1,
      ∑ i : Fin n, ∑ α : Fin n, ∑ j : Fin n, ∑ β : Fin n,
        deGiorgiSystemTensor n x i α j β *
          fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) *
          fderiv ℝ (fun y ↦ φ y i) x (EuclideanSpace.single α 1) = 0 := by
  have hrewrite : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, ∑ α : Fin n, ∑ j : Fin n, ∑ β : Fin n,
        deGiorgiSystemTensor n x i α j β *
          fderiv ℝ (fun y ↦ deGiorgiCounterexample n y j) x (EuclideanSpace.single β 1) *
          fderiv ℝ (fun y ↦ φ y i) x (EuclideanSpace.single α 1)) =
      ∑ i : Fin n, ∑ α : Fin n,
        deGiorgiFlux n i α x * fderiv ℝ (fun y ↦ φ y i) x (EuclideanSpace.single α 1) :=
    fun x ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by
      simp only [deGiorgiFlux, Finset.sum_mul]
  simp_rw [hrewrite]
  have hψ : ∀ i : Fin n, ContDiff ℝ ∞ (fun y ↦ φ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ
  have hψ_supp : ∀ i : Fin n, HasCompactSupport (fun y ↦ φ y i) :=
    fun i ↦ hsupp.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) i) (map_zero _)
  rw [integral_finsetSum _ fun i _ ↦ integrableOn_deGiorgiFlux_sum hn i (hψ i) (hψ_supp i)]
  refine Finset.sum_eq_zero fun i _ ↦ deGiorgiCounterexample_weak_component hn i (hψ i) (hψ_supp i)
    ((tsupport_comp_subset (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)) φ).trans hts)

/-! #### Unboundedness and failure of bounded / continuous / Hölder representatives -/

/-- **Non-existence of bounded almost-everywhere representatives for De Giorgi's counterexample.**
In every dimension `n ≥ 3` and on every open ball `B_r(0)` (`r > 0`), no function agreeing with
`deGiorgiCounterexample n` Lebesgue-almost everywhere on `B_r(0)` is bounded on `B_r(0)` (and hence
none is continuous or Hölder continuous on `B_r(0)`). -/
theorem not_exists_bdd_ae_eq_deGiorgiCounterexample {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      v =ᵐ[volume.restrict (ball 0 r)] deGiorgiCounterexample n ∧
      ∃ M : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖v x‖ ≤ M := by
  rintro ⟨v, hvae, M, hM⟩
  have hα_pos : 0 < deGiorgiExponent n - 1 := sub_pos.2 (one_lt_deGiorgiExponent hn)
  set K : ℝ := max M 0 + 1
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min (r / 2) (K ^ (-(deGiorgiExponent n - 1)⁻¹))
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (Real.rpow_pos_of_pos hK_pos _)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ ball 0 r :=
    ball_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr)).le
  have : NeBot (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) δ))) :=
    ae_restrict_neBot.2 (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self hδ_pos⟩)
  obtain ⟨x, hvx, hx0, hxδ⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset hsub hvae).and
      ((ae_restrict_of_ae (ae_ne_zero_volume hn)).and
        (self_mem_ae_restrict measurableSet_ball))).exists
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hx_lt : ‖x‖ < K ^ (-(deGiorgiExponent n - 1)⁻¹) :=
    (mem_ball_zero_iff.1 hxδ).trans_le (min_le_right _ _)
  have hnorm_u : ‖deGiorgiCounterexample n x‖ = ‖x‖ ^ (-(deGiorgiExponent n - 1)) := by
    rw [norm_deGiorgiCounterexample hx0]
    congr 1
    ring
  have hgt : K < ‖deGiorgiCounterexample n x‖ := by
    rw [hnorm_u]
    have hpow := Real.rpow_lt_rpow_of_neg hnorm_pos hx_lt (neg_neg_of_pos hα_pos)
    have hcancel : (K ^ (-(deGiorgiExponent n - 1)⁻¹)) ^ (-(deGiorgiExponent n - 1)) = K := by
      rw [← Real.rpow_mul hK_pos.le, neg_mul_neg, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    rwa [hcancel] at hpow
  have hle : ‖v x‖ ≤ M := hM x (hsub hxδ)
  rw [hvx] at hle
  linarith [le_max_left M 0]

/-- **Unboundedness of De Giorgi's counterexample near the origin.** In every dimension `n ≥ 3` and
on every open ball `B_r(0)` (`r > 0`), `deGiorgiCounterexample n` is unbounded. -/
theorem deGiorgiCounterexample_unbounded {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ M : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖deGiorgiCounterexample n x‖ ≤ M :=
  fun h ↦ not_exists_bdd_ae_eq_deGiorgiCounterexample hn hr ⟨deGiorgiCounterexample n, .rfl, h⟩

end DeGiorgiCounterexample

end PaperLib.PDE

end
