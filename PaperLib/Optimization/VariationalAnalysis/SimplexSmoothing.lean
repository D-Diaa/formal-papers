/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

/-!
# Euclidean Simplex Norm Strong Convexity and Legendre–Fenchel Smoothing

This module develops two foundational results in finite-dimensional convex and variational analysis
on the Euclidean probability simplex `euclideanSimplex ι ⊆ EuclideanSpace ℝ ι`:

1. **Quantitative strong convexity of the Euclidean norm on the probability simplex**:
   orthogonal decomposition along `euclideanOnes ι` shows that `x ↦ ‖x‖` is `(|ι|⁻¹)`-strongly
   convex on `euclideanSimplex ι` (`strongConvexOn_norm_euclideanSimplex`), whereas `x ↦ ‖x‖` fails
   to be `m`-strongly convex for any `m > 0` on `EuclideanSpace ℝ (Fin 2)`
   (`not_exists_strongConvexOn_univ_norm_fin_two`).
2. **Simplex Legendre–Fenchel conjugate (smoothed maximum operator) and Danskin gradient calculus**:
   for `Ω : EuclideanSpace ℝ ι → ℝ`, `simplexConjugate Ω` is the real-valued Legendre–Fenchel
   conjugate of `Ω + δ_{Δ_ι}` with respect to `innerₗ (EuclideanSpace ℝ ι)`. When `ι` is nonempty
   and `Ω` is bounded below on `euclideanSimplex ι`, `simplexConjugate Ω` equals the constrained
   supremum `y ↦ sup_{a ∈ Δ_ι} (⟪a, y⟫_ℝ - Ω a)`, is shift-equivariant along `euclideanOnes ι`,
   coordinatewise monotone, and `1`-Lipschitz in the `ℓ_∞` norm. When `Ω` is `m`-strongly convex
   (`m > 0`) and continuous on `euclideanSimplex ι`, `simplexConjugateGrad Ω y ∈ euclideanSimplex ι`
   is the unique maximizer, is `(1 / m)`-Lipschitz in the Euclidean norm, and is the Fréchet
   gradient of `simplexConjugate Ω` at every `y`.

## Main declarations

- Euclidean probability simplex and all-ones vector: `VariationalAnalysis.euclideanSimplex`,
  `VariationalAnalysis.euclideanOnes`, `VariationalAnalysis.convex_euclideanSimplex`,
  `VariationalAnalysis.isClosed_euclideanSimplex`, `VariationalAnalysis.isCompact_euclideanSimplex`,
  `VariationalAnalysis.nonempty_euclideanSimplex`,
  `VariationalAnalysis.inner_euclideanOnes_of_mem_euclideanSimplex`,
  `VariationalAnalysis.norm_le_one_of_mem_euclideanSimplex`,
  `VariationalAnalysis.card_inv_le_norm_sq_of_mem_euclideanSimplex`,
  `VariationalAnalysis.norm_pos_of_mem_euclideanSimplex`.
- Strong convexity of the Euclidean norm on the simplex:
  `VariationalAnalysis.strongConvexOn_norm_euclideanSimplex`,
  `VariationalAnalysis.strongConvexOn_mul_norm_euclideanSimplex`,
  `VariationalAnalysis.not_exists_strongConvexOn_univ_norm_fin_two`.
- Simplex Legendre–Fenchel conjugate and gradient calculus:
  `VariationalAnalysis.simplexConjugate`, `VariationalAnalysis.simplexConjugate_eq_sSup`,
  `VariationalAnalysis.sub_le_simplexConjugate`, `VariationalAnalysis.simplexConjugate_le_iff`,
  `VariationalAnalysis.simplexConjugate_add_smul_euclideanOnes`,
  `VariationalAnalysis.simplexConjugate_mono`, `VariationalAnalysis.abs_simplexConjugate_sub_le`,
  `VariationalAnalysis.existsUnique_mem_euclideanSimplex_isMaxOn`,
  `VariationalAnalysis.simplexConjugateGrad`,
  `VariationalAnalysis.lipschitzWith_simplexConjugateGrad`,
  `VariationalAnalysis.hasGradientAt_simplexConjugate`,
  `VariationalAnalysis.differentiable_simplexConjugate`,
  `VariationalAnalysis.lipschitzWith_two_simplexConjugateGrad_norm_fin_two`,
  `VariationalAnalysis.hasGradientAt_simplexConjugate_norm_fin_two`.

## References

- Y. Nesterov, *Smooth minimization of non-smooth functions*, Mathematical Programming 103 (2005),
  127–152.
- A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  Chapter 4 and §5.2.
-/

public section

noncomputable section

open Convexity Filter Metric Set Topology WithLp
open scoped NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Euclidean probability simplex and all-ones vector -/

section EuclideanSimplex

/-- The probability simplex $\Delta_\iota \subseteq \mathbb{R}^\iota$ in `EuclideanSpace ℝ ι`,
consisting of vectors with nonnegative coordinates summing to $1$. -/
def euclideanSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x.ofLp i) ∧ ∑ i, x.ofLp i = 1}

/-- Definitional unfolding of `VariationalAnalysis.euclideanSimplex`. -/
theorem euclideanSimplex_def (ι : Type*) [Fintype ι] :
    euclideanSimplex ι = {x | (∀ i, 0 ≤ x.ofLp i) ∧ ∑ i, x.ofLp i = 1} := by rfl

/-- Membership characterization for `VariationalAnalysis.euclideanSimplex`. -/
@[simp, grind =] theorem mem_euclideanSimplex_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanSimplex ι ↔ (∀ i, 0 ≤ x.ofLp i) ∧ ∑ i, x.ofLp i = 1 := by rfl

/-- Equivalence between membership in `VariationalAnalysis.euclideanSimplex` and membership of the
coordinate function in the weight-vector range of `Convexity.StdSimplex ℝ ι`. -/
theorem mem_euclideanSimplex_iff_mem_range_weights {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanSimplex ι ↔ x.ofLp ∈ Set.range (fun s : StdSimplex ℝ ι ↦ ⇑s.weights) :=
  StdSimplex.mem_range_toFun_comp_weights_iff.symm

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^\iota$ in `EuclideanSpace ℝ ι`. -/
def euclideanOnes (ι : Type*) : EuclideanSpace ℝ ι := toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `VariationalAnalysis.euclideanOnes`. -/
theorem euclideanOnes_def (ι : Type*) : euclideanOnes ι = toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

/-- Coordinate evaluation of `VariationalAnalysis.euclideanOnes`. -/
@[simp, grind =] theorem euclideanOnes_apply {ι : Type*} (i : ι) :
    (euclideanOnes ι).ofLp i = 1 := by rfl

/-- Squared Euclidean norm of `euclideanOnes ι`: $\|\mathbf{1}\|_2^2 = |\iota|$. -/
theorem norm_euclideanOnes_sq {ι : Type*} [Fintype ι] :
    ‖euclideanOnes ι‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

variable {ι : Type*} [Fintype ι]

/-- `VariationalAnalysis.euclideanSimplex` is convex in `EuclideanSpace ℝ ι`. -/
theorem convex_euclideanSimplex : Convex ℝ (euclideanSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- `VariationalAnalysis.euclideanSimplex` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_euclideanSimplex : IsClosed (euclideanSimplex ι) := by
  have heq : euclideanSimplex ι =
      (⋂ i : ι, {x : EuclideanSpace ℝ ι | 0 ≤ x.ofLp i}) ∩
        {x : EuclideanSpace ℝ ι | ∑ i, x.ofLp i = 1} := by ext x; simp
  rw [heq]
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ i, x.ofLp i) := by fun_prop
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_eq hsum_cont continuous_const)

/-- Every coordinate of a point in `VariationalAnalysis.euclideanSimplex` is nonnegative. -/
theorem nonneg_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι} (hx : x ∈ euclideanSimplex ι)
    (i : ι) : 0 ≤ x.ofLp i := hx.1 i

/-- The coordinates of any point in `VariationalAnalysis.euclideanSimplex` sum to $1$. -/
theorem sum_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι} (hx : x ∈ euclideanSimplex ι) :
    ∑ i, x.ofLp i = 1 := hx.2

/-- Every coordinate of a point in `VariationalAnalysis.euclideanSimplex` is at most $1$. -/
theorem apply_le_one_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) (i : ι) : x.ofLp i ≤ 1 :=
  hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- The Euclidean inner product of any simplex vector with `euclideanOnes ι` equals $1$. -/
theorem inner_euclideanOnes_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) : ⟪x, euclideanOnes ι⟫_ℝ = 1 := by
  rw [PiLp.inner_apply]; simpa using hx.2

/-- Every point of `VariationalAnalysis.euclideanSimplex` has Euclidean norm at most $1$. -/
theorem norm_le_one_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) : ‖x‖ ≤ 1 := by
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← hx.2]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [hx.1 i, apply_le_one_of_mem_euclideanSimplex hx i]
  exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp hsq

/-- `VariationalAnalysis.euclideanSimplex` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_euclideanSimplex : IsCompact (euclideanSimplex ι) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1)
    isClosed_euclideanSimplex fun _ hx ↦ by simp [norm_le_one_of_mem_euclideanSimplex hx]

/-- When `ι` is nonempty, the uniform barycenter `(Fintype.card ι : ℝ)⁻¹ • euclideanOnes ι`
belongs to `VariationalAnalysis.euclideanSimplex`. -/
theorem barycenter_mem_euclideanSimplex [Nonempty ι] :
    (Fintype.card ι : ℝ)⁻¹ • euclideanOnes ι ∈ euclideanSimplex ι := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun _ ↦ by simp [inv_nonneg.mpr hpos.le], by simp [hpos.ne']⟩

/-- `VariationalAnalysis.euclideanSimplex` is nonempty whenever `ι` is nonempty. -/
theorem nonempty_euclideanSimplex [Nonempty ι] : (euclideanSimplex ι).Nonempty :=
  ⟨(Fintype.card ι : ℝ)⁻¹ • euclideanOnes ι, barycenter_mem_euclideanSimplex⟩

/-- Cauchy–Schwarz lower bound on `VariationalAnalysis.euclideanSimplex`: every
$x \in \Delta_\iota$ satisfies $|\iota|^{-1} \le \|x\|_2^2$. -/
theorem card_inv_le_norm_sq_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) : (Fintype.card ι : ℝ)⁻¹ ≤ ‖x‖ ^ 2 := by
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; have hsum := hx.2; simp at hsum
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (1 : ℝ) ≤ ‖x‖ * ‖euclideanOnes ι‖ :=
    (inner_euclideanOnes_of_mem_euclideanSimplex hx).symm.trans_le (real_inner_le_norm x _)
  have hsq : 1 ≤ ‖x‖ ^ 2 * (Fintype.card ι : ℝ) := by
    have hmul : 1 ^ 2 ≤ (‖x‖ * ‖euclideanOnes ι‖) ^ 2 :=
      (sq_le_sq₀ zero_le_one (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hcs
    rwa [one_pow, mul_pow, norm_euclideanOnes_sq] at hmul
  rwa [inv_le_iff_one_le_mul₀ hn_pos]

/-- Every point of `VariationalAnalysis.euclideanSimplex` has strictly positive Euclidean norm. -/
theorem norm_pos_of_mem_euclideanSimplex {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) : 0 < ‖x‖ :=
  norm_pos_iff.mpr fun h0 ↦ by have hsum := hx.2; simp [h0] at hsum

end EuclideanSimplex

/-! ### Quantitative strong convexity of the Euclidean norm on the probability simplex -/

section NormStrongConvexity

variable {ι : Type*} [Fintype ι]

private lemma inner_nonneg_of_mem_euclideanSimplex {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) (hy : y ∈ euclideanSimplex ι) : 0 ≤ ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using mul_nonneg (hy.1 i) (hx.1 i)

private lemma card_inv_half_mul_norm_sub_sq_le {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanSimplex ι) (hy : y ∈ euclideanSimplex ι) :
    (Fintype.card ι : ℝ)⁻¹ / 2 * ‖x - y‖ ^ 2 ≤ ‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ := by
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; have hsum := hx.2; simp at hsum
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set e := euclideanOnes ι
  set u := x - n⁻¹ • e; set v := y - n⁻¹ • e
  have he_sq : ‖e‖ ^ 2 = n := norm_euclideanOnes_sq
  have hue : ⟪u, e⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_sq,
      inner_euclideanOnes_of_mem_euclideanSimplex hx, inv_mul_cancel₀ hn_ne, sub_self]
  have hve : ⟪v, e⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_sq,
      inner_euclideanOnes_of_mem_euclideanSimplex hy, inv_mul_cancel₀ hn_ne, sub_self]
  have hx_sq : ‖x‖ ^ 2 = n⁻¹ + ‖u‖ ^ 2 := by
    rw [show x = n⁻¹ • e + u by simp [u], norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, he_sq, real_inner_smul_left, real_inner_comm u e, hue]
    field_simp; ring
  have hy_sq : ‖y‖ ^ 2 = n⁻¹ + ‖v‖ ^ 2 := by
    rw [show y = n⁻¹ • e + v by simp [v], norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, he_sq, real_inner_smul_left, real_inner_comm v e, hve]
    field_simp; ring
  have hxy_inner : ⟪x, y⟫_ℝ = n⁻¹ + ⟪u, v⟫_ℝ := by
    rw [show x = n⁻¹ • e + u by simp [u], show y = n⁻¹ • e + v by simp [v], inner_add_left,
      inner_add_right, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he_sq, real_inner_smul_left, real_inner_comm v e, hve,
      inner_smul_right, hue]
    field_simp; ring
  have hsub_sq : ‖x - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [show x - y = u - v by simp [u, v], norm_sub_sq_real]
  have huv_cs : ⟪u, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (abs_real_inner_le_norm u v)
    rwa [sq_abs, mul_pow] at hsq
  have hlagrange : n⁻¹ * ‖x - y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
    rw [hx_sq, hy_sq, hxy_inner, hsub_sq]; nlinarith [inv_nonneg.mpr hn_pos.le]
  have hsum_le_two : ‖x‖ * ‖y‖ + ⟪x, y⟫_ℝ ≤ 2 := by
    have hprod_le : ‖x‖ * ‖y‖ ≤ 1 := by
      nlinarith [norm_le_one_of_mem_euclideanSimplex hx, norm_le_one_of_mem_euclideanSimplex hy,
        norm_nonneg x, norm_nonneg y]
    linarith [real_inner_le_norm x y]
  nlinarith [sub_nonneg.mpr (real_inner_le_norm x y), inner_nonneg_of_mem_euclideanSimplex hx hy]

/-- **Quantitative strong convexity of the Euclidean norm on the probability simplex**:
the map `x ↦ ‖x‖` is `(|ι|⁻¹)`-strongly convex on `euclideanSimplex ι`. -/
theorem strongConvexOn_norm_euclideanSimplex :
    StrongConvexOn (euclideanSimplex ι) (Fintype.card ι : ℝ)⁻¹
      (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) := by
  refine ⟨convex_euclideanSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set A := a * ‖x‖ + b * ‖y‖; set B := ‖a • x + b • y‖
  have hB_le_A : B ≤ A :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hA_le_one : A ≤ 1 := by
    nlinarith [norm_le_one_of_mem_euclideanSimplex hx, norm_le_one_of_mem_euclideanSimplex hy]
  have hAB_sq : A ^ 2 - B ^ 2 = 2 * a * b * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) := by
    have hB_sq : B ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul_of_nonneg ha, norm_smul_of_nonneg hb, real_inner_smul_left,
        inner_smul_right]; ring
    rw [hB_sq]; dsimp only [A]; ring
  have hgap := card_inv_half_mul_norm_sub_sq_le hx hy
  have hmul : 2 * a * b * ((Fintype.card ι : ℝ)⁻¹ / 2 * ‖x - y‖ ^ 2) ≤ (A + B) * (A - B) := by
    calc 2 * a * b * ((Fintype.card ι : ℝ)⁻¹ / 2 * ‖x - y‖ ^ 2)
        ≤ 2 * a * b * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = A ^ 2 - B ^ 2 := hAB_sq.symm
      _ = (A + B) * (A - B) := by ring
  nlinarith [sub_nonneg.mpr hB_le_A]

/-- Nonnegative scalar multiples `x ↦ c * ‖x‖` (`c ≥ 0`) are `(c * |ι|⁻¹)`-strongly convex on
`euclideanSimplex ι`. -/
theorem strongConvexOn_mul_norm_euclideanSimplex {c : ℝ} (hc : 0 ≤ c) :
    StrongConvexOn (euclideanSimplex ι) (c * (Fintype.card ι : ℝ)⁻¹)
      (fun x : EuclideanSpace ℝ ι ↦ c * ‖x‖) := by
  refine ⟨convex_euclideanSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hbase := (strongConvexOn_norm_euclideanSimplex (ι := ι)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hbase ⊢
  linarith [mul_le_mul_of_nonneg_left hbase hc,
    show c * (a * ‖x‖ + b * ‖y‖ - a * b * ((Fintype.card ι : ℝ)⁻¹ / 2 * ‖x - y‖ ^ 2)) =
      a * (c * ‖x‖) + b * (c * ‖y‖) - a * b * (c * (Fintype.card ι : ℝ)⁻¹ / 2 * ‖x - y‖ ^ 2) by
      ring]

/-- **Sharpness of simplex restriction**: on `EuclideanSpace ℝ (Fin 2)`, the Euclidean norm is not
`m`-strongly convex on `Set.univ` for any `m > 0`, because it is affine along radial rays. -/
theorem not_exists_strongConvexOn_univ_norm_fin_two :
    ¬ ∃ m : ℝ, 0 < m ∧
      StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) m (fun x ↦ ‖x‖) := by
  rintro ⟨m, hm, hsc⟩
  set x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith [norm_nonneg x]
  have hineq := hsc.2 (mem_univ x) (mem_univ ((2 : ℝ) • x))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 : ℝ) • x = (3 / 2 : ℝ) • x := by
    ext i; simp [x]; ring
  have hsub : x - (2 : ℝ) • x = (-1 : ℝ) • x := by ext i; simp [x]; ring
  dsimp only [smul_eq_mul] at hineq
  rw [hmid, hsub, norm_smul, norm_smul, norm_smul, hx_norm] at hineq
  norm_num [Real.norm_eq_abs] at hineq
  linarith

end NormStrongConvexity

/-! ### Simplex Legendre–Fenchel conjugate and Danskin gradient calculus -/

section SimplexConjugate

/-- The **simplex Legendre–Fenchel conjugate** (smoothed maximum operator)
$\Omega^\star(y) := \sup_{a \in \Delta_\iota} (\langle a, y \rangle - \Omega(a))$, defined via
`TauCeti.fenchelConjugate` on `(Ω · : EReal) + charIndicator (euclideanSimplex ι) ·`. -/
def simplexConjugate {ι : Type*} [Fintype ι] (Ω : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
    (fun a ↦ (Ω a : EReal) + charIndicator (euclideanSimplex ι) a) y).toReal

/-- Definitional unfolding of `VariationalAnalysis.simplexConjugate`. -/
theorem simplexConjugate_def {ι : Type*} [Fintype ι] (Ω : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    simplexConjugate Ω y =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun a ↦ (Ω a : EReal) + charIndicator (euclideanSimplex ι) a) y).toReal := by rfl

/-- Any function continuous on the compact simplex `euclideanSimplex ι` is bounded below on it. -/
theorem bddBelow_image_euclideanSimplex_of_continuousOn {ι : Type*} [Fintype ι]
    {Ω : EuclideanSpace ℝ ι → ℝ} (hΩ : ContinuousOn Ω (euclideanSimplex ι)) :
    BddBelow (Ω '' euclideanSimplex ι) :=
  isCompact_euclideanSimplex.bddBelow_image hΩ

/-- When `ι` is nonempty, the extended-real Fenchel conjugate of `Ω + δ_{Δ_ι}` never equals `⊥`. -/
theorem fenchelConjugate_add_charIndicator_euclideanSimplex_ne_bot {ι : Type*} [Fintype ι]
    [Nonempty ι] (Ω : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun a ↦ (Ω a : EReal) + charIndicator (euclideanSimplex ι) a) y ≠ ⊥ := by
  obtain ⟨a₀, ha₀⟩ := nonempty_euclideanSimplex (ι := ι)
  refine TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ ι)) (x := a₀) ?_ y
  rw [charIndicator_of_mem ha₀, add_zero]; exact EReal.coe_ne_top (Ω a₀)

/-- When `Ω` is bounded below on `euclideanSimplex ι`, the extended-real Fenchel conjugate of
`Ω + δ_{Δ_ι}` never equals `⊤`. -/
theorem fenchelConjugate_add_charIndicator_euclideanSimplex_ne_top {ι : Type*} [Fintype ι]
    {Ω : EuclideanSpace ℝ ι → ℝ} (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    (y : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun a ↦ (Ω a : EReal) + charIndicator (euclideanSimplex ι) a) y ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hΩ
  have hle : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun a ↦ (Ω a : EReal) + charIndicator (euclideanSimplex ι) a) y ≤
      ((‖y‖ - M : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ ι)) fun a ↦ ?_
    by_cases ha : a ∈ euclideanSimplex ι
    · rw [innerₗ_apply_apply, charIndicator_of_mem ha, add_zero, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hay : ⟪a, y⟫_ℝ ≤ ‖y‖ := (real_inner_le_norm a y).trans
        ((mul_le_mul_of_nonneg_right (norm_le_one_of_mem_euclideanSimplex ha)
          (norm_nonneg y)).trans_eq (one_mul _))
      linarith [hM (mem_image_of_mem Ω ha)]
    · rw [charIndicator_of_notMem ha, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  exact fun htop ↦ EReal.coe_ne_top (‖y‖ - M) (top_le_iff.mp (htop ▸ hle))

section BddBelowSimplex

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : EuclideanSpace ℝ ι → ℝ}

/-- Upper-bound characterization of `simplexConjugate Ω y` when `Ω` is bounded below on
`euclideanSimplex ι`. -/
theorem simplexConjugate_le_iff (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    {y : EuclideanSpace ℝ ι} {r : ℝ} :
    simplexConjugate Ω y ≤ r ↔ ∀ a ∈ euclideanSimplex ι, ⟪a, y⟫_ℝ - Ω a ≤ r := by
  have hbot := fenchelConjugate_add_charIndicator_euclideanSimplex_ne_bot Ω y
  have htop := fenchelConjugate_add_charIndicator_euclideanSimplex_ne_top hΩ y
  rw [simplexConjugate_def, ← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot,
    TauCeti.fenchelConjugate_le_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a ↦ ?_⟩
  · have ha' := h a
    rwa [innerₗ_apply_apply, charIndicator_of_mem ha, add_zero, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at ha'
  · by_cases ha : a ∈ euclideanSimplex ι
    · rw [innerₗ_apply_apply, charIndicator_of_mem ha, add_zero, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact h a ha
    · rw [charIndicator_of_notMem ha, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le

/-- Fenchel–Young lower bound on `euclideanSimplex ι`: for every $a \in \Delta_\iota$,
$\langle a, y \rangle - \Omega(a) \le \Omega^\star(y)$. -/
theorem sub_le_simplexConjugate (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    {y a : EuclideanSpace ℝ ι} (ha : a ∈ euclideanSimplex ι) :
    ⟪a, y⟫_ℝ - Ω a ≤ simplexConjugate Ω y :=
  (simplexConjugate_le_iff hΩ).mp le_rfl a ha

private lemma bddAbove_image_inner_sub_of_bddBelow (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    (y : EuclideanSpace ℝ ι) :
    BddAbove ((fun a ↦ ⟪a, y⟫_ℝ - Ω a) '' euclideanSimplex ι) :=
  ⟨simplexConjugate Ω y, by rintro _ ⟨a, ha, rfl⟩; exact sub_le_simplexConjugate hΩ ha⟩

/-- Constrained supremum representation of `simplexConjugate Ω`: when `ι` is nonempty and `Ω` is
bounded below on `euclideanSimplex ι`,
$\Omega^\star(y) = \sup_{a \in \Delta_\iota} (\langle a, y \rangle - \Omega(a))$. -/
theorem simplexConjugate_eq_sSup (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    (y : EuclideanSpace ℝ ι) :
    simplexConjugate Ω y = sSup ((fun a ↦ ⟪a, y⟫_ℝ - Ω a) '' euclideanSimplex ι) := by
  refine le_antisymm ((simplexConjugate_le_iff hΩ).mpr fun a ha ↦
    le_csSup (bddAbove_image_inner_sub_of_bddBelow hΩ y) (mem_image_of_mem _ ha)) ?_
  refine csSup_le (nonempty_euclideanSimplex.image _) ?_
  rintro _ ⟨a, ha, rfl⟩; exact sub_le_simplexConjugate hΩ ha

/-- **Shift equivariance** along `euclideanOnes ι`:
$\Omega^\star(y + c \mathbf{1}) = \Omega^\star(y) + c$. -/
theorem simplexConjugate_add_smul_euclideanOnes (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    (c : ℝ) (y : EuclideanSpace ℝ ι) :
    simplexConjugate Ω (y + c • euclideanOnes ι) = simplexConjugate Ω y + c := by
  have hshift : ∀ a ∈ euclideanSimplex ι,
      ⟪a, y + c • euclideanOnes ι⟫_ℝ - Ω a = (⟪a, y⟫_ℝ - Ω a) + c := fun a ha ↦ by
    rw [inner_add_right, inner_smul_right, inner_euclideanOnes_of_mem_euclideanSimplex ha, mul_one]
    ring
  refine le_antisymm ((simplexConjugate_le_iff hΩ).mpr fun a ha ↦ ?_) ?_
  · linarith [hshift a ha, sub_le_simplexConjugate hΩ (y := y) ha]
  · refine le_sub_iff_add_le.mp ((simplexConjugate_le_iff hΩ).mpr fun a ha ↦ ?_)
    linarith [hshift a ha, sub_le_simplexConjugate hΩ (y := y + c • euclideanOnes ι) ha]

/-- **Coordinatewise monotonicity** of `simplexConjugate Ω`: if $y_1 \le y_2$ entrywise, then
$\Omega^\star(y_1) \le \Omega^\star(y_2)$. -/
theorem simplexConjugate_mono (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    {y₁ y₂ : EuclideanSpace ℝ ι} (hy : y₁.ofLp ≤ y₂.ofLp) :
    simplexConjugate Ω y₁ ≤ simplexConjugate Ω y₂ := by
  refine (simplexConjugate_le_iff hΩ).mpr fun a ha ↦ ?_
  have hinner : ⟪a, y₁⟫_ℝ ≤ ⟪a, y₂⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_le_sum fun i _ ↦ by simpa using mul_le_mul_of_nonneg_right (hy i) (ha.1 i)
  linarith [sub_le_simplexConjugate hΩ (y := y₂) ha]

/-- **Supremum-norm nonexpansiveness** of `simplexConjugate Ω`:
$|\Omega^\star(y_1) - \Omega^\star(y_2)| \le \|y_1 - y_2\|_\infty$. -/
theorem abs_simplexConjugate_sub_le (hΩ : BddBelow (Ω '' euclideanSimplex ι))
    (y₁ y₂ : EuclideanSpace ℝ ι) :
    |simplexConjugate Ω y₁ - simplexConjugate Ω y₂| ≤ ‖y₁.ofLp - y₂.ofLp‖ := by
  set r := ‖y₁.ofLp - y₂.ofLp‖
  have h₁₂ : y₁.ofLp ≤ (y₂ + r • euclideanOnes ι).ofLp := fun i ↦ by
    have hi : |y₁.ofLp i - y₂.ofLp i| ≤ r := norm_le_pi_norm (y₁.ofLp - y₂.ofLp) i
    simp only [PiLp.add_apply, PiLp.smul_apply, euclideanOnes_apply, smul_eq_mul, mul_one]
    linarith [(abs_le.mp hi).2]
  have h₂₁ : y₂.ofLp ≤ (y₁ + r • euclideanOnes ι).ofLp := fun i ↦ by
    have hi : |y₁.ofLp i - y₂.ofLp i| ≤ r := norm_le_pi_norm (y₁.ofLp - y₂.ofLp) i
    simp only [PiLp.add_apply, PiLp.smul_apply, euclideanOnes_apply, smul_eq_mul, mul_one]
    linarith [(abs_le.mp hi).1]
  have hle₁ := (simplexConjugate_mono hΩ h₁₂).trans_eq
    (simplexConjugate_add_smul_euclideanOnes hΩ r y₂)
  have hle₂ := (simplexConjugate_mono hΩ h₂₁).trans_eq
    (simplexConjugate_add_smul_euclideanOnes hΩ r y₁)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Continuous-regularizer specialization of `simplexConjugate_le_iff`. -/
theorem simplexConjugate_le_iff_of_continuousOn (hΩ : ContinuousOn Ω (euclideanSimplex ι))
    {y : EuclideanSpace ℝ ι} {r : ℝ} :
    simplexConjugate Ω y ≤ r ↔ ∀ a ∈ euclideanSimplex ι, ⟪a, y⟫_ℝ - Ω a ≤ r :=
  simplexConjugate_le_iff (bddBelow_image_euclideanSimplex_of_continuousOn hΩ)

/-- Continuous-regularizer specialization of `sub_le_simplexConjugate`. -/
theorem sub_le_simplexConjugate_of_continuousOn (hΩ : ContinuousOn Ω (euclideanSimplex ι))
    {y a : EuclideanSpace ℝ ι} (ha : a ∈ euclideanSimplex ι) :
    ⟪a, y⟫_ℝ - Ω a ≤ simplexConjugate Ω y :=
  sub_le_simplexConjugate (bddBelow_image_euclideanSimplex_of_continuousOn hΩ) ha

/-- Continuous-regularizer specialization of `simplexConjugate_eq_sSup`. -/
theorem simplexConjugate_eq_sSup_of_continuousOn (hΩ : ContinuousOn Ω (euclideanSimplex ι))
    (y : EuclideanSpace ℝ ι) :
    simplexConjugate Ω y = sSup ((fun a ↦ ⟪a, y⟫_ℝ - Ω a) '' euclideanSimplex ι) :=
  simplexConjugate_eq_sSup (bddBelow_image_euclideanSimplex_of_continuousOn hΩ) y

/-- Continuous-regularizer specialization of `simplexConjugate_add_smul_euclideanOnes`. -/
theorem simplexConjugate_add_smul_euclideanOnes_of_continuousOn
    (hΩ : ContinuousOn Ω (euclideanSimplex ι)) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    simplexConjugate Ω (y + c • euclideanOnes ι) = simplexConjugate Ω y + c :=
  simplexConjugate_add_smul_euclideanOnes (bddBelow_image_euclideanSimplex_of_continuousOn hΩ) c y

/-- Continuous-regularizer specialization of `simplexConjugate_mono`. -/
theorem simplexConjugate_mono_of_continuousOn (hΩ : ContinuousOn Ω (euclideanSimplex ι))
    {y₁ y₂ : EuclideanSpace ℝ ι} (hy : y₁.ofLp ≤ y₂.ofLp) :
    simplexConjugate Ω y₁ ≤ simplexConjugate Ω y₂ :=
  simplexConjugate_mono (bddBelow_image_euclideanSimplex_of_continuousOn hΩ) hy

/-- Continuous-regularizer specialization of `abs_simplexConjugate_sub_le`. -/
theorem abs_simplexConjugate_sub_le_of_continuousOn (hΩ : ContinuousOn Ω (euclideanSimplex ι))
    (y₁ y₂ : EuclideanSpace ℝ ι) :
    |simplexConjugate Ω y₁ - simplexConjugate Ω y₂| ≤ ‖y₁.ofLp - y₂.ofLp‖ :=
  abs_simplexConjugate_sub_le (bddBelow_image_euclideanSimplex_of_continuousOn hΩ) y₁ y₂

end BddBelowSimplex

section StronglyConvexCalculus

private lemma half_mul_norm_sub_sq_le_of_isMaxOn {ι : Type*} [Fintype ι] {m : ℝ}
    {Ω : EuclideanSpace ℝ ι → ℝ} (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    {y a b : EuclideanSpace ℝ ι} (ha : a ∈ euclideanSimplex ι)
    (hmax : IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) a)
    (hb : b ∈ euclideanSimplex ι) :
    m / 2 * ‖b - a‖ ^ 2 ≤ (⟪a, y⟫_ℝ - Ω a) - (⟪b, y⟫_ℝ - Ω b) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t) * (m / 2 * ‖b - a‖ ^ 2) ≤ (⟪a, y⟫_ℝ - Ω a) - (⟪b, y⟫_ℝ - Ω b) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • a + t • b ∈ euclideanSimplex ι :=
      convex_euclideanSimplex ha hb (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hle_max : ⟪(1 - t) • a + t • b, y⟫_ℝ - Ω ((1 - t) • a + t • b) ≤ ⟪a, y⟫_ℝ - Ω a :=
      hmax hmem
    have hsc := hΩ_sc.2 ha hb (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev a b] at hsc
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle_max
    exact le_of_mul_le_mul_left (a := t) (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (m / 2 * ‖b - a‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (m / 2 * ‖b - a‖ ^ 2))) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- Canonical maximizer map $\nabla \Omega^\star(y) \in \Delta_\iota$ of
$z \mapsto \langle z, y \rangle - \Omega(z)$ over `euclideanSimplex ι`, defaulting to the uniform
barycenter `toLp 2 ⇑(StdSimplex.barycenter (K := ℝ) (M := ι)).weights` when no maximizer exists. -/
def simplexConjugateGrad {ι : Type*} [Fintype ι] [Nonempty ι] (Ω : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical exact
    if h : ∃ a ∈ euclideanSimplex ι, IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) a
    then h.choose else toLp 2 ⇑(StdSimplex.barycenter (K := ℝ) (M := ι)).weights

/-- Definitional unfolding of `VariationalAnalysis.simplexConjugateGrad`. -/
theorem simplexConjugateGrad_def {ι : Type*} [Fintype ι] [Nonempty ι] (Ω : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    simplexConjugateGrad Ω y = (by
      classical exact
        if h : ∃ a ∈ euclideanSimplex ι, IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) a
        then h.choose else toLp 2 ⇑(StdSimplex.barycenter (K := ℝ) (M := ι)).weights) := by rfl

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `simplexConjugateGrad Ω y` always belongs to `euclideanSimplex ι`. -/
theorem simplexConjugateGrad_mem (Ω : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    simplexConjugateGrad Ω y ∈ euclideanSimplex ι := by
  classical
  rw [simplexConjugateGrad_def]
  split_ifs with h
  · exact h.choose_spec.1
  · exact mem_euclideanSimplex_iff_mem_range_weights.mpr ⟨StdSimplex.barycenter, rfl⟩

private lemma exists_mem_euclideanSimplex_isMaxOn {Ω : EuclideanSpace ℝ ι → ℝ}
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) (y : EuclideanSpace ℝ ι) :
    ∃ a ∈ euclideanSimplex ι, IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) a :=
  isCompact_euclideanSimplex.exists_isMaxOn nonempty_euclideanSimplex
    ((Continuous.inner continuous_id continuous_const).continuousOn.sub hΩ_cont)

/-- When `Ω` is continuous on `euclideanSimplex ι`, `simplexConjugateGrad Ω y` maximizes
`z ↦ ⟪z, y⟫_ℝ - Ω z` over `euclideanSimplex ι`. -/
theorem isMaxOn_simplexConjugateGrad {Ω : EuclideanSpace ℝ ι → ℝ}
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) (y : EuclideanSpace ℝ ι) :
    IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) (simplexConjugateGrad Ω y) := by
  classical
  have hex := exists_mem_euclideanSimplex_isMaxOn hΩ_cont y
  rw [simplexConjugateGrad_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2

/-- When `Ω` is continuous on `euclideanSimplex ι`, `simplexConjugate Ω y` is attained at
`simplexConjugateGrad Ω y`. -/
theorem simplexConjugate_eq_eval_grad {Ω : EuclideanSpace ℝ ι → ℝ}
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) (y : EuclideanSpace ℝ ι) :
    simplexConjugate Ω y = ⟪simplexConjugateGrad Ω y, y⟫_ℝ - Ω (simplexConjugateGrad Ω y) :=
  le_antisymm ((simplexConjugate_le_iff_of_continuousOn hΩ_cont).mpr fun _ ha ↦
    isMaxOn_simplexConjugateGrad hΩ_cont y ha)
    (sub_le_simplexConjugate_of_continuousOn hΩ_cont (simplexConjugateGrad_mem Ω y))

/-- Existence and uniqueness of the constrained simplex maximizer when `Ω` is `m`-strongly convex
(`m > 0`) and continuous on `euclideanSimplex ι`. -/
theorem existsUnique_mem_euclideanSimplex_isMaxOn {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) (y : EuclideanSpace ℝ ι) :
    ∃! a : EuclideanSpace ℝ ι,
      a ∈ euclideanSimplex ι ∧ IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) a := by
  obtain ⟨a₀, ha₀, hmax₀⟩ := exists_mem_euclideanSimplex_isMaxOn hΩ_cont y
  refine ⟨a₀, ⟨ha₀, hmax₀⟩, fun a ⟨ha, hmax⟩ ↦ ?_⟩
  have hq := half_mul_norm_sub_sq_le_of_isMaxOn hΩ_sc ha₀ hmax₀ ha
  have hle : ⟪a₀, y⟫_ℝ - Ω a₀ ≤ ⟪a, y⟫_ℝ - Ω a := hmax ha₀
  have hsq : ‖a - a₀‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Uniqueness of `simplexConjugateGrad Ω y` among simplex maximizers of `z ↦ ⟪z, y⟫_ℝ - Ω z`. -/
theorem eq_simplexConjugateGrad_of_isMaxOn {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) {y a : EuclideanSpace ℝ ι}
    (ha : a ∈ euclideanSimplex ι)
    (hmax : IsMaxOn (fun z ↦ ⟪z, y⟫_ℝ - Ω z) (euclideanSimplex ι) a) :
    a = simplexConjugateGrad Ω y :=
  (existsUnique_mem_euclideanSimplex_isMaxOn hm hΩ_sc hΩ_cont y).unique ⟨ha, hmax⟩
    ⟨simplexConjugateGrad_mem Ω y, isMaxOn_simplexConjugateGrad hΩ_cont y⟩

/-- Any simplex vector `a ∈ euclideanSimplex ι` attaining `⟪a, y⟫_ℝ - Ω a = simplexConjugate Ω y`
equals `simplexConjugateGrad Ω y`. -/
theorem eq_simplexConjugateGrad_of_eval_eq {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) {y a : EuclideanSpace ℝ ι}
    (ha : a ∈ euclideanSimplex ι) (heval : ⟪a, y⟫_ℝ - Ω a = simplexConjugate Ω y) :
    a = simplexConjugateGrad Ω y :=
  eq_simplexConjugateGrad_of_isMaxOn hm hΩ_sc hΩ_cont ha fun _ hz ↦
    (sub_le_simplexConjugate_of_continuousOn hΩ_cont hz).trans_eq heval.symm

/-- Exact optimality characterization of `simplexConjugateGrad Ω y` on `euclideanSimplex ι`. -/
theorem eq_simplexConjugateGrad_iff {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) {y a : EuclideanSpace ℝ ι}
    (ha : a ∈ euclideanSimplex ι) :
    ⟪a, y⟫_ℝ - Ω a = simplexConjugate Ω y ↔ a = simplexConjugateGrad Ω y :=
  ⟨eq_simplexConjugateGrad_of_eval_eq hm hΩ_sc hΩ_cont ha,
    fun h ↦ by rw [h, simplexConjugate_eq_eval_grad hΩ_cont]⟩

/-- Quantitative `(1 / m)`-Lipschitz norm bound for `simplexConjugateGrad Ω`. -/
theorem norm_simplexConjugateGrad_sub_le {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) (y₁ y₂ : EuclideanSpace ℝ ι) :
    ‖simplexConjugateGrad Ω y₁ - simplexConjugateGrad Ω y₂‖ ≤ (1 / m) * ‖y₁ - y₂‖ := by
  set a₁ := simplexConjugateGrad Ω y₁; set a₂ := simplexConjugateGrad Ω y₂
  have h₁ := half_mul_norm_sub_sq_le_of_isMaxOn hΩ_sc (simplexConjugateGrad_mem Ω y₁)
    (isMaxOn_simplexConjugateGrad hΩ_cont y₁) (simplexConjugateGrad_mem Ω y₂)
  have h₂ := half_mul_norm_sub_sq_le_of_isMaxOn hΩ_sc (simplexConjugateGrad_mem Ω y₂)
    (isMaxOn_simplexConjugateGrad hΩ_cont y₂) (simplexConjugateGrad_mem Ω y₁)
  rw [norm_sub_rev a₂ a₁] at h₁
  have hcs : m * ‖a₁ - a₂‖ ^ 2 ≤ ‖a₁ - a₂‖ * ‖y₁ - y₂‖ := by
    calc m * ‖a₁ - a₂‖ ^ 2
        ≤ (⟪a₁, y₁⟫_ℝ - Ω a₁ - (⟪a₂, y₁⟫_ℝ - Ω a₂)) +
            (⟪a₂, y₂⟫_ℝ - Ω a₂ - (⟪a₁, y₂⟫_ℝ - Ω a₁)) := by linarith
      _ = ⟪a₁ - a₂, y₁ - y₂⟫_ℝ := by rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
      _ ≤ ‖a₁ - a₂‖ * ‖y₁ - y₂‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (a₁ - a₂)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hm]
    exact le_of_mul_le_mul_left (by simpa [sq, mul_assoc, mul_left_comm] using hcs) hpos

/-- `simplexConjugateGrad Ω` is `(1 / m)`-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_simplexConjugateGrad {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) :
    LipschitzWith (Real.toNNReal (1 / m)) (simplexConjugateGrad Ω) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal (1 / m) (by positivity), dist_eq_norm, dist_eq_norm]
  exact norm_simplexConjugateGrad_sub_le hm hΩ_sc hΩ_cont y₁ y₂

/-- **Danskin–Nesterov gradient theorem on the simplex**: when `Ω` is `m`-strongly convex (`m > 0`)
and continuous on `euclideanSimplex ι`, `simplexConjugate Ω` has Fréchet gradient
`simplexConjugateGrad Ω y` at every `y : EuclideanSpace ℝ ι`. -/
theorem hasGradientAt_simplexConjugate {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) (y : EuclideanSpace ℝ ι) :
    HasGradientAt (simplexConjugate Ω) (simplexConjugateGrad Ω y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  set a := simplexConjugateGrad Ω y
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) (mul_pos hm hε)] with h hh
  rw [mem_ball_zero_iff] at hh
  set a' := simplexConjugateGrad Ω (y + h)
  have hfy : simplexConjugate Ω y = ⟪a, y⟫_ℝ - Ω a := simplexConjugate_eq_eval_grad hΩ_cont y
  have hfy' : simplexConjugate Ω (y + h) = ⟪a', y + h⟫_ℝ - Ω a' :=
    simplexConjugate_eq_eval_grad hΩ_cont (y + h)
  have hlow : 0 ≤ simplexConjugate Ω (y + h) - simplexConjugate Ω y - ⟪a, h⟫_ℝ := by
    have hle : ⟪a, y + h⟫_ℝ - Ω a ≤ simplexConjugate Ω (y + h) :=
      sub_le_simplexConjugate_of_continuousOn hΩ_cont (simplexConjugateGrad_mem Ω y)
    rw [inner_add_right] at hle
    linarith
  have hupp : simplexConjugate Ω (y + h) - simplexConjugate Ω y - ⟪a, h⟫_ℝ ≤
      (1 / m) * ‖h‖ ^ 2 := by
    have hle : ⟪a', y⟫_ℝ - Ω a' ≤ simplexConjugate Ω y :=
      sub_le_simplexConjugate_of_continuousOn hΩ_cont (simplexConjugateGrad_mem Ω (y + h))
    have hdiff : simplexConjugate Ω (y + h) - simplexConjugate Ω y - ⟪a, h⟫_ℝ ≤ ⟪a' - a, h⟫_ℝ := by
      rw [hfy', inner_add_right, inner_sub_left]; linarith
    have hlip : ‖a' - a‖ ≤ (1 / m) * ‖h‖ := by
      simpa [a', a] using norm_simplexConjugateGrad_sub_le hm hΩ_sc hΩ_cont (y + h) y
    calc simplexConjugate Ω (y + h) - simplexConjugate Ω y - ⟪a, h⟫_ℝ
        ≤ ⟪a' - a, h⟫_ℝ := hdiff
      _ ≤ ‖a' - a‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ ((1 / m) * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      _ = (1 / m) * ‖h‖ ^ 2 := by ring
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow]
  have hcoeff : (1 / m) * ‖h‖ ≤ ε := by rw [one_div, inv_mul_le_iff₀ hm]; exact hh.le
  calc simplexConjugate Ω (y + h) - simplexConjugate Ω y - ⟪a, h⟫_ℝ
      ≤ (1 / m) * ‖h‖ ^ 2 := hupp
    _ = ((1 / m) * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg h)

/-- `simplexConjugate Ω` is everywhere Fréchet differentiable when `Ω` is `m`-strongly convex
(`m > 0`) and continuous on `euclideanSimplex ι`. -/
theorem differentiable_simplexConjugate {m : ℝ} {Ω : EuclideanSpace ℝ ι → ℝ}
    (hm : 0 < m) (hΩ_sc : StrongConvexOn (euclideanSimplex ι) m Ω)
    (hΩ_cont : ContinuousOn Ω (euclideanSimplex ι)) :
    Differentiable ℝ (simplexConjugate Ω) :=
  fun y ↦ (hasGradientAt_simplexConjugate hm hΩ_sc hΩ_cont y).differentiableAt

/-! ### Concrete Euclidean-norm witnesses on the simplex and `Fin 2` -/

/-- At $y = 0$, the Euclidean-norm regularizer $\Omega(x) = \|x\|_2$ has unique simplex maximizer
equal to the uniform barycenter `(Fintype.card ι : ℝ)⁻¹ • euclideanOnes ι`. -/
theorem simplexConjugateGrad_norm_zero :
    simplexConjugateGrad (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) 0 =
      (Fintype.card ι : ℝ)⁻¹ • euclideanOnes ι := by
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  symm
  refine eq_simplexConjugateGrad_of_isMaxOn hm strongConvexOn_norm_euclideanSimplex
    continuous_norm.continuousOn barycenter_mem_euclideanSimplex fun z hz ↦ ?_
  simp only [inner_zero_right, zero_sub, neg_le_neg_iff]
  have hb_sq : ‖(Fintype.card ι : ℝ)⁻¹ • euclideanOnes ι‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_euclideanOnes_sq]; field_simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hb_sq.trans_le (card_inv_le_norm_sq_of_mem_euclideanSimplex hz))

/-- Non-vacuity witness on `Fin 2`: `simplexConjugateGrad (fun x ↦ ‖x‖)` is `2`-Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_two_simplexConjugateGrad_norm_fin_two :
    LipschitzWith 2 (simplexConjugateGrad (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)) := by
  have h := lipschitzWith_simplexConjugateGrad (ι := Fin 2) (m := (2 : ℝ)⁻¹) (by norm_num)
    (by simpa using strongConvexOn_norm_euclideanSimplex (ι := Fin 2))
    continuous_norm.continuousOn
  have htwo : Real.toNNReal (1 / (2 : ℝ)⁻¹) = 2 := by ext; simp
  rwa [htwo] at h

/-- Non-vacuity witness on `Fin 2`: `simplexConjugate (fun x ↦ ‖x‖)` is everywhere differentiable on
`EuclideanSpace ℝ (Fin 2)` with gradient `simplexConjugateGrad (fun x ↦ ‖x‖) y`. -/
theorem hasGradientAt_simplexConjugate_norm_fin_two (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (simplexConjugate (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖))
      (simplexConjugateGrad (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) y) y :=
  hasGradientAt_simplexConjugate (m := (2 : ℝ)⁻¹) (by norm_num)
    (by simpa using strongConvexOn_norm_euclideanSimplex (ι := Fin 2))
    continuous_norm.continuousOn y

end StronglyConvexCalculus

end SimplexConjugate

end VariationalAnalysis
