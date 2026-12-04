/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Neumann DCT-II Laplacian Spectrum of Path Graphs and Discrete Hypercubes

This module constructs the exact orthonormal Neumann discrete cosine transform (DCT-II)
eigenbasis of the combinatorial graph Laplacian on the path graph $P_n$ (`SimpleGraph.pathGraph n`),
extends it by coordinatewise tensor products to the $d$-fold Cartesian box power
$P_n^{\Box d}$ (`SimpleGraph.boxPower d (SimpleGraph.pathGraph n)`), derives exact formulas for the
algebraic connectivity of $P_n$, $P_n^{\Box d}$, and the discrete lattice hypercube
$R^d_n \subseteq \mathbb{Z}^d$, and establishes the sharp upper bound $\pi^2 / n^2$ and scaling
asymptotics $n^2 a(R^d_n) \to \pi^2$ as $n \to \infty$.

## Main declarations

- **Path Laplacian eigenvalues**: `SimpleGraph.pathLaplacianEigenvalue`,
  `SimpleGraph.pathLaplacianEigenvalue_def`, `SimpleGraph.pathLaplacianEigenvalue_zero`,
  `SimpleGraph.pathLaplacianEigenvalue_nonneg`,
  `SimpleGraph.pathLaplacianEigenvalue_eq_two_sub_two_cos`,
  `SimpleGraph.pathLaplacianEigenvalue_mono`.
- **Neumann DCT-II eigenbasis and path algebraic connectivity**: `SimpleGraph.pathLaplacianBasis`,
  `SimpleGraph.pathLaplacianBasis_apply`, `SimpleGraph.pathLaplacianBasis_def`,
  `SimpleGraph.pathLaplacianBasis_zero_const`, `SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis`,
  `SimpleGraph.algebraicConnectivity_pathGraph`,
  `SimpleGraph.algebraicConnectivity_pathGraph_eq_two_sub_two_cos`,
  `SimpleGraph.algebraicConnectivity_pathGraph_two`.
- **Box-power product eigenbasis and hypercube algebraic connectivity**:
  `SimpleGraph.boxPowerPathLaplacianBasis`, `SimpleGraph.boxPowerPathLaplacianBasis_apply`,
  `SimpleGraph.boxPowerPathLaplacianBasis_def`,
  `SimpleGraph.boxPowerPathLaplacianBasis_zero_const`,
  `SimpleGraph.lapMatrix_mulVec_boxPowerPathLaplacianBasis`,
  `SimpleGraph.algebraicConnectivity_boxPower_pathGraph`,
  `SimpleGraph.algebraicConnectivity_boxPower_pathGraph_eq_two_sub_two_cos`,
  `SimpleGraph.algebraicConnectivity_boxPower_pathGraph_zero_dim`,
  `SimpleGraph.algebraicConnectivity_induce_latticeHypercubeSet`,
  `SimpleGraph.algebraicConnectivity_induce_latticeHypercubeSet_eq_two_sub_two_cos`.
- **Sharp upper bound and $n \to \infty$ asymptotics**:
  `SimpleGraph.algebraicConnectivity_boxPower_pathGraph_le`,
  `SimpleGraph.algebraicConnectivity_induce_latticeHypercubeSet_le`,
  `SimpleGraph.tendsto_algebraicConnectivity_boxPower_pathGraph_mul_sq`,
  `SimpleGraph.tendsto_algebraicConnectivity_induce_latticeHypercubeSet_mul_sq`.
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Path Graph Laplacian Eigenvalues -/

section PathEigenvalues

/-- The $k$-th combinatorial Laplacian eigenvalue
$\lambda_k(P_n) = 4 \sin^2(\pi k / (2 n))$ of the path graph $P_n$. -/
@[expose]
noncomputable def pathLaplacianEigenvalue (n k : ℕ) : ℝ :=
  4 * (Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ)))) ^ 2

/-- Definitional unfolding of `SimpleGraph.pathLaplacianEigenvalue`. -/
lemma pathLaplacianEigenvalue_def (n k : ℕ) :
    pathLaplacianEigenvalue n k =
      4 * (Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ)))) ^ 2 := rfl

/-- The $0$-th path Laplacian eigenvalue is $0$. -/
@[simp]
lemma pathLaplacianEigenvalue_zero (n : ℕ) :
    pathLaplacianEigenvalue n 0 = 0 := by
  simp [pathLaplacianEigenvalue_def]

/-- Every path Laplacian eigenvalue is nonnegative. -/
lemma pathLaplacianEigenvalue_nonneg (n k : ℕ) :
    0 ≤ pathLaplacianEigenvalue n k := by
  rw [pathLaplacianEigenvalue_def]
  positivity

/-- Double-angle identity $\lambda_k(P_n) = 2 - 2\cos(\pi k / n)$. -/
theorem pathLaplacianEigenvalue_eq_two_sub_two_cos (n k : ℕ) :
    pathLaplacianEigenvalue n k = 2 - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) := by
  rw [pathLaplacianEigenvalue_def]
  have harg : Real.pi * (k : ℝ) / (n : ℝ) =
      2 * (Real.pi * (k : ℝ) / (2 * (n : ℝ))) := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
  rw [harg, Real.cos_two_mul', Real.cos_sq']
  ring

/-- Monotonicity of `SimpleGraph.pathLaplacianEigenvalue` on $0 \le k_1 \le k_2 \le n$. -/
theorem pathLaplacianEigenvalue_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h₂ : k₂ ≤ n) :
    pathLaplacianEigenvalue n k₁ ≤ pathLaplacianEigenvalue n k₂ := by
  rw [pathLaplacianEigenvalue_def, pathLaplacianEigenvalue_def]
  by_cases hn : n = 0
  · subst hn
    have hk1 : k₁ = 0 := by omega
    have hk2 : k₂ = 0 := by omega
    subst hk1; subst hk2; exact le_rfl
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set θ₁ : ℝ := Real.pi * (k₁ : ℝ) / (2 * (n : ℝ))
    set θ₂ : ℝ := Real.pi * (k₂ : ℝ) / (2 * (n : ℝ))
    have hθ₁_nn : 0 ≤ θ₁ := by dsimp [θ₁]; positivity
    have hθ₁_le_θ₂ : θ₁ ≤ θ₂ := by
      dsimp [θ₁, θ₂]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) Real.pi_pos.le) (by positivity)
    have hθ₂_le : θ₂ ≤ Real.pi / 2 := by
      dsimp [θ₂]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk₂_le : (k₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h₂
      nlinarith [Real.pi_pos]
    have hsin₁_nn : 0 ≤ Real.sin θ₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_nn
        (hθ₁_le_θ₂.trans (hθ₂_le.trans (half_le_self Real.pi_pos.le)))
    have hsin_le : Real.sin θ₁ ≤ Real.sin θ₂ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hθ₂_le hθ₁_le_θ₂
    have hsq : Real.sin θ₁ ^ 2 ≤ Real.sin θ₂ ^ 2 := pow_le_pow_left₀ hsin₁_nn hsin_le 2
    linarith

end PathEigenvalues

/-! ### 2. Neumann DCT-II Orthonormal Eigenbasis of the Path Graph -/

section PathLaplacianBasis

private noncomputable def dctCos (n k : ℕ) (t : ℤ) : ℝ :=
  Real.cos ((2 * (t : ℝ) + 1) * (Real.pi * (k : ℝ) / (2 * (n : ℝ))))

private lemma sum_cos_odd_mul_eq_zero {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hm_ne : m ≠ 0) (hm_lt : |m| < 2 * (n : ℤ)) :
    ∑ x ∈ Finset.range n,
      Real.cos ((2 * (x : ℝ) + 1) * (Real.pi * (m : ℝ) / (2 * (n : ℝ)))) = 0 := by
  set φ : ℝ := Real.pi * (m : ℝ) / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n_ne : 2 * (n : ℝ) ≠ 0 := by positivity
  have htele :
      2 * Real.sin φ * ∑ x ∈ Finset.range n, Real.cos ((2 * (x : ℝ) + 1) * φ) = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ x : ℕ,
        2 * Real.sin φ * Real.cos ((2 * (x : ℝ) + 1) * φ) =
          Real.sin (2 * ((x + 1 : ℕ) : ℝ) * φ) - Real.sin (2 * (x : ℝ) * φ) := by
      intro x
      have h1 : 2 * ((x + 1 : ℕ) : ℝ) * φ = (2 * (x : ℝ) + 1) * φ + φ := by
        push_cast; ring
      have h2 : 2 * (x : ℝ) * φ = (2 * (x : ℝ) + 1) * φ - φ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun x : ℕ ↦ Real.sin (2 * (x : ℝ) * φ)) n]
    have htop : 2 * (n : ℝ) * φ = (m : ℝ) * Real.pi := by
      dsimp [φ]
      field_simp
    rw [htop, Real.sin_int_mul_pi]
    simp
  have hsin_ne : Real.sin φ ≠ 0 := by
    have habs_lt : |φ| < Real.pi := by
      dsimp [φ]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * n),
        div_lt_iff₀ (by positivity)]
      have hm_cast : |(m : ℝ)| < 2 * (n : ℝ) := by exact_mod_cast hm_lt
      nlinarith [Real.pi_pos]
    have hφ_ne : φ ≠ 0 := by
      dsimp [φ]
      have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hm_r) h2n_ne
    rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
    · have hlt : -Real.pi < φ := by linarith [abs_lt.mp habs_lt]
      have hpos' : 0 < Real.sin (-φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos'
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp habs_lt).2).ne'
  exact (mul_eq_zero.mp htele).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

private noncomputable def pathLaplacianVec (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun x : Fin n ↦
    if k.val = 0 then 1 / Real.sqrt (n : ℝ)
    else Real.sqrt (2 / (n : ℝ)) *
      Real.cos (Real.pi * (k : ℝ) * (2 * (x : ℝ) + 1) / (2 * (n : ℝ)))

private lemma pathLaplacianVec_apply_eq_scale (n : ℕ) (k x : Fin n) :
    pathLaplacianVec n k x =
      (if k.val = 0 then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))) *
        dctCos n k.val (x.val : ℤ) := by
  simp only [pathLaplacianVec, WithLp.ofLp_toLp, dctCos]
  split_ifs with hk
  · simp [hk]
  · congr 1
    congr 1
    push_cast
    ring

private lemma orthonormal_pathLaplacianVec (n : ℕ) : Orthonormal ℝ (pathLaplacianVec n) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hn : 0 < n := j.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hcos_prod : ∀ a b : ℕ,
      ∑ x : Fin n, dctCos n a (x.val : ℤ) * dctCos n b (x.val : ℤ) =
        (1 / 2 : ℝ) *
          ((∑ x ∈ Finset.range n,
              Real.cos ((2 * (x : ℝ) + 1) *
                (Real.pi * ((a : ℤ) - (b : ℤ) : ℤ) / (2 * (n : ℝ))))) +
            (∑ x ∈ Finset.range n,
              Real.cos ((2 * (x : ℝ) + 1) *
                (Real.pi * ((a : ℤ) + (b : ℤ) : ℤ) / (2 * (n : ℝ)))))) := by
    intro a b
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ dctCos n a (x : ℤ) * dctCos n b (x : ℤ)) n,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    set α : ℝ := (2 * (x : ℝ) + 1) * (Real.pi * (a : ℝ) / (2 * (n : ℝ)))
    set β : ℝ := (2 * (x : ℝ) + 1) * (Real.pi * (b : ℝ) / (2 * (n : ℝ)))
    have hsub : (2 * (x : ℝ) + 1) * (Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (2 * (n : ℝ))) =
        α - β := by
      dsimp [α, β]; push_cast; ring
    have hadd : (2 * (x : ℝ) + 1) * (Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) / (2 * (n : ℝ))) =
        α + β := by
      dsimp [α, β]; push_cast; ring
    have hdct : dctCos n a (x : ℤ) = Real.cos α ∧ dctCos n b (x : ℤ) = Real.cos β := by
      simp [dctCos, α, β]
    rw [hdct.1, hdct.2, hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  have hinner :
      ∑ x : Fin n, pathLaplacianVec n k x * pathLaplacianVec n j x =
        (if k.val = 0 then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))) *
          (if j.val = 0 then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))) *
          ∑ x : Fin n, dctCos n k.val (x.val : ℤ) * dctCos n j.val (x.val : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pathLaplacianVec_apply_eq_scale, pathLaplacianVec_apply_eq_scale]
    ring
  rw [hinner, hcos_prod]
  by_cases hj0 : j.val = 0 <;> by_cases hk0 : k.val = 0
  · have hjk : j = k := Fin.ext (hj0.trans hk0.symm)
    simp only [hk0, hjk, ↓reduceIte, Nat.cast_zero, sub_self, add_zero, Int.cast_zero,
      mul_zero, zero_div, Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    field_simp
    rw [Real.sq_sqrt hn_pos.le]
    ring
  · have hjk : j ≠ k := fun h ↦ hk0 (h ▸ hj0)
    have hkm_ne : (k.val : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk0
    have hkm_lt : |(k.val : ℤ)| < 2 * (n : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    simp only [hj0, hk0, hjk, ↓reduceIte, Nat.cast_zero, sub_zero, add_zero]
    rw [sum_cos_odd_mul_eq_zero hn hkm_ne hkm_lt]
    ring
  · have hjk : j ≠ k := fun h ↦ hj0 (h.symm ▸ hk0)
    have hjm_ne : -(j.val : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hj0)
    have hjm_lt : |-(j.val : ℤ)| < 2 * (n : ℤ) := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega
    have hjp_ne : (j.val : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hj0
    have hjp_lt : |(j.val : ℤ)| < 2 * (n : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    simp only [hj0, hk0, hjk, ↓reduceIte, Nat.cast_zero, zero_sub, zero_add]
    rw [sum_cos_odd_mul_eq_zero hn hjm_ne hjm_lt, sum_cos_odd_mul_eq_zero hn hjp_ne hjp_lt]
    ring
  · have hsum_ne : (k.val : ℤ) + (j.val : ℤ) ≠ 0 := by omega
    have hsum_lt : |(k.val : ℤ) + (j.val : ℤ)| < 2 * (n : ℤ) := by
      rw [abs_of_nonneg (by omega)]; omega
    simp only [hj0, hk0, ↓reduceIte]
    rw [sum_cos_odd_mul_eq_zero hn hsum_ne hsum_lt, add_zero]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Real.mul_self_sqrt (by positivity)]
      field_simp
    · have hdiff_ne : (k.val : ℤ) - (j.val : ℤ) ≠ 0 := fun h ↦
        hjk (Fin.ext (by omega))
      have hdiff_lt : |(k.val : ℤ) - (j.val : ℤ)| < 2 * (n : ℤ) := by
        rw [abs_lt]; omega
      simp only [hjk, ↓reduceIte]
      rw [sum_cos_odd_mul_eq_zero hn hdiff_ne hdiff_lt]
      ring

/-- The normalized Neumann DCT-II orthonormal eigenbasis of the combinatorial Laplacian of the
path graph `SimpleGraph.pathGraph n`, with constant mode $1 / \sqrt{n}$ at $k = 0$ and
$\sqrt{2 / n} \cos(\pi k (2x + 1) / (2n))$ for $0 < k < n$. -/
noncomputable def pathLaplacianBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_pathLaplacianVec n)
    ((orthonormal_pathLaplacianVec n).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- Coordinate evaluation of `SimpleGraph.pathLaplacianBasis`. -/
lemma pathLaplacianBasis_apply (n : ℕ) (k x : Fin n) :
    pathLaplacianBasis n k x =
      if k.val = 0 then 1 / Real.sqrt (n : ℝ)
      else Real.sqrt (2 / (n : ℝ)) *
        Real.cos (Real.pi * (k : ℝ) * (2 * (x : ℝ) + 1) / (2 * (n : ℝ))) := by
  rw [pathLaplacianBasis, OrthonormalBasis.coe_mk]
  rfl

/-- Definitional unfolding of `SimpleGraph.pathLaplacianBasis` as a function on `Fin n`. -/
lemma pathLaplacianBasis_def (n : ℕ) (k : Fin n) :
    ⇑(pathLaplacianBasis n k) = fun x : Fin n ↦
      if k.val = 0 then 1 / Real.sqrt (n : ℝ)
      else Real.sqrt (2 / (n : ℝ)) *
        Real.cos (Real.pi * (k : ℝ) * (2 * (x : ℝ) + 1) / (2 * (n : ℝ))) :=
  funext fun x ↦ pathLaplacianBasis_apply n k x

/-- The $0$-th basis vector of `SimpleGraph.pathLaplacianBasis` is the constant vector
$1 / \sqrt{n}$. -/
lemma pathLaplacianBasis_zero_const {n : ℕ} [NeZero n] (x : Fin n) :
    pathLaplacianBasis n 0 x = 1 / Real.sqrt (n : ℝ) := by
  simp [pathLaplacianBasis_apply]

private lemma dctCos_recurrence (n k : ℕ) (t : ℤ) :
    2 * dctCos n k t - dctCos n k (t - 1) - dctCos n k (t + 1) =
      pathLaplacianEigenvalue n k * dctCos n k t := by
  set θ : ℝ := Real.pi * (k : ℝ) / (2 * (n : ℝ))
  have h1 : dctCos n k (t - 1) = Real.cos ((2 * (t : ℝ) + 1) * θ - 2 * θ) := by
    simp only [dctCos, Int.cast_sub, Int.cast_one, θ]; congr 1; ring
  have h2 : dctCos n k (t + 1) = Real.cos ((2 * (t : ℝ) + 1) * θ + 2 * θ) := by
    simp only [dctCos, Int.cast_add, Int.cast_one, θ]; congr 1; ring
  have h0 : dctCos n k t = Real.cos ((2 * (t : ℝ) + 1) * θ) := rfl
  rw [h1, h2, h0, Real.cos_sub, Real.cos_add, pathLaplacianEigenvalue_def, Real.cos_two_mul',
    Real.cos_sq' θ]
  dsimp [θ]
  ring

private lemma dctCos_neg_one (n k : ℕ) : dctCos n k (-1) = dctCos n k 0 := by
  simp only [dctCos, Int.cast_neg, Int.cast_one, Int.cast_zero]
  have h : (2 * (-1 : ℝ) + 1) * (Real.pi * (k : ℝ) / (2 * (n : ℝ))) =
      -((2 * (0 : ℝ) + 1) * (Real.pi * (k : ℝ) / (2 * (n : ℝ)))) := by ring
  rw [h, Real.cos_neg]

private lemma dctCos_right_boundary {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dctCos n k (n : ℤ) = dctCos n k ((n : ℤ) - 1) := by
  set θ : ℝ := Real.pi * (k : ℝ) / (2 * (n : ℝ))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2nθ : 2 * (n : ℝ) * θ = (k : ℝ) * Real.pi := by
    dsimp [θ]; field_simp
  have h1 : dctCos n k (n : ℤ) = Real.cos ((k : ℝ) * Real.pi + θ) := by
    simp only [dctCos, Int.cast_natCast, θ]
    congr 1
    calc
      (2 * (n : ℝ) + 1) * (Real.pi * (k : ℝ) / (2 * (n : ℝ)))
          = 2 * (n : ℝ) * θ + θ := by dsimp [θ]; ring
      _ = (k : ℝ) * Real.pi + θ := by rw [h2nθ]
  have h2 : dctCos n k ((n : ℤ) - 1) = Real.cos ((k : ℝ) * Real.pi - θ) := by
    simp only [dctCos, Int.cast_sub, Int.cast_natCast, Int.cast_one, θ]
    congr 1
    calc
      (2 * ((n : ℝ) - 1) + 1) * (Real.pi * (k : ℝ) / (2 * (n : ℝ)))
          = 2 * (n : ℝ) * θ - θ := by dsimp [θ]; ring
      _ = (k : ℝ) * Real.pi - θ := by rw [h2nθ]
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
  ring

private lemma sum_neighborFinset_pathGraph (n : ℕ) (x : Fin n) (g : Fin n → ℝ) :
    ∑ y ∈ (pathGraph n).neighborFinset x, g y =
      (if h : 0 < x.val then g ⟨x.val - 1, by omega⟩ else 0) +
        (if h : x.val + 1 < n then g ⟨x.val + 1, h⟩ else 0) := by
  classical
  have hsum : ∑ y ∈ (pathGraph n).neighborFinset x, g y =
      ∑ y : Fin n, if (pathGraph n).Adj x y then g y else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp
  rw [hsum]
  have hsplit : ∀ y : Fin n,
      (if (pathGraph n).Adj x y then g y else 0) =
        (if y.val + 1 = x.val then g y else 0) + (if x.val + 1 = y.val then g y else 0) := by
    intro y
    simp only [pathGraph_adj]
    by_cases h1 : y.val + 1 = x.val
    · have h2 : x.val + 1 ≠ y.val := by omega
      simp [h1, h2]
    · by_cases h2 : x.val + 1 = y.val
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x.val - 1, by omega⟩]
      · simp [show x.val - 1 + 1 = x.val by omega]
      · intro y _ hy
        have hne : y.val + 1 ≠ x.val := fun h ↦ hy (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : y.val + 1 ≠ x.val := by omega
      simp [hne]
  · split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x.val + 1, hx⟩]
      · simp
      · intro y _ hy
        have hne : x.val + 1 ≠ y.val := fun h ↦ hy (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : x.val + 1 ≠ y.val := by omega
      simp [hne]

/-- Each vector of `SimpleGraph.pathLaplacianBasis` is an eigenvector of `(pathGraph n).lapMatrix ℝ`
with eigenvalue `SimpleGraph.pathLaplacianEigenvalue n k`. -/
theorem lapMatrix_mulVec_pathLaplacianBasis (n : ℕ) (k : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ ⇑(pathLaplacianBasis n k) =
      pathLaplacianEigenvalue n k • ⇑(pathLaplacianBasis n k) := by
  ext x
  have hcoe : (⇑(pathLaplacianBasis n k) : Fin n → ℝ) = ⇑(pathLaplacianVec n k) := by
    rw [pathLaplacianBasis, OrthonormalBasis.coe_mk]
  rw [hcoe, Pi.smul_apply, smul_eq_mul, lapMatrix_mulVec_apply', sum_neighborFinset_pathGraph]
  set c : ℝ := if k.val = 0 then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))
  have hvec : ∀ y : Fin n, pathLaplacianVec n k y = c * dctCos n k.val (y.val : ℤ) :=
    fun y ↦ pathLaplacianVec_apply_eq_scale n k y
  have hleft :
      (if h : 0 < x.val then
          pathLaplacianVec n k x - pathLaplacianVec n k ⟨x.val - 1, by omega⟩ else 0) =
        c * (dctCos n k.val (x.val : ℤ) - dctCos n k.val ((x.val : ℤ) - 1)) := by
    split_ifs with hx
    · rw [hvec, hvec]
      have hcast : ((x.val - 1 : ℕ) : ℤ) = (x.val : ℤ) - 1 := by omega
      rw [hcast]
      ring
    · have hx0 : x.val = 0 := by omega
      simp [hx0, dctCos_neg_one]
  have hright :
      (if h : x.val + 1 < n then
          pathLaplacianVec n k x - pathLaplacianVec n k ⟨x.val + 1, h⟩ else 0) =
        c * (dctCos n k.val (x.val : ℤ) - dctCos n k.val ((x.val : ℤ) + 1)) := by
    split_ifs with hx
    · rw [hvec, hvec]
      have hcast : ((x.val + 1 : ℕ) : ℤ) = (x.val : ℤ) + 1 := by omega
      rw [hcast]
      ring
    · have hxn : (x.val : ℤ) = (n : ℤ) - 1 := by omega
      have hxn1 : (x.val : ℤ) + 1 = (n : ℤ) := by omega
      rw [hxn1, hxn, dctCos_right_boundary x.pos k.val, sub_self, mul_zero]
  rw [hleft, hright, hvec x]
  have hrec := dctCos_recurrence n k.val (x.val : ℤ)
  linear_combination c * hrec

/-- Exact algebraic connectivity of the path graph $P_n$ ($n \ge 2$):
$a(P_n) = 4 \sin^2(\pi / (2 n))$. -/
theorem algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    algebraicConnectivity (pathGraph n) = 4 * (Real.sin (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : pathLaplacianEigenvalue n 1 = 4 * (Real.sin (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
    simp [pathLaplacianEigenvalue_def]
  rw [← h1]
  refine algebraicConnectivity_eq_of_orthonormalBasis (pathGraph n) (pathLaplacianBasis n)
    (fun k : Fin n ↦ pathLaplacianEigenvalue n k) (0 : Fin n) (pathLaplacianEigenvalue n 1)
    (lapMatrix_mulVec_pathLaplacianBasis n)
    (pathLaplacianBasis_zero_const) ?_ ?_
  · intro k hk
    have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
    exact pathLaplacianEigenvalue_mono hk1 k.isLt.le
  · refine ⟨⟨1, by omega⟩, ?_, rfl⟩
    intro h
    have := congrArg Fin.val h
    simp at this

/-- Cosine form of the path algebraic connectivity:
$a(P_n) = 2 - 2\cos(\pi / n)$ for $n \ge 2$. -/
theorem algebraicConnectivity_pathGraph_eq_two_sub_two_cos {n : ℕ} (hn : 2 ≤ n) :
    algebraicConnectivity (pathGraph n) = 2 - 2 * Real.cos (Real.pi / (n : ℝ)) := by
  rw [algebraicConnectivity_pathGraph hn]
  have h := pathLaplacianEigenvalue_eq_two_sub_two_cos n 1
  simpa [pathLaplacianEigenvalue_def] using h

/-- Concrete witness: the $2$-vertex path graph $P_2$ has algebraic connectivity $2$. -/
theorem algebraicConnectivity_pathGraph_two :
    algebraicConnectivity (pathGraph 2) = 2 := by
  rw [algebraicConnectivity_pathGraph_eq_two_sub_two_cos le_rfl]
  simp [Real.cos_pi_div_two]

end PathLaplacianBasis

/-! ### 3. Tensor-Product Eigenbasis and Hypercube Algebraic Connectivity -/

section BoxPowerPathLaplacian

private noncomputable def boxPowerPathLaplacianVec (d n : ℕ) (k : Fin d → Fin n) :
    EuclideanSpace ℝ (Fin d → Fin n) :=
  WithLp.toLp 2 fun x : Fin d → Fin n ↦ ∏ i : Fin d, pathLaplacianBasis n (k i) (x i)

private lemma orthonormal_boxPowerPathLaplacianVec (d n : ℕ) :
    Orthonormal ℝ (boxPowerPathLaplacianVec d n) := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, boxPowerPathLaplacianVec, WithLp.ofLp_toLp]
  have hprod :
      ∑ x : Fin d → Fin n,
          (∏ i : Fin d, pathLaplacianBasis n (k₂ i) (x i)) *
            (∏ i : Fin d, pathLaplacianBasis n (k₁ i) (x i)) =
        ∏ i : Fin d, ∑ u : Fin n,
          pathLaplacianBasis n (k₂ i) u * pathLaplacianBasis n (k₁ i) u := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin d) (u : Fin n) ↦
      pathLaplacianBasis n (k₂ i) u * pathLaplacianBasis n (k₁ i) u)).symm
  rw [hprod]
  have horth : ∀ i : Fin d,
      ∑ u : Fin n, pathLaplacianBasis n (k₂ i) u * pathLaplacianBasis n (k₁ i) u =
        if k₁ i = k₂ i then 1 else 0 := by
    intro i
    have h := (orthonormal_iff_ite.mp (pathLaplacianBasis n).orthonormal) (k₁ i) (k₂ i)
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h
  simp_rw [horth]
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- The product orthonormal eigenbasis of the combinatorial Laplacian of the $d$-fold box power
$P_n^{\Box d}$, formed by coordinatewise products of `SimpleGraph.pathLaplacianBasis n`. -/
noncomputable def boxPowerPathLaplacianBasis (d n : ℕ) :
    OrthonormalBasis (Fin d → Fin n) ℝ (EuclideanSpace ℝ (Fin d → Fin n)) :=
  OrthonormalBasis.mk (orthonormal_boxPowerPathLaplacianVec d n)
    ((orthonormal_boxPowerPathLaplacianVec d n).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- Coordinate evaluation of `SimpleGraph.boxPowerPathLaplacianBasis`. -/
@[simp, grind =]
lemma boxPowerPathLaplacianBasis_apply (d n : ℕ) (k x : Fin d → Fin n) :
    boxPowerPathLaplacianBasis d n k x =
      ∏ i : Fin d, pathLaplacianBasis n (k i) (x i) := by
  rw [boxPowerPathLaplacianBasis, OrthonormalBasis.coe_mk]
  rfl

/-- Definitional unfolding of `SimpleGraph.boxPowerPathLaplacianBasis` as a function on
`Fin d → Fin n`. -/
lemma boxPowerPathLaplacianBasis_def (d n : ℕ) (k : Fin d → Fin n) :
    ⇑(boxPowerPathLaplacianBasis d n k) =
      fun x : Fin d → Fin n ↦ ∏ i : Fin d, pathLaplacianBasis n (k i) (x i) :=
  funext fun x ↦ boxPowerPathLaplacianBasis_apply d n k x

/-- The $0$-th basis vector of `SimpleGraph.boxPowerPathLaplacianBasis` is the constant vector
$(1 / \sqrt{n})^d$. -/
lemma boxPowerPathLaplacianBasis_zero_const (d : ℕ) {n : ℕ} [NeZero n] (x : Fin d → Fin n) :
    boxPowerPathLaplacianBasis d n 0 x = (1 / Real.sqrt (n : ℝ)) ^ d := by
  rw [boxPowerPathLaplacianBasis_apply]
  simp only [Pi.zero_apply, pathLaplacianBasis_zero_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma sum_neighborFinset_boxPower {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Fin d → V) (g : (Fin d → V) → ℝ) :
    ∑ y ∈ (boxPower d G).neighborFinset x, g y =
      ∑ i : Fin d, ∑ v ∈ G.neighborFinset (x i), g (Function.update x i v) := by
  have hnbhd : (boxPower d G).neighborFinset x =
      Finset.univ.biUnion
        (fun i : Fin d ↦ (G.neighborFinset (x i)).image (Function.update x i)) := by
    ext y
    simp only [mem_neighborFinset, boxPower_adj, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and]
    constructor
    · rintro ⟨i, hadj, heq⟩
      refine ⟨i, y i, hadj, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, heq j hji]
    · rintro ⟨i, v, hadj, rfl⟩
      exact ⟨i, by simpa using hadj, fun j hj ↦ by simp [hj]⟩
  rw [hnbhd, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_image ?_
    intro v₁ _ v₂ _ h
    simpa using congr_fun h i
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hy₂
    have hv₁_ne : v₁ ≠ x i := ((mem_neighborFinset G (x i) v₁).mp hv₁).ne.symm
    have hval := congr_fun hEq i
    simp [hij] at hval
    exact hv₁_ne hval.symm

/-- Each product basis vector `SimpleGraph.boxPowerPathLaplacianBasis d n k` is an eigenvector of
`(boxPower d (pathGraph n)).lapMatrix ℝ` with additive eigenvalue
$\sum_{i} \lambda_{k_i}(P_n)$. -/
theorem lapMatrix_mulVec_boxPowerPathLaplacianBasis (d n : ℕ) (k : Fin d → Fin n) :
    (boxPower d (pathGraph n)).lapMatrix ℝ *ᵥ ⇑(boxPowerPathLaplacianBasis d n k) =
      (∑ i : Fin d, pathLaplacianEigenvalue n (k i)) •
        ⇑(boxPowerPathLaplacianBasis d n k) := by
  ext x
  rw [Pi.smul_apply, smul_eq_mul, lapMatrix_mulVec_apply', sum_neighborFinset_boxPower,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set P : ℝ := ∏ j ∈ Finset.univ.erase i, pathLaplacianBasis n (k j) (x j)
  have hFx : boxPowerPathLaplacianBasis d n k x = pathLaplacianBasis n (k i) (x i) * P := by
    rw [boxPowerPathLaplacianBasis_apply]
    exact (Finset.mul_prod_erase Finset.univ
      (fun j ↦ pathLaplacianBasis n (k j) (x j)) (Finset.mem_univ i)).symm
  have hFupd : ∀ v : Fin n,
      boxPowerPathLaplacianBasis d n k (Function.update x i v) =
        pathLaplacianBasis n (k i) v * P := by
    intro v
    rw [boxPowerPathLaplacianBasis_apply,
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ pathLaplacianBasis n (k j) (Function.update x i v j)) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hterm :
      ∑ v ∈ (pathGraph n).neighborFinset (x i),
          (boxPowerPathLaplacianBasis d n k x -
            boxPowerPathLaplacianBasis d n k (Function.update x i v)) =
        (∑ v ∈ (pathGraph n).neighborFinset (x i),
          (pathLaplacianBasis n (k i) (x i) - pathLaplacianBasis n (k i) v)) * P := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hFx, hFupd v]
    ring
  rw [hterm, ← lapMatrix_mulVec_apply',
    congr_fun (lapMatrix_mulVec_pathLaplacianBasis n (k i)) (x i), Pi.smul_apply, smul_eq_mul,
    hFx]
  ring

/-- Exact algebraic connectivity of the $d$-fold box power $P_n^{\Box d}$ ($d \ge 1$, $n \ge 2$):
$a(P_n^{\Box d}) = 4 \sin^2(\pi / (2 n))$, independent of the dimension $d \ge 1$. -/
theorem algebraicConnectivity_boxPower_pathGraph {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    algebraicConnectivity (boxPower d (pathGraph n)) =
      4 * (Real.sin (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : pathLaplacianEigenvalue n 1 = 4 * (Real.sin (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
    simp [pathLaplacianEigenvalue_def]
  rw [← h1]
  refine algebraicConnectivity_eq_of_orthonormalBasis (boxPower d (pathGraph n))
    (boxPowerPathLaplacianBasis d n)
    (fun k : Fin d → Fin n ↦ ∑ i : Fin d, pathLaplacianEigenvalue n (k i))
    (0 : Fin d → Fin n) (pathLaplacianEigenvalue n 1)
    (lapMatrix_mulVec_boxPowerPathLaplacianBasis d n)
    (boxPowerPathLaplacianBasis_zero_const d) ?_ ?_
  · intro k hk
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
    have hki₀ : 1 ≤ (k i₀).val := Nat.pos_of_ne_zero fun h0 ↦ hi₀ (Fin.ext h0)
    exact (pathLaplacianEigenvalue_mono hki₀ (k i₀).isLt.le).trans
      (Finset.single_le_sum (fun i _ ↦ pathLaplacianEigenvalue_nonneg n (k i)) (Finset.mem_univ i₀))
  · let e₀ : Fin d := ⟨0, by omega⟩
    let k₁ : Fin d → Fin n := fun i ↦ if i = e₀ then ⟨1, by omega⟩ else 0
    refine ⟨k₁, ?_, ?_⟩
    · intro h0
      have hval := congrArg Fin.val (congr_fun h0 e₀)
      simp [k₁] at hval
    · rw [Finset.sum_eq_single e₀]
      · simp [k₁]
      · intro i _ hi
        simp [k₁, hi]
      · intro h; exact False.elim (h (Finset.mem_univ e₀))

/-- Cosine form of the algebraic connectivity of $P_n^{\Box d}$ ($d \ge 1$, $n \ge 2$):
$a(P_n^{\Box d}) = 2 - 2\cos(\pi / n)$. -/
theorem algebraicConnectivity_boxPower_pathGraph_eq_two_sub_two_cos
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    algebraicConnectivity (boxPower d (pathGraph n)) =
      2 - 2 * Real.cos (Real.pi / (n : ℝ)) := by
  rw [algebraicConnectivity_boxPower_pathGraph hd hn]
  have h := pathLaplacianEigenvalue_eq_two_sub_two_cos n 1
  simpa [pathLaplacianEigenvalue_def] using h

/-- Boundary witness: in dimension $d = 0$, the box power $P_n^{\Box 0}$ has a single vertex and
algebraic connectivity $0$. -/
theorem algebraicConnectivity_boxPower_pathGraph_zero_dim (n : ℕ) :
    algebraicConnectivity (boxPower 0 (pathGraph n)) = 0 :=
  algebraicConnectivity_of_subsingleton _

/-- Exact algebraic connectivity of the induced discrete lattice hypercube
$R^d_n \subseteq \mathbb{Z}^d$ for $d \ge 1$ and $n \ge 2$:
$a(\mathbb{Z}^d[R^d_n]) = 4 \sin^2(\pi / (2 n))$. -/
theorem algebraicConnectivity_induce_latticeHypercubeSet {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    algebraicConnectivity ((intLatticeGraph d).induce (latticeHypercubeSet d n)) =
      4 * (Real.sin (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
  rw [← (boxPowerPathGraphIsoLatticeHypercube d n).algebraicConnectivity_eq,
    algebraicConnectivity_boxPower_pathGraph hd hn]

/-- Cosine form of the algebraic connectivity of the induced discrete lattice hypercube
$R^d_n \subseteq \mathbb{Z}^d$ for $d \ge 1$ and $n \ge 2$:
$a(\mathbb{Z}^d[R^d_n]) = 2 - 2\cos(\pi / n)$. -/
theorem algebraicConnectivity_induce_latticeHypercubeSet_eq_two_sub_two_cos
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    algebraicConnectivity ((intLatticeGraph d).induce (latticeHypercubeSet d n)) =
      2 - 2 * Real.cos (Real.pi / (n : ℝ)) := by
  rw [← (boxPowerPathGraphIsoLatticeHypercube d n).algebraicConnectivity_eq,
    algebraicConnectivity_boxPower_pathGraph_eq_two_sub_two_cos hd hn]

end BoxPowerPathLaplacian

/-! ### 4. Sharp Upper Bound and $n \to \infty$ Asymptotics -/

section HypercubeAsymptotics

/-- Sharp upper bound $a(P_n^{\Box d}) \le \pi^2 / n^2$ for all $d \ge 1$ and $n \ge 2$. -/
theorem algebraicConnectivity_boxPower_pathGraph_le {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    algebraicConnectivity (boxPower d (pathGraph n)) ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  rw [algebraicConnectivity_boxPower_pathGraph hd hn]
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  have habs : |Real.sin θ| ≤ |θ| := by simpa using Real.abs_sin_sub_sin_le θ 0
  have hsq : Real.sin θ ^ 2 ≤ θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid : 4 * θ ^ 2 = Real.pi ^ 2 / (n : ℝ) ^ 2 := by
    dsimp [θ]
    field_simp
    ring
  linarith

/-- Sharp upper bound $a(\mathbb{Z}^d[R^d_n]) \le \pi^2 / n^2$ on the discrete lattice hypercube
for all $d \ge 1$ and $n \ge 2$. -/
theorem algebraicConnectivity_induce_latticeHypercubeSet_le {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    algebraicConnectivity ((intLatticeGraph d).induce (latticeHypercubeSet d n)) ≤
      Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  rw [← (boxPowerPathGraphIsoLatticeHypercube d n).algebraicConnectivity_eq]
  exact algebraicConnectivity_boxPower_pathGraph_le hd hn

/-- Asymptotic scaling limit $\lim_{n \to \infty} n^2\, a(P_n^{\Box d}) = \pi^2$ for every
$d \ge 1$. -/
theorem tendsto_algebraicConnectivity_boxPower_pathGraph_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * algebraicConnectivity (boxPower d (pathGraph n)))
      Filter.atTop (nhds (Real.pi ^ 2)) := by
  let θ : ℕ → ℝ := fun n ↦ Real.pi / (2 * (n : ℝ))
  have hθ_zero : Filter.Tendsto θ Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hmul
  have hθ_nhdsNE : Filter.Tendsto θ Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hθ_zero, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hnr)
  have hsin_div : Filter.Tendsto (fun n : ℕ ↦ Real.sin (θ n) / θ n) Filter.atTop (nhds 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hθ_nhdsNE
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.pi ^ 2 * (Real.sin (θ n) / θ n) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2)) := by
    simpa using (hsin_div.pow 2).const_mul (Real.pi ^ 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  rw [algebraicConnectivity_boxPower_pathGraph hd hn]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [θ]
  field_simp
  ring

/-- Asymptotic scaling limit $\lim_{n \to \infty} n^2\, a(\mathbb{Z}^d[R^d_n]) = \pi^2$ on the
discrete lattice hypercube for every $d \ge 1$. -/
theorem tendsto_algebraicConnectivity_induce_latticeHypercubeSet_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ 2 * algebraicConnectivity ((intLatticeGraph d).induce (latticeHypercubeSet d n)))
      Filter.atTop (nhds (Real.pi ^ 2)) := by
  refine (tendsto_algebraicConnectivity_boxPower_pathGraph_mul_sq hd).congr fun n ↦ ?_
  rw [(boxPowerPathGraphIsoLatticeHypercube d n).algebraicConnectivity_eq]

end HypercubeAsymptotics

end SimpleGraph
