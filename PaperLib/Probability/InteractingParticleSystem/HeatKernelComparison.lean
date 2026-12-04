/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.OctopusInequality
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Heat-Kernel Comparison Inequality for Permutation Representations

Graph Laplacian matrix $L_w = -Q_w$, continuous-time heat-kernel transition matrix
$H_t = \exp(-t L_w) = \exp(t Q_w)$, and the Hermon–Kozma–Salez (2026) Proposition 3
discrete-squaring and continuous-time heat-kernel comparison inequalities for arbitrary orthogonal
representations of the symmetric group, deduced from the Caputo–Liggett–Richthammer octopus
inequality.

## Main declarations

* `ProbabilityTheory.graphLapMatrix`, `ProbabilityTheory.graphLapMatrix_def`,
  `ProbabilityTheory.graphLapMatrix_of_ne`, `ProbabilityTheory.graphLapMatrix_diag`,
  `ProbabilityTheory.sum_graphLapMatrix_row`, `ProbabilityTheory.graphLapMatrix_isSymm`,
  `ProbabilityTheory.graphLapMatrix_mulVec`.
* `ProbabilityTheory.heatKernelMatrix`, `ProbabilityTheory.heatKernelMatrix_def`,
  `ProbabilityTheory.heatKernelMatrix_zero`, `ProbabilityTheory.heatKernelMatrix_add`,
  `ProbabilityTheory.heatKernelMatrix_pow_div`, `ProbabilityTheory.heatKernelMatrix_isSymm`,
  `ProbabilityTheory.heatKernelMatrix_mulVec`,
  `ProbabilityTheory.heatKernelMatrix_apply_eq_jumpSemigroup`,
  `ProbabilityTheory.heatKernelMatrix_nonneg`, `ProbabilityTheory.sum_heatKernelMatrix_row`,
  `ProbabilityTheory.tendsto_two_pow_mul_heatKernelMatrix_div`.
* `ProbabilityTheory.stochasticMatrix_sq_representationLaplacian_le`,
  `ProbabilityTheory.stochasticMatrix_pow_two_pow_representationLaplacian_le`,
  `ProbabilityTheory.heatKernel_representationLaplacian_le`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Graph Laplacian and continuous-time heat-kernel matrix -/

section HeatKernelComparison

variable {V : Type*} [Fintype V]

/-- Graph Laplacian matrix $L_w = -Q_w$ associated with a rate kernel $w : V \to V \to \mathbb{R}$,
with diagonal entries $\sum_{y \ne x} w(x, y)$ and off-diagonal entries $-w(x, y)$. -/
def graphLapMatrix (w : V → V → ℝ) : Matrix V V ℝ := -jumpRateMatrix w

theorem graphLapMatrix_def (w : V → V → ℝ) : graphLapMatrix w = -jumpRateMatrix w := rfl

@[simp, grind =]
theorem graphLapMatrix_of_ne (w : V → V → ℝ) {x y : V} (hxy : x ≠ y) :
    graphLapMatrix w x y = -w x y := by
  rw [graphLapMatrix_def, Matrix.neg_apply, jumpRateMatrix_of_ne w hxy]

@[simp, grind =]
theorem graphLapMatrix_diag [DecidableEq V] (w : V → V → ℝ) (x : V) :
    graphLapMatrix w x x = ∑ z ∈ Finset.univ.erase x, w x z := by
  rw [graphLapMatrix_def, Matrix.neg_apply, jumpRateMatrix_diag, neg_neg]

theorem sum_graphLapMatrix_row (w : V → V → ℝ) (x : V) :
    ∑ y : V, graphLapMatrix w x y = 0 := by
  simp only [graphLapMatrix_def, Matrix.neg_apply, Finset.sum_neg_distrib,
    sum_jumpRateMatrix_row, neg_zero]

theorem graphLapMatrix_isSymm {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) :
    (graphLapMatrix w).IsSymm := by
  ext x y; by_cases hxy : x = y
  · subst hxy; rfl
  · simp [Matrix.transpose_apply, graphLapMatrix_of_ne w hxy,
      graphLapMatrix_of_ne w (Ne.symm hxy), hw]

theorem graphLapMatrix_mulVec (w : V → V → ℝ) (f : V → ℝ) :
    graphLapMatrix w *ᵥ f = -jumpGenerator w f := by
  rw [graphLapMatrix_def, Matrix.neg_mulVec, jumpRateMatrix_mulVec]

section HeatKernelOps

variable [DecidableEq V]

/-- Continuous-time heat-kernel transition matrix $H_t = \exp(-t L_w) = \exp(t Q_w)$ of a
finite-state Markov jump process with rate kernel $w$. -/
def heatKernelMatrix (w : V → V → ℝ) (t : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp (-t • graphLapMatrix w)

theorem heatKernelMatrix_def (w : V → V → ℝ) (t : ℝ) :
    heatKernelMatrix w t = NormedSpace.exp (-t • graphLapMatrix w) := rfl

@[simp, grind =]
theorem heatKernelMatrix_zero (w : V → V → ℝ) : heatKernelMatrix w 0 = 1 := by
  simp [heatKernelMatrix_def]

theorem heatKernelMatrix_add (w : V → V → ℝ) (s t : ℝ) :
    heatKernelMatrix w (s + t) = heatKernelMatrix w s * heatKernelMatrix w t := by
  rw [heatKernelMatrix_def, heatKernelMatrix_def, heatKernelMatrix_def, neg_add, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (graphLapMatrix w)).smul_left _).smul_right _)

theorem heatKernelMatrix_pow_div (w : V → V → ℝ) (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    heatKernelMatrix w (t / n) ^ n = heatKernelMatrix w t := by
  rw [heatKernelMatrix_def, heatKernelMatrix_def, ← Matrix.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; congr 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

theorem heatKernelMatrix_isSymm {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (t : ℝ) :
    (heatKernelMatrix w t).IsSymm := by
  rw [heatKernelMatrix_def]
  exact ((graphLapMatrix_isSymm hw).smul (-t)).exp

/-- Matrix-vector action of `heatKernelMatrix w t` agrees with `jumpSemigroup w t`. -/
theorem heatKernelMatrix_mulVec (w : V → V → ℝ) (t : ℝ) (f : V → ℝ) :
    heatKernelMatrix w t *ᵥ f = jumpSemigroup w t f := by
  let φ : Matrix V V ℝ →ₐ[ℝ] ((V → ℝ) →L[ℝ] (V → ℝ)) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.mulVecLin
      map_one' := by ext g x; simp
      map_mul' := fun A B ↦ by ext g x; simp [Matrix.mulVec_mulVec]
      map_zero' := by ext g x; simp
      map_add' := fun A B ↦ by ext g x; simp
      commutes' := fun r ↦ by ext g x; simp [Algebra.algebraMap_eq_smul_one] }
  have hφ_cont : Continuous φ := ContinuousLinearMap.continuous
    (LinearMap.toContinuousLinearMap φ.toLinearMap)
  have hmap : φ (NormedSpace.exp (-t • graphLapMatrix w)) =
      NormedSpace.exp (φ (-t • graphLapMatrix w)) :=
    open scoped Matrix.Norms.Operator in NormedSpace.map_exp φ hφ_cont (-t • graphLapMatrix w)
  have harg : φ (-t • graphLapMatrix w) = t • jumpGeneratorCLM w := by
    ext g x; simp [φ, graphLapMatrix_def, jumpRateMatrix_mulVec]
  rw [harg] at hmap
  simpa [φ, heatKernelMatrix_def, jumpSemigroup_def] using DFunLike.congr_fun hmap f

theorem heatKernelMatrix_apply_eq_jumpSemigroup (w : V → V → ℝ) (t : ℝ) (i j : V) :
    heatKernelMatrix w t i j = jumpSemigroup w t (fun k ↦ if k = j then 1 else 0) i := by
  rw [← heatKernelMatrix_mulVec]; simp [Matrix.mulVec, dotProduct]

theorem heatKernelMatrix_nonneg {w : V → V → ℝ} (hw : HasNonnegOffDiag w) {t : ℝ} (ht : 0 ≤ t)
    (i j : V) : 0 ≤ heatKernelMatrix w t i j := by
  rw [heatKernelMatrix_apply_eq_jumpSemigroup]
  exact jumpSemigroup_nonneg hw ht (fun k ↦ by split_ifs <;> norm_num) i

theorem sum_heatKernelMatrix_row (w : V → V → ℝ) (t : ℝ) (i : V) :
    ∑ j : V, heatKernelMatrix w t i j = 1 := by
  have h := congrFun (heatKernelMatrix_mulVec w t (fun _ ↦ 1)) i
  rw [jumpSemigroup_const] at h; simpa [Matrix.mulVec, dotProduct] using h

theorem tendsto_two_pow_mul_heatKernelMatrix_div (w : V → V → ℝ) {t : ℝ} (ht : 0 < t)
    {i j : V} (hij : i ≠ j) :
    Filter.Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m) * heatKernelMatrix w (t / (2 : ℝ) ^ m) i j)
      Filter.atTop (nhds (t * w i j)) := by
  let f : V → ℝ := fun k ↦ if k = j then 1 else 0
  have hderiv : HasDerivAt (fun s ↦ jumpSemigroup w s f i) (w i j) 0 := by
    have hd := hasDerivAt_jumpSemigroup w f i 0
    have hval : jumpGenerator w (jumpSemigroup w 0 f) i = w i j := by
      simp [f, jumpGenerator_apply, hij]
    rwa [hval] at hd
  have hslope := hderiv.tendsto_slope_zero_right
  have hseq : Filter.Tendsto (fun m : ℕ ↦ t / (2 : ℝ) ^ m)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun m ↦ div_pos ht (by positivity)⟩
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow, mul_zero] using hinv.const_mul t
  have hcomp := (hslope.comp hseq).const_mul t
  have heq : (fun m : ℕ ↦ t * (((fun s : ℝ ↦ s⁻¹ • (jumpSemigroup w (0 + s) f i -
        jumpSemigroup w 0 f i)) ∘ fun m : ℕ ↦ t / (2 : ℝ) ^ m) m)) =
      fun m : ℕ ↦ ((2 : ℝ) ^ m) * heatKernelMatrix w (t / (2 : ℝ) ^ m) i j := by
    ext m
    simp only [Function.comp_apply, zero_add, smul_eq_mul, jumpSemigroup_zero_apply,
      show f i = 0 by simp [f, hij], sub_zero]
    rw [← heatKernelMatrix_apply_eq_jumpSemigroup w (t / (2 : ℝ) ^ m) i j]
    have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [ht.ne', h2m]
  rwa [heq] at hcomp

/-! ### Hermon–Kozma–Salez discrete-squaring and heat-kernel comparison inequalities -/

/-- Discrete squaring step of Hermon–Kozma–Salez (2026) Proposition 3: for any symmetric
row-stochastic matrix $P$ and any orthogonal representation $\rho$ of $\mathfrak{S}_V$,
\[
  \sum_{i, j} (P^2)_{ij} \langle v, (1 - \rho(i, j)) v \rangle
  \le 2 \sum_{i, j} P_{ij} \langle v, (1 - \rho(i, j)) v \rangle.
\] -/
theorem stochasticMatrix_sq_representationLaplacian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {P : Matrix V V ℝ} (hP_symm : P.IsSymm) (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : V, P i j = 1) (v : E) :
    ∑ i : V, ∑ j : V, (P * P) i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ ≤
      2 * ∑ i : V, ∑ j : V, P i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ := by
  let a : V → V → ℝ := fun i j ↦ ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ
  have ha_diag : ∀ i : V, a i i = 0 := fun i ↦ by
    change ⟪v, (1 - ρ (Equiv.swap i i)) v⟫_ℝ = 0; rw [Equiv.swap_self]
    change ⟪v, (1 - ρ 1) v⟫_ℝ = 0; simp
  have ha_symm : ∀ i j : V, a i j = a j i := fun i j ↦ by simp only [a, Equiv.swap_comm]
  have hP_symm' : ∀ i j : V, P i j = P j i := fun i j ↦ by
    have := congrFun (congrFun hP_symm j) i; simpa [Matrix.transpose_apply] using this
  have hstep_k : ∀ k : V,
      ∑ i : V, ∑ j : V, P k i * P k j * a i j ≤ 2 * ∑ i : V, P k i * a k i := fun k ↦ by
    have hsplit : ∑ i : V, ∑ j : V, P k i * P k j * a i j =
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, P k i * P k j * a i j) +
          2 * P k k * ∑ i ∈ Finset.univ.erase k, P k i * a k i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hfirst : ∑ j : V, P k k * P k j * a k j =
          P k k * ∑ j ∈ Finset.univ.erase k, P k j * a k j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ha_diag, mul_zero, zero_add,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hrest : ∑ i ∈ Finset.univ.erase k, ∑ j : V, P k i * P k j * a i j =
          (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, P k i * P k j * a i j) +
            P k k * ∑ i ∈ Finset.univ.erase k, P k i * a k i := by
        have hinner : ∀ i ∈ Finset.univ.erase k,
            ∑ j : V, P k i * P k j * a i j =
              P k i * P k k * a k i +
                ∑ j ∈ Finset.univ.erase k, P k i * P k j * a i j := fun i _ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ha_symm i k]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, add_comm, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfirst, hrest]; ring
    have hoct := octopusInequality_sum_erase ρ hρ k (c := P k) (fun x _ ↦ hP_nn k x) v
    have hsum_er : ∑ x ∈ Finset.univ.erase k, P k x = 1 - P k k := by
      have h1 := hP_row k; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1; linarith
    have hstar : ∑ i : V, P k i * a k i = ∑ i ∈ Finset.univ.erase k, P k i * a k i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ha_diag, mul_zero, zero_add]
    rw [hsplit, hstar]; rw [hsum_er] at hoct; linarith
  have hlhs : ∑ i : V, ∑ j : V, (P * P) i j * a i j =
      ∑ k : V, ∑ i : V, ∑ j : V, P k i * P k j * a i j := by
    have hmul : ∀ i j : V, (P * P) i j * a i j = ∑ k : V, P k i * P k j * a i j := fun i j ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hP_symm' i k]
    simp_rw [hmul]
    calc ∑ i : V, ∑ j : V, ∑ k : V, P k i * P k j * a i j
        = ∑ i : V, ∑ k : V, ∑ j : V, P k i * P k j * a i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : V, ∑ i : V, ∑ j : V, P k i * P k j * a i j := Finset.sum_comm
  rw [show ∑ i : V, ∑ j : V, (P * P) i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ =
      ∑ i : V, ∑ j : V, (P * P) i j * a i j from rfl, hlhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hstep_k k

/-- Dyadic iteration of the discrete squaring step: for any symmetric row-stochastic matrix $P$
and any $m \in \mathbb{N}$,
\[
  \sum_{i, j} (P^{2^m})_{ij} \langle v, (1 - \rho(i, j)) v \rangle
  \le 2^m \sum_{i, j} P_{ij} \langle v, (1 - \rho(i, j)) v \rangle.
\] -/
theorem stochasticMatrix_pow_two_pow_representationLaplacian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {P : Matrix V V ℝ} (hP_symm : P.IsSymm) (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : V, P i j = 1) (m : ℕ) (v : E) :
    ∑ i : V, ∑ j : V, (P ^ (2 ^ m)) i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ ≤
      ((2 : ℝ) ^ m) * ∑ i : V, ∑ j : V, P i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ := by
  have hpow_props : ∀ n : ℕ, (P ^ n).IsSymm ∧ (∀ i j, 0 ≤ (P ^ n) i j) ∧
      (∀ i, ∑ j : V, (P ^ n) i j = 1) := by
    intro n; induction n with
    | zero =>
      refine ⟨Matrix.isSymm_one, fun i j ↦ ?_, fun i ↦ by simp [Matrix.one_apply]⟩
      by_cases h : i = j <;> simp [h]
    | succ n ih =>
      obtain ⟨hs, hnn, hrow⟩ := ih
      refine ⟨?_, fun i j ↦ ?_, fun i ↦ ?_⟩
      · rw [pow_succ', Matrix.IsSymm, Matrix.transpose_mul, hs.eq, hP_symm.eq,
          ← pow_succ, ← pow_succ']
      · rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP_nn i k) (hnn k j)
      · simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hrow, mul_one]; exact hP_row i
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hs, hnn, hrow⟩ := hpow_props (2 ^ m)
    have hpow : P ^ (2 ^ (m + 1)) = P ^ (2 ^ m) * P ^ (2 ^ m) := by rw [pow_succ, pow_mul, sq]
    rw [hpow, pow_succ, mul_comm ((2 : ℝ) ^ m) 2, mul_assoc]
    exact (stochasticMatrix_sq_representationLaplacian_le ρ hρ hs hnn hrow v).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- Hermon–Kozma–Salez (2026) Proposition 3 (continuous-time heat-kernel comparison inequality):
for any symmetric nonnegative off-diagonal rate kernel $w$ on a finite vertex set $V$, any
orthogonal representation $\rho$ of $\mathfrak{S}_V$, any $t \ge 0$, and any $v \in E$,
\[
  \sum_{i, j \in V} (e^{-t L_w})_{ij} \langle v, (1 - \rho(i, j)) v \rangle
  \le t \sum_{i, j \in V} w(i, j) \langle v, (1 - \rho(i, j)) v \rangle.
\] -/
theorem heatKernel_representationLaplacian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {w : V → V → ℝ} (hw_symm : ∀ i j, w i j = w j i) (hw_nn : HasNonnegOffDiag w)
    {t : ℝ} (ht : 0 ≤ t) (v : E) :
    ∑ i : V, ∑ j : V, heatKernelMatrix w t i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ ≤
      t * ∑ i : V, ∑ j : V, w i j * ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ := by
  let a : V → V → ℝ := fun i j ↦ ⟪v, (1 - ρ (Equiv.swap i j)) v⟫_ℝ
  have ha_diag : ∀ i : V, a i i = 0 := fun i ↦ by
    change ⟪v, (1 - ρ (Equiv.swap i i)) v⟫_ℝ = 0; rw [Equiv.swap_self]
    change ⟪v, (1 - ρ 1) v⟫_ℝ = 0; simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_mul]
    have h0 : ∑ i : V, ∑ j : V, heatKernelMatrix w 0 i j * a i j = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [heatKernelMatrix_zero]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ha_diag]
    exact h0.le
  · have hbound : ∀ m : ℕ,
        ∑ i : V, ∑ j : V, heatKernelMatrix w t i j * a i j ≤
          ∑ i : V, ∑ j : V,
            (((2 : ℝ) ^ m) * heatKernelMatrix w (t / (2 : ℝ) ^ m) i j) * a i j := fun m ↦ by
      have hdiv : heatKernelMatrix w (t / (2 : ℝ) ^ m) ^ (2 ^ m) = heatKernelMatrix w t := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using
          heatKernelMatrix_pow_div w t (2 ^ m) (by positivity)
      have hstep := stochasticMatrix_pow_two_pow_representationLaplacian_le ρ hρ
        (heatKernelMatrix_isSymm hw_symm (t / (2 : ℝ) ^ m))
        (heatKernelMatrix_nonneg hw_nn (by positivity))
        (sum_heatKernelMatrix_row w (t / (2 : ℝ) ^ m)) m v
      rw [hdiv] at hstep
      refine hstep.trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have htend : Filter.Tendsto (fun m : ℕ ↦ ∑ i : V, ∑ j : V,
          (((2 : ℝ) ^ m) * heatKernelMatrix w (t / (2 : ℝ) ^ m) i j) * a i j)
        Filter.atTop (nhds (t * ∑ i : V, ∑ j : V, w i j * a i j)) := by
      have hrhs : t * ∑ i : V, ∑ j : V, w i j * a i j =
          ∑ i : V, ∑ j : V, (t * w i j) * a i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrhs]
      have hsum : ∀ (s : Finset V) {F : V → ℕ → ℝ} {L : V → ℝ},
          (∀ k ∈ s, Filter.Tendsto (F k) Filter.atTop (nhds (L k))) →
          Filter.Tendsto (fun m ↦ ∑ k ∈ s, F k m) Filter.atTop (nhds (∑ k ∈ s, L k)) := by
        intro s F L hF
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | cons x s hx ih =>
          simp_rw [Finset.sum_cons]
          exact (hF x (Finset.mem_cons_self x s)).add
            (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))
      refine hsum Finset.univ fun i _ ↦ hsum Finset.univ fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [ha_diag, mul_zero]; exact tendsto_const_nhds
      · exact (tendsto_two_pow_mul_heatKernelMatrix_div w ht_pos hij).mul_const (a i j)
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

end HeatKernelOps

end HeatKernelComparison

end ProbabilityTheory
