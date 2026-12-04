module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ClusteredCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Shifted Chebyshev Minimax Polynomials and Conjugate Gradient Cluster Bounds

For $0 < a \le b$, this module constructs the unit-normalized shifted Chebyshev polynomial
$p_k(t) = T_k\bigl((b + a - 2t)/(b - a)\bigr) / T_k\bigl((b + a)/(b - a)\bigr)$ (with the
degenerate limit $(1 - t/a)^k$ when $a = b$), establishes its unit normalization $p_k(0) = 1$,
explicit equioscillation at the $k + 1$ shifted Chebyshev nodes on $[a, b]$, exact supremum formula
$1 / T_k((b+a)/(b-a)) = 2 \gamma^k / (1 + \gamma^{2k})$ with
$\gamma = (\sqrt{b/a} - 1) / (\sqrt{b/a} + 1)$, sharp geometric upper bound $2 \gamma^k$, and
equioscillation minimax optimality over all real polynomials of degree at most $k$ satisfying
$p(0) = 1$.

Applying this minimax theory to Hermitian positive definite linear systems $A x = b$, the module
proves the sharp and geometric Conjugate Gradient $A$-energy convergence rates on $[a, b]$, the
Axelsson--Lindskog outlier-deflation bound for isolated eigenvalues outside $[a, b]$ (including
the constant-free large-outlier corollary), exact finite termination in at most the number of
distinct eigenvalues of $A$, and the Lanczos Petrov--Galerkin orthogonality identity
$Q_k^* r_k^{\mathrm{CG}} = 0$.

## Main declarations

- `NumericalAnalysis.KrylovChebyshev.shiftedChebyshevUnitPoly`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshevUnitPoly_def`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshevUnitPoly_zero`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshev_eval_zero_eq_one`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshevUnitPoly_degree_le`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshevUnitPoly_mem_residualPolySet`.
- `NumericalAnalysis.KrylovChebyshev.chebyshevIntervalNode`,
  `NumericalAnalysis.KrylovChebyshev.chebyshevIntervalNode_mem_Icc`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshev_eval_node`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshev_sup_Icc_eq`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshev_inv_T_eq_geom`,
  `NumericalAnalysis.KrylovChebyshev.abs_eval_shiftedChebyshevUnitPoly_le`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshev_sup_Icc_le`,
  `NumericalAnalysis.KrylovChebyshev.shiftedChebyshev_isMinimax_on_Icc`,
  `NumericalAnalysis.KrylovChebyshev.isLeast_sup_Icc_shiftedChebyshev`.
- `NumericalAnalysis.KrylovChebyshev.cg_energyNorm_shiftedChebyshev_sharp`,
  `NumericalAnalysis.KrylovChebyshev.cg_energyNorm_chebyshev_rate`,
  `NumericalAnalysis.KrylovChebyshev.cg_outlierCluster_deflation_rate`,
  `NumericalAnalysis.KrylovChebyshev.cg_largeOutlier_deflation_rate`,
  `NumericalAnalysis.KrylovChebyshev.cg_finiteTermination_of_eigenvalues_subset`,
  `NumericalAnalysis.KrylovChebyshev.cg_finiteTermination_distinctEigenvalues`,
  `NumericalAnalysis.KrylovChebyshev.cgIterate_lanczos_petrovGalerkin`,
  `NumericalAnalysis.KrylovChebyshev.exists_chebyshev_cg_cluster_witness`.
-/

public section

open Polynomial

namespace NumericalAnalysis.KrylovChebyshev

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section ShiftedChebyshev

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma ratio_eq_half_add_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let γ : ℝ := (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)
    (b + a) / (b - a) = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
  intro γ
  let κ : ℝ := b / a
  have hκ_gt : 1 < κ := (one_lt_div ha).mpr hab
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
  have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
  have hs_add : Real.sqrt κ + 1 ≠ 0 := by positivity
  have hs_sub : Real.sqrt κ - 1 ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
  have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
  have hb : b = κ * a := (div_mul_cancel₀ b ha.ne').symm
  rw [inv_inv, show (b + a) / (b - a) = (κ + 1) / (κ - 1) by
      rw [hb]; field_simp [ha.ne', hκ_sub],
    show γ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) from rfl, inv_div]
  field_simp [hs_add, hs_sub, hκ_sub]
  linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq

private lemma one_lt_ratio_of_pos_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 < (b + a) / (b - a) := by
  rw [one_lt_div (sub_pos.mpr hab)]
  linarith

private lemma bddAbove_abs_eval_image_Icc (p : ℝ[X]) (a b : ℝ) :
    BddAbove ((fun t : ℝ ↦ |p.eval t|) '' Set.Icc a b) := by
  have hcont : Continuous (fun t : ℝ ↦ |p.eval t|) := p.continuous.abs
  exact (isCompact_Icc.image hcont).bddAbove

/-- The unit-normalized shifted Chebyshev polynomial on $[a, b]$ of degree at most $k$:
$p_k(t) = T_k\bigl((b + a - 2t)/(b - a)\bigr) / T_k\bigl((b + a)/(b - a)\bigr)$ for $a \ne b$,
and the degenerate limit $(1 - a^{-1} t)^k$ when $a = b$. -/
noncomputable def shiftedChebyshevUnitPoly (a b : ℝ) (k : ℕ) : ℝ[X] :=
  if a = b then
    (1 - C a⁻¹ * X) ^ k
  else
    let ψ : ℝ[X] := C ((b + a) / (b - a)) - C (2 / (b - a)) * X
    let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
    C (Q.eval 0)⁻¹ * Q

/-- Definitional expansion of `shiftedChebyshevUnitPoly`. -/
theorem shiftedChebyshevUnitPoly_def (a b : ℝ) (k : ℕ) :
    shiftedChebyshevUnitPoly a b k =
      if a = b then
        (1 - C a⁻¹ * X) ^ k
      else
        let ψ : ℝ[X] := C ((b + a) / (b - a)) - C (2 / (b - a)) * X
        let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
        C (Q.eval 0)⁻¹ * Q := by rfl

/-- The degree-`0` shifted Chebyshev unit polynomial is the constant polynomial `1`. -/
@[simp, grind =] theorem shiftedChebyshevUnitPoly_zero (a b : ℝ) :
    shiftedChebyshevUnitPoly a b 0 = 1 := by
  rw [shiftedChebyshevUnitPoly_def]
  split_ifs <;> simp [Polynomial.Chebyshev.T_zero]

/-- Degenerate-interval formula `shiftedChebyshevUnitPoly a a k = (1 - C a⁻¹ * X) ^ k`. -/
@[simp, grind =] theorem shiftedChebyshevUnitPoly_of_eq (a : ℝ) (k : ℕ) :
    shiftedChebyshevUnitPoly a a k = (1 - C a⁻¹ * X) ^ k := by
  simp [shiftedChebyshevUnitPoly_def]

/-- Non-degenerate-interval formula for `shiftedChebyshevUnitPoly` when `a ≠ b`. -/
theorem shiftedChebyshevUnitPoly_of_ne {a b : ℝ} (hab : a ≠ b) (k : ℕ) :
    shiftedChebyshevUnitPoly a b k =
      let ψ : ℝ[X] := C ((b + a) / (b - a)) - C (2 / (b - a)) * X
      let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
      C (Q.eval 0)⁻¹ * Q := by
  simp [shiftedChebyshevUnitPoly_def, hab]

/-- Pointwise evaluation formula for `shiftedChebyshevUnitPoly` on a non-degenerate interval
$a < b$. -/
theorem shiftedChebyshevUnitPoly_eval_of_lt {a b : ℝ} (hab : a < b) (k : ℕ) (t : ℝ) :
    (shiftedChebyshevUnitPoly a b k).eval t =
      (Polynomial.Chebyshev.T ℝ k).eval ((b + a - 2 * t) / (b - a)) /
        (Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)) := by
  rw [shiftedChebyshevUnitPoly_of_ne hab.ne]
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, mul_zero, sub_zero]
  rw [show (b + a) / (b - a) - 2 / (b - a) * t = (b + a - 2 * t) / (b - a) by ring]
  ring

/-- Unit normalization at the origin: `p_k(0) = 1` for every `0 < a ≤ b` and `k : ℕ`. -/
theorem shiftedChebyshev_eval_zero_eq_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    (shiftedChebyshevUnitPoly a b k).eval 0 = 1 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [shiftedChebyshevUnitPoly_of_eq]
  · rw [shiftedChebyshevUnitPoly_eval_of_lt hlt k 0, mul_zero, sub_zero]
    have hT_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)) :=
      Polynomial.Chebyshev.one_le_eval_T_real k (one_lt_ratio_of_pos_lt ha hlt).le
    exact div_self (by linarith)

/-- Degree bound: `shiftedChebyshevUnitPoly a b k` has degree at most `k`. -/
theorem shiftedChebyshevUnitPoly_degree_le (a b : ℝ) (k : ℕ) :
    (shiftedChebyshevUnitPoly a b k).degree ≤ k := by
  apply degree_le_of_natDegree_le
  rw [shiftedChebyshevUnitPoly_def]
  split_ifs
  · have hlin : (1 - C a⁻¹ * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left k hlin).trans (Nat.mul_one k).le)
  · have hψ : (C ((b + a) / (b - a)) - C (2 / (b - a)) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k hψ).trans (Nat.mul_one k).le

/-- Membership of `shiftedChebyshevUnitPoly a b k` in `Polynomial.residualPolySet ℝ k`. -/
theorem shiftedChebyshevUnitPoly_mem_residualPolySet {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    shiftedChebyshevUnitPoly a b k ∈ Polynomial.residualPolySet ℝ k :=
  Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (shiftedChebyshevUnitPoly_degree_le a b k),
      shiftedChebyshev_eval_zero_eq_one ha hab k⟩

/-- The $j$-th shifted Chebyshev equioscillation node on $[a, b]$,
$t_j = \frac{b + a}{2} - \frac{b - a}{2} \cos(j \pi / k)$. -/
noncomputable def chebyshevIntervalNode (a b : ℝ) (k j : ℕ) : ℝ :=
  (b + a) / 2 - (b - a) / 2 * Polynomial.Chebyshev.node k j

/-- Definitional expansion of `chebyshevIntervalNode`. -/
theorem chebyshevIntervalNode_def (a b : ℝ) (k j : ℕ) :
    chebyshevIntervalNode a b k j =
      (b + a) / 2 - (b - a) / 2 * Polynomial.Chebyshev.node k j := by rfl

/-- Every shifted Chebyshev node `chebyshevIntervalNode a b k j` lies in `[a, b]` when `a ≤ b`. -/
theorem chebyshevIntervalNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (k j : ℕ) :
    chebyshevIntervalNode a b k j ∈ Set.Icc a b := by
  have hnode := Polynomial.Chebyshev.node_mem_Icc (n := k) (i := j)
  rw [chebyshevIntervalNode_def]
  constructor <;> nlinarith [hnode.1, hnode.2]

/-- **Equioscillation at the shifted Chebyshev nodes**: for `0 < a < b` and `j ≤ k`,
`shiftedChebyshevUnitPoly a b k` alternates in sign with constant magnitude
`1 / T_k((b + a) / (b - a))` at the `k + 1` nodes `chebyshevIntervalNode a b k j`. -/
theorem shiftedChebyshev_eval_node {a b : ℝ} (hab : a < b) {k j : ℕ} (hj : j ≤ k) :
    (shiftedChebyshevUnitPoly a b k).eval (chebyshevIntervalNode a b k j) =
      (-1 : ℝ) ^ j / (Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)) := by
  rw [shiftedChebyshevUnitPoly_eval_of_lt hab k, chebyshevIntervalNode_def]
  have hsub : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have harg : (b + a - 2 * ((b + a) / 2 - (b - a) / 2 * Polynomial.Chebyshev.node k j)) /
      (b - a) = Polynomial.Chebyshev.node k j := by
    field_simp [hsub]
    ring
  rw [harg, Polynomial.Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr hj)]

/-- **Exact supremum on `[a, b]`**: for `0 < a < b`, the uniform norm of
`shiftedChebyshevUnitPoly a b k` on `[a, b]` equals `((T_k ((b + a) / (b - a)))⁻¹)`. -/
theorem shiftedChebyshev_sup_Icc_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    sSup ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b) =
      ((Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)))⁻¹ := by
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)) :=
    lt_of_lt_of_le zero_lt_one
      (Polynomial.Chebyshev.one_le_eval_T_real k (one_lt_ratio_of_pos_lt ha hab).le)
  have hne : ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b).Nonempty :=
    ⟨|(shiftedChebyshevUnitPoly a b k).eval a|, a, ⟨le_rfl, hab.le⟩, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [shiftedChebyshevUnitPoly_eval_of_lt hab k t, abs_div, abs_of_pos hT_pos,
      div_eq_mul_inv]
    have harg : |(b + a - 2 * t) / (b - a)| ≤ 1 := by
      have hsub : 0 < b - a := sub_pos.mpr hab
      rw [abs_div, abs_of_pos hsub, div_le_one hsub, abs_le]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc |(Polynomial.Chebyshev.T ℝ k).eval ((b + a - 2 * t) / (b - a))| *
            ((Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)))⁻¹
        ≤ 1 * ((Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (Polynomial.Chebyshev.abs_eval_T_real_le_one k harg) (inv_nonneg.mpr hT_pos.le)
      _ = ((Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)))⁻¹ := one_mul _
  · have hmem : |(shiftedChebyshevUnitPoly a b k).eval (chebyshevIntervalNode a b k 0)| ∈
        (fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b :=
      ⟨chebyshevIntervalNode a b k 0, chebyshevIntervalNode_mem_Icc hab.le k 0, rfl⟩
    have hval : |(shiftedChebyshevUnitPoly a b k).eval (chebyshevIntervalNode a b k 0)| =
        ((Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)))⁻¹ := by
      rw [shiftedChebyshev_eval_node hab (Nat.zero_le k), pow_zero, one_div,
        abs_of_pos (inv_pos.mpr hT_pos)]
    rw [← hval]
    exact le_csSup (bddAbove_abs_eval_image_Icc _ a b) hmem

/-- **Closed-form geometric expression** for the exact Chebyshev minimax value:
$1 / T_k\bigl((b + a)/(b - a)\bigr) = 2 \gamma^k / (1 + \gamma^{2k})$ where
$\gamma = (\sqrt{b/a} - 1)/(\sqrt{b/a} + 1)$. -/
theorem shiftedChebyshev_inv_T_eq_geom {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    let γ : ℝ := (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)
    ((Polynomial.Chebyshev.T ℝ k).eval ((b + a) / (b - a)))⁻¹ =
      2 * γ ^ k / (1 + γ ^ (2 * k)) := by
  intro γ
  have hκ_gt : 1 < b / a := (one_lt_div ha).mpr hab
  have hsqrt_gt : 1 < Real.sqrt (b / a) := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  rw [ratio_eq_half_add_inv ha hab,
    chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_ne) k, inv_inv, inv_div]
  have hpow_ne : γ ^ k ≠ 0 := pow_ne_zero k hγ_ne
  have h2k : γ ^ (2 * k) = γ ^ k * γ ^ k := by rw [two_mul, pow_add]
  rw [inv_pow, h2k]
  field_simp [hpow_ne]

/-- Pointwise geometric bound on `[a, b]` for `shiftedChebyshevUnitPoly a b k`:
for every `t ∈ [a, b]`, $|p_k(t)| \le 2 \bigl((\sqrt{b/a} - 1)/(\sqrt{b/a} + 1)\bigr)^k$. -/
theorem abs_eval_shiftedChebyshevUnitPoly_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |(shiftedChebyshevUnitPoly a b k).eval t| ≤
      2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta, shiftedChebyshevUnitPoly_of_eq, div_self ha.ne', Real.sqrt_one, sub_self, zero_div]
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · simp [inv_mul_cancel₀ ha.ne', hk0]
  · have hmem : |(shiftedChebyshevUnitPoly a b k).eval t| ∈
        (fun s : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval s|) '' Set.Icc a b :=
      ⟨t, ht, rfl⟩
    refine (le_csSup (bddAbove_abs_eval_image_Icc _ a b) hmem).trans ?_
    rw [shiftedChebyshev_sup_Icc_eq ha hlt k, shiftedChebyshev_inv_T_eq_geom ha hlt k]
    set γ : ℝ := (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)
    have hκ_gt : 1 < b / a := (one_lt_div ha).mpr hlt
    have hsqrt_gt : 1 < Real.sqrt (b / a) := by rwa [Real.lt_sqrt zero_le_one, one_pow]
    have hγ_nonneg : 0 ≤ γ := (div_pos (sub_pos.mpr hsqrt_gt) (by positivity)).le
    have hden : 1 ≤ 1 + γ ^ (2 * k) := le_add_of_nonneg_right (pow_nonneg hγ_nonneg _)
    exact div_le_self (mul_nonneg zero_le_two (pow_nonneg hγ_nonneg k)) hden

/-- **Sharp geometric upper bound on the supremum**: for `0 < a ≤ b` and `k : ℕ`,
$\sup_{t \in [a, b]} |p_k(t)| \le 2 \bigl((\sqrt{b/a} - 1)/(\sqrt{b/a} + 1)\bigr)^k$. -/
theorem shiftedChebyshev_sup_Icc_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    sSup ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b) ≤
      2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k := by
  have hne : ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b).Nonempty :=
    ⟨|(shiftedChebyshevUnitPoly a b k).eval a|, a, ⟨le_rfl, hab⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_eval_shiftedChebyshevUnitPoly_le ha hab k ht

/-- **Equioscillation minimax optimality on `[a, b]`**: among all real polynomials $p$ of degree
at most $k$ with $p(0) = 1$, `shiftedChebyshevUnitPoly a b k` minimizes
$\sup_{t \in [a, b]} |p(t)|$. -/
theorem shiftedChebyshev_isMinimax_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ)
    {p : ℝ[X]} (hp : p ∈ Polynomial.residualPolySet ℝ k) :
    sSup ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b) ≤
      sSup ((fun t : ℝ ↦ |p.eval t|) '' Set.Icc a b) := by
  have ⟨hp_deg, hp0⟩ := Polynomial.mem_residualPolySet_iff.mp hp
  have hp_deg' : p.degree ≤ k := Polynomial.mem_degreeLE.mp hp_deg
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Set.Icc_self, Set.image_singleton, Set.image_singleton, csSup_singleton, csSup_singleton,
      shiftedChebyshevUnitPoly_of_eq]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hp_const : p = C (p.coeff 0) := eq_C_of_degree_le_zero hp_deg'
      have hp_one : p = 1 := by
        rw [hp_const, eval_C] at hp0
        rw [hp_const, hp0, map_one]
      simp [hp_one]
    · simp [inv_mul_cancel₀ ha.ne', hk0]
  · rw [shiftedChebyshev_sup_Icc_eq ha hlt k]
    set M : ℝ := sSup ((fun t : ℝ ↦ |p.eval t|) '' Set.Icc a b)
    have hbdd : BddAbove ((fun t : ℝ ↦ |p.eval t|) '' Set.Icc a b) :=
      bddAbove_abs_eval_image_Icc p a b
    have hbound : ∀ t ∈ Set.Icc a b, |p.eval t| ≤ M := fun t ht ↦
      le_csSup hbdd ⟨t, ht, rfl⟩
    have hM_nonneg : 0 ≤ M := (abs_nonneg (p.eval a)).trans (hbound a ⟨le_rfl, hlt.le⟩)
    have hM_pos : 0 < M := by
      rcases eq_or_lt_of_le hM_nonneg with hM0 | hpos
      · exfalso
        have hzero : ∀ t ∈ Set.Icc a b, p.eval t = 0 := fun t ht ↦
          abs_nonpos_iff.mp ((hbound t ht).trans_eq hM0.symm)
        have hinf : (Set.Icc a b).Infinite := Set.Icc_infinite hlt
        have hp_zero : p = 0 := by
          by_contra hne
          have hsub : Set.Icc a b ⊆ (p.roots.toFinset : Set ℝ) := fun t ht ↦ by
            simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
            exact hzero t ht
          exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
        rw [hp_zero, eval_zero] at hp0
        norm_num at hp0
      · exact hpos
    let φ : ℝ[X] := C ((b + a) / 2) - C ((b - a) / 2) * X
    have hφ_deg : φ.natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    let P : ℝ[X] := C M⁻¹ * p.comp φ
    have hP_deg : P.degree ≤ k := by
      apply degree_le_of_natDegree_le
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_comp]
      have hp_nat : p.natDegree ≤ k := natDegree_le_of_degree_le hp_deg'
      exact (Nat.mul_le_mul_left p.natDegree hφ_deg).trans ((Nat.mul_one _).le.trans hp_nat)
    have hP_bnd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |P.eval s| ≤ 1 := fun s hs ↦ by
      have hφs : φ.eval s ∈ Set.Icc a b := by
        simp only [φ, eval_sub, eval_C, eval_mul, eval_X]
        constructor <;> nlinarith [hs.1, hs.2, hlt]
      simp only [P, eval_mul, eval_C, eval_comp, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      calc M⁻¹ * |p.eval (φ.eval s)| ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hbound _ hφs) (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    let s₀ : ℝ := (b + a) / (b - a)
    have hs₀_ge : 1 ≤ s₀ := (one_lt_ratio_of_pos_lt ha hlt).le
    have hφs₀ : φ.eval s₀ = 0 := by
      have hsub : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      simp only [φ, s₀, eval_sub, eval_C, eval_mul, eval_X]
      field_simp [hsub]
      ring
    have hcheb := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := k) (k := 0) hs₀_ge hP_deg hP_bnd
    simp only [Function.iterate_zero, id_eq] at hcheb
    have hPs₀ : P.eval s₀ = M⁻¹ := by
      simp only [P, eval_mul, eval_C, eval_comp, hφs₀, hp0, mul_one]
    rw [hPs₀] at hcheb
    have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ k).eval s₀ :=
      lt_of_lt_of_le zero_lt_one (Polynomial.Chebyshev.one_le_eval_T_real k hs₀_ge)
    have hinv := inv_anti₀ (inv_pos.mpr hM_pos) hcheb
    simpa only [inv_inv] using hinv

/-- `IsLeast` formulation of the shifted Chebyshev minimax theorem on `[a, b]`. -/
theorem isLeast_sup_Icc_shiftedChebyshev {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    IsLeast ((fun p : ℝ[X] ↦ sSup ((fun t : ℝ ↦ |p.eval t|) '' Set.Icc a b)) ''
      Polynomial.residualPolySet ℝ k)
      (sSup ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b)) := by
  refine ⟨⟨shiftedChebyshevUnitPoly a b k,
      shiftedChebyshevUnitPoly_mem_residualPolySet ha hab k, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact shiftedChebyshev_isMinimax_on_Icc ha hab k hp

end ShiftedChebyshev

section CGClusterAndTermination

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma l2_opNorm_aeval_le_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (p : 𝕜[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : I, ‖p.eval (hA.eigenvalues i : 𝕜)‖ ≤ M) :
    ‖aeval A p‖ ≤ M := by
  let U := hA.eigenvectorUnitary
  have hU_inv : (U : Matrix I I 𝕜)⁻¹ = ((star U : Matrix.unitaryGroup I 𝕜) : Matrix I I 𝕜) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hspec : A = (U : Matrix I I 𝕜) * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (U : Matrix I I 𝕜)⁻¹ := by
    rw [hU_inv]
    exact hA.spectral_theorem.trans rfl
  rw [Matrix.aeval_conj_diagonal Unitary.isUnit_coe _ hspec p, hU_inv,
    CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hM0).mpr hM

private lemma energyNorm_aeval_le_of_posDef {A : Matrix I I 𝕜} (hA : A.PosDef) (p : 𝕜[X])
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : I, ‖p.eval (hA.isHermitian.eigenvalues i : 𝕜)‖ ≤ M)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm ((aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v) ≤
      M * A.energyNorm v := by
  have hS_sq : CFC.sqrt A * CFC.sqrt A = A := by rw [← sq, CFC.sq_sqrt A]
  have hS_herm : (CFC.sqrt A).IsHermitian := by simpa using (CFC.sqrt_nonneg A).1
  have hnorm_eq : ∀ u : EuclideanSpace 𝕜 I, A.energyNorm u = ‖(CFC.sqrt A).toEuclideanLin u‖ := by
    intro u
    have hinner : ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin u⟫_𝕜 =
        ⟪u, A.toEuclideanLin u⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hS_herm.eq]
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hS_sq]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre : ‖(CFC.sqrt A).toEuclideanLin u‖ ^ 2 = RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 := by
      simpa using congr_arg RCLike.re hinner
    rw [Matrix.energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]
  have hcommA : Commute (CFC.sqrt A) A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
    simpa only [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ ↑(NNReal.sqrt x.toNNReal)) (fun x : ℝ ↦ x) A
  have hcomm_p : ∀ q : 𝕜[X], CFC.sqrt A * aeval A q = aeval A q * CFC.sqrt A := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ q₁ hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul, (hcommA.pow_right n).eq]
  rw [Matrix.aeval_toEuclideanLin_eq, hnorm_eq, hnorm_eq]
  have hmul : (CFC.sqrt A).toEuclideanLin ((aeval A p).toEuclideanLin v) =
      (aeval A p).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hcomm_p p]
  rw [hmul]
  exact ((aeval A p).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_aeval_le_of_isHermitian hA.isHermitian p hM0 hM)
      (norm_nonneg _))

private lemma abs_one_sub_div_le_max_endpoints {a b μ t : ℝ} (hμ : μ ≠ 0)
    (ht : t ∈ Set.Icc a b) :
    |1 - t / μ| ≤ max |1 - a / μ| |1 - b / μ| := by
  have hbetween : (1 - a / μ ≤ 1 - t / μ ∧ 1 - t / μ ≤ 1 - b / μ) ∨
      (1 - b / μ ≤ 1 - t / μ ∧ 1 - t / μ ≤ 1 - a / μ) := by
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · left
      have h1 : t / μ ≤ a / μ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right ht.1 (inv_nonpos.mpr hneg.le)
      have h2 : b / μ ≤ t / μ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right ht.2 (inv_nonpos.mpr hneg.le)
      exact ⟨by linarith, by linarith⟩
    · right
      exact ⟨by have := div_le_div_of_nonneg_right ht.2 hpos.le; linarith,
        by have := div_le_div_of_nonneg_right ht.1 hpos.le; linarith⟩
  rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc -(max |1 - a / μ| |1 - b / μ|) ≤ -|1 - a / μ| := neg_le_neg (le_max_left _ _)
        _ ≤ 1 - a / μ := neg_abs_le _
        _ ≤ 1 - t / μ := h1
    · calc 1 - t / μ ≤ 1 - b / μ := h2
        _ ≤ |1 - b / μ| := le_abs_self _
        _ ≤ max |1 - a / μ| |1 - b / μ| := le_max_right _ _
  · rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc -(max |1 - a / μ| |1 - b / μ|) ≤ -|1 - b / μ| := neg_le_neg (le_max_right _ _)
        _ ≤ 1 - b / μ := neg_abs_le _
        _ ≤ 1 - t / μ := h1
    · calc 1 - t / μ ≤ 1 - a / μ := h2
        _ ≤ |1 - a / μ| := le_abs_self _
        _ ≤ max |1 - a / μ| |1 - b / μ| := le_max_left _ _

/-- **Sharp shifted-Chebyshev Conjugate Gradient bound**: when the spectrum of $A > 0$ lies in
$[a, b]$ ($0 < a \le b$),
$\|x_k - x_\star\|_A \le \bigl(\sup_{t \in [a, b]} |p_k(t)|\bigr) \|x_0 - x_\star\|_A$,
where $p_k = \text{shiftedChebyshevUnitPoly}\;a\;b\;k$. -/
theorem cg_energyNorm_shiftedChebyshev_sharp {A : Matrix I I 𝕜} (hA : A.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc a b)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin rhs
    A.energyNorm (A.cgIterate rhs x₀ k - x_star) ≤
      sSup ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly a b k).eval t|) '' Set.Icc a b) *
        A.energyNorm (x₀ - x_star) := by
  intro x_star
  let pR := shiftedChebyshevUnitPoly a b k
  let p : 𝕜[X] := pR.map (algebraMap ℝ 𝕜)
  have hpR_mem := shiftedChebyshevUnitPoly_mem_residualPolySet ha hab k
  have ⟨hpR_deg, hpR0⟩ := Polynomial.mem_residualPolySet_iff.mp hpR_mem
  have heval_map : ∀ t : ℝ, p.eval (t : 𝕜) = ((pR.eval t : ℝ) : 𝕜) := fun t ↦ by
    rw [show p = pR.map (algebraMap ℝ 𝕜) from rfl, eval_map, ← aeval_def,
      aeval_algebraMap_apply]
    rfl
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_map_le.trans (Polynomial.mem_degreeLE.mp hpR_deg)),
        by rw [← RCLike.ofReal_zero, heval_map 0, hpR0, RCLike.ofReal_one]⟩
  set M : ℝ := sSup ((fun t : ℝ ↦ |pR.eval t|) '' Set.Icc a b)
  have hbdd := bddAbove_abs_eval_image_Icc pR a b
  have hM0 : 0 ≤ M := (abs_nonneg (pR.eval a)).trans (le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
  have hp_eval : ∀ i : I, ‖p.eval (hA.isHermitian.eigenvalues i : 𝕜)‖ ≤ M := fun i ↦ by
    rw [heval_map _, RCLike.norm_ofReal]
    exact le_csSup hbdd ⟨hA.isHermitian.eigenvalues i, heig i, rfl⟩
  exact ((Matrix.isLeast_energyNorm_cgIterate_sub hA rhs x₀ k).2 ⟨p, hp_mem, rfl⟩).trans
    (energyNorm_aeval_le_of_posDef hA p hM0 hp_eval (x₀ - x_star))

/-- **SPD Conjugate Gradient Chebyshev convergence rate**: when every eigenvalue of $A > 0$ lies
in $[a, b]$ ($0 < a \le b$) and $\kappa = b / a$,
$\|x_k - x_\star\|_A \le 2 \bigl((\sqrt{\kappa} - 1)/(\sqrt{\kappa} + 1)\bigr)^k
  \|x_0 - x_\star\|_A$. -/
theorem cg_energyNorm_chebyshev_rate {A : Matrix I I 𝕜} (hA : A.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc a b)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin rhs
    let κ := b / a
    A.energyNorm (A.cgIterate rhs x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * A.energyNorm (x₀ - x_star) :=
  (cg_energyNorm_shiftedChebyshev_sharp hA ha hab heig rhs x₀ k).trans
    (mul_le_mul_of_nonneg_right (shiftedChebyshev_sup_Icc_le ha hab k) (A.energyNorm_nonneg _))

/-- **Axelsson--Lindskog outlier-cluster deflation bound for Conjugate Gradients**: if every
eigenvalue of $A > 0$ lies either in a finite set $\sigma_0$ of isolated nonzero outliers or in
the spectral cluster $[a, b]$ ($0 < a \le b$), then for every $k \ge |\sigma_0|$,
$\|x_k - x_\star\|_A \le 2 \Bigl(\prod_{\mu \in \sigma_0} \max(|1 - a/\mu|, |1 - b/\mu|)\Bigr)
  \bigl((\sqrt{b/a} - 1)/(\sqrt{b/a} + 1)\bigr)^{k - |\sigma_0|} \|x_0 - x_\star\|_A$. -/
theorem cg_outlierCluster_deflation_rate {A : Matrix I I 𝕜} (hA : A.PosDef)
    {σ₀ : Finset ℝ} (hσ₀ : ∀ μ ∈ σ₀, μ ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hspec : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ₀ ∨
      hA.isHermitian.eigenvalues i ∈ Set.Icc a b)
    (rhs x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : σ₀.card ≤ k) :
    let x_star := A⁻¹.toEuclideanLin rhs
    let κ := b / a
    A.energyNorm (A.cgIterate rhs x₀ k - x_star) ≤
      2 * (∏ μ ∈ σ₀, max |1 - a / μ| |1 - b / μ|) *
        ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (k - σ₀.card) *
        A.energyNorm (x₀ - x_star) := by
  have hC0 : 0 ≤ ∏ μ ∈ σ₀, max |1 - a / μ| |1 - b / μ| :=
    Finset.prod_nonneg fun μ _ ↦ le_max_of_le_left (abs_nonneg _)
  have hC : ∀ i : I, hA.isHermitian.eigenvalues i ∉ σ₀ →
      (∏ μ ∈ σ₀, |1 - hA.isHermitian.eigenvalues i / μ|) ≤
        ∏ μ ∈ σ₀, max |1 - a / μ| |1 - b / μ| := fun i hi ↦ by
    have hIcc : hA.isHermitian.eigenvalues i ∈ Set.Icc a b := (hspec i).resolve_left hi
    gcongr with μ hμ
    exact abs_one_sub_div_le_max_endpoints (hσ₀ μ hμ) hIcc
  exact Matrix.energyNorm_cgIterate_sub_le_clustered hA hσ₀ ha hab hspec hC0 hC rhs x₀ hk

/-- **Large-outlier deflation corollary**: when all isolated outliers $\mu \in \sigma_0$ lie above
the cluster $[a, b]$ ($\mu \ge b$), the deflation factor is at most `1`, so for all
$k \ge |\sigma_0|$,
$\|x_k - x_\star\|_A \le 2 \bigl((\sqrt{b/a} - 1)/(\sqrt{b/a} + 1)\bigr)^{k - |\sigma_0|}
  \|x_0 - x_\star\|_A$. -/
theorem cg_largeOutlier_deflation_rate {A : Matrix I I 𝕜} (hA : A.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {σ₀ : Finset ℝ} (hσ₀ : ∀ μ ∈ σ₀, b ≤ μ)
    (hspec : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ₀ ∨
      hA.isHermitian.eigenvalues i ∈ Set.Icc a b)
    (rhs x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : σ₀.card ≤ k) :
    let x_star := A⁻¹.toEuclideanLin rhs
    let κ := b / a
    A.energyNorm (A.cgIterate rhs x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (k - σ₀.card) *
        A.energyNorm (x₀ - x_star) := by
  have hσ₀_ne : ∀ μ ∈ σ₀, μ ≠ 0 := fun μ hμ ↦ (lt_of_lt_of_le (ha.trans_le hab) (hσ₀ μ hμ)).ne'
  have hprod_le : (∏ μ ∈ σ₀, max |1 - a / μ| |1 - b / μ|) ≤ 1 := by
    have h1 : (∏ μ ∈ σ₀, max |1 - a / μ| |1 - b / μ|) ≤ ∏ _μ ∈ σ₀, (1 : ℝ) := by
      gcongr with μ hμ
      have hμ_pos : 0 < μ := lt_of_lt_of_le (ha.trans_le hab) (hσ₀ μ hμ)
      have ha_div : 0 ≤ a / μ ∧ a / μ ≤ 1 :=
        ⟨div_nonneg ha.le hμ_pos.le, (div_le_one hμ_pos).mpr (hab.trans (hσ₀ μ hμ))⟩
      have hb_div : 0 ≤ b / μ ∧ b / μ ≤ 1 :=
        ⟨div_nonneg (ha.le.trans hab) hμ_pos.le, (div_le_one hμ_pos).mpr (hσ₀ μ hμ)⟩
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    simpa only [Finset.prod_const_one] using h1
  have hκ_ge : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hsqrt_ge : 1 ≤ Real.sqrt (b / a) := Real.le_sqrt_of_sq_le (by linarith)
  have hγ_nonneg : 0 ≤ (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1) :=
    div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)
  have hmain := cg_outlierCluster_deflation_rate hA hσ₀_ne ha hab hspec rhs x₀ hk
  have hen_nn : 0 ≤ A.energyNorm (x₀ - A⁻¹.toEuclideanLin rhs) := A.energyNorm_nonneg _
  dsimp only at hmain ⊢
  calc A.energyNorm (A.cgIterate rhs x₀ k - A⁻¹.toEuclideanLin rhs)
      ≤ 2 * (∏ μ ∈ σ₀, max |1 - a / μ| |1 - b / μ|) *
          ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (k - σ₀.card) *
          A.energyNorm (x₀ - A⁻¹.toEuclideanLin rhs) := hmain
    _ ≤ 2 * 1 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (k - σ₀.card) *
          A.energyNorm (x₀ - A⁻¹.toEuclideanLin rhs) := by
        gcongr
    _ = 2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (k - σ₀.card) *
          A.energyNorm (x₀ - A⁻¹.toEuclideanLin rhs) := by ring

/-- **Finite termination of Conjugate Gradients on a finite spectral container**: if every
eigenvalue of $A > 0$ belongs to a finite set $\sigma \subset \mathbb{R}$, then
$x_k = A^{-1} b$ for every $k \ge |\sigma|$. -/
theorem cg_finiteTermination_of_eigenvalues_subset {A : Matrix I I 𝕜} (hA : A.PosDef)
    {σ : Finset ℝ} (hspec : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ)
    (rhs x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : σ.card ≤ k) :
    A.cgIterate rhs x₀ k = A⁻¹.toEuclideanLin rhs := by
  let x_star := A⁻¹.toEuclideanLin rhs
  let σ' := σ.filter (· ≠ 0)
  have hspec' : ∀ i : I, hA.isHermitian.eigenvalues i ∈ σ' := fun i ↦
    Finset.mem_filter.mpr ⟨hspec i, (hA.eigenvalues_pos i).ne'⟩
  have hcard' : σ'.card ≤ k := (Finset.card_filter_le _ _).trans hk
  let p : 𝕜[X] := ∏ μ ∈ σ', (1 - C ((μ : 𝕜)⁻¹) * X)
  have hp_deg : p.degree ≤ k := by
    refine (degree_prod_le σ' _).trans ?_
    have hsum : ∑ μ ∈ σ', (1 - C ((μ : 𝕜)⁻¹) * X).degree ≤ ∑ _μ ∈ σ', (1 : WithBot ℕ) :=
      Finset.sum_le_sum fun μ _ ↦ (degree_sub_le _ _).trans
        (max_le (degree_one_le.trans (by norm_cast)) (Polynomial.degree_C_mul_X_le _))
    refine hsum.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard'
  have hp0 : p.eval 0 = 1 := by
    simp only [p, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
      Finset.prod_const_one]
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k :=
    Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr hp_deg, hp0⟩
  have hp_eval : ∀ i : I, ‖p.eval (hA.isHermitian.eigenvalues i : 𝕜)‖ ≤ 0 := fun i ↦ by
    have hμ_ne : (hA.isHermitian.eigenvalues i : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne'
    have hzero : p.eval (hA.isHermitian.eigenvalues i : 𝕜) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (hspec' i) (by simp [inv_mul_cancel₀ hμ_ne])
    rw [hzero, norm_zero]
  have hle : A.energyNorm (A.cgIterate rhs x₀ k - x_star) ≤ 0 := by
    have h1 := (Matrix.isLeast_energyNorm_cgIterate_sub hA rhs x₀ k).2 ⟨p, hp_mem, rfl⟩
    have h2 := energyNorm_aeval_le_of_posDef hA p le_rfl hp_eval (x₀ - x_star)
    rw [zero_mul] at h2
    exact h1.trans h2
  exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hA).mp
    (le_antisymm hle (A.energyNorm_nonneg _)))

/-- **Exact finite termination of Conjugate Gradients in at most the number of distinct
eigenvalues**: if $k \ge |\mathrm{range}(\lambda(A))|$, then $x_k = A^{-1} b$. -/
theorem cg_finiteTermination_distinctEigenvalues {A : Matrix I I 𝕜} (hA : A.PosDef)
    (rhs x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (Set.range hA.isHermitian.eigenvalues).ncard ≤ k) :
    A.cgIterate rhs x₀ k = A⁻¹.toEuclideanLin rhs := by
  have hfin : (Set.range hA.isHermitian.eigenvalues).Finite := Set.finite_range _
  refine cg_finiteTermination_of_eigenvalues_subset hA (σ := hfin.toFinset)
    (fun i ↦ hfin.mem_toFinset.mpr ⟨i, rfl⟩) rhs x₀ ?_
  rwa [Set.ncard_eq_toFinset_card _ hfin] at hk

/-- **Lanczos Petrov--Galerkin orthogonality of Conjugate Gradients**: when the $k$-th Krylov
subspace has full dimension $k$, the $k$-th Conjugate Gradient residual is orthogonal to all
$k$ Lanczos basis columns, i.e., $Q_k^* (b - A x_k) = 0$. -/
theorem cgIterate_lanczos_petrovGalerkin {A : Matrix I I 𝕜} (hA : A.PosDef)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ)
    (hdim : Module.finrank 𝕜
      (Module.End.krylovSubspace A.toEuclideanLin (rhs - A.toEuclideanLin x₀) k) = k) :
    (Matrix.lanczosQ A (rhs - A.toEuclideanLin x₀) k)ᴴ.toEuclideanLin
      (rhs - A.toEuclideanLin (A.cgIterate rhs x₀ k)) = 0 := by
  let r₀ := rhs - A.toEuclideanLin x₀
  let r_k := rhs - A.toEuclideanLin (A.cgIterate rhs x₀ k)
  apply WithLp.ofLp_injective 2
  ext j
  have hcol : Matrix.lanczosVec A r₀ j ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k := by
    rw [← Matrix.span_lanczosVec_eq_krylovSubspace hA.isHermitian hdim]
    exact Submodule.subset_span ⟨j, rfl⟩
  have horth := Matrix.cgIterate_orthog hA rhs x₀ k hcol
  have hcoord : ((Matrix.lanczosQ A r₀ k)ᴴ.toEuclideanLin r_k).ofLp j =
      ⟪Matrix.lanczosVec A r₀ j, r_k⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : I, (Matrix.lanczosQ A r₀ k)ᴴ j i * r_k.ofLp i =
      ∑ i : I, r_k.ofLp i * star ((Matrix.lanczosVec A r₀ j).ofLp i)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.lanczosQ_apply, mul_comm]
  rw [hcoord, inner_eq_zero_symm.mp horth]
  rfl

end CGClusterAndTermination

section Witness

/-- Concrete non-vacuity and sharpness witness:
1. On $[1, 9]$ with degree $k = 2$, `shiftedChebyshevUnitPoly 1 9 2` satisfies $p_2(0) = 1$ and
   attains exact uniform norm $8/17 < 1/2 = 2 ((\sqrt{9}-1)/(\sqrt{9}+1))^2$ on $[1, 9]$.
2. On $\mathbb{R}^3$, the positive definite matrix $A = \mathrm{diag}(4, 4, 1)$ has only $2 < 3$
   distinct eigenvalues, so Conjugate Gradients terminates exactly at step $k = 2$. -/
theorem exists_chebyshev_cg_cluster_witness :
    (shiftedChebyshevUnitPoly 1 9 2).eval 0 = 1 ∧
      sSup ((fun t : ℝ ↦ |(shiftedChebyshevUnitPoly 1 9 2).eval t|) '' Set.Icc 1 9) = 8 / 17 ∧
      (8 / 17 : ℝ) < 2 * ((Real.sqrt (9 / 1) - 1) / (Real.sqrt (9 / 1) + 1)) ^ 2 ∧
      ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) (rhs : EuclideanSpace ℝ (Fin 3)),
        (Set.range hA.isHermitian.eigenvalues).ncard ≤ 2 ∧
          A.cgIterate rhs 0 0 ≠ A⁻¹.toEuclideanLin rhs ∧
          A.cgIterate rhs 0 2 = A⁻¹.toEuclideanLin rhs := by
  refine ⟨shiftedChebyshev_eval_zero_eq_one (by norm_num) (by norm_num) 2, ?_, ?_, ?_⟩
  · rw [shiftedChebyshev_sup_Icc_eq (by norm_num) (by norm_num) 2]
    have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval ((9 + 1) / (9 - 1)) = 17 / 8 := by
      have hrec : Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.T ℝ 1 - Polynomial.Chebyshev.T ℝ 0 := by
        simpa using Polynomial.Chebyshev.T_add_two ℝ 0
      rw [hrec]
      simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero]
      norm_num
    rw [hT2]
    norm_num
  · have hsqrt9 : Real.sqrt (9 / 1 : ℝ) = 3 := by
      rw [div_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9]
    norm_num
  · let d : Fin 3 → ℝ := ![4, 4, 1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
    let rhs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 4, 1]
    have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> simp [d]
    have hsub : Set.range hA.isHermitian.eigenvalues ⊆ ({4, 1} : Finset ℝ) := by
      rintro μ ⟨i, rfl⟩
      have hmem : hA.isHermitian.eigenvalues i ∈ Set.range d := by
        have hv : A.mulVec (hA.isHermitian.eigenvectorBasis i).ofLp =
            hA.isHermitian.eigenvalues i • (hA.isHermitian.eigenvectorBasis i).ofLp :=
          hA.isHermitian.mulVec_eigenvectorBasis i
        have hne : (hA.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := by
          intro hz
          have h1 : ‖hA.isHermitian.eigenvectorBasis i‖ = 1 :=
            hA.isHermitian.eigenvectorBasis.orthonormal.1 i
          rw [show hA.isHermitian.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 hz,
            norm_zero] at h1
          norm_num at h1
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        have hcomp := congr_fun hv j
        simp only [A, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcomp
        exact ⟨j, mul_right_cancel₀ hj hcomp⟩
      rcases hmem with ⟨j, hj⟩
      fin_cases j <;> simp [← hj, d]
    have hcard : (Set.range hA.isHermitian.eigenvalues).ncard ≤ 2 := by
      have hle := Set.ncard_le_ncard hsub ({4, 1} : Finset ℝ).finite_toSet
      have h2 : (({4, 1} : Finset ℝ) : Set ℝ).ncard ≤ 2 := by
        rw [Set.ncard_coe_finset]
        exact Finset.card_le_two
      exact hle.trans h2
    have hx0_ne : A.cgIterate rhs 0 0 ≠ A⁻¹.toEuclideanLin rhs := by
      rw [Matrix.cgIterate_zero]
      intro h0
      have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
      have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin rhs) = rhs := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]
      have hb0 : rhs = 0 := by
        calc rhs = A.toEuclideanLin (A⁻¹.toEuclideanLin rhs) := hmul.symm
          _ = A.toEuclideanLin 0 := by rw [← h0]
          _ = 0 := map_zero _
      have h0' := congr_fun (congr_arg WithLp.ofLp hb0) 0
      simp [rhs] at h0'
    exact ⟨A, hA, rhs, hcard, hx0_ne,
      cg_finiteTermination_distinctEigenvalues hA rhs 0 hcard⟩

end Witness

end NumericalAnalysis.KrylovChebyshev
