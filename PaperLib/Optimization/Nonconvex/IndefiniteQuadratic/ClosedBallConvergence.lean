/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.DynamicalSystem

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Global KL Convergence of Explicit DCA on Closed Euclidean Balls

This module proves the global sequence convergence theorem of Tuan and Yen (2013, Theorem 3.1) for
the explicit projected-gradient DCA iteration `PaperLib.Optimization.explicitDCASeq Q q C ρ x0` on
closed Euclidean balls `C = Metric.closedBall 0 r` (`r > 0`) under standard Lean axioms, via the
Kurdyka–Łojasiewicz descent theorem
(`PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent`) applied to the semialgebraic
extended-real objective
`Optimization.quadProgObjective Q q + VariationalAnalysis.charIndicator (Metric.closedBall 0 r)`.

## Main results

- `PaperLib.Optimization.tuan_yen_dca_explicit_closedBall_tendsto`: global sequence convergence of
  `PaperLib.Optimization.explicitDCASeq Q q (Metric.closedBall 0 r) ρ x0` to a
  Karush–Kuhn–Tucker point
  `xBar ∈ PaperLib.Optimization.kktPointSet Q q (Metric.closedBall 0 r)` whenever
  `hQ.maxEigenvalue < ρ` (`Matrix.IsHermitian.maxEigenvalue`) and `0 < ρ`, proved under standard
  Lean axioms.

## References

- Hoai An Le Thi and Tao Pham Dinh, *The DC (Difference of Convex Functions) Programming and DCA
  Revisited with DC Models of Real World Nonconvex Optimization Problems*, Annals of Operations
  Research, 2005, DOI `10.1007/s10479-004-5022-1`.
- Tao Pham Dinh and Hoai An Le Thi, *Convex analysis approach to d.c. programming: Theory,
  Algorithm and Applications*, Acta Mathematica Vietnamica, 1997.
- Hoang Ngoc Tuan and Nguyen Dong Yen, *Convergence of Pham Dinh–Le Thi's algorithm for the
  trust-region subproblem*, Journal of Global Optimization, 55 (2013), 337–347,
  DOI `10.1007/s10898-011-9820-0`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix NNReal
open Optimization

namespace PaperLib.Optimization

section ClosedBallDescent

private lemma explicitDCAStep_sufficient_decrease_of_closedBall
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    let y : EuclideanSpace ℝ (Fin n) := explicitDCAStep Q q C ρ x
    let a : ℝ := (ρ - max hQ.maxEigenvalue 0) / 2
    quadProgObjective Q q y + a * ‖y - x‖ ^ 2 ≤ quadProgObjective Q q x := by
  intro y a
  have hproj_ineq :
      ⟪x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y, x - y⟫_ℝ ≤ 0 := by
    simpa [y, explicitDCAStep_def] using
      inner_sub_metricProj_le_zero hne hclosed hconv (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) hx
  have hlin :
      ⟪Matrix.toEuclideanLin Q x + q, y - x⟫_ℝ ≤ -ρ * ‖y - x‖ ^ 2 := by
    have hsplit :
        ⟪x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y, x - y⟫_ℝ =
          ‖y - x‖ ^ 2 + ρ⁻¹ * ⟪Matrix.toEuclideanLin Q x + q, y - x⟫_ℝ := by
      have hvec :
          x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y =
            -(y - x) - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) := by
        abel
      have hxy : x - y = -(y - x) := by abel
      rw [hvec, hxy, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq, inner_smul_left, inner_neg_right, starRingEnd_apply,
        star_trivial]
      ring
    rw [hsplit] at hproj_ineq
    have hmul := mul_le_mul_of_nonneg_left hproj_ineq hρ_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul, mul_zero] at hmul
    linarith
  have hquad := quadProgObjective_sub_eq (Matrix.isHermitian_iff_isSymm.mp hQ) q x y
  have hray : ⟪Matrix.toEuclideanLin Q (y - x), y - x⟫_ℝ ≤ hQ.maxEigenvalue * ‖y - x‖ ^ 2 := by
    have h := hQ.re_inner_le_maxEigenvalue_mul_norm_sq (y - x)
    rwa [RCLike.re_to_real, real_inner_comm] at h
  have hmax : hQ.maxEigenvalue ≤ max hQ.maxEigenvalue 0 := le_max_left _ _
  have hquad_max :
      (1 / 2 : ℝ) * ⟪y - x, Matrix.toEuclideanLin Q (y - x)⟫_ℝ ≤
        (1 / 2 : ℝ) * max hQ.maxEigenvalue 0 * ‖y - x‖ ^ 2 := by
    rw [real_inner_comm]
    have h1 := mul_le_mul_of_nonneg_left hray (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 :
        (1 / 2 : ℝ) * (hQ.maxEigenvalue * ‖y - x‖ ^ 2) ≤
          (1 / 2 : ℝ) * (max hQ.maxEigenvalue 0 * ‖y - x‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
    linarith [h1, h2]
  have ha_eq : -ρ + (1 / 2 : ℝ) * max hQ.maxEigenvalue 0 ≤ -a := by
    have _h0 : 0 ≤ max hQ.maxEigenvalue 0 := le_max_right _ _
    dsimp [a]
    linarith
  have ha_mul :
      (-ρ + (1 / 2 : ℝ) * max hQ.maxEigenvalue 0) * ‖y - x‖ ^ 2 ≤
        (-a) * ‖y - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ha_eq (sq_nonneg _)
  linarith

private lemma hasFDerivAt_quadProgObjective_of_isHermitian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (q y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quadProgObjective Q q) (innerSL ℝ (Matrix.toEuclideanLin Q y + q)) y := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  let idCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := .id ℝ _
  have hL : HasFDerivAt L L y := L.hasFDerivAt
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x) idCLM y := hasFDerivAt_id y
  have h1 :
      HasFDerivAt (fun x ↦ ⟪x, L x⟫_ℝ) ((fderivInnerCLM ℝ (y, L y)).comp (idCLM.prod L)) y :=
    HasFDerivAt.inner (𝕜 := ℝ) hid hL
  have h2 :
      HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ⟪x, L x⟫_ℝ + ⟪q, x⟫_ℝ)
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (y, L y)).comp (idCLM.prod L)) + innerSL ℝ q) y :=
    (h1.const_mul (1 / 2 : ℝ)).add (innerSL ℝ q).hasFDerivAt
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_fderiv ?_
  · rw [quadProgObjective_apply]
    rfl
  · ext v
    have hcomm : ⟪y, L v⟫_ℝ = ⟪L y, v⟫_ℝ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ y v).symm
    change (1 / 2 : ℝ) * (⟪y, L v⟫_ℝ + ⟪v, L y⟫_ℝ) + ⟪q, v⟫_ℝ = ⟪L y + q, v⟫_ℝ
    rw [inner_add_left, hcomm, real_inner_comm v (L y)]
    ring

private lemma innerSL_explicitDCAStep_mem_frechetSubdiff_closedBall
    {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) :
    let y : EuclideanSpace ℝ (Fin n) := explicitDCAStep Q q C ρ x
    let g : EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanLin Q (y - x) - ρ • (y - x)
    innerSL ℝ g ∈
      VariationalAnalysis.frechetSubdiff
        (fun z ↦ (quadProgObjective Q q z : EReal) + VariationalAnalysis.charIndicator C z) y := by
  intro y g
  have hy_mem : y ∈ C := explicitDCAStep_mem Q q hne hclosed hconv ρ x
  have hnc :
      innerSL ℝ (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y) ∈
        VariationalAnalysis.frechetNormalCone C y := by
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hy_mem]
    intro z hz
    change ⟪x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y, z - y⟫_ℝ ≤ 0
    simpa [y, explicitDCAStep_def] using
      inner_sub_metricProj_le_zero hne hclosed hconv
        (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) hz
  have hnc_smul :
      ρ • innerSL ℝ (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y) ∈
        VariationalAnalysis.frechetNormalCone C y :=
    VariationalAnalysis.smul_mem_frechetNormalCone hρ_pos.le hnc
  have hvec_smul :
      ρ • innerSL ℝ (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y) =
        innerSL ℝ (-ρ • (y - x) - (Matrix.toEuclideanLin Q x + q)) := by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hsm :
        ρ • (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q) - y) =
          -ρ • (y - x) - (Matrix.toEuclideanLin Q x + q) := by
      rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
      module
    rw [← real_inner_smul_left, hsm]
  rw [hvec_smul] at hnc_smul
  have hchar :
      innerSL ℝ (-ρ • (y - x) - (Matrix.toEuclideanLin Q x + q)) ∈
        VariationalAnalysis.frechetSubdiff (VariationalAnalysis.charIndicator C) y :=
    VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.mpr hnc_smul
  have hfderiv := hasFDerivAt_quadProgObjective_of_isHermitian hQ q y
  have hsum :=
    (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (f := VariationalAnalysis.charIndicator C) hfderiv).mpr (by
      have hdiff :
          innerSL ℝ g - innerSL ℝ (Matrix.toEuclideanLin Q y + q) =
            innerSL ℝ (-ρ • (y - x) - (Matrix.toEuclideanLin Q x + q)) := by
        ext v
        simp only [sub_apply, innerSL_apply_apply]
        rw [← inner_sub_left]
        have hvec :
            g - (Matrix.toEuclideanLin Q y + q) =
              -ρ • (y - x) - (Matrix.toEuclideanLin Q x + q) := by
          dsimp [g]
          rw [map_sub]
          module
        rw [hvec]
      rwa [hdiff])
  have hcomm_fun :
      (fun z ↦ (quadProgObjective Q q z : EReal) + VariationalAnalysis.charIndicator C z) =
        fun z ↦ VariationalAnalysis.charIndicator C z + (quadProgObjective Q q z : EReal) := by
    ext z
    exact add_comm _ _
  rwa [hcomm_fun]

private lemma isSemialgebraicEReal_quadProgObjective_add_closedBall
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    let φ : EuclideanSpace ℝ (Fin n) → EReal :=
      fun z ↦ (quadProgObjective Q q z : EReal) +
        VariationalAnalysis.charIndicator (Metric.closedBall 0 r) z
    VariationalAnalysis.IsSemialgebraicEReal
      (φ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv) := by
  intro _
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let P : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j +
      ∑ i : Fin n, MvPolynomial.C (q i) * MvPolynomial.X i
  have hP_eval :
      ∀ x : Fin n → ℝ, MvPolynomial.eval x P = quadProgObjective Q q (e x) := by
    intro x
    simp only [P, map_add, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      quadProgObjective_apply]
    have hinner1 :
        ⟪e x, Matrix.toEuclideanLin Q (e x)⟫_ℝ =
          ∑ i : Fin n, ∑ j : Fin n, Q i j * x i * x j := by
      rw [PiLp.inner_apply]
      have hrow : ∀ i : Fin n, ⟪(e x) i, (Matrix.toEuclideanLin Q (e x)) i⟫_ℝ =
          ∑ j : Fin n, Q i j * x i * x j := by
        intro i
        simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [e]
        change (Q i j * x j) * x i = Q i j * x i * x j
        ring
      simp_rw [hrow]
    have hinner2 : ⟪q, e x⟫_ℝ = ∑ i : Fin n, q i * x i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change x i * q i = q i * x i
      ring
    rw [hinner1, hinner2]
  have hpoly_sa :
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin n → ℝ ↦ (quadProgObjective Q q (e x) : EReal)) := by
    have h := VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P
    simpa [hP_eval] using h
  let S : Set (Fin n → ℝ) := (e ⁻¹' Metric.closedBall 0 r)
  have hS_eq :
      S = {x : Fin n → ℝ | MvPolynomial.eval x
        ((∑ i : Fin n, MvPolynomial.X i ^ 2) - MvPolynomial.C (r ^ 2)) ≤ 0} ∩
        if 0 ≤ r then Set.univ else ∅ := by
    ext x
    by_cases hr0 : 0 ≤ r
    · simp only [S, hr0, ↓reduceIte, inter_univ, mem_preimage, Metric.mem_closedBall,
        dist_zero_right, Set.mem_ofPred_eq, map_sub, map_sum, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_nonpos]
      have hnorm_sq : ‖e x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [e, Real.norm_eq_abs, sq_abs]
      rw [← sq_le_sq₀ (norm_nonneg _) hr0, hnorm_sq]
    · simp only [S, hr0, ↓reduceIte, inter_empty, mem_empty_iff_false, iff_false, mem_preimage,
        Metric.mem_closedBall, dist_zero_right, not_le]
      exact lt_of_lt_of_le (lt_of_not_ge hr0) (norm_nonneg _)
  have hS_sa : TauCeti.IsSemialgebraic S := by
    rw [hS_eq]
    by_cases hr0 : 0 ≤ r
    · simp only [hr0, ↓reduceIte, inter_univ]
      exact TauCeti.isSemialgebraic_eval_nonpos _
    · simp only [hr0, ↓reduceIte, inter_empty]
      exact TauCeti.isSemialgebraic_empty
  have hind_eq :
      (fun x : Fin n → ℝ ↦ VariationalAnalysis.charIndicator (Metric.closedBall 0 r) (e x)) =
        VariationalAnalysis.charIndicator S := by
    ext x
    by_cases hx : x ∈ S
    · have hx' : e x ∈ Metric.closedBall 0 r := hx
      rw [VariationalAnalysis.charIndicator_of_mem hx, VariationalAnalysis.charIndicator_of_mem hx']
    · have hx' : e x ∉ Metric.closedBall 0 r := hx
      rw [VariationalAnalysis.charIndicator_of_notMem hx,
        VariationalAnalysis.charIndicator_of_notMem hx']
  have hind_sa :
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin n → ℝ ↦ VariationalAnalysis.charIndicator (Metric.closedBall 0 r) (e x)) := by
    rw [hind_eq]
    exact VariationalAnalysis.isSemialgebraicEReal_charIndicator hS_sa
  exact VariationalAnalysis.isSemialgebraicEReal_add hpoly_sa hind_sa

/-- **Global convergence of explicit DCA on closed Euclidean balls** (H. N. Tuan and N. D. Yen,
*Convergence of Pham Dinh–Le Thi's algorithm for the trust-region subproblem*, J. Global Optim. 55
(2013), 337–347, Theorem 3.1): for the trust-region constraint set `C = Metric.closedBall 0 r`
(`r > 0`) in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), a real symmetric matrix `Q`, and any `ρ > 0`
with `hQ.maxEigenvalue < ρ`, the entire explicit DCA sequence `explicitDCASeq Q q C ρ x0`
converges to a Karush–Kuhn–Tucker point `xBar ∈ kktPointSet Q q C` for every initial point
`x0 ∈ Metric.closedBall 0 r`. -/
theorem tuan_yen_dca_explicit_closedBall_tendsto
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_eig : hQ.maxEigenvalue < ρ)
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :
    ∃ xBar ∈ kktPointSet Q q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r),
      Tendsto (explicitDCASeq Q q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ρ x0)
        atTop (𝓝 xBar) := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r
  have hne : C.Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  have hclosed : IsClosed C := Metric.isClosed_closedBall
  have hconv : Convex ℝ C := convex_closedBall 0 r
  let z : ℕ → EuclideanSpace ℝ (Fin n) := explicitDCASeq Q q C ρ x0
  have hz_mem : ∀ k : ℕ, z k ∈ C := fun k ↦ explicitDCASeq_mem Q q hne hclosed hconv ρ hx0 k
  let φ : EuclideanSpace ℝ (Fin n) → EReal :=
    fun x ↦ (quadProgObjective Q q x : EReal) + VariationalAnalysis.charIndicator C x
  have hbot : ∀ x, φ x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot C x⟩
  have hkl : VariationalAnalysis.IsSubdiffKLFun φ :=
    VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
      (EuclideanSpace.equiv (Fin n) ℝ).symm
      (isSemialgebraicEReal_quadProgObjective_add_closedBall Q q r)
  have hbdd : Bornology.IsBounded (range z) :=
    Metric.isBounded_closedBall.subset (range_subset_iff.2 hz_mem)
  have htop : ∀ k, φ (z k) ≠ ⊤ := fun k ↦ by
    have hch : VariationalAnalysis.charIndicator C (z k) = 0 :=
      VariationalAnalysis.charIndicator_of_mem (hz_mem k)
    dsimp [φ]
    rw [hch, add_zero]
    exact EReal.coe_ne_top _
  let a : ℝ := (ρ - max hQ.maxEigenvalue 0) / 2
  have ha_pos : 0 < a := by
    have hmax : max hQ.maxEigenvalue 0 < ρ := max_lt hρ_eig hρ_pos
    dsimp [a]
    linarith
  have hH1 :
      ∃ a > (0 : ℝ), ∀ k, φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k) := by
    refine ⟨a, ha_pos, fun k ↦ ?_⟩
    have hk_eq := explicitDCASeq_succ Q q C ρ x0 k
    have hdec :=
      explicitDCAStep_sufficient_decrease_of_closedBall hQ q hne hclosed hconv hρ_pos (hz_mem k)
    have hφ1 : φ (z (k + 1)) = (quadProgObjective Q q (z (k + 1)) : EReal) := by
      dsimp [φ]
      rw [VariationalAnalysis.charIndicator_of_mem (hz_mem (k + 1)), add_zero]
    have hφ0 : φ (z k) = (quadProgObjective Q q (z k) : EReal) := by
      dsimp [φ]
      rw [VariationalAnalysis.charIndicator_of_mem (hz_mem k), add_zero]
    rw [hφ1, hφ0, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [z, hk_eq] using hdec
  let Qop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  let b : ℝ := ‖Qop‖ + ρ + 1
  have hb_pos : 0 < b := by positivity
  have hH2 :
      ∃ b > (0 : ℝ), ∀ k,
        ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖ := by
    refine ⟨b, hb_pos, fun k ↦ ?_⟩
    let g : EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanLin Q (z (k + 1) - z k) - ρ • (z (k + 1) - z k)
    have hmem_frechet :
        innerSL ℝ g ∈ VariationalAnalysis.frechetSubdiff φ (z (k + 1)) := by
      have h0 :=
        innerSL_explicitDCAStep_mem_frechetSubdiff_closedBall hQ q hne hclosed hconv hρ_pos (z k)
      change innerSL ℝ (Matrix.toEuclideanLin Q (z (k + 1) - z k) - ρ • (z (k + 1) - z k)) ∈
        VariationalAnalysis.frechetSubdiff φ (z (k + 1)) at h0
      exact h0
    refine ⟨innerSL ℝ g,
      VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff φ (z (k + 1)) hmem_frechet, ?_⟩
    have hnorm_in : ‖(innerSL ℝ g : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ ‖g‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm g v
    have hg_norm : ‖g‖ ≤ b * ‖z (k + 1) - z k‖ := by
      dsimp [g, b]
      calc ‖Matrix.toEuclideanLin Q (z (k + 1) - z k) - ρ • (z (k + 1) - z k)‖
          ≤ ‖Qop (z (k + 1) - z k)‖ + ‖ρ • (z (k + 1) - z k)‖ := norm_sub_le _ _
        _ ≤ ‖Qop‖ * ‖z (k + 1) - z k‖ + ρ * ‖z (k + 1) - z k‖ := by
            gcongr
            · exact Qop.le_opNorm _
            · rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
        _ ≤ (‖Qop‖ + ρ + 1) * ‖z (k + 1) - z k‖ := by
            nlinarith [norm_nonneg (z (k + 1) - z k)]
    exact hnorm_in.trans hg_norm
  have hH3 :
      ∀ (x : EuclideanSpace ℝ (Fin n)) (σ : ℕ → ℕ),
        StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
          φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hσ
    have hx_mem : x ∈ C := hclosed.mem_of_tendsto hσ (Eventually.of_forall fun j ↦ hz_mem (σ j))
    have hφx : φ x = (quadProgObjective Q q x : EReal) := by
      dsimp [φ]
      rw [VariationalAnalysis.charIndicator_of_mem hx_mem, add_zero]
    refine ⟨by rw [hφx]; exact EReal.coe_ne_top _, ?_⟩
    have hcont : Continuous (quadProgObjective Q q) := continuous_quadProgObjective Q q
    have hval :
        Tendsto (fun j ↦ quadProgObjective Q q (z (σ j))) atTop (𝓝 (quadProgObjective Q q x)) :=
      hcont.continuousAt.tendsto.comp hσ
    have htoReal_x : (φ x).toReal = quadProgObjective Q q x := by
      rw [hφx, EReal.toReal_coe]
    rw [htoReal_x]
    have hfun_eq :
        (fun j ↦ (φ (z (σ j))).toReal) = fun j ↦ quadProgObjective Q q (z (σ j)) := by
      funext j
      have hφj : φ (z (σ j)) = (quadProgObjective Q q (z (σ j)) : EReal) := by
        dsimp [φ]
        rw [VariationalAnalysis.charIndicator_of_mem (hz_mem (σ j)), add_zero]
      rw [hφj, EReal.toReal_coe]
    simpa [hfun_eq] using hval
  obtain ⟨_, _, _, xBar, hxBar_lim, -⟩ :=
    summable_norm_sub_and_tendsto_of_kl_descent hbot hkl hbdd htop hH1 hH2 hH3
  have hxBar_mem : xBar ∈ C := hclosed.mem_of_tendsto hxBar_lim (Eventually.of_forall hz_mem)
  have hdiff_zero : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) := by
    have hs := hxBar_lim.comp (tendsto_add_atTop_nat 1)
    simpa [sub_self] using hs.sub hxBar_lim
  have hxBar_kkt : xBar ∈ kktPointSet Q q C := by
    refine ⟨hxBar_mem, fun y hy ↦ ?_⟩
    have hineq : ∀ k : ℕ,
        0 ≤ ⟪Matrix.toEuclideanLin Q (z k) + q + ρ • (z (k + 1) - z k), y - z (k + 1)⟫_ℝ := by
      intro k
      have hproj :=
        inner_sub_metricProj_le_zero hne hclosed hconv
          (z k - ρ⁻¹ • (Matrix.toEuclideanLin Q (z k) + q)) hy
      have hz_succ :
          metricProj C (z k - ρ⁻¹ • (Matrix.toEuclideanLin Q (z k) + q)) = z (k + 1) := by
        simp [z, explicitDCASeq_succ, explicitDCAStep_def]
      rw [hz_succ] at hproj
      have hsplit :
          ⟪z k - ρ⁻¹ • (Matrix.toEuclideanLin Q (z k) + q) - z (k + 1), y - z (k + 1)⟫_ℝ =
            -(ρ⁻¹ * ⟪Matrix.toEuclideanLin Q (z k) + q + ρ • (z (k + 1) - z k),
              y - z (k + 1)⟫_ℝ) := by
        have hvec :
            z k - ρ⁻¹ • (Matrix.toEuclideanLin Q (z k) + q) - z (k + 1) =
              -(ρ⁻¹ • (Matrix.toEuclideanLin Q (z k) + q + ρ • (z (k + 1) - z k))) := by
          rw [smul_add, smul_add, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
          module
        rw [hvec, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial]
      rw [hsplit, neg_nonpos] at hproj
      exact nonneg_of_mul_nonneg_right hproj (inv_pos.mpr hρ_pos)
    have hgrad_lim :
        Tendsto (fun k ↦ Matrix.toEuclideanLin Q (z k) + q + ρ • (z (k + 1) - z k))
          atTop (𝓝 (Matrix.toEuclideanLin Q xBar + q)) := by
      have hQ_lim :
          Tendsto (fun k ↦ Qop (z k) + q + ρ • (z (k + 1) - z k))
            atTop (𝓝 (Qop xBar + q + ρ • (0 : EuclideanSpace ℝ (Fin n)))) :=
        ((Qop.continuous.tendsto xBar).comp hxBar_lim).add tendsto_const_nhds |>.add
          (tendsto_const_nhds.smul hdiff_zero)
      simpa [Qop] using hQ_lim
    have hy_lim :
        Tendsto (fun k ↦ y - z (k + 1)) atTop (𝓝 (y - xBar)) :=
      tendsto_const_nhds.sub (hxBar_lim.comp (tendsto_add_atTop_nat 1))
    have hinner_lim :
        Tendsto
          (fun k ↦
            ⟪Matrix.toEuclideanLin Q (z k) + q + ρ • (z (k + 1) - z k), y - z (k + 1)⟫_ℝ)
          atTop (𝓝 ⟪Matrix.toEuclideanLin Q xBar + q, y - xBar⟫_ℝ) :=
      hgrad_lim.inner hy_lim
    exact ge_of_tendsto hinner_lim (Eventually.of_forall hineq)
  exact ⟨xBar, hxBar_kkt, hxBar_lim⟩

end ClosedBallDescent

end PaperLib.Optimization
