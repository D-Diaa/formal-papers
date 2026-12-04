/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.FirstOrder.AdaptiveRestart

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Polyhedral Quadratic Growth for Convex Quadratic Programs

Hoffman-based sublevel and box-global quadratic growth for general positive-semidefinite convex
quadratic programs on Euclidean spaces following Luo and Tseng, together with the induced `ℓ_∞`
row-sum spectral bound and a rank-deficient adaptive-restart witness, proved under standard Lean
axioms.

## Literature

* Zhi-Quan Luo and Paul Tseng, "On the linear convergence of descent methods for convex
  essentially smooth minimization", *SIAM Journal on Control and Optimization* 30(2):408–425
  (1992).

## Main declarations

* `Optimization.matInfOpNorm`, `Optimization.norm_toLp_mulVec_le_sqrt_card_mul_matInfOpNorm`,
  `Optimization.norm_toEuclideanLin_le_sqrt_card_mul_matInfOpNorm`.
* `Optimization.convexQuadObj`, `Optimization.continuous_convexQuadObj`,
  `Optimization.convexOn_convexQuadObj`, `Optimization.hasLipschitzGrad_convexQuadObj`,
  `Optimization.hasLipschitzGrad_convexQuadObj_matInfOpNorm`.
* `Optimization.hasSublevelQuadraticGrowthOn_convexQuadObj_polyhedron`,
  `Optimization.exists_hasQuadraticGrowthOn_convexQuadObj_box`.
* `Optimization.exists_rankDeficient_convexQuadObj_adaRes_witness`.
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn leastSquaresObj leastSquaresObj_apply
  convexOn_leastSquaresObj hasLipschitzGrad_leastSquaresObj)
open Real TauCeti

section PolyhedralQP

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Induced `ℓ_∞` (maximum absolute row-sum) matrix norm on `Matrix m n ℝ`. -/
def matInfOpNorm (M : Matrix m n ℝ) : ℝ := Finset.univ.fold Max.max 0 fun i ↦ ∑ j, |M i j|

/-- Defining formula for `Optimization.matInfOpNorm`. -/
theorem matInfOpNorm_def (M : Matrix m n ℝ) :
    matInfOpNorm M = Finset.univ.fold Max.max 0 fun i ↦ ∑ j, |M i j| := by rfl

private lemma fold_max_zero_bounds {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold Max.max 0 f ∧ ∀ i ∈ s, f i ≤ s.fold Max.max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    exact ⟨le_max_of_le_right ih.1, fun i hi ↦ (Finset.mem_insert.1 hi).elim
      (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ le_max_of_le_right (ih.2 i h))⟩

/-- Nonnegativity `0 ≤ matInfOpNorm M`. -/
theorem matInfOpNorm_nonneg (M : Matrix m n ℝ) : 0 ≤ matInfOpNorm M :=
  (fold_max_zero_bounds Finset.univ _).1

/-- Euclidean `ℓ_2` matrix-vector norm bound `‖M u‖₂ ≤ √(card m) * matInfOpNorm M * ‖u‖₂`. -/
theorem norm_toLp_mulVec_le_sqrt_card_mul_matInfOpNorm (M : Matrix m n ℝ)
    (u : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖ ≤ √(Fintype.card m) * matInfOpNorm M * ‖u‖ := by
  have hcoord : ∀ j : n, |u.ofLp j| ≤ ‖u‖ := fun j ↦ (abs_le_of_sq_le_sq' (by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]; simp_rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (u.ofLp k)) (Finset.mem_univ j))
    (norm_nonneg u)).2
  have hrow : ∀ i : m, |(M *ᵥ u.ofLp) i| ≤ matInfOpNorm M * ‖u‖ := fun i ↦
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm)).trans (mul_le_mul_of_nonneg_right
      ((fold_max_zero_bounds Finset.univ (fun k ↦ ∑ j, |M k j|)).2 i (Finset.mem_univ i))
      (norm_nonneg _))
  have := matInfOpNorm_nonneg M
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2; rw [EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_sum (g := fun _ ↦ (matInfOpNorm M * ‖u‖) ^ 2) fun i _ ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2).trans_eq
    (by simp [mul_assoc (√_), mul_pow, sq_sqrt (Nat.cast_nonneg _)])

/-- Spectral operator norm bound `‖M.toEuclideanLin‖ ≤ √(card m) * matInfOpNorm M`. -/
theorem norm_toEuclideanLin_le_sqrt_card_mul_matInfOpNorm [DecidableEq n] (M : Matrix m n ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ √(Fintype.card m) * matInfOpNorm M :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sqrt_nonneg _) (matInfOpNorm_nonneg M))
    (norm_toLp_mulVec_le_sqrt_card_mul_matInfOpNorm M)

/-- Convex quadratic objective `(1 / 2) * ⟪u, Q u⟫ + ⟪q, u⟫ + p` on `EuclideanSpace ℝ n`. -/
def convexQuadObj (Q : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (p : ℝ) (u : EuclideanSpace ℝ n) :
    ℝ := (1 / 2 : ℝ) * ⟪u, WithLp.toLp 2 (Q *ᵥ u.ofLp)⟫ + ⟪q, u⟫ + p

/-- Defining formula for `Optimization.convexQuadObj`. -/
theorem convexQuadObj_def (Q : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (p : ℝ) :
    convexQuadObj Q q p = fun u ↦ (1 / 2 : ℝ) * ⟪u, WithLp.toLp 2 (Q *ᵥ u.ofLp)⟫ + ⟪q, u⟫ + p := by
  rfl

@[simp, grind =]
theorem convexQuadObj_apply (Q : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (p : ℝ)
    (u : EuclideanSpace ℝ n) :
    convexQuadObj Q q p u = (1 / 2 : ℝ) * ⟪u, WithLp.toLp 2 (Q *ᵥ u.ofLp)⟫ + ⟪q, u⟫ + p := by rfl

private lemma sqrt_adjoint_apply [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (u : EuclideanSpace ℝ n) :
    (CFC.sqrt Q).toEuclideanLin.toContinuousLinearMap.adjoint
      ((CFC.sqrt Q).toEuclideanLin.toContinuousLinearMap u) = WithLp.toLp 2 (Q *ᵥ u.ofLp) := by
  set B := CFC.sqrt Q
  have hBB : Bᵀ * B = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  change B.toEuclideanLin.toContinuousLinearMap.adjoint
    (B.toEuclideanLin.toContinuousLinearMap u) = Q.toEuclideanLin u
  rw [(LinearMap.adjoint_toContinuousLinearMap B.toEuclideanLin).symm,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← hBB, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]; rfl

private lemma convexQuadObj_eq_leastSquares_sqrt [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (q : EuclideanSpace ℝ n) (p : ℝ) (u : EuclideanSpace ℝ n) :
    convexQuadObj Q q p u = leastSquaresObj (CFC.sqrt Q).toEuclideanLin.toContinuousLinearMap
      (0 : EuclideanSpace ℝ n) u + ⟪q, u⟫ + p := by
  simp [convexQuadObj_apply, leastSquaresObj_apply, ← sqrt_adjoint_apply hQ u,
    ContinuousLinearMap.adjoint_inner_right]

/-- Continuity of `convexQuadObj Q q p` on `EuclideanSpace ℝ n`. -/
theorem continuous_convexQuadObj (Q : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (p : ℝ) :
    Continuous (convexQuadObj Q q p) := by
  classical
  rw [show convexQuadObj Q q p = fun u ↦ (1 / 2 : ℝ) * ⟪u, Q.toEuclideanLin.toContinuousLinearMap u⟫
    + innerSL ℝ q u + p by ext u; rfl]
  fun_prop

/-- Global convexity of `convexQuadObj Q q p` for positive-semidefinite `Q`. -/
theorem convexOn_convexQuadObj {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (q : EuclideanSpace ℝ n)
    (p : ℝ) : ConvexOn ℝ univ (convexQuadObj Q q p) := by
  classical
  rw [show convexQuadObj Q q p = (leastSquaresObj (CFC.sqrt Q).toEuclideanLin.toContinuousLinearMap
      (0 : EuclideanSpace ℝ n) + fun u ↦ ⟪q, u⟫) + fun _ ↦ p from
    funext (convexQuadObj_eq_leastSquares_sqrt hQ q p)]
  exact ((convexOn_leastSquaresObj _ _).add
    ((innerSL ℝ q).toLinearMap.convexOn convex_univ)).add (convexOn_const p convex_univ)

/-- `L`-Lipschitz gradient `u ↦ Q u + q` of `convexQuadObj Q q p` for `L ≥ ‖Q.toEuclideanLin‖`. -/
theorem hasLipschitzGrad_convexQuadObj [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (q : EuclideanSpace ℝ n) (p : ℝ) {L : ℝ} (hL : ‖Q.toEuclideanLin.toContinuousLinearMap‖ ≤ L) :
    HasLipschitzGrad L (convexQuadObj Q q p) (fun u ↦ WithLp.toLp 2 (Q *ᵥ u.ofLp) + q) := by
  set BLin := (CFC.sqrt Q).toEuclideanLin.toContinuousLinearMap
  refine ⟨(norm_nonneg _).trans hL, fun u ↦ ?_, fun u w ↦ ?_⟩
  · rw [show convexQuadObj Q q p = fun z ↦ leastSquaresObj BLin (0 : EuclideanSpace ℝ n) z +
        innerSL ℝ q z + p from funext (convexQuadObj_eq_leastSquares_sqrt hQ q p)]
    have hd1 := (hasLipschitzGrad_leastSquaresObj BLin (0 : EuclideanSpace ℝ n)).hasFDerivAt u
    rw [sub_zero, sqrt_adjoint_apply hQ u] at hd1
    have hd2 := (hd1.add (innerSL ℝ q).hasFDerivAt).add_const p
    rwa [← map_add (innerSL ℝ)] at hd2
  · rw [add_sub_add_right_eq_sub]
    exact (by rw [← map_sub]; exact Q.toEuclideanLin.toContinuousLinearMap.le_opNorm (u - w) :
      ‖Q.toEuclideanLin.toContinuousLinearMap u - Q.toEuclideanLin.toContinuousLinearMap w‖ ≤
        ‖Q.toEuclideanLin.toContinuousLinearMap‖ * ‖u - w‖).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Smoothness of `convexQuadObj Q q p` with row-sum bound `L ≥ √(card n) * matInfOpNorm Q`. -/
theorem hasLipschitzGrad_convexQuadObj_matInfOpNorm {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (q : EuclideanSpace ℝ n) (p : ℝ) {L : ℝ} (hL : √(Fintype.card n) * matInfOpNorm Q ≤ L) :
    HasLipschitzGrad L (convexQuadObj Q q p) (fun u ↦ WithLp.toLp 2 (Q *ᵥ u.ofLp) + q) := by
  classical
  exact hasLipschitzGrad_convexQuadObj hQ q p
    ((norm_toEuclideanLin_le_sqrt_card_mul_matInfOpNorm Q).trans hL)

/-- Luo–Tseng sublevel quadratic growth for polyhedral convex quadratic programs. -/
theorem hasSublevelQuadraticGrowthOn_convexQuadObj_polyhedron {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (q : EuclideanSpace ℝ n) (p : ℝ) {P : Set (EuclideanSpace ℝ n)}
    (hP : IsConvexPolyhedron P)
    (hmin : ∃ uStar ∈ P, ∀ w ∈ P, convexQuadObj Q q p uStar ≤ convexQuadObj Q q p w)
    (v : ℝ) : ∃ μ > 0, HasSublevelQuadraticGrowthOn (convexQuadObj Q q p) P v μ := by
  classical
  obtain ⟨uStar, huStarP, huStar_min⟩ := hmin
  let BLin := (CFC.sqrt Q).toEuclideanLin.toContinuousLinearMap
  set gStar : EuclideanSpace ℝ n := WithLp.toLp 2 (Q *ᵥ uStar.ofLp) + q
  have htaylor : ∀ u : EuclideanSpace ℝ n, convexQuadObj Q q p u - convexQuadObj Q q p uStar =
      ⟪gStar, u - uStar⟫ + (1 / 2 : ℝ) * ‖BLin (u - uStar)‖ ^ 2 := fun u ↦ by
    rw [convexQuadObj_eq_leastSquares_sqrt hQ q p u,
      convexQuadObj_eq_leastSquares_sqrt hQ q p uStar]
    simp only [leastSquaresObj_apply, sub_zero, gStar, ← sqrt_adjoint_apply hQ uStar]
    change (1 / 2 : ℝ) * ‖BLin u‖ ^ 2 + ⟪q, u⟫ + p -
        ((1 / 2 : ℝ) * ‖BLin uStar‖ ^ 2 + ⟪q, uStar⟫ + p) =
      ⟪BLin.adjoint (BLin uStar) + q, u - uStar⟫ + (1 / 2 : ℝ) * ‖BLin (u - uStar)‖ ^ 2
    rw [show BLin u = BLin uStar + BLin (u - uStar) by rw [map_sub]; abel, norm_add_sq_real,
      ← ContinuousLinearMap.adjoint_inner_left, inner_add_left, inner_sub_right, inner_sub_right]
    ring
  have hvi : ∀ u ∈ P, 0 ≤ ⟪gStar, u - uStar⟫ := fun u huP ↦ by
    by_contra hlt; push Not at hlt; let d := u - uStar
    have hden : 0 < 1 + ‖BLin d‖ ^ 2 := by positivity
    let t := min 1 (-⟪gStar, d⟫ / (1 + ‖BLin d‖ ^ 2))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.2 hlt) hden)
    have h0 := sub_nonneg.2 (huStar_min _
      (hP.convex huStarP huP (sub_nonneg.2 (min_le_left _ _)) ht.le (sub_add_cancel 1 t)))
    rw [htaylor _, show (1 - t) • uStar + t • u - uStar = t • d by
      dsimp only [d]; rw [sub_smul, one_smul, smul_sub]; abel, real_inner_smul_right, map_smul,
      norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h0
    have : 0 ≤ 2 * ⟪gStar, d⟫ + t * ‖BLin d‖ ^ 2 := nonneg_of_mul_nonneg_left (by nlinarith) ht
    nlinarith [(le_div_iff₀ hden).1 (min_le_right 1 (-⟪gStar, d⟫ / (1 + ‖BLin d‖ ^ 2)))]
  let equiv := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ n) ℝ
  have _ : FiniteDimensional ℝ (WithLp 2 (EuclideanSpace ℝ n × ℝ)) :=
    equiv.symm.toLinearEquiv.finiteDimensional
  let ATilde : EuclideanSpace ℝ n →L[ℝ] WithLp 2 (EuclideanSpace ℝ n × ℝ) :=
    equiv.symm.toContinuousLinearMap.comp (BLin.prod (innerSL ℝ gStar))
  have hfib_ne : ({u ∈ P | ATilde u = ATilde uStar}).Nonempty := ⟨uStar, huStarP, rfl⟩
  obtain ⟨θ, hθ_pos, hθ⟩ := exists_hoffman_bound_inter_affine hP ATilde (ATilde uStar) hfib_ne
  set M := max 2 (v - convexQuadObj Q q p uStar)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨2 / (θ ^ 2 * M), by positivity, hasSublevelQuadraticGrowthOn_iff.2
    ⟨by positivity, hP.convex, hP.isClosed, ⟨uStar, huStarP, huStar_min⟩, fun z hzP hfz ↦ ?_⟩⟩
  have hS := isConvexPolyhedron_inter_affine hP ATilde (ATilde uStar)
  let uBar := GameTheory.hilbertProjection {u ∈ P | ATilde u = ATilde uStar} hfib_ne
    hS.isClosed.isComplete hS.convex z
  have huBar_mem : uBar ∈ {u ∈ P | ATilde u = ATilde uStar} :=
    GameTheory.hilbertProjection_mem _ hfib_ne hS.isClosed.isComplete hS.convex z
  have huBar_eq : convexQuadObj Q q p uBar = convexQuadObj Q q p uStar := by
    have hp := congrArg equiv huBar_mem.2
    simp only [ATilde, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply,
      innerSL_apply_apply, Prod.mk.injEq] at hp
    linarith [htaylor uBar, show ‖BLin (uBar - uStar)‖ ^ 2 = 0 by
      rw [map_sub, hp.1, sub_self, norm_zero, sq, mul_zero],
      show ⟪gStar, uBar - uStar⟫ = 0 by rw [inner_sub_right, hp.2, sub_self]]
  refine ⟨uBar, huBar_mem.1, fun w hwP ↦ by rw [huBar_eq]; exact huStar_min w hwP, ?_⟩
  have hdist := pow_le_pow_left₀ (norm_nonneg _) (hθ z hzP) 2
  rw [mul_pow, show ‖ATilde z - ATilde uStar‖ ^ 2 =
      ‖BLin (z - uStar)‖ ^ 2 + ⟪gStar, z - uStar⟫ ^ 2 by
    rw [← map_sub, WithLp.prod_norm_sq_eq_of_L2]
    simp [ATilde, equiv, Real.norm_eq_abs, sq_abs]] at hdist
  have hsum_M : ‖BLin (z - uStar)‖ ^ 2 + ⟪gStar, z - uStar⟫ ^ 2 ≤
      M * (convexQuadObj Q q p z - convexQuadObj Q q p uStar) := by
    have hsq : ⟪gStar, z - uStar⟫ ^ 2 ≤ M * ⟪gStar, z - uStar⟫ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        ((by linarith [htaylor z, sq_nonneg ‖BLin (z - uStar)‖] :
          ⟪gStar, z - uStar⟫ ≤ convexQuadObj Q q p z - convexQuadObj Q q p uStar).trans
          ((sub_le_sub_right hfz _).trans (le_max_right _ _))) (hvi z hzP)
    nlinarith [htaylor z, le_max_left 2 (v - convexQuadObj Q q p uStar),
      sq_nonneg ‖BLin (z - uStar)‖]
  rw [show 2 / (θ ^ 2 * M) / 2 * ‖z - uBar‖ ^ 2 = ‖z - uBar‖ ^ 2 / (θ ^ 2 * M) by ring,
    div_le_iff₀ (by positivity), huBar_eq, mul_comm _ (θ ^ 2 * M), mul_assoc]
  exact hdist.trans (mul_le_mul_of_nonneg_left hsum_M (sq_nonneg θ))

/-- Global quadratic growth for any positive-semidefinite quadratic objective on any nonempty
Euclidean box `{u | ∀ i, l i ≤ u i ∧ u i ≤ h i}` (`∀ i, l i ≤ h i`) (Luo and Tseng). -/
theorem exists_hasQuadraticGrowthOn_convexQuadObj_box {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (q : EuclideanSpace ℝ n) (p : ℝ) (l h : n → ℝ) (hne : ∀ i, l i ≤ h i) :
    ∃ μ > 0, HasQuadraticGrowthOn (convexQuadObj Q q p)
      {u : EuclideanSpace ℝ n | ∀ i, l i ≤ u i ∧ u i ≤ h i} μ := by
  set B : Set (EuclideanSpace ℝ n) := {u | ∀ i, l i ≤ u i ∧ u i ≤ h i}
  have hB_poly : IsConvexPolyhedron B := by
    let c : n → (EuclideanSpace ℝ n →ᴬ[ℝ] ℝ) :=
      fun i ↦ (EuclideanSpace.proj i).toContinuousAffineMap
    convert isConvexPolyhedron_setOf_forall (Sum.elim
      (fun i ↦ ContinuousAffineMap.const ℝ _ (l i) - c i)
      (fun i ↦ c i - ContinuousAffineMap.const ℝ _ (h i))) using 1
    ext u; simp [B, c, Sum.forall, forall_and]
  have hB_ne : B.Nonempty := ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, hne i⟩⟩
  have hB_compact : IsCompact B := by
    rw [show B = (EuclideanSpace.equiv n ℝ).symm '' Set.univ.pi (fun i ↦ Icc (l i) (h i)) by
      ext u; simp only [B, mem_ofPred_eq, mem_image, mem_univ_pi, mem_Icc]
      exact ⟨fun hu ↦ ⟨u.ofLp, hu, rfl⟩, fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hw⟩]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv n ℝ).symm.continuous
  have hcont := (continuous_convexQuadObj Q q p).continuousOn (s := B)
  obtain ⟨uStar, huStarB, hmin⟩ := hB_compact.exists_isMinOn hB_ne hcont
  obtain ⟨uMax, -, hmax⟩ := hB_compact.exists_isMaxOn hB_ne hcont
  obtain ⟨μ, hμ, hsub⟩ := hasSublevelQuadraticGrowthOn_convexQuadObj_polyhedron hQ q p hB_poly
    ⟨uStar, huStarB, fun w hw ↦ hmin hw⟩ (convexQuadObj Q q p uMax)
  exact ⟨μ, hμ, hsub.pos, ⟨uStar, huStarB⟩, hsub.convex, hsub.isClosed,
    fun u hu ↦ hsub.exists_isMinOn_of_le hu (hmax hu)⟩

end PolyhedralQP

section Witnesses

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` solved by `adaRes`. -/
theorem exists_rankDeficient_convexQuadObj_adaRes_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (q y0 : EuclideanSpace ℝ (Fin 2)),
      Q.PosSemidef ∧ Q 1 1 = 0 ∧
        HasQuadraticGrowthOn (convexQuadObj Q q 0)
          {u : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ u i ∧ u i ≤ 1} 1 ∧
        ∀ ε > 0,
          let B := {u : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ u i ∧ u i ≤ 1}
          let g := fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (Q *ᵥ u.ofLp) + q
          (adaRes (convexQuadObj Q q 0) g B 1 1 ε y0).sol ∈ B ∧
            convexQuadObj Q q 0 (adaRes (convexQuadObj Q q 0) g B 1 1 ε y0).sol ≤ ε := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let y0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 1}
  have hQ : Q.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hf_eval : ∀ u : EuclideanSpace ℝ (Fin 2),
      convexQuadObj Q q 0 u = (1 / 2 : ℝ) * (u.ofLp 0) ^ 2 + u.ofLp 1 := fun u ↦ by
    simp [convexQuadObj_apply, Q, q, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal,
      PiLp.single_apply]; ring
  have hB_poly : IsConvexPolyhedron B := isConvexPolyhedron_box 0 1
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hmin0 : ∀ w ∈ B, convexQuadObj Q q 0 0 ≤ convexQuadObj Q q 0 w := fun w hw ↦ by
    rw [hf_eval, hf_eval]; simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (w.ofLp 0), (hw 1).1]
  have hQG : HasQuadraticGrowthOn (convexQuadObj Q q 0) B 1 := by
    refine ⟨zero_lt_one, ⟨0, h0B⟩, hB_poly.convex, hB_poly.isClosed,
      fun u hu ↦ ⟨0, h0B, hmin0, ?_⟩⟩
    rw [hf_eval, hf_eval, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.zero_apply, Real.norm_eq_abs, sq_abs]; nlinarith [(hu 1).1, (hu 1).2]
  have hQ_norm : ‖Q.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ (abs_le_of_sq_le_sq' (by
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change ‖(Q *ᵥ u.ofLp) 0‖ ^ 2 + ‖(Q *ᵥ u.ofLp) 1‖ ^ 2 ≤ _
      simp only [Q, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        zero_mul, norm_zero]; nlinarith [sq_nonneg ‖u.ofLp 1‖]) (by positivity)).2
  have hsubQG : HasSublevelQuadraticGrowthOn (convexQuadObj Q q 0) B
      (convexQuadObj Q q 0 (metricProj B y0)) (1 * 1) := by
    rw [one_mul]
    exact Optimization.HasQuadraticGrowthOn.hasSublevelQuadraticGrowthOn hQG ⟨0, h0B, hmin0⟩ _
  refine ⟨Q, q, y0, hQ, by simp [Q], hQG, fun ε hε ↦ ⟨adaRes_mem ⟨0, h0B⟩ hB_poly.isClosed
    hB_poly.convex _ _ 1 1 ε y0, ?_⟩⟩
  linarith [adaRes_sub_le (convexOn_convexQuadObj hQ q 0) zero_lt_one
    (hasLipschitzGrad_convexQuadObj hQ q 0 hQ_norm) hsubQG zero_lt_one le_rfl le_rfl hε h0B hmin0,
    show convexQuadObj Q q 0 0 = 0 by simp]

end Witnesses

end Optimization

end
