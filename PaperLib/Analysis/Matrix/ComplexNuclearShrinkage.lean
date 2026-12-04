/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Analysis.Matrix.RectangularSVD
public import Mathlib.Analysis.Convex.Function

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Complex / RCLike Matrix Singular Value Thresholding and Nuclear Proximal Theory

Extends `Matrix.matrixNuclearNorm` and `Matrix.matrixFrobNorm` over `[RCLike 𝕜]` (under standard
Lean axioms) and develops basis-free singular value thresholding `Matrix.rclikeSVT`, proximal
optimality, subdifferential duality, firm non-expansiveness, and `map star` equivariance.
-/

public section

noncomputable section

open Filter Set Topology

namespace Matrix

section Helpers

private lemma real_smul_eq_coe_smul {𝕜 m n : Type*} [RCLike 𝕜] (a : ℝ) (A : Matrix m n 𝕜) :
    a • A = (a : 𝕜) • A := by ext i j; simp [Algebra.smul_def]

private lemma cfc_zero_rclike {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : f 0 = 0) : cfc f (0 : Matrix n n 𝕜) = 0 := by
  have h0 : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  rw [h0.cfc_eq, IsHermitian.cfc, show diagonal (RCLike.ofReal ∘ f ∘ h0.eigenvalues) =
    (0 : Matrix n n 𝕜) from by
      ext i j; have : Nontrivial (Matrix n n 𝕜) :=
        ⟨0, 1, fun h ↦ by simpa using congrFun (congrFun h i) i⟩
      simp [diagonal, hf, show h0.eigenvalues i = 0 by
        simpa [spectrum.zero_eq] using h0.eigenvalues_mem_spectrum_real i], map_zero]

private lemma isHermitian_diagonal_rclike {r 𝕜 : Type*} [RCLike 𝕜] [DecidableEq r] (d : r → ℝ) :
    (diagonal fun k ↦ (d k : 𝕜)).IsHermitian :=
  isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint, RCLike.star_def]

private lemma diagonal_ofReal_conjTranspose {r 𝕜 : Type*} [RCLike 𝕜] [DecidableEq r] (d : r → ℝ) :
    (diagonal fun k ↦ (d k : 𝕜))ᴴ = diagonal fun k ↦ (d k : 𝕜) :=
  (isHermitian_diagonal_rclike d).eq

private lemma cfc_diagonal_rclike {r 𝕜 : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (d : r → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun k ↦ (d k : 𝕜)) = diagonal (fun k ↦ (f (d k) : 𝕜)) := by
  let b := EuclideanSpace.basisFun r 𝕜
  refine toEuclideanLin.injective (b.toBasis.ext fun k ↦ ?_)
  have hd (g : r → ℝ) : toEuclideanLin (diagonal fun i ↦ (g i : 𝕜)) (b k) = (g k : 𝕜) • b k := by
    ext j; simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      b, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
      mul_zero]; by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_rclike d).toEuclideanLin_cfc_apply_of_apply_eq_smul f (hd d), hd]

private lemma cfc_conj_isometry_rclike {n r 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {V : Matrix n r 𝕜} {D : Matrix r r 𝕜}
    (hV : Vᴴ * V = 1) (hD : D.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (V * D * Vᴴ) = V * cfc f D * Vᴴ := by
  have hM := isHermitian_mul_mul_conjTranspose V hD
  have hVi : (V * D * Vᴴ) * V = V * D := by
    rw [Matrix.mul_assoc V D, Matrix.mul_assoc V (D * Vᴴ), Matrix.mul_assoc D, hV, Matrix.mul_one]
  have h2 : cfc f (V * D * Vᴴ) * (1 - V * Vᴴ) = 0 := by
    rw [hM.cfc_mul_eq_mul_cfc isHermitian_zero (by
      rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ V Vᴴ, hVi,
        sub_self]) f, cfc_zero_rclike hf0, Matrix.mul_zero]
  rw [← Matrix.mul_one (cfc f (V * D * Vᴴ)), ← add_sub_cancel (V * Vᴴ) 1, Matrix.mul_add, h2,
    add_zero, ← Matrix.mul_assoc, hM.cfc_mul_eq_mul_cfc hD hVi f]

private lemma gram_eq_of_svd_rclike {m n r 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype r]
    [DecidableEq r] {Y : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hU : Uᴴ * U = 1) (hY : Y = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    Yᴴ * Y = V * diagonal (fun k ↦ ((σ k ^ 2 : ℝ) : 𝕜)) * Vᴴ := by
  rw [hY, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_ofReal_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]

private lemma toEuclideanLin_mul_apply_rclike {p q r 𝕜 : Type*} [RCLike 𝕜] [Fintype q]
    [DecidableEq q] [Fintype r] [DecidableEq r] (A : Matrix p q 𝕜) (B : Matrix q r 𝕜)
    (x : EuclideanSpace 𝕜 r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply]

private lemma norm_toEuclideanLin_of_conjTranspose_mul_self {p q 𝕜 : Type*} [RCLike 𝕜] [Fintype p]
    [Fintype q] [DecidableEq q] {U : Matrix p q 𝕜} (hU : Uᴴ * U = 1) (x : EuclideanSpace 𝕜 q) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have h := congrArg RCLike.re (U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix p p 𝕜) x)
  rw [Matrix.mul_one, hU, show (1 : Matrix p p 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2,
    show (1 : Matrix q q 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2, LinearMap.id_apply,
    LinearMap.id_apply, ← @norm_sq_eq_re_inner 𝕜, ← @norm_sq_eq_re_inner 𝕜] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma norm_col_eq_one_rclike {p r 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq r]
    {Q : Matrix p r 𝕜} (hQ : Qᴴ * Q = 1) (k : r) : ‖WithLp.toLp 2 (fun i : p ↦ Q i k)‖ = 1 := by
  have hkk := congrArg RCLike.re (congrFun (congrFun hQ k) k)
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq, map_sum, RCLike.star_def,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.one_re] at hkk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [EuclideanSpace.norm_sq_eq, one_pow])

private lemma mul_diagonal_mul_conjTranspose_apply {m n r 𝕜 : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] (A : Matrix m r 𝕜) (d : r → ℝ) (B : Matrix n r 𝕜) (i : m) (j : n) :
    (A * diagonal (fun k ↦ (d k : 𝕜)) * Bᴴ) i j =
      ∑ k : r, A i k * (d k : 𝕜) * star (B j k) := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_diagonal, conjTranspose_apply]

private lemma submatrix_orth_rclike {m a r s 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype a]
    [DecidableEq r] [DecidableEq s] (e : m ≃ a) {f : r → s} (hf : Function.Injective f)
    {Q : Matrix a s 𝕜} (hQ : Qᴴ * Q = 1) : (Q.submatrix e f)ᴴ * Q.submatrix e f = 1 := by
  ext x y; have hxy := congrFun (congrFun hQ (f x)) (f y)
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply] at hxy ⊢
  rw [Fintype.sum_equiv e _ (fun b ↦ star (Q b (f x)) * Q b (f y)) (fun _ ↦ rfl)]
  simpa only [hf.eq_iff] using hxy

private lemma unitarySVD_isometric_sub {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ}
    {D : UnitarySVD 𝕜 p q} {Y : Matrix (Fin p) (Fin q) 𝕜} (h : D.IsUnitarySVD Y) :
    let U₀ : Matrix (Fin p) (Fin (min p q)) 𝕜 := D.U.submatrix id (Fin.castLE (min_le_left p q))
    let V₀ : Matrix (Fin q) (Fin (min p q)) 𝕜 := D.V.submatrix id (Fin.castLE (min_le_right p q))
    U₀ᴴ * U₀ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ Y = U₀ * diagonal (fun i ↦ (D.σ i : 𝕜)) * V₀ᴴ := by
  refine ⟨submatrix_orth_rclike (Equiv.refl _) (Fin.castLE_injective _) h.conjTranspose_mul_left,
    submatrix_orth_rclike (Equiv.refl _) (Fin.castLE_injective _) h.conjTranspose_mul_right, ?_⟩
  ext i j; rw [h.eq_eval, UnitarySVD.eval_apply, mul_diagonal_mul_conjTranspose_apply]; rfl

private lemma exists_isometric_svd_rclike {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (Y : Matrix m n 𝕜) :
    ∃ (U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) 𝕜)
      (V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) 𝕜)
      (σ : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧
        Y = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ := by
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  let Y' := Y.submatrix em.symm en.symm; let D := canonicalUnitarySVD Y'
  have hD := isUnitarySVD_canonicalUnitarySVD Y'
  refine ⟨D.U.submatrix em (Fin.castLE (min_le_left _ _)),
    D.V.submatrix en (Fin.castLE (min_le_right _ _)), D.σ,
    submatrix_orth_rclike em (Fin.castLE_injective _) hD.conjTranspose_mul_left,
    submatrix_orth_rclike en (Fin.castLE_injective _) hD.conjTranspose_mul_right, hD.nonneg, ?_⟩
  ext i j; rw [show Y i j = Y' (em i) (en j) by simp [Y'], hD.eq_eval, UnitarySVD.eval_apply,
    mul_diagonal_mul_conjTranspose_apply]; rfl

private lemma map_star_conjTranspose_mul_self {p r 𝕜 : Type*} [RCLike 𝕜] [Fintype p]
    [DecidableEq r] {Q : Matrix p r 𝕜} (hQ : Qᴴ * Q = 1) : (Q.map star)ᴴ * (Q.map star) = 1 := by
  ext i j; simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, star_sum, mul_comm]
    using congrArg star (congrFun (congrFun hQ i) j)

private lemma map_star_svd_mul {m n r 𝕜 : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (U : Matrix m r 𝕜) (V : Matrix n r 𝕜) (d : r → ℝ) :
    (U * diagonal (fun i ↦ (d i : 𝕜)) * Vᴴ).map star =
      (U.map star) * diagonal (fun i ↦ (d i : 𝕜)) * (V.map star)ᴴ := by
  ext i j; rw [Matrix.map_apply, mul_diagonal_mul_conjTranspose_apply,
    mul_diagonal_mul_conjTranspose_apply]; simp [star_sum, RCLike.star_def, mul_comm, mul_left_comm]

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_le_one_of_apply_rclike {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜}
    (h : ∀ x : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin x‖ ≤ ‖x‖) : ‖A‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact h x

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_mul_diagonal_mul_conjTranspose_le {m n r 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {d : r → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) :
    ‖U * diagonal (fun k ↦ (d k : 𝕜)) * Vᴴ‖ ≤ C := by
  classical
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  change ‖(U * diagonal (fun k ↦ (d k : 𝕜)) * Vᴴ).toEuclideanLin x‖ ≤ C * ‖x‖
  rw [toEuclideanLin_mul_apply_rclike, toEuclideanLin_mul_apply_rclike,
    norm_toEuclideanLin_of_conjTranspose_mul_self hU]
  have hVt : ‖Vᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose V).trans_le
    (opNorm_le_one_of_apply_rclike fun y ↦ (norm_toEuclideanLin_of_conjTranspose_mul_self hV y).le)
  have hVtx : ‖Vᴴ.toEuclideanLin x‖ ≤ ‖x‖ :=
    (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Vᴴ).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) hVt)
  refine (le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hVtx hC)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [show ((diagonal fun k ↦ (d k : 𝕜)).toEuclideanLin (Vᴴ.toEuclideanLin x)).ofLp k =
      (d k : 𝕜) * (Vᴴ.toEuclideanLin x).ofLp k from mulVec_diagonal _ _ k,
    norm_mul, RCLike.norm_ofReal, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hd k))
    (sq_nonneg _)

open scoped Matrix.Norms.L2Operator in
private lemma le_l2_opNorm_of_svd_rclike {m n r 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (k : r) :
    |σ k| ≤ ‖U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ‖ := by
  let u : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i ↦ U i k)
  let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun j ↦ V j k)
  have hact : (U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ).toEuclideanLin v = (σ k : 𝕜) • u := by
    ext i
    have hVv : Vᴴ *ᵥ (fun j ↦ V j k) = Pi.single k 1 := by
      ext l; simpa only [mulVec, dotProduct, conjTranspose_apply, Matrix.mul_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hV l) k
    have hassoc : (U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ) *ᵥ (fun j ↦ V j k) =
        U *ᵥ (diagonal (fun j ↦ (σ j : 𝕜)) *ᵥ (Vᴴ *ᵥ fun j ↦ V j k)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmul : ((U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ) *ᵥ v.ofLp) i = (σ k : 𝕜) * U i k := by
      change ((U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ) *ᵥ (fun j ↦ V j k)) i = _
      rw [hassoc, hVv, show diagonal (fun j ↦ (σ j : 𝕜)) *ᵥ Pi.single k (1 : 𝕜) =
          (σ k : 𝕜) • Pi.single k 1 by
        ext l; rw [mulVec_diagonal]; by_cases hlk : l = k <;> simp [hlk],
        mulVec_smul, mulVec_single]; simp
    simpa only [toEuclideanLin, toLpLin_apply, PiLp.smul_apply, smul_eq_mul, u] using hmul
  have hle := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    (U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ)).le_opNorm v
  change ‖(U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ).toEuclideanLin v‖ ≤
    ‖U * diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ‖ * ‖v‖ at hle
  rwa [hact, norm_smul, RCLike.norm_ofReal, norm_col_eq_one_rclike hU k,
    norm_col_eq_one_rclike hV k, mul_one, mul_one] at hle

private lemma re_trace_conjTranspose_mul_svd_eq_sum {m n r 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (a b : r → ℝ) :
    RCLike.re ((U * diagonal (fun i ↦ (a i : 𝕜)) * Vᴴ)ᴴ *
        (U * diagonal (fun i ↦ (b i : 𝕜)) * Vᴴ)).trace = ∑ i : r, a i * b i := by
  have hprod : (U * diagonal (fun i ↦ (a i : 𝕜)) * Vᴴ)ᴴ *
      (U * diagonal (fun i ↦ (b i : 𝕜)) * Vᴴ) =
      V * (diagonal (fun i ↦ (a i : 𝕜)) * diagonal (fun i ↦ (b i : 𝕜))) * Vᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_ofReal_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _)]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp only [map_sum, ← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma sq_matrixFrobNorm_add_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A B : Matrix m n 𝕜) : matrixFrobNorm (A + B) ^ 2 =
      matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 + 2 * RCLike.re (Aᴴ * B).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
    matrixFrobNorm_eq_frobenius_norm, norm_add_sq (𝕜 := 𝕜) A B,
    frobenius_inner_eq_trace_conjTranspose_mul]; ring

private lemma sq_matrixFrobNorm_sub_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A B : Matrix m n 𝕜) : matrixFrobNorm (A - B) ^ 2 =
      matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 - 2 * RCLike.re (Aᴴ * B).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
    matrixFrobNorm_eq_frobenius_norm, norm_sub_sq (𝕜 := 𝕜) A B,
    frobenius_inner_eq_trace_conjTranspose_mul]; ring

private lemma re_trace_conjTranspose_symm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A B : Matrix m n 𝕜) : RCLike.re (Aᴴ * B).trace = RCLike.re (Bᴴ * A).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_inner_eq_trace_conjTranspose_mul,
    ← frobenius_inner_eq_trace_conjTranspose_mul, inner_re_symm]

private lemma matrixFrobNorm_sub_sq_eq_pol {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (Z X Y : Matrix m n 𝕜) : matrixFrobNorm (Z - Y) ^ 2 = matrixFrobNorm (Z - X) ^ 2 +
      matrixFrobNorm (X - Y) ^ 2 - 2 * RCLike.re ((Y - X)ᴴ * (Z - X)).trace := by
  have hadd := sq_matrixFrobNorm_add_eq (Z - X) (X - Y)
  rw [show (Z - X) + (X - Y) = Z - Y by abel, show X - Y = -(Y - X) by abel, matrixFrobNorm_neg,
    Matrix.mul_neg, trace_neg, map_neg, re_trace_conjTranspose_symm (Z - X),
    show matrixFrobNorm (Y - X) = matrixFrobNorm (X - Y) by
      rw [← matrixFrobNorm_neg (X - Y), neg_sub]] at hadd; linarith

private lemma unit_col_orth_rclike {p 𝕜 : Type*} [RCLike 𝕜] [Fintype p]
    (w : EuclideanSpace 𝕜 p) (hw : ‖w‖ ≠ 0) :
    (Matrix.of fun i (_ : Unit) ↦ (‖w‖⁻¹ : 𝕜) * w.ofLp i)ᴴ *
      (Matrix.of fun i (_ : Unit) ↦ (‖w‖⁻¹ : 𝕜) * w.ofLp i) = 1 := by
  ext ⟨⟩ ⟨⟩; simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Matrix.of_apply]
  rw [show ∑ i : p, star ((‖w‖⁻¹ : 𝕜) * w.ofLp i) * ((‖w‖⁻¹ : 𝕜) * w.ofLp i) =
      ((‖w‖⁻¹ * ‖w‖⁻¹ : ℝ) : 𝕜) * ∑ i : p, star (w.ofLp i) * w.ofLp i by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul', ← RCLike.ofReal_inv, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_mul]
    ring,
    show ∑ i : p, star (w.ofLp i) * w.ofLp i = ((‖w‖ ^ 2 : ℝ) : 𝕜) by
      rw [Finset.sum_congr rfl (fun i _ ↦ by
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]), ← map_sum,
        ← EuclideanSpace.norm_sq_eq], ← RCLike.ofReal_mul, show ‖w‖⁻¹ * ‖w‖⁻¹ * ‖w‖ ^ 2 = 1 by
    calc ‖w‖⁻¹ * ‖w‖⁻¹ * ‖w‖ ^ 2 = (‖w‖⁻¹ * ‖w‖) * (‖w‖⁻¹ * ‖w‖) := by ring
      _ = 1 := by simp [inv_mul_cancel₀ hw], RCLike.ofReal_one]

end Helpers

/-! ### 1. Additional `matrixNuclearNorm` API over `[RCLike 𝕜]` -/

section NuclearNormAPI

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- On `Matrix m n ℝ`, `Matrix.matrixNuclearNorm` agrees with `Matrix.nuclearNorm`. -/
theorem matrixNuclearNorm_real_eq_nuclearNorm [DecidableEq n] (A : Matrix m n ℝ) :
    matrixNuclearNorm A = nuclearNorm A := by
  rw [matrixNuclearNorm_def, nuclearNorm_eq_sum_singularValues]

/-- Reverse triangle inequality for `Matrix.matrixNuclearNorm`. -/
theorem abs_matrixNuclearNorm_sub_matrixNuclearNorm_le [DecidableEq n] (A B : Matrix m n 𝕜) :
    |matrixNuclearNorm A - matrixNuclearNorm B| ≤ matrixNuclearNorm (A - B) := by
  have h1 := matrixNuclearNorm_add_le (B - A) A
  rw [sub_add_cancel, show B - A = -(A - B) by abel, matrixNuclearNorm_neg] at h1
  have h2 := matrixNuclearNorm_add_le (A - B) B; rw [sub_add_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `Matrix.matrixNuclearNorm` is convex on `Matrix m n 𝕜` over `ℝ`. -/
theorem convexOn_matrixNuclearNorm [DecidableEq n] :
    ConvexOn ℝ (Set.univ : Set (Matrix m n 𝕜)) (matrixNuclearNorm : Matrix m n 𝕜 → ℝ) :=
  ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ by
    rw [real_smul_eq_coe_smul a A, real_smul_eq_coe_smul b B]
    refine (matrixNuclearNorm_add_le ((a : 𝕜) • A) ((b : 𝕜) • B)).trans_eq ?_
    rw [matrixNuclearNorm_smul, matrixNuclearNorm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg ha, abs_of_nonneg hb]; rfl⟩

/-- `Matrix.matrixNuclearNorm` is continuous on `Matrix m n 𝕜`. -/
@[continuity, fun_prop]
theorem continuous_matrixNuclearNorm [DecidableEq n] :
    Continuous (matrixNuclearNorm : Matrix m n 𝕜 → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(Fintype.card n : ℝ), Real.sqrt_nonneg _⟩)
    fun A B ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, ← matrixFrobNorm_eq_frobenius_norm]
  exact (abs_matrixNuclearNorm_sub_matrixNuclearNorm_le A B).trans
    ((matrixNuclearNorm_le_sqrt_rank_mul_matrixFrobNorm (A - B)).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast (A - B).rank_le_card_width)) (matrixFrobNorm_nonneg _)))

/-- Left multiplication by an isometric matrix (`Uᴴ * U = 1`) preserves `matrixNuclearNorm`. -/
theorem matrixNuclearNorm_mul_left_of_conjTranspose_mul_self [DecidableEq n] {r : Type*}
    [Fintype r] [DecidableEq r] {U : Matrix m r 𝕜} (hU : Uᴴ * U = 1) (A : Matrix r n 𝕜) :
    matrixNuclearNorm (U * A) = matrixNuclearNorm A := by
  have hsv : (U * A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
      rw [toEuclideanLin_mul_apply_rclike]
      exact norm_toEuclideanLin_of_conjTranspose_mul_self hU (A.toEuclideanLin x)
  simp only [matrixNuclearNorm_def, hsv]

/-- Right multiplication by `Vᴴ` (`Vᴴ * V = 1`) preserves `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_mul_conjTranspose_of_conjTranspose_mul_self [DecidableEq n] {r : Type*}
    [Fintype r] [DecidableEq r] {V : Matrix n r 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m r 𝕜) :
    matrixNuclearNorm (A * Vᴴ) = matrixNuclearNorm A := by
  classical
  rw [← matrixNuclearNorm_conjTranspose (A * Vᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    matrixNuclearNorm_mul_left_of_conjTranspose_mul_self hV Aᴴ, matrixNuclearNorm_conjTranspose]

/-- The nuclear norm of `diagonal σ` over `𝕜` equals `∑ i, ‖σ i‖`. -/
theorem matrixNuclearNorm_diagonal {r : Type*} [Fintype r] [DecidableEq r] (σ : r → 𝕜) :
    matrixNuclearNorm (diagonal σ) = ∑ i : r, ‖σ i‖ := by
  let e : Fin (Fintype.card r) ≃ r := (Fintype.equivFin r).symm
  let f : Fin (Fintype.card r) → ℝ := fun k ↦ ‖σ (e k)‖
  let π : Fin (Fintype.card r) ≃ r := (Fin.revPerm.trans (Tuple.sort f)).trans e
  have hdiag (k : Fin (Fintype.card r)) :
      (diagonal σ).toEuclideanLin.singularValues k = ‖σ (π k)‖ := by
    simpa only [toEuclideanLin_eq_toLin_orthonormal] using
      singularValues_toLin_diagonal (EuclideanSpace.basisFun r 𝕜) σ π (fun _ _ hab ↦ by
        simp only [π, Equiv.trans_apply, Fin.revPerm_apply]
        exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)) k
  rw [matrixNuclearNorm_def]; simp_rw [hdiag]
  exact Fintype.sum_equiv π (fun k ↦ ‖σ (π k)‖) (fun i ↦ ‖σ i‖) fun _ ↦ rfl

/-- The nuclear norm of `U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`) is `∑ i, σ i`.
-/
theorem matrixNuclearNorm_of_svd [DecidableEq n] {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ} {Y : Matrix m n 𝕜} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i) (hY : Y = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ) :
    matrixNuclearNorm Y = ∑ i : r, σ i := by
  rw [hY, matrixNuclearNorm_mul_conjTranspose_of_conjTranspose_mul_self hV,
    matrixNuclearNorm_mul_left_of_conjTranspose_mul_self hU, matrixNuclearNorm_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.norm_ofReal, abs_of_nonneg (hσ i)]

/-- Nuclear norm of a matrix with a rectangular unitary SVD `D` equals `∑ i, D.σ i`. -/
theorem UnitarySVD.IsUnitarySVD.matrixNuclearNorm_eq {p q : ℕ} {D : UnitarySVD 𝕜 p q}
    {Y : Matrix (Fin p) (Fin q) 𝕜} (h : D.IsUnitarySVD Y) :
    matrixNuclearNorm Y = ∑ i : Fin (min p q), D.σ i := by
  rcases unitarySVD_isometric_sub h with ⟨hU₀, hV₀, hY⟩
  exact matrixNuclearNorm_of_svd hU₀ hV₀ h.nonneg hY

/-- Entrywise conjugation (`map star`) preserves `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_map_star [DecidableEq n] (Y : Matrix m n 𝕜) :
    matrixNuclearNorm (Y.map star) = matrixNuclearNorm Y := by
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
  rw [matrixNuclearNorm_of_svd (map_star_conjTranspose_mul_self hU)
    (map_star_conjTranspose_mul_self hV) hσ (by rw [← map_star_svd_mul, ← hY]),
    matrixNuclearNorm_of_svd hU hV hσ hY]

/-- Squared Frobenius norm as `RCLike.re (Aᴴ * A).trace`. -/
theorem re_trace_conjTranspose_mul_self_eq_matrixFrobNorm_sq (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = matrixFrobNorm A ^ 2 :=
  (matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul A).symm

/-- Left multiplication by a unitary matrix preserves `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_unitary_mul [DecidableEq m] [DecidableEq n]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    matrixNuclearNorm ((U : Matrix m m 𝕜) * A) = matrixNuclearNorm A := by
  rw [matrixNuclearNorm_eq_schattenNorm_one, matrixNuclearNorm_eq_schattenNorm_one,
    schattenNorm_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_mul_unitary [DecidableEq n] (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    matrixNuclearNorm (A * (V : Matrix n n 𝕜)) = matrixNuclearNorm A := by
  rw [matrixNuclearNorm_eq_schattenNorm_one, matrixNuclearNorm_eq_schattenNorm_one,
    schattenNorm_mul_unitary]

/-- Two-sided unitary multiplication preserves `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_conj_unitary [DecidableEq m] [DecidableEq n]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    matrixNuclearNorm ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) = matrixNuclearNorm A := by
  rw [matrixNuclearNorm_mul_unitary, matrixNuclearNorm_unitary_mul]

end NuclearNormAPI

/-! ### 2. Intrinsic Basis-Free `RCLike` Singular Value Thresholding -/

section RclikeSVT

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Intrinsic basis-free `RCLike` singular value thresholding operator via `cfc` on `Yᴴ * Y`. -/
def rclikeSVT (ν : ℝ) (Y : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Y * cfc (fun s : ℝ ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / Real.sqrt s else 0) (Yᴴ * Y)

/-- Definitional expansion of `Matrix.rclikeSVT`. -/
theorem rclikeSVT_def (ν : ℝ) (Y : Matrix m n 𝕜) : rclikeSVT ν Y =
    Y * cfc (fun s : ℝ ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / Real.sqrt s else 0)
      (Yᴴ * Y) := by rfl

/-- Thresholding the zero matrix yields `0`. -/
@[simp, grind =]
theorem rclikeSVT_zero_right (ν : ℝ) : rclikeSVT ν (0 : Matrix m n 𝕜) = 0 := by
  rw [rclikeSVT_def, Matrix.zero_mul]

/-- Over `ℝ`, `Matrix.rclikeSVT` coincides with `Matrix.singularValueThreshold`. -/
theorem rclikeSVT_real_eq_singularValueThreshold (ν : ℝ) (Y : Matrix m n ℝ) :
    rclikeSVT ν Y = singularValueThreshold ν Y := by
  rw [rclikeSVT_def, singularValueThreshold_def, conjTranspose_eq_transpose_of_trivial]

/-- **SVD evaluation**: for any isometric SVD `Y = U * diagonal σ * Vᴴ` (`0 ≤ σ`, `0 ≤ ν`),
`rclikeSVT ν Y = U * diagonal (nonnegVecShrinkage ν σ) * Vᴴ`. -/
theorem rclikeSVT_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ} {Y : Matrix m n 𝕜} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i) (hY : Y = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    rclikeSVT ν Y = U * diagonal (fun i ↦ (nonnegVecShrinkage ν σ i : 𝕜)) * Vᴴ := by
  let f : ℝ → ℝ := fun s ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / Real.sqrt s else 0
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sq_nonneg _))]
  have hcfc : cfc f (Yᴴ * Y) = V * diagonal (fun k ↦ (f (σ k ^ 2) : 𝕜)) * Vᴴ := by
    rw [gram_eq_of_svd_rclike hU hY,
      cfc_conj_isometry_rclike hV (isHermitian_diagonal_rclike (fun k ↦ σ k ^ 2)) hf0,
      cfc_diagonal_rclike]
  have hdiag : diagonal (fun k ↦ (σ k : 𝕜)) * diagonal (fun k ↦ (f (σ k ^ 2) : 𝕜)) =
      diagonal (fun k ↦ (nonnegVecShrinkage ν σ k : 𝕜)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext k; dsimp only [f]
    rw [← RCLike.ofReal_mul, max_eq_left hν, Real.sqrt_sq (hσ k), nonnegVecShrinkage_apply]
    congr 1; by_cases hk : ν < σ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by nlinarith : ν ^ 2 < σ k ^ 2) h),
        max_eq_left (sub_nonneg.mpr hk.le)]; field_simp [(lt_of_le_of_lt hν hk).ne']
    · have hle : σ k ≤ ν := le_of_not_gt hk
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (pow_le_pow_left₀ (hσ k) hle 2))),
        mul_zero, max_eq_right (sub_nonpos.mpr hle)]
  rw [rclikeSVT_def]; change Y * cfc f (Yᴴ * Y) = _; rw [hcfc, hY]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), hdiag]

/-- `UnitarySVD` evaluation of `Matrix.rclikeSVT` (`0 ≤ ν`). -/
theorem UnitarySVD.IsUnitarySVD.rclikeSVT_eq {p q : ℕ} {D : UnitarySVD 𝕜 p q}
    {Y : Matrix (Fin p) (Fin q) 𝕜} (h : D.IsUnitarySVD Y) {ν : ℝ} (hν : 0 ≤ ν) : rclikeSVT ν Y =
      D.U * ({ D with σ := nonnegVecShrinkage ν D.σ } : UnitarySVD 𝕜 p q).sigmaMatrix * D.Vᴴ := by
  rcases unitarySVD_isometric_sub h with ⟨hU₀, hV₀, hY⟩
  rw [rclikeSVT_eq_of_svd hU₀ hV₀ h.nonneg hY hν]
  change _ = ({ D with σ := nonnegVecShrinkage ν D.σ } : UnitarySVD 𝕜 p q).eval
  ext i j; rw [UnitarySVD.eval_apply, mul_diagonal_mul_conjTranspose_apply]; rfl

/-- For every nonpositive threshold `ν ≤ 0`, `Matrix.rclikeSVT ν` acts as the identity. -/
theorem rclikeSVT_eq_self_of_nonpos {ν : ℝ} (hν : ν ≤ 0) (Y : Matrix m n 𝕜) :
    rclikeSVT ν Y = Y := by
  rw [show rclikeSVT ν Y = rclikeSVT 0 Y by simp only [rclikeSVT_def, max_eq_right hν, max_self]]
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
  rw [rclikeSVT_eq_of_svd hU hV hσ hY le_rfl, nonnegVecShrinkage_zero_left hσ, ← hY]

/-- At threshold `0`, `Matrix.rclikeSVT` acts as the identity. -/
@[simp, grind =]
theorem rclikeSVT_zero_left (Y : Matrix m n 𝕜) : rclikeSVT 0 Y = Y :=
  rclikeSVT_eq_self_of_nonpos le_rfl Y

/-- Oddness of `Matrix.rclikeSVT` in the matrix argument. -/
@[simp, grind =]
theorem rclikeSVT_neg (ν : ℝ) (Y : Matrix m n 𝕜) : rclikeSVT ν (-Y) = -rclikeSVT ν Y := by
  rw [rclikeSVT_def, rclikeSVT_def, show (-Y)ᴴ * (-Y) = Yᴴ * Y by
    rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg], Matrix.neg_mul]

/-- Singular value thresholding commutes with conjugate transposition. -/
@[simp, grind =]
theorem rclikeSVT_conjTranspose [DecidableEq m] (ν : ℝ) (Y : Matrix m n 𝕜) :
    (rclikeSVT ν Y)ᴴ = rclikeSVT ν Yᴴ := by
  rcases le_total ν 0 with hν | hν
  · rw [rclikeSVT_eq_self_of_nonpos hν Y, rclikeSVT_eq_self_of_nonpos hν Yᴴ]
  · obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
    have hYh : Yᴴ = V * diagonal (fun i ↦ (σ i : 𝕜)) * Uᴴ := by
      conv_lhs => rw [hY]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        diagonal_ofReal_conjTranspose, Matrix.mul_assoc]
    rw [rclikeSVT_eq_of_svd hU hV hσ hY hν, rclikeSVT_eq_of_svd hV hU hσ hYh hν, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, diagonal_ofReal_conjTranspose,
      Matrix.mul_assoc]

/-- Singular value thresholding commutes with entrywise conjugation (`map star`). -/
theorem rclikeSVT_map_star (ν : ℝ) (Y : Matrix m n 𝕜) :
    rclikeSVT ν (Y.map star) = (rclikeSVT ν Y).map star := by
  rcases le_total ν 0 with hν | hν
  · rw [rclikeSVT_eq_self_of_nonpos hν (Y.map star), rclikeSVT_eq_self_of_nonpos hν Y]
  · obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
    rw [rclikeSVT_eq_of_svd (map_star_conjTranspose_mul_self hU)
      (map_star_conjTranspose_mul_self hV) hσ (by rw [← map_star_svd_mul, ← hY]) hν,
      rclikeSVT_eq_of_svd hU hV hσ hY hν, map_star_svd_mul]

/-- Left multiplication by an isometric matrix (`Qᴴ * Q = 1`) commutes with `Matrix.rclikeSVT`. -/
theorem rclikeSVT_mul_left_of_conjTranspose_mul_self {p : Type*} [Fintype p] [DecidableEq m]
    {Q : Matrix p m 𝕜} (hQ : Qᴴ * Q = 1) (ν : ℝ) (Y : Matrix m n 𝕜) :
    rclikeSVT ν (Q * Y) = Q * rclikeSVT ν Y := by
  rw [rclikeSVT_def, rclikeSVT_def, show (Q * Y)ᴴ * (Q * Y) = Yᴴ * Y by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q Y, hQ, Matrix.one_mul],
    Matrix.mul_assoc]

/-- Right multiplication by `Wᴴ` (`Wᴴ * W = 1`) commutes with `Matrix.rclikeSVT`. -/
theorem rclikeSVT_mul_conjTranspose_of_conjTranspose_mul_self {p : Type*} [Fintype p]
    [DecidableEq p] {W : Matrix p n 𝕜} (hW : Wᴴ * W = 1) (ν : ℝ) (Y : Matrix m n 𝕜) :
    rclikeSVT ν (Y * Wᴴ) = rclikeSVT ν Y * Wᴴ := by
  classical
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, rclikeSVT_conjTranspose]
    using congrArg Matrix.conjTranspose (rclikeSVT_mul_left_of_conjTranspose_mul_self hW ν Yᴴ)

/-- Left unitary equivariance of `Matrix.rclikeSVT`. -/
theorem rclikeSVT_unitary_mul [DecidableEq m] (ν : ℝ) (U : unitaryGroup m 𝕜) (Y : Matrix m n 𝕜) :
    rclikeSVT ν ((U : Matrix m m 𝕜) * Y) = (U : Matrix m m 𝕜) * rclikeSVT ν Y :=
  rclikeSVT_mul_left_of_conjTranspose_mul_self
    (by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2) ν Y

/-- Right unitary equivariance of `Matrix.rclikeSVT`. -/
theorem rclikeSVT_mul_unitary (ν : ℝ) (Y : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    rclikeSVT ν (Y * (V : Matrix n n 𝕜)) = rclikeSVT ν Y * (V : Matrix n n 𝕜) := by
  simpa only [conjTranspose_conjTranspose] using
    rclikeSVT_mul_conjTranspose_of_conjTranspose_mul_self (W := (V : Matrix n n 𝕜)ᴴ)
      (by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.2) ν Y

/-- SVD formula for the shrinkage residual `Y - rclikeSVT ν Y` (`0 ≤ ν`). -/
theorem sub_rclikeSVT_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ} {Y : Matrix m n 𝕜} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i) (hY : Y = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    Y - rclikeSVT ν Y = U * diagonal (fun i ↦ ((min (σ i) ν : ℝ) : 𝕜)) * Vᴴ := by
  rw [rclikeSVT_eq_of_svd hU hV hσ hY hν]; conv_lhs => rw [hY]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.sub_apply, diagonal_apply_eq, ← RCLike.ofReal_sub,
      sub_nonnegVecShrinkage_eq_min ν σ i]
  · simp [hij]

/-- Nuclear norm of `rclikeSVT ν Y` from any isometric SVD (`0 ≤ ν`). -/
theorem matrixNuclearNorm_rclikeSVT_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ} {Y : Matrix m n 𝕜} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i) (hY : Y = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    matrixNuclearNorm (rclikeSVT ν Y) = ∑ i : r, nonnegVecShrinkage ν σ i :=
  matrixNuclearNorm_of_svd hU hV (fun i ↦ nonnegVecShrinkage_nonneg ν σ i)
    (rclikeSVT_eq_of_svd hU hV hσ hY hν)

/-- Singular value thresholding never increases the nuclear norm. -/
theorem matrixNuclearNorm_rclikeSVT_le (ν : ℝ) (Y : Matrix m n 𝕜) :
    matrixNuclearNorm (rclikeSVT ν Y) ≤ matrixNuclearNorm Y := by
  rcases le_total ν 0 with hν | hν
  · rw [rclikeSVT_eq_self_of_nonpos hν Y]
  · obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
    rw [matrixNuclearNorm_rclikeSVT_eq_of_svd hU hV hσ hY hν, matrixNuclearNorm_of_svd hU hV hσ hY]
    exact Finset.sum_le_sum fun i _ ↦ nonnegVecShrinkage_le hν (hσ i)

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm residual bound: for `0 ≤ ν`, `‖Y - rclikeSVT ν Y‖ ≤ ν`. -/
theorem l2_opNorm_sub_rclikeSVT_le {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n 𝕜) :
    ‖Y - rclikeSVT ν Y‖ ≤ ν := by
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
  rw [sub_rclikeSVT_eq_of_svd hU hV hσ hY hν]
  exact l2_opNorm_mul_diagonal_mul_conjTranspose_le hU hV hν fun k ↦ by
    rw [abs_of_nonneg (le_min (hσ k) hν)]; exact min_le_right _ _

open scoped Matrix.Norms.L2Operator in
/-- Deadzone vanishing: if `0 ≤ ν` and `‖Y‖ ≤ ν`, then `rclikeSVT ν Y = 0`. -/
theorem rclikeSVT_of_l2_opNorm_le {ν : ℝ} (hν : 0 ≤ ν) {Y : Matrix m n 𝕜} (hY : ‖Y‖ ≤ ν) :
    rclikeSVT ν Y = 0 := by
  obtain ⟨U, V, σ, hU, hV, hσ, hYeq⟩ := exists_isometric_svd_rclike Y
  rw [rclikeSVT_eq_of_svd hU hV hσ hYeq hν, show nonnegVecShrinkage ν σ = 0 from funext fun k ↦ by
    have hk := le_l2_opNorm_of_svd_rclike hU hV k (σ := σ)
    rw [← hYeq, abs_of_nonneg (hσ k)] at hk; exact nonnegVecShrinkage_of_le (hk.trans hY)]; simp

open scoped Matrix.Norms.L2Operator in
/-- Exact deadzone characterization: for `0 ≤ ν`, `rclikeSVT ν Y = 0 ↔ ‖Y‖ ≤ ν`. -/
theorem rclikeSVT_eq_zero_iff {ν : ℝ} (hν : 0 ≤ ν) {Y : Matrix m n 𝕜} :
    rclikeSVT ν Y = 0 ↔ ‖Y‖ ≤ ν :=
  ⟨fun h0 ↦ by have hle := l2_opNorm_sub_rclikeSVT_le hν Y; rwa [h0, sub_zero] at hle,
   rclikeSVT_of_l2_opNorm_le hν⟩

/-- Residual–output trace pairing identity (`0 ≤ ν`):
`RCLike.re ((Y - rclikeSVT ν Y)ᴴ * rclikeSVT ν Y).trace = ν * matrixNuclearNorm (rclikeSVT ν Y)`.
-/
theorem re_trace_conjTranspose_sub_rclikeSVT_mul {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n 𝕜) :
    RCLike.re ((Y - rclikeSVT ν Y)ᴴ * rclikeSVT ν Y).trace =
      ν * matrixNuclearNorm (rclikeSVT ν Y) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_isometric_svd_rclike Y
  have hR : Y - rclikeSVT ν Y =
      U * diagonal (fun i ↦ ((σ i - nonnegVecShrinkage ν σ i : ℝ) : 𝕜)) * Vᴴ := by
    rw [sub_rclikeSVT_eq_of_svd hU hV hσ hY hν]; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, sub_nonnegVecShrinkage_eq_min]
    · simp [hij]
  rw [matrixNuclearNorm_rclikeSVT_eq_of_svd hU hV hσ hY hν, hR,
    rclikeSVT_eq_of_svd hU hV hσ hY hν, re_trace_conjTranspose_mul_svd_eq_sum hU hV, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_sub_nonnegVecShrinkage_eq ν σ i

end RclikeSVT

/-! ### 3. Proximal Optimality, Subdifferential, and Firm Non-Expansiveness -/

section ProximalAndSubdiff

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Nuclear-norm proximal objective
`ν * matrixNuclearNorm X + (1 / 2) * matrixFrobNorm (X - Y) ^ 2`. -/
def rclikeNuclearProxObj (ν : ℝ) (Y X : Matrix m n 𝕜) : ℝ :=
  ν * matrixNuclearNorm X + (1 / 2) * matrixFrobNorm (X - Y) ^ 2

/-- Definitional expansion of `Matrix.rclikeNuclearProxObj`. -/
theorem rclikeNuclearProxObj_def (ν : ℝ) (Y X : Matrix m n 𝕜) : rclikeNuclearProxObj ν Y X =
    ν * matrixNuclearNorm X + (1 / 2) * matrixFrobNorm (X - Y) ^ 2 := by rfl

/-- At `ν = 0`, `rclikeNuclearProxObj` reduces to `(1 / 2) * matrixFrobNorm (X - Y) ^ 2`. -/
@[simp, grind =]
theorem rclikeNuclearProxObj_zero_left (Y X : Matrix m n 𝕜) :
    rclikeNuclearProxObj 0 Y X = (1 / 2) * matrixFrobNorm (X - Y) ^ 2 := by
  rw [rclikeNuclearProxObj_def, zero_mul, zero_add]

omit [DecidableEq n] in
private lemma sq_matrixFrobNorm_convex_combo
    (Y X₁ X₂ : Matrix m n 𝕜) {a b : ℝ} (hab : a + b = 1) :
    matrixFrobNorm ((a • X₁ + b • X₂) - Y) ^ 2 + a * b * matrixFrobNorm (X₁ - X₂) ^ 2 =
      a * matrixFrobNorm (X₁ - Y) ^ 2 + b * matrixFrobNorm (X₂ - Y) ^ 2 := by
  have hdecomp : a • X₁ + b • X₂ - Y = (a : 𝕜) • (X₁ - Y) + (b : 𝕜) • (X₂ - Y) := by
    rw [real_smul_eq_coe_smul a, real_smul_eq_coe_smul b]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc (a : 𝕜) * X₁ i j + (b : 𝕜) * X₂ i j - Y i j
        = (a : 𝕜) * X₁ i j + (b : 𝕜) * X₂ i j - ((a + b : ℝ) : 𝕜) * Y i j := by
            rw [hab, RCLike.ofReal_one, one_mul]
      _ = (a : 𝕜) * (X₁ i j - Y i j) + (b : 𝕜) * (X₂ i j - Y i j) := by push_cast; ring
  have h1 := sq_matrixFrobNorm_add_eq ((a : 𝕜) • (X₁ - Y)) ((b : 𝕜) • (X₂ - Y))
  have htr : RCLike.re (((a : 𝕜) • (X₁ - Y))ᴴ * ((b : 𝕜) • (X₂ - Y))).trace =
      a * b * RCLike.re ((X₁ - Y)ᴴ * (X₂ - Y)).trace := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul,
      smul_eq_mul, RCLike.star_def, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
      RCLike.re_ofReal_mul]
  rw [matrixFrobNorm_smul, matrixFrobNorm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, mul_pow,
    mul_pow, sq_abs, sq_abs] at h1
  rw [hdecomp, show X₁ - X₂ = (X₁ - Y) - (X₂ - Y) by abel, h1, htr,
    sq_matrixFrobNorm_sub_eq (X₁ - Y) (X₂ - Y)]
  linear_combination matrixFrobNorm (X₁ - Y) ^ 2 * (by linear_combination a * hab : a ^ 2 + a * b =
    a) + matrixFrobNorm (X₂ - Y) ^ 2 * (by linear_combination b * hab : b ^ 2 + a * b = b)

/-- Strong convexity of `Matrix.rclikeNuclearProxObj` for `0 ≤ ν`. -/
theorem rclikeNuclearProxObj_strong_convex {ν : ℝ} (hν : 0 ≤ ν) (Y X₁ X₂ : Matrix m n 𝕜)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    rclikeNuclearProxObj ν Y (a • X₁ + b • X₂) + (a * b / 2) * matrixFrobNorm (X₁ - X₂) ^ 2 ≤
      a * rclikeNuclearProxObj ν Y X₁ + b * rclikeNuclearProxObj ν Y X₂ := by
  have hnn := convexOn_matrixNuclearNorm.2 (Set.mem_univ X₁) (Set.mem_univ X₂) ha hb hab
  have hsq := sq_matrixFrobNorm_convex_combo Y X₁ X₂ hab
  simp only [rclikeNuclearProxObj_def, smul_eq_mul] at hnn ⊢
  linarith [mul_le_mul_of_nonneg_left hnn hν]

/-- For `0 ≤ ν`, `rclikeNuclearProxObj ν Y` is convex on `Matrix m n 𝕜`. -/
theorem convexOn_rclikeNuclearProxObj {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n 𝕜) :
    ConvexOn ℝ (Set.univ : Set (Matrix m n 𝕜)) (rclikeNuclearProxObj ν Y) :=
  ⟨convex_univ, fun X₁ _ X₂ _ a b ha hb hab ↦ by
    have hsc := rclikeNuclearProxObj_strong_convex hν Y X₁ X₂ ha hb hab
    have hpen : 0 ≤ (a * b / 2) * matrixFrobNorm (X₁ - X₂) ^ 2 := by positivity
    simpa only [smul_eq_mul] using show rclikeNuclearProxObj ν Y (a • X₁ + b • X₂) ≤
      a * rclikeNuclearProxObj ν Y X₁ + b * rclikeNuclearProxObj ν Y X₂ by linarith⟩

/-- For `0 ≤ ν`, `rclikeNuclearProxObj ν Y` is strictly convex on `Matrix m n 𝕜`. -/
theorem strictConvexOn_rclikeNuclearProxObj {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n 𝕜) :
    StrictConvexOn ℝ (Set.univ : Set (Matrix m n 𝕜)) (rclikeNuclearProxObj ν Y) :=
  ⟨convex_univ, fun X₁ _ X₂ _ hne a b ha hb hab ↦ by
    have hsc := rclikeNuclearProxObj_strong_convex hν Y X₁ X₂ ha.le hb.le hab
    have hnorm_pos : 0 < matrixFrobNorm (X₁ - X₂) := lt_of_le_of_ne (matrixFrobNorm_nonneg _)
      (Ne.symm (mt matrixFrobNorm_eq_zero_iff.mp (sub_ne_zero.mpr hne)))
    have hpen : 0 < (a * b / 2) * matrixFrobNorm (X₁ - X₂) ^ 2 := by positivity
    simpa only [smul_eq_mul] using show rclikeNuclearProxObj ν Y (a • X₁ + b • X₂) <
      a * rclikeNuclearProxObj ν Y X₁ + b * rclikeNuclearProxObj ν Y X₂ by linarith⟩

/-- **Variational subgradient inequality** (`0 ≤ ν`). -/
theorem subgradient_ineq_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y Z : Matrix m n 𝕜) :
    ν * matrixNuclearNorm (rclikeSVT ν Y) +
        RCLike.re ((Y - rclikeSVT ν Y)ᴴ * (Z - rclikeSVT ν Y)).trace ≤
      ν * matrixNuclearNorm Z := by
  set S := rclikeSVT ν Y
  rw [show RCLike.re ((Y - S)ᴴ * (Z - S)).trace =
      RCLike.re ((Y - S)ᴴ * Z).trace - RCLike.re ((Y - S)ᴴ * S).trace by
    rw [Matrix.mul_sub, trace_sub, map_sub], re_trace_conjTranspose_sub_rclikeSVT_mul hν Y]
  open scoped Matrix.Norms.L2Operator in
  have hdual : RCLike.re ((Y - S)ᴴ * Z).trace ≤ ν * matrixNuclearNorm Z :=
    (re_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm (Y - S) Z).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_sub_rclikeSVT_le hν Y) (matrixNuclearNorm_nonneg Z))
  linarith

/-- **Strong quadratic growth gap** for `0 ≤ ν`. -/
theorem rclikeNuclearProxObj_gap_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y X : Matrix m n 𝕜) :
    rclikeNuclearProxObj ν Y (rclikeSVT ν Y) + (1 / 2) * matrixFrobNorm (X - rclikeSVT ν Y) ^ 2 ≤
      rclikeNuclearProxObj ν Y X := by
  have hpol := matrixFrobNorm_sub_sq_eq_pol X (rclikeSVT ν Y) Y
  have hsub := subgradient_ineq_rclikeSVT hν Y X; simp only [rclikeNuclearProxObj_def]; linarith

/-- `rclikeSVT ν Y` globally minimizes `rclikeNuclearProxObj ν Y` for `0 ≤ ν`. -/
theorem isMin_rclikeNuclearProxObj_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y X : Matrix m n 𝕜) :
    rclikeNuclearProxObj ν Y (rclikeSVT ν Y) ≤ rclikeNuclearProxObj ν Y X := by
  have hgap := rclikeNuclearProxObj_gap_rclikeSVT hν Y X
  linarith [sq_nonneg (matrixFrobNorm (X - rclikeSVT ν Y))]

/-- `IsMinOn` formulation of global proximal optimality for `rclikeSVT ν Y`. -/
theorem isMinOn_rclikeNuclearProxObj_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n 𝕜) :
    IsMinOn (rclikeNuclearProxObj ν Y) Set.univ (rclikeSVT ν Y) :=
  isMinOn_univ_iff.mpr (isMin_rclikeNuclearProxObj_rclikeSVT hν Y)

/-- Comparison at the proximal minimum (`0 ≤ ν`). -/
theorem rclikeNuclearProxObj_le_iff_eq_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y X₀ : Matrix m n 𝕜) :
    rclikeNuclearProxObj ν Y X₀ ≤ rclikeNuclearProxObj ν Y (rclikeSVT ν Y) ↔
      X₀ = rclikeSVT ν Y := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hgap := rclikeNuclearProxObj_gap_rclikeSVT hν Y X₀
  exact sub_eq_zero.mp (matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

/-- **Unique global proximal optimality** for `0 ≤ ν`. -/
theorem isMin_rclikeNuclearProxObj_iff_eq_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y X₀ : Matrix m n 𝕜) :
    (∀ X : Matrix m n 𝕜, rclikeNuclearProxObj ν Y X₀ ≤ rclikeNuclearProxObj ν Y X) ↔
      X₀ = rclikeSVT ν Y :=
  ⟨fun hmin ↦ (rclikeNuclearProxObj_le_iff_eq_rclikeSVT hν Y X₀).mp (hmin (rclikeSVT ν Y)),
   fun h ↦ h ▸ isMin_rclikeNuclearProxObj_rclikeSVT hν Y⟩

/-- **First-order variational optimality characterization** for `0 ≤ ν`. -/
theorem subgradient_ineq_iff_eq_rclikeSVT {ν : ℝ} (hν : 0 ≤ ν) (Y X₀ : Matrix m n 𝕜) :
    (∀ Z : Matrix m n 𝕜, ν * matrixNuclearNorm X₀ +
        RCLike.re ((Y - X₀)ᴴ * (Z - X₀)).trace ≤ ν * matrixNuclearNorm Z) ↔ X₀ = rclikeSVT ν Y := by
  refine ⟨fun hsub ↦ (isMin_rclikeNuclearProxObj_iff_eq_rclikeSVT hν Y X₀).mp fun Z ↦ ?_,
    fun h ↦ h ▸ subgradient_ineq_rclikeSVT hν Y⟩
  have hpol := matrixFrobNorm_sub_sq_eq_pol Z X₀ Y; have hZ := hsub Z
  simp only [rclikeNuclearProxObj_def]; linarith [sq_nonneg (matrixFrobNorm (Z - X₀))]

/-- The real-paired subdifferential of `Matrix.matrixNuclearNorm` at `X : Matrix m n 𝕜`. -/
def rclikeNuclearNormSubdiff (X : Matrix m n 𝕜) : Set (Matrix m n 𝕜) :=
  {G | ∀ Z, matrixNuclearNorm X + RCLike.re (Gᴴ * (Z - X)).trace ≤ matrixNuclearNorm Z}

/-- Definitional expansion of `Matrix.rclikeNuclearNormSubdiff`. -/
theorem rclikeNuclearNormSubdiff_def (X : Matrix m n 𝕜) : rclikeNuclearNormSubdiff X =
    {G | ∀ Z, matrixNuclearNorm X + RCLike.re (Gᴴ * (Z - X)).trace ≤ matrixNuclearNorm Z} := by
  rfl

/-- Membership characterization of `Matrix.rclikeNuclearNormSubdiff`. -/
@[simp, grind =]
theorem mem_rclikeNuclearNormSubdiff_iff {X G : Matrix m n 𝕜} : G ∈ rclikeNuclearNormSubdiff X ↔
    ∀ Z, matrixNuclearNorm X + RCLike.re (Gᴴ * (Z - X)).trace ≤ matrixNuclearNorm Z := by rfl

open scoped Matrix.Norms.L2Operator in
/-- **Dual characterization**: `G ∈ rclikeNuclearNormSubdiff X` iff `‖G‖ ≤ 1` and
`RCLike.re (Gᴴ * X).trace = matrixNuclearNorm X`. -/
theorem mem_rclikeNuclearNormSubdiff_iff_opNorm_le_one_and_re_trace_eq {X G : Matrix m n 𝕜} :
    G ∈ rclikeNuclearNormSubdiff X ↔
      ‖G‖ ≤ 1 ∧ RCLike.re (Gᴴ * X).trace = matrixNuclearNorm X := by
  rw [mem_rclikeNuclearNormSubdiff_iff]; refine ⟨fun h ↦ ?_, fun ⟨hG, htr⟩ Z ↦ ?_⟩
  · have h0 := h 0; have h2 := h ((2 : 𝕜) • X)
    simp only [zero_sub, Matrix.mul_neg, trace_neg, map_neg, matrixNuclearNorm_zero] at h0
    rw [show (2 : 𝕜) • X - X = X by module, matrixNuclearNorm_smul,
      show ‖(2 : 𝕜)‖ = 2 by norm_num] at h2
    have htr : RCLike.re (Gᴴ * X).trace = matrixNuclearNorm X := by linarith
    refine ⟨opNorm_le_one_of_apply_rclike fun y ↦ ?_, htr⟩
    by_cases hy : y = 0; · simp [hy]
    by_cases hu : G.toEuclideanLin y = 0; · rw [hu, norm_zero]; exact norm_nonneg y
    set u : m → 𝕜 := G *ᵥ y.ofLp; let Z : Matrix m n 𝕜 := Matrix.vecMulVec u (star y.ofLp)
    have hZ_tr : RCLike.re (Gᴴ * Z).trace = ‖G.toEuclideanLin y‖ ^ 2 := by
      have htrZ : (Gᴴ * Z).trace = ∑ i : m, star (u i) * u i := by
        simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Z, vecMulVec_apply,
          Pi.star_apply]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ∑ j : n, star (G i j) * (u i * star (y.ofLp j)) =
            (∑ j : n, star (G i j * y.ofLp j)) * u i by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_mul']; ring]
        simp only [u, mulVec, dotProduct, star_sum]
      rw [htrZ, map_sum]; change _ = ‖WithLp.toLp 2 u‖ ^ 2; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hZ_nn : matrixNuclearNorm Z = ‖G.toEuclideanLin y‖ * ‖y‖ := by
      let a : ℝ := ‖G.toEuclideanLin y‖; let b : ℝ := ‖y‖
      have ha : a ≠ 0 := norm_ne_zero_iff.mpr hu; have hb : b ≠ 0 := norm_ne_zero_iff.mpr hy
      have hZ_svd : Z = (Matrix.of fun i (_ : Unit) ↦ (a⁻¹ : 𝕜) * u i) *
          diagonal (fun _ : Unit ↦ ((a * b : ℝ) : 𝕜)) *
          (Matrix.of fun j (_ : Unit) ↦ (b⁻¹ : 𝕜) * y.ofLp j)ᴴ := by
        ext i j; rw [mul_diagonal_mul_conjTranspose_apply, Fintype.sum_unique]
        simp only [Z, vecMulVec_apply, Pi.star_apply, Matrix.of_apply, star_mul',
          ← RCLike.ofReal_inv, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_mul]
        have hc : ((a⁻¹ : ℝ) : 𝕜) * ((a : 𝕜) * (b : 𝕜)) * ((b⁻¹ : ℝ) : 𝕜) = 1 := by
          rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, show a⁻¹ * (a * b) *
            b⁻¹ = 1 by calc a⁻¹ * (a * b) * b⁻¹ = (a⁻¹ * a) * (b * b⁻¹) := by ring
              _ = 1 := by simp [ha, hb], RCLike.ofReal_one]
        calc u i * (starRingEnd 𝕜) (y.ofLp j) = 1 * (u i * (starRingEnd 𝕜) (y.ofLp j)) :=
              (one_mul _).symm
          _ = (((a⁻¹ : ℝ) : 𝕜) * ((a : 𝕜) * (b : 𝕜)) * ((b⁻¹ : ℝ) : 𝕜)) *
                (u i * (starRingEnd 𝕜) (y.ofLp j)) := by rw [hc]
          _ = ((a⁻¹ : ℝ) : 𝕜) * u i * ((a : 𝕜) * (b : 𝕜)) *
                (((b⁻¹ : ℝ) : 𝕜) * (starRingEnd 𝕜) (y.ofLp j)) := by ring
      rw [matrixNuclearNorm_of_svd (unit_col_orth_rclike (WithLp.toLp 2 u) ha)
        (unit_col_orth_rclike y hb) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        hZ_svd, Fintype.sum_unique]
    have hZ := h Z; rw [Matrix.mul_sub, trace_sub, map_sub, htr] at hZ
    have hineq : ‖G.toEuclideanLin y‖ ^ 2 ≤ ‖G.toEuclideanLin y‖ * ‖y‖ := by
      rw [← hZ_tr, ← hZ_nn]; linarith
    exact le_of_mul_le_mul_left (by simpa only [sq] using hineq) (norm_pos_iff.mpr hu)
  · rw [Matrix.mul_sub, trace_sub, map_sub, htr, add_sub_cancel]
    exact (re_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm G Z).trans
      (mul_le_of_le_one_left (matrixNuclearNorm_nonneg Z) hG)

/-- **Subdifferential optimality characterization** (`0 < ν`). -/
theorem mem_rclikeNuclearNormSubdiff_iff_eq_rclikeSVT {ν : ℝ} (hν : 0 < ν)
    (Y X₀ : Matrix m n 𝕜) :
    (ν⁻¹ : ℝ) • (Y - X₀) ∈ rclikeNuclearNormSubdiff X₀ ↔ X₀ = rclikeSVT ν Y := by
  rw [← subgradient_ineq_iff_eq_rclikeSVT hν.le Y X₀, mem_rclikeNuclearNormSubdiff_iff]
  refine forall_congr' fun Z ↦ ?_
  rw [show RCLike.re ((((ν⁻¹ : ℝ) • (Y - X₀))ᴴ) * (Z - X₀)).trace =
      ν⁻¹ * RCLike.re ((Y - X₀)ᴴ * (Z - X₀)).trace by
    rw [real_smul_eq_coe_smul, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      RCLike.star_def, RCLike.conj_ofReal, RCLike.re_ofReal_mul]]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_left h hν.le
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul] at hm
  · have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hν.le)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hν.ne', one_mul] at hm

/-- **Subdifferential inclusion** (`0 < ν`). -/
theorem sub_rclikeSVT_mem_smul_rclikeNuclearNormSubdiff {ν : ℝ} (hν : 0 < ν) (Y : Matrix m n 𝕜) :
    (ν⁻¹ : ℝ) • (Y - rclikeSVT ν Y) ∈ rclikeNuclearNormSubdiff (rclikeSVT ν Y) :=
  (mem_rclikeNuclearNormSubdiff_iff_eq_rclikeSVT hν Y (rclikeSVT ν Y)).mpr rfl

/-- The complex nuclear norm subdifferential is nonempty at every matrix `X`. -/
theorem rclikeNuclearNormSubdiff_nonempty (X : Matrix m n 𝕜) :
    (rclikeNuclearNormSubdiff X).Nonempty := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_isometric_svd_rclike X
  refine ⟨U * Vᴴ, mem_rclikeNuclearNormSubdiff_iff_opNorm_le_one_and_re_trace_eq.mpr ⟨?_, ?_⟩⟩
  · open scoped Matrix.Norms.L2Operator in
    simpa [diagonal_one, Matrix.mul_one] using l2_opNorm_mul_diagonal_mul_conjTranspose_le
      hU hV zero_le_one (d := fun _ ↦ 1) (fun _ ↦ by norm_num)
  · rw [matrixNuclearNorm_of_svd hU hV hσ hX, hX]
    simpa [diagonal_one, Matrix.mul_one, one_mul] using
      re_trace_conjTranspose_mul_svd_eq_sum hU hV (fun _ ↦ 1) σ

/-- **Monotonicity of the shrinkage residual** over `𝕜`. -/
theorem re_trace_conjTranspose_sub_rclikeSVT_nonneg (ν : ℝ) (Y₁ Y₂ : Matrix m n 𝕜) :
    0 ≤ RCLike.re (((Y₁ - rclikeSVT ν Y₁) - (Y₂ - rclikeSVT ν Y₂))ᴴ *
      (rclikeSVT ν Y₁ - rclikeSVT ν Y₂)).trace := by
  rcases le_total ν 0 with hν | hν
  · rw [rclikeSVT_eq_self_of_nonpos hν Y₁, rclikeSVT_eq_self_of_nonpos hν Y₂,
      sub_self, sub_self, sub_self, conjTranspose_zero, Matrix.zero_mul, trace_zero, map_zero]
  · set S₁ := rclikeSVT ν Y₁; set S₂ := rclikeSVT ν Y₂
    have h1 := subgradient_ineq_rclikeSVT hν Y₁ S₂; have h2 := subgradient_ineq_rclikeSVT hν Y₂ S₁
    have hlin : RCLike.re (((Y₁ - S₁) - (Y₂ - S₂))ᴴ * (S₁ - S₂)).trace =
        -(RCLike.re ((Y₁ - S₁)ᴴ * (S₂ - S₁)).trace +
          RCLike.re ((Y₂ - S₂)ᴴ * (S₁ - S₂)).trace) := by
      rw [conjTranspose_sub, Matrix.sub_mul, trace_sub, map_sub,
        show RCLike.re ((Y₁ - S₁)ᴴ * (S₂ - S₁)).trace =
            -RCLike.re ((Y₁ - S₁)ᴴ * (S₁ - S₂)).trace by
          rw [show S₂ - S₁ = -(S₁ - S₂) by abel, Matrix.mul_neg, trace_neg, map_neg]]; ring
    linarith

/-- **Firm non-expansiveness** of `Matrix.rclikeSVT`. -/
theorem firmly_nonexpansive_rclikeSVT (ν : ℝ) (Y₁ Y₂ : Matrix m n 𝕜) :
    matrixFrobNorm (rclikeSVT ν Y₁ - rclikeSVT ν Y₂) ^ 2 +
        matrixFrobNorm ((Y₁ - rclikeSVT ν Y₁) - (Y₂ - rclikeSVT ν Y₂)) ^ 2 ≤
      matrixFrobNorm (Y₁ - Y₂) ^ 2 := by
  set S₁ := rclikeSVT ν Y₁; set S₂ := rclikeSVT ν Y₂
  have hid := sq_matrixFrobNorm_add_eq (S₁ - S₂) ((Y₁ - S₁) - (Y₂ - S₂))
  rw [show (S₁ - S₂) + ((Y₁ - S₁) - (Y₂ - S₂)) = Y₁ - Y₂ by abel,
    re_trace_conjTranspose_symm (S₁ - S₂)] at hid
  linarith [re_trace_conjTranspose_sub_rclikeSVT_nonneg ν Y₁ Y₂]

/-- **Frobenius non-expansiveness** (`1`-Lipschitz property) of `Matrix.rclikeSVT`. -/
theorem matrixFrobNorm_rclikeSVT_sub_le (ν : ℝ) (Y₁ Y₂ : Matrix m n 𝕜) :
    matrixFrobNorm (rclikeSVT ν Y₁ - rclikeSVT ν Y₂) ≤ matrixFrobNorm (Y₁ - Y₂) := by
  rw [← sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)]
  have hfirm := firmly_nonexpansive_rclikeSVT ν Y₁ Y₂
  linarith [sq_nonneg (matrixFrobNorm ((Y₁ - rclikeSVT ν Y₁) - (Y₂ - rclikeSVT ν Y₂)))]

/-- Continuity of `Matrix.rclikeSVT ν` on `Matrix m n 𝕜` for every `ν : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_rclikeSVT (ν : ℝ) : Continuous (rclikeSVT ν : Matrix m n 𝕜 → Matrix m n 𝕜) := by
  open scoped Matrix.Norms.Frobenius in
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun Y₁ Y₂ ↦ ?_).continuous
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← matrixFrobNorm_eq_frobenius_norm]
  exact matrixFrobNorm_rclikeSVT_sub_le ν Y₁ Y₂

end ProximalAndSubdiff

/-! ### 4. Concrete `Fin 2` Complex Matrix Witnesses -/

section Witnesses

private lemma matrixFrobNorm_sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixFrobNorm A ^ 2 = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

/-- Concrete `Fin 2` complex diagonal witness: `rclikeSVT 1` shrinks `diag(3i, 1/2)` to
`diag(2i, 0)`, commutes with `map star`, reduces norms, and attains proximal/subdiff optimality. -/
theorem rclikeSVT_diag_complex_fin_two :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![3 * Complex.I, (1 / 2 : ℂ)]
    let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2 * Complex.I, (0 : ℂ)]
    rclikeSVT 1 Y = S ∧ rclikeSVT 1 (Y.map star) = S.map star ∧
      matrixNuclearNorm Y = 7 / 2 ∧ matrixNuclearNorm S = 2 ∧
      matrixFrobNorm S < matrixFrobNorm Y ∧
      rclikeNuclearProxObj 1 Y S < rclikeNuclearProxObj 1 Y Y ∧
      IsMinOn (rclikeNuclearProxObj 1 Y) Set.univ S ∧
      ((1 : ℝ)⁻¹ : ℝ) • (Y - S) ∈ rclikeNuclearNormSubdiff S := by
  intro Y S
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 1]
  let σ : Fin 2 → ℝ := ![3, (1 / 2 : ℝ)]
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ : ∀ i : Fin 2, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hY : Y = U * diagonal (fun i ↦ (σ i : ℂ)) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, U, σ, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
  have hsh : nonnegVecShrinkage 1 σ = ![2, 0] := by
    ext k; fin_cases k <;> norm_num [σ, nonnegVecShrinkage_apply]
  have hS : rclikeSVT 1 Y = S := by
    rw [rclikeSVT_eq_of_svd hU (by simp) hσ hY zero_le_one, hsh]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, U, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
  have hnnY : matrixNuclearNorm Y = 7 / 2 := by
    rw [matrixNuclearNorm_of_svd hU (by simp) hσ hY, Fin.sum_univ_two]; norm_num [σ]
  have hnnS : matrixNuclearNorm S = 2 := by
    rw [← hS, matrixNuclearNorm_rclikeSVT_eq_of_svd hU (by simp) hσ hY zero_le_one,
      Fin.sum_univ_two, hsh]; norm_num
  have hnorm : matrixFrobNorm S < matrixFrobNorm Y := by
    have hsq : matrixFrobNorm S ^ 2 < matrixFrobNorm Y ^ 2 := by
      rw [matrixFrobNorm_sq_fin_two, matrixFrobNorm_sq_fin_two]; norm_num [S, Y]
    exact (sq_lt_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp hsq
  have hprox : rclikeNuclearProxObj 1 Y S < rclikeNuclearProxObj 1 Y Y := by
    have hgap := rclikeNuclearProxObj_gap_rclikeSVT (ν := 1) zero_le_one Y Y; rw [hS] at hgap
    have hpos : 0 < matrixFrobNorm (Y - S) ^ 2 := by
      rw [matrixFrobNorm_sq_fin_two]; simp only [Matrix.sub_apply, Y, S, diagonal_apply_eq,
        diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, sub_self,
        norm_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (3 : ℂ) * Complex.I - 2 * Complex.I = Complex.I by ring, Complex.norm_I]; norm_num
    linarith
  refine ⟨hS, ?_, hnnY, hnnS, hnorm, hprox, ?_, ?_⟩
  · rw [rclikeSVT_map_star, hS]
  · rw [← hS]; exact isMinOn_rclikeNuclearProxObj_rclikeSVT zero_le_one Y
  · rw [← hS]; exact sub_rclikeSVT_mem_smul_rclikeNuclearNormSubdiff zero_lt_one Y

/-- Concrete non-diagonal rank-`1` complex `Fin 2` witness with non-real entries. -/
theorem rclikeSVT_rank_one_complex_fin_two :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3 * Complex.I, 0], ![4, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(9 / 5 : ℂ) * Complex.I, 0], ![(12 / 5 : ℂ), 0]]
    Y.map star ≠ Y ∧ rclikeSVT 2 Y = S ∧ rclikeSVT 2 (Y.map star) = S.map star ∧
      matrixNuclearNorm Y = 5 ∧ matrixNuclearNorm S = 3 ∧ rclikeSVT 6 Y = 0 := by
  intro Y S
  let U : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of ![![(3 / 5 : ℂ) * Complex.I], ![(4 / 5 : ℂ)]]
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let σ : Fin 1 → ℝ := fun _ ↦ 5
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    apply Complex.ext <;>
      simp only [U, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.star_def, map_mul, map_div₀, map_ofNat, Complex.conj_I,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im] <;>
      norm_num
  have hV : Vᴴ * V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ0 : ∀ k : Fin 1, 0 ≤ σ k := fun _ ↦ by norm_num [σ]
  have hY : Y = U * diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, U, V, σ, Matrix.mul_apply]; ring_nf
  have hS : rclikeSVT 2 Y = S := by
    rw [rclikeSVT_eq_of_svd hU hV hσ0 hY (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [S, U, V, σ, nonnegVecShrinkage_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fin.default_eq_zero, Fin.isValue, conjTranspose_apply, Matrix.of_apply]; norm_num; ring
    all_goals simp only [S, U, V, σ, nonnegVecShrinkage_apply, Matrix.mul_apply, Fintype.sum_unique,
      Fin.default_eq_zero, Fin.isValue, conjTranspose_apply, Matrix.of_apply]; norm_num
  have h0 : rclikeSVT 6 Y = 0 := by
    rw [rclikeSVT_eq_of_svd hU hV hσ0 hY (by norm_num)]
    ext i j; simp only [Matrix.zero_apply, Matrix.mul_apply, Fintype.sum_unique,
      Fin.default_eq_zero, conjTranspose_apply, V, U, σ, nonnegVecShrinkage_apply]; norm_num
  refine ⟨fun h ↦ ?_, hS, ?_, ?_, ?_, h0⟩
  · have him := congrArg Complex.im (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h)
    simp [Y] at him; norm_num at him
  · rw [rclikeSVT_map_star, hS]
  · rw [matrixNuclearNorm_of_svd hU hV hσ0 hY]; norm_num [σ]
  · rw [← hS, matrixNuclearNorm_rclikeSVT_eq_of_svd hU hV hσ0 hY (by norm_num)]
    simp only [Fintype.sum_unique, nonnegVecShrinkage_apply, σ]; norm_num

end Witnesses

end Matrix

end
