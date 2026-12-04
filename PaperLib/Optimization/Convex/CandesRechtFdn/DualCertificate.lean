module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.MatrixCompletion.Basic

import Mathlib.Tactic

public section

/-!
# Matrix Incoherence, Subdifferential of Nuclear Norm, and Dual Certificates

This module develops the convex-analytic geometry of the matrix nuclear norm on finite-dimensional
real matrices:

1. **Tangent and normal projections** `tangentProj` and `normalProj` associated with orthonormal
   factors `(U, V)` of a compact singular value decomposition.
2. **Subdifferential characterization and pinching inequality** for `Matrix.nuclearNorm`.
3. **Matrix incoherence** `matrixIncoherence` and its canonical bounds, including the Frobenius
   norm bound on projections of standard basis matrices onto the tangent space.
4. **Deterministic dual-certificate criteria** (both exact strict and approximate dual
   certificates) guaranteeing unique exact recovery via nuclear norm minimization.
-/

namespace PaperLib.Optimization.Convex.CandesRechtFdn.DualCertificate

open scoped Matrix Matrix.Norms.L2Operator

section TangentNormal

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq R]

/-- The orthogonal projection onto the tangent space `T` spanned by matrices whose column space
lies in `col(U)` or whose row space lies in `col(V)`. -/
@[expose]
def tangentProj (U : Matrix I R ℝ) (V : Matrix J R ℝ) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  U * Uᵀ * X + X * V * Vᵀ - U * Uᵀ * X * V * Vᵀ

/-- The orthogonal projection onto the normal space `T⊥`, sending `X` to
`(I - U Uᵀ) X (I - V Vᵀ)`. -/
@[expose]
def normalProj (U : Matrix I R ℝ) (V : Matrix J R ℝ) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  (1 - U * Uᵀ) * X * (1 - V * Vᵀ)

omit [DecidableEq R] in
/-- Every matrix decomposes as the sum of its tangent and normal projections. -/
lemma tangentProj_add_normalProj (U : Matrix I R ℝ) (V : Matrix J R ℝ) (X : Matrix I J ℝ) :
    tangentProj U V X + normalProj U V X = X := by
  simp only [tangentProj, normalProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

omit [DecidableEq I] [DecidableEq J] in
/-- The tangent projection is idempotent when `U` and `V` have orthonormal columns. -/
lemma tangentProj_idempotent {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix I J ℝ) :
    tangentProj U V (tangentProj U V X) = tangentProj U V X := by
  simp only [tangentProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]
  have h1 : ∀ (Y : Matrix I J ℝ), Uᵀ * (U * (Uᵀ * Y)) = Uᵀ * Y := by
    intro Y
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have h2 : Vᵀ * (V * Vᵀ) = Vᵀ := by
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
  simp only [h1, h2]
  abel

/-- The normal projection is idempotent when `U` and `V` have orthonormal columns. -/
lemma normalProj_idempotent {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix I J ℝ) :
    normalProj U V (normalProj U V X) = normalProj U V X := by
  have hPU : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    have h1 : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1, sub_self,
      sub_zero]
  have hPV : (1 - V * Vᵀ) * (1 - V * Vᵀ) = 1 - V * Vᵀ := by
    have h1 : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1, sub_self,
      sub_zero]
  calc normalProj U V (normalProj U V X)
      = ((1 - U * Uᵀ) * (1 - U * Uᵀ)) * X * ((1 - V * Vᵀ) * (1 - V * Vᵀ)) := by
          simp only [normalProj, Matrix.mul_assoc]
    _ = (1 - U * Uᵀ) * X * (1 - V * Vᵀ) := by rw [hPU, hPV]
    _ = normalProj U V X := rfl

/-- The composition `normalProj ∘ tangentProj` vanishes. -/
lemma normalProj_tangentProj {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix I J ℝ) :
    normalProj U V (tangentProj U V X) = 0 := by
  have h1 : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  have h2 : Vᵀ * (1 - V * Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  unfold normalProj tangentProj
  calc
    (1 - U * Uᵀ) * (U * Uᵀ * X + X * V * Vᵀ - U * Uᵀ * X * V * Vᵀ) * (1 - V * Vᵀ)
      = (1 - U * Uᵀ) * (U * Uᵀ * X) * (1 - V * Vᵀ)
        + (1 - U * Uᵀ) * (X * V * Vᵀ) * (1 - V * Vᵀ)
        - (1 - U * Uᵀ) * (U * Uᵀ * X * V * Vᵀ) * (1 - V * Vᵀ) := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
          abel
    _ = 0 + 0 - 0 := by
          congr 1
          · congr 1
            · simp only [← Matrix.mul_assoc, h1, Matrix.zero_mul]
            · simp only [Matrix.mul_assoc, h2, Matrix.mul_zero]
          · simp only [← Matrix.mul_assoc, h1, Matrix.zero_mul]
    _ = 0 := by simp

/-- The composition `tangentProj ∘ normalProj` vanishes. -/
lemma tangentProj_normalProj {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix I J ℝ) :
    tangentProj U V (normalProj U V X) = 0 := by
  have h := tangentProj_add_normalProj U V (normalProj U V X)
  rw [normalProj_idempotent hU hV X] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- A matrix is fixed by `normalProj U V` if and only if its columns are orthogonal to `U`
and its rows are orthogonal to `V`. -/
lemma normalProj_eq_self_iff {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (W : Matrix I J ℝ) :
    normalProj U V W = W ↔ Uᵀ * W = 0 ∧ W * V = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · calc
        Uᵀ * W = Uᵀ * normalProj U V W := by rw [h]
        _ = (Uᵀ * (1 - U * Uᵀ)) * W * (1 - V * Vᵀ) := by
          simp only [normalProj, Matrix.mul_assoc]
        _ = (Uᵀ - (Uᵀ * U) * Uᵀ) * W * (1 - V * Vᵀ) := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = 0 := by
          rw [hU, Matrix.one_mul, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    · calc
        W * V = normalProj U V W * V := by rw [h]
        _ = (1 - U * Uᵀ) * W * ((1 - V * Vᵀ) * V) := by
          simp only [normalProj, Matrix.mul_assoc]
        _ = (1 - U * Uᵀ) * W * (V - V * (Vᵀ * V)) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by
          rw [hV, Matrix.mul_one, sub_self, Matrix.mul_zero]
  · rintro ⟨hUW, hWV⟩
    calc
      normalProj U V W = (W - U * (Uᵀ * W)) * (1 - V * Vᵀ) := by
        simp only [normalProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = W * (1 - V * Vᵀ) := by
        rw [hUW, Matrix.mul_zero, sub_zero]
      _ = W - (W * V) * Vᵀ := by
        simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = W := by
        rw [hWV, Matrix.zero_mul, sub_zero]

omit [DecidableEq R] in
/-- The normal projection is self-adjoint with respect to the Frobenius inner product. -/
lemma trace_transpose_mul_normalProj (U : Matrix I R ℝ) (V : Matrix J R ℝ)
    (X Y : Matrix I J ℝ) :
    ((normalProj U V X)ᵀ * Y).trace = (Xᵀ * normalProj U V Y).trace := by
  simp only [normalProj, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] [DecidableEq R] in
/-- The tangent projection is self-adjoint with respect to the Frobenius inner product. -/
lemma trace_transpose_mul_tangentProj (U : Matrix I R ℝ) (V : Matrix J R ℝ)
    (X Y : Matrix I J ℝ) :
    ((tangentProj U V X)ᵀ * Y).trace = (Xᵀ * tangentProj U V Y).trace := by
  classical
  have hX : tangentProj U V X = X - normalProj U V X :=
    eq_sub_of_add_eq (tangentProj_add_normalProj U V X)
  have hY : tangentProj U V Y = Y - normalProj U V Y :=
    eq_sub_of_add_eq (tangentProj_add_normalProj U V Y)
  rw [hX, hY]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    trace_transpose_mul_normalProj]

/-- Complementary orthogonal projections `I - U Uᵀ` are contractive in the spectral norm. -/
lemma opNorm_one_sub_mul_transpose_le_one {U : Matrix I R ℝ} (hU : Uᵀ * U = 1) :
    ‖(1 : Matrix I I ℝ) - U * Uᵀ‖ ≤ 1 := by
  set P : Matrix I I ℝ := 1 - U * Uᵀ
  have hP : Pᵀ * P = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]
    abel
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul]
  change ‖P.toEuclideanLin x‖ ≤ ‖x‖
  have hmul : (P.toEuclideanLin x).ofLp = P *ᵥ x.ofLp := by
    simp [Matrix.toEuclideanLin]
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 = inner ℝ x (P.toEuclideanLin x) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hmul]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP]
  have hcs : inner ℝ x (P.toEuclideanLin x) ≤ ‖x‖ * ‖P.toEuclideanLin x‖ :=
    real_inner_le_norm x (P.toEuclideanLin x)
  nlinarith [norm_nonneg x, norm_nonneg (P.toEuclideanLin x)]

/-- The normal projection does not increase the spectral norm. -/
lemma opNorm_normalProj_le {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix I J ℝ) :
    ‖normalProj U V X‖ ≤ ‖X‖ := by
  rw [normalProj]
  calc
    ‖(1 - U * Uᵀ) * X * (1 - V * Vᵀ)‖
      ≤ ‖(1 - U * Uᵀ) * X‖ * ‖1 - V * Vᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖1 - U * Uᵀ‖ * ‖X‖) * ‖1 - V * Vᵀ‖ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖X‖) * 1 := by
      gcongr
      · exact opNorm_one_sub_mul_transpose_le_one hU
      · exact opNorm_one_sub_mul_transpose_le_one hV
    _ = ‖X‖ := by ring

end TangentNormal

section Subdifferential

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq R]

/-- Subdifferential characterization of the nuclear norm in terms of tangent and normal
projections: `G ∈ ∂‖M‖_*` if and only if `P_T(G) = U Vᵀ` and `‖P_{T⊥}(G)‖ ≤ 1`. -/
theorem mem_nuclearNormSubdiff_iff_tangentProj_normalProj
    {U : Matrix I R ℝ} {V : Matrix J R ℝ} {σ : R → ℝ} {M G : Matrix I J ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k)
    (hM : M = U * Matrix.diagonal σ * Vᵀ) :
    G ∈ Matrix.nuclearNormSubdiff M ↔
      tangentProj U V G = U * Vᵀ ∧ ‖normalProj U V G‖ ≤ 1 := by
  rw [Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hM]
  constructor
  · rintro ⟨W, hW⟩
    rw [Matrix.isNuclearSubgradWitness_iff] at hW
    have ⟨hG, hUW, hWV, hWnorm⟩ :
        G = U * Vᵀ + W ∧ Uᵀ * W = 0 ∧ W * V = 0 ∧ ‖W‖ ≤ 1 := by tauto
    have hNW : normalProj U V W = W :=
      (normalProj_eq_self_iff hU hV W).2 ⟨hUW, hWV⟩
    have hNUV : normalProj U V (U * Vᵀ) = 0 := by
      have h1 : (1 - U * Uᵀ) * (U * Vᵀ) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Vᵀ, hU,
          Matrix.one_mul, sub_self]
      rw [normalProj, h1, Matrix.zero_mul]
    have hNG : normalProj U V G = W := by
      rw [hG]
      have hadd : normalProj U V (U * Vᵀ + W) =
          normalProj U V (U * Vᵀ) + normalProj U V W := by
        simp only [normalProj, Matrix.mul_add, Matrix.add_mul]
      rw [hadd, hNUV, zero_add, hNW]
    refine ⟨?_, by rwa [hNG]⟩
    have hsum : tangentProj U V G + W = U * Vᵀ + W := by
      calc tangentProj U V G + W
          = tangentProj U V G + normalProj U V G := by rw [hNG]
        _ = G := tangentProj_add_normalProj U V G
        _ = U * Vᵀ + W := hG
    exact add_right_cancel hsum
  · rintro ⟨hT, hN⟩
    refine ⟨normalProj U V G, ?_⟩
    rw [Matrix.isNuclearSubgradWitness_iff]
    have hG : G = U * Vᵀ + normalProj U V G := by
      rw [← hT, tangentProj_add_normalProj]
    have hOrth : Uᵀ * normalProj U V G = 0 ∧ normalProj U V G * V = 0 :=
      (normalProj_eq_self_iff hU hV (normalProj U V G)).1 (normalProj_idempotent hU hV G)
    tauto

/-- For every perturbation `H`, there exists a normal-space contraction `W` achieving
`⟨W, P_{T⊥}(H)⟩ = ‖P_{T⊥}(H)‖_*`. -/
lemma exists_normal_subgrad_attaining_nuclearNorm
    {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (H : Matrix I J ℝ) :
    ∃ W : Matrix I J ℝ, Uᵀ * W = 0 ∧ W * V = 0 ∧ ‖W‖ ≤ 1 ∧
      (Wᵀ * normalProj U V H).trace = Matrix.nuclearNorm (normalProj U V H) := by
  obtain ⟨G, hG⟩ := Matrix.nuclearNormSubdiff_nonempty (normalProj U V H)
  obtain ⟨hG_norm, hG_trace⟩ := Matrix.mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mp hG
  have hW := (normalProj_eq_self_iff hU hV (normalProj U V G)).mp (normalProj_idempotent hU hV G)
  refine ⟨normalProj U V G, hW.1, hW.2, (opNorm_normalProj_le hU hV G).trans hG_norm, ?_⟩
  rw [trace_transpose_mul_normalProj, normalProj_idempotent hU hV H, hG_trace]

/-- Fundamental lower bound for the nuclear norm under additive perturbations:
`‖M + H‖_* ≥ ‖M‖_* + ⟨U Vᵀ, H⟩ + ‖P_{T⊥}(H)‖_*`. -/
theorem nuclearNorm_add_ge_tangent_add_normal
    {U : Matrix I R ℝ} {V : Matrix J R ℝ} {σ : R → ℝ} {M : Matrix I J ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k)
    (hM : M = U * Matrix.diagonal σ * Vᵀ) (H : Matrix I J ℝ) :
    Matrix.nuclearNorm M + ((U * Vᵀ)ᵀ * H).trace + Matrix.nuclearNorm (normalProj U V H) ≤
      Matrix.nuclearNorm (M + H) := by
  obtain ⟨W, hUW, hWV, hWnorm, hWtrace⟩ := exists_normal_subgrad_attaining_nuclearNorm hU hV H
  have hW_normal : normalProj U V W = W := (normalProj_eq_self_iff hU hV W).2 ⟨hUW, hWV⟩
  have hG : U * Vᵀ + W ∈ Matrix.nuclearNormSubdiff M := by
    rw [mem_nuclearNormSubdiff_iff_tangentProj_normalProj hU hV hσ hM]
    constructor
    · have hWV' : W * (V * Vᵀ) = 0 := by rw [← Matrix.mul_assoc, hWV, Matrix.zero_mul]
      simp only [tangentProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hUW, hWV',
        Matrix.mul_zero, add_zero]
      have h1 : U * (Uᵀ * (U * Vᵀ)) = U * Vᵀ := by
        rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
      have h2 : U * (Vᵀ * (V * Vᵀ)) = U * Vᵀ := by
        rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
      rw [h1, h2, h1]
      abel
    · have hnorm : normalProj U V (U * Vᵀ + W) = W := by
        calc normalProj U V (U * Vᵀ + W)
            = normalProj U V (U * Vᵀ) + normalProj U V W := by
              simp only [normalProj, Matrix.mul_add, Matrix.add_mul]
          _ = 0 + W := by
              rw [hW_normal]
              congr 1
              simp only [normalProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, sub_self]
          _ = W := zero_add W
      rw [hnorm]
      exact hWnorm
  have hineq := (Matrix.mem_nuclearNormSubdiff_iff.mp hG) (M + H)
  rw [add_sub_cancel_left] at hineq
  have htr : ((U * Vᵀ + W)ᵀ * H).trace =
      ((U * Vᵀ)ᵀ * H).trace + Matrix.nuclearNorm (normalProj U V H) := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    congr 1
    calc (Wᵀ * H).trace
        = ((normalProj U V W)ᵀ * H).trace := by rw [hW_normal]
      _ = (Wᵀ * normalProj U V H).trace := trace_transpose_mul_normalProj U V W H
      _ = Matrix.nuclearNorm (normalProj U V H) := hWtrace
  linarith

end Subdifferential

section FrobeniusNorm

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The Frobenius norm `‖X‖_F = √(tr(Xᵀ X))`. -/
noncomputable def frobNorm (X : Matrix I J ℝ) : ℝ :=
  Real.sqrt ((Xᵀ * X).trace)

/-- The Frobenius norm is nonnegative. -/
lemma frobNorm_nonneg (X : Matrix I J ℝ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

/-- The square of the Frobenius norm equals `tr(Xᵀ X)`. -/
lemma frobNorm_sq (X : Matrix I J ℝ) : frobNorm X ^ 2 = (Xᵀ * X).trace := by
  rw [frobNorm]
  apply Real.sq_sqrt
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg (X i j)

/-- The Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp]
lemma frobNorm_eq_zero_iff (X : Matrix I J ℝ) : frobNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have htr : (Xᵀ * X).trace = 0 := by
      rw [← frobNorm_sq, h]
      norm_num
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at htr
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg (fun i _ => mul_self_nonneg (X i j)))] at htr
    ext i j
    have hj := htr j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (X i j))] at hj
    exact mul_self_eq_zero.mp (hj i (Finset.mem_univ i))
  · rintro rfl
    simp [frobNorm]

/-- Cauchy–Schwarz inequality for the Frobenius inner product and Frobenius norm. -/
lemma abs_trace_transpose_mul_le_frobNorm (A B : Matrix I J ℝ) :
    |(Aᵀ * B).trace| ≤ frobNorm A * frobNorm B := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
  rw [mul_pow, frobNorm_sq, frobNorm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (J × I))
    (fun p => A p.2 p.1) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at h
  exact h

variable [DecidableEq J]

/-- The Frobenius norm is bounded above by the nuclear norm. -/
lemma frobNorm_le_nuclearNorm (X : Matrix I J ℝ) :
    frobNorm X ≤ Matrix.nuclearNorm X := by
  classical
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := Matrix.exists_compactSVD_pos X
  have h1 := nuclearNorm_add_ge_tangent_add_normal hU hV hσ hX X
  have h2 := Matrix.nuclearNorm_add_le X X
  have h3 := Matrix.nuclearNorm_nonneg (normalProj U V X)
  have htr1 : ((U * Vᵀ)ᵀ * X).trace = ∑ i, σ i := by
    calc ((U * Vᵀ)ᵀ * X).trace
        = ((U * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace :=
          congrArg (fun M => ((U * Vᵀ)ᵀ * M).trace) hX
      _ = (V * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (V * Matrix.diagonal σ * Vᵀ).trace := by rw [hU, Matrix.mul_one]
      _ = (Vᵀ * (V * Matrix.diagonal σ)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((Vᵀ * V) * Matrix.diagonal σ).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal σ).trace := by rw [hV, Matrix.one_mul]
      _ = ∑ i, σ i := Matrix.trace_diagonal σ
  have htr2 : (Xᵀ * X).trace = ∑ i, σ i ^ 2 := by
    calc (Xᵀ * X).trace
        = ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace :=
          congrArg (fun M => (Mᵀ * M).trace) hX
      _ = (V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (V * Matrix.diagonal σ * Matrix.diagonal σ * Vᵀ).trace := by
          rw [hU, Matrix.mul_one]
      _ = (Vᵀ * (V * Matrix.diagonal σ * Matrix.diagonal σ)).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((Vᵀ * V) * (Matrix.diagonal σ * Matrix.diagonal σ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => σ i * σ i)).trace := by
          rw [hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = ∑ i, σ i ^ 2 := by
          rw [Matrix.trace_diagonal]
          simp only [sq]
  have hsq : ∑ i, σ i ^ 2 ≤ (∑ i, σ i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => (hσ j).le) (Finset.mem_univ i)) (hσ i).le
  calc frobNorm X
      = Real.sqrt (∑ i, σ i ^ 2) := by rw [frobNorm, htr2]
    _ ≤ Real.sqrt ((∑ i, σ i) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i, σ i := Real.sqrt_sq (Finset.sum_nonneg fun i _ => (hσ i).le)
    _ ≤ X.nuclearNorm := by linarith

end FrobeniusNorm

section Incoherence

variable {n₁ n₂ r : ℕ}

/-- The optimal subspace incoherence parameter `μ₀(M)` of a matrix `M`, defined as the infimum
of all valid subspace coherence bounds for `M` at its rank. -/
noncomputable def matrixIncoherence (M : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  sInf {μ : ℝ | M.HasSubspaceCoherence M.rank μ}

/-- Every nonzero matrix attains its own subspace incoherence parameter `μ₀(M)`. -/
theorem hasSubspaceCoherence_matrixIncoherence (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hr : 1 ≤ M.rank) :
    M.HasSubspaceCoherence M.rank (matrixIncoherence M) := by
  obtain ⟨U, σ, V, hsvd⟩ := Matrix.exists_isPosCompactSVD M
  have hr_pos : (0 : ℝ) < (M.rank : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : {μ : ℝ | M.HasSubspaceCoherence M.rank μ}.Nonempty := by
    refine ⟨(∑ i : Fin n₁, |(n₁ : ℝ) * (U * Uᵀ) i i| +
        ∑ j : Fin n₂, |(n₂ : ℝ) * (V * Vᵀ) j j|) / (M.rank : ℝ), ?_⟩
    rw [Set.mem_ofPred_eq, hsvd.hasSubspaceCoherence_iff]
    refine ⟨by positivity, fun i => ?_, fun j => ?_⟩
    · rw [div_mul_cancel₀ _ hr_pos.ne']
      calc (n₁ : ℝ) * (U * Uᵀ) i i
          ≤ |(n₁ : ℝ) * (U * Uᵀ) i i| := le_abs_self _
        _ ≤ ∑ i' : Fin n₁, |(n₁ : ℝ) * (U * Uᵀ) i' i'| :=
            Finset.single_le_sum (fun i' _ => abs_nonneg ((n₁ : ℝ) * (U * Uᵀ) i' i'))
              (Finset.mem_univ i)
        _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · rw [div_mul_cancel₀ _ hr_pos.ne']
      calc (n₂ : ℝ) * (V * Vᵀ) j j
          ≤ |(n₂ : ℝ) * (V * Vᵀ) j j| := le_abs_self _
        _ ≤ ∑ j' : Fin n₂, |(n₂ : ℝ) * (V * Vᵀ) j' j'| :=
            Finset.single_le_sum (fun j' _ => abs_nonneg ((n₂ : ℝ) * (V * Vᵀ) j' j'))
              (Finset.mem_univ j)
        _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [matrixIncoherence, hsvd.hasSubspaceCoherence_iff]
  refine ⟨le_csInf hne fun μ hμ => (hsvd.hasSubspaceCoherence_iff.mp hμ).1,
    fun i => ?_, fun j => ?_⟩
  · rw [← div_le_iff₀ hr_pos]
    exact le_csInf hne fun μ hμ =>
      (div_le_iff₀ hr_pos).mpr ((hsvd.hasSubspaceCoherence_iff.mp hμ).2.1 i)
  · rw [← div_le_iff₀ hr_pos]
    exact le_csInf hne fun μ hμ =>
      (div_le_iff₀ hr_pos).mpr ((hsvd.hasSubspaceCoherence_iff.mp hμ).2.2 j)

/-- The incoherence parameter of a nonzero matrix is at least `1`. -/
theorem one_le_matrixIncoherence (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hn₁ : 1 ≤ n₁) (hr : 1 ≤ M.rank) :
    1 ≤ matrixIncoherence M := (hasSubspaceCoherence_matrixIncoherence M hr).one_le hn₁ hr

/-- The incoherence parameter of a matrix of rank `r ≥ 1` is at most `max(n₁, n₂) / r`. -/
theorem matrixIncoherence_le_max_div_rank (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hr : 1 ≤ M.rank) :
    matrixIncoherence M ≤ (max n₁ n₂ : ℝ) / (M.rank : ℝ) := by
  have hn₁ : 1 ≤ n₁ := by
    by_contra h
    push Not at h
    have h0 : n₁ = 0 := by omega
    subst h0
    have hM : M = 0 := Subsingleton.elim _ _
    simp [hM] at hr
  have hbdd : BddBelow {μ : ℝ | M.HasSubspaceCoherence M.rank μ} := by
    by_contra h
    have h0 : matrixIncoherence M = 0 := Real.sInf_of_not_bddBelow h
    have h1 : 1 ≤ matrixIncoherence M := one_le_matrixIncoherence M hn₁ hr
    linarith
  exact csInf_le hbdd (Matrix.hasSubspaceCoherence_max_div_rank M hr rfl)

/-- Characterization of upper bounds on `matrixIncoherence M` via `HasSubspaceCoherence`. -/
theorem matrixIncoherence_le_iff (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hr : 1 ≤ M.rank) (μ : ℝ) :
    matrixIncoherence M ≤ μ ↔ M.HasSubspaceCoherence M.rank μ := by
  constructor
  · intro h
    exact (hasSubspaceCoherence_matrixIncoherence M hr).mono h
  · intro h
    refine csInf_le ⟨0, fun μ' hμ' => ?_⟩ h
    exact ((Matrix.hasSubspaceCoherence_iff M M.rank μ').mp hμ').1

/-- Incoherence bound on the Frobenius norm squared of the tangent-space projection of a
standard basis matrix `E_{ij}`:
`‖P_T(E_{ij})‖_F² ≤ μ₀ r (1 / n₁ + 1 / n₂)`. -/
theorem frobNorm_sq_tangentProj_single_le
    {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ}
    (hsvd : Matrix.IsPosCompactSVD U σ V M) (hμ : M.HasSubspaceCoherence r μ₀)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (i : Fin n₁) (j : Fin n₂) :
    frobNorm (tangentProj U V (Matrix.single i j (1 : ℝ))) ^ 2 ≤
      μ₀ * (r : ℝ) * (1 / (n₁ : ℝ) + 1 / (n₂ : ℝ)) := by
  obtain ⟨hU, hV, _, _⟩ := (Matrix.isPosCompactSVD_iff U σ V M).mp hsvd
  obtain ⟨_, hUi, hVj⟩ := hsvd.hasSubspaceCoherence_iff.mp hμ
  set E : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i j (1 : ℝ)
  have hsq : frobNorm (tangentProj U V E) ^ 2 = (Eᵀ * tangentProj U V E).trace := by
    rw [frobNorm_sq, trace_transpose_mul_tangentProj, tangentProj_idempotent hU hV]
  have htr : (Eᵀ * tangentProj U V E).trace = tangentProj U V E i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, E,
      Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro l _
      simp [Ne.symm hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hval : tangentProj U V E i j =
      (U * Uᵀ) i i + (V * Vᵀ) j j - (U * Uᵀ) i i * (V * Vᵀ) j j := by
    have h1 : (U * Uᵀ * E) i j = (U * Uᵀ) i i := by
      simp only [Matrix.mul_apply, E, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2' : ∀ k, (E * (V * Vᵀ)) k j = if k = i then (V * Vᵀ) j j else 0 := by
      intro k
      simp only [Matrix.mul_apply, E, Matrix.single_apply]
      by_cases hk : k = i
      · subst hk
        rw [ite_eq_left rfl, Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · rw [ite_eq_right hk]
        apply Finset.sum_eq_zero
        intro l _
        simp [Ne.symm hk]
    have h3 : ((U * Uᵀ) * (E * (V * Vᵀ))) i j = (U * Uᵀ) i i * (V * Vᵀ) j j := by
      simp only [Matrix.mul_apply, h2', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    simp only [tangentProj, Matrix.sub_apply, Matrix.add_apply]
    rw [Matrix.mul_assoc E V Vᵀ, show U * Uᵀ * E * V * Vᵀ = (U * Uᵀ) * (E * (V * Vᵀ)) by
      simp only [Matrix.mul_assoc]]
    rw [h1, h2' i, ite_eq_left rfl, h3]
  have hU_nonneg : 0 ≤ (U * Uᵀ) i i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (U i k)
  have hV_nonneg : 0 ≤ (V * Vᵀ) j j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (V j k)
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
  have hU_le : (U * Uᵀ) i i ≤ μ₀ * (r : ℝ) * (1 / (n₁ : ℝ)) := by
    have := hUi i
    rw [mul_one_div, le_div_iff₀ hn₁_pos]
    linarith
  have hV_le : (V * Vᵀ) j j ≤ μ₀ * (r : ℝ) * (1 / (n₂ : ℝ)) := by
    have := hVj j
    rw [mul_one_div, le_div_iff₀ hn₂_pos]
    linarith
  rw [hsq, htr, hval, mul_add]
  linarith [mul_nonneg hU_nonneg hV_nonneg]

end Incoherence

section DualCertificates

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
/-- A matrix is supported on a mask `Ω` if it vanishes at every entry outside `Ω`. -/
@[expose]
def IsSupportedOnMask (Ω : Set (I × J)) (Y : Matrix I J ℝ) : Prop :=
  ∀ i j, (i, j) ∉ Ω → Y i j = 0

/-- Orthogonal projection `P_Ω` restricting a matrix to the observed mask `Ω`. -/
@[expose]
noncomputable def maskProj (Ω : Set (I × J)) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  let _ := Classical.decPred (· ∈ Ω)
  Matrix.of fun i j => if (i, j) ∈ Ω then X i j else 0

/-- A matrix supported on `Ω` is Frobenius-orthogonal to any matrix vanishing on `Ω`. -/
lemma trace_transpose_mul_eq_zero_of_supported_agreesZero {Ω : Set (I × J)}
    {Y H : Matrix I J ℝ} (hY : IsSupportedOnMask Ω Y) (hH : Matrix.AgreesOnMask Ω H 0) :
    (Yᵀ * H).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (i, j) ∈ Ω
  · have hHij : H i j = 0 := by
      simpa using (Matrix.agreesOnMask_iff Ω H 0).mp hH i j h
    simp [hHij]
  · simp [hY i j h]

/-- The mask projection `P_Ω` is contractive in the Frobenius norm. -/
lemma frobNorm_maskProj_le (Ω : Set (I × J)) (X : Matrix I J ℝ) :
    frobNorm (maskProj Ω X) ≤ frobNorm X := by
  apply Real.sqrt_le_sqrt
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, maskProj,
    Matrix.of_apply]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · simp only [mul_zero]
    exact mul_self_nonneg (X i j)

variable [DecidableEq I] [DecidableEq J] [DecidableEq R]

/-- **Exact strict dual-certificate optimality criterion**: if `P_Ω` is injective on the
tangent space `T` and there exists a dual certificate `Y` supported on `Ω` with
`P_T(Y) = U Vᵀ` and `‖P_{T⊥}(Y)‖ < 1`, then `M` is the unique nuclear-norm minimizer agreeing
with `M` on `Ω`. -/
theorem exactRecovery_of_strictDualCert
    {Ω : Set (I × J)} {U : Matrix I R ℝ} {V : Matrix J R ℝ} {σ : R → ℝ}
    {M Y : Matrix I J ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k)
    (hM : M = U * Matrix.diagonal σ * Vᵀ)
    (hY_supp : IsSupportedOnMask Ω Y)
    (hY_tan : tangentProj U V Y = U * Vᵀ)
    (hY_norm : ‖normalProj U V Y‖ < 1)
    (hinj : ∀ H : Matrix I J ℝ, tangentProj U V H = H → Matrix.AgreesOnMask Ω H 0 → H = 0) :
    ∀ X : Matrix I J ℝ, Matrix.IsNuclearCompletionMinimizer Ω M X ↔ X = M := by
  intro X
  have hW_fix : normalProj U V (normalProj U V Y) = normalProj U V Y :=
    normalProj_idempotent hU hV Y
  obtain ⟨hUW, hWV⟩ := (normalProj_eq_self_iff hU hV (normalProj U V Y)).mp hW_fix
  have hY_eq : U * Vᵀ + normalProj U V Y = Y := by
    rw [← hY_tan, tangentProj_add_normalProj]
  refine Matrix.isNuclearCompletionMinimizer_iff_eq_of_strictDualCert
    hU hV hσ hM hUW hWV hY_norm ?_ ?_
  · intro i j hij
    rw [hY_eq]
    exact hY_supp i j hij
  · intro H hH hH0
    apply hinj H
    · have hsum := tangentProj_add_normalProj U V H
      rw [normalProj, hH0, add_zero] at hsum
      exact hsum
    · rw [Matrix.agreesOnMask_iff]
      intro i j hij
      simpa using hH i j hij

/-- **Approximate dual-certificate optimality criterion**: if `P_Ω` satisfies the lower bound
`c ‖H‖_F ≤ ‖P_Ω(H)‖_F` on the tangent space `T` and there exists a matrix `Y` supported on `Ω`
with `‖P_T(Y) - U Vᵀ‖_F ≤ α`, `‖P_{T⊥}(Y)‖ ≤ β`, and `α / c + β < 1`, then `M` is the unique
nuclear-norm minimizer agreeing with `M` on `Ω`. -/
theorem exactRecovery_of_approxDualCert
    {Ω : Set (I × J)} {U : Matrix I R ℝ} {V : Matrix J R ℝ} {σ : R → ℝ}
    {M Y : Matrix I J ℝ} {α β c : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k)
    (hM : M = U * Matrix.diagonal σ * Vᵀ)
    (hc : 0 < c)
    (hY_supp : IsSupportedOnMask Ω Y)
    (hY_tan : frobNorm (tangentProj U V Y - U * Vᵀ) ≤ α)
    (hY_norm : ‖normalProj U V Y‖ ≤ β)
    (hcoerc : ∀ H : Matrix I J ℝ, tangentProj U V H = H →
      c * frobNorm H ≤ frobNorm (maskProj Ω H))
    (hgap : α / c + β < 1) :
    ∀ X : Matrix I J ℝ, Matrix.IsNuclearCompletionMinimizer Ω M X ↔ X = M := by
  have h_strict : ∀ X : Matrix I J ℝ, Matrix.AgreesOnMask Ω X M → X ≠ M →
      Matrix.nuclearNorm M < Matrix.nuclearNorm X := by
    intro X hX hne
    set H : Matrix I J ℝ := X - M
    set H_T : Matrix I J ℝ := tangentProj U V H
    set H_N : Matrix I J ℝ := normalProj U V H
    set Y_T : Matrix I J ℝ := tangentProj U V Y
    set Y_N : Matrix I J ℝ := normalProj U V Y
    have hX_eq : M + H = X := by simp only [H, add_sub_cancel]
    have hH_ne : H ≠ 0 := sub_ne_zero.mpr hne
    have hH_mask : Matrix.AgreesOnMask Ω H 0 := by
      intro i j hij
      simp only [H, Matrix.sub_apply, Matrix.zero_apply, hX i j hij, sub_self]
    have h_lower := nuclearNorm_add_ge_tangent_add_normal hU hV hσ hM H
    rw [hX_eq] at h_lower
    have hUV_tan : tangentProj U V (U * Vᵀ) = U * Vᵀ := by
      simp only [tangentProj]
      have h1 : U * Uᵀ * (U * Vᵀ) = U * Vᵀ := by
        calc U * Uᵀ * (U * Vᵀ) = U * ((Uᵀ * U) * Vᵀ) := by simp only [Matrix.mul_assoc]
          _ = U * Vᵀ := by rw [hU, Matrix.one_mul]
      have h2 : U * Vᵀ * V * Vᵀ = U * Vᵀ := by
        calc U * Vᵀ * V * Vᵀ = U * ((Vᵀ * V) * Vᵀ) := by simp only [Matrix.mul_assoc]
          _ = U * Vᵀ := by rw [hV, Matrix.one_mul]
      rw [h1, h2, add_sub_cancel_right]
    have htan_sub : tangentProj U V (Y_T - U * Vᵀ) = Y_T - U * Vᵀ := by
      have hlin : ∀ A B : Matrix I J ℝ,
          tangentProj U V (A - B) = tangentProj U V A - tangentProj U V B := by
        intro A B
        simp only [tangentProj, Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [hlin, tangentProj_idempotent hU hV Y, hUV_tan]
    have htrace_eq : ((U * Vᵀ)ᵀ * H).trace =
        -((Y_T - U * Vᵀ)ᵀ * H_T).trace - (Y_Nᵀ * H_N).trace := by
      have hY0 : (Yᵀ * H).trace = 0 :=
        trace_transpose_mul_eq_zero_of_supported_agreesZero hY_supp hH_mask
      have hUV_eq : U * Vᵀ = Y - (Y_T - U * Vᵀ) - Y_N := by
        have hY_eq : Y_T + Y_N = Y := tangentProj_add_normalProj U V Y
        rw [← hY_eq]
        abel
      have h1 : ((U * Vᵀ)ᵀ * H).trace =
          (Yᵀ * H).trace - ((Y_T - U * Vᵀ)ᵀ * H).trace - (Y_Nᵀ * H).trace := by
        conv_lhs => rw [hUV_eq]
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
      have h2 : ((Y_T - U * Vᵀ)ᵀ * H).trace = ((Y_T - U * Vᵀ)ᵀ * H_T).trace := by
        conv_lhs => rw [← htan_sub]
        exact trace_transpose_mul_tangentProj U V (Y_T - U * Vᵀ) H
      have h3 : (Y_Nᵀ * H).trace = (Y_Nᵀ * H_N).trace := by
        have hY_N_idem : normalProj U V Y_N = Y_N := normalProj_idempotent hU hV Y
        conv_lhs => rw [← hY_N_idem]
        exact trace_transpose_mul_normalProj U V Y_N H
      rw [h1, hY0, h2, h3]
      ring
    have hT_bound : ((Y_T - U * Vᵀ)ᵀ * H_T).trace ≤ α * frobNorm H_T := by
      calc ((Y_T - U * Vᵀ)ᵀ * H_T).trace
          ≤ |((Y_T - U * Vᵀ)ᵀ * H_T).trace| := le_abs_self _
        _ ≤ frobNorm (Y_T - U * Vᵀ) * frobNorm H_T := abs_trace_transpose_mul_le_frobNorm _ _
        _ ≤ α * frobNorm H_T := mul_le_mul_of_nonneg_right hY_tan (frobNorm_nonneg _)
    have hN_bound : (Y_Nᵀ * H_N).trace ≤ β * Matrix.nuclearNorm H_N := by
      calc (Y_Nᵀ * H_N).trace
          ≤ |(Y_Nᵀ * H_N).trace| := le_abs_self _
        _ ≤ ‖Y_N‖ * Matrix.nuclearNorm H_N :=
            Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _
        _ ≤ β * Matrix.nuclearNorm H_N :=
            mul_le_mul_of_nonneg_right hY_norm (Matrix.nuclearNorm_nonneg _)
    have hmask_eq : maskProj Ω H_T = -maskProj Ω H_N := by
      ext i j
      simp only [maskProj, Matrix.of_apply, Matrix.neg_apply]
      split_ifs with hij
      · have hsum : H_T i j + H_N i j = 0 := by
          have h1 : (H_T + H_N) i j = H i j := by rw [tangentProj_add_normalProj]
          have h2 : H i j = 0 := hH_mask i j hij
          simpa only [Matrix.add_apply] using h1.trans h2
        linarith
      · simp
    have hHT_le_HN_frob : c * frobNorm H_T ≤ frobNorm H_N := by
      calc c * frobNorm H_T
          ≤ frobNorm (maskProj Ω H_T) := hcoerc H_T (tangentProj_idempotent hU hV H)
        _ = frobNorm (-maskProj Ω H_N) := by rw [hmask_eq]
        _ = frobNorm (maskProj Ω H_N) := by
            simp only [frobNorm, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ ≤ frobNorm H_N := frobNorm_maskProj_le Ω H_N
    have hHT_le_HN_nuc : frobNorm H_T ≤ Matrix.nuclearNorm H_N / c := by
      rw [le_div_iff₀ hc]
      calc frobNorm H_T * c = c * frobNorm H_T := mul_comm _ _
        _ ≤ frobNorm H_N := hHT_le_HN_frob
        _ ≤ Matrix.nuclearNorm H_N := frobNorm_le_nuclearNorm H_N
    have hα_nonneg : 0 ≤ α := le_trans (frobNorm_nonneg _) hY_tan
    have hHN_pos : 0 < Matrix.nuclearNorm H_N := by
      have hHN_ne : H_N ≠ 0 := by
        intro h0
        have hfN : frobNorm H_N = 0 := (frobNorm_eq_zero_iff H_N).mpr h0
        have hfT : frobNorm H_T = 0 := by
          have h1 : c * frobNorm H_T ≤ 0 := hfN ▸ hHT_le_HN_frob
          have h2 : frobNorm H_T ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
          exact le_antisymm h2 (frobNorm_nonneg _)
        have hT0 : H_T = 0 := (frobNorm_eq_zero_iff H_T).mp hfT
        have hH_decomp : H_T + H_N = H := tangentProj_add_normalProj U V H
        have hH0 : H = 0 := by
          rw [← hH_decomp, hT0, h0, add_zero]
        exact hH_ne hH0
      have hfN_pos : 0 < frobNorm H_N :=
        lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm ((frobNorm_eq_zero_iff H_N).not.mpr hHN_ne))
      exact lt_of_lt_of_le hfN_pos (frobNorm_le_nuclearNorm H_N)
    have hα_term : α * frobNorm H_T ≤ (α / c) * Matrix.nuclearNorm H_N := by
      calc α * frobNorm H_T
          ≤ α * (Matrix.nuclearNorm H_N / c) := mul_le_mul_of_nonneg_left hHT_le_HN_nuc hα_nonneg
        _ = (α / c) * Matrix.nuclearNorm H_N := by ring
    have hgap_pos : 0 < (1 - (α / c + β)) * Matrix.nuclearNorm H_N :=
      mul_pos (sub_pos.mpr hgap) hHN_pos
    linarith
  intro X
  constructor
  · intro hX
    rw [Matrix.isNuclearCompletionMinimizer_iff] at hX
    by_contra hne
    have hlt := h_strict X hX.1 hne
    have hle := hX.2 M (Matrix.agreesOnMask_refl Ω M)
    linarith
  · intro hXM
    rw [hXM, Matrix.isNuclearCompletionMinimizer_iff]
    refine ⟨Matrix.agreesOnMask_refl Ω M, fun Z hZ => ?_⟩
    by_cases hZM : Z = M
    · rw [hZM]
    · exact le_of_lt (h_strict Z hZ hZM)

end DualCertificates

end PaperLib.Optimization.Convex.CandesRechtFdn.DualCertificate
