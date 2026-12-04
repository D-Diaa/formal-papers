/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orthogonal Group Actions, Block Embeddings, Smash Pairings, and Orthogonal Representations

Under standard Lean axioms, this module provides foundational `O(n)`-equivariant and topological
constructions on Euclidean spaces `EuclideanSpace ℝ (Fin n)`, their one-point compactifications
`OnePoint (EuclideanSpace ℝ (Fin n))`, and orthogonal `G`-representations:

1. **Orthogonal matrix actions and linear isometry bridge**: `orthGroupToLinearIsometryEquiv`,
   `linearIsometryEquivToOrthGroup`, `continuous_orthEuclideanSmul`,
   `continuous_orthOnePointSmul`, and `exists_norm_gt_of_mem_nhds_infty`.
2. **Block-diagonal embeddings and vector concatenation**: `orthBlockDiag`, `appendEuclidean`,
   `appendEuclidean_orthBlockDiag`, and `continuous_appendEuclidean`.
3. **Continuous smash pairings on one-point compactifications**: `smashOnePoint`,
   `continuous_smashOnePoint`, `smashOnePoint_orthBlockDiag`, and `cast_ulift_onePoint_assoc`.
4. **Orthogonal `G`-representations**: `OrthogonalRep` (`add`, `pullback`, `fixedSubmodule`,
   `fixedDim`, `virtualFixedStem`, `trivial`, `zmod2SignRep`, `zmod8SignRep`).

## Main declarations

* `PaperLib.AlgebraicTopology.orthGroupToLinearIsometryEquiv`
* `PaperLib.AlgebraicTopology.orthGroupToLinearIsometryEquiv_injective`
* `PaperLib.AlgebraicTopology.linearIsometryEquivToOrthGroup`
* `PaperLib.AlgebraicTopology.orthBlockDiag`
* `PaperLib.AlgebraicTopology.appendEuclidean`
* `PaperLib.AlgebraicTopology.smashOnePoint`
* `PaperLib.AlgebraicTopology.exists_norm_gt_of_mem_nhds_infty`
* `PaperLib.AlgebraicTopology.continuous_orthEuclideanSmul`
* `PaperLib.AlgebraicTopology.continuous_orthOnePointSmul`
* `PaperLib.AlgebraicTopology.continuous_smashOnePoint`
* `PaperLib.AlgebraicTopology.smashOnePoint_orthBlockDiag`
* `PaperLib.AlgebraicTopology.OrthogonalRep`
* `PaperLib.AlgebraicTopology.OrthogonalRep.pullback`
* `PaperLib.AlgebraicTopology.OrthogonalRep.zmod2SignRep`
* `PaperLib.AlgebraicTopology.OrthogonalRep.zmod8SignRep`

## References

* M. A. Mandell and J. P. May, *Equivariant orthogonal spectra and $S$-modules*,
  Mem. Amer. Math. Soc. 159 (2002), no. 755.
-/

public section

open scoped InnerProductSpace Matrix OnePoint

universe v u w

namespace PaperLib.AlgebraicTopology

/-- Orthogonal matrix action `A ∈ O(n)` on `EuclideanSpace ℝ (Fin n)` by linear isometries. -/
@[expose] noncomputable def orthGroupToLinearIsometryEquiv {n : ℕ} :
    ↥(Matrix.orthogonalGroup (Fin n) ℝ) →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun A :=
    { toFun := fun v ↦ WithLp.toLp 2 (A.1.mulVec v.ofLp)
      invFun := fun v ↦ WithLp.toLp 2 ((A⁻¹).1.mulVec v.ofLp)
      left_inv := fun v ↦ by
        apply WithLp.ofLp_injective 2
        change (A⁻¹.1 *ᵥ (A.1 *ᵥ v.ofLp)) = v.ofLp
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
          Submonoid.coe_one, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        apply WithLp.ofLp_injective 2
        change (A.1 *ᵥ (A⁻¹.1 *ᵥ v.ofLp)) = v.ofLp
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
          Submonoid.coe_one, Matrix.one_mulVec]
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_add A.1 u.ofLp v.ofLp
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_smul A.1 c u.ofLp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        change (∑ i : Fin n, (A.1.mulVec v.ofLp i) ^ 2) = ∑ i : Fin n, v.ofLp i ^ 2
        have hdot : (∑ i : Fin n, (A.1.mulVec v.ofLp i) ^ 2) =
            dotProduct (A.1.mulVec v.ofLp) (A.1.mulVec v.ofLp) := by
          simp_rw [sq, dotProduct]
        have hsum : (∑ i : Fin n, v.ofLp i ^ 2) = dotProduct v.ofLp v.ofLp := by
          simp_rw [sq, dotProduct]
        rw [hdot, hsum, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
          Matrix.vecMul_vecMul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.2,
          Matrix.vecMul_one] }
  map_one' := by
    ext v i
    change ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec v.ofLp) i = v.ofLp i
    rw [Matrix.one_mulVec]
  map_mul' A B := by
    ext v i
    change ((A.1 * B.1).mulVec v.ofLp) i = (A.1.mulVec (B.1.mulVec v.ofLp)) i
    rw [Matrix.mulVec_mulVec]

/-- Coordinate evaluation of the linear isometry induced by an orthogonal matrix `A ∈ O(n)`. -/
theorem orthGroupToLinearIsometryEquiv_apply {n : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (orthGroupToLinearIsometryEquiv A v).ofLp i = (A.1.mulVec v.ofLp) i := rfl

/-- The orthogonal action homomorphism `orthGroupToLinearIsometryEquiv` is injective. -/
theorem orthGroupToLinearIsometryEquiv_injective {n : ℕ} :
    Function.Injective (orthGroupToLinearIsometryEquiv (n := n)) := by
  intro A B hAB
  apply Subtype.ext; ext i j
  have hv := congrArg (fun φ ↦ (φ (PiLp.single 2 j (1 : ℝ))).ofLp i) hAB
  simpa [orthGroupToLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
    PiLp.single_apply] using hv

private lemma euclidean_ofLp_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ k : Fin n, (v.ofLp k) • PiLp.single 2 k (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Convert a linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` into an orthogonal
matrix in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
@[expose] noncomputable def linearIsometryEquivToOrthGroup {n : ℕ} :
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →*
      ↥(Matrix.orthogonalGroup (Fin n) ℝ) where
  toFun e :=
    ⟨Matrix.of fun i j ↦ (e (PiLp.single 2 j (1 : ℝ))).ofLp i, by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      change (∑ k : Fin n,
          (e (PiLp.single 2 i (1 : ℝ))).ofLp k *
            (e (PiLp.single 2 j (1 : ℝ))).ofLp k) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j
      have hinner : (∑ k : Fin n,
          (e (PiLp.single 2 i (1 : ℝ))).ofLp k *
            (e (PiLp.single 2 j (1 : ℝ))).ofLp k) =
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            (e (PiLp.single 2 i (1 : ℝ))) (e (PiLp.single 2 j (1 : ℝ))) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner, e.inner_map_map, PiLp.inner_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, PiLp.single_apply]⟩
  map_one' := by
    ext i j
    simp [Matrix.one_apply, PiLp.single_apply]
  map_mul' e₁ e₂ := by
    ext i j
    change ((e₁ (e₂ (PiLp.single 2 j (1 : ℝ)))).ofLp i) =
      ∑ k : Fin n, (e₁ (PiLp.single 2 k (1 : ℝ))).ofLp i *
        (e₂ (PiLp.single 2 j (1 : ℝ))).ofLp k
    have hv : e₂ (PiLp.single 2 j (1 : ℝ)) =
        ∑ k : Fin n, ((e₂ (PiLp.single 2 j (1 : ℝ))).ofLp k) •
          PiLp.single 2 k (1 : ℝ) :=
      euclidean_ofLp_eq_sum_single _
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Applying `orthGroupToLinearIsometryEquiv` after `linearIsometryEquivToOrthGroup`
recovers `e`. -/
@[simp]
theorem orthGroupToLinearIsometryEquiv_linearIsometryEquivToOrthGroup {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    orthGroupToLinearIsometryEquiv (linearIsometryEquivToOrthGroup e) = e := by
  ext v i
  have hv := euclidean_ofLp_eq_sum_single v
  conv_rhs => rw [hv, map_sum]
  simp only [orthGroupToLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
    linearIsometryEquivToOrthGroup, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Block-diagonal embedding `O(n) × O(m) → O(n + m)`. -/
@[expose] noncomputable def orthBlockDiag {n m : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (B : ↥(Matrix.orthogonalGroup (Fin m) ℝ)) :
    ↥(Matrix.orthogonalGroup (Fin (n + m)) ℝ) :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1), by
    rw [Matrix.mem_orthogonalGroup_iff]
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1)) *
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A.1 0 0 B.1))ᵀ = 1
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have hA : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp A.2
    have hB : B.1 * B.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp B.2
    simp only [hA, hB]
    ext a b
    simp [Matrix.submatrix_apply, Matrix.one_apply]⟩

/-- The block-diagonal embedding sends `(1, 1) ∈ O(n) × O(m)` to `1 ∈ O(n + m)`. -/
@[simp]
theorem orthBlockDiag_one_one (n m : ℕ) :
    orthBlockDiag (1 : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
      (1 : ↥(Matrix.orthogonalGroup (Fin m) ℝ)) = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
        (1 : Matrix (Fin m) (Fin m) ℝ)) = 1
  simp

/-- Block-diagonal embedding `orthBlockDiag` preserves multiplication in both factors. -/
theorem orthBlockDiag_mul {n m : ℕ}
    (A₁ A₂ : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (B₁ B₂ : ↥(Matrix.orthogonalGroup (Fin m) ℝ)) :
    orthBlockDiag (A₁ * A₂) (B₁ * B₂) = orthBlockDiag A₁ B₁ * orthBlockDiag A₂ B₂ := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A₁.1 * A₂.1) 0 0 (B₁.1 * B₂.1)) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁.1 0 0 B₁.1) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₂.1 0 0 B₂.1)
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

/-- Concatenation of Euclidean vectors `ℝ^n × ℝ^m → ℝ^{n+m}`. -/
@[expose] noncomputable def appendEuclidean {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

/-- Concatenating a vector in `ℝ^n` with any vector in `ℝ^0` returns the original vector. -/
@[simp]
theorem appendEuclidean_zero_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin 0)) : appendEuclidean u v = u := by
  ext i
  change Fin.append u.ofLp v.ofLp i = u.ofLp i
  have hi : i = Fin.castAdd 0 i := Fin.ext rfl
  rw [hi, Fin.append_left]
  rfl

/-- Equivariance of `appendEuclidean` under the block-diagonal `O(n) × O(m)` action. -/
theorem appendEuclidean_orthBlockDiag {n m : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (B : ↥(Matrix.orthogonalGroup (Fin m) ℝ))
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    appendEuclidean (orthGroupToLinearIsometryEquiv A u)
        (orthGroupToLinearIsometryEquiv B v) =
      orthGroupToLinearIsometryEquiv (orthBlockDiag A B) (appendEuclidean u v) := by
  ext i
  change Fin.append (A.1.mulVec u.ofLp) (B.1.mulVec v.ofLp) i =
    ((Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A.1 0 0 B.1)).mulVec (Fin.append u.ofLp v.ofLp)) i
  have happ : Fin.append u.ofLp v.ofLp =
      (Sum.elim u.ofLp v.ofLp) ∘ finSumFinEquiv.symm := by
    ext j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    rcases s with a | b
    · simp [finSumFinEquiv_apply_left]
    · simp [finSumFinEquiv_apply_right]
  have happL : Fin.append (A.1.mulVec u.ofLp) (B.1.mulVec v.ofLp) =
      (Sum.elim (A.1.mulVec u.ofLp) (B.1.mulVec v.ofLp)) ∘ finSumFinEquiv.symm := by
    ext j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    rcases s with a | b
    · simp [finSumFinEquiv_apply_left]
    · simp [finSumFinEquiv_apply_right]
  rw [happ, happL, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Matrix.fromBlocks_mulVec]
  rcases finSumFinEquiv.symm i with _ | _ <;>
    simp [Function.comp_def, Matrix.zero_mulVec, add_zero, zero_add]

/-- Smash pairing on one-point compactifications `S^n ∧ S^m → S^{n+m}`. -/
@[expose] noncomputable def smashOnePoint {n m : ℕ}
    (x : OnePoint (EuclideanSpace ℝ (Fin n)))
    (y : OnePoint (EuclideanSpace ℝ (Fin m))) :
    OnePoint (EuclideanSpace ℝ (Fin (n + m))) :=
  match x, y with
  | OnePoint.some u, OnePoint.some v => OnePoint.some (appendEuclidean u v)
  | _, ∞ => ∞
  | ∞, _ => ∞

/-- The smash pairing `smashOnePoint` maps `(∞, y)` to the basepoint `∞`. -/
@[simp] theorem smashOnePoint_infty_left {n m : ℕ}
    (y : OnePoint (EuclideanSpace ℝ (Fin m))) : smashOnePoint (n := n) ∞ y = ∞ := by
  induction y using OnePoint.rec <;> rfl

/-- The smash pairing `smashOnePoint` maps `(x, ∞)` to the basepoint `∞`. -/
@[simp] theorem smashOnePoint_infty_right {n m : ℕ}
    (x : OnePoint (EuclideanSpace ℝ (Fin n))) : smashOnePoint (m := m) x ∞ = ∞ := by
  induction x using OnePoint.rec <;> rfl

/-- On finite points, `smashOnePoint` concatenates the underlying Euclidean vectors. -/
@[simp] theorem smashOnePoint_some_some {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    smashOnePoint (OnePoint.some u) (OnePoint.some v) =
      OnePoint.some (appendEuclidean u v) := rfl

/-- Equivariance of `smashOnePoint` under the block-diagonal `O(n) × O(m)` action. -/
theorem smashOnePoint_orthBlockDiag {n m : ℕ}
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (B : ↥(Matrix.orthogonalGroup (Fin m) ℝ))
    (x : OnePoint (EuclideanSpace ℝ (Fin n)))
    (y : OnePoint (EuclideanSpace ℝ (Fin m))) :
    OnePoint.map (orthGroupToLinearIsometryEquiv (orthBlockDiag A B)) (smashOnePoint x y) =
      smashOnePoint (OnePoint.map (orthGroupToLinearIsometryEquiv A) x)
        (OnePoint.map (orthGroupToLinearIsometryEquiv B) y) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe u =>
      induction y using OnePoint.rec with
      | infty => simp
      | coe v =>
          change OnePoint.some (orthGroupToLinearIsometryEquiv (orthBlockDiag A B)
              (appendEuclidean u v)) =
            OnePoint.some (appendEuclidean (orthGroupToLinearIsometryEquiv A u)
              (orthGroupToLinearIsometryEquiv B v))
          exact congrArg OnePoint.some (appendEuclidean_orthBlockDiag A B u v).symm

private lemma norm_appendEuclidean_sq {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ‖appendEuclidean u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (Fin.append u.ofLp v.ofLp (Fin.castAdd m a)) ^ 2 = (u.ofLp a) ^ 2
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (Fin.append u.ofLp v.ofLp (Fin.natAdd n b)) ^ 2 = (v.ofLp b) ^ 2
    rw [Fin.append_right]

private lemma norm_le_norm_appendEuclidean_left {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ≤ ‖appendEuclidean u v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_appendEuclidean_sq]
  linarith [sq_nonneg ‖v‖]

private lemma norm_le_norm_appendEuclidean_right {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ ‖appendEuclidean u v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_appendEuclidean_sq]
  linarith [sq_nonneg ‖u‖]

/-- Every open neighborhood of `∞` in `OnePoint (EuclideanSpace ℝ (Fin d))` contains all finite
vectors of Euclidean norm exceeding some positive radius `R > 0`. -/
theorem exists_norm_gt_of_mem_nhds_infty {d : ℕ} {U : Set (OnePoint (EuclideanSpace ℝ (Fin d)))}
    (hUo : IsOpen U) (hU : ∞ ∈ U) :
    ∃ R : ℝ, 0 < R ∧
      ∀ v : EuclideanSpace ℝ (Fin d), R < ‖v‖ → OnePoint.some v ∈ U := by
  have hc : IsCompact ((OnePoint.some ⁻¹' U : Set (EuclideanSpace ℝ (Fin d)))ᶜ) :=
    (OnePoint.isOpen_iff_of_mem hU).mp hUo |>.2
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun v hv ↦ ?_⟩
  by_contra hnot
  have hlt : ‖v‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hR hnot
  linarith [le_max_left R 1]

private lemma isOpen_compl_closedBall_onePoint (d : ℕ) (R : ℝ) :
    IsOpen ((OnePoint.some '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ :
      Set (OnePoint (EuclideanSpace ℝ (Fin d)))) :=
  (OnePoint.isOpen_compl_image_coe).2
    ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩

/-- Continuity of Euclidean vector concatenation `(u, v) ↦ appendEuclidean u v`. -/
theorem continuous_appendEuclidean (n m : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      appendEuclidean p.1 p.2) := by
  refine (PiLp.lipschitzWith_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply a).comp
      ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).continuous.comp continuous_fst)
  · simp only [Fin.append_right]
    exact (continuous_apply b).comp
      ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin m ↦ ℝ)).continuous.comp continuous_snd)

/-- Joint continuity of the orthogonal group action `O(n) × ℝ^n → ℝ^n`. -/
theorem continuous_orthEuclideanSmul (n : ℕ) :
    Continuous (fun p : ↥(Matrix.orthogonalGroup (Fin n) ℝ) × EuclideanSpace ℝ (Fin n) ↦
      orthGroupToLinearIsometryEquiv p.1 p.2) := by
  refine (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℝ)).continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : ↥(Matrix.orthogonalGroup (Fin n) ℝ) × EuclideanSpace ℝ (Fin n) ↦
    ∑ j : Fin n, p.1.1 i j * p.2.ofLp j)
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  refine Continuous.mul ?_ ?_
  · exact ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_subtype_val : Continuous fun A : ↥(Matrix.orthogonalGroup (Fin n) ℝ) ↦
        (A.1 : Fin n → Fin n → ℝ)))).comp continuous_fst
  · exact (continuous_apply j).comp
      ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).continuous.comp continuous_snd)

/-- Joint continuity of the orthogonal group action `O(n) × S^n → S^n` on one-point
compactifications. -/
theorem continuous_orthOnePointSmul (n : ℕ) :
    Continuous (fun p : ↥(Matrix.orthogonalGroup (Fin n) ℝ) ×
        OnePoint (EuclideanSpace ℝ (Fin n)) ↦
      OnePoint.map (orthGroupToLinearIsometryEquiv p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨A, x⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, OnePoint.map_infty]
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨U₀, hUsub, hUo, hUmem⟩ := mem_nhds_iff.mp hU
    obtain ⟨R, _, hR⟩ := exists_norm_gt_of_mem_nhds_infty hUo hUmem
    let V : Set (OnePoint (EuclideanSpace ℝ (Fin n))) :=
      (OnePoint.some '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ
    have hVo : IsOpen V := isOpen_compl_closedBall_onePoint n R
    have hmem : (Set.univ : Set ↥(Matrix.orthogonalGroup (Fin n) ℝ)) ×ˢ V ∈
        nhds (A, (∞ : OnePoint (EuclideanSpace ℝ (Fin n)))) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem
        (hVo.mem_nhds OnePoint.infty_notMem_image_coe)
    refine Filter.mem_of_superset hmem fun ⟨B, y⟩ hy ↦ ?_
    apply hUsub
    rcases eq_or_ne y ∞ with rfl | hyi
    · simpa using hUmem
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hyi
      have hnw : R < ‖w‖ := by
        by_contra hle
        exact hy.2 ⟨w, mem_closedBall_zero_iff.mpr (not_lt.mp hle), rfl⟩
      exact hR _ (by simpa [(orthGroupToLinearIsometryEquiv B).norm_map] using hnw)
  | coe v =>
    rw [ContinuousAt, nhds_prod_eq, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq v,
      ← Filter.map_id (f := nhds A), Filter.prod_map_map_eq, ← nhds_prod_eq,
      Filter.tendsto_map'_iff]
    exact (OnePoint.continuous_coe.comp (continuous_orthEuclideanSmul n)).continuousAt

/-- Joint continuity of the one-point compactification smash pairing `S^n × S^m → S^{n+m}`. -/
theorem continuous_smashOnePoint (n m : ℕ) :
    Continuous (fun p : OnePoint (EuclideanSpace ℝ (Fin n)) ×
        OnePoint (EuclideanSpace ℝ (Fin m)) ↦ smashOnePoint p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, smashOnePoint_infty_left]
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨U₀, hUsub, hUo, hUmem⟩ := mem_nhds_iff.mp hU
    obtain ⟨R, _, hR⟩ := exists_norm_gt_of_mem_nhds_infty hUo hUmem
    let V : Set (OnePoint (EuclideanSpace ℝ (Fin n))) :=
      (OnePoint.some '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ
    have hVo : IsOpen V := isOpen_compl_closedBall_onePoint n R
    have hmem : V ×ˢ (Set.univ : Set (OnePoint (EuclideanSpace ℝ (Fin m)))) ∈
        nhds ((∞ : OnePoint (EuclideanSpace ℝ (Fin n))), y) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        (hVo.mem_nhds OnePoint.infty_notMem_image_coe) Filter.univ_mem
    refine Filter.mem_of_superset hmem fun ⟨a, b⟩ hab ↦ ?_
    apply hUsub
    rcases eq_or_ne a ∞ with rfl | hai
    · simpa using hUmem
    · obtain ⟨ua, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hai
      rcases eq_or_ne b ∞ with rfl | hbi
      · simpa using hUmem
      · obtain ⟨vb, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hbi
        have hna : R < ‖ua‖ := by
          by_contra hle
          exact hab.1 ⟨ua, mem_closedBall_zero_iff.mpr (not_lt.mp hle), rfl⟩
        exact hR _ (lt_of_lt_of_le hna (norm_le_norm_appendEuclidean_left ua vb))
  | coe u =>
    induction y using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, smashOnePoint_infty_right]
      intro U hU
      rw [Filter.mem_map]
      obtain ⟨U₀, hUsub, hUo, hUmem⟩ := mem_nhds_iff.mp hU
      obtain ⟨R, _, hR⟩ := exists_norm_gt_of_mem_nhds_infty hUo hUmem
      let V : Set (OnePoint (EuclideanSpace ℝ (Fin m))) :=
        (OnePoint.some '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ
      have hVo : IsOpen V := isOpen_compl_closedBall_onePoint m R
      have hmem : (Set.univ : Set (OnePoint (EuclideanSpace ℝ (Fin n)))) ×ˢ V ∈
          nhds ((OnePoint.some u : OnePoint (EuclideanSpace ℝ (Fin n))),
            (∞ : OnePoint (EuclideanSpace ℝ (Fin m)))) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod Filter.univ_mem
          (hVo.mem_nhds OnePoint.infty_notMem_image_coe)
      refine Filter.mem_of_superset hmem fun ⟨a, b⟩ hab ↦ ?_
      apply hUsub
      rcases eq_or_ne a ∞ with rfl | hai
      · simpa using hUmem
      · obtain ⟨ua, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hai
        rcases eq_or_ne b ∞ with rfl | hbi
        · simpa using hUmem
        · obtain ⟨vb, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hbi
          have hnb : R < ‖vb‖ := by
            by_contra hle
            exact hab.2 ⟨vb, mem_closedBall_zero_iff.mpr (not_lt.mp hle), rfl⟩
          exact hR _ (lt_of_lt_of_le hnb (norm_le_norm_appendEuclidean_right ua vb))
    | coe v =>
      rw [ContinuousAt, nhds_prod_eq, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq u,
        ← OnePoint.isOpenEmbedding_coe.map_nhds_eq v, Filter.prod_map_map_eq, ← nhds_prod_eq,
        Filter.tendsto_map'_iff]
      exact (OnePoint.continuous_coe.comp (continuous_appendEuclidean n m)).continuousAt

private lemma appendEuclidean_assoc_cast {n m₁ m₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v₁ : EuclideanSpace ℝ (Fin m₁))
    (v₂ : EuclideanSpace ℝ (Fin m₂)) :
    cast (congrArg (fun k ↦ EuclideanSpace ℝ (Fin k)) (Nat.add_assoc n m₁ m₂))
        (appendEuclidean (appendEuclidean u v₁) v₂) =
      appendEuclidean u (appendEuclidean v₁ v₂) := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (w : EuclideanSpace ℝ (Fin a)),
      cast (congrArg (fun k ↦ EuclideanSpace ℝ (Fin k)) h) w =
        WithLp.toLp 2 (fun i : Fin b ↦ w.ofLp (i.cast h.symm)) := by
    intro a b h w
    subst h
    rfl
  rw [hcast (Nat.add_assoc n m₁ m₂)]
  ext i
  change Fin.append (Fin.append u.ofLp v₁.ofLp) v₂.ofLp (i.cast (Nat.add_assoc n m₁ m₂).symm) =
    Fin.append u.ofLp (Fin.append v₁.ofLp v₂.ofLp) i
  let k : ℕ := i.1
  have hki : k = i.1 := rfl
  by_cases h₁ : k < n
  · have hL : Fin.append (Fin.append u.ofLp v₁.ofLp) v₂.ofLp
          (i.cast (Nat.add_assoc n m₁ m₂).symm) =
        u.ofLp ⟨k, h₁⟩ := by
      rw [show i.cast (Nat.add_assoc n m₁ m₂).symm =
            Fin.castAdd m₂ (Fin.castAdd m₁ ⟨k, h₁⟩) from Fin.ext hki.symm,
        Fin.append_left, Fin.append_left]
    have hR : Fin.append u.ofLp (Fin.append v₁.ofLp v₂.ofLp) i = u.ofLp ⟨k, h₁⟩ := by
      rw [show i = Fin.castAdd (m₁ + m₂) ⟨k, h₁⟩ from Fin.ext hki.symm, Fin.append_left]
    exact hL.trans hR.symm
  · by_cases h₂ : k < n + m₁
    · have hsub : k - n < m₁ := by omega
      have hL : Fin.append (Fin.append u.ofLp v₁.ofLp) v₂.ofLp
            (i.cast (Nat.add_assoc n m₁ m₂).symm) =
          v₁.ofLp ⟨k - n, hsub⟩ := by
        rw [show i.cast (Nat.add_assoc n m₁ m₂).symm =
              Fin.castAdd m₂ (Fin.natAdd n ⟨k - n, hsub⟩) from Fin.ext (by simp; omega),
          Fin.append_left, Fin.append_right]
      have hR : Fin.append u.ofLp (Fin.append v₁.ofLp v₂.ofLp) i = v₁.ofLp ⟨k - n, hsub⟩ := by
        rw [show i = Fin.natAdd n (Fin.castAdd m₂ ⟨k - n, hsub⟩) from Fin.ext (by simp; omega),
          Fin.append_right, Fin.append_left]
      exact hL.trans hR.symm
    · have hm₂ : k - (n + m₁) < m₂ := by omega
      have hL : Fin.append (Fin.append u.ofLp v₁.ofLp) v₂.ofLp
            (i.cast (Nat.add_assoc n m₁ m₂).symm) =
          v₂.ofLp ⟨k - (n + m₁), hm₂⟩ := by
        rw [show i.cast (Nat.add_assoc n m₁ m₂).symm =
              Fin.natAdd (n + m₁) ⟨k - (n + m₁), hm₂⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
      have hR : Fin.append u.ofLp (Fin.append v₁.ofLp v₂.ofLp) i =
          v₂.ofLp ⟨k - (n + m₁), hm₂⟩ := by
        rw [show i = Fin.natAdd n (Fin.natAdd m₁ ⟨k - (n + m₁), hm₂⟩) from Fin.ext (by simp; omega),
          Fin.append_right, Fin.append_right]
      exact hL.trans hR.symm

/-- Associativity of `smashOnePoint` across `ULift (OnePoint (EuclideanSpace ℝ (Fin _)))`. -/
theorem cast_ulift_onePoint_assoc {n m₁ m₂ : ℕ}
    (x : OnePoint (EuclideanSpace ℝ (Fin n)))
    (v₁ : OnePoint (EuclideanSpace ℝ (Fin m₁)))
    (v₂ : OnePoint (EuclideanSpace ℝ (Fin m₂))) :
    cast (congrArg (fun k ↦ ULift.{w} (OnePoint (EuclideanSpace ℝ (Fin k))))
          (Nat.add_assoc n m₁ m₂))
        (ULift.up (smashOnePoint (smashOnePoint x v₁) v₂)) =
      ULift.up (smashOnePoint x (smashOnePoint v₁ v₂)) := by
  have hc : ∀ {a b : ℕ} (h : a = b) (z : OnePoint (EuclideanSpace ℝ (Fin a))),
      cast (congrArg (fun k ↦ ULift.{w} (OnePoint (EuclideanSpace ℝ (Fin k)))) h)
          (ULift.up z) =
        ULift.up (match z with
          | ∞ => ∞
          | OnePoint.some w => OnePoint.some
              (cast (congrArg (fun k ↦ EuclideanSpace ℝ (Fin k)) h) w)) := by
    intro a b h z
    subst h
    induction z using OnePoint.rec <;> rfl
  rw [hc (Nat.add_assoc n m₁ m₂)]
  induction x using OnePoint.rec with
  | infty => simp
  | coe u =>
    induction v₁ using OnePoint.rec with
    | infty => simp
    | coe w₁ =>
      induction v₂ using OnePoint.rec with
      | infty => simp
      | coe w₂ =>
        exact congrArg (fun q ↦ ULift.up (OnePoint.some q))
          (appendEuclidean_assoc_cast u w₁ w₂)

/-! ### Orthogonal `G`-Representations -/

/-- A finite-dimensional **orthogonal `G`-representation** on `EuclideanSpace ℝ (Fin dim)` via
linear isometries. -/
structure OrthogonalRep (G : Type u) [Group G] where
  /-- Real dimension of the underlying Euclidean space. -/
  dim : ℕ
  /-- Homomorphism from `G` into the orthogonal group of `EuclideanSpace ℝ (Fin dim)`. -/
  ρ : G →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim))

namespace OrthogonalRep

section General

variable {G : Type u} [Group G]

/-- Orthogonal matrix homomorphism `G →* O(V.dim)` induced by `V : OrthogonalRep G`. -/
@[expose] noncomputable def toOrthogonalGroup (V : OrthogonalRep G) :
    G →* ↥(Matrix.orthogonalGroup (Fin V.dim) ℝ) :=
  linearIsometryEquivToOrthGroup.comp V.ρ

/-- Converting `V.toOrthogonalGroup g` back to a linear isometry recovers `V.ρ g`. -/
@[simp]
theorem orthGroupToLinearIsometryEquiv_toOrthogonalGroup (V : OrthogonalRep G) (g : G) :
    orthGroupToLinearIsometryEquiv (V.toOrthogonalGroup g) = V.ρ g :=
  orthGroupToLinearIsometryEquiv_linearIsometryEquivToOrthGroup (V.ρ g)

/-- Orthogonal direct sum `V ⊕ W` of two orthogonal `G`-representations. -/
@[expose] noncomputable def add (V W : OrthogonalRep G) : OrthogonalRep G where
  dim := V.dim + W.dim
  ρ := orthGroupToLinearIsometryEquiv.comp
    { toFun := fun g ↦ orthBlockDiag (V.toOrthogonalGroup g) (W.toOrthogonalGroup g)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [orthBlockDiag_mul] }

/-- The orthogonal action of `V.add W` at `g` equals the block-diagonal action of `V` and `W`. -/
theorem toOrthogonalGroup_add_apply (V W : OrthogonalRep G) (g : G) :
    orthGroupToLinearIsometryEquiv ((V.add W).toOrthogonalGroup g) =
      orthGroupToLinearIsometryEquiv
        (orthBlockDiag (V.toOrthogonalGroup g) (W.toOrthogonalGroup g)) := by
  rw [orthGroupToLinearIsometryEquiv_toOrthogonalGroup]
  rfl

/-- `H`-fixed-point `ℝ`-linear subspace `(EuclideanSpace ℝ (Fin V.dim))^H` of `V`. -/
@[expose] def fixedSubmodule (V : OrthogonalRep G) (H : Subgroup G) :
    Submodule ℝ (EuclideanSpace ℝ (Fin V.dim)) where
  carrier := {v | ∀ h ∈ H, V.ρ h v = v}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb h hh := by rw [map_add, ha h hh, hb h hh]
  smul_mem' c _ ha h hh := by rw [map_smul, ha h hh]

/-- Real dimension `dim_ℝ(V^H)` of the `H`-fixed subspace of `V`. -/
@[expose] noncomputable def fixedDim (V : OrthogonalRep G) (H : Subgroup G) : ℕ :=
  Module.finrank ℝ (V.fixedSubmodule H)

/-- For every subgroup `H ≤ G`, `dim_ℝ(V^H) ≤ dim_ℝ(V)`. -/
theorem fixedDim_le_dim (V : OrthogonalRep G) (H : Subgroup G) : V.fixedDim H ≤ V.dim := by
  calc
    Module.finrank ℝ (V.fixedSubmodule H) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin V.dim)) := Submodule.finrank_le _
    _ = V.dim := by rw [finrank_euclideanSpace, Fintype.card_fin]

/-- Antitonicity of fixed-point dimension: `H ≤ K` implies `dim_ℝ(V^K) ≤ dim_ℝ(V^H)`. -/
theorem fixedDim_antitone (V : OrthogonalRep G) {H K : Subgroup G} (h : H ≤ K) :
    V.fixedDim K ≤ V.fixedDim H :=
  Submodule.finrank_mono fun _ hv g hg ↦ hv g (h hg)

/-- `H`-fixed virtual stem `dim_ℝ(V^H) - dim_ℝ(W^H) ∈ ℤ` of `[V] - [W]` in `RO(G)`. -/
@[expose] noncomputable def virtualFixedStem (V W : OrthogonalRep G) (H : Subgroup G) : ℤ :=
  (V.fixedDim H : ℤ) - (W.fixedDim H : ℤ)

/-- Every orthogonal representation `V` has `⊥`-fixed dimension equal to `V.dim`. -/
@[simp]
theorem fixedDim_bot (V : OrthogonalRep G) : V.fixedDim ⊥ = V.dim := by
  have htop : V.fixedSubmodule ⊥ = ⊤ := by
    ext v
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ g hg ↦ ?_⟩
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl
  dsimp only [fixedDim]
  rw [htop, finrank_top]
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin V.dim)) = V.dim
  rw [finrank_euclideanSpace, Fintype.card_fin]

end General

/-- Pullback `φ^* V` of an orthogonal `H`-representation `V` along a group homomorphism
`φ : G →* H`. -/
@[expose] noncomputable def pullback {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (V : OrthogonalRep H) : OrthogonalRep G where
  dim := V.dim
  ρ := V.ρ.comp φ

/-- Pulling back an orthogonal representation preserves its ambient Euclidean dimension. -/
@[simp]
theorem pullback_dim {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (V : OrthogonalRep H) : (V.pullback φ).dim = V.dim := rfl

/-- Action of `g : G` in the pullback representation `V.pullback φ` via `φ g`. -/
theorem pullback_ρ_apply {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (V : OrthogonalRep H) (g : G) :
    (V.pullback φ).ρ g = V.ρ (φ g) := rfl

/-- The orthogonal matrix of `g` in `V.pullback φ` equals that of `φ g` in `V`. -/
theorem toOrthogonalGroup_pullback {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (V : OrthogonalRep H) (g : G) :
    (V.pullback φ).toOrthogonalGroup g = V.toOrthogonalGroup (φ g) := rfl

/-- Surjective pullback preserves the `⊤`-fixed subspace. -/
theorem fixedSubmodule_top_pullback {G : Type u} {H : Type v} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Surjective φ) (V : OrthogonalRep H) :
    (V.pullback φ).fixedSubmodule ⊤ = V.fixedSubmodule ⊤ := by
  ext v
  refine ⟨fun hv h _ ↦ ?_, fun hv g _ ↦ hv (φ g) (Subgroup.mem_top _)⟩
  obtain ⟨g, rfl⟩ := hφ h
  exact hv g (Subgroup.mem_top _)

/-- Surjective pullback preserves `⊤`-fixed-point dimension. -/
theorem fixedDim_top_pullback {G : Type u} {H : Type v} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Surjective φ) (V : OrthogonalRep H) :
    (V.pullback φ).fixedDim ⊤ = V.fixedDim ⊤ := by
  dsimp only [fixedDim]
  exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin V.dim)) ↦ Module.finrank ℝ S)
    (fixedSubmodule_top_pullback hφ V)

/-- Trivial `n`-dimensional orthogonal representation of `G`. -/
@[expose] noncomputable def trivial (G : Type u) [Group G] (n : ℕ) : OrthogonalRep G where
  dim := n
  ρ := (1 : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- Every group element maps to the identity matrix in `OrthogonalRep.trivial G n`. -/
@[simp]
theorem toOrthogonalGroup_trivial (G : Type u) [Group G] (n : ℕ) (g : G) :
    (trivial G n).toOrthogonalGroup g = 1 := by
  change linearIsometryEquivToOrthGroup (1 : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] _) = 1
  exact map_one _

/-- Every subgroup fixes the entire space of `OrthogonalRep.trivial G n`. -/
@[simp]
theorem fixedDim_trivial (G : Type u) [Group G] (n : ℕ) (H : Subgroup G) :
    (trivial G n).fixedDim H = n := by
  have htop : (trivial G n).fixedSubmodule H = ⊤ := by
    ext v
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ _ _ ↦ rfl⟩
  dsimp only [fixedDim]
  rw [htop, finrank_top]
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- One-dimensional orthogonal sign representation `σ` of `C₂ = Multiplicative (ZMod 2)`. -/
@[expose] noncomputable def zmod2SignRep : OrthogonalRep (Multiplicative (ZMod 2)) where
  dim := 1
  ρ :=
    { toFun := fun g ↦
        if Multiplicative.toAdd g = 0 then 1 else LinearIsometryEquiv.neg ℝ
      map_one' := rfl
      map_mul' := fun g₁ g₂ ↦ by
        have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then (1 : _ ≃ₗᵢ[ℝ] _)
            else LinearIsometryEquiv.neg ℝ) =
          (if Multiplicative.toAdd g₁ = 0 then 1 else LinearIsometryEquiv.neg ℝ) *
            (if Multiplicative.toAdd g₂ = 0 then 1 else LinearIsometryEquiv.neg ℝ)
        rcases h2 (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
          rcases h2 (Multiplicative.toAdd g₂) with h₂ | h₂
        · rw [h₁, h₂]; ext v i; rfl
        · rw [h₁, h₂]; ext v i; rfl
        · rw [h₁, h₂]; ext v i; rfl
        · rw [h₁, h₂]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [h11, ↓reduceIte, h10]
          ext v i
          change v.ofLp i = -(-v.ofLp i)
          exact (neg_neg _).symm }

/-- The full group `C₂` has `0`-dimensional fixed-point subspace on `zmod2SignRep`. -/
theorem fixedDim_top_zmod2SignRep : zmod2SignRep.fixedDim ⊤ = 0 := by
  have hbot : zmod2SignRep.fixedSubmodule ⊤ = ⊥ := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rw [Submodule.mem_bot]
      have hσ : zmod2SignRep.ρ (Multiplicative.ofAdd (1 : ZMod 2)) v = v :=
        hv (Multiplicative.ofAdd (1 : ZMod 2)) (Subgroup.mem_top _)
      have hneg : (LinearIsometryEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) v = v := hσ
      ext i
      have hi : -(v.ofLp i) = v.ofLp i :=
        congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp i) hneg
      have h0 : v.ofLp i = 0 := by linarith
      exact h0
    · rw [Submodule.mem_bot] at hv
      subst hv
      exact (zmod2SignRep.fixedSubmodule ⊤).zero_mem
  dsimp only [fixedDim]
  rw [hbot, finrank_bot]

/-- The trivial subgroup `⊥ ≤ C₂` has `1`-dimensional fixed-point subspace on `zmod2SignRep`. -/
theorem fixedDim_bot_zmod2SignRep : zmod2SignRep.fixedDim ⊥ = 1 :=
  zmod2SignRep.fixedDim_bot

/-- Canonical quotient homomorphism `C₈ →* C₂` induced by `ZMod.castHom (2 ∣ 8)`. -/
@[expose] noncomputable def zmod8ToZMod2Hom :
    Multiplicative (ZMod 8) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom

/-- The canonical quotient `C₈ →* C₂` is surjective. -/
theorem zmod8ToZMod2Hom_surjective : Function.Surjective zmod8ToZMod2Hom := by
  intro y
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h2 (Multiplicative.toAdd y) with h0 | h1
  · refine ⟨Multiplicative.ofAdd 0, Multiplicative.toAdd.injective ?_⟩
    exact h0.symm
  · refine ⟨Multiplicative.ofAdd 1, Multiplicative.toAdd.injective ?_⟩
    change ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) 1 = Multiplicative.toAdd y
    rw [map_one, h1]

/-- One-dimensional orthogonal sign representation `σ₈` of `C₈ = Multiplicative (ZMod 8)`,
pulled back from `zmod2SignRep` along `zmod8ToZMod2Hom`. -/
@[expose] noncomputable def zmod8SignRep : OrthogonalRep (Multiplicative (ZMod 8)) :=
  zmod2SignRep.pullback zmod8ToZMod2Hom

/-- The full group `C₈` has `0`-dimensional fixed-point subspace on `zmod8SignRep`. -/
theorem fixedDim_top_zmod8SignRep : zmod8SignRep.fixedDim ⊤ = 0 := by
  rw [zmod8SignRep, fixedDim_top_pullback zmod8ToZMod2Hom_surjective, fixedDim_top_zmod2SignRep]

/-- The trivial subgroup `⊥ ≤ C₈` has `1`-dimensional fixed-point subspace on `zmod8SignRep`. -/
theorem fixedDim_bot_zmod8SignRep : zmod8SignRep.fixedDim ⊥ = 1 :=
  zmod8SignRep.fixedDim_bot

end OrthogonalRep

end PaperLib.AlgebraicTopology
