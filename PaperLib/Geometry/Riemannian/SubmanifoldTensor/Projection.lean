/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SubmanifoldTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tangential Tensor Subspaces and Recursive Projection

This module develops tangential and normal orthogonal projections on general-rank covariant tensors
over a real inner product space `E`, relative to a subspace `V : Submodule ℝ E` admitting an
orthogonal projection (in particular, every subspace when `E` is finite-dimensional).

## Main declarations

* `TensorCalculus.projTangent`, `TensorCalculus.projNormal`, `TensorCalculus.projTangentTensor`,
  `TensorCalculus.projNormalTensor`: tangential and normal orthogonal projection operators on `E`
  and their rank-`2` metric tensor realizations, with symmetry, idempotence, orthogonality,
  `circProd` projector laws, and normal-frame outer-product expansions.
* `TensorCalculus.adaptedOrthonormalBasisOf`, `TensorCalculus.adaptedOrthonormalBasis`:
  orthonormal bases of `E` adapted to the orthogonal decomposition `V ⊕ Vᗮ`.
* `TensorCalculus.IsTangentialTensor`, `TensorCalculus.tangentialSubmodule`,
  `TensorCalculus.tensorProj`, `TensorCalculus.tensorProjLM`: the subspace of tangential
  `q`-tensors and the rank-`q` tangential projection operator, with characterization via vanishing
  on normal arguments, recursive slot-`0` characterization, rank-`1`/`2` formulas, idempotence,
  and algebraic closure properties.
* `TensorCalculus.normalSubtract`, `TensorCalculus.tensorProj_eq_normalSubtract_rowComponents`:
  basis-independent normal-frame first-slot subtraction and the recursive two-step projection
  algorithm.
* `TensorCalculus.frobInner_tensorProj_left`, `TensorCalculus.frobInner_tensorProj_right`,
  `TensorCalculus.frobNormSq_eq_frobNormSq_tensorProj_add`: Frobenius self-adjointness,
  orthogonality, and Pythagorean norm splitting of `tensorProj`.
* `TensorCalculus.tensorProj_leftContract_of_left`,
  `TensorCalculus.tensorProj_rightContract_of_right`,
  `TensorCalculus.tensorProj_circProd_of_or`: projection invariance laws for block contractions,
  vector insertions, and single contraction products `circProd`.
* `TensorCalculus.exists_tilted_pythagorean_splitting_fin_three`: explicit example on a tilted
  2-dimensional subspace of `EuclideanSpace ℝ (Fin 3)` exhibiting strict Pythagorean norm
  splitting and nontrivial normal-frame subtraction.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TensorCalculus

section FinTwoHelpers

private lemma comp_castAdd_one_zero {α : Type*} (v : Fin 2 → α) :
    (v ∘ Fin.castAdd 1) 0 = v 0 := rfl

private lemma comp_natAdd_one_zero {α : Type*} (v : Fin 2 → α) :
    (v ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) 0 = v 1 := rfl

end FinTwoHelpers

/-! ### Tangential and normal projectors (`projTangent`, `projNormal`, rank-2 tensors) -/

section VectorProjectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection `E →L[ℝ] E` onto a subspace `V : Submodule ℝ E`. -/
def projTangent (V : Submodule ℝ E) [V.HasOrthogonalProjection] : E →L[ℝ] E :=
  V.starProjection

/-- Orthogonal projection `E →L[ℝ] E` onto the normal complement `Vᗮ`. -/
def projNormal (V : Submodule ℝ E) [V.HasOrthogonalProjection] : E →L[ℝ] E :=
  Vᗮ.starProjection

variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

theorem projTangent_def : projTangent V = V.starProjection := rfl

theorem projNormal_def : projNormal V = Vᗮ.starProjection := rfl

@[simp] theorem projTangent_apply (v : E) : projTangent V v = V.starProjection v := rfl

@[simp] theorem projNormal_apply (v : E) : projNormal V v = Vᗮ.starProjection v := rfl

/-- The normal projector is the complement `id - projTangent V`. -/
theorem projNormal_eq_id_sub_projTangent :
    projNormal V = ContinuousLinearMap.id ℝ E - projTangent V := V.starProjection_orthogonal

/-- The tangential and normal projectors sum to the identity on `E`. -/
@[simp] theorem projTangent_add_projNormal :
    projTangent V + projNormal V = ContinuousLinearMap.id ℝ E :=
  V.id_eq_sum_starProjection_self_orthogonalComplement.symm

/-- Pointwise orthogonal decomposition `projTangent V v + projNormal V v = v`. -/
theorem projTangent_add_projNormal_apply (v : E) : projTangent V v + projNormal V v = v :=
  V.starProjection_add_starProjection_orthogonal v

/-- Every value of `projTangent V` lies in `V`. -/
theorem projTangent_mem (v : E) : projTangent V v ∈ V := V.starProjection_apply_mem v

/-- Every value of `projNormal V` lies in `Vᗮ`. -/
theorem projNormal_mem (v : E) : projNormal V v ∈ Vᗮ := Vᗮ.starProjection_apply_mem v

theorem projTangent_eq_self_iff {v : E} : projTangent V v = v ↔ v ∈ V :=
  V.starProjection_eq_self_iff

theorem projNormal_eq_self_iff {v : E} : projNormal V v = v ↔ v ∈ Vᗮ :=
  Vᗮ.starProjection_eq_self_iff

theorem projTangent_eq_zero_iff {v : E} : projTangent V v = 0 ↔ v ∈ Vᗮ :=
  V.starProjection_apply_eq_zero_iff

theorem projNormal_eq_zero_iff {v : E} : projNormal V v = 0 ↔ v ∈ V := by
  rw [projNormal_apply, Vᗮ.starProjection_apply_eq_zero_iff, V.orthogonal_orthogonal]

/-- Idempotence of `projTangent V` at a vector. -/
theorem projTangent_idem (v : E) : projTangent V (projTangent V v) = projTangent V v :=
  (projTangent_eq_self_iff V).mpr (projTangent_mem V v)

/-- Idempotence of `projNormal V` at a vector. -/
theorem projNormal_idem (v : E) : projNormal V (projNormal V v) = projNormal V v :=
  (projNormal_eq_self_iff V).mpr (projNormal_mem V v)

/-- Operator idempotence `projTangent V ∘L projTangent V = projTangent V`. -/
@[simp] theorem projTangent_comp_projTangent : projTangent V ∘L projTangent V = projTangent V :=
  ContinuousLinearMap.ext (projTangent_idem V)

/-- Operator idempotence `projNormal V ∘L projNormal V = projNormal V`. -/
@[simp] theorem projNormal_comp_projNormal : projNormal V ∘L projNormal V = projNormal V :=
  ContinuousLinearMap.ext (projNormal_idem V)

/-- Mutual orthogonality `projTangent V ∘L projNormal V = 0`. -/
@[simp] theorem projTangent_comp_projNormal : projTangent V ∘L projNormal V = 0 :=
  Submodule.IsOrtho.starProjection_comp_starProjection fun _ hu _ hv ↦
    (Submodule.mem_orthogonal' V _).mp hv _ hu

/-- Mutual orthogonality `projNormal V ∘L projTangent V = 0`. -/
@[simp] theorem projNormal_comp_projTangent : projNormal V ∘L projTangent V = 0 :=
  Submodule.IsOrtho.starProjection_comp_starProjection fun _ hu _ hv ↦
    inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal' V _).mp hu _ hv)

/-- Pointwise orthogonality `projTangent V (projNormal V v) = 0`. -/
theorem projTangent_projNormal (v : E) : projTangent V (projNormal V v) = 0 :=
  DFunLike.congr_fun (projTangent_comp_projNormal V) v

/-- Pointwise orthogonality `projNormal V (projTangent V v) = 0`. -/
theorem projNormal_projTangent (v : E) : projNormal V (projTangent V v) = 0 :=
  DFunLike.congr_fun (projNormal_comp_projTangent V) v

/-- Self-adjointness of `projTangent V` with respect to the inner product on `E`. -/
theorem inner_projTangent_left (u v : E) :
    ⟪projTangent V u, v⟫_ℝ = ⟪u, projTangent V v⟫_ℝ := V.inner_starProjection_left_eq_right u v

/-- Self-adjointness of `projNormal V` with respect to the inner product on `E`. -/
theorem inner_projNormal_left (u v : E) :
    ⟪projNormal V u, v⟫_ℝ = ⟪u, projNormal V v⟫_ℝ := Vᗮ.inner_starProjection_left_eq_right u v

/-- `projTangent V` is self-adjoint as a continuous linear operator. -/
theorem isSelfAdjoint_projTangent [CompleteSpace E] : IsSelfAdjoint (projTangent V) :=
  isSelfAdjoint_starProjection V

/-- `projNormal V` is self-adjoint as a continuous linear operator. -/
theorem isSelfAdjoint_projNormal [CompleteSpace E] : IsSelfAdjoint (projNormal V) :=
  isSelfAdjoint_starProjection Vᗮ

/-- Normal projection expanded along an orthonormal basis `n` of `Vᗮ`. -/
theorem projNormal_apply_eq_sum {ι : Type*} [Fintype ι] (n : OrthonormalBasis ι ℝ Vᗮ) (v : E) :
    projNormal V v = ∑ i : ι, ⟪(n i : E), v⟫_ℝ • (n i : E) := by
  rw [projNormal_apply, Vᗮ.starProjection_apply]
  simpa using congrArg ((↑) : Vᗮ → E) (n.orthogonalProjectionOnto_apply_eq_sum v)

/-- Tangential projection expanded along an orthonormal basis `t` of `V`. -/
theorem projTangent_apply_eq_sum {ι : Type*} [Fintype ι] (t : OrthonormalBasis ι ℝ V) (v : E) :
    projTangent V v = ∑ i : ι, ⟪(t i : E), v⟫_ℝ • (t i : E) := by
  rw [projTangent_apply, V.starProjection_apply]
  simpa using congrArg ((↑) : V → E) (t.orthogonalProjectionOnto_apply_eq_sum v)

/-- Tangential projection expressed by subtracting the normal-frame expansion from `v`. -/
theorem projTangent_apply_eq_sub_sum {ι : Type*} [Fintype ι]
    (n : OrthonormalBasis ι ℝ Vᗮ) (v : E) :
    projTangent V v = v - ∑ i : ι, ⟪(n i : E), v⟫_ℝ • (n i : E) := by
  rw [← projNormal_apply_eq_sum V n v, projNormal_apply, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel, projTangent_apply]

/-- Rank-`2` metric tensor form of the tangential projector: `(u, v) ↦ ⟪u, V.starProjection v⟫_ℝ`.
-/
def projTangentTensor : Tensor E 2 :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ ⟪v 0, V.starProjection (v 1)⟫_ℝ
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [inner_add_left, inner_add_right]
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp [real_inner_smul_left, real_inner_smul_right] }
    1
    (fun v ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [one_mul, Fin.prod_univ_two, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (v 0) (V.starProjection (v 1))).trans
        (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le (v 1)) (norm_nonneg (v 0))))

/-- Rank-`2` metric tensor form of the normal projector: `(u, v) ↦ ⟪u, Vᗮ.starProjection v⟫_ℝ`. -/
def projNormalTensor : Tensor E 2 := projTangentTensor Vᗮ

theorem projTangentTensor_def :
    (projTangentTensor V : (Fin 2 → E) → ℝ) = fun v ↦ ⟪v 0, V.starProjection (v 1)⟫_ℝ := rfl

theorem projNormalTensor_def :
    (projNormalTensor V : (Fin 2 → E) → ℝ) = fun v ↦ ⟪v 0, Vᗮ.starProjection (v 1)⟫_ℝ := rfl

@[simp] theorem projTangentTensor_apply (v : Fin 2 → E) :
    projTangentTensor V v = ⟪v 0, V.starProjection (v 1)⟫_ℝ := rfl

@[simp] theorem projNormalTensor_apply (v : Fin 2 → E) :
    projNormalTensor V v = ⟪v 0, Vᗮ.starProjection (v 1)⟫_ℝ := rfl

@[simp] theorem curryLeft_projTangentTensor (u : E) :
    (projTangentTensor V).curryLeft u = covectorOfVec E (V.starProjection u) := by
  ext m
  rw [ContinuousMultilinearMap.curryLeft_apply, projTangentTensor_apply, covectorOfVec_apply,
    Fin.cons_zero, Fin.cons_one, V.inner_starProjection_left_eq_right]

@[simp] theorem curryLeft_projNormalTensor (u : E) :
    (projNormalTensor V).curryLeft u = covectorOfVec E (Vᗮ.starProjection u) :=
  curryLeft_projTangentTensor Vᗮ u

@[simp] theorem rightInsert_projTangentTensor (v : E) :
    rightInsert (projTangentTensor V) v = covectorOfVec E (V.starProjection v) := by
  ext m
  rw [rightInsert_apply, projTangentTensor_apply, covectorOfVec_apply]
  have h0 : (Fin.snoc m v : Fin 2 → E) 0 = m 0 := by simp
  have h1 : (Fin.snoc m v : Fin 2 → E) 1 = v := Fin.snoc_last _ _
  change ⟪(Fin.snoc m v : Fin 2 → E) 0, V.starProjection ((Fin.snoc m v : Fin 2 → E) 1)⟫_ℝ =
    ⟪V.starProjection v, m 0⟫_ℝ
  rw [h0, h1, real_inner_comm]

@[simp] theorem rightInsert_projNormalTensor (v : E) :
    rightInsert (projNormalTensor V) v = covectorOfVec E (Vᗮ.starProjection v) :=
  rightInsert_projTangentTensor Vᗮ v

@[simp] theorem transposeTensor_projTangentTensor :
    transposeTensor (projTangentTensor V) = projTangentTensor V := by
  ext v
  rw [transposeTensor_apply, projTangentTensor_apply, projTangentTensor_apply]
  change ⟪v 1, V.starProjection (v 0)⟫_ℝ = ⟪v 0, V.starProjection (v 1)⟫_ℝ
  conv_lhs => rw [real_inner_comm, V.inner_starProjection_left_eq_right]

@[simp] theorem transposeTensor_projNormalTensor :
    transposeTensor (projNormalTensor V) = projNormalTensor V :=
  transposeTensor_projTangentTensor Vᗮ

/-- The rank-`2` tangential and normal projector tensors sum to `identityTensor`. -/
theorem projTangentTensor_add_projNormalTensor :
    projTangentTensor V + projNormalTensor V = identityTensor := by
  ext v
  simp only [add_apply, projTangentTensor_apply, projNormalTensor_apply, identityTensor_apply,
    ← inner_add_right, V.starProjection_add_starProjection_orthogonal]

/-- The rank-`2` normal projector tensor equals `identityTensor - projTangentTensor V`. -/
theorem projNormalTensor_eq_identityTensor_sub :
    projNormalTensor V = identityTensor - projTangentTensor V :=
  eq_sub_of_add_eq' (projTangentTensor_add_projNormalTensor V)

/-- The rank-`2` tangential projector tensor equals `identityTensor - projNormalTensor V`. -/
theorem projTangentTensor_eq_identityTensor_sub :
    projTangentTensor V = identityTensor - projNormalTensor V :=
  eq_sub_of_add_eq (projTangentTensor_add_projNormalTensor V)

/-- Normal-frame outer-product expansion of `projNormalTensor V`. -/
theorem projNormalTensor_eq_sum_outerProd {ι : Type*} [Fintype ι]
    (n : OrthonormalBasis ι ℝ Vᗮ) :
    projNormalTensor V =
      ∑ i : ι, outerProd (covectorOfVec E (n i : E)) (covectorOfVec E (n i : E)) := by
  ext v; rw [projNormalTensor_apply, sum_apply]
  have hn : Vᗮ.starProjection (v 1) = ∑ i : ι, ⟪(n i : E), v 1⟫_ℝ • (n i : E) := by
    simpa [projNormal_apply] using projNormal_apply_eq_sum V n (v 1)
  rw [hn, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, outerProd_apply, covectorOfVec_apply, covectorOfVec_apply,
    comp_castAdd_one_zero, comp_natAdd_one_zero, real_inner_comm (v 0) (n i : E), mul_comm]

/-- Normal-frame expansion of `projTangentTensor V` as `identityTensor - ∑ i, nᵢ♭ ⊗ nᵢ♭`. -/
theorem projTangentTensor_eq_identityTensor_sub_sum_outerProd {ι : Type*} [Fintype ι]
    (n : OrthonormalBasis ι ℝ Vᗮ) :
    projTangentTensor V =
      identityTensor -
        ∑ i : ι, outerProd (covectorOfVec E (n i : E)) (covectorOfVec E (n i : E)) := by
  rw [← projNormalTensor_eq_sum_outerProd V n,
    eq_sub_of_add_eq (projTangentTensor_add_projNormalTensor V)]

/-- Tangent-frame outer-product expansion of `projTangentTensor V`. -/
theorem projTangentTensor_eq_sum_outerProd {ι : Type*} [Fintype ι]
    (t : OrthonormalBasis ι ℝ V) :
    projTangentTensor V =
      ∑ i : ι, outerProd (covectorOfVec E (t i : E)) (covectorOfVec E (t i : E)) := by
  ext v; rw [projTangentTensor_apply, sum_apply]
  have ht : V.starProjection (v 1) = ∑ i : ι, ⟪(t i : E), v 1⟫_ℝ • (t i : E) := by
    simpa [projTangent_apply] using projTangent_apply_eq_sum V t (v 1)
  rw [ht, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, outerProd_apply, covectorOfVec_apply, covectorOfVec_apply,
    comp_castAdd_one_zero, comp_natAdd_one_zero, real_inner_comm (v 0) (t i : E), mul_comm]

end VectorProjectors

section RankTwoCircProd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma circProd_proj_eval (U W : Submodule ℝ E) (v : Fin 2 → E) :
    circProd (projTangentTensor U) (projTangentTensor W) v =
      ⟪U.starProjection (v 0), W.starProjection (v 1)⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  rw [circProd_eq_sum b, sum_apply]
  have hterm : ∀ i,
      outerProd (rightInsert (projTangentTensor U) (b i))
          ((projTangentTensor W).curryLeft (b i)) v =
        ⟪U.starProjection (v 0), b i⟫_ℝ * ⟪b i, W.starProjection (v 1)⟫_ℝ := by
    intro i
    rw [outerProd_apply, rightInsert_projTangentTensor, curryLeft_projTangentTensor,
      covectorOfVec_apply, covectorOfVec_apply, comp_castAdd_one_zero, comp_natAdd_one_zero,
      U.inner_starProjection_left_eq_right, real_inner_comm (b i) (U.starProjection (v 0)),
      W.inner_starProjection_left_eq_right]
  simp_rw [hterm, b.sum_inner_mul_inner]

@[simp] theorem circProd_projTangentTensor_self (V : Submodule ℝ E) :
    circProd (projTangentTensor V) (projTangentTensor V) = projTangentTensor V := by
  ext v
  rw [circProd_proj_eval, projTangentTensor_apply, V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem (v 1))]

@[simp] theorem circProd_projNormalTensor_self (V : Submodule ℝ E) :
    circProd (projNormalTensor V) (projNormalTensor V) = projNormalTensor V :=
  circProd_projTangentTensor_self Vᗮ

@[simp] theorem circProd_projTangentTensor_projNormalTensor (V : Submodule ℝ E) :
    circProd (projTangentTensor V) (projNormalTensor V) = 0 := by
  ext v
  change circProd (projTangentTensor V) (projTangentTensor Vᗮ) v = 0
  have hcomp : V.starProjection (Vᗮ.starProjection (v 1)) = 0 :=
    DFunLike.congr_fun (projTangent_comp_projNormal V) (v 1)
  rw [circProd_proj_eval, V.inner_starProjection_left_eq_right, hcomp, inner_zero_right]

@[simp] theorem circProd_projNormalTensor_projTangentTensor (V : Submodule ℝ E) :
    circProd (projNormalTensor V) (projTangentTensor V) = 0 := by
  ext v
  change circProd (projTangentTensor Vᗮ) (projTangentTensor V) v = 0
  have hcomp : Vᗮ.starProjection (V.starProjection (v 1)) = 0 :=
    DFunLike.congr_fun (projNormal_comp_projTangent V) (v 1)
  rw [circProd_proj_eval, Vᗮ.inner_starProjection_left_eq_right, hcomp, inner_zero_right]

end RankTwoCircProd

/-! ### Adapted orthonormal basis for `V ⊕ Vᗮ` -/

section AdaptedBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Combine orthonormal bases `t` of `V` and `n` of `Vᗮ` into an orthonormal basis of `E`
indexed by `ιₜ ⊕ ιₙ`. -/
def adaptedOrthonormalBasisOf {ιₜ ιₙ : Type*} [Fintype ιₜ] [Fintype ιₙ]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (t : OrthonormalBasis ιₜ ℝ V) (n : OrthonormalBasis ιₙ ℝ Vᗮ) :
    OrthonormalBasis (ιₜ ⊕ ιₙ) ℝ E :=
  OrthonormalBasis.mk
    (v := Sum.elim (fun i ↦ (t i : E)) (fun j ↦ (n j : E)))
    (by
      classical
      rw [orthonormal_iff_ite]
      rintro (i₁ | j₁) (i₂ | j₂)
      · simp [← Submodule.coe_inner, t.inner_eq_ite]
      · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal' V _).mp (n j₂).2 _ (t i₁).2)
      · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        exact (Submodule.mem_orthogonal' V _).mp (n j₁).2 _ (t i₂).2
      · simp [← Submodule.coe_inner, n.inner_eq_ite])
    (by
      intro x _
      rw [← V.starProjection_add_starProjection_orthogonal x]
      refine Submodule.add_mem _ ?_ ?_
      · have hrepr := projTangent_apply_eq_sum V t (V.starProjection x)
        rw [projTangent_apply, V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)]
          at hrepr
        rw [hrepr]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      · have hrepr := projNormal_apply_eq_sum V n (Vᗮ.starProjection x)
        rw [projNormal_apply, Vᗮ.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem x)]
          at hrepr
        rw [hrepr]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))

@[simp] theorem adaptedOrthonormalBasisOf_inl {ιₜ ιₙ : Type*} [Fintype ιₜ] [Fintype ιₙ]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (t : OrthonormalBasis ιₜ ℝ V) (n : OrthonormalBasis ιₙ ℝ Vᗮ) (i : ιₜ) :
    adaptedOrthonormalBasisOf V t n (Sum.inl i) = (t i : E) := by simp [adaptedOrthonormalBasisOf]

@[simp] theorem adaptedOrthonormalBasisOf_inr {ιₜ ιₙ : Type*} [Fintype ιₜ] [Fintype ιₙ]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (t : OrthonormalBasis ιₜ ℝ V) (n : OrthonormalBasis ιₙ ℝ Vᗮ) (j : ιₙ) :
    adaptedOrthonormalBasisOf V t n (Sum.inr j) = (n j : E) := by simp [adaptedOrthonormalBasisOf]

/-- Canonical adapted orthonormal basis of a finite-dimensional inner product space `E` relative
to a subspace `V`, with `Sum.inl` indexing `V` and `Sum.inr` indexing `Vᗮ`. -/
def adaptedOrthonormalBasis [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    OrthonormalBasis (Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ Vᗮ)) ℝ E :=
  adaptedOrthonormalBasisOf V (stdOrthonormalBasis ℝ V) (stdOrthonormalBasis ℝ Vᗮ)

theorem adaptedOrthonormalBasis_inl [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (i : Fin (Module.finrank ℝ V)) :
    adaptedOrthonormalBasis V (Sum.inl i) = (stdOrthonormalBasis ℝ V i : E) :=
  adaptedOrthonormalBasisOf_inl V (stdOrthonormalBasis ℝ V) (stdOrthonormalBasis ℝ Vᗮ) i

theorem adaptedOrthonormalBasis_inr [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (j : Fin (Module.finrank ℝ Vᗮ)) :
    adaptedOrthonormalBasis V (Sum.inr j) = (stdOrthonormalBasis ℝ Vᗮ j : E) :=
  adaptedOrthonormalBasisOf_inr V (stdOrthonormalBasis ℝ V) (stdOrthonormalBasis ℝ Vᗮ) j

theorem adaptedOrthonormalBasis_inl_mem [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (i : Fin (Module.finrank ℝ V)) : adaptedOrthonormalBasis V (Sum.inl i) ∈ V := by
  rw [adaptedOrthonormalBasis_inl]; exact (stdOrthonormalBasis ℝ V i).2

theorem adaptedOrthonormalBasis_inr_mem [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (j : Fin (Module.finrank ℝ Vᗮ)) : adaptedOrthonormalBasis V (Sum.inr j) ∈ Vᗮ := by
  rw [adaptedOrthonormalBasis_inr]; exact (stdOrthonormalBasis ℝ Vᗮ j).2

@[simp] theorem starProjection_adaptedOrthonormalBasis_inl [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (i : Fin (Module.finrank ℝ V)) :
    V.starProjection (adaptedOrthonormalBasis V (Sum.inl i)) =
      adaptedOrthonormalBasis V (Sum.inl i) :=
  V.starProjection_eq_self_iff.mpr (adaptedOrthonormalBasis_inl_mem V i)

@[simp] theorem starProjection_adaptedOrthonormalBasis_inr [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (j : Fin (Module.finrank ℝ Vᗮ)) :
    V.starProjection (adaptedOrthonormalBasis V (Sum.inr j)) = 0 :=
  V.starProjection_apply_eq_zero_iff.mpr (adaptedOrthonormalBasis_inr_mem V j)

private lemma adapted_multiIndex_dichotomy [FiniteDimensional ℝ E] (V : Submodule ℝ E) {s : ℕ}
    (f : Fin s → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ Vᗮ)) :
    (V.starProjection ∘ adaptedOrthonormalBasis V ∘ f = adaptedOrthonormalBasis V ∘ f) ∨
      ∃ k : Fin s, V.starProjection (adaptedOrthonormalBasis V (f k)) = 0 := by
  by_cases h : ∀ k : Fin s, ∃ i, f k = Sum.inl i
  · left; ext k; obtain ⟨i, hi⟩ := h k; simp [hi]
  · right; push Not at h; obtain ⟨k, hk⟩ := h
    cases hfk : f k with
    | inl i => exact (hk i hfk).elim
    | inr j => exact ⟨k, by simp [hfk]⟩

end AdaptedBasis

/-! ### Tangential tensor subspace (`IsTangentialTensor`, `tangentialSubmodule`, `tensorProj`) -/

section TangentialTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A rank-`q` tensor `T` is tangential to `V` if evaluating on `v` agrees with evaluating on the
projected tuple `V.starProjection ∘ v`. -/
def IsTangentialTensor (V : Submodule ℝ E) [V.HasOrthogonalProjection] {q : ℕ}
    (T : Tensor E q) : Prop :=
  ∀ v : Fin q → E, T v = T (V.starProjection ∘ v)

variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

theorem isTangentialTensor_def {q : ℕ} (T : Tensor E q) :
    IsTangentialTensor V T ↔ ∀ v : Fin q → E, T v = T (V.starProjection ∘ v) := Iff.rfl

theorem isTangentialTensor_iff {q : ℕ} (T : Tensor E q) :
    IsTangentialTensor V T ↔ ∀ v : Fin q → E, T v = T (V.starProjection ∘ v) := Iff.rfl

private lemma tensor_eq_proj_of_update_normal {q : ℕ} (T : Tensor E q)
    (h : ∀ (k : Fin q) (v : Fin q → E) (w : E), w ∈ Vᗮ → T (Function.update v k w) = 0)
    (v : Fin q → E) : T v = T (V.starProjection ∘ v) := by
  let w : ℕ → Fin q → E := fun m k ↦ if k.1 < m then V.starProjection (v k) else v k
  have hw : ∀ m ≤ q, T v = T (w m) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm_le : m ≤ q := Nat.le_of_succ_le hm
      let k : Fin q := ⟨m, hm⟩
      have hupd1 : w m = Function.update (w (m + 1)) k (v k) := by
        ext j; by_cases hj : j = k
        · subst hj; simp [w, k]
        · have hlt : j.1 < m + 1 ↔ j.1 < m := by
            have hjne : j.1 ≠ m := fun hval ↦ hj (Fin.ext hval); omega
          rw [Function.update_of_ne hj]; dsimp only [w]; rw [if_congr hlt rfl rfl]
      have hupd2 : w (m + 1) = Function.update (w (m + 1)) k (V.starProjection (v k)) := by
        ext j; by_cases hj : j = k <;> simp [w, k, hj]
      have hdiff : T (w m) - T (w (m + 1)) = 0 := by
        rw [hupd1]; nth_rw 2 [hupd2]; rw [← T.map_update_sub]
        exact h k (w (m + 1)) (v k - V.starProjection (v k)) (V.sub_starProjection_mem_orthogonal _)
      rw [ih hm_le, sub_eq_zero.mp hdiff]
  have hq : w q = V.starProjection ∘ v := by ext k; simp [w, k.isLt]
  rw [hw q le_rfl, hq]

/-- A tensor is tangential to `V` iff replacing any slot by a normal vector in `Vᗮ` vanishes. -/
theorem isTangentialTensor_iff_update_normal_eq_zero {q : ℕ} (T : Tensor E q) :
    IsTangentialTensor V T ↔
      ∀ (k : Fin q) (v : Fin q → E) (w : E), w ∈ Vᗮ → T (Function.update v k w) = 0 := by
  refine ⟨fun hT k v w hw ↦ ?_, fun h v ↦ tensor_eq_proj_of_update_normal V T h v⟩
  rw [hT (Function.update v k w)]
  exact T.map_coord_zero k (by simp [V.starProjection_apply_eq_zero_iff.mpr hw])

theorem isTangentialTensor_iff_normal_eq_zero {q : ℕ} (T : Tensor E q) :
    IsTangentialTensor V T ↔ ∀ (k : Fin q) (v : Fin q → E), v k ∈ Vᗮ → T v = 0 := by
  rw [isTangentialTensor_iff_update_normal_eq_zero]
  refine ⟨fun h k v hvk ↦ ?_, fun h k v w hw ↦ h k (Function.update v k w) (by simpa)⟩
  rw [← Function.update_eq_self k v]; exact h k v (v k) hvk

/-- A tangential tensor vanishes whenever any slot is evaluated on a vector in `Vᗮ`. -/
theorem IsTangentialTensor.eq_zero_of_mem_orthogonal {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {q : ℕ} {T : Tensor E q} (hT : IsTangentialTensor V T)
    {k : Fin q} {v : Fin q → E} (hvk : v k ∈ Vᗮ) : T v = 0 :=
  (isTangentialTensor_iff_normal_eq_zero V T).mp hT k v hvk

/-- Every rank-`0` tensor is tangential to `V`. -/
theorem isTangentialTensor_zero (c : Tensor E 0) : IsTangentialTensor V c :=
  fun _ ↦ congrArg c (Subsingleton.elim _ _)

/-- Recursive characterization of tangential `(q + 1)`-tensors: every left-curried row is
tangential and normal vectors in slot `0` annihilate `T`. -/
theorem isTangentialTensor_succ_iff {q : ℕ} (T : Tensor E (q + 1)) :
    IsTangentialTensor V T ↔
      (∀ v : E, IsTangentialTensor V (T.curryLeft v)) ∧ (∀ w ∈ Vᗮ, T.curryLeft w = 0) := by
  refine ⟨fun hT ↦ ⟨fun v m ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨hrow, hnorm⟩ v ↦ ?_⟩
  · calc (T.curryLeft v) m = T (Fin.cons v m) := rfl
      _ = T (V.starProjection ∘ Fin.cons v m) := hT _
      _ = T (Fin.cons (V.starProjection v) (V.starProjection ∘ m)) := by rw [← Fin.comp_cons]
      _ = T (V.starProjection ∘ Fin.cons v (V.starProjection ∘ m)) := by
          congr 1; ext i; cases i using Fin.cases with
          | zero => simp
          | succ j => exact (V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _)).symm
      _ = (T.curryLeft v) (V.starProjection ∘ m) := (hT _).symm
  · ext m; exact hT.eq_zero_of_mem_orthogonal (k := 0) (v := Fin.cons w m) hw
  · have h0 : T.curryLeft (Vᗮ.starProjection (v 0)) = 0 :=
      hnorm _ (Vᗮ.starProjection_apply_mem (v 0))
    calc T v = T.curryLeft (v 0) (Fin.tail v) := by
          change T v = T (Fin.cons (v 0) (Fin.tail v)); rw [Fin.cons_self_tail]
      _ = T.curryLeft (V.starProjection (v 0) + Vᗮ.starProjection (v 0)) (Fin.tail v) := by
          rw [V.starProjection_add_starProjection_orthogonal]
      _ = T.curryLeft (V.starProjection (v 0)) (Fin.tail v) := by
          rw [map_add, add_apply, h0, zero_apply, add_zero]
      _ = T.curryLeft (V.starProjection (v 0)) (V.starProjection ∘ Fin.tail v) :=
          hrow (V.starProjection (v 0)) (Fin.tail v)
      _ = T (V.starProjection ∘ v) := by
          change T (Fin.cons (V.starProjection (v 0)) (V.starProjection ∘ Fin.tail v)) = _
          rw [← Fin.comp_cons, Fin.cons_self_tail]

/-- Normal-frame recursive characterization along any orthonormal basis `n` of `Vᗮ`. -/
theorem isTangentialTensor_succ_iff_normalBasis {ι : Type*} [Fintype ι]
    (n : OrthonormalBasis ι ℝ Vᗮ) {q : ℕ} (T : Tensor E (q + 1)) :
    IsTangentialTensor V T ↔
      (∀ v : E, IsTangentialTensor V (T.curryLeft v)) ∧ (∀ i : ι, T.curryLeft (n i : E) = 0) := by
  rw [isTangentialTensor_succ_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h (n i : E) (n i).2, fun h w hw ↦ ?_⟩
  have hrepr : w = ∑ i : ι, ⟪(n i : E), w⟫_ℝ • (n i : E) := by
    simpa [projNormal_apply, Vᗮ.starProjection_eq_self_iff.mpr hw] using
      projNormal_apply_eq_sum V n w
  rw [hrepr, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h i, smul_zero]

/-- Row-component recursive characterization along any orthonormal basis `b` of `E`. -/
theorem isTangentialTensor_succ_iff_rowComponents {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {q : ℕ} (T : Tensor E (q + 1)) :
    IsTangentialTensor V T ↔
      (∀ i : ι, IsTangentialTensor V (rowComponents b T i)) ∧ (∀ w ∈ Vᗮ, T.curryLeft w = 0) := by
  rw [isTangentialTensor_succ_iff]
  refine and_congr_left fun _ ↦ ⟨fun h i ↦ h (b i), fun h v u ↦ ?_⟩
  have hv : T.curryLeft v = ∑ i : ι, ⟪b i, v⟫_ℝ • rowComponents b T i := by
    rw [← leftInsert_def, leftInsert_eq_sum_rowComponents b T v]
  rw [hv, sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_apply, smul_eq_mul]; rw [h i u]

theorem isTangentialTensor_zero_tensor (q : ℕ) : IsTangentialTensor V (0 : Tensor E q) :=
  fun _ ↦ by simp

theorem IsTangentialTensor.add {V : Submodule ℝ E} [V.HasOrthogonalProjection] {q : ℕ}
    {S T : Tensor E q} (hS : IsTangentialTensor V S) (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (S + T) := fun v ↦ by simp [hS v, hT v]

theorem IsTangentialTensor.smul {V : Submodule ℝ E} [V.HasOrthogonalProjection] {q : ℕ}
    (c : ℝ) {T : Tensor E q} (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (c • T) := fun v ↦ by simp [hT v]

theorem IsTangentialTensor.neg {V : Submodule ℝ E} [V.HasOrthogonalProjection] {q : ℕ}
    {T : Tensor E q} (hT : IsTangentialTensor V T) : IsTangentialTensor V (-T) :=
  fun v ↦ by simp [hT v]

theorem IsTangentialTensor.sub {V : Submodule ℝ E} [V.HasOrthogonalProjection] {q : ℕ}
    {S T : Tensor E q} (hS : IsTangentialTensor V S) (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (S - T) := fun v ↦ by simp [hS v, hT v]

theorem IsTangentialTensor.sum {V : Submodule ℝ E} [V.HasOrthogonalProjection] {ι : Type*}
    {q : ℕ} (s : Finset ι) {f : ι → Tensor E q} (hf : ∀ i ∈ s, IsTangentialTensor V (f i)) :
    IsTangentialTensor V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => intro _; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsTangentialTensor.castTensor {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {q₁ q₂ : ℕ} (h : q₁ = q₂) {T : Tensor E q₁} (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (castTensor E h T) := fun v ↦ by
  simp only [castTensor_apply]; exact hT (v ∘ Fin.cast h)

theorem isTangentialTensor_castTensor_iff {q₁ q₂ : ℕ} (h : q₁ = q₂) (T : Tensor E q₁) :
    IsTangentialTensor V (castTensor E h T) ↔ IsTangentialTensor V T := by
  refine ⟨fun hC v ↦ ?_, fun hT ↦ hT.castTensor h⟩
  have hC' := hC (v ∘ Fin.cast h.symm)
  simp only [castTensor_apply] at hC'
  have h1 : (v ∘ Fin.cast h.symm) ∘ Fin.cast h = v := by ext i; simp
  have h2 : (V.starProjection ∘ (v ∘ Fin.cast h.symm)) ∘ Fin.cast h = V.starProjection ∘ v := by
    ext i; simp
  rwa [h1, h2] at hC'

theorem IsTangentialTensor.outerProd {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {s q : ℕ} {S : Tensor E s} {T : Tensor E q}
    (hS : IsTangentialTensor V S) (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (outerProd S T) := fun v ↦ by
  simp only [outerProd_apply]; rw [hS (v ∘ Fin.castAdd q), hT (v ∘ Fin.natAdd s)]; rfl

theorem IsTangentialTensor.transposeTensor {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {T : Tensor E 2} (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (transposeTensor T) := fun v ↦ by
  simp only [transposeTensor_apply]
  have hswap : ![(V.starProjection ∘ v) 1, (V.starProjection ∘ v) 0] =
      V.starProjection ∘ ![v 1, v 0] := by ext i; fin_cases i <;> rfl
  rw [hswap]; exact hT ![v 1, v 0]

theorem isTangentialTensor_transposeTensor_iff (T : Tensor E 2) :
    IsTangentialTensor V (transposeTensor T) ↔ IsTangentialTensor V T :=
  ⟨fun hT ↦ by simpa using hT.transposeTensor, fun hT ↦ hT.transposeTensor⟩

theorem isTangentialTensor_covectorOfVec_iff (u : E) :
    IsTangentialTensor V (covectorOfVec E u) ↔ u ∈ V := by
  refine ⟨fun h ↦ V.starProjection_eq_self_iff.mp ?_, fun hu v ↦ ?_⟩
  · refine ext_inner_right ℝ fun w ↦ ?_
    rw [V.inner_starProjection_left_eq_right]
    exact (h (fun _ ↦ w)).symm
  · rw [covectorOfVec_apply, covectorOfVec_apply, Function.comp_apply,
      ← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hu]

/-- The rank-`2` tangential projector tensor `projTangentTensor V` is tangential to `V`. -/
theorem isTangentialTensor_projTangentTensor : IsTangentialTensor V (projTangentTensor V) :=
  fun v ↦ by
    simp [V.inner_starProjection_left_eq_right,
      V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem (v 1))]

/-- Submodule of rank-`q` tensors tangential to `V`. -/
def tangentialSubmodule (q : ℕ) : Submodule ℝ (Tensor E q) where
  carrier := { T | IsTangentialTensor V T }
  zero_mem' := isTangentialTensor_zero_tensor V q
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

theorem tangentialSubmodule_def (q : ℕ) :
    (tangentialSubmodule V q : Set (Tensor E q)) = { T | IsTangentialTensor V T } := rfl

@[simp] theorem mem_tangentialSubmodule_iff {q : ℕ} {T : Tensor E q} :
    T ∈ tangentialSubmodule V q ↔ IsTangentialTensor V T := Iff.rfl

/-- Orthogonal projection of a rank-`q` tensor `T` onto the tangential tensor subspace `V`. -/
def tensorProj {q : ℕ} (T : Tensor E q) : Tensor E q :=
  T.compContinuousLinearMap fun _ ↦ V.starProjection

/-- Rank-`q` tangential projection operator as a continuous linear map
`Tensor E q →L[ℝ] Tensor E q`. -/
def tensorProjLM (q : ℕ) : Tensor E q →L[ℝ] Tensor E q :=
  ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ V.starProjection

theorem tensorProj_def {q : ℕ} (T : Tensor E q) :
    tensorProj V T = T.compContinuousLinearMap fun _ ↦ V.starProjection := rfl

theorem tensorProjLM_def (q : ℕ) :
    tensorProjLM V q = ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ V.starProjection :=
  rfl

@[simp] theorem tensorProj_apply {q : ℕ} (T : Tensor E q) (v : Fin q → E) :
    tensorProj V T v = T (V.starProjection ∘ v) := rfl

@[simp] theorem tensorProjLM_apply (q : ℕ) (T : Tensor E q) :
    tensorProjLM V q T = tensorProj V T := rfl

/-- The operator norm of `tensorProjLM V q` is at most `1`. -/
theorem norm_tensorProjLM_le (q : ℕ) : ‖tensorProjLM V q‖ ≤ 1 := by
  rw [tensorProjLM_def]
  calc ‖ContinuousMultilinearMap.compContinuousLinearMapL
        (F := ℝ) (fun _ : Fin q ↦ V.starProjection)‖
      ≤ ∏ _ : Fin q, ‖V.starProjection‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMapL_le _ _
    _ ≤ ∏ _ : Fin q, (1 : ℝ) := by gcongr; exact V.starProjection_norm_le
    _ = 1 := by simp

/-- Tangential tensor projection is norm non-increasing: `‖tensorProj V T‖ ≤ ‖T‖`. -/
theorem norm_tensorProj_le {q : ℕ} (T : Tensor E q) : ‖tensorProj V T‖ ≤ ‖T‖ := by
  calc ‖tensorProj V T‖ = ‖tensorProjLM V q T‖ := rfl
    _ ≤ ‖tensorProjLM V q‖ * ‖T‖ := (tensorProjLM V q).le_opNorm T
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right (norm_tensorProjLM_le V q) (norm_nonneg T)
    _ = ‖T‖ := one_mul _

@[simp] theorem tensorProj_add {q : ℕ} (S T : Tensor E q) :
    tensorProj V (S + T) = tensorProj V S + tensorProj V T := by ext v; simp

@[simp] theorem tensorProj_smul {q : ℕ} (c : ℝ) (T : Tensor E q) :
    tensorProj V (c • T) = c • tensorProj V T := by ext v; simp

@[simp] theorem tensorProj_sub {q : ℕ} (S T : Tensor E q) :
    tensorProj V (S - T) = tensorProj V S - tensorProj V T := by ext v; simp

@[simp] theorem tensorProj_neg {q : ℕ} (T : Tensor E q) :
    tensorProj V (-T) = -tensorProj V T := by ext v; simp

@[simp] theorem tensorProj_zero {q : ℕ} :
    tensorProj V (0 : Tensor E q) = 0 := by ext v; simp

theorem tensorProj_sum {ι : Type*} {q : ℕ} (s : Finset ι) (f : ι → Tensor E q) :
    tensorProj V (∑ i ∈ s, f i) = ∑ i ∈ s, tensorProj V (f i) :=
  map_sum (tensorProjLM V q) f s

@[simp] theorem tensorProj_zero_rank (c : Tensor E 0) : tensorProj V c = c := by
  ext v; simp [Subsingleton.elim _ v]

@[simp] theorem tensorProj_covectorOfVec (u : E) :
    tensorProj V (covectorOfVec E u) = covectorOfVec E (V.starProjection u) := by
  ext v; simp [V.inner_starProjection_left_eq_right]

@[simp] theorem tensorProj_identityTensor :
    tensorProj V (identityTensor (E := E)) = projTangentTensor V := by
  ext v
  simp [V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem (v 1))]

@[simp] theorem tensorProj_idem {q : ℕ} (T : Tensor E q) :
    tensorProj V (tensorProj V T) = tensorProj V T := by
  ext v; simp only [tensorProj_apply]; congr 1; ext i
  exact V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem (v i))

/-- Every projected tensor `tensorProj V T` lies in the tangential subspace. -/
theorem isTangentialTensor_tensorProj {q : ℕ} (T : Tensor E q) :
    IsTangentialTensor V (tensorProj V T) := fun v ↦ by
  change tensorProj V T v = tensorProj V (tensorProj V T) v; rw [tensorProj_idem]

theorem isTangentialTensor_iff_tensorProj_eq {q : ℕ} (T : Tensor E q) :
    IsTangentialTensor V T ↔ tensorProj V T = T :=
  ⟨fun h ↦ by ext v; exact (h v).symm, fun h ↦ h ▸ isTangentialTensor_tensorProj V T⟩

@[simp] theorem tensorProj_eq_self_iff {q : ℕ} (T : Tensor E q) :
    tensorProj V T = T ↔ IsTangentialTensor V T :=
  (isTangentialTensor_iff_tensorProj_eq V T).symm

/-- A tangential tensor is fixed by `tensorProj V`. -/
theorem tensorProj_eq_self {V : Submodule ℝ E} [V.HasOrthogonalProjection] {q : ℕ}
    {T : Tensor E q} (hT : IsTangentialTensor V T) : tensorProj V T = T :=
  (isTangentialTensor_iff_tensorProj_eq V T).mp hT

/-- Left currying commutes with `tensorProj V` after projecting the inserted vector onto `V`. -/
theorem curryLeft_tensorProj {q : ℕ} (T : Tensor E (q + 1)) (v : E) :
    (tensorProj V T).curryLeft v = tensorProj V (T.curryLeft (V.starProjection v)) := by
  ext m; simp only [ContinuousMultilinearMap.curryLeft_apply, tensorProj_apply, Fin.comp_cons]

/-- Right insertion into `tensorProj V T` projects both `T` and the inserted vector onto `V`. -/
theorem rightInsert_tensorProj {q : ℕ} (T : Tensor E (q + 1)) (v : E) :
    rightInsert (tensorProj V T) v = tensorProj V (rightInsert T (V.starProjection v)) := by
  ext m; simp only [rightInsert_apply, tensorProj_apply, Fin.comp_snoc]

/-- When `v ∈ V`, right insertion commutes with `tensorProj V`. -/
theorem rightInsert_tensorProj_of_mem {q : ℕ} (T : Tensor E (q + 1)) {v : E} (hv : v ∈ V) :
    rightInsert (tensorProj V T) v = tensorProj V (rightInsert T v) := by
  rw [rightInsert_tensorProj, V.starProjection_eq_self_iff.mpr hv]

/-- Projection distributes over `outerProd`. -/
theorem outerProd_tensorProj {s q : ℕ} (S : Tensor E s) (T : Tensor E q) :
    tensorProj V (outerProd S T) = outerProd (tensorProj V S) (tensorProj V T) := by
  ext v; simp [outerProd_apply]; rfl

/-- Projection commutes with rank reindexing `castTensor`. -/
theorem tensorProj_castTensor {q₁ q₂ : ℕ} (h : q₁ = q₂) (T : Tensor E q₁) :
    tensorProj V (castTensor E h T) = castTensor E h (tensorProj V T) := by
  ext v; simp [castTensor_apply]; rfl

/-- Projection commutes with rank-`2` transposition. -/
theorem tensorProj_transposeTensor (T : Tensor E 2) :
    tensorProj V (transposeTensor T) = transposeTensor (tensorProj V T) := by
  ext v; simp only [tensorProj_apply, transposeTensor_apply]
  congr 1; ext i; fin_cases i <;> rfl

end TangentialTensors

/-! ### Normal-frame subtraction and recursive two-step projection algorithm -/

section NormalSubtract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal-frame first-slot subtraction `T_n := T - ∑ i, nᵢ♭ ⊗ T(nᵢ)` along an orthonormal basis
`n` of `Vᗮ`. -/
def normalSubtract {ι : Type*} [Fintype ι] (V : Submodule ℝ E) (n : OrthonormalBasis ι ℝ Vᗮ)
    {q : ℕ} (T : Tensor E (q + 1)) : Tensor E (q + 1) :=
  T - ∑ i : ι, castTensor E (Nat.add_comm 1 q)
    (outerProd (covectorOfVec E (n i : E)) (T.curryLeft (n i : E)))

theorem normalSubtract_def {ι : Type*} [Fintype ι] (V : Submodule ℝ E)
    (n : OrthonormalBasis ι ℝ Vᗮ) {q : ℕ} (T : Tensor E (q + 1)) :
    normalSubtract V n T = T - ∑ i : ι, castTensor E (Nat.add_comm 1 q)
      (outerProd (covectorOfVec E (n i : E)) (T.curryLeft (n i : E))) := rfl

/-- Left currying `normalSubtract V n T` at `v` equals `T.curryLeft (V.starProjection v)`. -/
theorem curryLeft_normalSubtract {ι : Type*} [Fintype ι] (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (n : OrthonormalBasis ι ℝ Vᗮ) {q : ℕ}
    (T : Tensor E (q + 1)) (v : E) :
    (normalSubtract V n T).curryLeft v = T.curryLeft (V.starProjection v) := by
  ext m
  simp only [ContinuousMultilinearMap.curryLeft_apply, normalSubtract_def, sub_apply, sum_apply]
  have hterm : ∀ i : ι,
      castTensor E (Nat.add_comm 1 q)
          (outerProd (covectorOfVec E (n i : E)) (T.curryLeft (n i : E))) (Fin.cons v m) =
        (⟪(n i : E), v⟫_ℝ • T.curryLeft (n i : E)) m := by
    intro i
    change (castTensor E (Nat.add_comm 1 q)
      (outerProd (covectorOfVec E (n i : E)) (T.curryLeft (n i : E)))).curryLeft v m = _
    rw [curryLeft_outerProd_one, covectorOfVec_apply]
  simp_rw [hterm, ← sum_apply]
  have hsum : ∑ i : ι, ⟪(n i : E), v⟫_ℝ • T.curryLeft (n i : E) =
      T.curryLeft (∑ i : ι, ⟪(n i : E), v⟫_ℝ • (n i : E)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  rw [hsum, ← ContinuousMultilinearMap.curryLeft_apply, ← sub_apply, ← map_sub,
    ← projTangent_apply_eq_sub_sum V n v, projTangent_apply]
  rfl

/-- Evaluation formula for `normalSubtract V n T`: it projects the first argument onto `V`. -/
theorem normalSubtract_apply {ι : Type*} [Fintype ι] (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (n : OrthonormalBasis ι ℝ Vᗮ) {q : ℕ}
    (T : Tensor E (q + 1)) (v : Fin (q + 1) → E) :
    normalSubtract V n T v = T (Fin.cons (V.starProjection (v 0)) (Fin.tail v)) := by
  have h := congrArg (fun f : Tensor E q ↦ f (Fin.tail v)) (curryLeft_normalSubtract V n T (v 0))
  simpa only [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail] using h

/-- `normalSubtract V n T` is independent of the choice of orthonormal basis `n` of `Vᗮ`. -/
theorem normalSubtract_indep {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (n₁ : OrthonormalBasis ι₁ ℝ Vᗮ)
    (n₂ : OrthonormalBasis ι₂ ℝ Vᗮ) {q : ℕ} (T : Tensor E (q + 1)) :
    normalSubtract V n₁ T = normalSubtract V n₂ T := by
  ext v; rw [normalSubtract_apply, normalSubtract_apply]

/-- On rank-`1` covectors, `normalSubtract` agrees with `tensorProj`. -/
theorem normalSubtract_covectorOfVec {ι : Type*} [Fintype ι] (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (n : OrthonormalBasis ι ℝ Vᗮ) (u : E) :
    normalSubtract V n (covectorOfVec E u) = covectorOfVec E (V.starProjection u) := by
  ext v; rw [normalSubtract_apply, covectorOfVec_apply, covectorOfVec_apply, Fin.cons_zero,
    V.inner_starProjection_left_eq_right]

/-- If every row `T.curryLeft v` is tangential, then `normalSubtract V n T` is tangential. -/
theorem isTangentialTensor_normalSubtract_of_curryLeft {ι : Type*} [Fintype ι]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] (n : OrthonormalBasis ι ℝ Vᗮ)
    {q : ℕ} {T : Tensor E (q + 1)} (h : ∀ v : E, IsTangentialTensor V (T.curryLeft v)) :
    IsTangentialTensor V (normalSubtract V n T) := fun v ↦ by
  rw [normalSubtract_apply, normalSubtract_apply, Function.comp_apply,
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem (v 0))]
  exact h (V.starProjection (v 0)) (Fin.tail v)

/-- Recursive row formula for `tensorProj` via `normalSubtract`. -/
theorem curryLeft_tensorProj_eq_normalSubtract {ι : Type*} [Fintype ι] (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (n : OrthonormalBasis ι ℝ Vᗮ) {q : ℕ}
    (T : Tensor E (q + 1)) (v : E) :
    (tensorProj V T).curryLeft v = tensorProj V ((normalSubtract V n T).curryLeft v) := by
  rw [curryLeft_tensorProj, curryLeft_normalSubtract]

/-- Expanded normal-frame row formula for `tensorProj`: subtracting the projected normal rows. -/
theorem curryLeft_tensorProj_eq_sub_sum {ι : Type*} [Fintype ι] (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (n : OrthonormalBasis ι ℝ Vᗮ) {q : ℕ}
    (T : Tensor E (q + 1)) (v : E) :
    (tensorProj V T).curryLeft v =
      tensorProj V (T.curryLeft v) -
        ∑ i : ι, ⟪(n i : E), v⟫_ℝ • tensorProj V (T.curryLeft (n i : E)) := by
  ext m
  rw [curryLeft_tensorProj_eq_normalSubtract V n T v]
  simp only [tensorProj_apply, ContinuousMultilinearMap.curryLeft_apply, normalSubtract_def,
    sub_apply, sum_apply, smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (castTensor E (Nat.add_comm 1 q)
      (outerProd (covectorOfVec E (n i : E)) (T.curryLeft (n i : E)))).curryLeft v
      (V.starProjection ∘ m) = _
  rw [curryLeft_outerProd_one, covectorOfVec_apply, smul_apply, smul_eq_mul]
  rfl

/-- **Recursive two-step projection algorithm**: projecting `T : Tensor E (q + 1)` onto `V`
equals first projecting its row components along any orthonormal basis `b` of `E`, and then
applying `normalSubtract V n` along any orthonormal basis `n` of `Vᗮ`. -/
theorem tensorProj_eq_normalSubtract_rowComponents {ιb ιn : Type*} [Fintype ιb] [Fintype ιn]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] (b : OrthonormalBasis ιb ℝ E)
    (n : OrthonormalBasis ιn ℝ Vᗮ) {q : ℕ} (T : Tensor E (q + 1)) :
    tensorProj V T =
      normalSubtract V n (ofRowComponents b fun i ↦ tensorProj V (rowComponents b T i)) := by
  let tildeT : Tensor E (q + 1) := ofRowComponents b fun i ↦ tensorProj V (rowComponents b T i)
  have htilde : ∀ w : E, tildeT.curryLeft w = tensorProj V (T.curryLeft w) := by
    intro w
    rw [← leftInsert_def, leftInsert_eq_sum_rowComponents b tildeT w,
      rowComponents_ofRowComponents]
    have hsum : ∑ i : ιb, ⟪b i, w⟫_ℝ • tensorProj V (rowComponents b T i) =
        tensorProj V (∑ i : ιb, ⟪b i, w⟫_ℝ • rowComponents b T i) := by
      rw [tensorProj_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (tensorProj_smul V _ _).symm
    rw [hsum, ← leftInsert_eq_sum_rowComponents b T w, leftInsert_def]
  ext v
  have h1 := congrArg (fun f : Tensor E q ↦ f (Fin.tail v)) (curryLeft_tensorProj V T (v 0))
  have h2 := congrArg (fun f : Tensor E q ↦ f (Fin.tail v))
    (curryLeft_normalSubtract V n tildeT (v 0))
  simp only [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail] at h1 h2
  rw [← htilde (V.starProjection (v 0))] at h1
  exact h1.trans h2.symm

end NormalSubtract

/-! ### Rank-2 `circProd` characterization, Frobenius self-adjointness, and orthogonality -/

section FrobeniusProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Contracting `projTangentTensor V` on the left with `S` projects slot `0` of `S` onto `V`. -/
theorem circProd_projTangentTensor_left_apply (V : Submodule ℝ E) {s : ℕ}
    (S : Tensor E (s + 1)) (v : Fin (1 + s) → E) :
    circProd (projTangentTensor V) S v =
      S (Fin.cons (V.starProjection (v 0)) (v ∘ Fin.natAdd 1)) := by
  let b := stdOrthonormalBasis ℝ E
  rw [circProd_eq_sum b, sum_apply]
  have hterm : ∀ i,
      outerProd (rightInsert (projTangentTensor V) (b i)) (S.curryLeft (b i)) v =
        S.curryLeft (⟪b i, V.starProjection (v 0)⟫_ℝ • b i) (v ∘ Fin.natAdd 1) := by
    intro i
    rw [outerProd_apply, rightInsert_projTangentTensor, covectorOfVec_apply,
      show (v ∘ Fin.castAdd s) 0 = v 0 from congrArg v (Fin.ext rfl),
      V.inner_starProjection_left_eq_right, real_inner_comm (V.starProjection (v 0)) (b i),
      map_smul, smul_apply, smul_eq_mul]
  simp_rw [hterm, ← sum_apply]
  rw [← map_sum S.curryLeft, b.sum_repr' (V.starProjection (v 0)),
    ContinuousMultilinearMap.curryLeft_apply]

/-- Contracting `T` on the right with `projTangentTensor V` projects the last slot onto `V`. -/
theorem circProd_projTangentTensor_right_apply (V : Submodule ℝ E) {q : ℕ}
    (T : Tensor E (q + 1)) (v : Fin (q + 1) → E) :
    circProd T (projTangentTensor V) v =
      T (Fin.snoc (Fin.init v) (V.starProjection (v (Fin.last q)))) := by
  let b := stdOrthonormalBasis ℝ E
  rw [circProd_eq_sum b, sum_apply]
  have hterm : ∀ i,
      outerProd (rightInsert T (b i)) ((projTangentTensor V).curryLeft (b i)) v =
        T.curryRight (Fin.init v) (⟪b i, V.starProjection (v (Fin.last q))⟫_ℝ • b i) := by
    intro i
    rw [outerProd_apply, rightInsert_apply, curryLeft_projTangentTensor, covectorOfVec_apply]
    have hlast : (v ∘ Fin.natAdd q) 0 = v (Fin.last q) := congrArg v (Fin.ext (Nat.add_zero q))
    have hinit : v ∘ Fin.castAdd 1 = Fin.init v := by ext k; rfl
    rw [hinit, hlast, V.inner_starProjection_left_eq_right,
      real_inner_comm (V.starProjection (v (Fin.last q))) (b i), mul_comm,
      ← ContinuousMultilinearMap.curryRight_apply, map_smul, smul_eq_mul]
  simp_rw [hterm]
  rw [← map_sum (T.curryRight (Fin.init v)), b.sum_repr' (V.starProjection (v (Fin.last q))),
    ContinuousMultilinearMap.curryRight_apply]

/-- Sandwich `circProd` formula:
`tensorProj V A = (projTangentTensor V) ○ A ○ (projTangentTensor V)`. -/
theorem tensorProj_two_rank (V : Submodule ℝ E) (A : Tensor E 2) :
    tensorProj V A = circProd (circProd (projTangentTensor V) A) (projTangentTensor V) := by
  ext v
  rw [tensorProj_apply, circProd_projTangentTensor_right_apply,
    circProd_projTangentTensor_left_apply]
  congr 1; ext i; fin_cases i <;> rfl

/-- Frobenius self-adjointness: `frobInner (tensorProj V S) T = frobInner S (tensorProj V T)`. -/
theorem frobInner_tensorProj_left (V : Submodule ℝ E) {q : ℕ} (S T : Tensor E q) :
    frobInner (tensorProj V S) T = frobInner S (tensorProj V T) := by
  let b := adaptedOrthonormalBasis V
  rw [frobInner_eq_sum_basis b, frobInner_eq_sum_basis b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [tensorProj_apply]
  rcases adapted_multiIndex_dichotomy V f with hf | ⟨k, hk⟩
  · rw [hf]
  · have hS : S (V.starProjection ∘ b ∘ f) = 0 := S.map_coord_zero k (by simp [b, hk])
    have hT : T (V.starProjection ∘ b ∘ f) = 0 := T.map_coord_zero k (by simp [b, hk])
    simp [hS, hT]

/-- `frobInner S (tensorProj V T) = frobInner (tensorProj V S) (tensorProj V T)`. -/
theorem frobInner_tensorProj_right (V : Submodule ℝ E) {q : ℕ} (S T : Tensor E q) :
    frobInner S (tensorProj V T) = frobInner (tensorProj V S) (tensorProj V T) := by
  conv_lhs => rw [← tensorProj_idem V T]
  rw [← frobInner_tensorProj_left V S (tensorProj V T)]

/-- Pairing a tangential tensor `S` with `T` equals pairing `S` with `tensorProj V T`. -/
theorem frobInner_eq_frobInner_tensorProj_of_isTangential {V : Submodule ℝ E} {q : ℕ}
    {S : Tensor E q} (hS : IsTangentialTensor V S) (T : Tensor E q) :
    frobInner S T = frobInner S (tensorProj V T) := by
  rw [← tensorProj_eq_self hS, frobInner_tensorProj_left, tensorProj_eq_self hS]

/-- Orthogonality of the residual `T - tensorProj V T` to every tangential tensor `S`. -/
theorem frobInner_sub_tensorProj_eq_zero {V : Submodule ℝ E} {q : ℕ} {S : Tensor E q}
    (hS : IsTangentialTensor V S) (T : Tensor E q) :
    frobInner (T - tensorProj V T) S = 0 := by
  rw [frobInner_sub_left, frobInner_comm T S, frobInner_comm (tensorProj V T) S,
    frobInner_eq_frobInner_tensorProj_of_isTangential hS T, sub_self]

/-- **Pythagorean splitting** of the Frobenius squared norm under `tensorProj V`. -/
theorem frobNormSq_eq_frobNormSq_tensorProj_add (V : Submodule ℝ E) {q : ℕ} (T : Tensor E q) :
    frobNormSq T = frobNormSq (tensorProj V T) + frobNormSq (T - tensorProj V T) := by
  have horth : frobInner (T - tensorProj V T) (tensorProj V T) = 0 :=
    frobInner_sub_tensorProj_eq_zero (isTangentialTensor_tensorProj V T) T
  conv_lhs => rw [← add_sub_cancel (tensorProj V T) T, frobNormSq_def]
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, horth,
    frobInner_comm (tensorProj V T) (T - tensorProj V T), horth, add_zero, zero_add,
    ← frobNormSq_def, ← frobNormSq_def]

/-- `tensorProj V` is a Frobenius contraction: `frobNormSq (tensorProj V T) ≤ frobNormSq T`. -/
theorem frobNormSq_tensorProj_le (V : Submodule ℝ E) {q : ℕ} (T : Tensor E q) :
    frobNormSq (tensorProj V T) ≤ frobNormSq T := by
  linarith [frobNormSq_eq_frobNormSq_tensorProj_add V T, frobNormSq_nonneg (T - tensorProj V T)]

end FrobeniusProjection

/-! ### Contraction projection invariance -/

section ContractionInvariance

section VectorInsertions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

/-- For `v ∈ V`, `tensorProj V` commutes with `rightInsert · v`. -/
theorem tensorProj_rightInsert {q : ℕ} (T : Tensor E (q + 1)) {v : E} (hv : v ∈ V) :
    tensorProj V (rightInsert T v) = rightInsert (tensorProj V T) v :=
  (rightInsert_tensorProj_of_mem V T hv).symm

/-- For `v ∈ V`, `tensorProj V` commutes with `leftInsert · v`. -/
theorem tensorProj_leftInsert {q : ℕ} (T : Tensor E (q + 1)) {v : E} (hv : v ∈ V) :
    tensorProj V (leftInsert T v) = leftInsert (tensorProj V T) v := by
  rw [leftInsert_def, leftInsert_def, curryLeft_tensorProj, V.starProjection_eq_self_iff.mpr hv]

/-- If `T` is tangential to `V`, right insertion depends only on `projTangent V v`. -/
theorem rightInsert_projTangent_of_isTangential {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {q : ℕ} {T : Tensor E (q + 1)}
    (hT : IsTangentialTensor V T) (v : E) :
    rightInsert T (projTangent V v) = rightInsert T v := by
  ext m
  rw [rightInsert_apply, rightInsert_apply, projTangent_apply, hT (Fin.snoc m _),
    hT (Fin.snoc m v), Fin.comp_snoc, Fin.comp_snoc,
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem v)]

/-- If `T` is tangential to `V`, left insertion depends only on `projTangent V v`. -/
theorem leftInsert_projTangent_of_isTangential {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {q : ℕ} {T : Tensor E (q + 1)}
    (hT : IsTangentialTensor V T) (v : E) :
    leftInsert T (projTangent V v) = leftInsert T v := by
  ext m
  rw [leftInsert_apply, leftInsert_apply, projTangent_apply, hT (Fin.cons _ m),
    hT (Fin.cons v m), Fin.comp_cons, Fin.comp_cons,
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem v)]

/-- Right insertion of a normal vector `w ∈ Vᗮ` into a tangential tensor vanishes. -/
theorem rightInsert_eq_zero_of_mem_orthogonal {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {q : ℕ} {T : Tensor E (q + 1)}
    (hT : IsTangentialTensor V T) {w : E} (hw : w ∈ Vᗮ) : rightInsert T w = 0 := by
  rw [← rightInsert_projTangent_of_isTangential hT w, projTangent_apply,
    V.starProjection_apply_eq_zero_iff.mpr hw, rightInsert_zero_right]

/-- Left insertion of a normal vector `w ∈ Vᗮ` into a tangential tensor vanishes. -/
theorem leftInsert_eq_zero_of_mem_orthogonal {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {q : ℕ} {T : Tensor E (q + 1)}
    (hT : IsTangentialTensor V T) {w : E} (hw : w ∈ Vᗮ) : leftInsert T w = 0 := by
  rw [← leftInsert_projTangent_of_isTangential hT w, projTangent_apply,
    V.starProjection_apply_eq_zero_iff.mpr hw, leftInsert_zero_right]

/-- Right insertion into a tangential tensor preserves tangentiality. -/
theorem IsTangentialTensor.rightInsert {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {q : ℕ} {T : Tensor E (q + 1)} (hT : IsTangentialTensor V T) (v : E) :
    IsTangentialTensor V (TensorCalculus.rightInsert T v) := by
  have h1 : TensorCalculus.rightInsert T (V.starProjection v) =
      tensorProj V (TensorCalculus.rightInsert T (V.starProjection v)) := by
    rw [← rightInsert_tensorProj_of_mem V T (V.starProjection_apply_mem v), tensorProj_eq_self hT]
  rw [← rightInsert_projTangent_of_isTangential hT v, projTangent_apply, h1]
  exact isTangentialTensor_tensorProj V _

/-- Left insertion into a tangential tensor preserves tangentiality. -/
theorem IsTangentialTensor.leftInsert {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {q : ℕ} {T : Tensor E (q + 1)} (hT : IsTangentialTensor V T) (v : E) :
    IsTangentialTensor V (TensorCalculus.leftInsert T v) := by
  have h1 : TensorCalculus.leftInsert T (V.starProjection v) =
      tensorProj V (TensorCalculus.leftInsert T (V.starProjection v)) := by
    rw [tensorProj_leftInsert V T (V.starProjection_apply_mem v), tensorProj_eq_self hT]
  rw [← leftInsert_projTangent_of_isTangential hT v, projTangent_apply, h1]
  exact isTangentialTensor_tensorProj V _

end VectorInsertions

section BlockContractions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `S` is tangential to `V`,
`tensorProj V (leftContract S T) = leftContract S (tensorProj V T)`. -/
theorem tensorProj_leftContract_of_left {V : Submodule ℝ E} {s r : ℕ} {S : Tensor E s}
    (hS : IsTangentialTensor V S) (T : Tensor E (s + r)) :
    tensorProj V (leftContract S T) = leftContract S (tensorProj V T) := by
  let b := adaptedOrthonormalBasis V
  ext m; rw [tensorProj_apply, leftContract_eq_sum b, leftContract_eq_sum b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [tensorProj_apply]
  rcases adapted_multiIndex_dichotomy V f with hf | ⟨k, hk⟩
  · have happ : V.starProjection ∘ Fin.append (b ∘ f) m =
        Fin.append (b ∘ f) (V.starProjection ∘ m) := by
      ext i; cases i using Fin.addCases with
      | left j => simpa [Function.comp_apply] using congrFun hf j
      | right j => simp
    rw [happ]
  · have hS0 : S (b ∘ f) = 0 :=
      hS.eq_zero_of_mem_orthogonal (k := k) (v := b ∘ f) (V.starProjection_apply_eq_zero_iff.mp hk)
    have hT0 : T (V.starProjection ∘ Fin.append (b ∘ f) m) = 0 :=
      T.map_coord_zero (Fin.castAdd r k) (by simp [b, hk])
    simp [hS0, hT0]

/-- When `T` is tangential to `V`, contracting `S` against `T` depends only on `tensorProj V S`. -/
theorem leftContract_eq_leftContract_tensorProj_of_right {V : Submodule ℝ E} {s r : ℕ}
    (S : Tensor E s) {T : Tensor E (s + r)} (hT : IsTangentialTensor V T) :
    leftContract S T = leftContract (tensorProj V S) T := by
  let b := adaptedOrthonormalBasis V
  ext m; rw [leftContract_eq_sum b, leftContract_eq_sum b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [tensorProj_apply]
  rcases adapted_multiIndex_dichotomy V f with hf | ⟨k, hk⟩
  · rw [hf]
  · have hT0 : T (Fin.append (b ∘ f) m) = 0 :=
      hT.eq_zero_of_mem_orthogonal (k := Fin.castAdd r k) (v := Fin.append (b ∘ f) m)
        (by simpa using V.starProjection_apply_eq_zero_iff.mp hk)
    simp [hT0]

/-- Contracting any `S` against a tangential `T` produces a tangential tensor. -/
theorem isTangentialTensor_leftContract_of_right {V : Submodule ℝ E} {s r : ℕ}
    (S : Tensor E s) {T : Tensor E (s + r)} (hT : IsTangentialTensor V T) :
    IsTangentialTensor V (leftContract S T) := by
  rw [isTangentialTensor_iff_tensorProj_eq, leftContract_eq_leftContract_tensorProj_of_right S hT,
    tensorProj_leftContract_of_left (isTangentialTensor_tensorProj V S) T, tensorProj_eq_self hT]

/-- When `S` is tangential to `V`,
`tensorProj V (rightContract T S) = rightContract (tensorProj V T) S`. -/
theorem tensorProj_rightContract_of_right {V : Submodule ℝ E} {r s : ℕ}
    (T : Tensor E (r + s)) {S : Tensor E s} (hS : IsTangentialTensor V S) :
    tensorProj V (rightContract T S) = rightContract (tensorProj V T) S := by
  let b := adaptedOrthonormalBasis V
  ext m; rw [tensorProj_apply, rightContract_eq_sum b, rightContract_eq_sum b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [tensorProj_apply]
  rcases adapted_multiIndex_dichotomy V f with hf | ⟨k, hk⟩
  · have happ : V.starProjection ∘ Fin.append m (b ∘ f) =
        Fin.append (V.starProjection ∘ m) (b ∘ f) := by
      ext i; cases i using Fin.addCases with
      | left j => simp
      | right j => simpa [Function.comp_apply] using congrFun hf j
    rw [happ]
  · have hS0 : S (b ∘ f) = 0 :=
      hS.eq_zero_of_mem_orthogonal (k := k) (v := b ∘ f) (V.starProjection_apply_eq_zero_iff.mp hk)
    have hT0 : T (V.starProjection ∘ Fin.append m (b ∘ f)) = 0 :=
      T.map_coord_zero (Fin.natAdd r k) (by simp [b, hk])
    simp [hS0, hT0]

/-- When `T` is tangential to `V`, right-contracting `T` against `S` depends only on
`tensorProj V S`. -/
theorem rightContract_eq_rightContract_tensorProj_of_left {V : Submodule ℝ E} {r s : ℕ}
    {T : Tensor E (r + s)} (hT : IsTangentialTensor V T) (S : Tensor E s) :
    rightContract T S = rightContract T (tensorProj V S) := by
  let b := adaptedOrthonormalBasis V
  ext m; rw [rightContract_eq_sum b, rightContract_eq_sum b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [tensorProj_apply]
  rcases adapted_multiIndex_dichotomy V f with hf | ⟨k, hk⟩
  · rw [hf]
  · have hT0 : T (Fin.append m (b ∘ f)) = 0 :=
      hT.eq_zero_of_mem_orthogonal (k := Fin.natAdd r k) (v := Fin.append m (b ∘ f))
        (by simpa using V.starProjection_apply_eq_zero_iff.mp hk)
    simp [hT0]

/-- Right-contracting a tangential `T` against any `S` produces a tangential tensor. -/
theorem isTangentialTensor_rightContract_of_left {V : Submodule ℝ E} {r s : ℕ}
    {T : Tensor E (r + s)} (hT : IsTangentialTensor V T) (S : Tensor E s) :
    IsTangentialTensor V (rightContract T S) := by
  rw [isTangentialTensor_iff_tensorProj_eq, rightContract_eq_rightContract_tensorProj_of_left hT S,
    tensorProj_rightContract_of_right T (isTangentialTensor_tensorProj V S), tensorProj_eq_self hT]

private lemma circProd_adapted_term (V : Submodule ℝ E) {q s : ℕ}
    (T : Tensor E (q + 1)) (S : Tensor E (s + 1))
    (i : Fin (Module.finrank ℝ V)) (v : Fin (q + s) → E) :
    outerProd (rightInsert T (adaptedOrthonormalBasis V (Sum.inl i)))
        (S.curryLeft (adaptedOrthonormalBasis V (Sum.inl i))) (V.starProjection ∘ v) =
      outerProd (rightInsert (tensorProj V T) (adaptedOrthonormalBasis V (Sum.inl i)))
        ((tensorProj V S).curryLeft (adaptedOrthonormalBasis V (Sum.inl i))) v := by
  have hi : adaptedOrthonormalBasis V (Sum.inl i) ∈ V := adaptedOrthonormalBasis_inl_mem V i
  rw [outerProd_apply, outerProd_apply, rightInsert_tensorProj_of_mem V T hi,
    curryLeft_tensorProj, V.starProjection_eq_self_iff.mpr hi]
  simp only [tensorProj_apply, rightInsert_apply, ContinuousMultilinearMap.curryLeft_apply]
  rfl

/-- `tensorProj V (T ○ S) = (tensorProj V T) ○ (tensorProj V S)` when `T` is tangential. -/
theorem tensorProj_circProd_of_left {V : Submodule ℝ E} {q s : ℕ} {T : Tensor E (q + 1)}
    (hT : IsTangentialTensor V T) (S : Tensor E (s + 1)) :
    tensorProj V (circProd T S) = circProd (tensorProj V T) (tensorProj V S) := by
  let b := adaptedOrthonormalBasis V
  ext v
  rw [tensorProj_apply, circProd_eq_sum b, circProd_eq_sum b, sum_apply, sum_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ circProd_adapted_term V T S i v
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : b (Sum.inr j) ∈ Vᗮ := adaptedOrthonormalBasis_inr_mem V j
    rw [rightInsert_eq_zero_of_mem_orthogonal hT hj,
      rightInsert_eq_zero_of_mem_orthogonal (isTangentialTensor_tensorProj V T) hj]
    simp

/-- `tensorProj V (T ○ S) = (tensorProj V T) ○ (tensorProj V S)` when `S` is tangential. -/
theorem tensorProj_circProd_of_right {V : Submodule ℝ E} {q s : ℕ} (T : Tensor E (q + 1))
    {S : Tensor E (s + 1)} (hS : IsTangentialTensor V S) :
    tensorProj V (circProd T S) = circProd (tensorProj V T) (tensorProj V S) := by
  let b := adaptedOrthonormalBasis V
  ext v
  rw [tensorProj_apply, circProd_eq_sum b, circProd_eq_sum b, sum_apply, sum_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ circProd_adapted_term V T S i v
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : b (Sum.inr j) ∈ Vᗮ := adaptedOrthonormalBasis_inr_mem V j
    rw [← leftInsert_def, leftInsert_eq_zero_of_mem_orthogonal hS hj,
      ← leftInsert_def, leftInsert_eq_zero_of_mem_orthogonal (isTangentialTensor_tensorProj V S) hj]
    simp

/-- `tensorProj V (T ○ S) = (tensorProj V T) ○ (tensorProj V S)` whenever either `T` or `S` is
tangential. -/
theorem tensorProj_circProd_of_or {V : Submodule ℝ E} {q s : ℕ} {T : Tensor E (q + 1)}
    {S : Tensor E (s + 1)} (h : IsTangentialTensor V T ∨ IsTangentialTensor V S) :
    tensorProj V (circProd T S) = circProd (tensorProj V T) (tensorProj V S) :=
  h.elim (fun hT ↦ tensorProj_circProd_of_left hT S) (fun hS ↦ tensorProj_circProd_of_right T hS)

/-- The single contraction product of two tangential tensors is tangential. -/
theorem isTangentialTensor_circProd {V : Submodule ℝ E} {q s : ℕ} {T : Tensor E (q + 1)}
    {S : Tensor E (s + 1)} (hT : IsTangentialTensor V T) (hS : IsTangentialTensor V S) :
    IsTangentialTensor V (circProd T S) := by
  rw [isTangentialTensor_iff_tensorProj_eq, tensorProj_circProd_of_left hT S,
    tensorProj_eq_self hT, tensorProj_eq_self hS]

end BlockContractions

end ContractionInvariance

/-! ### Non-vacuity and tilted non-coordinate-aligned witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

private lemma outerProd_covector_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u w : E) :
    outerProd (covectorOfVec E x) (covectorOfVec E y) ![u, w] = ⟪x, u⟫_ℝ * ⟪y, w⟫_ℝ := by
  rw [outerProd_apply, covectorOfVec_apply, covectorOfVec_apply,
    comp_castAdd_one_zero, comp_natAdd_one_zero]
  rfl

/-- **Non-vacuity and tilted-plane witness**: on the 2-dimensional non-coordinate-aligned plane
`V = (ℝ ∙ (b 0 + b 2))ᗮ` in `EuclideanSpace ℝ (Fin 3)` with explicit unit normal basis `n`, the
mixed tensor `T = (b 0)♭ ⊗ (b 1)♭` exhibits strict Pythagorean Frobenius splitting, nontrivial
normal-frame subtraction, and exact agreement with the two-step row projection algorithm. -/
theorem exists_tilted_pythagorean_splitting_fin_three :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let V : Submodule ℝ E₃ := (ℝ ∙ (b 0 + b 2))ᗮ
    ∃ (n : OrthonormalBasis (Fin 1) ℝ Vᗮ) (T : Tensor E₃ 2),
      Module.finrank ℝ V = 2 ∧
      0 < frobNormSq (tensorProj V T) ∧
      0 < frobNormSq (T - tensorProj V T) ∧
      frobNormSq T = frobNormSq (tensorProj V T) + frobNormSq (T - tensorProj V T) ∧
      normalSubtract V n T ≠ 0 ∧
      normalSubtract V n T ≠ T ∧
      tensorProj V T =
        normalSubtract V n (ofRowComponents b fun i ↦ tensorProj V (rowComponents b T i)) := by
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let ν : E₃ := b 0 + b 2
  let V : Submodule ℝ E₃ := (ℝ ∙ ν)ᗮ
  have h00 : ⟪b 0, b 0⟫_ℝ = 1 := b.inner_eq_one 0
  have h11 : ⟪b 1, b 1⟫_ℝ = 1 := b.inner_eq_one 1
  have h22 : ⟪b 2, b 2⟫_ℝ = 1 := b.inner_eq_one 2
  have h02 : ⟪b 0, b 2⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  have h20 : ⟪b 2, b 0⟫_ℝ = 0 := by rw [real_inner_comm, h02]
  have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  have h21 : ⟪b 2, b 1⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have hv : ⟪b 0, ν⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right, h00, h02, add_zero] at hv; exact one_ne_zero hv
  have hdimE : Fact (Module.finrank ℝ E₃ = 2 + 1) :=
    ⟨by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1; rw [finrank_euclideanSpace_fin]⟩
  have hdimV : Module.finrank ℝ V = 2 := Submodule.finrank_orthogonal_span_singleton hν_ne
  have hdimVp : Module.finrank ℝ Vᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [hdimV, finrank_euclideanSpace_fin] at hsum; omega
  have hν_norm : ‖ν‖ = Real.sqrt 2 := by
    have hsq : ‖ν‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        h00, h02, h20, h22]; norm_num
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg ν)] at hsqrt
  let u : E₃ := (Real.sqrt 2)⁻¹ • ν
  have hu_mem : u ∈ Vᗮ := by
    rw [show Vᗮ = ℝ ∙ ν from Submodule.orthogonal_orthogonal (ℝ ∙ ν)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ν)
  have hu_norm : ‖(⟨u, hu_mem⟩ : Vᗮ)‖ = 1 := by
    change ‖u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr two_pos),
      hν_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
  let n : OrthonormalBasis (Fin 1) ℝ Vᗮ :=
    FiniteDimensional.orthonormalBasisSingleton (Fin 1) ℝ hdimVp ⟨u, hu_mem⟩ hu_norm
  let T : Tensor E₃ 2 := outerProd (covectorOfVec E₃ (b 0)) (covectorOfVec E₃ (b 1))
  have hm_mem : b 0 - b 2 ∈ V := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_add_left, inner_add_left, h00, h20, h02, h22]; norm_num
  have hb1_mem : b 1 ∈ V := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_left, h01, h21, add_zero]
  have hν_orth : ν ∈ Vᗮ := by
    rw [show Vᗮ = ℝ ∙ ν from Submodule.orthogonal_orthogonal (ℝ ∙ ν)]
    exact Submodule.mem_span_singleton_self ν
  have hTm : T ![b 0 - b 2, b 1] = 1 := by
    rw [show T = outerProd (covectorOfVec E₃ (b 0)) (covectorOfVec E₃ (b 1)) from rfl,
      outerProd_covector_pair, inner_sub_right, h00, h02, sub_zero, h11, mul_one]
  have hTν : T ![ν, b 1] = 1 := by
    rw [show T = outerProd (covectorOfVec E₃ (b 0)) (covectorOfVec E₃ (b 1)) from rfl,
      outerProd_covector_pair, inner_add_right, h00, h02, add_zero, h11, mul_one]
  refine ⟨n, T, hdimV, ?_, ?_, frobNormSq_eq_frobNormSq_tensorProj_add V T, ?_, ?_,
    tensorProj_eq_normalSubtract_rowComponents V b n T⟩
  · have hne : tensorProj V T ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun f : Tensor E₃ 2 ↦ f ![b 0 - b 2, b 1]) h0
      have hcomp : V.starProjection ∘ ![b 0 - b 2, b 1] = ![b 0 - b 2, b 1] := by
        ext i; fin_cases i <;> simp [V.starProjection_eq_self_iff.mpr hm_mem,
          V.starProjection_eq_self_iff.mpr hb1_mem]
      rw [tensorProj_apply, hcomp, hTm, zero_apply] at hval
      exact one_ne_zero hval
    exact lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm (frobNormSq_eq_zero_iff.not.mpr hne))
  · have hne : T - tensorProj V T ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun f : Tensor E₃ 2 ↦ f ![ν, b 1]) h0
      have hp0 : tensorProj V T ![ν, b 1] = 0 := by
        rw [tensorProj_apply]
        exact T.map_coord_zero 0 (by simp [V.starProjection_apply_eq_zero_iff.mpr hν_orth])
      rw [sub_apply, hp0, sub_zero, hTν, zero_apply] at hval
      exact one_ne_zero hval
    exact lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm (frobNormSq_eq_zero_iff.not.mpr hne))
  · intro h0
    have hval := congrArg (fun f : Tensor E₃ 2 ↦ f ![b 0 - b 2, b 1]) h0
    have hcons : Fin.cons (V.starProjection ((![b 0 - b 2, b 1] : Fin 2 → E₃) 0))
        (Fin.tail ![b 0 - b 2, b 1]) = ![b 0 - b 2, b 1] := by
      ext i; fin_cases i <;> simp [V.starProjection_eq_self_iff.mpr hm_mem]
    rw [normalSubtract_apply, hcons, hTm, zero_apply] at hval
    exact one_ne_zero hval
  · intro heq
    have hval := congrArg (fun f : Tensor E₃ 2 ↦ f ![ν, b 1]) heq
    have hns0 : T (Fin.cons (V.starProjection ((![ν, b 1] : Fin 2 → E₃) 0))
        (Fin.tail ![ν, b 1])) = 0 :=
      T.map_coord_zero 0 (by simp [V.starProjection_apply_eq_zero_iff.mpr hν_orth])
    rw [normalSubtract_apply, hns0, hTν] at hval
    exact zero_ne_one hval

end Witnesses

end TensorCalculus

end
