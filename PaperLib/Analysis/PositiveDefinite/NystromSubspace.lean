module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef

/-!
# Functional-Induced Nyström Subspaces, Kernels, and Spectral Error Characterization

For a real Hilbert space `U` (in particular a real scalar reproducing kernel Hilbert space
`RKHS ℝ U X ℝ`) and a finite family of functionals `φ : ι → StrongDual ℝ U`, this module develops:

1. **Riesz covariance operator** (`RKHS.rieszCovOp`), symmetry/positivity, and `eval`–`kerFun`.
2. **Dual Gram matrix** (`RKHS.dualGramMatrix`), positive semidefiniteness, and `PosDef` under
   linear independence.
3. **Nyström subspace, projection, and covariance** (`RKHS.nystromSubspace`, `RKHS.nystromProj`,
   `RKHS.nystromCovOp`), nullspace characterization, and inverse-Gram formula.
4. **Nyström kernel and RKHS** (`RKHS.nystromKernel`, `RKHS.NystromSpace`,
   `RKHS.kolmogorovNystromEquiv`): canonical `RKHS`, isometric inclusion, and `KolmogorovSpace`
   / general `H_Q` equivalence.
5. **Spectral Nyström error** (`RKHS.nystromGramMatrix`,
   `RKHS.dualGramMatrix_sub_nystromGram_posSemidef`,
   `RKHS.dotProduct_mulVec_dualGramMatrix_sub_nystromGram`,
   `RKHS.l2_opNorm_dualGramMatrix_sub_nystrom_eq_sSup`).
6. **Concrete `Fin 2` witnesses** on `EuclideanSpace ℝ (Fin 2)` and identity-kernel `OfKernel`.

## Main declarations

* `RKHS.rieszCovOp`, `RKHS.rieszCovOp_symm_pairing`, `RKHS.rieszCovOp_pairing_pos_of_ne_zero`,
  `RKHS.norm_sq_eq_rieszCovOp_symm`, `RKHS.rieszCovOp_eval_eq_kerFun`.
* `RKHS.dualGramMatrix`, `RKHS.dualGramMatrix_isSymm`, `RKHS.dualGramMatrix_posSemidef`,
  `RKHS.dualGramMatrix_posDef_of_linearIndependent`.
* `RKHS.nystromSubspace`, `RKHS.nystromProj`, `RKHS.nystromCovOp`, `RKHS.nystromCovOp_symm`,
  `RKHS.nystromCovOp_nonneg`, `RKHS.nystromCovOp_pairing_eq_zero_iff`,
  `RKHS.nystromCovOp_apply_of_linearIndependent`,
  `RKHS.pairing_nystromCovOp_of_linearIndependent`.
* `RKHS.nystromKernel`, `RKHS.nystromKernel_eq_inner_proj`, `RKHS.nystromKernel_symm`,
  `RKHS.posSemidef_nystromKernel`, `RKHS.nystromKernel_eq_of_linearIndependent`.
* `RKHS.NystromSpace`, `RKHS.instRKHSNystromSpace`, `RKHS.kernel_nystromSpace`,
  `RKHS.nystromSpaceSubtypeIsometry`, `RKHS.kolmogorovNystromEquiv`,
  `RKHS.forall_exists_coe_eq_and_norm_eq_of_kernel_eq_nystromKernel`.
* `RKHS.nystromGramMatrix`, `RKHS.dualGramMatrix_sub_nystromGram_posSemidef`,
  `RKHS.dotProduct_mulVec_dualGramMatrix_sub_nystromGram`,
  `RKHS.l2_opNorm_dualGramMatrix_sub_nystrom_eq_sSup`.
* `RKHS.nystrom_euclidean_finTwo_witness`, `RKHS.nystrom_ofKernel_finTwo_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace RKHS

/-! ### 1. Riesz Covariance Operator -/

section RieszCovariance

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Riesz covariance operator `rieszCovOp U : StrongDual ℝ U ≃ₗᵢ[ℝ] U`, defined as the inverse
Fréchet–Riesz isomorphism `(InnerProductSpace.toDual ℝ U).symm`. -/
def rieszCovOp : StrongDual ℝ U ≃ₗᵢ[ℝ] U := (InnerProductSpace.toDual ℝ U).symm

/-- Unfolding formula for `RKHS.rieszCovOp`. -/
theorem rieszCovOp_def : rieszCovOp U = (InnerProductSpace.toDual ℝ U).symm := by rfl

variable {U}

/-- Pointwise evaluation formula for `RKHS.rieszCovOp`. -/
theorem rieszCovOp_apply (η : StrongDual ℝ U) :
    rieszCovOp U η = (InnerProductSpace.toDual ℝ U).symm η := by rfl

/-- Left inner-product characterization of `RKHS.rieszCovOp`: `⟪rieszCovOp U η, u⟫_ℝ = η u`. -/
@[simp, grind =]
theorem inner_rieszCovOp_left (η : StrongDual ℝ U) (u : U) : ⟪rieszCovOp U η, u⟫_ℝ = η u := by
  rw [rieszCovOp_apply, InnerProductSpace.toDual_symm_apply]

/-- Right inner-product characterization of `RKHS.rieszCovOp`: `⟪u, rieszCovOp U η⟫_ℝ = η u`. -/
@[simp, grind =]
theorem inner_rieszCovOp_right (η : StrongDual ℝ U) (u : U) : ⟪u, rieszCovOp U η⟫_ℝ = η u := by
  rw [real_inner_comm, inner_rieszCovOp_left]

/-- Evaluation formula for `(rieszCovOp U).symm`. -/
@[simp, grind =]
theorem rieszCovOp_symm_apply (u v : U) : (rieszCovOp U).symm u v = ⟪u, v⟫_ℝ := by rfl

/-- Symmetry of the Riesz covariance pairing: `η₁ (rieszCovOp U η₂) = η₂ (rieszCovOp U η₁)`. -/
theorem rieszCovOp_symm_pairing (η₁ η₂ : StrongDual ℝ U) :
    η₁ (rieszCovOp U η₂) = η₂ (rieszCovOp U η₁) := by
  rw [← inner_rieszCovOp_left η₁ (rieszCovOp U η₂),
    ← inner_rieszCovOp_left η₂ (rieszCovOp U η₁), real_inner_comm]

/-- Self-pairing identity: `η (rieszCovOp U η) = ‖η‖ ^ 2`. -/
theorem rieszCovOp_pairing_self (η : StrongDual ℝ U) : η (rieszCovOp U η) = ‖η‖ ^ 2 := by
  rw [← inner_rieszCovOp_left η (rieszCovOp U η), real_inner_self_eq_norm_sq,
    (rieszCovOp U).norm_map]

/-- Nonnegativity of the Riesz covariance pairing: `0 ≤ η (rieszCovOp U η)`. -/
theorem rieszCovOp_pairing_nonneg (η : StrongDual ℝ U) : 0 ≤ η (rieszCovOp U η) :=
  rieszCovOp_pairing_self η ▸ sq_nonneg ‖η‖

/-- Strict positivity of the Riesz covariance pairing on nonzero functionals. -/
theorem rieszCovOp_pairing_pos_of_ne_zero {η : StrongDual ℝ U} (hη : η ≠ 0) :
    0 < η (rieszCovOp U η) :=
  rieszCovOp_pairing_self η ▸ sq_pos_of_pos (norm_pos_iff.mpr hη)

/-- Quadratic norm identity: `‖u‖ ^ 2 = (rieszCovOp U).symm u u`. -/
theorem norm_sq_eq_rieszCovOp_symm (u : U) : ‖u‖ ^ 2 = (rieszCovOp U).symm u u := by
  rw [rieszCovOp_symm_apply, real_inner_self_eq_norm_sq]

/-- In a real scalar RKHS `U`, `rieszCovOp U (eval U x) = kerFun U x 1`. -/
@[simp]
theorem rieszCovOp_eval_eq_kerFun {X : Type*} [RKHS ℝ U X ℝ] (x : X) :
    rieszCovOp U (eval U x) = kerFun U x 1 := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_rieszCovOp_left, eval_apply, kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]

/-- Evaluating `rieszCovOp U η` at `x` equals `η (kerFun U x 1)`. -/
theorem eval_rieszCovOp_eq {X : Type*} [RKHS ℝ U X ℝ] (η : StrongDual ℝ U) (x : X) :
    eval U x (rieszCovOp U η) = η (kerFun U x 1) := by
  rw [← rieszCovOp_eval_eq_kerFun, rieszCovOp_symm_pairing]

end RieszCovariance

/-! ### 2. Dual Gram Matrix -/

section DualGramMatrix

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Dual Gram matrix `(dualGramMatrix U φ) i j = φ i (rieszCovOp U (φ j))`. -/
def dualGramMatrix {ι : Type*} (φ : ι → StrongDual ℝ U) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ φ i (rieszCovOp U (φ j))

/-- Unfolding formula for `RKHS.dualGramMatrix`. -/
theorem dualGramMatrix_def {ι : Type*} (φ : ι → StrongDual ℝ U) :
    dualGramMatrix U φ = Matrix.of fun i j ↦ φ i (rieszCovOp U (φ j)) := by rfl

variable {U}

/-- Entrywise formula for `RKHS.dualGramMatrix`. -/
@[simp, grind =]
theorem dualGramMatrix_apply {ι : Type*} (φ : ι → StrongDual ℝ U) (i j : ι) :
    dualGramMatrix U φ i j = φ i (rieszCovOp U (φ j)) := by rfl

/-- `dualGramMatrix U φ` coincides with `Matrix.gram ℝ (fun i ↦ rieszCovOp U (φ i))`. -/
theorem dualGramMatrix_eq_gram {ι : Type*} (φ : ι → StrongDual ℝ U) :
    dualGramMatrix U φ = Matrix.gram ℝ (fun i ↦ rieszCovOp U (φ i)) := by
  ext i j; rw [dualGramMatrix_apply, Matrix.gram_apply, inner_rieszCovOp_left]

/-- `dualGramMatrix U φ` is symmetric. -/
theorem dualGramMatrix_isSymm {ι : Type*} (φ : ι → StrongDual ℝ U) :
    (dualGramMatrix U φ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, dualGramMatrix_apply, dualGramMatrix_apply,
    rieszCovOp_symm_pairing]

/-- `dualGramMatrix U φ` is positive semidefinite. -/
theorem dualGramMatrix_posSemidef {ι : Type*} (φ : ι → StrongDual ℝ U) :
    (dualGramMatrix U φ).PosSemidef := by
  rw [dualGramMatrix_eq_gram]; exact TauCeti.posSemidef_gram ℝ (fun i ↦ rieszCovOp U (φ i))

/-- Linear independence of `φ` over a finite index type implies `(dualGramMatrix U φ).PosDef`. -/
theorem dualGramMatrix_posDef_of_linearIndependent {ι : Type*} [Finite ι]
    {φ : ι → StrongDual ℝ U} (hφ : LinearIndependent ℝ φ) : (dualGramMatrix U φ).PosDef := by
  rw [dualGramMatrix_eq_gram]
  exact Matrix.posDef_gram_of_linearIndependent
    (hφ.map' (rieszCovOp U).toLinearEquiv.toLinearMap (rieszCovOp U).toLinearEquiv.ker)

/-- On a finite index type `ι`, `(dualGramMatrix U φ).PosDef ↔ LinearIndependent ℝ φ`. -/
theorem dualGramMatrix_posDef_iff_linearIndependent {ι : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) : (dualGramMatrix U φ).PosDef ↔ LinearIndependent ℝ φ := by
  rw [dualGramMatrix_eq_gram, Matrix.posDef_gram_iff_linearIndependent]
  exact ⟨fun h ↦ h.of_comp (rieszCovOp U).toLinearEquiv.toLinearMap,
    fun h ↦ h.map' (rieszCovOp U).toLinearEquiv.toLinearMap (rieszCovOp U).toLinearEquiv.ker⟩

end DualGramMatrix

/-! ### 3. Nyström Subspace, Orthogonal Projection, and Covariance Operator -/

section NystromSubspaceDefs

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Functional-induced Nyström subspace `span ℝ {rieszCovOp U (φ i) | i : ι}` in `U`. -/
def nystromSubspace {ι : Type*} (φ : ι → StrongDual ℝ U) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range fun i ↦ rieszCovOp U (φ i))

/-- Unfolding formula for `RKHS.nystromSubspace`. -/
theorem nystromSubspace_def {ι : Type*} (φ : ι → StrongDual ℝ U) :
    nystromSubspace U φ = Submodule.span ℝ (Set.range fun i ↦ rieszCovOp U (φ i)) := by rfl

variable {U} in
/-- Each Riesz representative `rieszCovOp U (φ i)` belongs to `nystromSubspace U φ`. -/
theorem rieszCovOp_mem_nystromSubspace {ι : Type*} (φ : ι → StrongDual ℝ U) (i : ι) :
    rieszCovOp U (φ i) ∈ nystromSubspace U φ := Submodule.subset_span ⟨i, rfl⟩

variable {U} in
/-- Elements of `nystromSubspace U φ` are finite linear combinations of `rieszCovOp U (φ i)`. -/
theorem mem_nystromSubspace_iff_exists_sum {ι : Type*} [Fintype ι]
    {φ : ι → StrongDual ℝ U} {u : U} :
    u ∈ nystromSubspace U φ ↔ ∃ c : ι → ℝ, u = ∑ i, c i • rieszCovOp U (φ i) := by
  constructor
  · intro hu
    rw [nystromSubspace_def, ← Finsupp.range_linearCombination, LinearMap.mem_range] at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨c, by simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (rieszCovOp_mem_nystromSubspace φ i)

/-- For finite `ι`, `nystromSubspace U φ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalNystromSubspace {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) :
    FiniteDimensional ℝ (nystromSubspace U φ) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- For finite `ι`, `nystromSubspace U φ` is closed in `U`. -/
instance instIsClosedNystromSubspace {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) :
    IsClosed (nystromSubspace U φ : Set U) :=
  Submodule.isClosed_of_finiteDimensional (nystromSubspace U φ)

/-- For finite `ι`, `nystromSubspace U φ` is a complete subspace of `U`. -/
instance instCompleteSpaceNystromSubspace {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) :
    CompleteSpace (nystromSubspace U φ) := FiniteDimensional.completeSpace ℝ (nystromSubspace U φ)

end NystromSubspaceDefs

section NystromOperators

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {ι : Type*} [Finite ι]

/-- Orthogonal projection `P_φ : U →L[ℝ] U` onto `nystromSubspace U φ`. -/
def nystromProj (φ : ι → StrongDual ℝ U) : U →L[ℝ] U := (nystromSubspace U φ).starProjection

/-- Unfolding formula for `RKHS.nystromProj`. -/
theorem nystromProj_def (φ : ι → StrongDual ℝ U) :
    nystromProj U φ = (nystromSubspace U φ).starProjection := by rfl

/-- Nyström covariance operator `C_φ = P_φ ∘ rieszCovOp U : StrongDual ℝ U →L[ℝ] U`. -/
def nystromCovOp (φ : ι → StrongDual ℝ U) : StrongDual ℝ U →L[ℝ] U :=
  (nystromProj U φ).comp (rieszCovOp U).toLinearIsometry.toContinuousLinearMap

/-- Unfolding formula for `RKHS.nystromCovOp`. -/
theorem nystromCovOp_def (φ : ι → StrongDual ℝ U) :
    nystromCovOp U φ =
      (nystromProj U φ).comp (rieszCovOp U).toLinearIsometry.toContinuousLinearMap := by rfl

variable {U}

/-- Pointwise evaluation formula for `RKHS.nystromCovOp`. -/
theorem nystromCovOp_apply (φ : ι → StrongDual ℝ U) (η : StrongDual ℝ U) :
    nystromCovOp U φ η = nystromProj U φ (rieszCovOp U η) := by rfl

/-- `nystromProj U φ u` always belongs to `nystromSubspace U φ`. -/
theorem nystromProj_apply_mem (φ : ι → StrongDual ℝ U) (u : U) :
    nystromProj U φ u ∈ nystromSubspace U φ := (nystromSubspace U φ).starProjection_apply_mem u

/-- `nystromProj U φ u = u ↔ u ∈ nystromSubspace U φ`. -/
theorem nystromProj_eq_self_iff {φ : ι → StrongDual ℝ U} {u : U} :
    nystromProj U φ u = u ↔ u ∈ nystromSubspace U φ :=
  (nystromSubspace U φ).starProjection_eq_self_iff

/-- `nystromProj U φ` fixes each generator `rieszCovOp U (φ i)`. -/
@[simp]
theorem nystromProj_rieszCovOp (φ : ι → StrongDual ℝ U) (i : ι) :
    nystromProj U φ (rieszCovOp U (φ i)) = rieszCovOp U (φ i) :=
  nystromProj_eq_self_iff.mpr (rieszCovOp_mem_nystromSubspace φ i)

/-- Symmetry of `nystromProj U φ` with respect to the inner product on `U`. -/
theorem inner_nystromProj_left (φ : ι → StrongDual ℝ U) (u v : U) :
    ⟪nystromProj U φ u, v⟫_ℝ = ⟪u, nystromProj U φ v⟫_ℝ :=
  (nystromSubspace U φ).inner_starProjection_left_eq_right u v

/-- Idempotence of `nystromProj U φ`. -/
@[simp]
theorem nystromProj_nystromProj (φ : ι → StrongDual ℝ U) (u : U) :
    nystromProj U φ (nystromProj U φ u) = nystromProj U φ u :=
  DFunLike.congr_fun ((nystromSubspace U φ).isIdempotentElem_starProjection.eq) u

/-- Norm contraction of `nystromProj U φ`. -/
theorem norm_nystromProj_apply_le (φ : ι → StrongDual ℝ U) (u : U) :
    ‖nystromProj U φ u‖ ≤ ‖u‖ := (nystromSubspace U φ).norm_starProjection_apply_le u

/-- Inner-product representation of `η₁ (nystromCovOp U φ η₂)` as
`⟪nystromProj U φ (rieszCovOp U η₁), nystromProj U φ (rieszCovOp U η₂)⟫_ℝ`. -/
theorem pairing_nystromCovOp_eq_inner_proj (φ : ι → StrongDual ℝ U) (η₁ η₂ : StrongDual ℝ U) :
    η₁ (nystromCovOp U φ η₂) =
      ⟪nystromProj U φ (rieszCovOp U η₁), nystromProj U φ (rieszCovOp U η₂)⟫_ℝ := by
  rw [nystromCovOp_apply, ← inner_rieszCovOp_left η₁]
  conv_lhs => rw [← nystromProj_nystromProj φ (rieszCovOp U η₂), ← inner_nystromProj_left]

/-- Symmetry of `nystromCovOp U φ`: `η₁ (nystromCovOp U φ η₂) = η₂ (nystromCovOp U φ η₁)`. -/
theorem nystromCovOp_symm (φ : ι → StrongDual ℝ U) (η₁ η₂ : StrongDual ℝ U) :
    η₁ (nystromCovOp U φ η₂) = η₂ (nystromCovOp U φ η₁) := by
  rw [pairing_nystromCovOp_eq_inner_proj, pairing_nystromCovOp_eq_inner_proj, real_inner_comm]

/-- Self-pairing identity: `η (nystromCovOp U φ η) = ‖nystromProj U φ (rieszCovOp U η)‖ ^ 2`. -/
theorem nystromCovOp_pairing_self_eq_norm_sq (φ : ι → StrongDual ℝ U) (η : StrongDual ℝ U) :
    η (nystromCovOp U φ η) = ‖nystromProj U φ (rieszCovOp U η)‖ ^ 2 := by
  rw [pairing_nystromCovOp_eq_inner_proj, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `nystromCovOp U φ`: `0 ≤ η (nystromCovOp U φ η)`. -/
theorem nystromCovOp_nonneg (φ : ι → StrongDual ℝ U) (η : StrongDual ℝ U) :
    0 ≤ η (nystromCovOp U φ η) := by rw [nystromCovOp_pairing_self_eq_norm_sq]; exact sq_nonneg _

/-- Contraction of `nystromCovOp U φ`: `η (nystromCovOp U φ η) ≤ η (rieszCovOp U η)`. -/
theorem nystromCovOp_pairing_le (φ : ι → StrongDual ℝ U) (η : StrongDual ℝ U) :
    η (nystromCovOp U φ η) ≤ η (rieszCovOp U η) := by
  rw [nystromCovOp_pairing_self_eq_norm_sq, rieszCovOp_pairing_self, ← (rieszCovOp U).norm_map η]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_nystromProj_apply_le φ (rieszCovOp U η)) 2

/-- Nullspace characterization: `η (nystromCovOp U φ η) = 0 ↔ ∀ i, η (rieszCovOp U (φ i)) = 0`. -/
theorem nystromCovOp_pairing_eq_zero_iff (φ : ι → StrongDual ℝ U) (η : StrongDual ℝ U) :
    η (nystromCovOp U φ η) = 0 ↔ ∀ i, η (rieszCovOp U (φ i)) = 0 := by
  rw [nystromCovOp_pairing_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, nystromProj_def,
    (nystromSubspace U φ).starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  refine ⟨fun h i ↦ (inner_rieszCovOp_right η (rieszCovOp U (φ i))).symm.trans
      (h _ (rieszCovOp_mem_nystromSubspace φ i)), fun h w hw ↦ ?_⟩
  rw [nystromSubspace_def] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [inner_rieszCovOp_right]; exact h i
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]

/-- `nystromCovOp U φ` agrees with `rieszCovOp U` on every `φ i`. -/
@[simp]
theorem nystromCovOp_basis (φ : ι → StrongDual ℝ U) (i : ι) :
    nystromCovOp U φ (φ i) = rieszCovOp U (φ i) := by
  rw [nystromCovOp_apply, nystromProj_rieszCovOp]

end NystromOperators

section NystromOperatorsLinearIndependent

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact inverse-Gram expansion of `nystromCovOp U φ η` under linear independence of `φ`. -/
theorem nystromCovOp_apply_of_linearIndependent {φ : ι → StrongDual ℝ U}
    (hφ : LinearIndependent ℝ φ) (η : StrongDual ℝ U) :
    nystromCovOp U φ η =
      ∑ i, ∑ j, ((dualGramMatrix U φ)⁻¹ i j * η (rieszCovOp U (φ j))) • rieszCovOp U (φ i) := by
  rw [nystromCovOp_apply, nystromProj_def]
  refine (nystromSubspace U φ).eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (rieszCovOp_mem_nystromSubspace φ i)) fun z hz ↦ ?_
  rw [nystromSubspace_def] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [inner_sub_left, sub_eq_zero, inner_rieszCovOp_left]
    have hmul : dualGramMatrix U φ * (dualGramMatrix U φ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (dualGramMatrix_posDef_of_linearIndependent hφ).isUnit)
    have hsum : ⟪∑ i, ∑ j, ((dualGramMatrix U φ)⁻¹ i j * η (rieszCovOp U (φ j))) •
        rieszCovOp U (φ i), rieszCovOp U (φ k)⟫_ℝ =
        ∑ j, (dualGramMatrix U φ * (dualGramMatrix U φ)⁻¹) k j * η (rieszCovOp U (φ j)) := by
      calc ⟪∑ i, ∑ j, ((dualGramMatrix U φ)⁻¹ i j * η (rieszCovOp U (φ j))) •
              rieszCovOp U (φ i), rieszCovOp U (φ k)⟫_ℝ
          = ∑ i, ∑ j, ((dualGramMatrix U φ)⁻¹ i j * η (rieszCovOp U (φ j))) *
              φ k (rieszCovOp U (φ i)) := by
            rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_left, real_inner_comm, inner_rieszCovOp_left]
        _ = ∑ j, (dualGramMatrix U φ * (dualGramMatrix U φ)⁻¹) k j *
              η (rieszCovOp U (φ j)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dualGramMatrix_apply]; ring
    rw [hsum, hmul]; simp [Matrix.one_apply]
  | zero => exact inner_zero_right _
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]

/-- Explicit inverse-Gram quadratic pairing formula for `nystromCovOp U φ` when `φ` is linearly
independent. -/
theorem pairing_nystromCovOp_of_linearIndependent {φ : ι → StrongDual ℝ U}
    (hφ : LinearIndependent ℝ φ) (η₁ η₂ : StrongDual ℝ U) :
    η₁ (nystromCovOp U φ η₂) =
      (fun i ↦ η₁ (rieszCovOp U (φ i))) ⬝ᵥ
        ((dualGramMatrix U φ)⁻¹ *ᵥ (fun j ↦ η₂ (rieszCovOp U (φ j)))) := by
  rw [nystromCovOp_apply_of_linearIndependent hφ]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

end NystromOperatorsLinearIndependent

/-! ### 4. Nyström Kernel and Nyström RKHS -/

section NystromKernel

variable {X : Type*} (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [RKHS ℝ U X ℝ]

/-- Functional-induced Nyström kernel
`nystromKernel U φ x y = eval U x (nystromCovOp U φ (eval U y))`. -/
def nystromKernel {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) (x y : X) : ℝ :=
  eval U x (nystromCovOp U φ (eval U y))

/-- Unfolding formula for `RKHS.nystromKernel`. -/
theorem nystromKernel_def {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) (x y : X) :
    nystromKernel U φ x y = eval U x (nystromCovOp U φ (eval U y)) := by rfl

/-- Feature-projection inner product representation:
`nystromKernel U φ x y = ⟪nystromProj U φ (kerFun U x 1), nystromProj U φ (kerFun U y 1)⟫_ℝ`. -/
theorem nystromKernel_eq_inner_proj {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) (x y : X) :
    nystromKernel U φ x y =
      ⟪nystromProj U φ (kerFun U x 1), nystromProj U φ (kerFun U y 1)⟫_ℝ := by
  rw [nystromKernel_def, pairing_nystromCovOp_eq_inner_proj, rieszCovOp_eval_eq_kerFun,
    rieszCovOp_eval_eq_kerFun]

/-- Symmetry of `nystromKernel U φ`. -/
theorem nystromKernel_symm {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) (x y : X) :
    nystromKernel U φ x y = nystromKernel U φ y x := by
  rw [nystromKernel_def, nystromKernel_def, nystromCovOp_symm]

/-- Positive semidefiniteness of `nystromKernel U φ`. -/
theorem posSemidef_nystromKernel {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) :
    Matrix.PosSemidef (nystromKernel U φ) :=
  TauCeti.posSemidef_of_inner_eq fun x y ↦ (nystromKernel_eq_inner_proj U φ x y).symm

/-- Inverse-Gram formula for `nystromKernel U φ` under linear independence of `φ`. -/
theorem nystromKernel_eq_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → StrongDual ℝ U} (hφ : LinearIndependent ℝ φ) (x y : X) :
    nystromKernel U φ x y = (fun i ↦ φ i (kerFun U x 1)) ⬝ᵥ
      ((dualGramMatrix U φ)⁻¹ *ᵥ (fun j ↦ φ j (kerFun U y 1))) := by
  rw [nystromKernel_def, pairing_nystromCovOp_of_linearIndependent hφ]; simp_rw [eval_rieszCovOp_eq]

end NystromKernel

section NystromRKHS

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Reproducing kernel Hilbert space realized by the Nyström subspace `nystromSubspace U φ`. -/
@[expose]
def NystromSpace {ι : Type*} (φ : ι → StrongDual ℝ U) : Type _ := nystromSubspace U φ

/-- Normed additive commutative group structure on `NystromSpace U φ`. -/
instance instNormedAddCommGroupNystromSpace {ι : Type*} (φ : ι → StrongDual ℝ U) :
    NormedAddCommGroup (NystromSpace U φ) :=
  inferInstanceAs (NormedAddCommGroup (nystromSubspace U φ))

/-- Real inner product space structure on `NystromSpace U φ`. -/
instance instInnerProductSpaceNystromSpace {ι : Type*} (φ : ι → StrongDual ℝ U) :
    InnerProductSpace ℝ (NystromSpace U φ) :=
  inferInstanceAs (InnerProductSpace ℝ (nystromSubspace U φ))

/-- Completeness of `NystromSpace U φ` for finite index types `ι`. -/
instance instCompleteSpaceNystromSpace {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) :
    CompleteSpace (NystromSpace U φ) :=
  inferInstanceAs (CompleteSpace (nystromSubspace U φ))

/-- Finite dimensionality of `NystromSpace U φ` for finite index types `ι`. -/
instance instFiniteDimensionalNystromSpace {ι : Type*} [Finite ι] (φ : ι → StrongDual ℝ U) :
    FiniteDimensional ℝ (NystromSpace U φ) :=
  inferInstanceAs (FiniteDimensional ℝ (nystromSubspace U φ))

/-- Canonical RKHS structure on `NystromSpace U φ` induced by its ambient embedding into `U`. -/
instance instRKHSNystromSpace {X : Type*} [RKHS ℝ U X ℝ] {ι : Type*}
    (φ : ι → StrongDual ℝ U) : RKHS ℝ (NystromSpace U φ) X ℝ :=
  inferInstanceAs (RKHS ℝ (nystromSubspace U φ) X ℝ)

/-- Canonical isometric linear inclusion of `NystromSpace U φ` into `U`. -/
def nystromSpaceSubtypeIsometry {ι : Type*} (φ : ι → StrongDual ℝ U) : NystromSpace U φ →ₗᵢ[ℝ] U :=
  (nystromSubspace U φ).subtypeₗᵢ

/-- Unfolding formula for `RKHS.nystromSpaceSubtypeIsometry`. -/
theorem nystromSpaceSubtypeIsometry_def {ι : Type*} (φ : ι → StrongDual ℝ U) :
    nystromSpaceSubtypeIsometry U φ = (nystromSubspace U φ).subtypeₗᵢ := by rfl

variable {U} in
/-- `nystromSpaceSubtypeIsometry U φ` preserves underlying functions `X → ℝ`. -/
@[simp, grind =]
theorem nystromSpaceSubtypeIsometry_apply_fun {X : Type*} [RKHS ℝ U X ℝ] {ι : Type*}
    (φ : ι → StrongDual ℝ U) (u : NystromSpace U φ) (x : X) :
    nystromSpaceSubtypeIsometry U φ u x = u x := by rfl

/-- `nystromSpaceSubtypeIsometry U φ` maps `kerFun (NystromSpace U φ) x 1` to
`nystromProj U φ (kerFun U x 1)`. -/
theorem kerFun_nystromSpace_apply {X : Type*} [RKHS ℝ U X ℝ] {ι : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) (x : X) :
    nystromSpaceSubtypeIsometry U φ (kerFun (NystromSpace U φ) x 1) =
      nystromProj U φ (kerFun U x 1) := by
  change ((kerFun (nystromSubspace U φ) x 1 : nystromSubspace U φ) : U) = _
  rw [kerFun_submodule, ContinuousLinearMap.comp_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, nystromProj_def]

/-- The reproducing kernel of `NystromSpace U φ` equals `nystromKernel U φ`. -/
@[simp]
theorem kernel_nystromSpace {X : Type*} [RKHS ℝ U X ℝ] {ι : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) (x y : X) :
    kernel (NystromSpace U φ) x y 1 = nystromKernel U φ x y := by
  have hk : kernel (NystromSpace U φ) x y 1 =
      ((kerFun U x).adjoint ∘L ((nystromSubspace U φ).starProjection.comp (kerFun U y))) 1 :=
    congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (kernel_submodule (H := U) (nystromSubspace U φ) x y)
  rw [hk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_kerFun,
    ← nystromProj_def, ← rieszCovOp_eval_eq_kerFun, ← nystromCovOp_apply, ← eval_apply x,
    ← nystromKernel_def]

private lemma scalar_kernel_eq_of_apply_one {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    (h : ∀ x y, kernel H₁ x y 1 = kernel H₂ x y 1) : kernel H₁ = kernel H₂ := by
  ext x y; exact h x y

/-- Canonical function-preserving linear isometry equivalence between `KolmogorovSpace` of
`nystromKernel U φ` and `NystromSpace U φ`. -/
def kolmogorovNystromEquiv {X : Type*} [RKHS ℝ U X ℝ] {ι : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) :
    Matrix.PosSemidef.KolmogorovSpace (posSemidef_nystromKernel U φ) ≃ₗᵢ[ℝ] NystromSpace U φ :=
  equiv (scalar_kernel_eq_of_apply_one fun x y ↦ by
    let hfact : Fact (TauCeti.positiveDefiniteKernelOperator (nystromKernel U φ)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_nystromKernel U φ)⟩
    rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one,
      kernel_nystromSpace])

/-- `kolmogorovNystromEquiv U φ` preserves underlying functions `X → ℝ`. -/
@[simp]
theorem kolmogorovNystromEquiv_apply_fun {X : Type*} [RKHS ℝ U X ℝ] {ι : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U)
    (f : Matrix.PosSemidef.KolmogorovSpace (posSemidef_nystromKernel U φ)) (x : X) :
    kolmogorovNystromEquiv U φ f x = f x := by
  rw [kolmogorovNystromEquiv]; exact congrFun (coe_equiv _ f) x

variable {U}

/-- Any RKHS `H_Q` with scalar kernel `nystromKernel U φ` embeds into `U` via a
function-preserving linear isometry `H_Q →ₗᵢ[ℝ] U`. -/
theorem exists_linearIsometry_coe_eq_of_kernel_eq_nystromKernel {X H_Q : Type*} [RKHS ℝ U X ℝ]
    [NormedAddCommGroup H_Q] [InnerProductSpace ℝ H_Q] [CompleteSpace H_Q] [RKHS ℝ H_Q X ℝ]
    {ι : Type*} [Finite ι] {φ : ι → StrongDual ℝ U}
    (hker : ∀ x y, kernel H_Q x y 1 = nystromKernel U φ x y) :
    ∃ J : H_Q →ₗᵢ[ℝ] U, ∀ (u : H_Q) (x : X), J u x = u x := by
  let e : H_Q ≃ₗᵢ[ℝ] NystromSpace U φ := equiv (scalar_kernel_eq_of_apply_one fun x y ↦
    (hker x y).trans (kernel_nystromSpace U φ x y).symm)
  refine ⟨(nystromSpaceSubtypeIsometry U φ).comp e.toLinearIsometry, fun u x ↦ ?_⟩
  change nystromSpaceSubtypeIsometry U φ (e u) x = u x
  rw [nystromSpaceSubtypeIsometry_apply_fun]; exact congrFun (coe_equiv _ u) x

/-- Every function `u` in any RKHS `H_Q` with kernel `nystromKernel U φ` is realized by some
`u' : U` with `∀ x, u' x = u x` and `‖u'‖ = ‖u‖`. -/
theorem forall_exists_coe_eq_and_norm_eq_of_kernel_eq_nystromKernel {X H_Q : Type*} [RKHS ℝ U X ℝ]
    [NormedAddCommGroup H_Q] [InnerProductSpace ℝ H_Q] [CompleteSpace H_Q] [RKHS ℝ H_Q X ℝ]
    {ι : Type*} [Finite ι] {φ : ι → StrongDual ℝ U}
    (hker : ∀ x y, kernel H_Q x y 1 = nystromKernel U φ x y) :
    ∀ u : H_Q, ∃ u' : U, (∀ x, u' x = u x) ∧ ‖u'‖ = ‖u‖ := by
  obtain ⟨J, hJ⟩ := exists_linearIsometry_coe_eq_of_kernel_eq_nystromKernel hker
  exact fun u ↦ ⟨J u, hJ u, J.norm_map u⟩

end NystromRKHS

/-! ### 5. Spectral Nyström Approximation Error Identity -/

section SpectralError

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Projected Nyström Gram matrix `(nystromGramMatrix U φ ψ) i j = ψ i (nystromCovOp U φ (ψ j))`. -/
def nystromGramMatrix {ι ι' : Type*} [Finite ι] (φ : ι → StrongDual ℝ U)
    (ψ : ι' → StrongDual ℝ U) : Matrix ι' ι' ℝ :=
  Matrix.of fun i j ↦ ψ i (nystromCovOp U φ (ψ j))

/-- Unfolding formula for `RKHS.nystromGramMatrix`. -/
theorem nystromGramMatrix_def {ι ι' : Type*} [Finite ι] (φ : ι → StrongDual ℝ U)
    (ψ : ι' → StrongDual ℝ U) :
    nystromGramMatrix U φ ψ = Matrix.of fun i j ↦ ψ i (nystromCovOp U φ (ψ j)) := by rfl

variable {U}

/-- Entrywise formula for `RKHS.nystromGramMatrix`. -/
@[simp, grind =]
theorem nystromGramMatrix_apply {ι ι' : Type*} [Finite ι] (φ : ι → StrongDual ℝ U)
    (ψ : ι' → StrongDual ℝ U) (i j : ι') :
    nystromGramMatrix U φ ψ i j = ψ i (nystromCovOp U φ (ψ j)) := by rfl

/-- `nystromGramMatrix U φ ψ` equals
`Matrix.gram ℝ (fun i ↦ nystromProj U φ (rieszCovOp U (ψ i)))`. -/
theorem nystromGramMatrix_eq_gram {ι ι' : Type*} [Finite ι] (φ : ι → StrongDual ℝ U)
    (ψ : ι' → StrongDual ℝ U) :
    nystromGramMatrix U φ ψ = Matrix.gram ℝ (fun i ↦ nystromProj U φ (rieszCovOp U (ψ i))) := by
  ext i j; rw [nystromGramMatrix_apply, Matrix.gram_apply, pairing_nystromCovOp_eq_inner_proj]

/-- `nystromGramMatrix U φ ψ` is symmetric. -/
theorem nystromGramMatrix_isSymm {ι ι' : Type*} [Finite ι] (φ : ι → StrongDual ℝ U)
    (ψ : ι' → StrongDual ℝ U) : (nystromGramMatrix U φ ψ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, nystromGramMatrix_apply, nystromGramMatrix_apply,
    nystromCovOp_symm]

/-- `nystromGramMatrix U φ ψ` is positive semidefinite. -/
theorem nystromGramMatrix_posSemidef {ι ι' : Type*} [Finite ι] (φ : ι → StrongDual ℝ U)
    (ψ : ι' → StrongDual ℝ U) : (nystromGramMatrix U φ ψ).PosSemidef :=
  nystromGramMatrix_eq_gram φ ψ ▸
    TauCeti.posSemidef_gram ℝ (fun i ↦ nystromProj U φ (rieszCovOp U (ψ i)))

/-- `dualGramMatrix U ψ - nystromGramMatrix U φ ψ` equals the Gram matrix of the orthogonal
projection residuals `fun i ↦ rieszCovOp U (ψ i) - nystromProj U φ (rieszCovOp U (ψ i))`. -/
theorem dualGramMatrix_sub_nystromGram_eq_gram {ι ι' : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) (ψ : ι' → StrongDual ℝ U) :
    dualGramMatrix U ψ - nystromGramMatrix U φ ψ =
      Matrix.gram ℝ (fun i ↦ rieszCovOp U (ψ i) - nystromProj U φ (rieszCovOp U (ψ i))) := by
  ext i j
  rw [Matrix.sub_apply, dualGramMatrix_apply, nystromGramMatrix_apply, Matrix.gram_apply,
    ← inner_rieszCovOp_left (ψ i) (rieszCovOp U (ψ j)),
    pairing_nystromCovOp_eq_inner_proj φ (ψ i) (ψ j), inner_sub_left, inner_sub_right,
    inner_sub_right]
  have h1 : ⟪rieszCovOp U (ψ i), nystromProj U φ (rieszCovOp U (ψ j))⟫_ℝ =
      ⟪nystromProj U φ (rieszCovOp U (ψ i)), nystromProj U φ (rieszCovOp U (ψ j))⟫_ℝ := by
    conv_lhs => rw [← nystromProj_nystromProj φ (rieszCovOp U (ψ j)), ← inner_nystromProj_left]
  have h2 : ⟪nystromProj U φ (rieszCovOp U (ψ i)), rieszCovOp U (ψ j)⟫_ℝ =
      ⟪nystromProj U φ (rieszCovOp U (ψ i)), nystromProj U φ (rieszCovOp U (ψ j))⟫_ℝ := by
    conv_lhs => rw [← nystromProj_nystromProj φ (rieszCovOp U (ψ i)), inner_nystromProj_left]
  rw [h1, h2]; ring

/-- **Loewner positivity of the Nyström Gram error**: `dualGramMatrix U ψ - nystromGramMatrix U φ ψ`
is positive semidefinite. -/
theorem dualGramMatrix_sub_nystromGram_posSemidef {ι ι' : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) (ψ : ι' → StrongDual ℝ U) :
    (dualGramMatrix U ψ - nystromGramMatrix U φ ψ).PosSemidef :=
  dualGramMatrix_sub_nystromGram_eq_gram φ ψ ▸
    TauCeti.posSemidef_gram ℝ (fun i ↦ rieszCovOp U (ψ i) - nystromProj U φ (rieszCovOp U (ψ i)))

/-- **Quadratic-form Nyström residual identity**:
`β ⬝ᵥ ((dualGramMatrix U ψ - nystromGramMatrix U φ ψ) *ᵥ β)` equals the squared distance from
`∑ i, β i • rieszCovOp U (ψ i)` to its Nyström projection. -/
theorem dotProduct_mulVec_dualGramMatrix_sub_nystromGram {ι ι' : Type*} [Finite ι] [Fintype ι']
    (φ : ι → StrongDual ℝ U) (ψ : ι' → StrongDual ℝ U) (β : ι' → ℝ) :
    β ⬝ᵥ ((dualGramMatrix U ψ - nystromGramMatrix U φ ψ) *ᵥ β) =
      ‖∑ i, β i • rieszCovOp U (ψ i) -
        nystromProj U φ (∑ i, β i • rieszCovOp U (ψ i))‖ ^ 2 := by
  rw [dualGramMatrix_sub_nystromGram_eq_gram]
  have hgram := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ)
    (fun i ↦ rieszCovOp U (ψ i) - nystromProj U φ (rieszCovOp U (ψ i))) β β
  rw [star_trivial, real_inner_self_eq_norm_sq] at hgram
  rw [hgram]; congr 2; simp only [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]

private lemma sInf_norm_sq_sub_eq_norm_sq_sub_nystromProj {ι : Type*} [Finite ι]
    (φ : ι → StrongDual ℝ U) (u : U) :
    sInf {r : ℝ | ∃ v ∈ nystromSubspace U φ, r = ‖v - u‖ ^ 2} = ‖u - nystromProj U φ u‖ ^ 2 := by
  refine IsLeast.csInf_eq ⟨⟨nystromProj U φ u, nystromProj_apply_mem φ u,
      by rw [norm_sub_rev]⟩, fun _ ⟨v, hv, h⟩ ↦ ?_⟩
  subst h
  have horth : ⟪v - nystromProj U φ u, u - nystromProj U φ u⟫_ℝ = 0 := by
    rw [real_inner_comm, nystromProj_def]
    exact (nystromSubspace U φ).starProjection_inner_eq_zero u _
      ((nystromSubspace U φ).sub_mem hv (nystromProj_apply_mem φ u))
  have hpyth : ‖v - u‖ ^ 2 = ‖v - nystromProj U φ u‖ ^ 2 + ‖u - nystromProj U φ u‖ ^ 2 := by
    rw [show v - u = (v - nystromProj U φ u) - (u - nystromProj U φ u) by abel,
      norm_sub_sq_real, horth]; ring
  linarith [sq_nonneg ‖v - nystromProj U φ u‖]

/-- **Spectral Nyström approximation error identity**: the Euclidean operator norm of
`dualGramMatrix U ψ - nystromGramMatrix U φ ψ` equals the supremum over the Euclidean unit ball
of the squared approximation distance to `nystromSubspace U φ`. -/
theorem l2_opNorm_dualGramMatrix_sub_nystrom_eq_sSup {ι ι' : Type*} [Finite ι]
    [Fintype ι'] [DecidableEq ι'] (φ : ι → StrongDual ℝ U) (ψ : ι' → StrongDual ℝ U) :
    ‖dualGramMatrix U ψ - nystromGramMatrix U φ ψ‖ =
      sSup {d : ℝ | ∃ β : EuclideanSpace ℝ ι', ‖β‖ ≤ 1 ∧
        d = sInf {r : ℝ | ∃ v ∈ nystromSubspace U φ,
          r = ‖v - ∑ i, β i • rieszCovOp U (ψ i)‖ ^ 2}} := by
  let E := dualGramMatrix U ψ - nystromGramMatrix U φ ψ
  have hE : E.PosSemidef := dualGramMatrix_sub_nystromGram_posSemidef φ ψ
  let D : Set ℝ := {d : ℝ | ∃ β : EuclideanSpace ℝ ι', ‖β‖ ≤ 1 ∧
    d = sInf {r : ℝ | ∃ v ∈ nystromSubspace U φ,
      r = ‖v - ∑ i, β i • rieszCovOp U (ψ i)‖ ^ 2}}
  have hD_eq (β : EuclideanSpace ℝ ι') :
      sInf {r : ℝ | ∃ v ∈ nystromSubspace U φ,
        r = ‖v - ∑ i, β i • rieszCovOp U (ψ i)‖ ^ 2} = ⟪β, E.toEuclideanLin β⟫_ℝ := by
    rw [sInf_norm_sq_sub_eq_norm_sq_sub_nystromProj,
      ← dotProduct_mulVec_dualGramMatrix_sub_nystromGram φ ψ β.ofLp,
      ← Matrix.inner_toEuclideanCLM E β β]; rfl
  change ‖E‖ = sSup D
  by_cases hι' : Nonempty ι'
  · have hle : ∀ d ∈ D, d ≤ ‖E‖ := by
      rintro d ⟨β, hβ, rfl⟩; rw [hD_eq β]
      have hop : ‖E.toEuclideanLin β‖ ≤ ‖E‖ * ‖β‖ := by
        simpa only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
          Matrix.l2_opNorm_toEuclideanCLM] using (Matrix.toEuclideanCLM (𝕜 := ℝ) E).le_opNorm β
      calc ⟪β, E.toEuclideanLin β⟫_ℝ ≤ ‖β‖ * ‖E.toEuclideanLin β‖ := real_inner_le_norm β _
        _ ≤ ‖β‖ * (‖E‖ * ‖β‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg β)
        _ = ‖E‖ * ‖β‖ ^ 2 := by ring
        _ ≤ ‖E‖ * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg β) hβ 2) (norm_nonneg E)
        _ = ‖E‖ := by ring
    have hnorm : ‖E‖ ∈ D := by
      rw [hE.l2_opNorm_eq_maxEigenvalue]
      obtain ⟨i, hi⟩ := (hE.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue).1
      let β₀ : EuclideanSpace ℝ ι' := hE.isHermitian.eigenvectorBasis i
      have hβ₀_norm : ‖β₀‖ = 1 := hE.isHermitian.eigenvectorBasis.norm_eq_one i
      have hβ₀_eig : E.toEuclideanLin β₀ = hE.isHermitian.maxEigenvalue • β₀ := by
        apply WithLp.ofLp_injective 2
        change E *ᵥ β₀.ofLp = hE.isHermitian.maxEigenvalue • β₀.ofLp
        simpa only [β₀, hi] using hE.isHermitian.mulVec_eigenvectorBasis i
      have hval : ⟪β₀, E.toEuclideanLin β₀⟫_ℝ = hE.isHermitian.maxEigenvalue := by
        rw [hβ₀_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hβ₀_norm, one_pow, mul_one]
      exact ⟨β₀, le_of_eq hβ₀_norm, (hD_eq β₀).trans hval |>.symm⟩
    exact (IsGreatest.csSup_eq ⟨hnorm, hle⟩).symm
  · have : IsEmpty ι' := not_nonempty_iff.mp hι'
    have hD_sing : D = {0} := by
      ext d; simp only [D, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨β, _, h⟩ ↦ ?_, fun h ↦ ⟨0, by simp, ?_⟩⟩
      · rw [h, hD_eq β, Subsingleton.elim β 0, map_zero, inner_zero_right]
      · rw [h, hD_eq 0, map_zero, inner_zero_right]
    have hE_zero : ‖E‖ = 0 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      have hT : Matrix.toEuclideanCLM (𝕜 := ℝ) E = 0 := by ext1 β; simp [Subsingleton.elim β 0]
      rw [hT, norm_zero]
    rw [hE_zero, hD_sing, csSup_singleton]

end SpectralError

/-! ### 6. Concrete Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

private lemma l2_opNorm_diagonal_zero_one :
    ‖(Matrix.diagonal ![0, (1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
    (by simpa using norm_le_pi_norm (![0, (1 : ℝ)]) 1)

/-- Positive and negative Nyström witness on `EuclideanSpace ℝ (Fin 2)`:
a single coordinate functional `e₀*` projects `e₁` to `0`, yields spectral Gram error `1` against
`![e₀*, e₁*]`, and duplicating `e₀*` produces a singular dual Gram matrix. -/
theorem nystrom_euclidean_finTwo_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let e₁ : E₂ := EuclideanSpace.single 1 1
    let φ : Fin 1 → StrongDual ℝ E₂ := ![InnerProductSpace.toDual ℝ E₂ e₀]
    let ψ : Fin 2 → StrongDual ℝ E₂ :=
      ![InnerProductSpace.toDual ℝ E₂ e₀, InnerProductSpace.toDual ℝ E₂ e₁]
    let φ_dep : Fin 2 → StrongDual ℝ E₂ :=
      ![InnerProductSpace.toDual ℝ E₂ e₀, InnerProductSpace.toDual ℝ E₂ e₀]
    nystromProj E₂ φ e₀ = e₀ ∧ nystromProj E₂ φ e₁ = 0 ∧
      ‖dualGramMatrix E₂ ψ - nystromGramMatrix E₂ φ ψ‖ = 1 ∧
      ¬ LinearIndependent ℝ φ_dep ∧ ¬ (dualGramMatrix E₂ φ_dep).PosDef ∧
      ¬ IsUnit (dualGramMatrix E₂ φ_dep) := by
  dsimp only
  set E₂ := EuclideanSpace ℝ (Fin 2); set e₀ : E₂ := EuclideanSpace.single 0 1
  let e₀ : E₂ := EuclideanSpace.single 0 1; let e₁ : E₂ := EuclideanSpace.single 1 1
  let φ : Fin 1 → StrongDual ℝ E₂ := ![InnerProductSpace.toDual ℝ E₂ e₀]
  let ψ : Fin 2 → StrongDual ℝ E₂ :=
    ![InnerProductSpace.toDual ℝ E₂ e₀, InnerProductSpace.toDual ℝ E₂ e₁]
  let φ_dep : Fin 2 → StrongDual ℝ E₂ :=
    ![InnerProductSpace.toDual ℝ E₂ e₀, InnerProductSpace.toDual ℝ E₂ e₀]
  have he₀_rep : rieszCovOp E₂ (φ 0) = e₀ := by rw [rieszCovOp_apply]; simp [φ]
  have hψ0 : rieszCovOp E₂ (ψ 0) = e₀ := by rw [rieszCovOp_apply]; simp [ψ]
  have hψ1 : rieszCovOp E₂ (ψ 1) = e₁ := by rw [rieszCovOp_apply]; simp [ψ]
  have hψ0_app (u : E₂) : ψ 0 u = ⟪e₀, u⟫_ℝ := rfl
  have hψ1_app (u : E₂) : ψ 1 u = ⟪e₁, u⟫_ℝ := rfl
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁, EuclideanSpace.single]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hproj0 : nystromProj E₂ φ e₀ = e₀ := by
    simpa [he₀_rep] using nystromProj_rieszCovOp (U := E₂) φ 0
  have hproj1 : nystromProj E₂ φ e₁ = 0 := by
    rw [nystromProj_def, (nystromSubspace E₂ φ).starProjection_apply_eq_zero_iff,
      nystromSubspace_def, Submodule.mem_orthogonal]
    rintro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [Subsingleton.elim i 0]; dsimp only; rw [he₀_rep, he₀₁]
    | zero => exact inner_zero_left _
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hdiff :
      dualGramMatrix E₂ ψ - nystromGramMatrix E₂ φ ψ = Matrix.diagonal ![0, (1 : ℝ)] := by
    ext i j
    rw [Matrix.sub_apply, dualGramMatrix_apply, nystromGramMatrix_apply, nystromCovOp_apply]
    fin_cases i <;> fin_cases j
    · change ψ 0 (rieszCovOp E₂ (ψ 0)) - ψ 0 (nystromProj E₂ φ (rieszCovOp E₂ (ψ 0))) = 0
      rw [hψ0, hproj0, sub_self]
    · change ψ 0 (rieszCovOp E₂ (ψ 1)) - ψ 0 (nystromProj E₂ φ (rieszCovOp E₂ (ψ 1))) = 0
      rw [hψ1, hproj1, map_zero, sub_zero, hψ0_app, he₀₁]
    · change ψ 1 (rieszCovOp E₂ (ψ 0)) - ψ 1 (nystromProj E₂ φ (rieszCovOp E₂ (ψ 0))) = 0
      rw [hψ0, hproj0, sub_self]
    · change ψ 1 (rieszCovOp E₂ (ψ 1)) - ψ 1 (nystromProj E₂ φ (rieszCovOp E₂ (ψ 1))) = 1
      rw [hψ1, hproj1, map_zero, sub_zero, hψ1_app, he₁₁]
  have hnot_li : ¬ LinearIndependent ℝ φ_dep := fun hli ↦
    absurd (hli.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  have hnot_pd : ¬ (dualGramMatrix E₂ φ_dep).PosDef :=
    (dualGramMatrix_posDef_iff_linearIndependent φ_dep).not.mpr hnot_li
  have hnot_unit : ¬ IsUnit (dualGramMatrix E₂ φ_dep) := by
    rw [← (dualGramMatrix_posSemidef φ_dep).posDef_iff_isUnit]; exact hnot_pd
  exact ⟨hproj0, hproj1, hdiff ▸ l2_opNorm_diagonal_zero_one, hnot_li, hnot_pd, hnot_unit⟩

/-- Positive and negative Nyström witness on the identity-kernel `OfKernel` RKHS over `Fin 2`:
sampling at point `0` projects onto `e₀ = kerFun U 0 1`, produces the rank-one Nyström kernel
`1_{x = y = 0}`, realizes `NystromSpace` isometrically inside `U` while strictly omitting `e₁`,
incurs spectral Gram error `1` against full point evaluations, and becomes singular upon repeating
point `0`. -/
theorem nystrom_ofKernel_finTwo_witness :
    let K_id : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let hK_id : Matrix.PosSemidef K_id := TauCeti.posSemidef_of_inner_eq
      (Φ₀ := fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      fun i j ↦ by by_cases h : i = j <;> simp [h, K_id, PiLp.inner_apply]
    let U := Matrix.PosSemidef.KolmogorovSpace hK_id
    let e₀ : U := kerFun U 0 1; let e₁ : U := kerFun U 1 1
    let φ : Fin 1 → StrongDual ℝ U := ![eval U 0]
    let ψ : Fin 2 → StrongDual ℝ U := ![eval U 0, eval U 1]
    let φ_dep : Fin 2 → StrongDual ℝ U := ![eval U 0, eval U 0]
    (∀ u : U, nystromProj U φ u = u 0 • e₀) ∧
    (∀ x y : Fin 2, nystromKernel U φ x y = if x = 0 ∧ y = 0 then 1 else 0) ∧
    (∀ u : NystromSpace U φ, ∃ u' : U, (∀ x, u' x = u x) ∧ ‖u'‖ = ‖u‖) ∧
    e₁ ∉ nystromSubspace U φ ∧ ‖dualGramMatrix U ψ - nystromGramMatrix U φ ψ‖ = 1 ∧
    ¬ LinearIndependent ℝ φ_dep ∧ (dualGramMatrix U φ_dep).det = 0 ∧
    ¬ (dualGramMatrix U φ_dep).PosDef := by
  dsimp only
  let K_id : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let hK_id : Matrix.PosSemidef K_id := TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    fun i j ↦ by by_cases h : i = j <;> simp [h, K_id, PiLp.inner_apply]
  let U := Matrix.PosSemidef.KolmogorovSpace hK_id
  have hfact : Fact (TauCeti.positiveDefiniteKernelOperator K_id).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK_id⟩
  let e₀ : U := kerFun U 0 1; let e₁ : U := kerFun U 1 1
  let φ : Fin 1 → StrongDual ℝ U := ![eval U 0]
  let ψ : Fin 2 → StrongDual ℝ U := ![eval U 0, eval U 1]
  let φ_dep : Fin 2 → StrongDual ℝ U := ![eval U 0, eval U 0]
  have hUker (i j : Fin 2) : kernel U i j 1 = if i = j then 1 else 0 := by
    dsimp only [U]
    rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
  have he_val (i j : Fin 2) : kerFun U i 1 j = if j = i then 1 else 0 := by rw [kerFun_apply, hUker]
  have he₀_norm_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, he_val]; simp
  have hproj_u : ∀ u : U, nystromProj U φ u = u 0 • e₀ := fun u ↦ by
    rw [nystromProj_def]
    refine (nystromSubspace U φ).eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (by simpa [φ, e₀] using rieszCovOp_mem_nystromSubspace φ 0))
      fun w hw ↦ ?_
    rw [nystromSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx; rw [Subsingleton.elim i 0]; dsimp only
      have hi : rieszCovOp U (φ 0) = e₀ := by simp [φ, e₀]
      rw [hi, inner_sub_left, real_inner_smul_left, he₀_norm_sq, mul_one,
        inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, sub_self]
    | zero => exact inner_zero_right _
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]
  have hker_nys : ∀ x y : Fin 2, nystromKernel U φ x y = if x = 0 ∧ y = 0 then 1 else 0 := by
    intro x y
    rw [nystromKernel_def, nystromCovOp_apply, hproj_u, eval_apply, rieszCovOp_eval_eq_kerFun,
      coe_smul, Pi.smul_apply, smul_eq_mul, he_val, he_val]
    fin_cases x <;> fin_cases y <;> simp
  have hinc : ∀ u : NystromSpace U φ, ∃ u' : U, (∀ x, u' x = u x) ∧ ‖u'‖ = ‖u‖ :=
    forall_exists_coe_eq_and_norm_eq_of_kernel_eq_nystromKernel fun x y ↦
      kernel_nystromSpace U φ x y
  have he₁_notMem : e₁ ∉ nystromSubspace U φ := fun hmem ↦ by
    have h1 := congrArg (fun f : U ↦ f 1)
      ((nystromProj_eq_self_iff.mpr hmem).symm.trans (hproj_u e₁))
    have he₁1 : e₁ 1 = 1 := by simp [e₁, he_val]
    have he₀1 : e₀ 1 = 0 := by simp [e₀, he_val]
    rw [he₁1, coe_smul, Pi.smul_apply, he₀1, smul_zero] at h1; exact one_ne_zero h1
  have hdiff : dualGramMatrix U ψ - nystromGramMatrix U φ ψ = Matrix.diagonal ![0, (1 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualGramMatrix_apply, nystromGramMatrix_apply, nystromCovOp_apply, ψ,
        rieszCovOp_eval_eq_kerFun, hproj_u, e₀, he_val]
  have hnot_li : ¬ LinearIndependent ℝ φ_dep := fun hli ↦
    absurd (hli.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  have hdet : (dualGramMatrix U φ_dep).det = 0 := by
    have hgram_dep : dualGramMatrix U φ_dep = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dualGramMatrix_apply, φ_dep, rieszCovOp_eval_eq_kerFun, he_val]
    rw [hgram_dep, Matrix.det_fin_two]; norm_num
  exact ⟨hproj_u, hker_nys, hinc, he₁_notMem, hdiff ▸ l2_opNorm_diagonal_zero_one, hnot_li, hdet,
    (dualGramMatrix_posDef_iff_linearIndependent φ_dep).not.mpr hnot_li⟩

end Witnesses

end RKHS
