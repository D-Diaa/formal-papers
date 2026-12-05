module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import PaperLib.Analysis.Matrix.EffectiveRank
import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Target-Isometry Equivariance and Nyström Dual Projection Bounds for Separable RKHSs

This module develops dual functional analysis, target-isometry equivariance, and deterministic
Nyström projection error bounds for real Hilbert-valued reproducing kernel Hilbert spaces with
separable (`RKHS.IsScalarIdKernel`) reproducing kernels `K x y = k x y • id ℝ V`:

1. **Separable operator-kernel positive semidefiniteness**: `RKHS.posSemidef_scalarId_opKernel`
   (lifting scalar `Matrix.PosSemidef k` to `(Matrix.of fun x y ↦ k x y • id ℝ V).PosSemidef`)
   together with its converse `RKHS.IsScalarIdKernel.posSemidef` on nontrivial targets `V`.
2. **Dirac dual functionals**: `RKHS.diracDual H x α = (innerSL ℝ α).comp (eval H x)` in
   `StrongDual ℝ H`, its Fréchet–Riesz identification with `kerFun H x α`, norm and inner-product
   formulas, and exact Gram expansions for finite Dirac sums under `IsScalarIdKernel H k`.
3. **Target-isometry equivariance**: given `IsScalarIdKernel H₁ k`, `IsScalarIdKernel H₂ k`, and a
   target linear isometry equivalence `B : V₁ ≃ₗᵢ[ℝ] V₂`, the canonical isometric equivalences
   `RKHS.targetLinearIsometryEquiv : H₁ ≃ₗᵢ[ℝ] H₂` (intertwining evaluation with `B`) and
   `RKHS.dualTargetLinearIsometryEquiv : StrongDual ℝ H₁ ≃ₗᵢ[ℝ] StrongDual ℝ H₂` (mapping
   `diracDual H₁ x α` to `diracDual H₂ x (B α)` and preserving norms on finite Dirac sums).
4. **Deterministic Nyström projection and trace error bound**: for sample points `x : Fin n → X`,
   vector weights `α : Fin n → V`, and control points `c : Fin m → X`, `RKHS.nystromWeights`
   projects onto the control points using `K_CC.covariancePseudoInverse` (allowing singular `K_CC`
   and arbitrary Hilbert targets `V`). Via the generalized Schur complement
   `S = K_XX - K_XC * K_CC⁺ * K_CX`, we prove control-point interpolation/orthogonality, the exact
   residual norm identity `‖∑ diracDual (x i) (α i) - ∑ diracDual (c j) (w j)‖² = ∑ Sᵢⱼ ⟪αᵢ, αⱼ⟫`,
   the operator-norm and Nyström trace bounds `≤ (∑ ‖α i‖²) * S.trace`, and specializations when
   `K_CC.PosDef` (in particular when `Matrix.IsStrictlyPosDef k` and `Function.Injective c`).
5. **Concrete witnesses on `Fin 2` and `Fin 3`**: exact recovery (`error = 0`), singular-control
   intermediate error, strictly positive-definite intermediate error, trace-bound saturation and
   necessity of `∑ ‖α i‖²`, necessity of kernel positive semidefiniteness, and cross-target
   isometry between `ℝ` and `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `RKHS.posSemidef_scalarId_opKernel`, `RKHS.posSemidef_scalarId_opKernel_iff`,
  `RKHS.IsScalarIdKernel.posSemidef`.
* `RKHS.diracDual`, `RKHS.diracDual_def`, `RKHS.diracDual_apply`,
  `RKHS.toDual_kerFun_eq_diracDual`, `RKHS.toDual_symm_diracDual`, `RKHS.norm_diracDual`,
  `RKHS.norm_diracDual_sq`, `RKHS.inner_toDual_symm_diracDual`,
  `RKHS.inner_toDual_symm_sum_diracDual`, `RKHS.norm_sum_diracDual_sq`.
* `RKHS.targetLinearIsometryEquiv`, `RKHS.targetLinearIsometryEquiv_apply`,
  `RKHS.targetLinearIsometryEquiv_symm_apply`, `RKHS.targetLinearIsometryEquiv_kerFun`,
  `RKHS.targetLinearIsometryEquiv_unique`, `RKHS.dualTargetLinearIsometryEquiv`,
  `RKHS.dualTargetLinearIsometryEquiv_apply`, `RKHS.dualTargetLinearIsometryEquiv_diracDual`,
  `RKHS.norm_sum_diracDual_targetLinearIsometryEquiv`.
* `RKHS.kernelMatrix`, `RKHS.nystromRHS`, `RKHS.nystromWeights`, `RKHS.nystromSchur`,
  `RKHS.nystromWeights_eq_inv`, `RKHS.nystromWeights_eq_inv_of_isStrictlyPosDef`,
  `RKHS.nystromSchur_posSemidef`, `RKHS.nystromWeights_eval_control_eq`,
  `RKHS.norm_sum_diracDual_sub_nystromWeights_sq_eq`,
  `RKHS.norm_sum_diracDual_sub_nystromWeights_sq_le_l2_opNorm`,
  `RKHS.norm_sum_diracDual_sub_nystromWeights_sq_le_trace`,
  `RKHS.norm_sum_diracDual_sub_nystromWeights_sq_le_trace_of_posDef`,
  `RKHS.norm_sum_diracDual_sub_nystromWeights_sq_le_trace_of_isStrictlyPosDef`.
* `RKHS.exists_nystrom_exact_zero_finThree`,
  `RKHS.exists_nystrom_singular_control_intermediate_finTwo`,
  `RKHS.exists_nystrom_strictlyPosDef_intermediate_finThree`,
  `RKHS.exists_nystrom_trace_bound_sharp_and_sum_sq_necessary_finTwo`,
  `RKHS.exists_not_posSemidef_scalarId_and_negative_schur_finTwo`,
  `RKHS.exists_targetLinearIsometryEquiv_real_finOne_witness`.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix

namespace RKHS

/-! ### 1. Separable operator-kernel positive semidefiniteness -/

section ScalarIdPosSemidef

/-- If `k : X → X → ℝ` is positive semidefinite and `V` is a real Hilbert space, then the
separable operator-valued kernel `(x, y) ↦ k x y • ContinuousLinearMap.id ℝ V` is positive
semidefinite. -/
theorem posSemidef_scalarId_opKernel {X V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    (Matrix.of fun x y : X ↦ k x y • ContinuousLinearMap.id ℝ V).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hk.isHermitian.apply b a
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v
    refine ext_inner_right ℝ fun w ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint, adjoint_inner_left,
      smul_apply, id_apply, real_inner_smul_left, real_inner_smul_right, hsym y x]
  · classical
    simp only [RCLike.re_to_real, Matrix.of_apply, smul_apply, id_apply, real_inner_smul_left]
    let W : Submodule ℝ V := Submodule.span ℝ (vv.support.image fun x ↦ vv x : Set V)
    have : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    let b := stdOrthonormalBasis ℝ W
    have hinner (x x' : X) (hx : x ∈ vv.support) (hx' : x' ∈ vv.support) :
        ⟪vv x, vv x'⟫_ℝ = ∑ r, ⟪(b r : V), vv x⟫_ℝ * ⟪(b r : V), vv x'⟫_ℝ := by
      let wx : W := ⟨vv x, Submodule.subset_span (Finset.mem_image_of_mem _ hx)⟩
      let wx' : W := ⟨vv x', Submodule.subset_span (Finset.mem_image_of_mem _ hx')⟩
      have h := b.sum_inner_mul_inner wx wx'
      simpa [wx, wx', real_inner_comm] using h.symm
    have hsum_eq :
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ k x' x * ⟪w, w'⟫_ℝ) =
          ∑ r, vv.support.sum fun x ↦ vv.support.sum fun x' ↦
            (⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ) := by
      simp only [Finsupp.sum]
      calc ∑ x ∈ vv.support, ∑ x' ∈ vv.support, k x' x * ⟪vv x, vv x'⟫_ℝ
          = ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
              ∑ r, ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := by
            refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun x' hx' ↦ ?_
            rw [hinner x x' hx hx', Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ x ∈ vv.support, ∑ r, ∑ x' ∈ vv.support,
              ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
              ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := Finset.sum_comm
    rw [hsum_eq]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    let c : X →₀ ℝ := Finsupp.onFinset vv.support
      (fun x ↦ if x ∈ vv.support then ⟪(b r : V), vv x⟫_ℝ else 0)
      (fun x hx ↦ by by_contra h; exact hx (ite_eq_right_iff.mpr fun hm ↦ (h hm).elim))
    have hcr := hk.2 c
    have hc_eq : (c.sum fun x a ↦ c.sum fun x' b' ↦ star a * k x x' * b') =
        ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
          ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := by
      have hsub : c.support ⊆ vv.support := Finsupp.support_onFinset_subset
      rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
      have hcx : c x = ⟪(b r : V), vv x⟫_ℝ := by
        simp only [c, Finsupp.onFinset_apply, ite_eq_left_iff]
        intro h; exact (h hx).elim
      have hcx' : c x' = ⟪(b r : V), vv x'⟫_ℝ := by
        simp only [c, Finsupp.onFinset_apply, ite_eq_left_iff]
        intro h; exact (h hx').elim
      rw [hcx, hcx', star_trivial, hsym x' x]
    linarith [hcr]

/-- On a nontrivial real Hilbert space `V`, the separable operator-valued kernel
`(x, y) ↦ k x y • id ℝ V` is positive semidefinite if and only if `k` is positive semidefinite. -/
theorem posSemidef_scalarId_opKernel_iff {X V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V] {k : X → X → ℝ} :
    (Matrix.of fun x y : X ↦ k x y • ContinuousLinearMap.id ℝ V).PosSemidef ↔
      Matrix.PosSemidef k := by
  refine ⟨fun hK ↦ ?_, posSemidef_scalarId_opKernel⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    have hadj := congrArg (fun T : V →L[ℝ] V ↦ ⟪T v, v⟫_ℝ) (hK.isHermitian.apply a b)
    simp only [Matrix.of_apply, star_eq_adjoint, adjoint_inner_left, smul_apply, id_apply,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hadj
    exact mul_right_cancel₀ hvpos.ne' hadj.symm
  refine ⟨Matrix.IsHermitian.ext fun a b ↦ hsym b a, fun c ↦ ?_⟩
  let vv : X →₀ V := c.mapRange (· • v) (zero_smul ℝ v)
  have hre := hK.re_sum_kernel' vv
  have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪(Matrix.of fun a b : X ↦ k a b • ContinuousLinearMap.id ℝ V) x' x w, w'⟫_ℝ) =
      (c.sum fun x a ↦ c.sum fun x' b ↦ star a * k x x' * b) * ‖v‖ ^ 2 := by
    simp only [vv, Matrix.of_apply, smul_apply, id_apply]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp_rw [Finsupp.sum_mapRange_index (fun _ ↦ inner_zero_right _)]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      star_trivial, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [hsym x' x]
    ring
  rw [RCLike.re_to_real, hsum] at hre
  exact nonneg_of_mul_nonneg_left hre hvpos

/-- Any scalar kernel `k` underlying a separable RKHS `H` on a nontrivial real Hilbert space `V`
is positive semidefinite. -/
theorem IsScalarIdKernel.posSemidef {X V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {k : X → X → ℝ} (hk : IsScalarIdKernel H k) : Matrix.PosSemidef k := by
  rw [isScalarIdKernel_iff] at hk
  rw [← posSemidef_scalarId_opKernel_iff (V := V)]
  have hker : (Matrix.of fun x y : X ↦ k x y • ContinuousLinearMap.id ℝ V) = kernel H :=
    Matrix.ext fun x y ↦ (hk x y).symm
  rw [hker]
  exact posSemidef_kernel H

end ScalarIdPosSemidef

/-! ### 2. Dirac dual evaluation functionals and finite Gram identities -/

section DiracDual

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]

/-- The **Dirac evaluation functional** `diracDual H x α : StrongDual ℝ H` sending `f : H` to
`⟪α, f x⟫_ℝ`. -/
@[expose] def diracDual (x : X) (α : V) : StrongDual ℝ H :=
  (innerSL ℝ α).comp (eval H x)

/-- Definitional expansion of `RKHS.diracDual`. -/
theorem diracDual_def (x : X) (α : V) :
    diracDual H x α = (innerSL ℝ α).comp (eval H x) := rfl

variable {H}

/-- Evaluation formula for `RKHS.diracDual`: `diracDual H x α f = ⟪α, f x⟫_ℝ`. -/
@[simp, grind =]
theorem diracDual_apply (x : X) (α : V) (f : H) :
    diracDual H x α f = ⟪α, f x⟫_ℝ := by
  simp [diracDual_def]

/-- The Dirac dual functional at vector weight `0` vanishes. -/
@[simp]
theorem diracDual_zero (x : X) : diracDual H x (0 : V) = 0 := by
  ext f; simp

/-- Additivity of `RKHS.diracDual` in the target vector weight. -/
@[simp]
theorem diracDual_add (x : X) (α β : V) :
    diracDual H x (α + β) = diracDual H x α + diracDual H x β := by
  ext f; simp [inner_add_left]

/-- Subtraction formula for `RKHS.diracDual` in the target vector weight. -/
@[simp]
theorem diracDual_sub (x : X) (α β : V) :
    diracDual H x (α - β) = diracDual H x α - diracDual H x β := by
  ext f; simp [inner_sub_left]

/-- Negation formula for `RKHS.diracDual` in the target vector weight. -/
@[simp]
theorem diracDual_neg (x : X) (α : V) :
    diracDual H x (-α) = -diracDual H x α := by
  ext f; simp

/-- Real scalar homogeneity of `RKHS.diracDual` in the target vector weight. -/
@[simp]
theorem diracDual_smul (x : X) (r : ℝ) (α : V) :
    diracDual H x (r • α) = r • diracDual H x α := by
  ext f; simp [real_inner_smul_left]

section CompleteDiracDual

variable [CompleteSpace V] [CompleteSpace H]

variable (H) in
/-- Fréchet–Riesz identification of `kerFun H x α` with `diracDual H x α`. -/
@[simp]
theorem toDual_kerFun_eq_diracDual (x : X) (α : V) :
    InnerProductSpace.toDual ℝ H (kerFun H x α) = diracDual H x α := by
  ext f; simp

variable (H) in
/-- Inverse Fréchet–Riesz identification sending `diracDual H x α` back to `kerFun H x α`. -/
@[simp]
theorem toDual_symm_diracDual (x : X) (α : V) :
    (InnerProductSpace.toDual ℝ H).symm (diracDual H x α) = kerFun H x α := by
  rw [← toDual_kerFun_eq_diracDual, LinearIsometryEquiv.symm_apply_apply]

/-- The dual norm of `diracDual H x α` equals `‖kerFun H x α‖`. -/
theorem norm_diracDual (x : X) (α : V) :
    ‖diracDual H x α‖ = ‖kerFun H x α‖ := by
  rw [← toDual_kerFun_eq_diracDual, LinearIsometryEquiv.norm_map]

/-- Squared dual norm of `diracDual H x α` in terms of the reproducing kernel. -/
theorem norm_diracDual_sq (x : X) (α : V) :
    ‖diracDual H x α‖ ^ 2 = ⟪kernel H x x α, α⟫_ℝ := by
  rw [norm_diracDual, ← real_inner_self_eq_norm_sq, kernel_inner]

/-- Inner product of two Riesz representatives of Dirac duals in `H`. -/
theorem inner_toDual_symm_diracDual (x y : X) (α β : V) :
    ⟪(InnerProductSpace.toDual ℝ H).symm (diracDual H x α),
      (InnerProductSpace.toDual ℝ H).symm (diracDual H y β)⟫_ℝ = ⟪kernel H y x α, β⟫_ℝ := by
  rw [toDual_symm_diracDual, toDual_symm_diracDual, kernel_inner]

/-- Squared dual norm of `diracDual H x α` for a separable kernel `IsScalarIdKernel H k`. -/
theorem norm_diracDual_sq_of_isScalarIdKernel {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (x : X) (α : V) :
    ‖diracDual H x α‖ ^ 2 = k x x * ‖α‖ ^ 2 := by
  rw [isScalarIdKernel_iff] at hk
  rw [norm_diracDual_sq, hk x x, smul_apply, id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- Inner product of Riesz representatives of Dirac duals for a separable kernel
`IsScalarIdKernel H k`. -/
theorem inner_toDual_symm_diracDual_of_isScalarIdKernel {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (x y : X) (α β : V) :
    ⟪(InnerProductSpace.toDual ℝ H).symm (diracDual H x α),
      (InnerProductSpace.toDual ℝ H).symm (diracDual H y β)⟫_ℝ = k x y * ⟪α, β⟫_ℝ := by
  rw [isScalarIdKernel_iff] at hk
  rw [toDual_symm_diracDual, toDual_symm_diracDual, kerFun_inner, kerFun_apply, hk x y,
    smul_apply, id_apply, real_inner_smul_right]

/-- Exact Gram inner product of Riesz representatives of two finite Dirac sums when
`IsScalarIdKernel H k`. -/
theorem inner_toDual_symm_sum_diracDual {n m : ℕ} {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (x : Fin n → X) (α : Fin n → V) (y : Fin m → X) (β : Fin m → V) :
    ⟪(InnerProductSpace.toDual ℝ H).symm (∑ i : Fin n, diracDual H (x i) (α i)),
      (InnerProductSpace.toDual ℝ H).symm (∑ j : Fin m, diracDual H (y j) (β j))⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin m, k (x i) (y j) * ⟪α i, β j⟫_ℝ := by
  rw [isScalarIdKernel_iff] at hk
  rw [map_sum, map_sum, sum_inner]
  simp only [toDual_symm_diracDual, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kerFun_inner, kerFun_apply, hk (x i) (y j), smul_apply, id_apply, real_inner_smul_right]

/-- Exact squared dual norm of a finite Dirac sum when `IsScalarIdKernel H k`. -/
theorem norm_sum_diracDual_sq {n : ℕ} {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (x : Fin n → X) (α : Fin n → V) :
    ‖∑ i : Fin n, diracDual H (x i) (α i)‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, k (x i) (x j) * ⟪α i, α j⟫_ℝ := by
  rw [← (InnerProductSpace.toDual ℝ H).symm.norm_map, ← real_inner_self_eq_norm_sq]
  exact inner_toDual_symm_sum_diracDual hk x α x α

end CompleteDiracDual

end DiracDual

/-! ### 3. Target-isometry equivariance on separable RKHSs and their strong duals -/

section TargetIsometryEquiv

variable {X V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X V₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X V₂]

private lemma denseRange_finsuppLsum_kerFun_real :
    DenseRange (Finsupp.lsum ℝ fun x : X ↦ (kerFun H₁ x).toLinearMap) := by
  let L : (X →₀ V₁) →ₗ[ℝ] H₁ := Finsupp.lsum ℝ fun x ↦ (kerFun H₁ x).toLinearMap
  change Dense (L.range : Set H₁)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hsub : Submodule.span ℝ {kerFun H₁ x v | (x : X) (v : V₁)} ≤ L.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    exact ⟨Finsupp.single x v, by simp [L]⟩
  exact top_unique ((kerFun_dense H₁).symm ▸ Submodule.topologicalClosure_mono hsub)

private lemma norm_finsuppSum_kerFun_scalarId_sq {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {k : X → X → ℝ} (hk : IsScalarIdKernel H k) (vv : X →₀ V) :
    ‖vv.sum fun x v ↦ kerFun H x v‖ ^ 2 =
      vv.sum fun x w ↦ vv.sum fun x' w' ↦ k x' x * ⟪w, w'⟫_ℝ := by
  rw [isScalarIdKernel_iff] at hk
  rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
  refine Finsupp.sum_congr fun x w ↦ ?_
  rw [Finsupp.inner_sum]
  refine Finsupp.sum_congr fun x' w' ↦ ?_
  rw [← kernel_inner, hk x' x, smul_apply, id_apply, real_inner_smul_left]

private lemma norm_finsuppSum_kerFun_map_target_sq {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (vv : X →₀ V₁) :
    ‖vv.sum fun x v ↦ kerFun H₂ x (B v)‖ = ‖vv.sum fun x v ↦ kerFun H₁ x v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : ‖vv.sum fun x v ↦ kerFun H₁ x v‖ ^ 2 =
      vv.sum fun x w ↦ vv.sum fun x' w' ↦ k x' x * ⟪w, w'⟫_ℝ :=
    norm_finsuppSum_kerFun_scalarId_sq hk₁ vv
  have h2 : ‖vv.sum fun x v ↦ kerFun H₂ x (B v)‖ ^ 2 =
      vv.sum fun x w ↦ vv.sum fun x' w' ↦ k x' x * ⟪w, w'⟫_ℝ := by
    rw [isScalarIdKernel_iff] at hk₂
    rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
    refine Finsupp.sum_congr fun x w ↦ ?_
    rw [Finsupp.inner_sum]
    refine Finsupp.sum_congr fun x' w' ↦ ?_
    rw [← kernel_inner, hk₂ x' x, smul_apply, id_apply, real_inner_smul_left, B.inner_map_map]
  exact h2.trans h1.symm

private def targetLinearIsometry {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂) :
    H₁ →ₗᵢ[ℝ] H₂ :=
  let E₁ : (X →₀ V₁) →ₗ[ℝ] H₁ := Finsupp.lsum ℝ fun x ↦ (kerFun H₁ x).toLinearMap
  let E₂ : (X →₀ V₁) →ₗ[ℝ] H₂ :=
    Finsupp.lsum ℝ fun x ↦ (kerFun H₂ x).toLinearMap.comp B.toLinearMap
  have hdense₁ : DenseRange E₁ := denseRange_finsuppLsum_kerFun_real
  have hnorm : ∀ vv : X →₀ V₁, ‖E₂ vv‖ = ‖E₁ vv‖ := fun vv ↦ by
    simpa [E₁, E₂, Finsupp.lsum_apply, LinearMap.coe_comp, Function.comp_def,
      ContinuousLinearMap.coe_coe] using norm_finsuppSum_kerFun_map_target_sq hk₁ hk₂ B vv
  have hbound : ∃ C : ℝ, ∀ vv : X →₀ V₁, ‖E₂ vv‖ ≤ C * ‖E₁ vv‖ :=
    ⟨1, fun vv ↦ by simp [hnorm vv]⟩
  let T : H₁ →L[ℝ] H₂ := E₂.extendOfNorm E₁
  { toLinearMap := T.toLinearMap
    norm_map' := fun f ↦ hdense₁.induction_on f (isClosed_eq T.continuous.norm continuous_norm)
      fun vv ↦ by
        change ‖T (E₁ vv)‖ = ‖E₁ vv‖
        rw [LinearMap.extendOfNorm_eq hdense₁ hbound vv, hnorm vv] }

private lemma targetLinearIsometry_kerFun {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (x : X) (v : V₁) :
    targetLinearIsometry hk₁ hk₂ B (kerFun H₁ x v) = kerFun H₂ x (B v) := by
  let E₁ : (X →₀ V₁) →ₗ[ℝ] H₁ := Finsupp.lsum ℝ fun y ↦ (kerFun H₁ y).toLinearMap
  let E₂ : (X →₀ V₁) →ₗ[ℝ] H₂ :=
    Finsupp.lsum ℝ fun y ↦ (kerFun H₂ y).toLinearMap.comp B.toLinearMap
  have hdense₁ : DenseRange E₁ := denseRange_finsuppLsum_kerFun_real
  have hnorm : ∀ vv : X →₀ V₁, ‖E₂ vv‖ = ‖E₁ vv‖ := fun vv ↦ by
    simpa [E₁, E₂, Finsupp.lsum_apply, LinearMap.coe_comp, Function.comp_def,
      ContinuousLinearMap.coe_coe] using norm_finsuppSum_kerFun_map_target_sq hk₁ hk₂ B vv
  have hbound : ∃ C : ℝ, ∀ vv : X →₀ V₁, ‖E₂ vv‖ ≤ C * ‖E₁ vv‖ :=
    ⟨1, fun vv ↦ by simp [hnorm vv]⟩
  have h1 : E₁ (Finsupp.single x v) = kerFun H₁ x v := by simp [E₁]
  have h2 : E₂ (Finsupp.single x v) = kerFun H₂ x (B v) := by simp [E₂]
  calc targetLinearIsometry hk₁ hk₂ B (kerFun H₁ x v)
      = E₂.extendOfNorm E₁ (E₁ (Finsupp.single x v)) := by rw [← h1]; rfl
    _ = E₂ (Finsupp.single x v) := LinearMap.extendOfNorm_eq hdense₁ hbound _
    _ = kerFun H₂ x (B v) := h2

/-- Given two separable RKHSs `H₁` and `H₂` sharing the scalar kernel `k` and a target linear
isometry equivalence `B : V₁ ≃ₗᵢ[ℝ] V₂`, `RKHS.targetLinearIsometryEquiv hk₁ hk₂ B` is the
canonical linear isometry equivalence `H₁ ≃ₗᵢ[ℝ] H₂` intertwining evaluation with `B`. -/
def targetLinearIsometryEquiv {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂) :
    H₁ ≃ₗᵢ[ℝ] H₂ :=
  LinearIsometryEquiv.ofSurjective (targetLinearIsometry hk₁ hk₂ B) <| by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← kerFun_dense H₂]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (targetLinearIsometry hk₁ hk₂ B).isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨x, w, rfl⟩
    refine ⟨kerFun H₁ x (B.symm w), ?_⟩
    change targetLinearIsometry hk₁ hk₂ B (kerFun H₁ x (B.symm w)) = kerFun H₂ x w
    rw [targetLinearIsometry_kerFun, B.apply_symm_apply]

/-- Feature-map transport under `RKHS.targetLinearIsometryEquiv`:
`targetLinearIsometryEquiv hk₁ hk₂ B (kerFun H₁ x v) = kerFun H₂ x (B v)`. -/
@[simp]
theorem targetLinearIsometryEquiv_kerFun {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (x : X) (v : V₁) :
    targetLinearIsometryEquiv hk₁ hk₂ B (kerFun H₁ x v) = kerFun H₂ x (B v) := by
  rw [targetLinearIsometryEquiv, LinearIsometryEquiv.coe_ofSurjective]
  exact targetLinearIsometry_kerFun hk₁ hk₂ B x v

/-- Pointwise evaluation intertwining for `RKHS.targetLinearIsometryEquiv`:
`(targetLinearIsometryEquiv hk₁ hk₂ B f) x = B (f x)`. -/
@[simp, grind =]
theorem targetLinearIsometryEquiv_apply {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (f : H₁) (x : X) :
    targetLinearIsometryEquiv hk₁ hk₂ B f x = B (f x) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← inner_kerFun, ← B.apply_symm_apply w, ← targetLinearIsometryEquiv_kerFun hk₁ hk₂ B,
    LinearIsometryEquiv.inner_map_map, inner_kerFun, ← B.inner_map_map, B.apply_symm_apply]

/-- Pointwise evaluation intertwining for the inverse of `RKHS.targetLinearIsometryEquiv`. -/
@[simp, grind =]
theorem targetLinearIsometryEquiv_symm_apply {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (g : H₂) (x : X) :
    (targetLinearIsometryEquiv hk₁ hk₂ B).symm g x = B.symm (g x) := by
  have h := targetLinearIsometryEquiv_apply hk₁ hk₂ B
    ((targetLinearIsometryEquiv hk₁ hk₂ B).symm g) x
  rw [(targetLinearIsometryEquiv hk₁ hk₂ B).apply_symm_apply] at h
  exact (B.symm_apply_eq.mpr h).symm

/-- Inverse feature-map transport under `RKHS.targetLinearIsometryEquiv`. -/
@[simp]
theorem targetLinearIsometryEquiv_symm_kerFun {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (x : X) (w : V₂) :
    (targetLinearIsometryEquiv hk₁ hk₂ B).symm (kerFun H₂ x w) = kerFun H₁ x (B.symm w) := by
  apply (targetLinearIsometryEquiv hk₁ hk₂ B).injective
  rw [LinearIsometryEquiv.apply_symm_apply, targetLinearIsometryEquiv_kerFun, B.apply_symm_apply]

/-- Uniqueness of `RKHS.targetLinearIsometryEquiv`: any linear isometry equivalence `H₁ ≃ₗᵢ[ℝ] H₂`
intertwining evaluation with `B` coincides with `targetLinearIsometryEquiv hk₁ hk₂ B`. -/
theorem targetLinearIsometryEquiv_unique {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    {U : H₁ ≃ₗᵢ[ℝ] H₂} (hU : ∀ f x, U f x = B (f x)) :
    U = targetLinearIsometryEquiv hk₁ hk₂ B := by
  ext f x
  rw [hU, targetLinearIsometryEquiv_apply]

/-- Induced isometric equivalence `StrongDual ℝ H₁ ≃ₗᵢ[ℝ] StrongDual ℝ H₂` between strong duals
under a target linear isometry equivalence `B : V₁ ≃ₗᵢ[ℝ] V₂`, obtained by precomposing with
`(targetLinearIsometryEquiv hk₁ hk₂ B).symm`. -/
@[expose] def dualTargetLinearIsometryEquiv {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂) :
    StrongDual ℝ H₁ ≃ₗᵢ[ℝ] StrongDual ℝ H₂ :=
  let U := targetLinearIsometryEquiv hk₁ hk₂ B
  { toFun := fun ℓ ↦ ℓ.comp U.symm.toLinearIsometry.toContinuousLinearMap
    invFun := fun ℓ ↦ ℓ.comp U.toLinearIsometry.toContinuousLinearMap
    left_inv := fun ℓ ↦ by ext f; simp
    right_inv := fun ℓ ↦ by ext g; simp
    map_add' := fun ℓ₁ ℓ₂ ↦ by ext g; simp
    map_smul' := fun r ℓ ↦ by ext g; simp
    norm_map' := fun ℓ ↦ by
      refine le_antisymm ?_ ?_
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          simpa using mul_le_of_le_one_right (norm_nonneg ℓ)
            U.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
      · calc ‖ℓ‖ = ‖(ℓ.comp U.symm.toLinearIsometry.toContinuousLinearMap).comp
              U.toLinearIsometry.toContinuousLinearMap‖ := by
              congr 1; ext f; simp
          _ ≤ ‖ℓ.comp U.symm.toLinearIsometry.toContinuousLinearMap‖ *
              ‖U.toLinearIsometry.toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖ℓ.comp U.symm.toLinearIsometry.toContinuousLinearMap‖ := by
              simpa using mul_le_of_le_one_right (norm_nonneg _)
                U.toLinearIsometry.norm_toContinuousLinearMap_le }

/-- Action of `RKHS.dualTargetLinearIsometryEquiv` on dual functionals. -/
@[simp, grind =]
theorem dualTargetLinearIsometryEquiv_apply {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (ℓ : StrongDual ℝ H₁) (g : H₂) :
    dualTargetLinearIsometryEquiv hk₁ hk₂ B ℓ g =
      ℓ ((targetLinearIsometryEquiv hk₁ hk₂ B).symm g) := rfl

/-- `RKHS.dualTargetLinearIsometryEquiv` intertwines `InnerProductSpace.toDual` with
`RKHS.targetLinearIsometryEquiv`. -/
theorem dualTargetLinearIsometryEquiv_toDual {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂) (f : H₁) :
    dualTargetLinearIsometryEquiv hk₁ hk₂ B (InnerProductSpace.toDual ℝ H₁ f) =
      InnerProductSpace.toDual ℝ H₂ (targetLinearIsometryEquiv hk₁ hk₂ B f) := by
  ext g
  rw [dualTargetLinearIsometryEquiv_apply, toDual_apply_apply, toDual_apply_apply]
  have h := (targetLinearIsometryEquiv hk₁ hk₂ B).inner_map_map f
    ((targetLinearIsometryEquiv hk₁ hk₂ B).symm g)
  rw [(targetLinearIsometryEquiv hk₁ hk₂ B).apply_symm_apply] at h
  exact h.symm

/-- `RKHS.dualTargetLinearIsometryEquiv` sends `diracDual H₁ x α` to `diracDual H₂ x (B α)`. -/
@[simp]
theorem dualTargetLinearIsometryEquiv_diracDual {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (x : X) (α : V₁) :
    dualTargetLinearIsometryEquiv hk₁ hk₂ B (diracDual H₁ x α) = diracDual H₂ x (B α) := by
  ext g
  rw [dualTargetLinearIsometryEquiv_apply, diracDual_apply, diracDual_apply,
    targetLinearIsometryEquiv_symm_apply, ← B.inner_map_map, B.apply_symm_apply]

/-- `RKHS.dualTargetLinearIsometryEquiv` maps finite Dirac sums in `StrongDual ℝ H₁` to the
corresponding `B`-transformed finite Dirac sums in `StrongDual ℝ H₂`. -/
theorem dualTargetLinearIsometryEquiv_sum_diracDual {n : ℕ} {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (x : Fin n → X) (α : Fin n → V₁) :
    dualTargetLinearIsometryEquiv hk₁ hk₂ B (∑ i : Fin n, diracDual H₁ (x i) (α i)) =
      ∑ i : Fin n, diracDual H₂ (x i) (B (α i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dualTargetLinearIsometryEquiv_diracDual hk₁ hk₂ B _ _

/-- Norm invariance of finite Dirac sums under a target linear isometry equivalence
`B : V₁ ≃ₗᵢ[ℝ] V₂`. -/
theorem norm_sum_diracDual_targetLinearIsometryEquiv {n : ℕ} {k : X → X → ℝ}
    (hk₁ : IsScalarIdKernel H₁ k) (hk₂ : IsScalarIdKernel H₂ k) (B : V₁ ≃ₗᵢ[ℝ] V₂)
    (x : Fin n → X) (α : Fin n → V₁) :
    ‖∑ i : Fin n, diracDual H₂ (x i) (B (α i))‖ = ‖∑ i : Fin n, diracDual H₁ (x i) (α i)‖ := by
  rw [← dualTargetLinearIsometryEquiv_sum_diracDual hk₁ hk₂ B x α,
    LinearIsometryEquiv.norm_map]

end TargetIsometryEquiv

/-! ### 4. Deterministic Nyström projection and trace error bound -/

section NystromDefs

/-- Finite rectangular kernel Gram matrix `(K x y) i j = k (x i) (y j)`. -/
@[expose] def kernelMatrix {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (y : Fin m → X) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ k (x i) (y j)

/-- Unfolding formula for `RKHS.kernelMatrix`. -/
theorem kernelMatrix_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (y : Fin m → X) :
    kernelMatrix k x y = Matrix.of fun i j ↦ k (x i) (y j) := rfl

/-- Entry evaluation of `RKHS.kernelMatrix`. -/
@[simp, grind =]
theorem kernelMatrix_apply {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (y : Fin m → X)
    (i : Fin n) (j : Fin m) :
    kernelMatrix k x y i j = k (x i) (y j) := rfl

/-- For a symmetric scalar kernel `k`, `(kernelMatrix k x c)ᴴ = kernelMatrix k c x`. -/
theorem kernelMatrix_conjTranspose_of_symm {X : Type*} {n m : ℕ} {k : X → X → ℝ}
    (hsym : ∀ a b : X, k a b = k b a) (x : Fin n → X) (c : Fin m → X) :
    (kernelMatrix k x c)ᴴ = kernelMatrix k c x := by
  ext j i
  simp [Matrix.conjTranspose_apply, hsym]

/-- Any square kernel Gram matrix `kernelMatrix k x x` of a positive-semidefinite kernel `k` is
positive semidefinite. -/
theorem kernelMatrix_posSemidef {X : Type*} {n : ℕ} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (x : Fin n → X) : (kernelMatrix k x x).PosSemidef :=
  hk.submatrix x

/-- Control-point right-hand vector `Y_c j = ∑ i, k (c j) (x i) • α i` in `V`. -/
@[expose] def nystromRHS {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) : Fin m → V :=
  fun j ↦ ∑ i : Fin n, k (c j) (x i) • α i

/-- Unfolding formula for `RKHS.nystromRHS`. -/
theorem nystromRHS_def {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) :
    nystromRHS k x α c = fun j ↦ ∑ i : Fin n, k (c j) (x i) • α i := rfl

/-- Evaluation formula for `RKHS.nystromRHS`. -/
@[simp, grind =]
theorem nystromRHS_apply {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) (j : Fin m) :
    nystromRHS k x α c j = ∑ i : Fin n, k (c j) (x i) • α i := rfl

/-- Deterministic Nyström weights `w j = ∑ l, (K_CC⁺) j l • Y_c l` projecting the finite Dirac
sum `∑ i, diracDual H (x i) (α i)` onto the control points `c : Fin m → X`. -/
@[expose] def nystromWeights {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) : Fin m → V :=
  fun j ↦ ∑ l : Fin m, (kernelMatrix k c c).covariancePseudoInverse j l • nystromRHS k x α c l

/-- Unfolding formula for `RKHS.nystromWeights`. -/
theorem nystromWeights_def {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) :
    nystromWeights k x α c =
      fun j ↦ ∑ l : Fin m,
        (kernelMatrix k c c).covariancePseudoInverse j l • nystromRHS k x α c l := rfl

/-- Evaluation formula for `RKHS.nystromWeights`. -/
@[simp, grind =]
theorem nystromWeights_apply {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) (j : Fin m) :
    nystromWeights k x α c j =
      ∑ l : Fin m, (kernelMatrix k c c).covariancePseudoInverse j l •
        ∑ i : Fin n, k (c l) (x i) • α i := rfl

/-- Generalized Nyström Schur complement `S = K_XX - K_XC * K_CC⁺ * K_CX`. -/
@[expose] def nystromSchur {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (c : Fin m → X) :
    Matrix (Fin n) (Fin n) ℝ :=
  kernelMatrix k x x -
    kernelMatrix k x c * (kernelMatrix k c c).covariancePseudoInverse * kernelMatrix k c x

/-- Unfolding formula for `RKHS.nystromSchur`. -/
theorem nystromSchur_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (c : Fin m → X) :
    nystromSchur k x c = kernelMatrix k x x -
      kernelMatrix k x c * (kernelMatrix k c c).covariancePseudoInverse * kernelMatrix k c x := rfl

/-- When `K_CC` is positive definite, `nystromWeights` uses the ordinary matrix inverse `K_CC⁻¹`. -/
theorem nystromWeights_eq_inv {X V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    {k : X → X → ℝ} (x : Fin n → X) (α : Fin n → V) {c : Fin m → X}
    (hCC : (kernelMatrix k c c).PosDef) :
    nystromWeights k x α c =
      fun j ↦ ∑ l : Fin m, (kernelMatrix k c c)⁻¹ j l • nystromRHS k x α c l := by
  ext1 j
  rw [nystromWeights_def, Matrix.covariancePseudoInverse_of_posDef hCC]

/-- When `k` is strictly positive definite and `c` is injective, `nystromWeights` uses `K_CC⁻¹`. -/
theorem nystromWeights_eq_inv_of_isStrictlyPosDef {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {n m : ℕ} {k : X → X → ℝ} (hk_spd : Matrix.IsStrictlyPosDef k) (x : Fin n → X) (α : Fin n → V)
    {c : Fin m → X} (hc : Function.Injective c) :
    nystromWeights k x α c =
      fun j ↦ ∑ l : Fin m, (kernelMatrix k c c)⁻¹ j l • nystromRHS k x α c l :=
  nystromWeights_eq_inv x α (hk_spd.posDef_submatrix hc)

/-- When `K_CC` is positive definite, `nystromSchur k x c` equals `K_XX - K_XC * K_CC⁻¹ * K_CX`. -/
theorem nystromSchur_eq_inv {X : Type*} {n m : ℕ} {k : X → X → ℝ} (x : Fin n → X) {c : Fin m → X}
    (hCC : (kernelMatrix k c c).PosDef) :
    nystromSchur k x c =
      kernelMatrix k x x - kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x := by
  rw [nystromSchur_def, Matrix.covariancePseudoInverse_of_posDef hCC]

end NystromDefs

section NystromError

private lemma joint_gram_posSemidef {X : Type*} {n m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (x : Fin n → X) (c : Fin m → X) :
    (Matrix.fromBlocks (kernelMatrix k x x) (kernelMatrix k x c) (kernelMatrix k x c)ᴴ
      (kernelMatrix k c c)).PosSemidef := by
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hk.isHermitian.apply b a
  have hsub : (Matrix.fromBlocks (kernelMatrix k x x) (kernelMatrix k x c) (kernelMatrix k x c)ᴴ
      (kernelMatrix k c c)) = (Matrix.of k).submatrix (Sum.elim x c) (Sum.elim x c) := by
    ext (i | j) (i' | j') <;> simp [hsym]
  rw [hsub]
  exact hk.submatrix (Sum.elim x c)

private lemma mul_covariancePseudoInverse_mul_kernelMatrix {X : Type*} {n m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (x : Fin n → X) (c : Fin m → X) :
    kernelMatrix k c c * (kernelMatrix k c c).covariancePseudoInverse * kernelMatrix k c x =
      kernelMatrix k c x := by
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hk.isHermitian.apply b a
  have hM := joint_gram_posSemidef hk x c
  have hcancel := hM.toBlocks₁₂_mul_covariancePseudoInverse_mul
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂] at hcancel
  have htr := congrArg Matrix.conjTranspose hcancel
  have hCC_herm : (kernelMatrix k c c).IsHermitian :=
    (kernelMatrix_posSemidef hk c).isHermitian
  have hCC_pinv_herm : (kernelMatrix k c c).covariancePseudoInverse.IsHermitian :=
    (Matrix.posSemidef_covariancePseudoInverse _).isHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hCC_herm.eq,
    hCC_pinv_herm.eq, kernelMatrix_conjTranspose_of_symm hsym] at htr
  exact htr

/-- For any positive-semidefinite kernel `k`, the Nyström Schur complement `nystromSchur k x c` is
positive semidefinite. -/
theorem nystromSchur_posSemidef {X : Type*} {n m : ℕ} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (x : Fin n → X) (c : Fin m → X) : (nystromSchur k x c).PosSemidef := by
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hk.isHermitian.apply b a
  have hschur := (joint_gram_posSemidef hk x c).schur_complement₂₂_covariancePseudoInverse
  rwa [kernelMatrix_conjTranspose_of_symm hsym] at hschur

/-- For any separable RKHS `H` on a nontrivial real Hilbert space `V`, `nystromSchur k x c` is
positive semidefinite. -/
theorem IsScalarIdKernel.nystromSchur_posSemidef {X V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {n m : ℕ} {k : X → X → ℝ} (hk : IsScalarIdKernel H k) (x : Fin n → X) (c : Fin m → X) :
    (nystromSchur k x c).PosSemidef :=
  RKHS.nystromSchur_posSemidef hk.posSemidef x c

variable {X V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]

/-- **Control-point interpolation / normal equation**: the Riesz representative of the Nyström
Dirac sum agrees pointwise with the original Dirac sum at every control point `c l`. -/
theorem nystromWeights_eval_control_eq {n m : ℕ} {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) (l : Fin m) :
    ((InnerProductSpace.toDual ℝ H).symm
        (∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j))) (c l) =
      ((InnerProductSpace.toDual ℝ H).symm (∑ i : Fin n, diracDual H (x i) (α i))) (c l) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  have hmul := mul_covariancePseudoInverse_mul_kernelMatrix hk.posSemidef x c
  rw [isScalarIdKernel_iff] at hk
  rw [map_sum, map_sum, ← eval_apply (H := H) (c l), ← eval_apply (H := H) (c l),
    map_sum, map_sum]
  simp only [eval_apply, toDual_symm_diracDual, kerFun_apply, hk (c l), smul_apply, id_apply,
    nystromWeights_apply]
  have h1 :
      ∑ j : Fin m, k (c l) (c j) •
          ∑ r : Fin m, (kernelMatrix k c c).covariancePseudoInverse j r •
            ∑ i : Fin n, k (c r) (x i) • α i =
        ∑ i : Fin n,
          (kernelMatrix k c c * (kernelMatrix k c c).covariancePseudoInverse *
            kernelMatrix k c x) l i • α i := by
    simp_rw [Finset.smul_sum, smul_smul]
    calc ∑ j : Fin m, ∑ r : Fin m, ∑ i : Fin n,
            (k (c l) (c j) * ((kernelMatrix k c c).covariancePseudoInverse j r * k (c r) (x i))) •
              α i
        = ∑ j : Fin m, ∑ i : Fin n, ∑ r : Fin m,
            (k (c l) (c j) * ((kernelMatrix k c c).covariancePseudoInverse j r * k (c r) (x i))) •
              α i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin m, ∑ r : Fin m,
            (k (c l) (c j) * ((kernelMatrix k c c).covariancePseudoInverse j r * k (c r) (x i))) •
              α i := Finset.sum_comm
      _ = ∑ i : Fin n,
            (kernelMatrix k c c * (kernelMatrix k c c).covariancePseudoInverse *
              kernelMatrix k c x) l i • α i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [kernelMatrix_apply, Matrix.mul_apply, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_smul]
  rw [h1, hmul]
  rfl

/-- Orthogonality of the Nyström residual to every control-point Dirac functional
`diracDual H (c l) v`. -/
theorem inner_toDual_symm_nystrom_residual_diracDual_control {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X)
    (l : Fin m) (v : V) :
    ⟪(InnerProductSpace.toDual ℝ H).symm
        (∑ i : Fin n, diracDual H (x i) (α i) -
          ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)),
      (InnerProductSpace.toDual ℝ H).symm (diracDual H (c l) v)⟫_ℝ = 0 := by
  rw [map_sub, toDual_symm_diracDual, inner_kerFun, coe_sub, Pi.sub_apply,
    nystromWeights_eval_control_eq hk x α c l, sub_self, inner_zero_left]

/-- **Exact Nyström residual norm identity**: the squared dual norm of the Nyström residual equals
the quadratic form of the generalized Schur complement `nystromSchur k x c` paired against
`(⟪α i₁, α i₂⟫_ℝ)`. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_eq {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) :
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, nystromSchur k x c i₁ i₂ * ⟪α i₁, α i₂⟫_ℝ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hα : ∀ i, α i = 0 := fun i ↦ Subsingleton.elim _ _
    simp [hα]
  set u : H := (InnerProductSpace.toDual ℝ H).symm (∑ i : Fin n, diracDual H (x i) (α i))
  set w : H :=
    (InnerProductSpace.toDual ℝ H).symm (∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j))
  have horth : ⟪u - w, w⟫_ℝ = 0 := by
    have hw_eq : w = ∑ j : Fin m, kerFun H (c j) (nystromWeights k x α c j) := by
      simp [w, map_sum]
    rw [hw_eq, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simpa [u, w, map_sub] using
      inner_toDual_symm_nystrom_residual_diracDual_control hk x α c j (nystromWeights k x α c j)
  have hnorm_eq :
      ‖∑ i : Fin n, diracDual H (x i) (α i) -
          ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 =
        ⟪u, u⟫_ℝ - ⟪w, u⟫_ℝ := by
    rw [← (InnerProductSpace.toDual ℝ H).symm.norm_map, map_sub,
      ← real_inner_self_eq_norm_sq]
    change ⟪u - w, u - w⟫_ℝ = ⟪u, u⟫_ℝ - ⟪w, u⟫_ℝ
    rw [inner_sub_right, horth, sub_zero, inner_sub_left, real_inner_comm u w]
  have huu : ⟪u, u⟫_ℝ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, k (x i₁) (x i₂) * ⟪α i₁, α i₂⟫_ℝ :=
    inner_toDual_symm_sum_diracDual hk x α x α
  have hwu : ⟪w, u⟫_ℝ =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        (kernelMatrix k x c * (kernelMatrix k c c).covariancePseudoInverse *
          kernelMatrix k c x) i₁ i₂ * ⟪α i₁, α i₂⟫_ℝ := by
    rw [real_inner_comm, inner_toDual_symm_sum_diracDual hk x α c (nystromWeights k x α c)]
    simp only [nystromWeights_apply, inner_sum, real_inner_smul_right, Finset.mul_sum]
    calc ∑ i₁ : Fin n, ∑ j : Fin m, ∑ l : Fin m, ∑ i₂ : Fin n,
            k (x i₁) (c j) *
              ((kernelMatrix k c c).covariancePseudoInverse j l * (k (c l) (x i₂) * ⟪α i₁, α i₂⟫_ℝ))
        = ∑ i₁ : Fin n, ∑ j : Fin m, ∑ i₂ : Fin n, ∑ l : Fin m,
            k (x i₁) (c j) *
              ((kernelMatrix k c c).covariancePseudoInverse j l * (k (c l) (x i₂) * ⟪α i₁, α i₂⟫_ℝ))
            := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin m, ∑ l : Fin m,
            k (x i₁) (c j) *
              ((kernelMatrix k c c).covariancePseudoInverse j l * (k (c l) (x i₂) * ⟪α i₁, α i₂⟫_ℝ))
            := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            (kernelMatrix k x c * (kernelMatrix k c c).covariancePseudoInverse *
              kernelMatrix k c x) i₁ i₂ * ⟪α i₁, α i₂⟫_ℝ := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [kernelMatrix_apply]
          ring
  rw [hnorm_eq, huu, hwu, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  simp only [nystromSchur_def, Matrix.sub_apply, kernelMatrix_apply, sub_mul]

/-- **Nyström operator-norm error bound**: for any separable RKHS on a real Hilbert space `V`
(possibly infinite-dimensional) and any (possibly singular) control Gram matrix `K_CC`,
the squared dual projection error is at most `(∑ i, ‖α i‖ ^ 2) * ‖nystromSchur k x c‖` under the
Euclidean operator norm. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_le_l2_opNorm {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) :
    open scoped Matrix.Norms.L2Operator in
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 ≤
      (∑ i : Fin n, ‖α i‖ ^ 2) * ‖nystromSchur k x c‖ := by
  open scoped Matrix.Norms.L2Operator in
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hα : ∀ i, α i = 0 := fun i ↦ Subsingleton.elim _ _
    simp [hα]
  rw [norm_sum_diracDual_sub_nystromWeights_sq_eq hk x α c]
  let S := nystromSchur k x c
  have hS : S.PosSemidef := hk.nystromSchur_posSemidef x c
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range α)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range α)
  let b := stdOrthonormalBasis ℝ W
  let u : Fin (Module.finrank ℝ W) → Fin n → ℝ := fun r i ↦ ⟪(b r : V), α i⟫_ℝ
  have hinner (i₁ i₂ : Fin n) : ⟪α i₁, α i₂⟫_ℝ = ∑ r, u r i₁ * u r i₂ := by
    let w₁ : W := ⟨α i₁, Submodule.subset_span ⟨i₁, rfl⟩⟩
    let w₂ : W := ⟨α i₂, Submodule.subset_span ⟨i₂, rfl⟩⟩
    have h := b.sum_inner_mul_inner w₁ w₂
    simpa [u, w₁, w₂, real_inner_comm] using h.symm
  have hnorm_sum : (∑ i : Fin n, ‖α i‖ ^ 2) = ∑ r, ∑ i : Fin n, (u r i) ^ 2 := by
    calc ∑ i : Fin n, ‖α i‖ ^ 2
        = ∑ i : Fin n, ⟪α i, α i⟫_ℝ := by simp_rw [real_inner_self_eq_norm_sq]
      _ = ∑ i : Fin n, ∑ r, u r i * u r i :=
          Finset.sum_congr rfl fun i _ ↦ hinner i i
      _ = ∑ r, ∑ i : Fin n, (u r i) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hquad_eq :
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, S i₁ i₂ * ⟪α i₁, α i₂⟫_ℝ) =
        ∑ r, star (u r) ⬝ᵥ (S *ᵥ u r) := by
    calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, S i₁ i₂ * ⟪α i₁, α i₂⟫_ℝ
        = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ r, S i₁ i₂ * (u r i₁ * u r i₂) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [hinner i₁ i₂, Finset.mul_sum]
      _ = ∑ i₁ : Fin n, ∑ r, ∑ i₂ : Fin n, S i₁ i₂ * (u r i₁ * u r i₂) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ i₁ : Fin n, ∑ i₂ : Fin n, S i₁ i₂ * (u r i₁ * u r i₂) := Finset.sum_comm
      _ = ∑ r, star (u r) ⬝ᵥ (S *ᵥ u r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          ring
  have hS_op : (‖S‖ • (1 : Matrix (Fin n) (Fin n) ℝ) - S).PosSemidef :=
    hS.l2_opNorm_smul_one_sub_posSemidef
  have hterm (r : Fin (Module.finrank ℝ W)) :
      star (u r) ⬝ᵥ (S *ᵥ u r) ≤ ‖S‖ * ∑ i : Fin n, (u r i) ^ 2 := by
    have hnn := hS_op.dotProduct_mulVec_nonneg (u r)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial] at hnn
    have hdot : u r ⬝ᵥ u r = ∑ i : Fin n, (u r i) ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot] at hnn
    rw [star_trivial]
    linarith
  rw [hquad_eq, hnorm_sum, Finset.sum_mul]
  calc ∑ r, star (u r) ⬝ᵥ (S *ᵥ u r)
      ≤ ∑ r, ‖S‖ * ∑ i : Fin n, (u r i) ^ 2 := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = ∑ r, (∑ i : Fin n, (u r i) ^ 2) * ‖S‖ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Nyström trace error bound**: for any separable RKHS on a real Hilbert space `V` (even
infinite-dimensional) and any (possibly singular) control Gram matrix `K_CC`,
`‖∑ i, diracDual H (x i) (α i) - ∑ j, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2`
is at most `(∑ i, ‖α i‖ ^ 2) * (nystromSchur k x c).trace`. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_le_trace {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (α : Fin n → V) (c : Fin m → X) :
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 ≤
      (∑ i : Fin n, ‖α i‖ ^ 2) * (nystromSchur k x c).trace := by
  open scoped Matrix.Norms.L2Operator in
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hα : ∀ i, α i = 0 := fun i ↦ Subsingleton.elim _ _
    simp [hα]
  exact (norm_sum_diracDual_sub_nystromWeights_sq_le_l2_opNorm hk x α c).trans
    (mul_le_mul_of_nonneg_left (hk.nystromSchur_posSemidef x c).l2_opNorm_le_trace
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Exact Nyström residual norm identity when `K_CC` is positive definite, using `K_CC⁻¹`. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_eq_of_posDef {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (α : Fin n → V) {c : Fin m → X}
    (hCC : (kernelMatrix k c c).PosDef) :
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        (kernelMatrix k x x -
          kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x) i₁ i₂ *
          ⟪α i₁, α i₂⟫_ℝ := by
  rw [← nystromSchur_eq_inv x hCC]
  exact norm_sum_diracDual_sub_nystromWeights_sq_eq hk x α c

/-- Nyström trace error bound when `K_CC` is positive definite, using
`Q_XX = K_XC * K_CC⁻¹ * K_CX`. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_le_trace_of_posDef {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (x : Fin n → X) (α : Fin n → V) {c : Fin m → X}
    (hCC : (kernelMatrix k c c).PosDef) :
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 ≤
      (∑ i : Fin n, ‖α i‖ ^ 2) *
        (kernelMatrix k x x -
          kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x).trace := by
  rw [← nystromSchur_eq_inv x hCC]
  exact norm_sum_diracDual_sub_nystromWeights_sq_le_trace hk x α c

/-- Exact Nyström residual norm identity for a strictly positive-definite scalar kernel `k` and an
injective control family `c : Fin m → X`, using `K_CC⁻¹`. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_eq_of_isStrictlyPosDef {n m : ℕ} {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (hk_spd : Matrix.IsStrictlyPosDef k)
    (x : Fin n → X) (α : Fin n → V) {c : Fin m → X} (hc : Function.Injective c) :
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        (kernelMatrix k x x -
          kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x) i₁ i₂ *
          ⟪α i₁, α i₂⟫_ℝ :=
  norm_sum_diracDual_sub_nystromWeights_sq_eq_of_posDef hk x α (hk_spd.posDef_submatrix hc)

/-- Nyström trace error bound for a strictly positive-definite scalar kernel `k` and an injective
control family `c : Fin m → X`, using `Q_XX = K_XC * K_CC⁻¹ * K_CX`. -/
theorem norm_sum_diracDual_sub_nystromWeights_sq_le_trace_of_isStrictlyPosDef {n m : ℕ}
    {k : X → X → ℝ} (hk : IsScalarIdKernel H k) (hk_spd : Matrix.IsStrictlyPosDef k)
    (x : Fin n → X) (α : Fin n → V) {c : Fin m → X} (hc : Function.Injective c) :
    ‖∑ i : Fin n, diracDual H (x i) (α i) -
        ∑ j : Fin m, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 ≤
      (∑ i : Fin n, ‖α i‖ ^ 2) *
        (kernelMatrix k x x -
          kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x).trace :=
  norm_sum_diracDual_sub_nystromWeights_sq_le_trace_of_posDef hk x α (hk_spd.posDef_submatrix hc)

end NystromError

/-! ### 5. Concrete `Fin 2` and `Fin 3` positive, saturation, and sharpness witnesses -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma e2_inner_eq (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

private lemma e2_norm_sq (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner_eq, sq, sq]

private def polyLinearKernelE2 : Matrix E2 E2 (E2 →L[ℝ] E2) :=
  Matrix.of fun u v ↦ polyKernel (E := E2) 1 0 1 u v • ContinuousLinearMap.id ℝ E2

private lemma polyLinearKernelE2_posSemidef : polyLinearKernelE2.PosSemidef :=
  posSemidef_scalarId_opKernel (posSemidef_polyKernel zero_le_one le_rfl 1)

private lemma isScalarIdKernel_ofKernel {X V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {K : Matrix X X (V →L[ℝ] V)} [Fact K.PosSemidef]
    {k : X → X → ℝ} (hK : K = Matrix.of fun u v ↦ k u v • ContinuousLinearMap.id ℝ V) :
    IsScalarIdKernel (OfKernel K) k :=
  (isScalarIdKernel_iff _ _).mpr fun u v ↦ by rw [OfKernel.kernel_ofKernel, hK]; rfl

/-- **Positive exact-recovery witness (`Fin 3` samples, `Fin 2` controls)**: for the linear
separable kernel `polyKernel 1 0 1` on `X = V = EuclideanSpace ℝ (Fin 2)`, choosing 3 sample points
`x = ![!₂[1, 0], !₂[0, 1], !₂[1, 1]]` and 2 orthonormal control points `c = ![!₂[1, 0], !₂[0, 1]]`
yields `nystromSchur = 0` and exact `0` Nyström approximation error for nonzero vector weights. -/
theorem exists_nystrom_exact_zero_finThree :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (α : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (c : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsScalarIdKernel H (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) ∧
      (α 0 ≠ 0 ∧ α 1 ≠ 0 ∧ α 2 ≠ 0) ∧
      (kernelMatrix (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) c c).PosDef ∧
      nystromSchur (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x c = 0 ∧
      ‖∑ i : Fin 3, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j)
            (nystromWeights (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x α c j)‖ ^ 2
        = 0 := by
  let k := polyKernel (E := E2) 1 0 1
  let : Fact polyLinearKernelE2.PosSemidef := ⟨polyLinearKernelE2_posSemidef⟩
  let H := OfKernel polyLinearKernelE2
  have hk : IsScalarIdKernel H k := isScalarIdKernel_ofKernel rfl
  let x : Fin 3 → E2 := ![!₂[1, 0], !₂[0, 1], !₂[1, 1]]
  let c : Fin 2 → E2 := ![!₂[1, 0], !₂[0, 1]]
  let α : Fin 3 → E2 := ![!₂[1, 2], !₂[3, -1], !₂[1, 1]]
  have hCC_eq : kernelMatrix k c c = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k, c, polyKernel_apply, e2_inner_eq, e2_norm_sq]
  have hCC_pd : (kernelMatrix k c c).PosDef := by
    rw [hCC_eq]; exact Matrix.PosDef.one
  have hS0 : nystromSchur k x c = 0 := by
    rw [nystromSchur_eq_inv x hCC_pd, hCC_eq, inv_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k, x, c, polyKernel_apply, e2_inner_eq, e2_norm_sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hα_ne : α 0 ≠ 0 ∧ α 1 ≠ 0 ∧ α 2 ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h0 := congrArg (fun v : E2 ↦ v 0) h; simp [α] at h0
    · intro h; have h0 := congrArg (fun v : E2 ↦ v 0) h; simp [α] at h0
    · intro h; have h0 := congrArg (fun v : E2 ↦ v 0) h; simp [α] at h0
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, x, α, c,
    hk, hα_ne, hCC_pd, hS0, ?_⟩
  rw [norm_sum_diracDual_sub_nystromWeights_sq_eq hk x α c, hS0]
  simp

/-- **Singular control Gram witness (`Fin 2`)**: for `polyKernel 1 0 1` on `X = V = E2`,
collinear control points `c = ![!₂[1, 0], !₂[2, 0]]` produce a singular rank-1 control matrix
`K_CC` (`¬ K_CC.PosDef`), yet `covariancePseudoInverse` yields `nystromSchur = !![0, 0; 0, 1]` and
strict intermediate Nyström error `0 < 4 < 5 = (∑ ‖α i‖²) * S.trace`. -/
theorem exists_nystrom_singular_control_intermediate_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (c : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsScalarIdKernel H (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) ∧
      ¬ (kernelMatrix (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) c c).PosDef ∧
      0 < ‖∑ i : Fin 2, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j)
            (nystromWeights (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x α c j)‖ ^ 2 ∧
      ‖∑ i : Fin 2, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j)
            (nystromWeights (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x α c j)‖ ^ 2 <
        (∑ i : Fin 2, ‖α i‖ ^ 2) *
          (nystromSchur (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x c).trace := by
  let k := polyKernel (E := E2) 1 0 1
  let : Fact polyLinearKernelE2.PosSemidef := ⟨polyLinearKernelE2_posSemidef⟩
  let H := OfKernel polyLinearKernelE2
  have hk : IsScalarIdKernel H k := isScalarIdKernel_ofKernel rfl
  let x : Fin 2 → E2 := ![!₂[1, 0], !₂[0, 1]]
  let c : Fin 2 → E2 := ![!₂[1, 0], !₂[2, 0]]
  let α : Fin 2 → E2 := ![!₂[1, 0], !₂[0, 2]]
  let K_CC := kernelMatrix k c c
  have hCC_val : K_CC = !![(1 : ℝ), 2; 2, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_CC, k, c, polyKernel_apply, e2_inner_eq, e2_norm_sq]; norm_num
  have hCC_not_pd : ¬ K_CC.PosDef := by
    intro hpd
    have hq := hpd.dotProduct_mulVec_pos (x := ![(2 : ℝ), -1]) (fun h ↦ by
      have h0 := congrFun h 0; simp at h0)
    rw [hCC_val] at hq
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
    linarith
  have hCC_psd : K_CC.PosSemidef :=
    kernelMatrix_posSemidef (posSemidef_polyKernel zero_le_one le_rfl 1) c
  let D : Matrix (Fin 2) (Fin 2) ℝ := ((25 : ℝ)⁻¹) • K_CC
  have hpinv : K_CC.covariancePseudoInverse = D := by
    symm
    refine Matrix.eq_covariancePseudoInverse_of_penrose hCC_psd ?_ ?_ ?_ ?_
    · rw [Matrix.mul_smul, Matrix.smul_mul, hCC_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hCC_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, hCC_val] <;> norm_num
    · rw [Matrix.mul_smul]
      have hKK : (K_CC * K_CC).IsHermitian := by
        have h := (Matrix.posSemidef_conjTranspose_mul_self K_CC).isHermitian
        rwa [hCC_psd.isHermitian.eq] at h
      exact hKK.smul (star_trivial _)
    · rw [Matrix.smul_mul]
      have hKK : (K_CC * K_CC).IsHermitian := by
        have h := (Matrix.posSemidef_conjTranspose_mul_self K_CC).isHermitian
        rwa [hCC_psd.isHermitian.eq] at h
      exact hKK.smul (star_trivial _)
  have hS_val : nystromSchur k x c = !![(0 : ℝ), 0; 0, 1] := by
    rw [nystromSchur_def, show kernelMatrix k c c = K_CC from rfl, hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, hCC_val, k, x, c, polyKernel_apply, e2_inner_eq, e2_norm_sq,
        Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have herr_val :
      ‖∑ i : Fin 2, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 = 4 := by
    rw [norm_sum_diracDual_sub_nystromWeights_sq_eq hk x α c, hS_val]
    simp [α, Fin.sum_univ_two, e2_inner_eq]
    norm_num
  have hrhs_val : (∑ i : Fin 2, ‖α i‖ ^ 2) * (nystromSchur k x c).trace = 5 := by
    rw [hS_val, Matrix.trace_fin_two]
    simp [α, Fin.sum_univ_two, e2_norm_sq]
    norm_num
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, x, α, c,
    hk, hCC_not_pd, ?_, ?_⟩
  · dsimp only [k] at herr_val; linarith
  · dsimp only [k] at herr_val hrhs_val; linarith

/-- **Strictly positive-definite intermediate error witness (`Fin 3` samples, `Fin 2` controls)**:
for the strictly positive-definite kernel `k = (1 : Matrix E2 E2 ℝ)` on `X = V = E2`, injective
control points `c = ![!₂[1, 0], !₂[0, 1]]` produce strict intermediate error
`0 < 4 < 6 = (∑ ‖α i‖²) * (K_XX - Q_XX).trace`. -/
theorem exists_nystrom_strictlyPosDef_intermediate_finThree :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (α : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (c : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsScalarIdKernel H k ∧ Matrix.IsStrictlyPosDef k ∧ Function.Injective c ∧
      0 < ‖∑ i : Fin 3, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 ∧
      ‖∑ i : Fin 3, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 <
        (∑ i : Fin 3, ‖α i‖ ^ 2) *
          (kernelMatrix k x x -
            kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x).trace := by
  let k : E2 → E2 → ℝ := (1 : Matrix E2 E2 ℝ)
  have hk_spd : Matrix.IsStrictlyPosDef k := Matrix.isStrictlyPosDef_one
  let K : Matrix E2 E2 (E2 →L[ℝ] E2) := Matrix.of fun u v ↦ k u v • ContinuousLinearMap.id ℝ E2
  have hK : K.PosSemidef := posSemidef_scalarId_opKernel hk_spd.posSemidef
  let : Fact K.PosSemidef := ⟨hK⟩
  let H := OfKernel K
  have hk : IsScalarIdKernel H k :=
    (isScalarIdKernel_iff H k).mpr fun u v ↦ by rw [OfKernel.kernel_ofKernel]; rfl
  let x : Fin 3 → E2 := ![!₂[1, 0], !₂[0, 1], !₂[1, 1]]
  let c : Fin 2 → E2 := ![!₂[1, 0], !₂[0, 1]]
  let α : Fin 3 → E2 := ![!₂[1, 0], !₂[0, 1], !₂[2, 0]]
  have hne01 : (!₂[1, 0] : E2) ≠ !₂[0, 1] := fun h ↦ by
    have h0 := congrArg (fun v : E2 ↦ v 0) h; simp at h0
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne01
    · exact absurd hij.symm hne01
    · rfl
  have hCC_eq : kernelMatrix k c c = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [kernelMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [k, c]
  have hS_val :
      kernelMatrix k x x - kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x =
        Matrix.of ![![(0 : ℝ), 0, 0], ![0, 0, 0], ![0, 0, 1]] := by
    rw [hCC_eq, inv_one, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, kernelMatrix_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [k, x, c]
  have herr_val :
      ‖∑ i : Fin 3, diracDual H (x i) (α i) -
          ∑ j : Fin 2, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 = 4 := by
    rw [norm_sum_diracDual_sub_nystromWeights_sq_eq_of_isStrictlyPosDef hk hk_spd x α hc_inj,
      hS_val]
    simp [α, Fin.sum_univ_three, e2_inner_eq]
    norm_num
  have hrhs_val :
      (∑ i : Fin 3, ‖α i‖ ^ 2) *
          (kernelMatrix k x x -
            kernelMatrix k x c * (kernelMatrix k c c)⁻¹ * kernelMatrix k c x).trace = 6 := by
    rw [hS_val, Matrix.trace_fin_three]
    simp [α, Fin.sum_univ_three, e2_norm_sq]
    norm_num
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, k, x, α, c,
    hk, hk_spd, hc_inj, ?_, ?_⟩
  · linarith
  · linarith

/-- **Trace-bound saturation and necessity of `∑ i, ‖α i‖ ^ 2` (`Fin 2`)**: for
`polyKernel 1 0 1` on `X = V = E2`, choosing `x = ![!₂[1, 0], !₂[1, 0]]`, `c = ![!₂[0, 1]]`, and
unit weights `α = ![!₂[1, 0], !₂[1, 0]]` (`‖α 0‖ = ‖α 1‖ = 1`) achieves equality
`4 = (∑ i, ‖α i‖ ^ 2) * S.trace`, while `(nystromSchur k x c).trace = 2 < 4`, showing that the
`∑ i, ‖α i‖ ^ 2` prefactor cannot be omitted or replaced by `max_i ‖α i‖ ^ 2`. -/
theorem exists_nystrom_trace_bound_sharp_and_sum_sq_necessary_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (c : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsScalarIdKernel H (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) ∧
      (∀ i : Fin 2, ‖α i‖ = 1) ∧
      ‖∑ i : Fin 2, diracDual H (x i) (α i) -
          ∑ j : Fin 1, diracDual H (c j)
            (nystromWeights (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x α c j)‖ ^ 2 =
        (∑ i : Fin 2, ‖α i‖ ^ 2) *
          (nystromSchur (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x c).trace ∧
      (nystromSchur (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x c).trace <
        ‖∑ i : Fin 2, diracDual H (x i) (α i) -
          ∑ j : Fin 1, diracDual H (c j)
            (nystromWeights (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 0 1) x α c j)‖ ^ 2
        := by
  let k := polyKernel (E := E2) 1 0 1
  let : Fact polyLinearKernelE2.PosSemidef := ⟨polyLinearKernelE2_posSemidef⟩
  let H := OfKernel polyLinearKernelE2
  have hk : IsScalarIdKernel H k := isScalarIdKernel_ofKernel rfl
  let x : Fin 2 → E2 := ![!₂[1, 0], !₂[1, 0]]
  let c : Fin 1 → E2 := ![!₂[0, 1]]
  let α : Fin 2 → E2 := ![!₂[1, 0], !₂[1, 0]]
  have hXC : kernelMatrix k x c = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k, x, c, polyKernel_apply, e2_inner_eq]
  have hS_val : nystromSchur k x c = Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
    rw [nystromSchur_def, hXC, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k, x, polyKernel_apply, e2_norm_sq]
  have hα_unit : ∀ i : Fin 2, ‖α i‖ = 1 := fun i ↦ by
    have hsq : ‖α i‖ ^ 2 = 1 := by fin_cases i <;> simp [α, e2_norm_sq]
    nlinarith [norm_nonneg (α i)]
  have herr_val :
      ‖∑ i : Fin 2, diracDual H (x i) (α i) -
          ∑ j : Fin 1, diracDual H (c j) (nystromWeights k x α c j)‖ ^ 2 = 4 := by
    rw [norm_sum_diracDual_sub_nystromWeights_sq_eq hk x α c, hS_val]
    simp [α, Fin.sum_univ_two, e2_inner_eq]
    norm_num
  have htr_val : (nystromSchur k x c).trace = 2 := by
    rw [hS_val, Matrix.trace_fin_two]
    norm_num
  have hsum_val : (∑ i : Fin 2, ‖α i‖ ^ 2) = 2 := by
    simp [hα_unit]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, x, α, c,
    hk, hα_unit, ?_, ?_⟩
  · dsimp only [k] at herr_val htr_val
    rw [herr_val, hsum_val, htr_val]
    norm_num
  · dsimp only [k] at herr_val htr_val
    rw [herr_val, htr_val]
    norm_num

/-- **Necessity of positive semidefiniteness (`Fin 2`)**: the symmetric non-PSD kernel
`k_bad i j = if i = j then 1 else 2` on `Fin 2` fails `Matrix.PosSemidef`, its scalar-times-id
operator matrix fails `Matrix.PosSemidef`, and its Nyström Schur complement along `c = ![0]` has
negative trace `-3 < 0` (so the Nyström trace bound fails when PSD is dropped). -/
theorem exists_not_posSemidef_scalarId_and_negative_schur_finTwo :
    ∃ k : Fin 2 → Fin 2 → ℝ,
      ¬ Matrix.PosSemidef k ∧
      ¬ (Matrix.of fun i j : Fin 2 ↦
          k i j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).PosSemidef ∧
      ¬ (nystromSchur k ![0, 1] ![0]).PosSemidef ∧
      (nystromSchur k ![0, 1] ![0]).trace < 0 := by
  let k : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 2
  have hk_not_psd : ¬ Matrix.PosSemidef k := by
    intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg (![(1 : ℝ), -1])
    simp [k, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
  have hop_not_psd :
      ¬ (Matrix.of fun i j : Fin 2 ↦ k i j • ContinuousLinearMap.id ℝ E2).PosSemidef := by
    rwa [posSemidef_scalarId_opKernel_iff]
  have hCC : kernelMatrix k ![0] ![0] = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [k]
  have hS_val : nystromSchur k ![0, 1] ![0] = !![(0 : ℝ), 0; 0, -3] := by
    rw [nystromSchur_def, hCC, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one,
      inv_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k, Matrix.mul_apply]; norm_num
  have hS_not_psd : ¬ (nystromSchur k ![0, 1] ![0]).PosSemidef := by
    intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg (![(0 : ℝ), 1])
    rw [hS_val] at hq
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
    linarith
  have hS_tr : (nystromSchur k ![0, 1] ![0]).trace < 0 := by
    rw [hS_val, Matrix.trace_fin_two]
    norm_num
  exact ⟨k, hk_not_psd, hop_not_psd, hS_not_psd, hS_tr⟩

/-- **Cross-target linear-isometry witness (`ℝ` vs `EuclideanSpace ℝ (Fin 1)`)**:
`targetLinearIsometryEquiv` and `dualTargetLinearIsometryEquiv` identify the scalar-valued
separable RKHS `H₁` and the `EuclideanSpace ℝ (Fin 1)`-valued separable RKHS `H₂` sharing
`polyKernel 1 1 2`, intertwining evaluation and preserving finite Dirac-sum norms. -/
theorem exists_targetLinearIsometryEquiv_real_finOne_witness :
    ∃ (H₁ H₂ : Type)
      (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℝ H₁) (_ : CompleteSpace H₁)
      (_ : RKHS ℝ H₁ (EuclideanSpace ℝ (Fin 2)) ℝ)
      (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℝ H₂) (_ : CompleteSpace H₂)
      (_ : RKHS ℝ H₂ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (B : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) (U : H₁ ≃ₗᵢ[ℝ] H₂)
      (D : StrongDual ℝ H₁ ≃ₗᵢ[ℝ] StrongDual ℝ H₂),
      (∀ (f : H₁) (x : EuclideanSpace ℝ (Fin 2)), U f x = B (f x)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        D (diracDual H₁ x α) = diracDual H₂ x (B α)) ∧
      ‖diracDual H₂ !₂[1, 0] (B 2) + diracDual H₂ !₂[0, 1] (B (-1))‖ =
        ‖diracDual H₁ !₂[1, 0] 2 + diracDual H₁ !₂[0, 1] (-1)‖ := by
  let k := polyKernel (E := E2) 1 1 2
  have hk_psd : Matrix.PosSemidef k := posSemidef_polyKernel zero_le_one zero_le_one 2
  let K₁ : Matrix E2 E2 (ℝ →L[ℝ] ℝ) := Matrix.of fun u v ↦ k u v • ContinuousLinearMap.id ℝ ℝ
  let K₂ : Matrix E2 E2 (E1 →L[ℝ] E1) := Matrix.of fun u v ↦ k u v • ContinuousLinearMap.id ℝ E1
  have hK₁ : K₁.PosSemidef := posSemidef_scalarId_opKernel hk_psd
  have hK₂ : K₂.PosSemidef := posSemidef_scalarId_opKernel hk_psd
  let : Fact K₁.PosSemidef := ⟨hK₁⟩
  let : Fact K₂.PosSemidef := ⟨hK₂⟩
  let H₁ := OfKernel K₁
  let H₂ := OfKernel K₂
  have hk₁ : IsScalarIdKernel H₁ k :=
    (isScalarIdKernel_iff H₁ k).mpr fun u v ↦ by rw [OfKernel.kernel_ofKernel]; rfl
  have hk₂ : IsScalarIdKernel H₂ k :=
    (isScalarIdKernel_iff H₂ k).mpr fun u v ↦ by rw [OfKernel.kernel_ofKernel]; rfl
  let B : ℝ ≃ₗᵢ[ℝ] E1 :=
    { toFun := fun r ↦ !₂[r]
      invFun := fun v ↦ v 0
      left_inv := fun r ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      map_add' := fun r s ↦ by ext i; fin_cases i; simp
      map_smul' := fun c r ↦ by ext i; fin_cases i; simp
      norm_map' := fun r ↦ by
        have hsq : ‖(!₂[r] : E1)‖ ^ 2 = ‖r‖ ^ 2 := by
          simp [PiLp.norm_sq_eq_of_L2]
        have h := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h }
  let U := targetLinearIsometryEquiv hk₁ hk₂ B
  let D := dualTargetLinearIsometryEquiv hk₁ hk₂ B
  refine ⟨H₁, H₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, B, U, D,
    fun f x ↦ targetLinearIsometryEquiv_apply hk₁ hk₂ B f x,
    fun x α ↦ dualTargetLinearIsometryEquiv_diracDual hk₁ hk₂ B x α, ?_⟩
  have hsum := norm_sum_diracDual_targetLinearIsometryEquiv hk₁ hk₂ B
    ![!₂[1, 0], !₂[0, 1]] ![2, -1]
  simpa [Fin.sum_univ_two] using hsum

end Witnesses

end RKHS
