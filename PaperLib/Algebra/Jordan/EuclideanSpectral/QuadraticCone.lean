module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.SymmetricCone
public import PaperLib.Optimization.Conic.SymmetricCone
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Tactic.Positivity

/-!
# Symmetric Cones as Proper Cones, Interior, Square Roots, and Quadratic Representation

This module develops the interior geometry, canonical spectral functionals, unique cone square roots
and inverse square roots, quadratic-representation homogeneity, and symmetric-matrix specialization
for the symmetric cone `CommJordan.symmetricCone J` of a finite-dimensional Euclidean Jordan
algebra `J` over `ℝ` (Faraut–Korányi, *Analysis on Symmetric Cones*, Chapters III and X):

1. **`ProperCone` bridge (`CommJordan.ejaSymmetricProperCone`)**:
   Bundles `symmetricCone J` as a `ProperCone ℝ J` and proves self-duality (`innerDual`,
   `IsSelfDual`), solidity (`IsSolid`), regularity (`IsRegular`), and `(1 : J) ∈ interior K`.
2. **Interior characterizations, Jordan invertibility, determinant, and extreme eigenvalues**:
   - Equivalence of `z ∈ interior (symmetricCone J : Set J)` with strict positivity `0 < ⟪z, w⟫_ℝ`
     against nonzero `w ∈ symmetricCone J`, strict positivity against nonzero idempotents, strict
     positivity of eigenvalues in every (equivalently some) Jordan frame, and
     `z ∈ symmetricCone J ∧ IsJordanInvertible ℝ z`.
   - Interior openness along `+ t • 1` (`t > 0`) and density `closure (interior K) = K`.
   - Under `[IsCanonicalTraceInner J]`: eigenvalue positivity on `eigvals z`, Jordan determinant
     `jordanDet x = ∏ i, (eigvals x).ofLp i` (with frame independence, unit/scaling laws, and cone
     positivity/nonnegativity), and extreme eigenvalues `minEigval x`, `maxEigval x`.
3. **Unique cone square root and inverse square root**:
   Uniqueness of square roots inside `symmetricCone J`, canonical square root `jordanSqrt x`, and
   canonical inverse square root `jordanInvSqrt x` satisfying `U_{x^{-1/2}}(x) = 1` and
   `U_{x^{1/2}}(1) = x`.
4. **Quadratic representation and homogeneity of `ejaSymmetricProperCone J`**:
   Continuous linear operator `ejaQuadOpCLM v` (self-adjoint in `J →L[ℝ] J`), continuous linear
   equivalence `ejaQuadOpCLE` for Jordan-invertible elements, invariance of
   `interior K` and `K` under `quadOp ℝ v` via connectedness along `(1 - t) • 1 + t • v`, cone
   automorphisms `quadOpConeAut hv`, homogeneity `isHomogeneous_ejaSymmetricProperCone`, and
   symmetry `isSymmetricCone_ejaSymmetricProperCone`.
5. **Real symmetric matrix extensions (`CommJordan.SymmMatrix`)**:
   Canonical trace inner product instance `SymmMatrix.instIsCanonicalTraceInner`, matrix congruence
   formula `SymmMatrix.quadOp_apply : (quadOp ℝ V X).val = V.val * X.val * V.val`, and positive
   definiteness interior characterization `SymmMatrix.mem_interior_symmetricCone_iff`.

## Main declarations

- `CommJordan.ejaSymmetricProperCone`, `CommJordan.ejaSymmetricProperCone_def`,
  `CommJordan.mem_ejaSymmetricProperCone_iff`, `CommJordan.innerDual_ejaSymmetricProperCone`,
  `CommJordan.isSelfDual_ejaSymmetricProperCone`, `CommJordan.isSolid_ejaSymmetricProperCone`,
  `CommJordan.isRegular_ejaSymmetricProperCone`, `CommJordan.one_mem_interior_symmetricCone`
- `CommJordan.mem_interior_symmetricCone_iff_forall_mem_inner_pos`,
  `CommJordan.mem_interior_symmetricCone_iff_forall_isIdempotentElem`,
  `CommJordan.mem_interior_symmetricCone_iff_forall_jordanFrame`,
  `CommJordan.mem_interior_symmetricCone_iff_exists_jordanFrame`,
  `CommJordan.mem_interior_symmetricCone_iff_and_isJordanInvertible`,
  `CommJordan.add_smul_one_mem_interior_of_mem_symmetricCone`,
  `CommJordan.closure_interior_symmetricCone_eq`,
  `CommJordan.mem_interior_symmetricCone_iff_eigvals_pos`
- `CommJordan.jordanDet`, `CommJordan.jordanDet_def`,
  `CommJordan.jordanDet_eq_prod_of_jordanFrame`, `CommJordan.jordanDet_one`,
  `CommJordan.jordanDet_zero`, `CommJordan.jordanDet_smul`,
  `CommJordan.jordanDet_pos_of_mem_interior`,
  `CommJordan.jordanDet_nonneg_of_mem_symmetricCone`
- `CommJordan.minEigval`, `CommJordan.maxEigval`, `CommJordan.minEigval_zero`,
  `CommJordan.maxEigval_zero`, `CommJordan.minEigval_one`, `CommJordan.maxEigval_one`,
  `CommJordan.minEigval_le_eigvals`, `CommJordan.eigvals_le_maxEigval`,
  `CommJordan.minEigval_le_maxEigval`, `CommJordan.mem_symmetricCone_iff_minEigval_nonneg`,
  `CommJordan.mem_interior_symmetricCone_iff_minEigval_pos`,
  `CommJordan.maxAbsSpectralVal_eq_max_eigvals`,
  `CommJordan.maxAbsSpectralVal_eq_maxEigval_of_mem_symmetricCone`,
  `CommJordan.minEigval_add_smul_one`, `CommJordan.maxEigval_add_smul_one`
- `CommJordan.eq_of_mul_self_eq_of_mem_symmetricCone`, `CommJordan.jordanSqrt`,
  `CommJordan.jordanSqrt_mem_symmetricCone`, `CommJordan.jordanSqrt_mul_self`,
  `CommJordan.eq_jordanSqrt_of_mem_symmetricCone`, `CommJordan.jordanSqrt_eq_sum_of_jordanFrame`,
  `CommJordan.jordanSqrt_one`, `CommJordan.jordanSqrt_zero`, `CommJordan.jordanSqrt_smul_nonneg`,
  `CommJordan.jordanSqrt_mem_interior_iff`,
  `CommJordan.isJordanInvertible_jordanSqrt_of_mem_interior`,
  `CommJordan.jordanInvSqrt`, `CommJordan.jordanInvSqrt_mem_interior`,
  `CommJordan.jordanInvSqrt_eq_sum_of_jordanFrame`, `CommJordan.jordanInvSqrt_one`,
  `CommJordan.jordanInvSqrt_zero`, `CommJordan.jordanInvSqrt_mul_jordanSqrt`,
  `CommJordan.quadOp_jordanInvSqrt_self`, `CommJordan.quadOp_jordanSqrt_one`
- `CommJordan.ejaQuadOpCLM`, `CommJordan.isSelfAdjoint_ejaQuadOpCLM`,
  `CommJordan.adjoint_ejaQuadOpCLM`, `CommJordan.ejaQuadOpCLE`,
  `CommJordan.quadOp_mem_interior_symmetricCone_of_mem_interior`,
  `CommJordan.quadOp_mem_symmetricCone_of_mem`,
  `CommJordan.quadOp_mem_symmetricCone_iff_of_mem_interior`,
  `CommJordan.quadOp_mem_interior_symmetricCone_iff_of_mem_interior`,
  `CommJordan.quadOp_image_symmetricCone_eq`, `CommJordan.quadOpConeAut`,
  `CommJordan.quadOpConeAut_apply`, `CommJordan.quadOpConeAut_symm_apply`,
  `CommJordan.isHomogeneous_ejaSymmetricProperCone`,
  `CommJordan.isSymmetricCone_ejaSymmetricProperCone`
- `CommJordan.SymmMatrix.instNontrivial`, `CommJordan.SymmMatrix.instIsCanonicalTraceInner`,
  `CommJordan.SymmMatrix.quadOp_apply`, `CommJordan.SymmMatrix.mem_interior_symmetricCone_iff`
-/

public section

open Filter
open scoped InnerProductSpace BigOperators Matrix Topology

namespace CommJordan

/-! ### 1. `ProperCone` bridge for `symmetricCone J` -/

section ProperConeBridge

variable (J : Type*) [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- The symmetric cone `symmetricCone J` of a finite-dimensional Euclidean Jordan algebra `J`,
bundled as a closed pointed convex cone `ProperCone ℝ J`. -/
noncomputable def ejaSymmetricProperCone : ProperCone ℝ J where
  toSubmodule := (symmetricCone J : Submodule (Nonneg ℝ) J)
  isClosed' := isClosed_symmetricCone

/-- Carrier unfolding of `CommJordan.ejaSymmetricProperCone`. -/
theorem ejaSymmetricProperCone_def :
    (ejaSymmetricProperCone J : Set J) = (symmetricCone J : Set J) := (rfl)

variable {J} in
/-- Membership in `ejaSymmetricProperCone J` coincides with membership in `symmetricCone J`. -/
@[simp, grind =]
theorem mem_ejaSymmetricProperCone_iff {x : J} :
    x ∈ ejaSymmetricProperCone J ↔ x ∈ symmetricCone J := by
  rw [← SetLike.mem_coe, ejaSymmetricProperCone_def, SetLike.mem_coe]

/-- Self-duality of `ejaSymmetricProperCone J` with respect to the Euclidean Jordan inner product.
-/
@[simp]
theorem innerDual_ejaSymmetricProperCone :
    ProperCone.innerDual (ejaSymmetricProperCone J : Set J) = ejaSymmetricProperCone J := by
  ext x
  rw [ProperCone.mem_innerDual, mem_ejaSymmetricProperCone_iff,
    mem_symmetricCone_iff_forall_mem_inner_nonneg]
  exact forall_congr' fun w ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]

/-- `ejaSymmetricProperCone J` satisfies `ProperCone.IsSelfDual`. -/
theorem isSelfDual_ejaSymmetricProperCone : (ejaSymmetricProperCone J).IsSelfDual :=
  ProperCone.isSelfDual_iff.mpr (innerDual_ejaSymmetricProperCone J)

/-- `ejaSymmetricProperCone J` is solid (has nonempty interior). -/
theorem isSolid_ejaSymmetricProperCone : (ejaSymmetricProperCone J).IsSolid :=
  (isSelfDual_ejaSymmetricProperCone J).isSolid

/-- `ejaSymmetricProperCone J` is regular (both salient and solid). -/
theorem isRegular_ejaSymmetricProperCone : (ejaSymmetricProperCone J).IsRegular :=
  (isSelfDual_ejaSymmetricProperCone J).isRegular

variable {J} in
/-- The identity element `1 : J` lies in the interior of `symmetricCone J`. -/
theorem one_mem_interior_symmetricCone : (1 : J) ∈ interior (symmetricCone J : Set J) := by
  change (1 : J) ∈ interior (ejaSymmetricProperCone J : Set J)
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, innerDual_ejaSymmetricProperCone]
  intro w hw hw0
  rw [mem_ejaSymmetricProperCone_iff, mem_symmetricCone_iff] at hw
  obtain ⟨u, rfl⟩ := hw
  have hu0 : u ≠ 0 := fun h ↦ hw0 (by rw [h, zero_mul])
  calc
    0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    _ = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
    _ = ⟪1, u * u⟫_ℝ := by
        simpa only [one_mul] using EuclideanJordanAlgebra.inner_mul_left (1 : J) u u

end ProperConeBridge

/-! ### 2. Interior characterizations, Jordan invertibility, determinant, and eigenvalues -/

section InteriorCharacterizations

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

omit [FiniteDimensional ℝ J] in
private lemma jordanFrame_sum_mul_sum {r : ℕ} (F : JordanFrame J r) (α β : Fin r → ℝ) :
    (∑ i, α i • F.idem i) * (∑ j, β j • F.idem j) = ∑ i, (α i * β i) • F.idem i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
  · intro j _ hji
    rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [FiniteDimensional ℝ J] in
private lemma jordanFrame_sum_mul_idem {r : ℕ} (F : JordanFrame J r) (α : Fin r → ℝ)
    (i : Fin r) : (∑ j, α j • F.idem j) * F.idem i = α i • F.idem i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, (F.idem_isIdempotent i).eq]
  · intro j _ hji
    rw [smul_mul_assoc, F.orthogonal hji, smul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [FiniteDimensional ℝ J] in
private lemma jordanFrame_quadOp_idem {r : ℕ} (F : JordanFrame J r) (α : Fin r → ℝ) (i : Fin r) :
    quadOp ℝ (∑ j, α j • F.idem j) (F.idem i) = (α i ^ 2) • F.idem i := by
  set z := ∑ j, α j • F.idem j
  have h1 : z * F.idem i = α i • F.idem i := jordanFrame_sum_mul_idem F α i
  have h2 : z * (z * F.idem i) = (α i * α i) • F.idem i := by
    rw [h1, mul_smul_comm, h1, smul_smul]
  have hzz : z * z = ∑ j, (α j * α j) • F.idem j := jordanFrame_sum_mul_sum F α α
  have h3 : z * z * F.idem i = (α i * α i) • F.idem i := by
    rw [hzz, jordanFrame_sum_mul_idem]
  rw [quadOp_apply, h2, h3, two_smul, ← add_smul, ← sub_smul]
  congr 1
  ring

omit [FiniteDimensional ℝ J] in
private lemma jordanFrame_isJordanInverse_inv {r : ℕ} (F : JordanFrame J r) (α : Fin r → ℝ)
    (hα : ∀ i, 0 < α i) :
    IsJordanInverse ℝ (∑ i, α i • F.idem i) (∑ i, (α i)⁻¹ • F.idem i) := by
  set z := ∑ i, α i • F.idem i
  set y := ∑ i, (α i)⁻¹ • F.idem i
  have hzy : z * y = 1 := by
    rw [jordanFrame_sum_mul_sum]
    have hsum : (∑ i, (α i * (α i)⁻¹) • F.idem i) = ∑ i, F.idem i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_inv_cancel₀ (hα i).ne', one_smul]
    rw [hsum, F.sum_eq_one]
  have hzzy : z * z * y = z := by
    rw [jordanFrame_sum_mul_sum, jordanFrame_sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, mul_inv_cancel₀ (hα i).ne', mul_one]
  have hyy : y * y = ∑ i, ((α i)⁻¹ * (α i)⁻¹) • F.idem i := jordanFrame_sum_mul_sum F _ _
  have hzyy : z * (y * y) = y := by
    rw [hyy, jordanFrame_sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ (hα i).ne', one_mul]
  have hzzyy : z * z * (y * y) = 1 := by
    rw [jordanFrame_sum_mul_sum, hyy, jordanFrame_sum_mul_sum]
    have hsum : (∑ i, (α i * α i * ((α i)⁻¹ * (α i)⁻¹)) • F.idem i) = ∑ i, F.idem i :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi := (hα i).ne'
        rw [show α i * α i * ((α i)⁻¹ * (α i)⁻¹) = (α i * (α i)⁻¹) * (α i * (α i)⁻¹) by ring,
          mul_inv_cancel₀ hi, one_mul, one_smul]
    rw [hsum, F.sum_eq_one]
  rw [isJordanInverse_iff]
  refine ⟨?_, ?_⟩
  · rw [quadOp_apply, hzy, mul_one, hzzy, two_smul, add_sub_cancel_right]
  · rw [quadOp_apply, hzyy, hzy, hzzyy, two_smul, add_sub_cancel_right]

/-- An element `z : J` lies in the interior of `symmetricCone J` if and only if `0 < ⟪z, w⟫_ℝ`
for every nonzero `w ∈ symmetricCone J`. -/
theorem mem_interior_symmetricCone_iff_forall_mem_inner_pos {z : J} :
    z ∈ interior (symmetricCone J : Set J) ↔ ∀ w ∈ symmetricCone J, w ≠ 0 → 0 < ⟪z, w⟫_ℝ := by
  change z ∈ interior (ejaSymmetricProperCone J : Set J) ↔ _
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, innerDual_ejaSymmetricProperCone]
  simp only [mem_ejaSymmetricProperCone_iff]

/-- An element `z : J` lies in the interior of `symmetricCone J` if and only if `0 < ⟪z, c⟫_ℝ`
for every nonzero idempotent `c : J`. -/
theorem mem_interior_symmetricCone_iff_forall_isIdempotentElem {z : J} :
    z ∈ interior (symmetricCone J : Set J) ↔
      ∀ c : J, IsIdempotentElem c → c ≠ 0 → 0 < ⟪z, c⟫_ℝ := by
  rw [mem_interior_symmetricCone_iff_forall_mem_inner_pos]
  constructor
  · intro h c hc hc0
    exact h c (isIdempotentElem_mem_symmetricCone hc) hc0
  · intro h w hw hw0
    obtain ⟨r, F, α, hα, rfl⟩ := mem_symmetricCone_iff_exists_jordanFrame.mp hw
    have hex : ∃ i₀ : Fin r, α i₀ ≠ 0 := by
      by_contra! hall
      exact hw0 (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul])
    obtain ⟨i₀, hi₀⟩ := hex
    rw [inner_sum]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [real_inner_smul_right]
      exact mul_nonneg (hα i) (h _ (F.idem_isIdempotent i) (F.idem_ne_zero i)).le
    · rw [real_inner_smul_right]
      exact mul_pos (lt_of_le_of_ne (hα i₀) hi₀.symm)
        (h _ (F.idem_isIdempotent i₀) (F.idem_ne_zero i₀))

omit [FiniteDimensional ℝ J] in
private lemma inner_pos_of_pos_jordanFrame {z c : J} {r : ℕ} (F : JordanFrame J r)
    (α : Fin r → ℝ) (hα : ∀ i, 0 < α i) (hz : z = ∑ i, α i • F.idem i)
    (hc : IsIdempotentElem c) (hc0 : c ≠ 0) : 0 < ⟪z, c⟫_ℝ := by
  have hsum_pos : 0 < ∑ i, ⟪F.idem i, c⟫_ℝ := by
    rw [← sum_inner, F.sum_eq_one, ← norm_sq_of_isIdempotentElem hc]
    exact sq_pos_of_pos (norm_pos_iff.mpr hc0)
  have hex : ∃ i₀ : Fin r, 0 < ⟪F.idem i₀, c⟫_ℝ := by
    by_contra! hall
    exact absurd (Finset.sum_nonpos fun i _ ↦ hall i) hsum_pos.not_ge
  obtain ⟨i₀, hi₀⟩ := hex
  rw [hz, sum_inner]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [real_inner_smul_left]
    exact mul_nonneg (hα i).le (inner_nonneg_of_isIdempotentElem (F.idem_isIdempotent i) hc)
  · rw [real_inner_smul_left]
    exact mul_pos (hα i₀) hi₀

/-- An element `z : J` lies in the interior of `symmetricCone J` if and only if in every spectral
Jordan-frame decomposition `z = ∑ i, α i • F.idem i`, all eigenvalues `α i` are strictly positive.
-/
theorem mem_interior_symmetricCone_iff_forall_jordanFrame {z : J} :
    z ∈ interior (symmetricCone J : Set J) ↔
      ∀ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
        z = ∑ i, α i • F.idem i → ∀ i, 0 < α i := by
  constructor
  · intro hz r F α hz_eq i
    have hinner : 0 < ⟪z, F.idem i⟫_ℝ :=
      mem_interior_symmetricCone_iff_forall_isIdempotentElem.mp hz _
        (F.idem_isIdempotent i) (F.idem_ne_zero i)
    have hexp : ⟪z, F.idem i⟫_ℝ = α i * ‖F.idem i‖ ^ 2 := by
      rw [hz_eq, sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      · intro j _ hji
        rw [real_inner_smul_left, F.inner_idem_eq_zero_of_ne hji, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hexp] at hinner
    exact pos_of_mul_pos_left hinner (sq_nonneg ‖F.idem i‖)
  · intro h
    rw [mem_interior_symmetricCone_iff_forall_isIdempotentElem]
    obtain ⟨r, F, α, hz⟩ := exists_jordanFrame_spectral_decomp z
    intro c hc hc0
    exact inner_pos_of_pos_jordanFrame F α (h r F α hz.symm) hz.symm hc hc0

/-- An element `z : J` lies in the interior of `symmetricCone J` if and only if `z` admits a
spectral Jordan-frame decomposition with strictly positive eigenvalues. -/
theorem mem_interior_symmetricCone_iff_exists_jordanFrame {z : J} :
    z ∈ interior (symmetricCone J : Set J) ↔
      ∃ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
        (∀ i, 0 < α i) ∧ z = ∑ i, α i • F.idem i := by
  constructor
  · intro hz
    obtain ⟨r, F, α, h⟩ := exists_jordanFrame_spectral_decomp z
    exact ⟨r, F, α, mem_interior_symmetricCone_iff_forall_jordanFrame.mp hz r F α h.symm, h.symm⟩
  · rintro ⟨r, F, α, hα, hz⟩
    rw [mem_interior_symmetricCone_iff_forall_isIdempotentElem]
    intro c hc hc0
    exact inner_pos_of_pos_jordanFrame F α hα hz hc hc0

/-- An element `z : J` lies in the interior of `symmetricCone J` if and only if
`z ∈ symmetricCone J` and `z` is Jordan-invertible. -/
theorem mem_interior_symmetricCone_iff_and_isJordanInvertible {z : J} :
    z ∈ interior (symmetricCone J : Set J) ↔ z ∈ symmetricCone J ∧ IsJordanInvertible ℝ z := by
  constructor
  · intro hz
    refine ⟨interior_subset hz, ?_⟩
    obtain ⟨r, F, α, hα, rfl⟩ := mem_interior_symmetricCone_iff_exists_jordanFrame.mp hz
    exact (isJordanInvertible_iff ℝ _).mpr ⟨_, jordanFrame_isJordanInverse_inv F α hα⟩
  · rintro ⟨hz, hinv⟩
    obtain ⟨r, F, α, hα, rfl⟩ := mem_symmetricCone_iff_exists_jordanFrame.mp hz
    refine mem_interior_symmetricCone_iff_exists_jordanFrame.mpr ⟨r, F, α, fun i ↦ ?_, rfl⟩
    refine lt_of_le_of_ne (hα i) ?_
    intro h0
    have hq0 : quadOp ℝ (∑ j, α j • F.idem j) (F.idem i) = 0 := by
      rw [jordanFrame_quadOp_idem, ← h0, sq, mul_zero, zero_smul]
    have hfix : (quadOp ℝ hinv.inv * quadOp ℝ (∑ j, α j • F.idem j)) (F.idem i) = F.idem i := by
      rw [hinv.quadOp_inv_mul_quadOp, one_apply_eq_self]
    rw [mul_apply_eq_comp, hq0, map_zero] at hfix
    exact F.idem_ne_zero i hfix.symm

/-- Adding any positive multiple `t • 1` (`0 < t`) to an element of `symmetricCone J` lands in the
interior of `symmetricCone J`. -/
theorem add_smul_one_mem_interior_of_mem_symmetricCone {z : J} {t : ℝ}
    (hz : z ∈ symmetricCone J) (ht : 0 < t) :
    z + t • (1 : J) ∈ interior (symmetricCone J : Set J) := by
  rw [mem_interior_symmetricCone_iff_forall_isIdempotentElem]
  intro c hc hc0
  have hzc : 0 ≤ ⟪z, c⟫_ℝ := mem_symmetricCone_iff_forall_isIdempotentElem.mp hz c hc
  have h1c : 0 < ⟪(1 : J), c⟫_ℝ := by
    rw [← norm_sq_of_isIdempotentElem hc]
    exact sq_pos_of_pos (norm_pos_iff.mpr hc0)
  rw [inner_add_left, real_inner_smul_left]
  linarith [mul_pos ht h1c]

/-- The symmetric cone `symmetricCone J` is the closure of its interior. -/
theorem closure_interior_symmetricCone_eq :
    closure (interior (symmetricCone J : Set J)) = (symmetricCone J : Set J) := by
  refine subset_antisymm (closure_minimal interior_subset isClosed_symmetricCone) ?_
  intro z hz
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ ↦ z + ((n : ℝ) + 1)⁻¹ • (1 : J)) ?_
    (Filter.Eventually.of_forall fun n ↦ ?_)
  · have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := z)).add (htend.smul (tendsto_const_nhds (x := (1 : J))))
  · exact add_smul_one_mem_interior_of_mem_symmetricCone hz (by positivity)

/-- The Jordan inverse of an element in `interior (symmetricCone J : Set J)` also lies in
`interior (symmetricCone J : Set J)`. -/
theorem inv_mem_interior_symmetricCone {z : J} (hz : z ∈ interior (symmetricCone J : Set J))
    (hinv : IsJordanInvertible ℝ z) : hinv.inv ∈ interior (symmetricCone J : Set J) := by
  obtain ⟨r, F, α, hα, hz_eq⟩ := mem_interior_symmetricCone_iff_exists_jordanFrame.mp hz
  have hy_inv : IsJordanInverse ℝ z (∑ i, (α i)⁻¹ • F.idem i) := by
    rw [hz_eq]; exact jordanFrame_isJordanInverse_inv F α hα
  rw [hinv.inv_eq_of_isJordanInverse hy_inv]
  exact mem_interior_symmetricCone_iff_exists_jordanFrame.mpr
    ⟨r, F, fun i ↦ (α i)⁻¹, fun i ↦ inv_pos.mpr (hα i), rfl⟩

end InteriorCharacterizations

section CanonicalTraceSpectral

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

/-- Under `IsCanonicalTraceInner J`, `z ∈ interior (symmetricCone J : Set J)` holds if and only
if every ordered eigenvalue of `z` is strictly positive. -/
theorem mem_interior_symmetricCone_iff_eigvals_pos {z : J} :
    z ∈ interior (symmetricCone J : Set J) ↔ ∀ i, 0 < (eigvals z).ofLp i := by
  let F := (frames_nonempty z).choose
  have hF : F ∈ frames z := (frames_nonempty z).choose_spec
  have hz : z = ∑ i, (eigvals z).ofLp i • F.idem i := by
    rw [eigvals_eq_diag_of_mem_frames hF, ← Diag_def]
    exact hF.1
  exact ⟨fun h ↦ mem_interior_symmetricCone_iff_forall_jordanFrame.mp h (jordanRank J) F
      (fun i ↦ (eigvals z).ofLp i) hz,
    fun h ↦ mem_interior_symmetricCone_iff_exists_jordanFrame.mpr
      ⟨jordanRank J, F, fun i ↦ (eigvals z).ofLp i, h, hz⟩⟩

/-- The **Jordan determinant** of `x : J`, defined as the product of its ordered eigenvalues. -/
noncomputable def jordanDet (x : J) : ℝ :=
  ∏ i, (eigvals x).ofLp i

/-- Definitional unfolding of `CommJordan.jordanDet`. -/
theorem jordanDet_def (x : J) : jordanDet x = ∏ i, (eigvals x).ofLp i := (rfl)

/-- In any spectral Jordan-frame decomposition `x = ∑ i, α i • F.idem i`, `jordanDet x` equals
`∏ i, α i`. -/
theorem jordanDet_eq_prod_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r) (α : Fin r → ℝ)
    (hx : x = ∑ i, α i • F.idem i) :
    jordanDet x = ∏ i, α i := by
  obtain rfl : r = jordanRank J := jordanFrame_card_eq_rank F
  have hxD : x = Diag (WithLp.toLp 2 α) F := by rw [Diag_def]; exact hx
  rw [jordanDet_def, hxD, eigvals_Diag]
  simp only [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
  exact Equiv.prod_comp (Tuple.sortDesc α) α

/-- `jordanDet 1 = 1`. -/
@[simp]
theorem jordanDet_one : jordanDet (1 : J) = 1 := by
  simp [jordanDet_def]

/-- Under `[Nontrivial J]`, `jordanDet 0 = 0`. -/
@[simp]
theorem jordanDet_zero [Nontrivial J] : jordanDet (0 : J) = 0 := by
  rw [jordanDet_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, jordanRank_pos (J := J)⟩ : Fin (jordanRank J)))
    (by simp [eigvals_zero])

/-- Scaling law `jordanDet (c • x) = c ^ jordanRank J * jordanDet x` for every real scalar `c`.
-/
theorem jordanDet_smul (c : ℝ) (x : J) :
    jordanDet (c • x) = c ^ jordanRank J * jordanDet x := by
  obtain ⟨F, α, hx⟩ := exists_jordanFrame_spectral_decomp_rank x
  have hcx : c • x = ∑ i, (c * α i) • F.idem i := by
    rw [hx, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (α i) (F.idem i)).symm
  rw [jordanDet_eq_prod_of_jordanFrame F (fun i ↦ c * α i) hcx,
    jordanDet_eq_prod_of_jordanFrame F α hx, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin]

/-- Elements of `interior (symmetricCone J : Set J)` have strictly positive Jordan determinant. -/
theorem jordanDet_pos_of_mem_interior {x : J}
    (hx : x ∈ interior (symmetricCone J : Set J)) : 0 < jordanDet x := by
  rw [jordanDet_def]
  exact Finset.prod_pos fun i _ ↦ mem_interior_symmetricCone_iff_eigvals_pos.mp hx i

/-- Elements of `symmetricCone J` have nonnegative Jordan determinant. -/
theorem jordanDet_nonneg_of_mem_symmetricCone {x : J}
    (hx : x ∈ symmetricCone J) : 0 ≤ jordanDet x := by
  rw [jordanDet_def]
  exact Finset.prod_nonneg fun i _ ↦ mem_symmetricCone_iff_eigvals_nonneg.mp hx i

/-- The smallest eigenvalue of `x : J` (or `0` when `jordanRank J = 0`). -/
noncomputable def minEigval (x : J) : ℝ :=
  if h : 0 < jordanRank J then (eigvals x).ofLp ⟨jordanRank J - 1, Nat.sub_lt h zero_lt_one⟩
  else 0

/-- The largest eigenvalue of `x : J` (or `0` when `jordanRank J = 0`). -/
noncomputable def maxEigval (x : J) : ℝ :=
  if h : 0 < jordanRank J then (eigvals x).ofLp ⟨0, h⟩ else 0

/-- Definitional unfolding of `CommJordan.minEigval`. -/
theorem minEigval_def (x : J) :
    minEigval x =
      if h : 0 < jordanRank J then (eigvals x).ofLp ⟨jordanRank J - 1, Nat.sub_lt h zero_lt_one⟩
      else 0 := (rfl)

/-- Definitional unfolding of `CommJordan.maxEigval`. -/
theorem maxEigval_def (x : J) :
    maxEigval x = if h : 0 < jordanRank J then (eigvals x).ofLp ⟨0, h⟩ else 0 := (rfl)

/-- `minEigval 0 = 0`. -/
@[simp]
theorem minEigval_zero : minEigval (0 : J) = 0 := by
  by_cases h : 0 < jordanRank J
  · rw [minEigval_def, dite_eq_left h, eigvals_zero]; rfl
  · rw [minEigval_def, dite_eq_right h]

/-- `maxEigval 0 = 0`. -/
@[simp]
theorem maxEigval_zero : maxEigval (0 : J) = 0 := by
  by_cases h : 0 < jordanRank J
  · rw [maxEigval_def, dite_eq_left h, eigvals_zero]; rfl
  · rw [maxEigval_def, dite_eq_right h]

/-- Under `[Nontrivial J]`, `minEigval 1 = 1`. -/
@[simp]
theorem minEigval_one [Nontrivial J] : minEigval (1 : J) = 1 := by
  rw [minEigval_def, dite_eq_left (jordanRank_pos (J := J)), eigvals_one]

/-- Under `[Nontrivial J]`, `maxEigval 1 = 1`. -/
@[simp]
theorem maxEigval_one [Nontrivial J] : maxEigval (1 : J) = 1 := by
  rw [maxEigval_def, dite_eq_left (jordanRank_pos (J := J)), eigvals_one]

/-- `minEigval x` bounds every ordered eigenvalue of `x` from below. -/
theorem minEigval_le_eigvals (x : J) (i : Fin (jordanRank J)) :
    minEigval x ≤ (eigvals x).ofLp i := by
  have h : 0 < jordanRank J := i.pos
  rw [minEigval_def, dite_eq_left h]
  exact eigvals_antitone x (Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt))

/-- `maxEigval x` bounds every ordered eigenvalue of `x` from above. -/
theorem eigvals_le_maxEigval (x : J) (i : Fin (jordanRank J)) :
    (eigvals x).ofLp i ≤ maxEigval x := by
  have h : 0 < jordanRank J := i.pos
  have : NeZero (jordanRank J) := ⟨h.ne'⟩
  rw [maxEigval_def, dite_eq_left h]
  exact eigvals_antitone x (Fin.zero_le i)

/-- `minEigval x ≤ maxEigval x` for all `x : J`. -/
theorem minEigval_le_maxEigval (x : J) : minEigval x ≤ maxEigval x := by
  by_cases h : 0 < jordanRank J
  · exact (minEigval_le_eigvals x ⟨0, h⟩).trans (eigvals_le_maxEigval x ⟨0, h⟩)
  · rw [minEigval_def, maxEigval_def, dite_eq_right h, dite_eq_right h]

/-- `x ∈ symmetricCone J` if and only if `0 ≤ minEigval x`. -/
theorem mem_symmetricCone_iff_minEigval_nonneg {x : J} :
    x ∈ symmetricCone J ↔ 0 ≤ minEigval x := by
  rw [mem_symmetricCone_iff_eigvals_nonneg]
  constructor
  · intro h
    by_cases hr : 0 < jordanRank J
    · rw [minEigval_def, dite_eq_left hr]
      exact h ⟨jordanRank J - 1, Nat.sub_lt hr zero_lt_one⟩
    · rw [minEigval_def, dite_eq_right hr]
  · intro h i
    exact h.trans (minEigval_le_eigvals x i)

/-- When `[Nontrivial J]`, `x ∈ interior (symmetricCone J : Set J)` if and only if
`0 < minEigval x`. -/
theorem mem_interior_symmetricCone_iff_minEigval_pos [Nontrivial J] {x : J} :
    x ∈ interior (symmetricCone J : Set J) ↔ 0 < minEigval x := by
  rw [mem_interior_symmetricCone_iff_eigvals_pos]
  have hr : 0 < jordanRank J := jordanRank_pos (J := J)
  constructor
  · intro h
    rw [minEigval_def, dite_eq_left hr]
    exact h ⟨jordanRank J - 1, Nat.sub_lt hr zero_lt_one⟩
  · intro h i
    exact lt_of_lt_of_le h (minEigval_le_eigvals x i)

private lemma fold_max_le_iff {ι : Type*} (s : Finset ι) (b B : ℝ) (u : ι → ℝ) :
    Finset.fold max b u s ≤ B ↔ b ≤ B ∧ ∀ i ∈ s, u i ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

private lemma le_fold_max_of_mem {ι : Type*} {s : Finset ι} (b : ℝ) {u : ι → ℝ} {i : ι}
    (hi : i ∈ s) : u i ≤ Finset.fold max b u s :=
  ((fold_max_le_iff s b (Finset.fold max b u s) u).mp le_rfl).2 i hi

/-- The spectral radius `maxAbsSpectralVal x` equals `max (maxEigval x) (-minEigval x)`. -/
theorem maxAbsSpectralVal_eq_max_eigvals (x : J) :
    maxAbsSpectralVal x = max (maxEigval x) (-minEigval x) := by
  rw [maxAbsSpectralVal_eq_fold_eigvals]
  by_cases hr : 0 < jordanRank J
  · have hnonneg : 0 ≤ max (maxEigval x) (-minEigval x) := by
      have hle := minEigval_le_maxEigval x
      linarith [le_max_left (maxEigval x) (-minEigval x), le_max_right (maxEigval x) (-minEigval x)]
    refine le_antisymm ?_ ?_
    · rw [fold_max_le_iff]
      refine ⟨hnonneg, fun i _ ↦ ?_⟩
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hm : minEigval x ≤ (eigvals x).ofLp i := minEigval_le_eigvals x i
        linarith [le_max_right (maxEigval x) (-minEigval x)]
      · exact (eigvals_le_maxEigval x i).trans (le_max_left _ _)
    · have h0 :
          maxEigval x ≤ Finset.fold max 0 (fun i ↦ |(eigvals x).ofLp i|) Finset.univ := by
        rw [maxEigval_def, dite_eq_left hr]
        exact (le_abs_self _).trans
          (le_fold_max_of_mem (u := fun i ↦ |(eigvals x).ofLp i|) 0
            (Finset.mem_univ (⟨0, hr⟩ : Fin (jordanRank J))))
      have h1 :
          -minEigval x ≤ Finset.fold max 0 (fun i ↦ |(eigvals x).ofLp i|) Finset.univ := by
        rw [minEigval_def, dite_eq_left hr]
        exact (neg_le_abs _).trans
          (le_fold_max_of_mem (u := fun i ↦ |(eigvals x).ofLp i|) 0
            (Finset.mem_univ
              (⟨jordanRank J - 1, Nat.sub_lt hr zero_lt_one⟩ : Fin (jordanRank J))))
      exact max_le h0 h1
  · have hemp : (Finset.univ : Finset (Fin (jordanRank J))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i _
      exact hr i.pos
    rw [hemp, Finset.fold_empty, minEigval_def, maxEigval_def, dite_eq_right hr, dite_eq_right hr,
      neg_zero, max_self]

/-- For `x ∈ symmetricCone J`, `maxAbsSpectralVal x = maxEigval x`. -/
theorem maxAbsSpectralVal_eq_maxEigval_of_mem_symmetricCone {x : J} (hx : x ∈ symmetricCone J) :
    maxAbsSpectralVal x = maxEigval x := by
  rw [maxAbsSpectralVal_eq_max_eigvals]
  have hm : 0 ≤ minEigval x := mem_symmetricCone_iff_minEigval_nonneg.mp hx
  have hle : -minEigval x ≤ maxEigval x :=
    (neg_nonpos.mpr hm).trans (hm.trans (minEigval_le_maxEigval x))
  exact max_eq_left hle

/-- Under `[Nontrivial J]`, shifting `x` by `a • 1` shifts `minEigval x` by `a`. -/
theorem minEigval_add_smul_one [Nontrivial J] (x : J) (a : ℝ) :
    minEigval (x + a • (1 : J)) = minEigval x + a := by
  have hr : 0 < jordanRank J := jordanRank_pos (J := J)
  rw [minEigval_def, minEigval_def, dite_eq_left hr, dite_eq_left hr, eigvals_add_smul_one]
  rfl

/-- Under `[Nontrivial J]`, shifting `x` by `a • 1` shifts `maxEigval x` by `a`. -/
theorem maxEigval_add_smul_one [Nontrivial J] (x : J) (a : ℝ) :
    maxEigval (x + a • (1 : J)) = maxEigval x + a := by
  have hr : 0 < jordanRank J := jordanRank_pos (J := J)
  rw [maxEigval_def, maxEigval_def, dite_eq_left hr, dite_eq_left hr, eigvals_add_smul_one]
  rfl

end CanonicalTraceSpectral

/-! ### 3. Unique cone square root and inverse square root -/

section SquareRootAndInvSqrt

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Uniqueness of square roots in `symmetricCone J`: if `u₁, u₂ ∈ symmetricCone J` satisfy
`u₁ * u₁ = u₂ * u₂`, then `u₁ = u₂`. -/
theorem eq_of_mul_self_eq_of_mem_symmetricCone {u₁ u₂ : J} (hu₁ : u₁ ∈ symmetricCone J)
    (hu₂ : u₂ ∈ symmetricCone J) (heq : u₁ * u₁ = u₂ * u₂) : u₁ = u₂ := by
  classical
  obtain ⟨r₁, F₁, α₁, hα₁, rfl⟩ := mem_symmetricCone_iff_exists_jordanFrame.mp hu₁
  obtain ⟨r₂, F₂, α₂, hα₂, rfl⟩ := mem_symmetricCone_iff_exists_jordanFrame.mp hu₂
  have hsq₁ : (∑ i, α₁ i • F₁.idem i) * (∑ i, α₁ i • F₁.idem i) =
      ∑ i, (α₁ i ^ 2) • F₁.idem i := by
    simpa only [sq] using jordanFrame_sum_mul_sum F₁ α₁ α₁
  have hsq₂ : (∑ j, α₂ j • F₂.idem j) * (∑ j, α₂ j • F₂.idem j) =
      ∑ j, (α₂ j ^ 2) • F₂.idem j := by
    simpa only [sq] using jordanFrame_sum_mul_sum F₂ α₂ α₂
  have hsq_eq : ∑ i, (α₁ i ^ 2) • F₁.idem i = ∑ j, (α₂ j ^ 2) • F₂.idem j := by
    rw [← hsq₁, ← hsq₂, heq]
  have hidem_eq : ∀ t : ℝ, 0 ≤ t →
      ∑ i ∈ Finset.univ.filter (fun i ↦ α₁ i = t), F₁.idem i =
        ∑ j ∈ Finset.univ.filter (fun j ↦ α₂ j = t), F₂.idem j := fun t ht ↦ by
    have hf₁ : Finset.univ.filter (fun i ↦ α₁ i = t) =
        Finset.univ.filter (fun i ↦ α₁ i ^ 2 = t ^ 2) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (sq_eq_sq₀ (hα₁ i) ht).symm
    have hf₂ : Finset.univ.filter (fun j ↦ α₂ j = t) =
        Finset.univ.filter (fun j ↦ α₂ j ^ 2 = t ^ 2) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (sq_eq_sq₀ (hα₂ j) ht).symm
    rw [hf₁, hf₂]
    exact spectral_idempotent_sum_eq F₁.idem_isIdempotent F₁.orthogonal F₁.sum_eq_one rfl
      F₂.idem_isIdempotent F₂.orthogonal F₂.sum_eq_one hsq_eq.symm (t ^ 2)
  let S : Finset ℝ := Finset.univ.image α₁ ∪ Finset.univ.image α₂
  have hS_nn : ∀ t ∈ S, 0 ≤ t := fun t ht ↦ by
    rcases Finset.mem_union.mp ht with ht1 | ht2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht1; exact hα₁ i
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht2; exact hα₂ j
  have hfib₁ : ∑ i : Fin r₁, α₁ i • F₁.idem i =
      ∑ t ∈ S, t • ∑ i ∈ Finset.univ.filter (fun i ↦ α₁ i = t), F₁.idem i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := α₁)
      (fun i _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem α₁ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have hfib₂ : ∑ j : Fin r₂, α₂ j • F₂.idem j =
      ∑ t ∈ S, t • ∑ j ∈ Finset.univ.filter (fun j ↦ α₂ j = t), F₂.idem j := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := α₂)
      (fun j _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem α₂ (Finset.mem_univ j)))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hfib₁, hfib₂]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [hidem_eq t (hS_nn t ht)]

/-- Existence and uniqueness of the square root inside `symmetricCone J` for any element
`x ∈ symmetricCone J`. -/
theorem existsUnique_mul_self_of_mem_symmetricCone {x : J} (hx : x ∈ symmetricCone J) :
    ∃! u : J, u ∈ symmetricCone J ∧ u * u = x := by
  obtain ⟨r, F, α, hα, rfl⟩ := mem_symmetricCone_iff_exists_jordanFrame.mp hx
  refine ⟨∑ i, Real.sqrt (α i) • F.idem i, ⟨?_, ?_⟩, fun v ⟨hv, hvsq⟩ ↦ ?_⟩
  · exact mem_symmetricCone_iff_exists_jordanFrame.mpr
      ⟨r, F, fun i ↦ Real.sqrt (α i), fun i ↦ Real.sqrt_nonneg _, rfl⟩
  · rw [jordanFrame_sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.mul_self_sqrt (hα i)]
  · refine eq_of_mul_self_eq_of_mem_symmetricCone hv
      (mem_symmetricCone_iff_exists_jordanFrame.mpr
        ⟨r, F, fun i ↦ Real.sqrt (α i), fun i ↦ Real.sqrt_nonneg _, rfl⟩) ?_
    rw [hvsq, jordanFrame_sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.mul_self_sqrt (hα i)]

/-- The canonical square root `jordanSqrt x` of `x ∈ symmetricCone J` inside `symmetricCone J`
(taking the value `0` outside `symmetricCone J`). -/
noncomputable def jordanSqrt (x : J) : J :=
  @dite _ (x ∈ symmetricCone J) (Classical.propDecidable _)
    (fun hx ↦ (existsUnique_mul_self_of_mem_symmetricCone hx).exists.choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `CommJordan.jordanSqrt`. -/
theorem jordanSqrt_def (x : J) :
    jordanSqrt x =
      @dite _ (x ∈ symmetricCone J) (Classical.propDecidable _)
        (fun hx ↦ (existsUnique_mul_self_of_mem_symmetricCone hx).exists.choose)
        (fun _ ↦ 0) := (rfl)

/-- `jordanSqrt x` always lies in `symmetricCone J`. -/
theorem jordanSqrt_mem_symmetricCone (x : J) : jordanSqrt x ∈ symmetricCone J := by
  classical
  rw [jordanSqrt_def]
  by_cases hx : x ∈ symmetricCone J
  · rw [dite_eq_left hx]
    exact (existsUnique_mul_self_of_mem_symmetricCone hx).exists.choose_spec.1
  · rw [dite_eq_right hx]
    exact (symmetricCone J).zero_mem

/-- For `x ∈ symmetricCone J`, `jordanSqrt x * jordanSqrt x = x`. -/
theorem jordanSqrt_mul_self {x : J} (hx : x ∈ symmetricCone J) :
    jordanSqrt x * jordanSqrt x = x := by
  rw [jordanSqrt_def, dite_eq_left hx]
  exact (existsUnique_mul_self_of_mem_symmetricCone hx).exists.choose_spec.2

/-- Uniqueness characterization of `jordanSqrt`: any `u ∈ symmetricCone J` with `u * u = x` equals
`jordanSqrt x`. -/
theorem eq_jordanSqrt_of_mem_symmetricCone {u x : J} (hu : u ∈ symmetricCone J) (hsq : u * u = x) :
    u = jordanSqrt x := by
  have hx : x ∈ symmetricCone J := hsq ▸ mul_self_mem_symmetricCone u
  exact eq_of_mul_self_eq_of_mem_symmetricCone hu (jordanSqrt_mem_symmetricCone x)
    (hsq.trans (jordanSqrt_mul_self hx).symm)

/-- Jordan-frame formula for `jordanSqrt`: if `x = ∑ i, α i • F.idem i` with `∀ i, 0 ≤ α i`, then
`jordanSqrt x = ∑ i, Real.sqrt (α i) • F.idem i`. -/
theorem jordanSqrt_eq_sum_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r) (α : Fin r → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hx : x = ∑ i, α i • F.idem i) :
    jordanSqrt x = ∑ i, Real.sqrt (α i) • F.idem i := by
  refine (eq_jordanSqrt_of_mem_symmetricCone ?_ ?_).symm
  · exact mem_symmetricCone_iff_exists_jordanFrame.mpr
      ⟨r, F, fun i ↦ Real.sqrt (α i), fun i ↦ Real.sqrt_nonneg _, rfl⟩
  · rw [jordanFrame_sum_mul_sum, hx]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.mul_self_sqrt (hα i)]

/-- `jordanSqrt 1 = 1`. -/
@[simp]
theorem jordanSqrt_one : jordanSqrt (1 : J) = 1 :=
  (eq_jordanSqrt_of_mem_symmetricCone one_mem_symmetricCone (one_mul 1)).symm

/-- `jordanSqrt 0 = 0`. -/
@[simp]
theorem jordanSqrt_zero : jordanSqrt (0 : J) = 0 :=
  (eq_jordanSqrt_of_mem_symmetricCone (symmetricCone J).zero_mem (zero_mul 0)).symm

/-- Nonnegative scalar homogeneity of `jordanSqrt`: for `0 ≤ c`,
`jordanSqrt (c • x) = Real.sqrt c • jordanSqrt x`. -/
theorem jordanSqrt_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : J) :
    jordanSqrt (c • x) = Real.sqrt c • jordanSqrt x := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hx : x ∈ symmetricCone J
    · refine (eq_jordanSqrt_of_mem_symmetricCone ?_ ?_).symm
      · exact (symmetricCone J).smul_mem (Real.sqrt_nonneg c) (jordanSqrt_mem_symmetricCone x)
      · rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, jordanSqrt_mul_self hx]
    · have hcx : c • x ∉ symmetricCone J := fun h ↦ hx <| by
        simpa only [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] using
          (symmetricCone J).smul_mem (inv_pos.mpr hc_pos).le h
      rw [jordanSqrt_def, dite_eq_right hcx, jordanSqrt_def, dite_eq_right hx, smul_zero]

/-- `jordanSqrt x` lies in `interior (symmetricCone J : Set J)` if and only if `x` does. -/
@[simp]
theorem jordanSqrt_mem_interior_iff {x : J} :
    jordanSqrt x ∈ interior (symmetricCone J : Set J) ↔ x ∈ interior (symmetricCone J : Set J) := by
  classical
  by_cases hx : x ∈ symmetricCone J
  · obtain ⟨r, F, α, hα, hx_eq⟩ := mem_symmetricCone_iff_exists_jordanFrame.mp hx
    have hsq := jordanSqrt_eq_sum_of_jordanFrame F α hα hx_eq
    constructor
    · intro h
      have hpos := mem_interior_symmetricCone_iff_forall_jordanFrame.mp h r F _ hsq
      exact mem_interior_symmetricCone_iff_exists_jordanFrame.mpr
        ⟨r, F, α, fun i ↦ lt_of_le_of_ne (hα i) fun h0 ↦ by
          have hi := hpos i; rw [← h0, Real.sqrt_zero] at hi; exact lt_irrefl 0 hi, hx_eq⟩
    · intro h
      have hpos := mem_interior_symmetricCone_iff_forall_jordanFrame.mp h r F α hx_eq
      rw [hsq]
      exact mem_interior_symmetricCone_iff_exists_jordanFrame.mpr
        ⟨r, F, fun i ↦ Real.sqrt (α i), fun i ↦ Real.sqrt_pos.mpr (hpos i), rfl⟩
  · have hnot : jordanSqrt x ∉ interior (symmetricCone J : Set J) := by
      rw [jordanSqrt_def, dite_eq_right hx, mem_interior_symmetricCone_iff_and_isJordanInvertible]
      rintro ⟨_, hinv⟩
      have : Nontrivial J := ⟨⟨x, 0, fun h0 ↦ hx (h0 ▸ (symmetricCone J).zero_mem)⟩⟩
      exact not_isJordanInvertible_zero ℝ hinv
    exact ⟨fun h ↦ (hnot h).elim, fun h ↦ (hx (interior_subset h)).elim⟩

/-- For `x ∈ interior (symmetricCone J : Set J)`, `jordanSqrt x` is Jordan-invertible. -/
theorem isJordanInvertible_jordanSqrt_of_mem_interior {x : J}
    (hx : x ∈ interior (symmetricCone J : Set J)) : IsJordanInvertible ℝ (jordanSqrt x) :=
  (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp
    (jordanSqrt_mem_interior_iff.mpr hx)).2

/-- The canonical inverse square root `jordanInvSqrt x := (jordanSqrt x)⁻¹` on
`interior (symmetricCone J : Set J)` (and `0` outside the interior). -/
noncomputable def jordanInvSqrt (x : J) : J :=
  @dite _ (x ∈ interior (symmetricCone J : Set J)) (Classical.propDecidable _)
    (fun hx ↦ (isJordanInvertible_jordanSqrt_of_mem_interior hx).inv)
    (fun _ ↦ 0)

/-- Definitional unfolding of `CommJordan.jordanInvSqrt`. -/
theorem jordanInvSqrt_def (x : J) :
    jordanInvSqrt x =
      @dite _ (x ∈ interior (symmetricCone J : Set J)) (Classical.propDecidable _)
        (fun hx ↦ (isJordanInvertible_jordanSqrt_of_mem_interior hx).inv)
        (fun _ ↦ 0) := (rfl)

/-- For `x ∈ interior (symmetricCone J : Set J)`, `jordanInvSqrt x` lies in
`interior (symmetricCone J : Set J)`. -/
theorem jordanInvSqrt_mem_interior {x : J} (hx : x ∈ interior (symmetricCone J : Set J)) :
    jordanInvSqrt x ∈ interior (symmetricCone J : Set J) := by
  rw [jordanInvSqrt_def, dite_eq_left hx]
  exact inv_mem_interior_symmetricCone (jordanSqrt_mem_interior_iff.mpr hx)
    (isJordanInvertible_jordanSqrt_of_mem_interior hx)

/-- Jordan-frame formula for `jordanInvSqrt`: if `x = ∑ i, α i • F.idem i` with `∀ i, 0 < α i`,
then `jordanInvSqrt x = ∑ i, (Real.sqrt (α i))⁻¹ • F.idem i`. -/
theorem jordanInvSqrt_eq_sum_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r) (α : Fin r → ℝ)
    (hα : ∀ i, 0 < α i) (hx : x = ∑ i, α i • F.idem i) :
    jordanInvSqrt x = ∑ i, (Real.sqrt (α i))⁻¹ • F.idem i := by
  have hx_int : x ∈ interior (symmetricCone J : Set J) :=
    mem_interior_symmetricCone_iff_exists_jordanFrame.mpr ⟨r, F, α, hα, hx⟩
  have hsq : jordanSqrt x = ∑ i, Real.sqrt (α i) • F.idem i :=
    jordanSqrt_eq_sum_of_jordanFrame F α (fun i ↦ (hα i).le) hx
  have hinv : IsJordanInverse ℝ (jordanSqrt x) (∑ i, (Real.sqrt (α i))⁻¹ • F.idem i) := by
    rw [hsq]
    exact jordanFrame_isJordanInverse_inv F (fun i ↦ Real.sqrt (α i))
      (fun i ↦ Real.sqrt_pos.mpr (hα i))
  rw [jordanInvSqrt_def, dite_eq_left hx_int]
  exact (isJordanInvertible_jordanSqrt_of_mem_interior hx_int).inv_eq_of_isJordanInverse hinv

/-- `jordanInvSqrt 1 = 1`. -/
@[simp]
theorem jordanInvSqrt_one : jordanInvSqrt (1 : J) = 1 := by
  have h1 : (1 : J) ∈ interior (symmetricCone J : Set J) := one_mem_interior_symmetricCone
  have hinv : IsJordanInverse ℝ (jordanSqrt (1 : J)) (1 : J) := by
    rw [jordanSqrt_one]; exact isJordanInverse_one ℝ
  rw [jordanInvSqrt_def, dite_eq_left h1]
  exact (isJordanInvertible_jordanSqrt_of_mem_interior h1).inv_eq_of_isJordanInverse hinv

/-- `jordanInvSqrt 0 = 0`. -/
@[simp]
theorem jordanInvSqrt_zero : jordanInvSqrt (0 : J) = 0 := by
  classical
  rcases subsingleton_or_nontrivial J with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · have hnot : (0 : J) ∉ interior (symmetricCone J : Set J) := fun h0 ↦
      not_isJordanInvertible_zero ℝ
        (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp h0).2
    rw [jordanInvSqrt_def, dite_eq_right hnot]

/-- For `x ∈ interior (symmetricCone J : Set J)`, `jordanInvSqrt x * jordanSqrt x = 1`. -/
theorem jordanInvSqrt_mul_jordanSqrt {x : J} (hx : x ∈ interior (symmetricCone J : Set J)) :
    jordanInvSqrt x * jordanSqrt x = 1 := by
  rw [jordanInvSqrt_def, dite_eq_left hx]
  exact (isJordanInvertible_jordanSqrt_of_mem_interior hx).inv_mul

/-- For `x ∈ interior (symmetricCone J : Set J)`, `quadOp ℝ (jordanInvSqrt x) x = 1`. -/
theorem quadOp_jordanInvSqrt_self {x : J} (hx : x ∈ interior (symmetricCone J : Set J)) :
    quadOp ℝ (jordanInvSqrt x) x = 1 := by
  have hx_cone : x ∈ symmetricCone J := interior_subset hx
  have h1 : quadOp ℝ (isJordanInvertible_jordanSqrt_of_mem_interior hx).inv
      (quadOp ℝ (jordanSqrt x) 1) = 1 := by
    rw [← mul_apply_eq_comp,
      (isJordanInvertible_jordanSqrt_of_mem_interior hx).quadOp_inv_mul_quadOp,
      one_apply_eq_self]
  rw [jordanInvSqrt_def, dite_eq_left hx]
  simpa only [quadOp_apply_one, jordanSqrt_mul_self hx_cone] using h1

/-- For `x ∈ symmetricCone J`, `quadOp ℝ (jordanSqrt x) 1 = x`. -/
theorem quadOp_jordanSqrt_one {x : J} (hx : x ∈ symmetricCone J) :
    quadOp ℝ (jordanSqrt x) 1 = x := by
  rw [quadOp_apply_one, jordanSqrt_mul_self hx]

end SquareRootAndInvSqrt

/-! ### 4. Quadratic representation preserves cone and symmetry of `ejaSymmetricProperCone` -/

section QuadraticConeAutAndSymmetry

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- The continuous linear quadratic operator `quadOp ℝ v` on a finite-dimensional Euclidean Jordan
algebra `J`. -/
noncomputable def ejaQuadOpCLM (v : J) : J →L[ℝ] J :=
  LinearMap.toContinuousLinearMap (quadOp ℝ v)

/-- Definitional unfolding of `CommJordan.ejaQuadOpCLM`. -/
theorem ejaQuadOpCLM_def (v : J) :
    ejaQuadOpCLM v = LinearMap.toContinuousLinearMap (quadOp ℝ v) := (rfl)

/-- Pointwise evaluation of `CommJordan.ejaQuadOpCLM`. -/
@[simp, grind =]
theorem ejaQuadOpCLM_apply (v x : J) : ejaQuadOpCLM v x = quadOp ℝ v x := (rfl)

/-- Self-adjointness of `ejaQuadOpCLM v` in `J →L[ℝ] J`. -/
theorem isSelfAdjoint_ejaQuadOpCLM (v : J) : IsSelfAdjoint (ejaQuadOpCLM v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ejaQuadOpCLM_apply, ejaQuadOpCLM_apply]
  exact (EuclideanJordanAlgebra.isSymmetric_quadOp v x y).symm

/-- The Hilbert-space adjoint of `ejaQuadOpCLM v` is `ejaQuadOpCLM v` itself. -/
theorem adjoint_ejaQuadOpCLM (v : J) :
    ContinuousLinearMap.adjoint (ejaQuadOpCLM v) = ejaQuadOpCLM v :=
  (ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_ejaQuadOpCLM v))

/-- The continuous linear equivalence `J ≃L[ℝ] J` induced by `quadOp ℝ v` for any
Jordan-invertible element `v : J`. -/
noncomputable def ejaQuadOpCLE {v : J} (hv : IsJordanInvertible ℝ v) :
    J ≃L[ℝ] J :=
  ContinuousLinearEquiv.equivOfInverse (ejaQuadOpCLM v) (ejaQuadOpCLM hv.inv)
    (fun x ↦ by
      rw [ejaQuadOpCLM_apply, ejaQuadOpCLM_apply, ← mul_apply_eq_comp,
        hv.quadOp_inv_mul_quadOp, one_apply_eq_self])
    (fun x ↦ by
      rw [ejaQuadOpCLM_apply, ejaQuadOpCLM_apply, ← mul_apply_eq_comp,
        hv.quadOp_mul_quadOp_inv, one_apply_eq_self])

/-- Pointwise evaluation of `CommJordan.ejaQuadOpCLE`. -/
@[simp, grind =]
theorem ejaQuadOpCLE_apply {v : J} (hv : IsJordanInvertible ℝ v) (x : J) :
    ejaQuadOpCLE hv x = quadOp ℝ v x := (rfl)

/-- Inverse evaluation of `CommJordan.ejaQuadOpCLE`. -/
@[simp, grind =]
theorem ejaQuadOpCLE_symm_apply {v : J} (hv : IsJordanInvertible ℝ v) (x : J) :
    (ejaQuadOpCLE hv).symm x = quadOp ℝ hv.inv x := (rfl)

private lemma continuous_jordanMul : Continuous (fun p : J × J ↦ p.1 * p.2) := by
  let toCLM : (J →ₗ[ℝ] J) →ₗ[ℝ] (J →L[ℝ] J) := LinearMap.toContinuousLinearMap.toLinearMap
  let B : J →L[ℝ] (J →L[ℝ] J) := LinearMap.toContinuousLinearMap (toCLM.comp (mulLeftLinearMap J))
  exact ContinuousLinearMap.continuous₂ B

private lemma continuous_quadOp_pair : Continuous (fun p : J × J ↦ quadOp ℝ p.1 p.2) := by
  have h1 : Continuous (fun p : J × J ↦ p.1 * p.2) := continuous_jordanMul
  have h2 : Continuous (fun p : J × J ↦ p.1 * (p.1 * p.2)) :=
    continuous_jordanMul.comp (continuous_fst.prodMk h1)
  have h3 : Continuous (fun p : J × J ↦ (p.1 * p.1) * p.2) :=
    continuous_jordanMul.comp
      ((continuous_jordanMul.comp (continuous_fst.prodMk continuous_fst)).prodMk continuous_snd)
  have h4 : Continuous (fun p : J × J ↦ (2 : ℝ) • (p.1 * (p.1 * p.2)) - (p.1 * p.1) * p.2) :=
    (h2.const_smul (2 : ℝ)).sub h3
  simpa only [quadOp_apply] using h4

/-- For `v, y ∈ interior (symmetricCone J : Set J)`, `quadOp ℝ v y ∈ interior (symmetricCone J :
Set J)`. -/
theorem quadOp_mem_interior_symmetricCone_of_mem_interior {v y : J}
    (hv : v ∈ interior (symmetricCone J : Set J)) (hy : y ∈ interior (symmetricCone J : Set J)) :
    quadOp ℝ v y ∈ interior (symmetricCone J : Set J) := by
  let γ : ℝ → J := fun t ↦ (1 - t) • (1 : J) + t • v
  let f : ℝ → J := fun t ↦ quadOp ℝ (γ t) y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf_cont : Continuous f :=
    continuous_quadOp_pair.comp (hγ_cont.prodMk continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ interior (symmetricCone J : Set J) := fun t ht ↦ by
    rw [mem_interior_symmetricCone_iff_forall_isIdempotentElem]
    intro c hc hc0
    have h1c : 0 < ⟪(1 : J), c⟫_ℝ :=
      mem_interior_symmetricCone_iff_forall_isIdempotentElem.mp
        one_mem_interior_symmetricCone c hc hc0
    have hvc : 0 < ⟪v, c⟫_ℝ :=
      mem_interior_symmetricCone_iff_forall_isIdempotentElem.mp hv c hc hc0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    by_cases ht0 : t = 0
    · simpa [ht0] using h1c
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h1c.le) (mul_pos ht_pos hvc)
  have hy_inv : IsJordanInvertible ℝ y :=
    (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp hy).2
  have hf_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsJordanInvertible ℝ (f t) := fun t ht ↦
    (isJordanInvertible_quadOp_iff ℝ (γ t) y).mpr
      ⟨(mem_interior_symmetricCone_iff_and_isJordanInvertible.mp (hγ_mem t ht)).2, hy_inv⟩
  let U : Set ℝ := f ⁻¹' interior (symmetricCone J : Set J)
  let V : Set ℝ := f ⁻¹' (symmetricCone J : Set J)ᶜ
  have hU : IsOpen U := isOpen_interior.preimage hf_cont
  have hV : IsOpen V := isClosed_symmetricCone.isOpen_compl.preimage hf_cont
  have hUV : Disjoint U V := Set.disjoint_iff.mpr fun t ⟨htU, htV⟩ ↦ htV (interior_subset htU)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := fun t ht ↦ by
    by_cases hmem : f t ∈ (symmetricCone J : Set J)
    · left
      exact mem_interior_symmetricCone_iff_and_isJordanInvertible.mpr ⟨hmem, hf_inv t ht⟩
    · right
      exact hmem
  have h0U : (0 : ℝ) ∈ U := by
    change quadOp ℝ ((1 - (0 : ℝ)) • (1 : J) + (0 : ℝ) • v) y ∈ interior (symmetricCone J : Set J)
    simpa only [sub_zero, one_smul, zero_smul, add_zero, quadOp_one, one_apply_eq_self] using hy
  have h1U : (1 : ℝ) ∈ U :=
    (isPreconnected_Icc.subset_left_of_subset_union hU hV hUV hsub
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, h0U⟩) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [U, Set.mem_preimage, f, γ, sub_self, zero_smul, one_smul, zero_add] using h1U

/-- For `v, y ∈ symmetricCone J`, `quadOp ℝ v y ∈ symmetricCone J`. -/
theorem quadOp_mem_symmetricCone_of_mem {v y : J}
    (hv : v ∈ symmetricCone J) (hy : y ∈ symmetricCone J) :
    quadOp ℝ v y ∈ symmetricCone J := by
  have h_int_left : ∀ {u z : J}, u ∈ symmetricCone J → z ∈ interior (symmetricCone J : Set J) →
      quadOp ℝ u z ∈ symmetricCone J := fun {u z} hu hz ↦ by
    have hcl : u ∈ closure (interior (symmetricCone J : Set J)) := by
      rwa [closure_interior_symmetricCone_eq]
    have hcont : Continuous (fun w : J ↦ quadOp ℝ w z) :=
      continuous_quadOp_pair.comp (continuous_id.prodMk continuous_const)
    refine isClosed_symmetricCone.closure_subset ?_
    refine (closure_mono fun _ hw ↦ ?_) (image_closure_subset_closure_image hcont ⟨u, hcl, rfl⟩)
    rcases hw with ⟨w, hw, rfl⟩
    exact interior_subset (quadOp_mem_interior_symmetricCone_of_mem_interior hw hz)
  have hcl_y : y ∈ closure (interior (symmetricCone J : Set J)) := by
    rwa [closure_interior_symmetricCone_eq]
  have hcont_y : Continuous (fun z : J ↦ quadOp ℝ v z) :=
    continuous_quadOp_pair.comp (continuous_const.prodMk continuous_id)
  refine isClosed_symmetricCone.closure_subset ?_
  refine (closure_mono fun _ hz ↦ ?_) (image_closure_subset_closure_image hcont_y ⟨y, hcl_y, rfl⟩)
  rcases hz with ⟨z, hz, rfl⟩
  exact h_int_left hv hz

/-- For `v ∈ interior (symmetricCone J : Set J)`, `quadOp ℝ v y ∈ symmetricCone J` if and only if
`y ∈ symmetricCone J`. -/
theorem quadOp_mem_symmetricCone_iff_of_mem_interior {v y : J}
    (hv : v ∈ interior (symmetricCone J : Set J)) :
    quadOp ℝ v y ∈ symmetricCone J ↔ y ∈ symmetricCone J := by
  refine ⟨fun hq ↦ ?_, fun hy ↦ quadOp_mem_symmetricCone_of_mem (interior_subset hv) hy⟩
  have hinv : IsJordanInvertible ℝ v :=
    (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp hv).2
  have hinv_mem : hinv.inv ∈ symmetricCone J :=
    interior_subset (inv_mem_interior_symmetricCone hv hinv)
  have hy_eq : quadOp ℝ hinv.inv (quadOp ℝ v y) = y := by
    rw [← mul_apply_eq_comp, hinv.quadOp_inv_mul_quadOp, one_apply_eq_self]
  rw [← hy_eq]
  exact quadOp_mem_symmetricCone_of_mem hinv_mem hq

/-- For `v ∈ interior (symmetricCone J : Set J)`, `quadOp ℝ v y ∈ interior (symmetricCone J :
Set J)` if and only if `y ∈ interior (symmetricCone J : Set J)`. -/
theorem quadOp_mem_interior_symmetricCone_iff_of_mem_interior {v y : J}
    (hv : v ∈ interior (symmetricCone J : Set J)) :
    quadOp ℝ v y ∈ interior (symmetricCone J : Set J) ↔
      y ∈ interior (symmetricCone J : Set J) := by
  refine ⟨fun hq ↦ ?_, fun hy ↦ quadOp_mem_interior_symmetricCone_of_mem_interior hv hy⟩
  have hinv : IsJordanInvertible ℝ v :=
    (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp hv).2
  have hinv_mem : hinv.inv ∈ interior (symmetricCone J : Set J) :=
    inv_mem_interior_symmetricCone hv hinv
  have hy_eq : quadOp ℝ hinv.inv (quadOp ℝ v y) = y := by
    rw [← mul_apply_eq_comp, hinv.quadOp_inv_mul_quadOp, one_apply_eq_self]
  rw [← hy_eq]
  exact quadOp_mem_interior_symmetricCone_of_mem_interior hinv_mem hq

/-- For any `v ∈ interior (symmetricCone J : Set J)`, `quadOp ℝ v` maps `symmetricCone J`
surjectively onto `symmetricCone J`. -/
theorem quadOp_image_symmetricCone_eq {v : J} (hv : v ∈ interior (symmetricCone J : Set J)) :
    quadOp ℝ v '' (symmetricCone J : Set J) = (symmetricCone J : Set J) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact quadOp_mem_symmetricCone_of_mem (interior_subset hv) hy
  · have hinv : IsJordanInvertible ℝ v :=
      (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp hv).2
    refine ⟨quadOp ℝ hinv.inv w, ?_, ?_⟩
    · exact quadOp_mem_symmetricCone_of_mem
        (interior_subset (inv_mem_interior_symmetricCone hv hinv)) hw
    · rw [← mul_apply_eq_comp, hinv.quadOp_mul_quadOp_inv, one_apply_eq_self]

/-- The cone automorphism of `ejaSymmetricProperCone J` induced by `quadOp ℝ v` for any
`v ∈ interior (symmetricCone J : Set J)`. -/
noncomputable def quadOpConeAut {v : J} (hv : v ∈ interior (symmetricCone J : Set J)) :
    ProperCone.ConeAut (ejaSymmetricProperCone J) where
  toContinuousLinearEquiv :=
    ejaQuadOpCLE
      ((mem_interior_symmetricCone_iff_and_isJordanInvertible.mp hv).2)
  map_mem_iff' x := by
    simp only [ejaQuadOpCLE_apply, mem_ejaSymmetricProperCone_iff]
    exact quadOp_mem_symmetricCone_iff_of_mem_interior hv

/-- Pointwise evaluation of `CommJordan.quadOpConeAut`. -/
@[simp, grind =]
theorem quadOpConeAut_apply {v : J} (hv : v ∈ interior (symmetricCone J : Set J)) (x : J) :
    quadOpConeAut hv x = quadOp ℝ v x := (rfl)

/-- Pointwise evaluation of the inverse of `CommJordan.quadOpConeAut`. -/
@[simp, grind =]
theorem quadOpConeAut_symm_apply {v : J} (hv : v ∈ interior (symmetricCone J : Set J)) (x : J) :
    (quadOpConeAut hv).symm x =
      quadOp ℝ (mem_interior_symmetricCone_iff_and_isJordanInvertible.mp hv).2.inv x := (rfl)

variable (J) in
/-- `ejaSymmetricProperCone J` is homogeneous: its cone automorphism group acts transitively on
its interior. -/
theorem isHomogeneous_ejaSymmetricProperCone : (ejaSymmetricProperCone J).IsHomogeneous := by
  refine ProperCone.isHomogeneous_of_forall_mem_interior (e := (1 : J)) fun y hy ↦ ?_
  have hy_int : y ∈ interior (symmetricCone J : Set J) := hy
  refine ⟨quadOpConeAut (jordanSqrt_mem_interior_iff.mpr hy_int), ?_⟩
  rw [quadOpConeAut_apply, quadOp_jordanSqrt_one (interior_subset hy_int)]

variable (J) in
/-- `ejaSymmetricProperCone J` is a symmetric cone in the sense of `ProperCone.IsSymmetricCone`.
-/
theorem isSymmetricCone_ejaSymmetricProperCone : (ejaSymmetricProperCone J).IsSymmetricCone :=
  ProperCone.isSymmetricCone_iff_isSelfDual_and_isHomogeneous.mpr
    ⟨isSelfDual_ejaSymmetricProperCone J, isHomogeneous_ejaSymmetricProperCone J⟩

end QuadraticConeAutAndSymmetry

/-! ### 5. `SymmMatrix n` extensions: nontriviality, canonical trace, `quadOp`, and `PosDef` -/

namespace SymmMatrix

/-- `SymmMatrix n` is nontrivial whenever the index type `n` is nonempty. -/
instance instNontrivial {n : Type*} [Nonempty n] : Nontrivial (SymmMatrix n) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨⟨⟨Matrix.of fun _ _ ↦ (0 : ℝ), by ext i j; rfl⟩,
    ⟨Matrix.of fun _ _ ↦ (1 : ℝ), by ext i j; rfl⟩, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun M : SymmMatrix n ↦ M.val i₀ i₀) h
  norm_num at h0

section MatrixExtensions

variable {n : Type*} [Fintype n]

private lemma trace_conj_diagonal [DecidableEq n] {Q : Matrix n n ℝ} (hQ : star Q * Q = 1)
    (d : n → ℝ) : (Q * Matrix.diagonal d * star Q).trace = ∑ i, d i := by
  calc (Q * Matrix.diagonal d * star Q).trace
      = (star Q * (Q * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
    _ = ((star Q * Q) * Matrix.diagonal d).trace := by rw [mul_assoc]
    _ = (Matrix.diagonal d).trace := by rw [hQ, one_mul]
    _ = ∑ i, d i := Matrix.trace_diagonal d

/-- The trace inner product `⟪A, B⟫_ℝ = (A.val * B.val).trace` on `SymmMatrix n` is the
canonical trace inner product `IsCanonicalTraceInner (SymmMatrix n)`. -/
instance instIsCanonicalTraceInner : IsCanonicalTraceInner (SymmMatrix n) := by
  classical
  rw [isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  have hc_herm : c.val.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr c.isSymm
  let u := hc_herm.eigenvectorUnitary
  let Q : Matrix n n ℝ := (u : Matrix n n ℝ)
  let d : n → ℝ := hc_herm.eigenvalues
  have hQ : star Q * Q = 1 := Unitary.coe_star_mul_self u
  have hspec : c.val = Q * Matrix.diagonal d * star Q := by
    have hs := hc_herm.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
  have hcc : c.val * c.val = c.val := by
    rw [← mul_self_val, hc.isIdempotentElem.eq]
  have hdiag_sq : Matrix.diagonal (fun i ↦ d i * d i) = Matrix.diagonal d := by
    have hmul : (Q * Matrix.diagonal d * star Q) * (Q * Matrix.diagonal d * star Q) =
        Q * Matrix.diagonal (fun i ↦ d i * d i) * star Q := by
      calc (Q * Matrix.diagonal d * star Q) * (Q * Matrix.diagonal d * star Q)
          = Q * (Matrix.diagonal d * (star Q * Q) * Matrix.diagonal d) * star Q := by
              simp only [mul_assoc]
        _ = Q * (Matrix.diagonal d * Matrix.diagonal d) * star Q := by rw [hQ, mul_one]
        _ = Q * Matrix.diagonal (fun i ↦ d i * d i) * star Q := by
              rw [Matrix.diagonal_mul_diagonal]
    have hconj := congrArg (fun M ↦ star Q * M * Q) (hspec ▸ hcc)
    rw [hmul] at hconj
    simpa only [mul_assoc, hQ, mul_one, ← mul_assoc _ Q, one_mul] using hconj
  have hd01 : ∀ i : n, d i = 0 ∨ d i = 1 := fun i ↦ by
    have hii := congrArg (fun M : Matrix n n ℝ ↦ M i i) hdiag_sq
    simp only [Matrix.diagonal_apply_eq] at hii
    by_cases hi : d i = 0
    · left; exact hi
    · right; exact mul_left_cancel₀ hi (by simpa [mul_one] using hii)
  let pMat : n → Matrix n n ℝ := fun i ↦
    Q * Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) * star Q
  have hp_symm : ∀ i, (pMat i).IsSymm := fun i ↦ by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose]
    dsimp only [pMat]
    rw [star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose, mul_assoc]
  let P : n → SymmMatrix n := fun i ↦ ⟨pMat i, hp_symm i⟩
  have hP_idem : ∀ i, IsIdempotentElem (P i) := fun i ↦ SymmMatrix.ext <| by
    rw [mul_self_val]
    dsimp only [P, pMat]
    calc (Q * Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) * star Q) *
          (Q * Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) * star Q)
        = Q * (Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) * (star Q * Q) *
            Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0)) * star Q := by
            simp only [mul_assoc]
      _ = Q * Matrix.diagonal (fun j ↦ (if j = i then (1 : ℝ) else 0) *
            (if j = i then (1 : ℝ) else 0)) * star Q := by
            rw [hQ, mul_one, Matrix.diagonal_mul_diagonal]
      _ = Q * Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) * star Q := by
            rw [show (fun j ↦ (if j = i then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) =
                fun j ↦ if j = i then (1 : ℝ) else 0 from
              funext fun j ↦ by split_ifs <;> norm_num]
  have hP_orth : Pairwise fun i j ↦ P i * P j = 0 := fun i j hij ↦ SymmMatrix.ext <| by
    have hmul : pMat i * pMat j = 0 := by
      dsimp only [pMat]
      calc (Q * Matrix.diagonal (fun k ↦ if k = i then (1 : ℝ) else 0) * star Q) *
            (Q * Matrix.diagonal (fun k ↦ if k = j then (1 : ℝ) else 0) * star Q)
          = Q * (Matrix.diagonal (fun k ↦ if k = i then (1 : ℝ) else 0) * (star Q * Q) *
              Matrix.diagonal (fun k ↦ if k = j then (1 : ℝ) else 0)) * star Q := by
              simp only [mul_assoc]
        _ = Q * Matrix.diagonal (fun k ↦ (if k = i then (1 : ℝ) else 0) *
              (if k = j then (1 : ℝ) else 0)) * star Q := by
              rw [hQ, mul_one, Matrix.diagonal_mul_diagonal]
        _ = 0 := by
              have h0 : (fun k : n ↦ (if k = i then (1 : ℝ) else 0) *
                  (if k = j then (1 : ℝ) else 0)) = fun _ ↦ 0 := funext fun k ↦ by
                by_cases hki : k = i
                · simp [hki, hij]
                · simp [hki]
              rw [h0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hmul' : pMat j * pMat i = 0 := by
      have := congrArg Matrix.transpose hmul
      rwa [Matrix.transpose_mul, (hp_symm i).eq, (hp_symm j).eq, Matrix.transpose_zero] at this
    rw [mul_val]; change (1 / 2 : ℝ) • (pMat i * pMat j + pMat j * pMat i) = 0
    rw [hmul, hmul', add_zero, smul_zero]
  have hP_ne : ∀ i, P i ≠ 0 := fun i h0 ↦ by
    have hval0 : pMat i = 0 := congrArg SymmMatrix.val h0
    have hconj : star Q * pMat i * Q = Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) := by
      dsimp only [pMat]
      calc star Q * (Q * Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) * star Q) * Q
          = (star Q * Q) * Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) *
              (star Q * Q) := by
              simp only [mul_assoc]
        _ = Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) := by
              rw [hQ, one_mul, mul_one]
    rw [hval0, Matrix.mul_zero, Matrix.zero_mul] at hconj
    have hii := congrArg (fun M : Matrix n n ℝ ↦ M i i) hconj.symm
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte, Matrix.zero_apply] at hii
    exact one_ne_zero hii
  let S : Finset n := Finset.univ.filter fun i ↦ d i = 1
  have hsum_val : ∀ (T : Finset n), (∑ i ∈ T, P i).val = ∑ i ∈ T, pMat i := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp [zero_val]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_val, ih]
  have hc_eq : c = ∑ i ∈ S, P i := SymmMatrix.ext <| by
    rw [hsum_val, hspec]
    have hdiag_sum : Matrix.diagonal d =
        ∑ i ∈ S, Matrix.diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) := by
      ext j k
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, S]
      split_ifs with hjk
      · subst hjk
        rcases hd01 j with hj0 | hj1
        · rw [hj0]; symm; refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi1 := (Finset.mem_filter.mp hi).2
          split_ifs with hji
          · subst hji; exact absurd hj0 (by rw [hi1]; exact one_ne_zero)
          · rfl
        · rw [hj1, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij.symm]
          · intro hj; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩) hj
      · exact (Finset.sum_const_zero (M := ℝ)).symm
    rw [hdiag_sum, Finset.mul_sum, Finset.sum_mul]
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hc_eq
    exact hc.ne_zero hc_eq
  obtain ⟨i₀, hi₀S⟩ := hSne
  have hsum_idem : ∀ (T : Finset n), IsIdempotentElem (∑ i ∈ T, P i) := fun T ↦ by
    rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hP_idem i).eq
    · intro j hj hji; exact hP_orth hji.symm
    · intro hi'; exact (hi' hi).elim
  let a : SymmMatrix n := P i₀
  let b : SymmMatrix n := ∑ i ∈ S.erase i₀, P i
  have hab : a * b = 0 := by
    dsimp only [a, b]
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi ↦ hP_orth (Finset.ne_of_mem_erase hi).symm
  have hadd : a + b = c := by
    dsimp only [a, b]
    rw [hc_eq, Finset.add_sum_erase S P hi₀S]
  have hb0 : b = 0 := (hc.2.2 a b (hP_idem i₀) (hsum_idem _) hab hadd).resolve_left (hP_ne i₀)
  have hS_eq : S = {i₀} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hi₀S, fun j hjS ↦ ?_⟩
    by_contra hj
    have hPjb : P j * b = P j := by
      dsimp only [b]
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact (hP_idem j).eq
      · intro k hk hkj; exact hP_orth hkj.symm
      · intro hnj; exact absurd (Finset.mem_erase.mpr ⟨hj, hjS⟩) hnj
    rw [hb0, mul_zero] at hPjb
    exact hP_ne j hPjb.symm
  have hnorm_sq : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq, hcc, hc_eq, hS_eq, Finset.sum_singleton]
    change (pMat i₀).trace = 1
    dsimp only [pMat]
    rw [trace_conj_diagonal hQ]
    simp
  nlinarith [norm_nonneg c]

/-- Explicit matrix formula for McCrimmon's quadratic operator on `SymmMatrix n`:
`(quadOp ℝ V X).val = V.val * X.val * V.val`. -/
theorem quadOp_apply (V X : SymmMatrix n) :
    (quadOp ℝ V X).val = V.val * X.val * V.val := by
  rw [CommJordan.quadOp_apply, sub_val, smul_val, mul_val, mul_val, mul_val, mul_self_val]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul, mul_assoc]
  module

/-- The interior of `symmetricCone (SymmMatrix n)` is the cone of positive definite symmetric
matrices (`X.val.PosDef`). -/
@[simp]
theorem mem_interior_symmetricCone_iff {X : SymmMatrix n} :
    X ∈ interior (symmetricCone (SymmMatrix n) : Set (SymmMatrix n)) ↔ X.val.PosDef := by
  rw [CommJordan.mem_interior_symmetricCone_iff_forall_mem_inner_pos]
  constructor
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr X.isSymm) fun v hv ↦ ?_
    let W : SymmMatrix n :=
      ⟨Matrix.of fun i j ↦ v i * v j, Matrix.IsSymm.ext fun i j ↦ mul_comm _ _⟩
    have hW_mem : W ∈ symmetricCone (SymmMatrix n) := by
      rw [SymmMatrix.mem_symmetricCone_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr W.isSymm) fun w ↦ ?_
      have hdot : star w ⬝ᵥ (W.val *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, W, Matrix.of_apply, star_trivial, sq]
        calc ∑ i, w i * ∑ j, (v i * v j) * w j
            = ∑ i, (w i * v i) * ∑ j, v j * w j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i, v i * w i) * ∑ j, v j * w j := by
                rw [← Finset.sum_mul]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hdot]
      exact sq_nonneg _
    have hW_ne : W ≠ 0 := by
      have hex : ∃ i : n, v i ≠ 0 := by
        by_contra! hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      intro h0
      have hii := congrArg (fun M : SymmMatrix n ↦ M.val i₀ i₀) h0
      simp only [W, Matrix.of_apply, zero_val, Matrix.zero_apply, mul_self_eq_zero] at hii
      exact hi₀ hii
    have hpos := h W hW_mem hW_ne
    have hinner : ⟪X, W⟫_ℝ = star v ⬝ᵥ (X.val *ᵥ v) := by
      rw [inner_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, W, Matrix.of_apply,
        dotProduct, Matrix.mulVec, star_trivial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [X.isSymm.apply j i]; ring
    rwa [← hinner]
  · intro hX W hW hW0
    classical
    rw [SymmMatrix.mem_symmetricCone_iff] at hW
    let u := hW.1.eigenvectorUnitary
    let Q : Matrix n n ℝ := (u : Matrix n n ℝ)
    let d : n → ℝ := hW.1.eigenvalues
    have hQ : star Q * Q = 1 := Unitary.coe_star_mul_self u
    have hspec : W.val = Q * Matrix.diagonal d * star Q := by
      have hs := hW.1.spectral_theorem
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
    have hd_nn : ∀ j : n, 0 ≤ d j := hW.eigenvalues_nonneg
    have hd_pos : ∃ j₀ : n, 0 < d j₀ := by
      by_contra! hall
      have hd0 : d = 0 := funext fun j ↦ le_antisymm (hall j) (hd_nn j)
      apply hW0
      refine SymmMatrix.ext ?_
      rw [hspec, hd0, show (Matrix.diagonal (0 : n → ℝ)) = 0 from Matrix.diagonal_zero,
        Matrix.mul_zero, Matrix.zero_mul, zero_val]
    obtain ⟨j₀, hj₀⟩ := hd_pos
    have hcol_ne : ∀ j : n, (fun i ↦ Q i j) ≠ 0 := fun j hj ↦ by
      have h1 : (star Q * Q) j j = (1 : Matrix n n ℝ) j j := congrArg (fun M ↦ M j j) hQ
      have hQ0 : ∀ i, Q i j = 0 := congr_fun hj
      simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, hQ0, mul_zero,
        Finset.sum_const_zero, Matrix.one_apply_eq] at h1
      exact zero_ne_one h1
    have htr : ⟪X, W⟫_ℝ = ∑ j : n, (star (fun i ↦ Q i j) ⬝ᵥ (X.val *ᵥ fun i ↦ Q i j)) * d j := by
      rw [inner_eq, hspec, ← mul_assoc X.val (Q * Matrix.diagonal d) (star Q),
        Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc (star Q * X.val) Q (Matrix.diagonal d)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_apply,
        star_trivial, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [htr]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact mul_nonneg (hX.dotProduct_mulVec_pos (hcol_ne j)).le (hd_nn j)
    · exact mul_pos (hX.dotProduct_mulVec_pos (hcol_ne j₀)) hj₀

end MatrixExtensions

end SymmMatrix

end CommJordan
