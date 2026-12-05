module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Quaternion

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Order.Zorn

/-!
# Right Quaternionic Inner Product Spaces and Hilbert Bases

Foundational theory of right quaternionic inner product spaces and right quaternionic Hilbert
spaces modeled canonically on real Hilbert spaces `E` equipped with a compatible right
`ℍ`-module structure `[Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]`.

## Main definitions

* Canonical instances (`PaperLib.InnerProductSpace`): `instNormSMulClassLpQuaternion`,
  `instNormSMulClassSubmoduleQuaternion`, `instInnerRealSubmoduleQuaternion`,
  `instInnerProductSpaceRealSubmoduleQuaternion`.
* Quaternionic inner product and orthogonality (`PaperLib.InnerProductSpace`): `qUnitI`,
  `qUnitJ`, `qUnitK`, `quatInner`, `quatInnerCLMRight`, `IsQuatInnerProduct`,
  `IsQuatInnerProduct.toRealInnerProductCore`, `IsQuatOrthonormal`, `IsQuatHilbertBasis`,
  `quatOrthogonal`, `lpBasis`.

## Main results

* Quaternionic inner product (`PaperLib.InnerProductSpace`): `inner_op_smul_left`,
  `inner_op_smul_right`, `quatInner_def`, `star_quatInner`, `quatInner_self`,
  `quatInner_op_smul_right`, `quatInner_op_smul_left`, `norm_quatInner_le`,
  `norm_quatInner_sq_le`, `continuous_quatInner`.
* Concrete Hilbert models (`PaperLib.InnerProductSpace`): `quatInner_quaternion`,
  `hasSum_quatInner_lp`, `quatInner_lp`, `quatInner_piLp`, `quatInner_lp_single_left`,
  `quatInner_lp_single_right`, `isQuatHilbertBasis_lpBasis`.
* Axiomatic characterization (`PaperLib.InnerProductSpace`): `isQuatInnerProduct_quatInner`,
  `IsQuatInnerProduct.real_norm_op_smul_of_core`,
  `IsQuatInnerProduct.quatInner_toRealInnerProductSpace`.
* Orthogonality and Hilbert bases (`PaperLib.InnerProductSpace`):
  `quatOrthogonal_submodule_eq_orthogonal`, `quatOrthogonal_eq_bot_iff_dense_span`,
  `IsQuatOrthonormal.summable_norm_quatInner_sq`,
  `IsQuatOrthonormal.tsum_norm_quatInner_sq_le`,
  `IsQuatOrthonormal.summable_norm_quatInner_mul`,
  `IsQuatOrthonormal.isQuatHilbertBasis_tfae`, `exists_isQuatHilbertBasis`.

## References

* F. Colombo, I. Sabadini, and D. C. Struppa, *Noncommutative Functional Calculus*,
  Springer, 2011, doi:10.1007/978-3-0348-0110-2.
* F. Colombo, J. Gantner, and D. P. Kimsey, *Spectral Theory on the S-Spectrum for Quaternionic
  Operators*, Springer, 2018, doi:10.1007/978-3-030-03074-2.
* K. Viswanath, *Normal operations on quaternionic Hilbert spaces*, Trans. Amer. Math. Soc.
  162 (1971), 337–350, doi:10.1090/s0002-9947-1971-0284843-x.
* Y.-H. Au-Yeung, *On the convexity of numerical range in quaternionic Hilbert spaces*,
  Linear and Multilinear Algebra 16(1–4) (1984), 93–100, doi:10.1080/03081088408817611.
-/

public section

open scoped InnerProductSpace Quaternion ENNReal NNReal
open MulOpposite (op)

namespace PaperLib.InnerProductSpace

/-! ### Canonical instances on `lp` and `Submodule ℍᵐᵒᵖ` -/

section CanonicalInstances

/-- Right scalar multiplication by `ℍᵐᵒᵖ` on `ℓ²(ι, ℍ)` preserves norms multiplicatively. -/
theorem instNormSMulClassLpQuaternion {ι : Type*} :
    NormSMulClass ℍᵐᵒᵖ (lp (fun _ : ι ↦ ℍ) 2) where
  norm_smul c x := by
    obtain rfl | hc := eq_or_ne c 0
    · simp
    have hle := lp.norm_const_smul_le (p := (2 : ℝ≥0∞)) (by norm_num) c x
    have hinv_ne : MulOpposite.unop c ≠ 0 := fun h ↦
      hc (MulOpposite.unop_injective (by simp [h]))
    let cinv : ℍᵐᵒᵖ := op (MulOpposite.unop c)⁻¹
    have hcinv : cinv * c = 1 := by
      apply MulOpposite.unop_injective
      simp [cinv, mul_inv_cancel₀ hinv_ne]
    have h2 := mul_le_mul_of_nonneg_left
      (lp.norm_const_smul_le (p := (2 : ℝ≥0∞)) (by norm_num) cinv (c • x)) (norm_nonneg c)
    have hnorm_cinv : ‖cinv‖ = ‖c‖⁻¹ := by
      change ‖(MulOpposite.unop c)⁻¹‖ = ‖MulOpposite.unop c‖⁻¹
      exact norm_inv _
    rw [smul_smul, hcinv, one_smul, hnorm_cinv, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at h2
    exact le_antisymm hle h2

/-- Right scalar multiplication by `ℍᵐᵒᵖ` on a right-quaternionic submodule preserves norms
multiplicatively. -/
theorem instNormSMulClassSubmoduleQuaternion {E : Type*} [NormedAddCommGroup E]
    [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] (M : Submodule ℍᵐᵒᵖ E) :
    NormSMulClass ℍᵐᵒᵖ M where
  norm_smul r x := norm_smul r (x : E)

/-- A right-quaternionic submodule of a real inner product space inherits the ambient real inner
product. -/
@[expose, instance_reducible]
noncomputable def instInnerRealSubmoduleQuaternion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] (M : Submodule ℍᵐᵒᵖ E) : Inner ℝ M :=
  ⟨fun x y ↦ ⟪(x : E), (y : E)⟫_ℝ⟩

scoped[PaperLib.InnerProductSpace.QuaternionicHilbert]
  attribute [instance] instNormSMulClassLpQuaternion instNormSMulClassSubmoduleQuaternion
    instInnerRealSubmoduleQuaternion

open scoped PaperLib.InnerProductSpace.QuaternionicHilbert

/-- A right-quaternionic submodule of a real inner product space with compatible `ℍᵐᵒᵖ`-module
action inherits the real inner product space structure without scalar-action diamonds. -/
@[expose, instance_reducible]
noncomputable def instInnerProductSpaceRealSubmoduleQuaternion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]
    (M : Submodule ℍᵐᵒᵖ E) : InnerProductSpace ℝ M where
  norm_sq_eq_re_inner x :=
    (inferInstance : InnerProductSpace ℝ (M.restrictScalars ℝ)).norm_sq_eq_re_inner x
  conj_inner_symm x y :=
    (inferInstance : InnerProductSpace ℝ (M.restrictScalars ℝ)).conj_inner_symm x y
  add_left x y z :=
    (inferInstance : InnerProductSpace ℝ (M.restrictScalars ℝ)).add_left x y z
  smul_left x y r :=
    (inferInstance : InnerProductSpace ℝ (M.restrictScalars ℝ)).smul_left x y r

scoped[PaperLib.InnerProductSpace.QuaternionicHilbert]
  attribute [instance] instInnerProductSpaceRealSubmoduleQuaternion

@[simp]
theorem inner_submoduleQuaternion_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module ℍᵐᵒᵖ E] (M : Submodule ℍᵐᵒᵖ E) (x y : M) :
    ⟪x, y⟫_ℝ = ⟪(x : E), (y : E)⟫_ℝ := rfl

end CanonicalInstances

open scoped PaperLib.InnerProductSpace.QuaternionicHilbert

/-! ### Real-scalar and right-quaternionic commutation and real-adjointness -/

section RealInnerQuatAction

/-- Standard imaginary unit `i = ⟨0, 1, 0, 0⟩` in `ℍ`. -/
def qUnitI : ℍ := ⟨0, 1, 0, 0⟩

/-- Standard imaginary unit `j = ⟨0, 0, 1, 0⟩` in `ℍ`. -/
def qUnitJ : ℍ := ⟨0, 0, 1, 0⟩

/-- Standard imaginary unit `k = ⟨0, 0, 0, 1⟩` in `ℍ`. -/
def qUnitK : ℍ := ⟨0, 0, 0, 1⟩

private lemma qUnitI_mul_qUnitI : qUnitI * qUnitI = -1 := by ext <;> simp [qUnitI]

private lemma qUnitJ_mul_qUnitJ : qUnitJ * qUnitJ = -1 := by ext <;> simp [qUnitJ]

private lemma qUnitK_mul_qUnitK : qUnitK * qUnitK = -1 := by ext <;> simp [qUnitK]

private lemma qUnitI_mul_qUnitJ : qUnitI * qUnitJ = qUnitK := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

private lemma qUnitJ_mul_qUnitI : qUnitJ * qUnitI = -qUnitK := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

private lemma qUnitJ_mul_qUnitK : qUnitJ * qUnitK = qUnitI := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

private lemma qUnitK_mul_qUnitJ : qUnitK * qUnitJ = -qUnitI := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

private lemma qUnitK_mul_qUnitI : qUnitK * qUnitI = qUnitJ := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

private lemma qUnitI_mul_qUnitK : qUnitI * qUnitK = -qUnitJ := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

private lemma star_qUnitI : star qUnitI = -qUnitI := by ext <;> simp [qUnitI]

private lemma star_qUnitJ : star qUnitJ = -qUnitJ := by ext <;> simp [qUnitJ]

private lemma star_qUnitK : star qUnitK = -qUnitK := by ext <;> simp [qUnitK]

private lemma norm_qUnitI : ‖qUnitI‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  simp [qUnitI]

private lemma norm_qUnitJ : ‖qUnitJ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  simp [qUnitJ]

private lemma norm_qUnitK : ‖qUnitK‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  simp [qUnitK]

private lemma quaternion_decomp (q : ℍ) :
    q = (q.re : ℍ) + q.imI • qUnitI + q.imJ • qUnitJ + q.imK • qUnitK := by
  ext <;> simp [qUnitI, qUnitJ, qUnitK]

/-- Composition of two right `ℍ`-scalar multiplications reverses order:
`op q • (op p • x) = op (p * q) • x`. -/
@[simp]
theorem op_smul_op_smul {E : Type*} [AddCommGroup E] [Module ℍᵐᵒᵖ E]
    (p q : ℍ) (x : E) : op q • (op p • x) = op (p * q) • x := by
  rw [smul_smul, ← MulOpposite.op_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Real scalar multiplication commutes with right `ℍ`-scalar multiplication. -/
theorem real_smul_op_smul (r : ℝ) (q : ℍ) (x : E) :
    r • (op q • x) = op q • (r • x) := by
  have hcomm : algebraMap ℝ ℍᵐᵒᵖ r * op q = op q * algebraMap ℝ ℍᵐᵒᵖ r := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    exact (Algebra.commutes r q).symm
  rw [← algebraMap_smul ℍᵐᵒᵖ r (op q • x), ← algebraMap_smul ℍᵐᵒᵖ r x, smul_smul, smul_smul,
    hcomm]

/-- Right multiplication by a real number coerced into `ℍ` coincides with real scalar
multiplication. -/
@[simp]
theorem op_coe_real_smul (r : ℝ) (x : E) :
    op (r : ℍ) • x = r • x := by
  rw [← algebraMap_smul ℍᵐᵒᵖ r x]
  rfl

private lemma inner_op_smul_unit [NormSMulClass ℍᵐᵒᵖ E]
    (u : ℍ) (hu : ‖u‖ = 1) (x y : E) :
    ⟪op u • x, y⟫_ℝ = ⟪x, op (star u) • y⟫_ℝ := by
  have hnorm_smul (a : E) : ‖op u • a‖ = ‖a‖ := by
    rw [norm_smul, MulOpposite.norm_op, hu, one_mul]
  let f : E →ₗᵢ[ℝ] E :=
    { toFun := fun a ↦ op u • a
      map_add' := fun a b ↦ smul_add (op u) a b
      map_smul' := fun r a ↦ (real_smul_op_smul r u a).symm
      norm_map' := hnorm_smul }
  have hns : Quaternion.normSq u = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
  have hmul : star u * u = 1 := by
    rw [Quaternion.star_mul_self, hns, Quaternion.coe_one]
  have hiso := f.inner_map_map x (op (star u) • y)
  change ⟪op u • x, op u • (op (star u) • y)⟫_ℝ = ⟪x, op (star u) • y⟫_ℝ at hiso
  rwa [op_smul_op_smul, hmul, MulOpposite.op_one, one_smul] at hiso

/-- The real inner product turns right `ℍ`-scalar multiplication by `q` on the left into right
`ℍ`-scalar multiplication by `star q` on the right. -/
theorem inner_op_smul_left [NormSMulClass ℍᵐᵒᵖ E] (x y : E) (q : ℍ) :
    ⟪op q • x, y⟫_ℝ = ⟪x, op (star q) • y⟫_ℝ := by
  have hq := quaternion_decomp q
  have hstar : star q = (q.re : ℍ) - q.imI • qUnitI - q.imJ • qUnitJ - q.imK • qUnitK := by
    ext <;> simp [qUnitI, qUnitJ, qUnitK]
  have hI : ⟪op qUnitI • x, y⟫_ℝ = ⟪x, op (-qUnitI) • y⟫_ℝ := by
    simpa [star_qUnitI] using inner_op_smul_unit qUnitI norm_qUnitI x y
  have hJ : ⟪op qUnitJ • x, y⟫_ℝ = ⟪x, op (-qUnitJ) • y⟫_ℝ := by
    simpa [star_qUnitJ] using inner_op_smul_unit qUnitJ norm_qUnitJ x y
  have hK : ⟪op qUnitK • x, y⟫_ℝ = ⟪x, op (-qUnitK) • y⟫_ℝ := by
    simpa [star_qUnitK] using inner_op_smul_unit qUnitK norm_qUnitK x y
  have lhs_expand : op q • x =
      q.re • x + q.imI • (op qUnitI • x) + q.imJ • (op qUnitJ • x) +
        q.imK • (op qUnitK • x) := by
    conv_lhs => rw [hq]
    simp only [MulOpposite.op_add, add_smul, MulOpposite.op_smul, smul_assoc, op_coe_real_smul]
  have rhs_expand : op (star q) • y =
      q.re • y + q.imI • (op (-qUnitI) • y) + q.imJ • (op (-qUnitJ) • y) +
        q.imK • (op (-qUnitK) • y) := by
    conv_lhs => rw [hstar]
    simp only [sub_eq_add_neg, MulOpposite.op_add, add_smul, MulOpposite.op_neg,
      MulOpposite.op_smul, smul_assoc, op_coe_real_smul, smul_neg, neg_smul]
  rw [lhs_expand, rhs_expand]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, hI, hJ, hK]

/-- The real inner product turns right `ℍ`-scalar multiplication by `q` on the right into right
`ℍ`-scalar multiplication by `star q` on the left. -/
theorem inner_op_smul_right [NormSMulClass ℍᵐᵒᵖ E] (x y : E) (q : ℍ) :
    ⟪x, op q • y⟫_ℝ = ⟪op (star q) • x, y⟫_ℝ := by
  rw [real_inner_comm, inner_op_smul_left, real_inner_comm]

end RealInnerQuatAction

/-! ### Canonical quaternionic inner product -/

section QuatInner

section QuatInnerBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]

/-- The canonical right-`ℍ`-linear quaternionic inner product on a real inner product space
equipped with a compatible right `ℍ`-action:
`⟪x, y⟫_ℍ = ⟪x, y⟫_ℝ - ⟪x, y·i⟫_ℝ i - ⟪x, y·j⟫_ℝ j - ⟪x, y·k⟫_ℝ k`. -/
@[expose]
noncomputable def quatInner (x y : E) : ℍ :=
  ⟨⟪x, y⟫_ℝ, -⟪x, op qUnitI • y⟫_ℝ, -⟪x, op qUnitJ • y⟫_ℝ, -⟪x, op qUnitK • y⟫_ℝ⟩

/-- Definitional equation for `PaperLib.InnerProductSpace.quatInner`. -/
theorem quatInner_def (x y : E) :
    quatInner x y =
      ⟨⟪x, y⟫_ℝ, -⟪x, op qUnitI • y⟫_ℝ, -⟪x, op qUnitJ • y⟫_ℝ, -⟪x, op qUnitK • y⟫_ℝ⟩ := rfl

@[simp, grind =]
theorem quatInner_re (x y : E) : (quatInner x y).re = ⟪x, y⟫_ℝ := rfl

@[simp, grind =]
theorem quatInner_imI (x y : E) : (quatInner x y).imI = -⟪x, op qUnitI • y⟫_ℝ := rfl

@[simp, grind =]
theorem quatInner_imJ (x y : E) : (quatInner x y).imJ = -⟪x, op qUnitJ • y⟫_ℝ := rfl

@[simp, grind =]
theorem quatInner_imK (x y : E) : (quatInner x y).imK = -⟪x, op qUnitK • y⟫_ℝ := rfl

@[simp]
theorem quatInner_zero_left (y : E) : quatInner (0 : E) y = 0 := by
  ext <;> simp

@[simp]
theorem quatInner_zero_right (x : E) : quatInner x (0 : E) = 0 := by
  ext <;> simp

@[simp]
theorem quatInner_add_left (x₁ x₂ y : E) :
    quatInner (x₁ + x₂) y = quatInner x₁ y + quatInner x₂ y := by
  ext <;> simp [inner_add_left] <;> ring

@[simp]
theorem quatInner_add_right (x y₁ y₂ : E) :
    quatInner x (y₁ + y₂) = quatInner x y₁ + quatInner x y₂ := by
  ext <;> simp [inner_add_right, smul_add] <;> ring

@[simp]
theorem quatInner_neg_left (x y : E) : quatInner (-x) y = -quatInner x y := by
  ext <;> simp

@[simp]
theorem quatInner_neg_right (x y : E) : quatInner x (-y) = -quatInner x y := by
  ext <;> simp [inner_neg_right]

@[simp]
theorem quatInner_sub_left (x₁ x₂ y : E) :
    quatInner (x₁ - x₂) y = quatInner x₁ y - quatInner x₂ y := by
  rw [sub_eq_add_neg, quatInner_add_left, quatInner_neg_left, ← sub_eq_add_neg]

@[simp]
theorem quatInner_sub_right (x y₁ y₂ : E) :
    quatInner x (y₁ - y₂) = quatInner x y₁ - quatInner x y₂ := by
  rw [sub_eq_add_neg, quatInner_add_right, quatInner_neg_right, ← sub_eq_add_neg]

@[simp]
theorem quatInner_smul_real_left (r : ℝ) (x y : E) :
    quatInner (r • x) y = (r : ℍ) * quatInner x y := by
  ext <;> simp [inner_smul_left]

theorem quatInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → E) (y : E) :
    quatInner (∑ i ∈ s, f i) y = ∑ i ∈ s, quatInner (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem quatInner_sum_right {κ : Type*} (s : Finset κ) (x : E) (g : κ → E) :
    quatInner x (∑ i ∈ s, g i) = ∑ i ∈ s, quatInner x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quatInner_op_qUnitI_right (x y : E) :
    quatInner x (op qUnitI • y) = quatInner x y * qUnitI := by
  ext
  · simp only [quatInner_re, Quaternion.re_mul]
    simp [qUnitI, quatInner_imI]
  · simp only [quatInner_imI, op_smul_op_smul, qUnitI_mul_qUnitI, MulOpposite.op_neg,
      MulOpposite.op_one, neg_smul, one_smul, inner_neg_right, neg_neg, Quaternion.imI_mul]
    simp [qUnitI, quatInner_re]
  · simp only [quatInner_imJ, op_smul_op_smul, qUnitI_mul_qUnitJ, Quaternion.imJ_mul]
    simp [qUnitI, quatInner_imK]
  · simp only [quatInner_imK, op_smul_op_smul, qUnitI_mul_qUnitK, MulOpposite.op_neg,
      neg_smul, inner_neg_right, neg_neg, Quaternion.imK_mul]
    simp [qUnitI, quatInner_imJ]

private lemma quatInner_op_qUnitJ_right (x y : E) :
    quatInner x (op qUnitJ • y) = quatInner x y * qUnitJ := by
  ext
  · simp only [quatInner_re, Quaternion.re_mul]
    simp [qUnitJ, quatInner_imJ]
  · simp only [quatInner_imI, op_smul_op_smul, qUnitJ_mul_qUnitI, MulOpposite.op_neg,
      neg_smul, inner_neg_right, neg_neg, Quaternion.imI_mul]
    simp [qUnitJ, quatInner_imK]
  · simp only [quatInner_imJ, op_smul_op_smul, qUnitJ_mul_qUnitJ, MulOpposite.op_neg,
      MulOpposite.op_one, neg_smul, one_smul, inner_neg_right, neg_neg, Quaternion.imJ_mul]
    simp [qUnitJ, quatInner_re]
  · simp only [quatInner_imK, op_smul_op_smul, qUnitJ_mul_qUnitK, Quaternion.imK_mul]
    simp [qUnitJ, quatInner_imI]

private lemma quatInner_op_qUnitK_right (x y : E) :
    quatInner x (op qUnitK • y) = quatInner x y * qUnitK := by
  ext
  · simp only [quatInner_re, Quaternion.re_mul]
    simp [qUnitK, quatInner_imK]
  · simp only [quatInner_imI, op_smul_op_smul, qUnitK_mul_qUnitI, Quaternion.imI_mul]
    simp [qUnitK, quatInner_imJ]
  · simp only [quatInner_imJ, op_smul_op_smul, qUnitK_mul_qUnitJ, MulOpposite.op_neg,
      neg_smul, inner_neg_right, neg_neg, Quaternion.imJ_mul]
    simp [qUnitK, quatInner_imI]
  · simp only [quatInner_imK, op_smul_op_smul, qUnitK_mul_qUnitK, MulOpposite.op_neg,
      MulOpposite.op_one, neg_smul, one_smul, inner_neg_right, neg_neg, Quaternion.imK_mul]
    simp [qUnitK, quatInner_re]

/-- Continuity of `quatInner` in both arguments simultaneously. -/
theorem continuous_quatInner [NormSMulClass ℍᵐᵒᵖ E] :
    Continuous (fun p : E × E ↦ quatInner p.1 p.2) := by
  have hcont_re : Continuous (fun p : E × E ↦ (quatInner p.1 p.2).re) :=
    continuous_inner.comp (continuous_fst.prodMk continuous_snd)
  have hcont_imI : Continuous (fun p : E × E ↦ (quatInner p.1 p.2).imI) :=
    (continuous_inner.comp (continuous_fst.prodMk
      ((continuous_const_smul (op qUnitI)).comp continuous_snd))).neg
  have hcont_imJ : Continuous (fun p : E × E ↦ (quatInner p.1 p.2).imJ) :=
    (continuous_inner.comp (continuous_fst.prodMk
      ((continuous_const_smul (op qUnitJ)).comp continuous_snd))).neg
  have hcont_imK : Continuous (fun p : E × E ↦ (quatInner p.1 p.2).imK) :=
    (continuous_inner.comp (continuous_fst.prodMk
      ((continuous_const_smul (op qUnitK)).comp continuous_snd))).neg
  have hdecomp : (fun p : E × E ↦ quatInner p.1 p.2) = fun p ↦
      ((quatInner p.1 p.2).re : ℍ) + (quatInner p.1 p.2).imI • qUnitI +
        (quatInner p.1 p.2).imJ • qUnitJ + (quatInner p.1 p.2).imK • qUnitK :=
    funext fun p ↦ quaternion_decomp _
  rw [hdecomp]
  exact (((Quaternion.continuous_coe.comp hcont_re).add
    (hcont_imI.smul continuous_const)).add (hcont_imJ.smul continuous_const)).add
    (hcont_imK.smul continuous_const)

end QuatInnerBasic

section QuatInnerTower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E]

@[simp]
theorem quatInner_smul_real_right (r : ℝ) (x y : E) :
    quatInner x (r • y) = quatInner x y * (r : ℍ) := by
  ext <;> simp only [quatInner_re, quatInner_imI, quatInner_imJ, quatInner_imK,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
    ← real_smul_op_smul, inner_smul_right] <;> ring

/-- Right `ℍ`-linearity of `quatInner` in the second argument:
`⟪x, y · q⟫_ℍ = ⟪x, y⟫_ℍ * q`. -/
@[simp]
theorem quatInner_op_smul_right (x y : E) (q : ℍ) :
    quatInner x (op q • y) = quatInner x y * q := by
  have hq := quaternion_decomp q
  conv_lhs => rw [hq]
  simp only [MulOpposite.op_add, add_smul, MulOpposite.op_smul, smul_assoc, op_coe_real_smul,
    quatInner_add_right, quatInner_smul_real_right, quatInner_op_qUnitI_right,
    quatInner_op_qUnitJ_right, quatInner_op_qUnitK_right]
  conv_rhs => rw [hq]
  simp only [Algebra.smul_def, Quaternion.algebraMap_def, Quaternion.coe_commutes]
  noncomm_ring

end QuatInnerTower

section QuatInnerNormSMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

/-- Hermitian conjugate symmetry: `star (quatInner x y) = quatInner y x`. -/
@[simp, grind =]
theorem star_quatInner (x y : E) : star (quatInner x y) = quatInner y x := by
  ext
  · simp only [Quaternion.re_star, quatInner_re, real_inner_comm]
  · simp only [Quaternion.imI_star, quatInner_imI]
    rw [inner_op_smul_right, star_qUnitI, MulOpposite.op_neg, neg_smul, inner_neg_left,
      real_inner_comm, neg_neg]
  · simp only [Quaternion.imJ_star, quatInner_imJ]
    rw [inner_op_smul_right, star_qUnitJ, MulOpposite.op_neg, neg_smul, inner_neg_left,
      real_inner_comm, neg_neg]
  · simp only [Quaternion.imK_star, quatInner_imK]
    rw [inner_op_smul_right, star_qUnitK, MulOpposite.op_neg, neg_smul, inner_neg_left,
      real_inner_comm, neg_neg]

/-- Self-inner product equals the squared norm coerced to `ℍ`. -/
@[simp, grind =]
theorem quatInner_self (x : E) : quatInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
  have hanti (u : ℍ) (hstar : star u = -u) : ⟪x, op u • x⟫_ℝ = 0 := by
    have h1 : ⟪x, op u • x⟫_ℝ = -⟪x, op u • x⟫_ℝ := by
      calc ⟪x, op u • x⟫_ℝ = ⟪op (star u) • x, x⟫_ℝ := inner_op_smul_right x x u
        _ = ⟪op (-u) • x, x⟫_ℝ := by rw [hstar]
        _ = -⟪op u • x, x⟫_ℝ := by rw [MulOpposite.op_neg, neg_smul, inner_neg_left]
        _ = -⟪x, op u • x⟫_ℝ := by rw [real_inner_comm]
    linarith
  ext
  · simp only [quatInner_re, Quaternion.re_coe, real_inner_self_eq_norm_sq]
  · simp only [quatInner_imI, Quaternion.imI_coe, hanti qUnitI star_qUnitI, neg_zero]
  · simp only [quatInner_imJ, Quaternion.imJ_coe, hanti qUnitJ star_qUnitJ, neg_zero]
  · simp only [quatInner_imK, Quaternion.imK_coe, hanti qUnitK star_qUnitK, neg_zero]

@[grind =]
theorem quatInner_self_re (x : E) : (quatInner x x).re = ‖x‖ ^ 2 := by
  simp only [quatInner_self, Quaternion.re_coe]

theorem quatInner_self_eq_zero_iff (x : E) : quatInner x x = 0 ↔ x = 0 := by
  rw [quatInner_self, ← Quaternion.coe_zero, Quaternion.coe_inj]
  simp

/-- Conjugate left `ℍ`-linearity of `quatInner` in the first argument:
`⟪x · q, y⟫_ℍ = star q * ⟪x, y⟫_ℍ`. -/
@[simp]
theorem quatInner_op_smul_left (x y : E) (q : ℍ) :
    quatInner (op q • x) y = star q * quatInner x y := by
  rw [← star_quatInner y (op q • x), quatInner_op_smul_right, star_mul, star_quatInner]

/-- **Quaternionic Cauchy–Schwarz inequality** (`‖⟪x, y⟫_ℍ‖ ≤ ‖x‖ * ‖y‖`). -/
theorem norm_quatInner_le (x y : E) : ‖quatInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  set q := quatInner x y
  by_cases hq : q = 0
  · rw [hq, norm_zero]
    positivity
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hre : (quatInner x (op (star q) • y)).re = ‖q‖ ^ 2 := by
    rw [quatInner_op_smul_right]
    change (q * star q).re = ‖q‖ ^ 2
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq, Quaternion.re_coe]
  have hcs : ‖q‖ ^ 2 ≤ ‖x‖ * ‖op (star q) • y‖ := by
    rw [← hre, quatInner_re]
    exact (le_abs_self _).trans (abs_real_inner_le_norm x (op (star q) • y))
  have hsmul : ‖op (star q) • y‖ = ‖q‖ * ‖y‖ := by
    rw [norm_smul, MulOpposite.norm_op, norm_star, mul_comm]
  rw [hsmul] at hcs
  have hsq : ‖q‖ * ‖q‖ ≤ (‖x‖ * ‖y‖) * ‖q‖ := by
    calc ‖q‖ * ‖q‖ = ‖q‖ ^ 2 := (sq _).symm
      _ ≤ ‖x‖ * (‖q‖ * ‖y‖) := hcs
      _ = (‖x‖ * ‖y‖) * ‖q‖ := by ring
  exact le_of_mul_le_mul_right hsq hqpos

/-- **Squared quaternionic Cauchy–Schwarz inequality** (`‖⟪x, y⟫_ℍ‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2`). -/
theorem norm_quatInner_sq_le (x y : E) : ‖quatInner x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_quatInner_le x y) 2

theorem norm_quatInner_comm (x y : E) : ‖quatInner x y‖ = ‖quatInner y x‖ := by
  rw [← star_quatInner y x, norm_star]

/-- Continuous real-linear map `y ↦ ⟪x, y⟫_ℍ`. -/
noncomputable def quatInnerCLMRight (x : E) : E →L[ℝ] ℍ where
  toFun y := quatInner x y
  map_add' y₁ y₂ := quatInner_add_right x y₁ y₂
  map_smul' r y := by rw [quatInner_smul_real_right, Quaternion.mul_coe_eq_smul]; rfl
  cont := continuous_quatInner.comp (continuous_const.prodMk continuous_id)

@[simp]
theorem quatInnerCLMRight_apply (x y : E) : quatInnerCLMRight x y = quatInner x y := by rfl

theorem quatInner_hasSum_right {κ : Type*} (x : E) {g : κ → E} {y : E} (hg : HasSum g y) :
    HasSum (fun i ↦ quatInner x (g i)) (quatInner x y) :=
  hg.map (quatInnerCLMRight x) (quatInnerCLMRight x).continuous

theorem quatInner_hasSum_left {κ : Type*} {f : κ → E} {x : E} (hf : HasSum f x) (y : E) :
    HasSum (fun i ↦ quatInner (f i) y) (quatInner x y) := by
  have h := (quatInner_hasSum_right y hf).map (starAddEquiv : ℍ ≃+ ℍ) continuous_star
  rw [starAddEquiv_apply, star_quatInner] at h
  exact h.congr_fun fun i ↦ (star_quatInner y (f i)).symm

theorem quatInner_tsum_right {κ : Type*} (x : E) {g : κ → E} (hg : Summable g) :
    quatInner x (∑' i, g i) = ∑' i, quatInner x (g i) :=
  (quatInner_hasSum_right x hg.hasSum).tsum_eq.symm

theorem quatInner_tsum_left {κ : Type*} {f : κ → E} (hf : Summable f) (y : E) :
    quatInner (∑' i, f i) y = ∑' i, quatInner (f i) y :=
  (quatInner_hasSum_left hf.hasSum y).tsum_eq.symm

end QuatInnerNormSMul

end QuatInner

/-! ### Concrete quaternionic inner products on `ℍ`, `lp`, and `PiLp` -/

section ConcreteModels

/-- On `ℍ` viewed as a right `ℍ`-module, `quatInner p q = star p * q`. -/
@[simp, grind =]
theorem quatInner_quaternion (p q : ℍ) : quatInner p q = star p * q := by
  ext <;> simp [quatInner_def, Quaternion.inner_def, qUnitI, qUnitJ, qUnitK] <;> ring

private lemma hasSum_real_lp_inner {ι : Type*} (p q : lp (fun _ : ι ↦ ℍ) 2) :
    HasSum (fun i ↦ (star (p i) * q i).re) ⟪p, q⟫_ℝ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ι ↦ ℍ) p q
  refine h.congr_fun fun i ↦ ?_
  rw [Quaternion.inner_def]
  simp

/-- On `ℓ²(ι, ℍ)`, the series `∑' i, star (p i) * q i` converges unconditionally to
`quatInner p q`. -/
theorem hasSum_quatInner_lp {ι : Type*} (p q : lp (fun _ : ι ↦ ℍ) 2) :
    HasSum (fun i ↦ star (p i) * q i) (quatInner p q) := by
  have h0 : HasSum (fun i ↦ (star (p i) * q i).re) (quatInner p q).re := by
    rw [quatInner_re]
    exact hasSum_real_lp_inner p q
  have h1 : HasSum (fun i ↦ (star (p i) * q i).imI) (quatInner p q).imI := by
    have h := (hasSum_real_lp_inner p (op qUnitI • q)).neg
    refine h.congr_fun fun i ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, op_smul_eq_mul]
    simp [qUnitI]
    ring
  have h2 : HasSum (fun i ↦ (star (p i) * q i).imJ) (quatInner p q).imJ := by
    have h := (hasSum_real_lp_inner p (op qUnitJ • q)).neg
    refine h.congr_fun fun i ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, op_smul_eq_mul]
    simp [qUnitJ]
    ring
  have h3 : HasSum (fun i ↦ (star (p i) * q i).imK) (quatInner p q).imK := by
    have h := (hasSum_real_lp_inner p (op qUnitK • q)).neg
    refine h.congr_fun fun i ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, op_smul_eq_mul]
    simp [qUnitK]
    ring
  have hre : HasSum (fun i ↦ ((star (p i) * q i).re : ℍ)) ((quatInner p q).re : ℍ) :=
    h0.map (Algebra.linearMap ℝ ℍ) Quaternion.continuous_coe
  have himI : HasSum (fun i ↦ (star (p i) * q i).imI • qUnitI)
      ((quatInner p q).imI • qUnitI) := h1.smul_const qUnitI
  have himJ : HasSum (fun i ↦ (star (p i) * q i).imJ • qUnitJ)
      ((quatInner p q).imJ • qUnitJ) := h2.smul_const qUnitJ
  have himK : HasSum (fun i ↦ (star (p i) * q i).imK • qUnitK)
      ((quatInner p q).imK • qUnitK) := h3.smul_const qUnitK
  have hsum := ((hre.add himI).add himJ).add himK
  have hEq : (fun i ↦ ((star (p i) * q i).re : ℍ) + (star (p i) * q i).imI • qUnitI +
      (star (p i) * q i).imJ • qUnitJ + (star (p i) * q i).imK • qUnitK) =
      fun i ↦ star (p i) * q i := funext fun i ↦ (quaternion_decomp _).symm
  rw [hEq, ← quaternion_decomp (quatInner p q)] at hsum
  exact hsum

/-- On `ℓ²(ι, ℍ)`, `quatInner p q = ∑' i, star (p i) * q i`. -/
theorem quatInner_lp {ι : Type*} (p q : lp (fun _ : ι ↦ ℍ) 2) :
    quatInner p q = ∑' i, star (p i) * q i :=
  (hasSum_quatInner_lp p q).tsum_eq.symm

/-- On `PiLp 2 (fun _ : ι ↦ ℍ)` (`ℍ^ι`), `quatInner p q = ∑ i, star (p i) * q i`. -/
@[simp, grind =]
theorem quatInner_piLp {ι : Type*} [Fintype ι] (p q : PiLp 2 (fun _ : ι ↦ ℍ)) :
    quatInner p q = ∑ i, star (p i) * q i := by
  have hr (x y : PiLp 2 (fun _ : ι ↦ ℍ)) : ⟪x, y⟫_ℝ = ∑ i, (star (x i) * y i).re := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Quaternion.inner_def]
    simp
  have hre : (∑ i : ι, star (p i) * q i).re = ∑ i : ι, (star (p i) * q i).re :=
    map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) _ Finset.univ
  have himI : (∑ i : ι, star (p i) * q i).imI = ∑ i : ι, (star (p i) * q i).imI :=
    map_sum (QuaternionAlgebra.imIₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) _ Finset.univ
  have himJ : (∑ i : ι, star (p i) * q i).imJ = ∑ i : ι, (star (p i) * q i).imJ :=
    map_sum (QuaternionAlgebra.imJₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) _ Finset.univ
  have himK : (∑ i : ι, star (p i) * q i).imK = ∑ i : ι, (star (p i) * q i).imK :=
    map_sum (QuaternionAlgebra.imKₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) _ Finset.univ
  ext
  · rw [quatInner_re, hr, hre]
  · simp only [quatInner_imI, hr, ← Finset.sum_neg_distrib, himI]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -((star (p i) * (op qUnitI • q i)).re) = (star (p i) * q i).imI
    rw [op_smul_eq_mul]
    simp [qUnitI]
    ring
  · simp only [quatInner_imJ, hr, ← Finset.sum_neg_distrib, himJ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -((star (p i) * (op qUnitJ • q i)).re) = (star (p i) * q i).imJ
    rw [op_smul_eq_mul]
    simp [qUnitJ]
    ring
  · simp only [quatInner_imK, hr, ← Finset.sum_neg_distrib, himK]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -((star (p i) * (op qUnitK • q i)).re) = (star (p i) * q i).imK
    rw [op_smul_eq_mul]
    simp [qUnitK]
    ring

/-- Pairing a sequence `x : ℓ²(ι, ℍ)` on the left with the `k`-th standard unit vector
`lp.single 2 k 1` extracts the `k`-th coordinate `x k`. -/
@[simp]
theorem quatInner_lp_single_left {ι : Type*} [DecidableEq ι] (k : ι)
    (x : lp (fun _ : ι ↦ ℍ) 2) :
    quatInner (lp.single 2 k (1 : ℍ)) x = x k := by
  rw [quatInner_lp]
  refine HasSum.tsum_eq ?_
  refine (hasSum_ite_eq k (x k)).congr_fun fun i ↦ ?_
  by_cases hi : i = k <;> simp [hi]

/-- Pairing a sequence `x : ℓ²(ι, ℍ)` on the right with the `k`-th standard unit vector
`lp.single 2 k 1` gives `star (x k)`. -/
@[simp]
theorem quatInner_lp_single_right {ι : Type*} [DecidableEq ι] (k : ι)
    (x : lp (fun _ : ι ↦ ℍ) 2) :
    quatInner x (lp.single 2 k (1 : ℍ)) = star (x k) := by
  rw [← star_quatInner, quatInner_lp_single_left]

end ConcreteModels

/-! ### Axiomatic characterization of right quaternionic inner products -/

section AxiomaticCharacterization

/-- Axiomatic characterization of a right quaternionic inner product `b : H → H → ℍ` on a right
quaternionic vector space `H`. -/
class IsQuatInnerProduct (H : Type*) [AddCommGroup H] [Module ℍᵐᵒᵖ H] (b : H → H → ℍ) : Prop where
  star_symm : ∀ x y, star (b x y) = b y x
  self_re_nonneg : ∀ x, 0 ≤ (b x x).re
  self_im_eq_zero : ∀ x, (b x x).im = 0
  eq_zero_of_self_eq_zero : ∀ x, b x x = 0 → x = 0
  add_right : ∀ x y₁ y₂, b x (y₁ + y₂) = b x y₁ + b x y₂
  op_smul_right : ∀ x y (q : ℍ), b x (op q • y) = b x y * q

theorem isQuatInnerProduct_quatInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] :
    IsQuatInnerProduct E quatInner where
  star_symm := star_quatInner
  self_re_nonneg x := by simp only [quatInner_self_re, sq_nonneg]
  self_im_eq_zero x := by simp only [quatInner_self, Quaternion.im_coe]
  eq_zero_of_self_eq_zero x := (quatInner_self_eq_zero_iff x).mp
  add_right := quatInner_add_right
  op_smul_right := quatInner_op_smul_right

namespace IsQuatInnerProduct

variable {H : Type*} [AddCommGroup H] [Module ℍᵐᵒᵖ H] [Module ℝ H] [IsScalarTower ℝ ℍᵐᵒᵖ H]
  {b : H → H → ℍ} (hb : IsQuatInnerProduct H b)

/-- Real inner product space core induced by any axiomatic right quaternionic inner product `b`,
with `⟪x, y⟫_ℝ = (b x y).re`. -/
@[expose, instance_reducible]
noncomputable def toRealInnerProductCore : _root_.InnerProductSpace.Core ℝ H where
  inner x y := (b x y).re
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial, ← hb.star_symm y x, Quaternion.re_star]
  re_inner_nonneg x := hb.self_re_nonneg x
  definite x hx := by
    apply hb.eq_zero_of_self_eq_zero x
    have him : (b x x).im = 0 := hb.self_im_eq_zero x
    have hI : (b x x).imI = 0 := congrArg QuaternionAlgebra.imI him
    have hJ : (b x x).imJ = 0 := congrArg QuaternionAlgebra.imJ him
    have hK : (b x x).imK = 0 := congrArg QuaternionAlgebra.imK him
    ext <;> simp [hx, hI, hJ, hK]
  add_left x y z := by
    have hsym (u v : H) : (b u v).re = (b v u).re := by
      rw [← hb.star_symm v u, Quaternion.re_star]
    rw [hsym (x + y) z, hb.add_right, Quaternion.re_add, hsym z x, hsym z y]
  smul_left x y r := by
    have hsym (u v : H) : (b u v).re = (b v u).re := by
      rw [← hb.star_symm v u, Quaternion.re_star]
    have hr : r • x = op (r : ℍ) • x := by
      rw [← algebraMap_smul ℍᵐᵒᵖ r x]
      rfl
    rw [hsym (r • x) y, hr, hb.op_smul_right, Quaternion.re_mul]
    simp only [Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
      mul_zero, sub_zero, hsym y x, starRingEnd_apply, star_trivial, mul_comm]

theorem real_norm_op_smul_of_core (q : ℍ) (x : H) :
    let _instN : NormedAddCommGroup H := hb.toRealInnerProductCore.toNormedAddCommGroup
    ‖op q • x‖ = ‖q‖ * ‖x‖ := by
  intro _instN
  let _instI : _root_.InnerProductSpace ℝ H :=
    _root_.InnerProductSpace.ofCore hb.toRealInnerProductCore.toCore
  have hsq : ‖op q • x‖ ^ 2 = (‖q‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
    have hbb : b (op q • x) (op q • x) = star q * b x x * q := by
      rw [hb.op_smul_right, ← hb.star_symm x (op q • x), hb.op_smul_right, star_mul,
        hb.star_symm]
    have him : (b x x).im = 0 := hb.self_im_eq_zero x
    have hI : (b x x).imI = 0 := congrArg QuaternionAlgebra.imI him
    have hJ : (b x x).imJ = 0 := congrArg QuaternionAlgebra.imJ him
    have hK : (b x x).imK = 0 := congrArg QuaternionAlgebra.imK him
    have hcoe : b x x = ((b x x).re : ℍ) := by
      ext <;> simp [hI, hJ, hK]
    have hmul : star q * b x x * q = (((b x x).re * Quaternion.normSq q : ℝ) : ℍ) := by
      rw [hcoe, mul_assoc, Quaternion.coe_commutes (b x x).re q, ← mul_assoc,
        Quaternion.star_mul_self]
      ext <;> simp [mul_comm]
    have hxsq : (b x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℝ) x).symm
    change (b (op q • x) (op q • x)).re = (‖q‖ * ‖x‖) ^ 2
    rw [hbb, hmul, Quaternion.re_coe, hxsq, Quaternion.normSq_eq_norm_mul_self]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The canonical `quatInner` computed from the real Hilbert structure induced by `b` recovers `b`
uniquely. -/
theorem quatInner_toRealInnerProductSpace (x y : H) :
    let _instN : NormedAddCommGroup H := hb.toRealInnerProductCore.toNormedAddCommGroup
    let _instI : _root_.InnerProductSpace ℝ H :=
      _root_.InnerProductSpace.ofCore hb.toRealInnerProductCore.toCore
    let _instNS : NormSMulClass ℍᵐᵒᵖ H :=
      { norm_smul := fun r z ↦ hb.real_norm_op_smul_of_core r.unop z }
    quatInner x y = b x y := by
  intro _instN _instI _instNS
  ext
  · rfl
  · change -(b x (op qUnitI • y)).re = (b x y).imI
    rw [hb.op_smul_right]
    simp [qUnitI]
  · change -(b x (op qUnitJ • y)).re = (b x y).imJ
    rw [hb.op_smul_right]
    simp [qUnitJ]
  · change -(b x (op qUnitK • y)).re = (b x y).imK
    rw [hb.op_smul_right]
    simp [qUnitK]

end IsQuatInnerProduct

end AxiomaticCharacterization

/-! ### Orthogonality and quaternionic Hilbert bases -/

section OrthogonalityAndBasis

section OrthogonalityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]

/-- A subset `N ⊆ E` is quaternionic-orthonormal if every element has unit norm and distinct
elements have zero quaternionic inner product. -/
def IsQuatOrthonormal (N : Set E) : Prop :=
  (∀ z ∈ N, ‖z‖ = 1) ∧ ∀ z₁ ∈ N, ∀ z₂ ∈ N, z₁ ≠ z₂ → quatInner z₁ z₂ = 0

theorem isQuatOrthonormal_def (N : Set E) :
    IsQuatOrthonormal N =
      ((∀ z ∈ N, ‖z‖ = 1) ∧ ∀ z₁ ∈ N, ∀ z₂ ∈ N, z₁ ≠ z₂ → quatInner z₁ z₂ = 0) := by rfl

@[grind =]
theorem isQuatOrthonormal_iff {N : Set E} :
    IsQuatOrthonormal N ↔
      (∀ z ∈ N, ‖z‖ = 1) ∧ ∀ z₁ ∈ N, ∀ z₂ ∈ N, z₁ ≠ z₂ → quatInner z₁ z₂ = 0 := Iff.rfl

/-- A subset `N ⊆ E` is a quaternionic Hilbert basis if it is quaternionic-orthonormal and its
right `ℍ`-linear span is dense in `E`. -/
def IsQuatHilbertBasis (N : Set E) : Prop :=
  IsQuatOrthonormal N ∧ Dense (Submodule.span ℍᵐᵒᵖ N : Set E)

theorem isQuatHilbertBasis_def (N : Set E) :
    IsQuatHilbertBasis N = (IsQuatOrthonormal N ∧ Dense (Submodule.span ℍᵐᵒᵖ N : Set E)) := by rfl

@[grind =]
theorem isQuatHilbertBasis_iff {N : Set E} :
    IsQuatHilbertBasis N ↔ IsQuatOrthonormal N ∧ Dense (Submodule.span ℍᵐᵒᵖ N : Set E) := Iff.rfl

end OrthogonalityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

/-- The quaternionic orthogonal complement `S^⊥` of a subset `S ⊆ E` as a right
`ℍ`-submodule. -/
def quatOrthogonal (S : Set E) : Submodule ℍᵐᵒᵖ E where
  carrier := {x : E | ∀ y ∈ S, quatInner x y = 0}
  zero_mem' y _ := quatInner_zero_left y
  add_mem' ha hb y hy := by rw [quatInner_add_left, ha y hy, hb y hy, add_zero]
  smul_mem' q x hx y hy := by
    rw [← MulOpposite.op_unop q, quatInner_op_smul_left, hx y hy, mul_zero]

@[grind =]
theorem mem_quatOrthogonal_iff {S : Set E} {x : E} :
    x ∈ quatOrthogonal S ↔ ∀ y ∈ S, quatInner x y = 0 := Iff.rfl

theorem isClosed_quatOrthogonal (S : Set E) : IsClosed (quatOrthogonal S : Set E) := by
  have heq : (quatOrthogonal S : Set E) = ⋂ y ∈ S, {x : E | quatInner x y = 0} := by
    ext x
    simp [mem_quatOrthogonal_iff]
  rw [heq]
  exact isClosed_biInter fun y _ ↦
    isClosed_eq (continuous_quatInner.comp (continuous_id.prodMk continuous_const)) continuous_const

theorem quatOrthogonal_span_eq (S : Set E) :
    quatOrthogonal (Submodule.span ℍᵐᵒᵖ S : Set E) = quatOrthogonal S := by
  ext x
  simp only [mem_quatOrthogonal_iff, SetLike.mem_coe]
  refine ⟨fun hx y hy ↦ hx y (Submodule.subset_span hy), fun hx y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem u hu => exact hx u hu
  | zero => exact quatInner_zero_right x
  | add u v _ _ hu hv => rw [quatInner_add_right, hu, hv, add_zero]
  | smul q u _ hu => rw [← MulOpposite.op_unop q, quatInner_op_smul_right, hu, zero_mul]

/-- For a right `ℍ`-submodule `M`, its quaternionic orthogonal complement coincides as a set
with the real orthogonal complement `(M.restrictScalars ℝ)ᗮ`. -/
theorem quatOrthogonal_submodule_eq_orthogonal (M : Submodule ℍᵐᵒᵖ E) :
    (quatOrthogonal (M : Set E) : Set E) = ((M.restrictScalars ℝ)ᗮ : Set E) := by
  ext x
  simp only [SetLike.mem_coe, mem_quatOrthogonal_iff, Submodule.mem_orthogonal,
    Submodule.restrictScalars_mem]
  refine ⟨fun hx y hy ↦ by rw [real_inner_comm, ← quatInner_re, hx y hy, Quaternion.re_zero],
    fun hx y hy ↦ ?_⟩
  have hre : ⟪x, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx y hy
  have hi : ⟪x, op qUnitI • y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx _ (M.smul_mem _ hy)
  have hj : ⟪x, op qUnitJ • y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx _ (M.smul_mem _ hy)
  have hk : ⟪x, op qUnitK • y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx _ (M.smul_mem _ hy)
  ext <;> simp [hre, hi, hj, hk]

theorem quatOrthogonal_eq_bot_iff_dense_span [CompleteSpace E] (S : Set E) :
    quatOrthogonal S = ⊥ ↔ Dense (Submodule.span ℍᵐᵒᵖ S : Set E) := by
  let K : Submodule ℝ E := (Submodule.span ℍᵐᵒᵖ S).restrictScalars ℝ
  have h1 : quatOrthogonal S = ⊥ ↔ Kᗮ = ⊥ := by
    rw [← quatOrthogonal_span_eq, SetLike.ext'_iff, quatOrthogonal_submodule_eq_orthogonal,
      Submodule.bot_coe, ← (Submodule.bot_coe (R := ℝ) (M := E)), ← SetLike.ext'_iff]
  change quatOrthogonal S = ⊥ ↔ Dense (K : Set E)
  rw [h1, Submodule.dense_iff_topologicalClosure_eq_top (s := K)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← K.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
  · rw [← K.triorthogonal_eq_orthogonal, K.orthogonal_orthogonal_eq_closure, h,
      Submodule.top_orthogonal_eq_bot]

private def basisQuatUnit : Fin 4 → ℍ
  | 0 => 1
  | 1 => qUnitI
  | 2 => qUnitJ
  | 3 => qUnitK

private lemma inner_basisQuatUnit {u v : Fin 4} :
    (star (basisQuatUnit u) * basisQuatUnit v).re = if u = v then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [basisQuatUnit, qUnitI, qUnitJ, qUnitK]

private def realExpand (z : E) (u : Fin 4) : E :=
  op (basisQuatUnit u) • z

private lemma orthonormal_realExpand {N : Set E} (hN : IsQuatOrthonormal N) :
    Orthonormal ℝ (fun p : N × Fin 4 ↦ realExpand (p.1 : E) p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨⟨z₁, hz₁⟩, u₁⟩ ⟨⟨z₂, hz₂⟩, u₂⟩
  have hid : ⟪realExpand z₁ u₁, realExpand z₂ u₂⟫_ℝ =
      (star (basisQuatUnit u₁) * quatInner z₁ z₂ * basisQuatUnit u₂).re := by
    simp only [realExpand, ← quatInner_re, quatInner_op_smul_left, quatInner_op_smul_right]
  rw [hid]
  by_cases hzz : z₁ = z₂
  · subst hzz
    have hnorm : quatInner z₁ z₁ = 1 := by simp [quatInner_self, hN.1 z₁ hz₁]
    rw [hnorm, mul_one, inner_basisQuatUnit]
    by_cases hu : u₁ = u₂
    · simp [hu]
    · simp [hu, Prod.ext_iff]
  · have hq : quatInner z₁ z₂ = 0 := hN.2 z₁ hz₁ z₂ hz₂ hzz
    rw [hq, mul_zero, zero_mul, Quaternion.re_zero]
    have hne : ((⟨z₁, hz₁⟩ : N), u₁) ≠ ((⟨z₂, hz₂⟩ : N), u₂) :=
      fun h ↦ hzz (congrArg (fun t ↦ (t.1 : E)) h)
    simp [hne]

omit [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] in
private lemma sum_realExpand_inner_sq (z x : E) :
    ∑ u : Fin 4, ‖⟪realExpand z u, x⟫_ℝ‖ ^ 2 = ‖quatInner x z‖ ^ 2 := by
  rw [Fin.sum_univ_four, real_inner_comm x (realExpand z 0),
    real_inner_comm x (realExpand z 1), real_inner_comm x (realExpand z 2),
    real_inner_comm x (realExpand z 3)]
  simp only [realExpand, basisQuatUnit, MulOpposite.op_one, one_smul, Real.norm_eq_abs, sq_abs]
  rw [norm_eq_sqrt_real_inner, Real.sq_sqrt real_inner_self_nonneg,
    Quaternion.inner_self, Quaternion.normSq_def']
  simp [quatInner_re, quatInner_imI, quatInner_imJ, quatInner_imK]

private lemma sum_realExpand_inner_smul (z y : E) :
    ∑ u : Fin 4, ⟪realExpand z u, y⟫_ℝ • realExpand z u = op (quatInner z y) • z := by
  rw [Fin.sum_univ_four]
  simp only [realExpand, basisQuatUnit, MulOpposite.op_one, one_smul]
  have h1 : ⟪op qUnitI • z, y⟫_ℝ = (quatInner z y).imI := by
    rw [inner_op_smul_left, star_qUnitI, MulOpposite.op_neg, neg_smul, inner_neg_right,
      quatInner_imI]
  have h2 : ⟪op qUnitJ • z, y⟫_ℝ = (quatInner z y).imJ := by
    rw [inner_op_smul_left, star_qUnitJ, MulOpposite.op_neg, neg_smul, inner_neg_right,
      quatInner_imJ]
  have h3 : ⟪op qUnitK • z, y⟫_ℝ = (quatInner z y).imK := by
    rw [inner_op_smul_left, star_qUnitK, MulOpposite.op_neg, neg_smul, inner_neg_right,
      quatInner_imK]
  have h0 : ⟪z, y⟫_ℝ = (quatInner z y).re := (quatInner_re z y).symm
  rw [h0, h1, h2, h3]
  conv_rhs => rw [quaternion_decomp (quatInner z y)]
  simp only [MulOpposite.op_add, add_smul, MulOpposite.op_smul, smul_assoc, op_coe_real_smul]

/-- **Quaternionic Bessel's inequality (summability)**: for any quaternionic-orthonormal set `N`,
`z ↦ ‖quatInner x z‖ ^ 2` is summable. -/
theorem IsQuatOrthonormal.summable_norm_quatInner_sq {N : Set E} (hN : IsQuatOrthonormal N)
    (x : E) : Summable (fun z : N ↦ ‖quatInner x (z : E)‖ ^ 2) := by
  refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  have hreal := (orthonormal_realExpand hN).sum_inner_products_le x (s := s ×ˢ Finset.univ)
  rw [Finset.sum_product] at hreal
  simpa only [sum_realExpand_inner_sq] using hreal

/-- **Quaternionic Bessel's inequality**: `∑' z : N, ‖quatInner x z‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem IsQuatOrthonormal.tsum_norm_quatInner_sq_le {N : Set E} (hN : IsQuatOrthonormal N)
    (x : E) : ∑' z : N, ‖quatInner x (z : E)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine (hN.summable_norm_quatInner_sq x).tsum_le_of_sum_le fun s ↦ ?_
  have hreal := (orthonormal_realExpand hN).sum_inner_products_le x (s := s ×ˢ Finset.univ)
  rw [Finset.sum_product] at hreal
  simpa only [sum_realExpand_inner_sq] using hreal

/-- Absolute convergence of the Parseval cross series `z ↦ quatInner x z * quatInner z y`. -/
theorem IsQuatOrthonormal.summable_norm_quatInner_mul {N : Set E} (hN : IsQuatOrthonormal N)
    (x y : E) : Summable (fun z : N ↦ ‖quatInner x (z : E) * quatInner (z : E) y‖) := by
  have hx := (hN.summable_norm_quatInner_sq x).mul_left (1 / 2 : ℝ)
  have hy := (hN.summable_norm_quatInner_sq y).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) (hx.add hy)
  rw [norm_mul, norm_quatInner_comm (z : E) y]
  have hsq : 0 ≤ (‖quatInner x (z : E)‖ - ‖quatInner y (z : E)‖) ^ 2 := sq_nonneg _
  linarith

/-- **Characterizations of a Quaternionic Hilbert Basis**: for a quaternionic-orthonormal set `N`
in a complete right quaternionic Hilbert space `E`, the Parseval inner-product expansion,
Parseval norm identity, trivial orthogonal complement `N^⊥ = ⊥`, and dense `ℍᵐᵒᵖ`-linear span are
equivalent. -/
theorem IsQuatOrthonormal.isQuatHilbertBasis_tfae [CompleteSpace E] {N : Set E}
    (hN : IsQuatOrthonormal N) :
    [∀ x y : E, HasSum (fun z : N ↦ quatInner x (z : E) * quatInner (z : E) y) (quatInner x y),
      ∀ x : E, HasSum (fun z : N ↦ ‖quatInner x (z : E)‖ ^ 2) (‖x‖ ^ 2),
      quatOrthogonal N = ⊥,
      Dense (Submodule.span ℍᵐᵒᵖ N : Set E)].TFAE := by
  have h4_to_b : Dense (Submodule.span ℍᵐᵒᵖ N : Set E) →
      ∃ b : HilbertBasis (N × Fin 4) ℝ E, ⇑b = fun p : N × Fin 4 ↦ realExpand (p.1 : E) p.2 := by
    intro hdense
    have hle : (Submodule.span ℍᵐᵒᵖ N : Set E) ⊆
        (Submodule.span ℝ (Set.range (fun p : N × Fin 4 ↦ realExpand (p.1 : E) p.2)) : Set E) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        exact Submodule.subset_span ⟨(⟨z, hz⟩, 0), by simp [realExpand, basisQuatUnit]⟩
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul q a _ ha =>
        suffices hinv : ∀ r : ℍ, ∀ w ∈ Submodule.span ℝ (Set.range (fun p : N × Fin 4 ↦
            realExpand (p.1 : E) p.2)), op r • w ∈ Submodule.span ℝ (Set.range
              (fun p : N × Fin 4 ↦ realExpand (p.1 : E) p.2)) from hinv q.unop a ha
        intro r w hw
        induction hw using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨⟨⟨z, hz⟩, j⟩, rfl⟩
          have hmul : op r • realExpand z j = op (basisQuatUnit j * r) • z := by
            simp [realExpand, op_smul_op_smul]
          rw [hmul, quaternion_decomp (basisQuatUnit j * r)]
          simp only [MulOpposite.op_add, add_smul, MulOpposite.op_smul, smul_assoc,
            op_coe_real_smul]
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨z, hz⟩, 0), by
              simp [realExpand, basisQuatUnit]⟩)
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨z, hz⟩, 1), by
              simp [realExpand, basisQuatUnit]⟩)
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨z, hz⟩, 2), by
              simp [realExpand, basisQuatUnit]⟩)
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨z, hz⟩, 3), by
              simp [realExpand, basisQuatUnit]⟩)
        | zero => simp
        | add u v _ _ hu hv => rw [smul_add]; exact Submodule.add_mem _ hu hv
        | smul t u _ hu => rw [← real_smul_op_smul]; exact Submodule.smul_mem _ t hu
    have htop : ⊤ ≤ (Submodule.span ℝ (Set.range (fun p : N × Fin 4 ↦
        realExpand (p.1 : E) p.2))).topologicalClosure := by
      rw [top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
      exact hdense.mono hle
    exact ⟨HilbertBasis.mk (orthonormal_realExpand hN) htop, HilbertBasis.coe_mk _ _⟩
  tfae_have 1 → 2 := fun h x ↦ by
    have hre : HasSum (fun z : N ↦ (quatInner x (z : E) * quatInner (z : E) x).re)
        (quatInner x x).re :=
      (h x x).map (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)).toAddMonoidHom
        Quaternion.continuous_re
    rw [quatInner_self_re] at hre
    refine hre.congr_fun fun z ↦ ?_
    rw [← star_quatInner x (z : E), Quaternion.self_mul_star, Quaternion.re_coe,
      Quaternion.normSq_eq_norm_mul_self, ← sq]
  tfae_have 2 → 3 := fun h ↦ by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxsum := h x
    have h0 : HasSum (fun _ : N ↦ (0 : ℝ)) (‖x‖ ^ 2) := hxsum.congr_fun fun z ↦ by
      simp [mem_quatOrthogonal_iff.mp hx (z : E) z.2]
    have hsq : ‖x‖ ^ 2 = 0 := h0.unique hasSum_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  tfae_have 3 ↔ 4 := quatOrthogonal_eq_bot_iff_dense_span N
  tfae_have 4 → 2 := fun hdense x ↦ by
    obtain ⟨b, hb⟩ := h4_to_b hdense
    have hsum : HasSum (fun p : N × Fin 4 ↦ ‖⟪realExpand (p.1 : E) p.2, x⟫_ℝ‖ ^ 2) (‖x‖ ^ 2) := by
      have h := b.hasSum_inner_mul_inner x x
      simp only [hb, real_inner_self_eq_norm_sq] at h
      refine h.congr_fun fun p ↦ ?_
      rw [real_inner_comm x (realExpand (p.1 : E) p.2), ← sq, Real.norm_eq_abs, sq_abs]
    exact (hsum.prod_fiberwise (fun z ↦ hasSum_fintype _)).congr_fun fun z ↦
      (sum_realExpand_inner_sq (z : E) x).symm
  tfae_have 2 → 1 := fun h x y ↦ by
    have horth : quatOrthogonal N = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h0 : HasSum (fun _ : N ↦ (0 : ℝ)) (‖w‖ ^ 2) := (h w).congr_fun fun z ↦ by
        simp [mem_quatOrthogonal_iff.mp hw (z : E) z.2]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0.unique hasSum_zero))
    have hdense : Dense (Submodule.span ℍᵐᵒᵖ N : Set E) :=
      (quatOrthogonal_eq_bot_iff_dense_span N).mp horth
    obtain ⟨b, hb⟩ := h4_to_b hdense
    have hrep : HasSum (fun p : N × Fin 4 ↦
        ⟪realExpand (p.1 : E) p.2, y⟫_ℝ • realExpand (p.1 : E) p.2) y := by
      simpa only [b.repr_apply_apply, hb] using b.hasSum_repr y
    have hsum_vec : HasSum (fun z : N ↦ op (quatInner (z : E) y) • (z : E)) y :=
      (hrep.prod_fiberwise (fun z ↦ hasSum_fintype _)).congr_fun fun z ↦
        (sum_realExpand_inner_smul (z : E) y).symm
    simpa only [quatInner_op_smul_right] using quatInner_hasSum_right x hsum_vec
  tfae_finish

/-- **Existence of a Quaternionic Hilbert Basis**: every complete right quaternionic Hilbert space
admits a quaternionic Hilbert basis (via Zorn's lemma). -/
theorem exists_isQuatHilbertBasis [CompleteSpace E] :
    ∃ N : Set E, IsQuatHilbertBasis N := by
  let S : Set (Set E) := {N : Set E | IsQuatOrthonormal N}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch _
    refine ⟨⋃₀ c, ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases Set.mem_sUnion.mp hz with ⟨N, hNc, hzN⟩
      exact (hcS hNc).1 z hzN
    · rcases Set.mem_sUnion.mp hz₁ with ⟨N₁, hN₁c, hz₁N₁⟩
      rcases Set.mem_sUnion.mp hz₂ with ⟨N₂, hN₂c, hz₂N₂⟩
      rcases hch.total hN₁c hN₂c with hsub | hsub
      · exact (hcS hN₂c).2 z₁ (hsub hz₁N₁) z₂ hz₂N₂ hne
      · exact (hcS hN₁c).2 z₁ hz₁N₁ z₂ (hsub hz₂N₂) hne
  have hempty : (∅ : Set E) ∈ S := ⟨fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  obtain ⟨N, _, hN_max⟩ := zorn_subset_nonempty S hchain ∅ hempty
  have hNor : IsQuatOrthonormal N := hN_max.prop
  refine ⟨N, hNor, ?_⟩
  rw [← quatOrthogonal_eq_bot_iff_dense_span, Submodule.eq_bot_iff]
  intro w hw
  by_contra hw0
  let u : E := (‖w‖⁻¹) • w
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hw0
  have hu_orth : ∀ z ∈ N, quatInner u z = 0 := fun z hz ↦ by
    simp only [u, quatInner_smul_real_left, mem_quatOrthogonal_iff.mp hw z hz, mul_zero]
  have hNu : IsQuatOrthonormal (insert u N) := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
    · rcases hz with rfl | hzN
      · exact hu_norm
      · exact hNor.1 z hzN
    · rcases hz₁ with rfl | hz₁N <;> rcases hz₂ with rfl | hz₂N
      · exact (hne rfl).elim
      · exact hu_orth z₂ hz₂N
      · rw [← star_quatInner, hu_orth z₁ hz₁N, star_zero]
      · exact hNor.2 z₁ hz₁N z₂ hz₂N hne
  have hsub : insert u N ⊆ N := hN_max.le_of_ge hNu (Set.subset_insert u N)
  have huN : u ∈ N := hsub (Set.mem_insert u N)
  have huu : quatInner u u = 0 := hu_orth u huN
  have hu_zero : u = 0 := (quatInner_self_eq_zero_iff u).mp huu
  have hnorm0 : (1 : ℝ) = 0 := by simpa [hu_zero] using hu_norm.symm
  exact one_ne_zero hnorm0

/-- The standard orthonormal basis `{lp.single 2 i 1 | i : ι}` of `lp (fun _ : ι ↦ ℍ) 2`. -/
noncomputable def lpBasis (ι : Type*) [DecidableEq ι] : Set (lp (fun _ : ι ↦ ℍ) 2) :=
  Set.range (fun i : ι ↦ lp.single (E := fun _ : ι ↦ ℍ) 2 i (1 : ℍ))

theorem isQuatHilbertBasis_lpBasis (ι : Type*) [DecidableEq ι] :
    IsQuatHilbertBasis (lpBasis ι) := by
  have hnorm : ∀ i : ι, ‖lp.single (E := fun _ : ι ↦ ℍ) 2 i (1 : ℍ)‖ = 1 := fun i ↦ by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have horth : IsQuatOrthonormal (lpBasis ι) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hnorm i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun h ↦
        hne (congrArg (fun k ↦ lp.single (E := fun _ : ι ↦ ℍ) 2 k (1 : ℍ)) h)
      simp [hij.symm]
  refine ⟨horth, ?_⟩
  rw [← quatOrthogonal_eq_bot_iff_dense_span, Submodule.eq_bot_iff]
  intro x hx
  refine lp.ext (funext fun i ↦ ?_)
  have hstar : star (x i) = 0 := by
    rw [← quatInner_lp_single_right i x]
    exact mem_quatOrthogonal_iff.mp hx _ ⟨i, rfl⟩
  exact star_eq_zero.mp hstar

end OrthogonalityAndBasis

end PaperLib.InnerProductSpace
