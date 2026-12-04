module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.NormaloidOperator.Basic

import TauCeti.Analysis.Fourier.Hardy.Toeplitz

/-!
# Cohyponormal Operators, Reducing Adjoint Eigenspaces, and Complex-Symmetric Rigidity

Bounded linear operators `T` on a complete inner product space whose adjoint `T.adjoint` is
hyponormal (`ContinuousLinearMap.IsCohyponormal`), together with Loewner and norm
characterizations, normality equivalence alongside hyponormality, scalar and scalar-shift
stability, adjoint-kernel inclusions and reducing adjoint eigenspaces, unitary conjugation
invariance, collapse to normality under complex symmetry (`IsCSymmetric` and `IsComplexSymmetric`)
for both cohyponormal and hyponormal operators, and concrete separation witnesses on
`WithLp 2 (ℂ × ℂ)` and `TauCeti.HardySpace`.

## Main declarations

- Definition & characterizations: `ContinuousLinearMap.IsCohyponormal`,
  `ContinuousLinearMap.isCohyponormal_def`, `ContinuousLinearMap.isCohyponormal_iff`,
  `ContinuousLinearMap.isCohyponormal_iff_adjoint_isHyponormal`,
  `ContinuousLinearMap.isCohyponormal_iff_norm_le_adjoint`,
  `ContinuousLinearMap.isCohyponormal_iff_loewner`,
  `ContinuousLinearMap.isCohyponormal_adjoint_iff`,
  `ContinuousLinearMap.IsHyponormal.adjoint_isCohyponormal`,
  `ContinuousLinearMap.IsCohyponormal.adjoint_isHyponormal`,
  `IsStarNormal.isCohyponormal`,
  `ContinuousLinearMap.isStarNormal_iff_isHyponormal_and_isCohyponormal`.
- Stability, kernels & reducing eigenspaces: `ContinuousLinearMap.IsCohyponormal.smul`,
  `ContinuousLinearMap.isCohyponormal_sub_smul_iff`,
  `ContinuousLinearMap.isCohyponormal_add_smul_iff`,
  `ContinuousLinearMap.IsCohyponormal.ker_adjoint_le_ker`,
  `ContinuousLinearMap.IsCohyponormal.ker_adjoint_sub_le_ker_sub`,
  `ContinuousLinearMap.IsCohyponormal.apply_eq_smul_of_adjoint_apply_eq_star_smul`,
  `ContinuousLinearMap.IsCohyponormal.isReducing_ker_adjoint_sub`.
- Unitary equivalence & complex-symmetry collapse:
  `ContinuousLinearMap.isCohyponormal_unitaryConj_iff`,
  `ContinuousLinearMap.isHyponormal_unitaryConj_iff`,
  `ContinuousLinearMap.IsCohyponormal.isStarNormal_of_isCSymmetric`,
  `ContinuousLinearMap.IsCohyponormal.isStarNormal_of_isComplexSymmetric`,
  `ContinuousLinearMap.IsHyponormal.isStarNormal_of_isCSymmetric`,
  `ContinuousLinearMap.IsHyponormal.isStarNormal_of_isComplexSymmetric`.
- Separation witnesses: `ContinuousLinearMap.isCohyponormal_reflection2Op`,
  `ContinuousLinearMap.not_isCohyponormal_shift2Op`,
  `ContinuousLinearMap.exists_isCohyponormal_not_isStarNormal`,
  `ContinuousLinearMap.exists_isHyponormal_not_isCohyponormal`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

/-! ### Section 1: Definition and Basic Characterizations -/

section CohyponormalDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded Hilbert-space operator `T` is *cohyponormal* if its adjoint `T.adjoint` is
hyponormal. -/
def IsCohyponormal (T : H →L[𝕜] H) : Prop :=
  T.adjoint.IsHyponormal

/-- Definitional expansion of `ContinuousLinearMap.IsCohyponormal`. -/
theorem isCohyponormal_def (T : H →L[𝕜] H) :
    T.IsCohyponormal = T.adjoint.IsHyponormal :=
  (rfl)

/-- `T` is cohyponormal if and only if `T.adjoint` is hyponormal. -/
theorem isCohyponormal_iff_adjoint_isHyponormal (T : H →L[𝕜] H) :
    T.IsCohyponormal ↔ T.adjoint.IsHyponormal :=
  Iff.rfl

/-- Loewner-order characterization of cohyponormal operators:
`T.IsCohyponormal ↔ T.adjoint * T ≤ T * T.adjoint`. -/
@[simp, grind =]
theorem isCohyponormal_iff (T : H →L[𝕜] H) :
    T.IsCohyponormal ↔ T.adjoint * T ≤ T * T.adjoint := by
  rw [isCohyponormal_iff_adjoint_isHyponormal, isHyponormal_iff, adjoint_adjoint]

/-- Loewner-order characterization of `ContinuousLinearMap.IsCohyponormal`. -/
theorem isCohyponormal_iff_loewner (T : H →L[𝕜] H) :
    T.IsCohyponormal ↔ T.adjoint * T ≤ T * T.adjoint :=
  isCohyponormal_iff T

/-- `T` is cohyponormal if and only if `‖T x‖ ≤ ‖T.adjoint x‖` for every `x : H`. -/
theorem isCohyponormal_iff_norm_le_adjoint (T : H →L[𝕜] H) :
    T.IsCohyponormal ↔ ∀ x : H, ‖T x‖ ≤ ‖T.adjoint x‖ := by
  rw [isCohyponormal_iff_adjoint_isHyponormal, isHyponormal_iff_norm_adjoint_le]
  simp_rw [adjoint_adjoint]

/-- `T.adjoint` is cohyponormal if and only if `T` is hyponormal. -/
theorem isCohyponormal_adjoint_iff (T : H →L[𝕜] H) :
    T.adjoint.IsCohyponormal ↔ T.IsHyponormal := by
  rw [isCohyponormal_iff_adjoint_isHyponormal, adjoint_adjoint]

/-- The adjoint of a hyponormal operator is cohyponormal. -/
theorem IsHyponormal.adjoint_isCohyponormal {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    T.adjoint.IsCohyponormal :=
  (isCohyponormal_adjoint_iff T).mpr hT

/-- The adjoint of a cohyponormal operator is hyponormal. -/
theorem IsCohyponormal.adjoint_isHyponormal {T : H →L[𝕜] H} (hT : T.IsCohyponormal) :
    T.adjoint.IsHyponormal :=
  (isCohyponormal_iff_adjoint_isHyponormal T).mp hT

/-- Every normal operator is cohyponormal. -/
theorem _root_.IsStarNormal.isCohyponormal {T : H →L[𝕜] H} (hT : IsStarNormal T) :
    T.IsCohyponormal := by
  rw [isCohyponormal_iff_norm_le_adjoint]
  intro x
  exact (isStarNormal_iff_norm_eq_adjoint.mp hT x).le

/-- A bounded Hilbert-space operator is normal if and only if it is both hyponormal and
cohyponormal. -/
theorem isStarNormal_iff_isHyponormal_and_isCohyponormal (T : H →L[𝕜] H) :
    IsStarNormal T ↔ T.IsHyponormal ∧ T.IsCohyponormal := by
  refine ⟨fun h ↦ ⟨h.isQuasinormal.isHyponormal, h.isCohyponormal⟩, fun ⟨hh, hc⟩ ↦ ?_⟩
  rw [isStarNormal_iff_norm_eq_adjoint]
  rw [isHyponormal_iff_norm_adjoint_le] at hh
  rw [isCohyponormal_iff_norm_le_adjoint] at hc
  exact fun x ↦ le_antisymm (hc x) (hh x)

end CohyponormalDefs

/-! ### Section 2: Algebraic Stability, Kernel Inclusions, and Reducing Eigenspaces -/

section CohyponormalProperties

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Any scalar multiple `c • T` of a cohyponormal operator `T` is cohyponormal. -/
theorem IsCohyponormal.smul {T : H →L[𝕜] H} (c : 𝕜) (hT : T.IsCohyponormal) :
    (c • T).IsCohyponormal := by
  rw [isCohyponormal_iff_norm_le_adjoint] at hT ⊢
  intro x
  have hadj : (c • T).adjoint = star c • T.adjoint := by
    change star (c • T) = star c • star T
    exact star_smul c T
  rw [hadj, smul_apply, smul_apply, norm_smul, norm_smul, norm_star]
  exact mul_le_mul_of_nonneg_left (hT x) (norm_nonneg c)

/-- Shifting a bounded operator by a scalar multiple of the identity preserves cohyponormality. -/
theorem isCohyponormal_sub_smul_iff (T : H →L[𝕜] H) (c : 𝕜) :
    (T - c • (1 : H →L[𝕜] H)).IsCohyponormal ↔ T.IsCohyponormal := by
  have hadj : (T - c • (1 : H →L[𝕜] H)).adjoint = T.adjoint - star c • (1 : H →L[𝕜] H) := by
    change star (T - c • (1 : H →L[𝕜] H)) = star T - star c • 1
    simp [star_sub, star_smul]
  have hcomm : (T - c • (1 : H →L[𝕜] H)) * (T - c • (1 : H →L[𝕜] H)).adjoint -
      (T - c • (1 : H →L[𝕜] H)).adjoint * (T - c • (1 : H →L[𝕜] H)) =
      T * T.adjoint - T.adjoint * T := by
    rw [hadj]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [isCohyponormal_iff, isCohyponormal_iff, le_def, le_def, hcomm]

/-- Adding a scalar multiple of the identity preserves cohyponormality. -/
theorem isCohyponormal_add_smul_iff (T : H →L[𝕜] H) (c : 𝕜) :
    (T + c • (1 : H →L[𝕜] H)).IsCohyponormal ↔ T.IsCohyponormal := by
  simpa only [neg_smul, sub_neg_eq_add] using isCohyponormal_sub_smul_iff T (-c)

/-- For a cohyponormal operator `T`, `(T.adjoint).ker ≤ T.ker`. -/
theorem IsCohyponormal.ker_adjoint_le_ker {T : H →L[𝕜] H} (hT : T.IsCohyponormal) :
    (T.adjoint).ker ≤ T.ker := by
  intro x hx
  have hx0 : T.adjoint x = 0 := LinearMap.mem_ker.mp hx
  have hle : ‖T x‖ ≤ ‖T.adjoint x‖ := (isCohyponormal_iff_norm_le_adjoint T).mp hT x
  rw [hx0, norm_zero] at hle
  exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hle)

/-- For a cohyponormal operator `T` and any scalar `μ`,
`(T.adjoint - star μ • 1).ker ≤ (T - μ • 1).ker`. -/
theorem IsCohyponormal.ker_adjoint_sub_le_ker_sub {T : H →L[𝕜] H} (hT : T.IsCohyponormal)
    (μ : 𝕜) :
    (T.adjoint - star μ • (1 : H →L[𝕜] H)).ker ≤ (T - μ • (1 : H →L[𝕜] H)).ker := by
  have hsub : (T - μ • (1 : H →L[𝕜] H)).IsCohyponormal :=
    (isCohyponormal_sub_smul_iff T μ).mpr hT
  have hadj : (T - μ • (1 : H →L[𝕜] H)).adjoint = T.adjoint - star μ • (1 : H →L[𝕜] H) := by
    change star (T - μ • (1 : H →L[𝕜] H)) = star T - star μ • 1
    simp [star_sub, star_smul]
  simpa only [hadj] using hsub.ker_adjoint_le_ker

/-- If `T` is cohyponormal and `T.adjoint x = star μ • x`, then `T x = μ • x`. -/
theorem IsCohyponormal.apply_eq_smul_of_adjoint_apply_eq_star_smul {T : H →L[𝕜] H}
    (hT : T.IsCohyponormal) {x : H} {μ : 𝕜} (hx : T.adjoint x = star μ • x) :
    T x = μ • x := by
  have hx' : x ∈ (T.adjoint - star μ • (1 : H →L[𝕜] H)).ker := by
    rw [LinearMap.mem_ker]
    change T.adjoint x - star μ • x = 0
    rw [hx, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hT.ker_adjoint_sub_le_ker_sub μ hx'))

/-- Every eigenspace `(T.adjoint - μ • 1).ker` of the adjoint of a cohyponormal operator `T`
reduces `T`. -/
theorem IsCohyponormal.isReducing_ker_adjoint_sub {T : H →L[𝕜] H} (hT : T.IsCohyponormal)
    (μ : 𝕜) :
    ((T.adjoint - μ • (1 : H →L[𝕜] H)).ker).IsReducing (T : Module.End 𝕜 H) := by
  have : CompleteSpace (T.adjoint - μ • (1 : H →L[𝕜] H)).ker :=
    (T.adjoint - μ • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
  refine isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hAx : T.adjoint x = μ • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    have hAx' : T.adjoint x = star (star μ) • x := by rwa [star_star]
    change T x ∈ (T.adjoint - μ • (1 : H →L[𝕜] H)).ker
    rw [hT.apply_eq_smul_of_adjoint_apply_eq_star_smul hAx']
    exact (T.adjoint - μ • (1 : H →L[𝕜] H)).ker.smul_mem (star μ) hx
  · have hAx : T.adjoint x = μ • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    change T.adjoint x ∈ (T.adjoint - μ • (1 : H →L[𝕜] H)).ker
    rw [hAx]
    exact (T.adjoint - μ • (1 : H →L[𝕜] H)).ker.smul_mem μ hx

end CohyponormalProperties

/-! ### Section 3: Unitary Invariance and Complex-Symmetric Normality Collapse -/

section ComplexUnitary

open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply)
open PaperLib.ContinuousLinearMap (adjoint_unitaryConj)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Unitary conjugation `unitaryConj U` preserves cohyponormality. -/
theorem isCohyponormal_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    (unitaryConj U T).IsCohyponormal ↔ T.IsCohyponormal := by
  rw [isCohyponormal_iff_norm_le_adjoint, isCohyponormal_iff_norm_le_adjoint]
  constructor
  · intro h x
    have hy := h (U x)
    rw [adjoint_unitaryConj, unitaryConj_apply, unitaryConj_apply, U.symm_apply_apply,
      U.norm_map, U.norm_map] at hy
    exact hy
  · intro h y
    rw [adjoint_unitaryConj, unitaryConj_apply, unitaryConj_apply, U.norm_map, U.norm_map]
    exact h (U.symm y)

/-- Unitary conjugation `unitaryConj U` preserves hyponormality. -/
theorem isHyponormal_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    (unitaryConj U T).IsHyponormal ↔ T.IsHyponormal := by
  rw [← isCohyponormal_adjoint_iff, ← isCohyponormal_adjoint_iff, adjoint_unitaryConj]
  exact isCohyponormal_unitaryConj_iff U T.adjoint

end ComplexUnitary

section ComplexSymmetricRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every $C$-symmetric cohyponormal operator on a complete complex Hilbert space is normal. -/
theorem IsCohyponormal.isStarNormal_of_isCSymmetric {T : H →L[ℂ] H} (hT : T.IsCohyponormal)
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : PaperLib.InnerProductSpace.IsConjugation C)
    (hCT : PaperLib.ContinuousLinearMap.IsCSymmetric C T) :
    IsStarNormal T := by
  rw [isStarNormal_iff_norm_eq_adjoint]
  rw [isCohyponormal_iff_norm_le_adjoint] at hT
  intro x
  refine le_antisymm (hT x) ?_
  calc ‖T.adjoint x‖ = ‖T.adjoint (C (C x))‖ := by rw [hC.apply_apply]
    _ = ‖T (C x)‖ := (hCT.norm_apply_eq (C x)).symm
    _ ≤ ‖T.adjoint (C x)‖ := hT (C x)
    _ = ‖T x‖ := (hCT.norm_apply_eq x).symm

/-- Every complex symmetric cohyponormal operator on a complete complex Hilbert space is
normal. -/
theorem IsCohyponormal.isStarNormal_of_isComplexSymmetric {T : H →L[ℂ] H}
    (hT : T.IsCohyponormal) (hCS : PaperLib.ContinuousLinearMap.IsComplexSymmetric T) :
    IsStarNormal T := by
  obtain ⟨C, hC, hCT⟩ := PaperLib.ContinuousLinearMap.isComplexSymmetric_iff.mp hCS
  exact hT.isStarNormal_of_isCSymmetric hC hCT

/-- Every $C$-symmetric hyponormal operator on a complete complex Hilbert space is normal. -/
theorem IsHyponormal.isStarNormal_of_isCSymmetric {T : H →L[ℂ] H} (hT : T.IsHyponormal)
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : PaperLib.InnerProductSpace.IsConjugation C)
    (hCT : PaperLib.ContinuousLinearMap.IsCSymmetric C T) :
    IsStarNormal T := by
  rw [isStarNormal_iff_norm_eq_adjoint]
  rw [isHyponormal_iff_norm_adjoint_le] at hT
  intro x
  refine le_antisymm ?_ (hT x)
  calc ‖T x‖ = ‖T.adjoint (C x)‖ := hCT.norm_apply_eq x
    _ ≤ ‖T (C x)‖ := hT (C x)
    _ = ‖T.adjoint (C (C x))‖ := hCT.norm_apply_eq (C x)
    _ = ‖T.adjoint x‖ := by rw [hC.apply_apply]

/-- Every complex symmetric hyponormal operator on a complete complex Hilbert space is
normal. -/
theorem IsHyponormal.isStarNormal_of_isComplexSymmetric {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) (hCS : PaperLib.ContinuousLinearMap.IsComplexSymmetric T) :
    IsStarNormal T := by
  obtain ⟨C, hC, hCT⟩ := PaperLib.ContinuousLinearMap.isComplexSymmetric_iff.mp hCS
  exact hT.isStarNormal_of_isCSymmetric hC hCT

end ComplexSymmetricRigidity

/-! ### Section 4: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `reflection2Op` on `WithLp 2 (ℂ × ℂ)` is cohyponormal (positive witness). -/
theorem isCohyponormal_reflection2Op : reflection2Op.IsCohyponormal :=
  isSymmetryOperator_reflection2Op.1.isStarNormal.isCohyponormal

/-- `shift2Op` on `WithLp 2 (ℂ × ℂ)` is not cohyponormal (negative witness). -/
theorem not_isCohyponormal_shift2Op : ¬ shift2Op.IsCohyponormal := by
  intro h
  let e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
  let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
  have hSe2 : shift2Op e2 = e1 := WithLp.ofLp_injective 2 (by simp [shift2Op_apply, e1, e2])
  have hadj : shift2Op.adjoint e2 = 0 := ext_inner_right ℂ fun y ↦ by
    rw [adjoint_inner_left, WithLp.prod_inner_apply]
    simp [shift2Op_apply, e2]
  have hle := (isCohyponormal_iff_norm_le_adjoint shift2Op).mp h e2
  rw [hSe2, hadj, norm_zero] at hle
  have he1_sq : ‖e1‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [e1]
  nlinarith [norm_nonneg e1]

section HardyShiftWitnesses

open TauCeti

private lemma isometry_toeplitz_one :
    Isometry (toeplitz (fourierLp (T := 1) ∞ 1)) := by
  simpa using isometry_toeplitz_fourierLp_natCast 1

private lemma adjoint_toeplitz_one_hardyBasis_zero :
    (toeplitz (fourierLp (T := 1) ∞ 1)).adjoint (hardyBasis 0) = 0 := by
  apply hardyBasis.repr.injective
  ext n
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
    adjoint_inner_right, toeplitz_fourierLp_one_hardyBasis]
  exact (orthonormal_iff_ite.mp hardyBasis.orthonormal (n + 1) 0).trans
    (ite_eq_right (Nat.succ_ne_zero n))

private lemma isHyponormal_toeplitz_one_witness :
    (toeplitz (fourierLp (T := 1) ∞ 1)).IsHyponormal := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (fourierLp (T := 1) ∞ 1)
  have hS_iso : Isometry S := isometry_toeplitz_one
  let hS_li : HardySpace →ₗᵢ[ℂ] HardySpace :=
    ⟨S.toLinearMap, fun x ↦ hS_iso.norm_map_of_map_zero (map_zero S) x⟩
  have hStS : S.adjoint * S = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y : HardySpace ↦ ?_
    change ⟪S.adjoint (S x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [adjoint_inner_left]
    exact hS_li.inner_map_map x y
  exact ((isQuasinormal_iff S).mpr (by rw [hStS]; exact Commute.one_right S)).isHyponormal

private lemma isCohyponormal_adjoint_toeplitz_one :
    (toeplitz (fourierLp (T := 1) ∞ 1)).adjoint.IsCohyponormal :=
  isHyponormal_toeplitz_one_witness.adjoint_isCohyponormal

private lemma not_isCohyponormal_toeplitz_one :
    ¬ (toeplitz (fourierLp (T := 1) ∞ 1)).IsCohyponormal := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (fourierLp (T := 1) ∞ 1)
  intro h
  have hle := (isCohyponormal_iff_norm_le_adjoint S).mp h (hardyBasis 0)
  rw [toeplitz_fourierLp_one_hardyBasis, adjoint_toeplitz_one_hardyBasis_zero, norm_zero,
    hardyBasis.orthonormal.1 1] at hle
  norm_num at hle

private lemma not_isStarNormal_adjoint_toeplitz_one :
    ¬ IsStarNormal (toeplitz (fourierLp (T := 1) ∞ 1)).adjoint := by
  intro hN
  exact not_isCohyponormal_toeplitz_one
    ((isCohyponormal_iff_adjoint_isHyponormal _).mpr hN.isQuasinormal.isHyponormal)

/-- Separation witness: there exists a cohyponormal operator on a complete complex Hilbert space
that is not normal (witnessed by the backward shift `(toeplitz (fourierLp (T := 1) ∞ 1)).adjoint`
on `TauCeti.HardySpace`). -/
theorem exists_isCohyponormal_not_isStarNormal :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), T.IsCohyponormal ∧ ¬ IsStarNormal T :=
  ⟨HardySpace, inferInstance, inferInstance, inferInstance,
    (toeplitz (fourierLp (T := 1) ∞ 1)).adjoint,
    isCohyponormal_adjoint_toeplitz_one, not_isStarNormal_adjoint_toeplitz_one⟩

/-- Separation witness: there exists a hyponormal operator on a complete complex Hilbert space
that is not cohyponormal (witnessed by the forward shift `toeplitz (fourierLp (T := 1) ∞ 1)` on
`TauCeti.HardySpace`). -/
theorem exists_isHyponormal_not_isCohyponormal :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), T.IsHyponormal ∧ ¬ T.IsCohyponormal :=
  ⟨HardySpace, inferInstance, inferInstance, inferInstance,
    toeplitz (fourierLp (T := 1) ∞ 1),
    isHyponormal_toeplitz_one_witness, not_isCohyponormal_toeplitz_one⟩

end HardyShiftWitnesses

end Witnesses

end ContinuousLinearMap
