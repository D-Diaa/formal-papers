module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.NoncommutativeGeometry.FredholmModule.Basic

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Even Fredholm Module Chiral Index Pairing

For an even Fredholm module `M : TauCeti.EvenFredholmModule A H` and a self-adjoint projection
`e : A`, the chiral projections `Q_{e,±} = π(e) P_±` project onto orthogonal closed subspaces
`H_{e,±}` and the positive chiral compression `F_{e,+} : H_{e,+} →L[ℂ] H_{e,-}` is Fredholm with
integer index `M.indexPairing e`, invariant under unitary conjugation and graded relatively compact
perturbations, and additive on orthogonal projections. Non-vacuity is witnessed by
`TauCeti.unilateralShiftEvenFredholmModule` (`indexPairing 1 = 1 ≠ 0` vs `indexPairing 0 = 0`).

## Main declarations

* `TauCeti.EvenFredholmModule.posProj`, `TauCeti.EvenFredholmModule.negProj`,
  `TauCeti.EvenFredholmModule.projPos`, `TauCeti.EvenFredholmModule.projNeg`
* `TauCeti.EvenFredholmModule.chiralSubspacePos`, `TauCeti.EvenFredholmModule.chiralSubspaceNeg`,
  `TauCeti.EvenFredholmModule.chiralCompressionPos`,
  `TauCeti.EvenFredholmModule.chiralCompressionNeg`, `TauCeti.EvenFredholmModule.indexPairing`
* `TauCeti.EvenFredholmModule.isFredholm_chiralCompressionPos`,
  `TauCeti.EvenFredholmModule.indexPairing_eq_finrank_ker_sub`,
  `TauCeti.EvenFredholmModule.indexPairing_conj`,
  `TauCeti.EvenFredholmModule.indexPairing_perturb`, `TauCeti.EvenFredholmModule.indexPairing_add`
* `TauCeti.unilateralShiftEvenFredholmModule`,
  `TauCeti.indexPairing_unilateralShiftEvenFredholmModule_one`,
  `TauCeti.exists_evenFredholmModule_indexPairing_ne_zero`
-/

public section
noncomputable section

open ContinuousLinearMap
open scoped lp InnerProductSpace

namespace TauCeti
namespace EvenFredholmModule

section Basic
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def flipGrading (M : EvenFredholmModule A H) : EvenFredholmModule A H :=
  { M with
    grading := -M.grading, isSelfAdjoint_grading := M.isSelfAdjoint_grading.neg
    grading_mul_grading := by rw [neg_mul_neg, M.grading_mul_grading]
    commute_grading_rep := fun a ↦ (M.commute_grading_rep a).neg_left
    grading_mul_operator := by rw [neg_mul, mul_neg, M.grading_mul_operator] }

/-- The positive chiral grading projection `P_+ = (1 / 2) (1 + γ)`. -/
def posProj (M : EvenFredholmModule A H) : H →L[ℂ] H := (2⁻¹ : ℂ) • (1 + M.grading)

/-- Definitional formula `M.posProj = (2⁻¹ : ℂ) • (1 + M.grading)`. -/
theorem posProj_def (M : EvenFredholmModule A H) : M.posProj = (2⁻¹ : ℂ) • (1 + M.grading) := by
  rw [posProj]

/-- Pointwise formula `M.posProj ξ = (2⁻¹ : ℂ) • (ξ + M.grading ξ)`. -/
@[simp, grind =] theorem posProj_apply (M : EvenFredholmModule A H) (ξ : H) :
    M.posProj ξ = (2⁻¹ : ℂ) • (ξ + M.grading ξ) := by simp [posProj]

/-- The negative chiral grading projection `P_- = (1 / 2) (1 - γ)`. -/
def negProj (M : EvenFredholmModule A H) : H →L[ℂ] H := (2⁻¹ : ℂ) • (1 - M.grading)

/-- Definitional formula `M.negProj = (2⁻¹ : ℂ) • (1 - M.grading)`. -/
theorem negProj_def (M : EvenFredholmModule A H) : M.negProj = (2⁻¹ : ℂ) • (1 - M.grading) := by
  rw [negProj]

/-- Pointwise formula `M.negProj ξ = (2⁻¹ : ℂ) • (ξ - M.grading ξ)`. -/
@[simp, grind =] theorem negProj_apply (M : EvenFredholmModule A H) (ξ : H) :
    M.negProj ξ = (2⁻¹ : ℂ) • (ξ - M.grading ξ) := by simp [negProj]

private theorem posProj_flipGrading (M : EvenFredholmModule A H) :
    M.flipGrading.posProj = M.negProj := by rw [posProj, negProj, flipGrading, sub_eq_add_neg]

private theorem negProj_flipGrading (M : EvenFredholmModule A H) :
    M.flipGrading.negProj = M.posProj := by rw [posProj, negProj, flipGrading, sub_neg_eq_add]

/-- The positive chiral projection `Q_{e,+} = π(e) P_+` at `e : A`. -/
def projPos (M : EvenFredholmModule A H) (e : A) : H →L[ℂ] H := M.rep e * M.posProj

/-- Definitional formula `M.projPos e = M.rep e * M.posProj`. -/
theorem projPos_def (M : EvenFredholmModule A H) (e : A) : M.projPos e = M.rep e * M.posProj := by
  rw [projPos]

/-- Pointwise formula `M.projPos e ξ = M.rep e (M.posProj ξ)`. -/
@[simp, grind =] theorem projPos_apply (M : EvenFredholmModule A H) (e : A) (ξ : H) :
    M.projPos e ξ = M.rep e (M.posProj ξ) := by rw [projPos]; rfl

/-- The negative chiral projection `Q_{e,-} = π(e) P_-` at `e : A`. -/
def projNeg (M : EvenFredholmModule A H) (e : A) : H →L[ℂ] H := M.rep e * M.negProj

/-- Definitional formula `M.projNeg e = M.rep e * M.negProj`. -/
theorem projNeg_def (M : EvenFredholmModule A H) (e : A) : M.projNeg e = M.rep e * M.negProj := by
  rw [projNeg]

/-- Pointwise formula `M.projNeg e ξ = M.rep e (M.negProj ξ)`. -/
@[simp, grind =] theorem projNeg_apply (M : EvenFredholmModule A H) (e : A) (ξ : H) :
    M.projNeg e ξ = M.rep e (M.negProj ξ) := by rw [projNeg]; rfl

private theorem projPos_flipGrading (M : EvenFredholmModule A H) (e : A) :
    M.flipGrading.projPos e = M.projNeg e := by
  rw [projPos, projNeg, posProj_flipGrading, flipGrading]

private theorem projNeg_flipGrading (M : EvenFredholmModule A H) (e : A) :
    M.flipGrading.projNeg e = M.projPos e := by
  rw [projPos, projNeg, negProj_flipGrading, flipGrading]

/-- The positive chiral subspace `H_{e,+} = range Q_{e,+}` at `e : A`. -/
def chiralSubspacePos (M : EvenFredholmModule A H) (e : A) : Submodule ℂ H :=
  LinearMap.range (M.projPos e : H →ₗ[ℂ] H)

/-- Definitional equality identifying `M.chiralSubspacePos e` with the range of `M.projPos e`. -/
theorem chiralSubspacePos_def (M : EvenFredholmModule A H) (e : A) :
    M.chiralSubspacePos e = LinearMap.range (M.projPos e : H →ₗ[ℂ] H) := by rw [chiralSubspacePos]

/-- Membership characterization for `M.chiralSubspacePos e`: `ξ` belongs to the positive chiral
subspace iff it lies in the range of `M.projPos e`. -/
@[grind =] theorem mem_chiralSubspacePos_iff (M : EvenFredholmModule A H) (e : A) (ξ : H) :
    ξ ∈ M.chiralSubspacePos e ↔ ∃ x : H, M.projPos e x = ξ := by
  rw [chiralSubspacePos]; exact LinearMap.mem_range

/-- The negative chiral subspace `H_{e,-} = range Q_{e,-}` at `e : A`. -/
def chiralSubspaceNeg (M : EvenFredholmModule A H) (e : A) : Submodule ℂ H :=
  LinearMap.range (M.projNeg e : H →ₗ[ℂ] H)

/-- Definitional equality identifying `M.chiralSubspaceNeg e` with the range of `M.projNeg e`. -/
theorem chiralSubspaceNeg_def (M : EvenFredholmModule A H) (e : A) :
    M.chiralSubspaceNeg e = LinearMap.range (M.projNeg e : H →ₗ[ℂ] H) := by rw [chiralSubspaceNeg]

/-- Membership characterization for `M.chiralSubspaceNeg e`: `η` belongs to the negative chiral
subspace iff it lies in the range of `M.projNeg e`. -/
@[grind =] theorem mem_chiralSubspaceNeg_iff (M : EvenFredholmModule A H) (e : A) (η : H) :
    η ∈ M.chiralSubspaceNeg e ↔ ∃ x : H, M.projNeg e x = η := by
  rw [chiralSubspaceNeg]; exact LinearMap.mem_range

/-- The positive chiral compression `F_{e,+} : H_{e,+} →L[ℂ] H_{e,-}` sending `ξ ↦ Q_{e,-}(F ξ)`. -/
def chiralCompressionPos (M : EvenFredholmModule A H) (e : A) :
    M.chiralSubspacePos e →L[ℂ] M.chiralSubspaceNeg e :=
  (M.projNeg e ∘L M.operator ∘L (M.chiralSubspacePos e).subtypeL).codRestrict
    (M.chiralSubspaceNeg e) fun ξ ↦ (M.mem_chiralSubspaceNeg_iff e _).2 ⟨M.operator ξ, rfl⟩

/-- Definitional formula for the positive chiral compression `M.chiralCompressionPos e` as a
codomain-restricted composition. -/
theorem chiralCompressionPos_def (M : EvenFredholmModule A H) (e : A) :
    M.chiralCompressionPos e =
      (M.projNeg e ∘L M.operator ∘L (M.chiralSubspacePos e).subtypeL).codRestrict
        (M.chiralSubspaceNeg e)
        (fun ξ ↦ (M.mem_chiralSubspaceNeg_iff e _).2 ⟨M.operator ξ, rfl⟩) := by
  rw [chiralCompressionPos]

/-- Ambient Hilbert-space value of `M.chiralCompressionPos e ξ`:
`(M.chiralCompressionPos e ξ : H) = M.projNeg e (M.operator ξ)`. -/
@[simp, grind =] theorem coe_chiralCompressionPos_apply (M : EvenFredholmModule A H) (e : A)
    (ξ : M.chiralSubspacePos e) :
    (M.chiralCompressionPos e ξ : H) = M.projNeg e (M.operator ξ) := by
  rw [chiralCompressionPos]; rfl

/-- The negative chiral compression `F_{e,-} : H_{e,-} →L[ℂ] H_{e,+}` sending `η ↦ Q_{e,+}(F η)`. -/
def chiralCompressionNeg (M : EvenFredholmModule A H) (e : A) :
    M.chiralSubspaceNeg e →L[ℂ] M.chiralSubspacePos e :=
  (M.projPos e ∘L M.operator ∘L (M.chiralSubspaceNeg e).subtypeL).codRestrict
    (M.chiralSubspacePos e) fun η ↦ (M.mem_chiralSubspacePos_iff e _).2 ⟨M.operator η, rfl⟩

/-- Definitional formula for the negative chiral compression `M.chiralCompressionNeg e` as a
codomain-restricted composition. -/
theorem chiralCompressionNeg_def (M : EvenFredholmModule A H) (e : A) :
    M.chiralCompressionNeg e =
      (M.projPos e ∘L M.operator ∘L (M.chiralSubspaceNeg e).subtypeL).codRestrict
        (M.chiralSubspacePos e)
        (fun η ↦ (M.mem_chiralSubspacePos_iff e _).2 ⟨M.operator η, rfl⟩) := by
  rw [chiralCompressionNeg]

/-- Ambient Hilbert-space value of `M.chiralCompressionNeg e η`:
`(M.chiralCompressionNeg e η : H) = M.projPos e (M.operator η)`. -/
@[simp, grind =] theorem coe_chiralCompressionNeg_apply (M : EvenFredholmModule A H) (e : A)
    (η : M.chiralSubspaceNeg e) :
    (M.chiralCompressionNeg e η : H) = M.projPos e (M.operator η) := by
  rw [chiralCompressionNeg]; rfl

/-- The **even Fredholm index pairing** `⟨[M], [e]⟩ = ind(F_{e,+}) ∈ ℤ`. -/
def indexPairing (M : EvenFredholmModule A H) (e : A) : ℤ := (M.chiralCompressionPos e).index

/-- Definitional equality `M.indexPairing e = (M.chiralCompressionPos e).index`. -/
theorem indexPairing_def (M : EvenFredholmModule A H) (e : A) :
    M.indexPairing e = (M.chiralCompressionPos e).index := by rw [indexPairing]

/-- The positive and negative chiral grading projections sum to the identity: `P_+ + P_- = 1`. -/
@[simp] theorem posProj_add_negProj (M : EvenFredholmModule A H) : M.posProj + M.negProj = 1 := by
  rw [posProj, negProj, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : H →L[ℂ] H), smul_smul]
  norm_num

/-- `P_+` is a self-adjoint projection (`P_+⋆ = P_+ = P_+²`). -/
theorem isStarProjection_posProj (M : EvenFredholmModule A H) : IsStarProjection M.posProj := by
  rw [isStarProjection_iff', posProj]; refine ⟨?_, ?_⟩
  · rw [smul_mul_smul_comm]
    have hmul : (1 + M.grading) * (1 + M.grading) = (2 : ℂ) • (1 + M.grading) := by
      calc (1 + M.grading) * (1 + M.grading)
          = 1 + M.grading + M.grading + M.grading * M.grading := by noncomm_ring
        _ = (2 : ℂ) • (1 + M.grading) := by rw [M.grading_mul_grading, two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · rw [star_smul, star_inv₀, Complex.star_def, map_ofNat, star_add, star_one, M.star_grading]

/-- `P_-` is a self-adjoint projection (`P_-⋆ = P_- = P_-²`). -/
theorem isStarProjection_negProj (M : EvenFredholmModule A H) : IsStarProjection M.negProj :=
  M.posProj_flipGrading ▸ M.flipGrading.isStarProjection_posProj

/-- The positive and negative chiral grading projections are orthogonal: `P_+ P_- = 0`. -/
@[simp] theorem posProj_mul_negProj (M : EvenFredholmModule A H) : M.posProj * M.negProj = 0 := by
  rw [eq_sub_of_add_eq' M.posProj_add_negProj]; exact M.isStarProjection_posProj.mul_one_sub_self

/-- The negative and positive chiral grading projections are orthogonal: `P_- P_+ = 0`. -/
@[simp] theorem negProj_mul_posProj (M : EvenFredholmModule A H) : M.negProj * M.posProj = 0 := by
  rw [← M.posProj_flipGrading, ← M.negProj_flipGrading]; exact M.flipGrading.posProj_mul_negProj

private theorem operator_mul_posProj (M : EvenFredholmModule A H) :
    M.operator * M.posProj = M.negProj * M.operator := by
  have hFγ : M.operator * M.grading = -(M.grading * M.operator) := by
    rw [M.grading_mul_operator, neg_neg]
  rw [posProj, negProj, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, mul_one, one_mul, hFγ,
    sub_eq_add_neg]

private theorem commute_rep_posProj (M : EvenFredholmModule A H) (a : A) :
    Commute (M.rep a) M.posProj := by
  rw [posProj]
  exact ((Commute.one_right (M.rep a)).add_right (M.commute_grading_rep a).symm).smul_right _

private theorem commute_rep_negProj (M : EvenFredholmModule A H) (a : A) :
    Commute (M.rep a) M.negProj := by
  rw [← M.posProj_flipGrading]; exact M.flipGrading.commute_rep_posProj a

/-- When `e` is a self-adjoint projection in `A`, `Q_{e,+}` is a self-adjoint projection on `H`. -/
theorem isStarProjection_projPos (M : EvenFredholmModule A H) {e : A} (he : IsStarProjection e) :
    IsStarProjection (M.projPos e) :=
  (he.map M.rep).mul M.isStarProjection_posProj (M.commute_rep_posProj e)

/-- When `e` is a self-adjoint projection in `A`, `Q_{e,-}` is a self-adjoint projection on `H`. -/
theorem isStarProjection_projNeg (M : EvenFredholmModule A H) {e : A} (he : IsStarProjection e) :
    IsStarProjection (M.projNeg e) :=
  M.projPos_flipGrading e ▸ M.flipGrading.isStarProjection_projPos he

/-- `Q_{e,+} Q_{f,-} = 0` for all `e, f : A`. -/
@[simp] theorem projPos_mul_projNeg (M : EvenFredholmModule A H) (e f : A) :
    M.projPos e * M.projNeg f = 0 := by
  rw [projPos, projNeg]
  calc M.rep e * M.posProj * (M.rep f * M.negProj)
      = M.rep e * (M.posProj * M.rep f) * M.negProj := by noncomm_ring
    _ = M.rep e * M.rep f * (M.posProj * M.negProj) := by
        rw [(M.commute_rep_posProj f).symm.eq]; noncomm_ring
    _ = 0 := by rw [M.posProj_mul_negProj, mul_zero]

/-- `Q_{e,-} Q_{f,+} = 0` for all `e, f : A`. -/
@[simp] theorem projNeg_mul_projPos (M : EvenFredholmModule A H) (e f : A) :
    M.projNeg e * M.projPos f = 0 := by
  rw [← M.projPos_flipGrading, ← M.projNeg_flipGrading]; exact M.flipGrading.projPos_mul_projNeg e f

/-- For a self-adjoint projection `e : A`, `H_{e,+}` is closed in `H`. -/
theorem isClosed_chiralSubspacePos (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) : IsClosed (M.chiralSubspacePos e : Set H) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (M.isStarProjection_projPos he).isIdempotentElem

/-- For a self-adjoint projection `e : A`, `H_{e,-}` is closed in `H`. -/
theorem isClosed_chiralSubspaceNeg (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) : IsClosed (M.chiralSubspaceNeg e : Set H) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (M.isStarProjection_projNeg he).isIdempotentElem

/-- For a self-adjoint projection `e : A`, `M.chiralSubspacePos e` is a complete Hilbert
subspace. -/
theorem completeSpace_chiralSubspacePos (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) : CompleteSpace (M.chiralSubspacePos e) :=
  (M.isClosed_chiralSubspacePos he).completeSpace_coe

/-- For a self-adjoint projection `e : A`, `M.chiralSubspaceNeg e` is a complete Hilbert
subspace. -/
theorem completeSpace_chiralSubspaceNeg (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) : CompleteSpace (M.chiralSubspaceNeg e) :=
  (M.isClosed_chiralSubspaceNeg he).completeSpace_coe

private theorem projPos_apply_mem (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) (ξ : M.chiralSubspacePos e) : M.projPos e ξ = ξ :=
  (M.isStarProjection_projPos he).isIdempotentElem.apply_coe_range ⟨ξ, ξ.2⟩

private theorem projNeg_apply_mem (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) (η : M.chiralSubspaceNeg e) : M.projNeg e η = η :=
  (M.isStarProjection_projNeg he).isIdempotentElem.apply_coe_range ⟨η, η.2⟩

/-- **Adjointness of chiral compressions**: `(F_{e,+})† = F_{e,-}`. -/
theorem adjoint_chiralCompressionPos (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) [CompleteSpace (M.chiralSubspacePos e)]
    [CompleteSpace (M.chiralSubspaceNeg e)] :
    adjoint (M.chiralCompressionPos e) = M.chiralCompressionNeg e := by
  refine ((eq_adjoint_iff (M.chiralCompressionNeg e)
    (M.chiralCompressionPos e)).2 fun η ξ ↦ ?_).symm
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_chiralCompressionNeg_apply,
    coe_chiralCompressionPos_apply]
  have hpa := (M.isStarProjection_projPos he).isSelfAdjoint.adjoint_eq
  have hna := (M.isStarProjection_projNeg he).isSelfAdjoint.adjoint_eq
  have hoa := M.isSelfAdjoint_operator.adjoint_eq
  calc ⟪M.projPos e (M.operator η), (ξ : H)⟫_ℂ
      = ⟪M.operator η, M.projPos e ξ⟫_ℂ := by rw [← hpa, adjoint_inner_left, hpa]
    _ = ⟪(η : H), M.operator ξ⟫_ℂ := by
        rw [M.projPos_apply_mem he ξ, ← hoa, adjoint_inner_left, hoa]
    _ = ⟪M.projNeg e η, M.operator ξ⟫_ℂ := by nth_rw 1 [← M.projNeg_apply_mem he η]
    _ = ⟪(η : H), M.projNeg e (M.operator ξ)⟫_ℂ := by rw [← hna, adjoint_inner_left, hna]

/-- **Left parametrix modulo compact operators**: `F_{e,-} ∘L F_{e,+} - 1` is compact on
`H_{e,+}`. -/
theorem isCompactOperator_chiralCompressionNeg_comp_pos_sub_one
    (M : EvenFredholmModule A H) {e : A} (he : IsStarProjection e) :
    IsCompactOperator (M.chiralCompressionNeg e ∘L M.chiralCompressionPos e - 1 :
      M.chiralSubspacePos e →L[ℂ] M.chiralSubspacePos e) := by
  set F := M.operator; set R := M.rep e; set Q₁ := M.projPos e; set Q₂ := M.projNeg e
  set Kamb := Q₁ * (F * R - R * F) * F * Q₁ + Q₁ * ((F * F - 1) * R) * Q₁
  have hKamb : IsCompactOperator Kamb :=
    (((M.isCompactOperator_commutator e).mul_left _).mul_right _).mul_right _ |>.add
      (((M.isCompactOperator_mul_self_sub_one_mul e).mul_left _).mul_right _)
  have hR := (he.map M.rep).isIdempotentElem.eq
  have hQ₁R : Q₁ * R = Q₁ := by
    simp only [Q₁, R, projPos_def]; rw [mul_assoc, ← (M.commute_rep_posProj e).eq, ← mul_assoc, hR]
  have hRQ₁ : R * Q₁ = Q₁ := by simp only [Q₁, R, projPos_def]; rw [← mul_assoc, hR]
  have hid : Q₁ * F * Q₂ * F * Q₁ = Q₁ + Kamb := by
    calc Q₁ * F * Q₂ * F * Q₁
        = Q₁ * F * R * (M.negProj * F) * Q₁ := by simp only [Q₂, R, projNeg_def]; noncomm_ring
      _ = Q₁ * F * R * F * (M.posProj * R) * M.posProj := by
          rw [← M.operator_mul_posProj]; simp only [Q₁, R, F, projPos_def]; noncomm_ring
      _ = Q₁ * F * R * F * Q₁ := by
          rw [(M.commute_rep_posProj e).symm.eq]
          calc Q₁ * F * R * F * (M.rep e * M.posProj) * M.posProj
              = Q₁ * F * R * F * (M.rep e * (M.posProj * M.posProj)) := by noncomm_ring
            _ = Q₁ * F * R * F * Q₁ := by
                rw [M.isStarProjection_posProj.isIdempotentElem.eq, ← projPos_def]
      _ = Q₁ + Kamb := by
          have h1 : Q₁ * F * R * F * Q₁ =
              Q₁ * (F * R - R * F) * F * Q₁ + (Q₁ * R) * F * F * Q₁ := by noncomm_ring
          have h2 : Q₁ * F * F * Q₁ = Q₁ * ((F * F - 1) * R) * Q₁ + Q₁ := by
            calc Q₁ * F * F * Q₁ = Q₁ * (F * F - 1) * (R * Q₁) + Q₁ * Q₁ := by
                  rw [hRQ₁]; noncomm_ring
              _ = Q₁ * ((F * F - 1) * R) * Q₁ + Q₁ := by
                  rw [(M.isStarProjection_projPos he).isIdempotentElem.eq]; noncomm_ring
          rw [h1, hQ₁R, h2]; simp only [Kamb]; abel
  have hmem : ∀ ξ ∈ M.chiralSubspacePos e, Kamb ξ ∈ M.chiralSubspacePos e := fun ξ _ ↦ by
    simp only [Kamb, Q₁, add_apply, mul_apply_eq_comp]
    exact Submodule.add_mem _ ((M.mem_chiralSubspacePos_iff e _).2 ⟨_, rfl⟩)
      ((M.mem_chiralSubspacePos_iff e _).2 ⟨_, rfl⟩)
  have heq : (M.chiralCompressionNeg e ∘L M.chiralCompressionPos e - 1 :
      M.chiralSubspacePos e →L[ℂ] M.chiralSubspacePos e) = Kamb.restrict hmem := by
    ext ξ; rw [sub_apply, comp_apply, Submodule.coe_sub, coe_chiralCompressionNeg_apply,
      coe_chiralCompressionPos_apply, one_apply_eq_self, coe_restrict_apply]
    have hcalc : (Q₁ * F * Q₂ * F * Q₁) ξ = Q₁ ξ + Kamb ξ := congr($hid ξ)
    simp only [Q₁, Q₂, F, mul_apply_eq_comp, M.projPos_apply_mem he ξ] at hcalc
    exact sub_eq_of_eq_add' hcalc
  rw [heq]
  exact IsCompactOperator.restrict (f := (Kamb : H →ₗ[ℂ] H)) hKamb hmem
    (M.isClosed_chiralSubspacePos he)

/-- **Right parametrix modulo compact operators**: `F_{e,+} ∘L F_{e,-} - 1` is compact on
`H_{e,-}`. -/
theorem isCompactOperator_chiralCompressionPos_comp_neg_sub_one
    (M : EvenFredholmModule A H) {e : A} (he : IsStarProjection e) :
    IsCompactOperator (M.chiralCompressionPos e ∘L M.chiralCompressionNeg e - 1 :
      M.chiralSubspaceNeg e →L[ℂ] M.chiralSubspaceNeg e) := by
  have heq : M.flipGrading.chiralSubspacePos e = M.chiralSubspaceNeg e := by
    rw [chiralSubspacePos, chiralSubspaceNeg, projPos_flipGrading]
  let E := (LinearIsometryEquiv.ofEq _ _ heq).toContinuousLinearEquiv
  have hK := M.flipGrading.isCompactOperator_chiralCompressionNeg_comp_pos_sub_one he
  have hconj : (M.chiralCompressionPos e ∘L M.chiralCompressionNeg e - 1 :
      M.chiralSubspaceNeg e →L[ℂ] M.chiralSubspaceNeg e) =
      (E : _ →L[ℂ] _) ∘L ((M.flipGrading.chiralCompressionNeg e ∘L
        M.flipGrading.chiralCompressionPos e - 1) ∘L (E.symm : _ →L[ℂ] _)) := by
    ext η
    have hE (u : M.flipGrading.chiralSubspacePos e) : (E u : H) = u := rfl
    have hEs (v : M.chiralSubspaceNeg e) : (E.symm v : H) = v := rfl
    have hF : M.flipGrading.operator = M.operator := rfl
    rw [sub_apply, comp_apply, Submodule.coe_sub, coe_chiralCompressionPos_apply,
      coe_chiralCompressionNeg_apply, one_apply_eq_self, comp_apply, comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hE, sub_apply, comp_apply,
      Submodule.coe_sub, coe_chiralCompressionNeg_apply, coe_chiralCompressionPos_apply,
      one_apply_eq_self, hEs, projNeg_flipGrading, projPos_flipGrading, hF]
  rw [hconj, coe_comp, coe_comp]; exact (hK.comp_clm _).clm_comp _

/-- **Fredholmness of chiral compression**: `F_{e,+} : H_{e,+} →L[ℂ] H_{e,-}` is Fredholm. -/
theorem isFredholm_chiralCompressionPos (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) : IsFredholm (M.chiralCompressionPos e) := by
  let _ := M.completeSpace_chiralSubspacePos he; let _ := M.completeSpace_chiralSubspaceNeg he
  exact IsFredholm.of_isCompactOperator_comp_sub_one
    (M.isCompactOperator_chiralCompressionNeg_comp_pos_sub_one he)
    (M.isCompactOperator_chiralCompressionPos_comp_neg_sub_one he)

/-- For a self-adjoint projection `e : A`, the kernel of `M.chiralCompressionPos e` is
finite-dimensional over `ℂ`. -/
theorem finiteDimensional_ker_chiralCompressionPos (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) :
    FiniteDimensional ℂ (LinearMap.ker (M.chiralCompressionPos e :
      M.chiralSubspacePos e →ₗ[ℂ] M.chiralSubspaceNeg e)) :=
  (M.isFredholm_chiralCompressionPos he).finite_ker

/-- For a self-adjoint projection `e : A`, the kernel of `M.chiralCompressionNeg e` is
finite-dimensional over `ℂ`. -/
theorem finiteDimensional_ker_chiralCompressionNeg (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) :
    FiniteDimensional ℂ (LinearMap.ker (M.chiralCompressionNeg e :
      M.chiralSubspaceNeg e →ₗ[ℂ] M.chiralSubspacePos e)) := by
  let _ := M.completeSpace_chiralSubspacePos he; let _ := M.completeSpace_chiralSubspaceNeg he
  rw [← M.adjoint_chiralCompressionPos he]
  exact (M.isFredholm_chiralCompressionPos he).adjoint.finite_ker

/-- **Kernel-dimension formula**: `⟨[M], [e]⟩ = dim ker F_{e,+} - dim ker F_{e,-}`. -/
theorem indexPairing_eq_finrank_ker_sub (M : EvenFredholmModule A H) {e : A}
    (he : IsStarProjection e) :
    M.indexPairing e =
      (Module.finrank ℂ (LinearMap.ker (M.chiralCompressionPos e :
        M.chiralSubspacePos e →ₗ[ℂ] M.chiralSubspaceNeg e)) : ℤ) -
      Module.finrank ℂ (LinearMap.ker (M.chiralCompressionNeg e :
        M.chiralSubspaceNeg e →ₗ[ℂ] M.chiralSubspacePos e)) := by
  let _ := M.completeSpace_chiralSubspacePos he; let _ := M.completeSpace_chiralSubspaceNeg he
  have hfred := M.isFredholm_chiralCompressionPos he
  rw [indexPairing_def, index_eq_finrank_sub, LinearEquiv.finrank_eq
    (cokerEquivKerAdjoint (M.chiralCompressionPos e) hfred.isClosed_range).toLinearEquiv,
    M.adjoint_chiralCompressionPos he]

/-- The even index pairing vanishes at `0`. -/
@[simp] theorem indexPairing_zero (M : EvenFredholmModule A H) : M.indexPairing 0 = 0 := by
  have hsub (Q : H →L[ℂ] H) (hQ : Q = 0) : Subsingleton (LinearMap.range (Q : H →ₗ[ℂ] H)) :=
    ⟨fun u v ↦ Subtype.ext (by
      obtain ⟨x, hx⟩ := LinearMap.mem_range.1 u.2; obtain ⟨y, hy⟩ := LinearMap.mem_range.1 v.2
      subst hQ; exact (hx.symm.trans rfl).trans hy)⟩
  have _ : Subsingleton (M.chiralSubspacePos 0) :=
    M.chiralSubspacePos_def 0 ▸ hsub _ (by simp [projPos_def])
  have _ : Subsingleton (M.chiralSubspaceNeg 0) :=
    M.chiralSubspaceNeg_def 0 ▸ hsub _ (by simp [projNeg_def])
  rw [indexPairing_def]
  exact index_eq_zero_of_bijective _
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private noncomputable def conjSubspaceEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') {Q : H →L[ℂ] H}
    {Q' : H' →L[ℂ] H'} (hQ : Q' = U.conjStarAlgEquiv Q) :
    LinearMap.range (Q : H →ₗ[ℂ] H) ≃L[ℂ] LinearMap.range (Q' : H' →ₗ[ℂ] H') :=
  ContinuousLinearEquiv.equivOfInverse
    ((U.toContinuousLinearEquiv.toContinuousLinearMap ∘L Submodule.subtypeL _).codRestrict _
      fun ξ ↦ by
        obtain ⟨x, hx⟩ := LinearMap.mem_range.1 ξ.2
        exact LinearMap.mem_range.2 ⟨U x, by
          change Q' (U x) = U ξ; rw [hQ, ← hx]; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]⟩)
    ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L Submodule.subtypeL _).codRestrict _
      fun η ↦ by
        obtain ⟨y, hy⟩ := LinearMap.mem_range.1 η.2
        refine LinearMap.mem_range.2 ⟨U.symm y, ?_⟩
        have hy' : U.conjStarAlgEquiv Q y = (η : H') := hQ ▸ hy
        simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply] using congr_arg U.symm hy')
    (fun _ ↦ by ext; simp) (fun _ ↦ by ext; simp)

/-- **Unitary conjugation invariance**: `(M.conj U).indexPairing e = M.indexPairing e`. -/
@[simp] theorem indexPairing_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (M : EvenFredholmModule A H) (U : H ≃ₗᵢ[ℂ] H') (e : A) :
    (M.conj U).indexPairing e = M.indexPairing e := by
  have hpos : (M.conj U).projPos e = U.conjStarAlgEquiv (M.projPos e) := by
    simp [projPos, posProj, map_smul, map_add]
  have hneg : (M.conj U).projNeg e = U.conjStarAlgEquiv (M.projNeg e) := by
    simp [projNeg, negProj, map_smul, map_sub]
  let ePos : M.chiralSubspacePos e ≃L[ℂ] (M.conj U).chiralSubspacePos e := conjSubspaceEquiv U hpos
  let eNeg : M.chiralSubspaceNeg e ≃L[ℂ] (M.conj U).chiralSubspaceNeg e := conjSubspaceEquiv U hneg
  have hint : (M.conj U).chiralCompressionPos e =
      (eNeg : _ →L[ℂ] _) ∘L M.chiralCompressionPos e ∘L (ePos.symm : _ →L[ℂ] _) := by
    ext η; rw [coe_chiralCompressionPos_apply, comp_apply, comp_apply]
    change (M.conj U).projNeg e ((M.conj U).operator η) = U (M.projNeg e (M.operator (U.symm η)))
    rw [hneg]; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [indexPairing_def, indexPairing_def, hint, index_equiv_comp, index_comp_equiv]

/-- **Stability under graded relatively compact perturbations.** -/
theorem indexPairing_perturb (M : EvenFredholmModule A H) (K : H →L[ℂ] H)
    (hK : IsSelfAdjoint K) (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading)) {e : A} (he : IsStarProjection e) :
    (M.perturb K hK hKc hγK).indexPairing e = M.indexPairing e := by
  let M' := M.perturb K hK hKc hγK
  let _ := M.completeSpace_chiralSubspacePos he; let _ := M.completeSpace_chiralSubspaceNeg he
  let ePos := (LinearIsometryEquiv.ofEq (M.chiralSubspacePos e) (M'.chiralSubspacePos e)
    (by simp [M', chiralSubspacePos, projPos, posProj])).toContinuousLinearEquiv
  let eNeg := (LinearIsometryEquiv.ofEq (M'.chiralSubspaceNeg e) (M.chiralSubspaceNeg e)
    (by simp [M', chiralSubspaceNeg, projNeg, negProj])).toContinuousLinearEquiv
  have hmem : ∀ ξ ∈ M.chiralSubspacePos e,
      (M.projNeg e * (K * M.rep e)) ξ ∈ M.chiralSubspaceNeg e :=
    fun ξ _ ↦ (M.mem_chiralSubspaceNeg_iff e _).2 ⟨(K * M.rep e) ξ, rfl⟩
  let C : M.chiralSubspacePos e →L[ℂ] M.chiralSubspaceNeg e :=
    (M.projNeg e * (K * M.rep e)).restrict hmem
  have hC : IsCompactOperator C :=
    (((hKc e).mul_left (M.projNeg e)).comp_clm (M.chiralSubspacePos e).subtypeL).codRestrict
      (SetLike.forall.2 hmem) (M.isClosed_chiralSubspaceNeg he)
  have heq : (eNeg : _ →L[ℂ] _) ∘L M'.chiralCompressionPos e ∘L (ePos : _ →L[ℂ] _) =
      M.chiralCompressionPos e + C := by
    ext ξ
    have h1 : M.rep e * M.projPos e = M.projPos e := by
      rw [projPos, ← mul_assoc, (he.map M.rep).isIdempotentElem.eq]
    have hξe : M.rep e ξ = ξ := (congr_arg (M.rep e) (M.projPos_apply_mem he ξ).symm).trans
      ((congr($h1 ξ)).trans (M.projPos_apply_mem he ξ))
    change M'.projNeg e (M'.operator ξ) = M.projNeg e (M.operator ξ) + M.projNeg e (K (M.rep e ξ))
    have hproj : M'.projNeg e = M.projNeg e := by simp [M', projNeg, negProj]
    have hop : M'.operator = M.operator + K := by simp [M']
    rw [hproj, hop, add_apply, map_add, hξe]
  have hidx := congr_arg ContinuousLinearMap.index heq
  rw [index_equiv_comp, index_comp_equiv,
    index_add_of_isCompactOperator (M.isFredholm_chiralCompressionPos he) hC] at hidx
  rwa [indexPairing_def, indexPairing_def]

end Basic

section Additivity
variable {A H : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private noncomputable def orthogonalRangeEquiv {Q Q₁ Q₂ : H →L[ℂ] H} (hQ : Q = Q₁ + Q₂)
    (hQ₁ : IsIdempotentElem Q₁) (hQ₂ : IsIdempotentElem Q₂) (h₁₂ : Q₁ * Q₂ = 0)
    (h₂₁ : Q₂ * Q₁ = 0) :
    LinearMap.range (Q : H →ₗ[ℂ] H) ≃L[ℂ]
      LinearMap.range (Q₁ : H →ₗ[ℂ] H) × LinearMap.range (Q₂ : H →ₗ[ℂ] H) :=
  let S := LinearMap.range (Q : H →ₗ[ℂ] H)
  let S₁ := LinearMap.range (Q₁ : H →ₗ[ℂ] H); let S₂ := LinearMap.range (Q₂ : H →ₗ[ℂ] H)
  have hQidem : IsIdempotentElem Q := by
    rw [hQ, IsIdempotentElem]
    calc (Q₁ + Q₂) * (Q₁ + Q₂) = Q₁ * Q₁ + Q₁ * Q₂ + Q₂ * Q₁ + Q₂ * Q₂ := by noncomm_ring
      _ = Q₁ + Q₂ := by rw [hQ₁.eq, hQ₂.eq, h₁₂, h₂₁]; abel
  ContinuousLinearEquiv.equivOfInverse
    (((Q₁ ∘L S.subtypeL).codRestrict S₁ fun z ↦ LinearMap.mem_range.2 ⟨z, rfl⟩).prod
      ((Q₂ ∘L S.subtypeL).codRestrict S₂ fun z ↦ LinearMap.mem_range.2 ⟨z, rfl⟩))
    (((S₁.subtypeL).coprod S₂.subtypeL).codRestrict S fun pq ↦
      LinearMap.mem_range.2 ⟨(pq.1 : H) + pq.2, by
        change Q ((pq.1 : H) + pq.2) = (pq.1 : H) + pq.2
        rw [hQ, add_apply, map_add, map_add, hQ₁.apply_coe_range pq.1, hQ₂.apply_coe_range pq.2,
          ← hQ₂.apply_coe_range pq.2, ← hQ₁.apply_coe_range pq.1, ← mul_apply_eq_comp,
          ← mul_apply_eq_comp, h₁₂, h₂₁, zero_apply, zero_apply, add_zero, zero_add]⟩)
    (fun z ↦ Subtype.ext (by simpa [hQ, add_apply] using hQidem.apply_coe_range z))
    (fun pq ↦ Prod.ext
      (Subtype.ext (by
        change Q₁ ((pq.1 : H) + pq.2) = pq.1
        rw [map_add, hQ₁.apply_coe_range pq.1, ← hQ₂.apply_coe_range pq.2,
          ← mul_apply_eq_comp, h₁₂, zero_apply, add_zero]))
      (Subtype.ext (by
        change Q₂ ((pq.1 : H) + pq.2) = pq.2
        rw [map_add, hQ₂.apply_coe_range pq.2, ← hQ₁.apply_coe_range pq.1,
          ← mul_apply_eq_comp, h₂₁, zero_apply, zero_add])))

private theorem projPos_orthogonal (M : EvenFredholmModule A H) {a b : A} (hab : a * b = 0) :
    M.projPos a * M.projPos b = 0 := by
  rw [projPos, projPos, ← mul_assoc, mul_assoc (M.rep a), ← (M.commute_rep_posProj b).eq,
    ← mul_assoc, ← map_mul, hab, map_zero, zero_mul, zero_mul]

private theorem projNeg_orthogonal (M : EvenFredholmModule A H) {a b : A} (hab : a * b = 0) :
    M.projNeg a * M.projNeg b = 0 := by
  rw [← M.projPos_flipGrading, ← M.projPos_flipGrading]; exact M.flipGrading.projPos_orthogonal hab

private noncomputable def chiralSubspacePosAddEquiv (M : EvenFredholmModule A H) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    M.chiralSubspacePos (e + f) ≃L[ℂ] M.chiralSubspacePos e × M.chiralSubspacePos f :=
  orthogonalRangeEquiv (by rw [projPos, map_add, add_mul, ← projPos, ← projPos])
    (M.isStarProjection_projPos he).isIdempotentElem
    (M.isStarProjection_projPos hf).isIdempotentElem (M.projPos_orthogonal hef)
    (M.projPos_orthogonal (by
      simpa [he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congr_arg star hef))

private theorem coe_chiralSubspacePosAddEquiv_symm (M : EvenFredholmModule A H) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0)
    (p : M.chiralSubspacePos e × M.chiralSubspacePos f) :
    ((M.chiralSubspacePosAddEquiv he hf hef).symm p : H) = (p.1 : H) + p.2 := rfl

private noncomputable def chiralSubspaceNegAddEquiv (M : EvenFredholmModule A H) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    M.chiralSubspaceNeg (e + f) ≃L[ℂ] M.chiralSubspaceNeg e × M.chiralSubspaceNeg f :=
  orthogonalRangeEquiv (by rw [projNeg, map_add, add_mul, ← projNeg, ← projNeg])
    (M.isStarProjection_projNeg he).isIdempotentElem
    (M.isStarProjection_projNeg hf).isIdempotentElem (M.projNeg_orthogonal hef)
    (M.projNeg_orthogonal (by
      simpa [he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congr_arg star hef))

private theorem coe_chiralSubspaceNegAddEquiv_fst (M : EvenFredholmModule A H) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0)
    (z : M.chiralSubspaceNeg (e + f)) :
    (((M.chiralSubspaceNegAddEquiv he hf hef) z).1 : H) = M.projNeg e z := rfl

private theorem coe_chiralSubspaceNegAddEquiv_snd (M : EvenFredholmModule A H) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0)
    (z : M.chiralSubspaceNeg (e + f)) :
    (((M.chiralSubspaceNegAddEquiv he hf hef) z).2 : H) = M.projNeg f z := rfl

private noncomputable def chiralOffDiag (M : EvenFredholmModule A H) (a b : A) :
    M.chiralSubspacePos b →L[ℂ] M.chiralSubspaceNeg a :=
  (M.projNeg a * M.operator * M.projPos b).restrict fun ξ _ ↦
    (M.mem_chiralSubspaceNeg_iff a _).2 ⟨M.operator (M.projPos b ξ), rfl⟩

private theorem coe_chiralOffDiag_apply (M : EvenFredholmModule A H) (a b : A)
    (ξ : M.chiralSubspacePos b) :
    (M.chiralOffDiag a b ξ : H) = M.projNeg a (M.operator (M.projPos b ξ)) := rfl

private theorem isCompactOperator_chiralOffDiag (M : EvenFredholmModule A H) {a b : A}
    (ha : IsStarProjection a) (hab : a * b = 0) : IsCompactOperator (M.chiralOffDiag a b) := by
  have h0 : M.projNeg a * M.rep b = 0 := by
    rw [projNeg, mul_assoc, ← (M.commute_rep_negProj b).eq, ← mul_assoc, ← map_mul, hab,
      map_zero, zero_mul]
  have hid : M.projNeg a * M.operator * M.projPos b =
      M.projNeg a * (M.operator * M.rep b - M.rep b * M.operator) * M.posProj := by
    calc M.projNeg a * M.operator * M.projPos b
        = M.projNeg a * (M.operator * M.rep b - M.rep b * M.operator) * M.posProj +
            (M.projNeg a * M.rep b) * M.operator * M.posProj := by rw [projPos]; noncomm_ring
      _ = M.projNeg a * (M.operator * M.rep b - M.rep b * M.operator) * M.posProj := by
            rw [h0, zero_mul, zero_mul, add_zero]
  have hK : IsCompactOperator ⇑(M.projNeg a * M.operator * M.projPos b) := by
    rw [hid]; exact ((M.isCompactOperator_commutator b).mul_left _).mul_right _
  exact (hK.comp_clm _).codRestrict _ (M.isClosed_chiralSubspaceNeg ha)

/-- **Additivity on orthogonal projections**: for self-adjoint projections `e, f : A` with
`e * f = 0`, `M.indexPairing (e + f) = M.indexPairing e + M.indexPairing f`. -/
theorem indexPairing_add (M : EvenFredholmModule A H) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    M.indexPairing (e + f) = M.indexPairing e + M.indexPairing f := by
  have hfe : f * e = 0 := by
    simpa [he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congr_arg star hef
  have hneg_add : M.projNeg (e + f) = M.projNeg e + M.projNeg f := by
    rw [projNeg, map_add, add_mul, ← projNeg, ← projNeg]
  let _ := M.completeSpace_chiralSubspacePos he; let _ := M.completeSpace_chiralSubspaceNeg he
  let _ := M.completeSpace_chiralSubspacePos hf; let _ := M.completeSpace_chiralSubspaceNeg hf
  let T_diag := (M.chiralCompressionPos e).prodMap (M.chiralCompressionPos f)
  let C₁ : M.chiralSubspacePos e × M.chiralSubspacePos f →L[ℂ]
      M.chiralSubspaceNeg e × M.chiralSubspaceNeg f :=
    ContinuousLinearMap.inl ℂ _ _ ∘L (M.chiralOffDiag e f ∘L ContinuousLinearMap.snd ℂ _ _)
  let C₂ : M.chiralSubspacePos e × M.chiralSubspacePos f →L[ℂ]
      M.chiralSubspaceNeg e × M.chiralSubspaceNeg f :=
    ContinuousLinearMap.inr ℂ _ _ ∘L (M.chiralOffDiag f e ∘L ContinuousLinearMap.fst ℂ _ _)
  let C_off := C₁ + C₂
  have hC₁ : IsCompactOperator C₁ := by
    change IsCompactOperator (⇑(ContinuousLinearMap.inl ℂ _ _) ∘
      (⇑(M.chiralOffDiag e f) ∘ ⇑(ContinuousLinearMap.snd ℂ _ _)))
    exact ((M.isCompactOperator_chiralOffDiag he hef).comp_clm _).clm_comp _
  have hC₂ : IsCompactOperator C₂ := by
    change IsCompactOperator (⇑(ContinuousLinearMap.inr ℂ _ _) ∘
      (⇑(M.chiralOffDiag f e) ∘ ⇑(ContinuousLinearMap.fst ℂ _ _)))
    exact ((M.isCompactOperator_chiralOffDiag hf hfe).comp_clm _).clm_comp _
  have hC_off : IsCompactOperator C_off := by
    change IsCompactOperator (⇑C₁ + ⇑C₂); exact hC₁.add hC₂
  have hconj_eq :
      (M.chiralSubspaceNegAddEquiv he hf hef : _ →L[ℂ] _) ∘L M.chiralCompressionPos (e + f) ∘L
        ((M.chiralSubspacePosAddEquiv he hf hef).symm : _ →L[ℂ] _) = T_diag + C_off := by
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        coe_chiralSubspaceNegAddEquiv_fst, coe_chiralCompressionPos_apply,
        coe_chiralSubspacePosAddEquiv_symm]
      have hR : (((T_diag + C_off) p).1 : H) =
          M.projNeg e (M.operator p.1) + M.projNeg e (M.operator (M.projPos f p.2)) := by
        simp [T_diag, C_off, C₁, C₂, coe_chiralCompressionPos_apply, coe_chiralOffDiag_apply]
      have h1 : M.projNeg e * M.projNeg (e + f) = M.projNeg e := by
        rw [hneg_add, mul_add, (M.isStarProjection_projNeg he).isIdempotentElem.eq,
          M.projNeg_orthogonal hef, add_zero]
      rw [hR, M.projPos_apply_mem hf p.2, map_add, ← mul_apply_eq_comp, h1, map_add]
    · rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        coe_chiralSubspaceNegAddEquiv_snd, coe_chiralCompressionPos_apply,
        coe_chiralSubspacePosAddEquiv_symm]
      have hR : (((T_diag + C_off) p).2 : H) =
          M.projNeg f (M.operator p.2) + M.projNeg f (M.operator (M.projPos e p.1)) := by
        simp [T_diag, C_off, C₁, C₂, coe_chiralCompressionPos_apply, coe_chiralOffDiag_apply]
      have h1 : M.projNeg f * M.projNeg (e + f) = M.projNeg f := by
        rw [hneg_add, mul_add, M.projNeg_orthogonal hfe,
          (M.isStarProjection_projNeg hf).isIdempotentElem.eq, zero_add]
      rw [hR, M.projPos_apply_mem he p.1, map_add, ← mul_apply_eq_comp, h1, map_add, add_comm]
  have hF_e := M.isFredholm_chiralCompressionPos he
  have hF_f := M.isFredholm_chiralCompressionPos hf
  have _ := hF_e.finite_ker; have _ := hF_f.finite_ker
  have _ := hF_e.finite_coker; have _ := hF_f.finite_coker
  have hidx := congr_arg ContinuousLinearMap.index hconj_eq
  rw [index_equiv_comp, index_comp_equiv,
    index_add_of_isCompactOperator (hF_e.prodMap hF_f) hC_off, index_prodMap] at hidx
  rwa [indexPairing_def, indexPairing_def, indexPairing_def]

end Additivity
end EvenFredholmModule

section Witnesses

private noncomputable abbrev scalarRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ℂ →⋆ₙₐ[ℂ] H →L[ℂ] H :=
  (StarAlgHom.ofId ℂ (H →L[ℂ] H)).toNonUnitalStarAlgHom

private noncomputable def unilateralRightShift : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  let f (x : ℓ^2(ℕ, ℂ)) : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | k + 1 => x k
  have hf (x : ℓ^2(ℕ, ℂ)) : Summable (fun n ↦ ‖f x n‖ ^ (2 : ENNReal).toReal) :=
    (summable_nat_add_iff (f := fun n ↦ ‖f x n‖ ^ (2 : ENNReal).toReal) 1).1
      ((lp.memℓp x).summable (by norm_num))
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨f x, memℓp_gen (hf x)⟩
      map_add' := fun x y ↦ by ext n; cases n with | zero => exact (add_zero 0).symm | succ _ => rfl
      map_smul' := fun c x ↦ by
        ext n; cases n with | zero => exact (smul_zero c).symm | succ _ => rfl }
    1 fun x ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
      have h2 (z : ℓ^2(ℕ, ℂ)) : ‖z‖ ^ 2 = ∑' n, ‖z n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) z
      rw [h2, h2]
      change (∑' n, ‖f x n‖ ^ 2) ≤ ∑' n, ‖x n‖ ^ 2
      have hs := ((hasSum_nat_add_iff' 1).2 (hf x).hasSum).tsum_eq
      have hs' : ∑' n, ‖x n‖ ^ 2 = ∑' n, ‖f x n‖ ^ 2 := by simpa [f] using hs
      exact le_of_eq hs'.symm

@[simp] private theorem unilateralRightShift_apply_zero (x : ℓ^2(ℕ, ℂ)) :
    unilateralRightShift x 0 = 0 := rfl

@[simp] private theorem unilateralRightShift_apply_succ (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    unilateralRightShift x (n + 1) = x n := rfl

private noncomputable def unilateralLeftShift : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1),
        memℓp_gen ((summable_nat_add_iff (f := fun n ↦ ‖x n‖ ^ (2 : ENNReal).toReal) 1).2
          ((lp.memℓp x).summable (by norm_num)))⟩
      map_add' := fun x y ↦ by ext n; rfl
      map_smul' := fun c x ↦ by ext n; rfl }
    1 fun x ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
      have h2 (z : ℓ^2(ℕ, ℂ)) : ‖z‖ ^ 2 = ∑' n, ‖z n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) z
      rw [h2, h2]
      change (∑' n, ‖x (n + 1)‖ ^ 2) ≤ ∑' n, ‖x n‖ ^ 2
      have hs := ((hasSum_nat_add_iff' 1).2 ((lp.memℓp x).summable (by norm_num)).hasSum).tsum_eq
      have h0 : 0 ≤ ‖x 0‖ ^ 2 := sq_nonneg _
      have hs' : ∑' n, ‖x (n + 1)‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 - ‖x 0‖ ^ 2 := by simpa using hs
      linarith

@[simp] private theorem unilateralLeftShift_apply (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    unilateralLeftShift x n = x (n + 1) := rfl

private theorem adjoint_unilateralRightShift :
    adjoint unilateralRightShift = unilateralLeftShift := by
  refine ((eq_adjoint_iff unilateralLeftShift unilateralRightShift).2 fun x y ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have h1 := ((hasSum_nat_add_iff' 1).2
    (lp.summable_inner (𝕜 := ℂ) x (unilateralRightShift y)).hasSum).tsum_eq
  rw [Finset.sum_range_one, unilateralRightShift_apply_zero, inner_zero_right, sub_zero] at h1
  rw [← h1]; exact tsum_congr fun n ↦ by simp

private noncomputable def basisZeroLp : ℓ^2(ℕ, ℂ) := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1

@[simp] private theorem basisZeroLp_zero : basisZeroLp 0 = 1 := by simp [basisZeroLp]

@[simp] private theorem basisZeroLp_succ (n : ℕ) : basisZeroLp (n + 1) = 0 := by simp [basisZeroLp]

private theorem isCompactOperator_unilateralRightShift_comp_left_sub_id :
    IsCompactOperator ⇑(unilateralRightShift ∘L unilateralLeftShift - .id ℂ ℓ^2(ℕ, ℂ)) := by
  set P := unilateralRightShift ∘L unilateralLeftShift - .id ℂ ℓ^2(ℕ, ℂ)
  have hrange : LinearMap.range (P : ℓ^2(ℕ, ℂ) →ₗ[ℂ] ℓ^2(ℕ, ℂ)) ≤
      Submodule.span ℂ {basisZeroLp} := by
    rintro _ ⟨x, rfl⟩
    have hx : P x = -(x 0 • basisZeroLp) := by
      ext n; rw [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      cases n <;> simp [P]
    rw [coe_coe, hx, ← neg_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have : FiniteDimensional ℂ (Submodule.span ℂ {basisZeroLp}) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  exact LinearMap.HasFiniteRange.isCompactOperator
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hrange))

private theorem index_unilateralLeftShift : unilateralLeftShift.index = 1 := by
  rw [unilateralLeftShift.index_of_surjective fun y ↦ ⟨unilateralRightShift y, by ext n; simp⟩]
  have hker : LinearMap.ker (unilateralLeftShift : ℓ^2(ℕ, ℂ) →ₗ[ℂ] ℓ^2(ℕ, ℂ)) =
      Submodule.span ℂ {basisZeroLp} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
    · have hx' (n : ℕ) : x (n + 1) = 0 := by simpa using congr($(LinearMap.mem_ker.1 hx) n)
      have heq : x = x 0 • basisZeroLp := by
        ext n; cases n with | zero => simp | succ n => simp [hx' n]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rintro _ rfl; rw [SetLike.mem_coe, LinearMap.mem_ker]; ext n; simp
  have hne : basisZeroLp ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun (congr_arg Subtype.val h) 0)
  rw [hker, finrank_span_singleton hne]; rfl

private noncomputable def shiftBlockOperator :
    WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ)) →L[ℂ] WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).symm.toContinuousLinearMap ∘L
    ((0 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)).coprod unilateralLeftShift).prod
      (unilateralRightShift.coprod (0 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).toContinuousLinearMap

@[simp] private theorem shiftBlockOperator_apply (v : WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ))) :
    shiftBlockOperator v =
      WithLp.toLp 2 (unilateralLeftShift v.snd, unilateralRightShift v.fst) := by
  simp [shiftBlockOperator]

private noncomputable def shiftBlockGrading :
    WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ)) →L[ℂ] WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ)) :=
  (-ContinuousLinearMap.id ℂ ℓ^2(ℕ, ℂ)).withLpProdMap 2 (ContinuousLinearMap.id ℂ ℓ^2(ℕ, ℂ))

@[simp] private theorem shiftBlockGrading_apply (v : WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ))) :
    shiftBlockGrading v = WithLp.toLp 2 (-v.fst, v.snd) := by simp [shiftBlockGrading]

/-- The **unilateral-shift even Fredholm module** over `ℂ` on
`WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))`, whose positive chiral compression at `1 : ℂ` has index `1`. -/
def unilateralShiftEvenFredholmModule :
    EvenFredholmModule ℂ (WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ))) :=
  { rep := scalarRep _, operator := shiftBlockOperator
    isSelfAdjoint_operator := isSelfAdjoint_iff_isSymmetric.2 fun u v ↦ by
      simp only [coe_coe, shiftBlockOperator_apply, WithLp.prod_inner_apply]
      have h1 := adjoint_inner_left unilateralRightShift v.fst u.snd
      have h2 := (adjoint_inner_right unilateralRightShift u.fst v.snd).symm
      rw [adjoint_unilateralRightShift] at h1 h2
      change ⟪unilateralLeftShift u.snd, v.fst⟫_ℂ + ⟪unilateralRightShift u.fst, v.snd⟫_ℂ =
        ⟪u.fst, unilateralLeftShift v.snd⟫_ℂ + ⟪u.snd, unilateralRightShift v.fst⟫_ℂ
      rw [h1, h2, add_comm]
    isCompactOperator_commutator := fun z ↦ by
      have h0 : shiftBlockOperator * scalarRep _ z - scalarRep _ z * shiftBlockOperator = 0 := by
        simp [scalarRep, Algebra.algebraMap_eq_smul_one]
      rw [h0]; exact isCompactOperator_zero
    isCompactOperator_mul_self_sub_one_mul := fun z ↦ by
      set D := unilateralRightShift ∘L unilateralLeftShift - .id ℂ ℓ^2(ℕ, ℂ)
      let inrL := (WithLp.prodContinuousLinearEquiv 2 ℂ ℓ^2(ℕ, ℂ)
        ℓ^2(ℕ, ℂ)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)
      let sndL := WithLp.sndL 2 ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)
      have hfac : shiftBlockOperator * shiftBlockOperator - 1 = inrL ∘L (D ∘L sndL) := by
        ext v : 1; apply (WithLp.ext_iff 2).2; ext <;> simp [D, inrL, sndL]
      have hK : IsCompactOperator ⇑(shiftBlockOperator * shiftBlockOperator - 1) := by
        rw [hfac, coe_comp, coe_comp]
        exact (isCompactOperator_unilateralRightShift_comp_left_sub_id.comp_clm sndL).clm_comp inrL
      simpa [scalarRep, Algebra.algebraMap_eq_smul_one, mul_smul_comm] using hK.smul z
    grading := shiftBlockGrading
    isSelfAdjoint_grading := isSelfAdjoint_iff_isSymmetric.2 fun u v ↦ by
      simp [shiftBlockGrading_apply, WithLp.prod_inner_apply]
    grading_mul_grading := by ext v : 1; apply (WithLp.ext_iff 2).2; ext <;> simp
    commute_grading_rep := fun z ↦ by simp [scalarRep, Algebra.algebraMap_eq_smul_one,
      Commute, SemiconjBy]
    grading_mul_operator := by ext v : 1; apply (WithLp.ext_iff 2).2; ext <;> simp }

@[simp] private theorem unilateralShiftEvenFredholmModule_rep (z : ℂ) :
    unilateralShiftEvenFredholmModule.rep z = z • (1 : _ →L[ℂ] _) := by
  rw [unilateralShiftEvenFredholmModule]; simp [scalarRep, Algebra.algebraMap_eq_smul_one]

@[simp] private theorem unilateralShiftEvenFredholmModule_operator :
    unilateralShiftEvenFredholmModule.operator = shiftBlockOperator := by
  rw [unilateralShiftEvenFredholmModule]

@[simp] private theorem unilateralShiftEvenFredholmModule_grading :
    unilateralShiftEvenFredholmModule.grading = shiftBlockGrading := by
  rw [unilateralShiftEvenFredholmModule]

/-- **Nontrivial index-pairing witness**: `unilateralShiftEvenFredholmModule.indexPairing 1 = 1`. -/
@[simp] theorem indexPairing_unilateralShiftEvenFredholmModule_one :
    unilateralShiftEvenFredholmModule.indexPairing 1 = 1 := by
  let M := unilateralShiftEvenFredholmModule
  let inrL := (WithLp.prodContinuousLinearEquiv 2 ℂ ℓ^2(ℕ, ℂ)
    ℓ^2(ℕ, ℂ)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)
  let inlL := (WithLp.prodContinuousLinearEquiv 2 ℂ ℓ^2(ℕ, ℂ)
    ℓ^2(ℕ, ℂ)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)
  have hhalf (x : ℓ^2(ℕ, ℂ)) : (2⁻¹ : ℂ) • (x + x) = x := by
    rw [← two_smul ℂ x, smul_smul]; norm_num
  have hmPos (x : ℓ^2(ℕ, ℂ)) : inrL x ∈ M.chiralSubspacePos 1 :=
    (M.mem_chiralSubspacePos_iff 1 _).2 ⟨WithLp.toLp 2 (0, x),
      (WithLp.ext_iff 2).2 <| Prod.ext (by simp [M, inrL]) (by simpa [M, inrL] using hhalf x)⟩
  have hmNeg (y : ℓ^2(ℕ, ℂ)) : inlL y ∈ M.chiralSubspaceNeg 1 :=
    (M.mem_chiralSubspaceNeg_iff 1 _).2 ⟨WithLp.toLp 2 (y, 0),
      (WithLp.ext_iff 2).2 <|
        Prod.ext (by simpa [M, inlL, sub_neg_eq_add] using hhalf y) (by simp [M, inlL])⟩
  let ePos : ℓ^2(ℕ, ℂ) ≃L[ℂ] M.chiralSubspacePos 1 := ContinuousLinearEquiv.equivOfInverse
    (inrL.codRestrict _ hmPos)
    (WithLp.sndL 2 ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) ∘L Submodule.subtypeL _)
    (fun _ ↦ rfl) (fun ξ ↦ by
      apply Subtype.ext; apply (WithLp.ext_iff 2).2; refine Prod.ext ?_ rfl
      have h1 := congr_arg WithLp.fst (M.projPos_apply_mem (IsStarProjection.one ℂ) ξ)
      have h0 : (ξ : WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ))).fst = 0 := by simpa [M] using h1.symm
      exact h0.symm)
  let eNeg : M.chiralSubspaceNeg 1 ≃L[ℂ] ℓ^2(ℕ, ℂ) := ContinuousLinearEquiv.equivOfInverse
    (WithLp.fstL 2 ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) ∘L Submodule.subtypeL _)
    (inlL.codRestrict _ hmNeg)
    (fun η ↦ by
      apply Subtype.ext; apply (WithLp.ext_iff 2).2; refine Prod.ext rfl ?_
      have h2 := congr_arg WithLp.snd (M.projNeg_apply_mem (IsStarProjection.one ℂ) η)
      have h0 : (η : WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ))).snd = 0 := by simpa [M] using h2.symm
      exact h0.symm) (fun _ ↦ rfl)
  have heq : (eNeg : M.chiralSubspaceNeg 1 →L[ℂ] ℓ^2(ℕ, ℂ)) ∘L
      M.chiralCompressionPos 1 ∘L (ePos : ℓ^2(ℕ, ℂ) →L[ℂ] M.chiralSubspacePos 1) =
      unilateralLeftShift := by
    ext x : 1
    change (M.projNeg 1 (M.operator (WithLp.toLp 2 (0, x)))).fst = unilateralLeftShift x
    simpa [M, EvenFredholmModule.projNeg_apply, EvenFredholmModule.negProj_apply,
      sub_neg_eq_add] using hhalf (unilateralLeftShift x)
  have hidx := congr_arg ContinuousLinearMap.index heq
  rw [index_equiv_comp, index_comp_equiv, index_unilateralLeftShift] at hidx
  rwa [EvenFredholmModule.indexPairing_def]

/-- Existence of an even Fredholm module and two self-adjoint projections pairing to `1` and `0`. -/
theorem exists_evenFredholmModule_indexPairing_ne_zero :
    ∃ (M : EvenFredholmModule ℂ (WithLp 2 (ℓ^2(ℕ, ℂ) × ℓ^2(ℕ, ℂ)))),
      M.indexPairing 1 = 1 ∧ M.indexPairing 0 = 0 :=
  ⟨unilateralShiftEvenFredholmModule, indexPairing_unilateralShiftEvenFredholmModule_one,
    unilateralShiftEvenFredholmModule.indexPairing_zero⟩

end Witnesses
end TauCeti
