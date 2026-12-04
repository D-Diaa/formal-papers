/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Contraction defect operators, Halmos intertwining, and operator Frostman transforms

This module develops the Hilbert-space operator theory of contraction defect operators and
operator-valued M\"obius (Frostman) transformations on an arbitrary complex Hilbert space `H`
(without finite-dimensionality assumptions):

1. **Contraction defect operator**: For any bounded operator `W : H →L[ℂ] H`, the defect operator
   `VectorHardy.defectOp W = (1 - W† ∘L W).posSqrt` is positive and self-adjoint; whenever
   `‖W‖ ≤ 1`, its square satisfies `defectOp W ∘L defectOp W = 1 - W† ∘L W` and
   `defectOp (W†) ∘L defectOp (W†) = 1 - W ∘L W†`.
2. **Halmos intertwining**: Every contraction `W` (`‖W‖ ≤ 1`) satisfies the Halmos intertwining
   identities `W ∘L defectOp W = defectOp (W†) ∘L W` and
   `defectOp W ∘L W† = W† ∘L defectOp (W†)`, established via the continuous functional calculus on
   the block-diagonal operator `diag(1 - W† W, 1 - W W†)` acting on `WithLp 2 (H × H)`.
3. **Strict-contraction invertibility**: When `‖W‖ < 1`, both `1 - W† ∘L W` and `defectOp W` are
   units in `H →L[ℂ] H`, packaged as the continuous linear equivalence
   `VectorHardy.defectOpInv W hW : H ≃L[ℂ] H` together with its self-adjointness and inverse
   intertwining relations. For any contraction `T` (`‖T‖ ≤ 1`), Neumann inversion yields
   `VectorHardy.oneSubAdjointComp W T hW hT : H ≃L[ℂ] H` representing `1 - T ∘L W†`.
4. **Operator Frostman transform and Potapov identity**: For `‖W‖ < 1` and `‖T‖ ≤ 1`, the operator
   Frostman transform
   `T^W = -W + defectOp (W†) ∘L (1 - T ∘L W†)⁻¹ ∘L T ∘L defectOp W`
   admits left and right factorizations, satisfies the Potapov defect identity
   `1 - T^W ∘L (T^W)† = D_{W*} ∘L (1 - T W†)⁻¹ ∘L (1 - T T†) ∘L (1 - W T†)⁻¹ ∘L D_{W*}`,
   the resolvent identity `1 + T^W ∘L W† = D_{W*} ∘L (1 - T W†)⁻¹ ∘L D_{W*}`, and the Crofoot
   resolvent and intertwining identities. Consequently, `T ↦ T^W` preserves contractions, strict
   contractions, and unitaries, and is involutive: `(T^W)^{-W} = T`.
5. **Concrete non-normal witness**: On `EuclideanSpace ℂ (Fin 2)`, an explicit off-diagonal strict
   contraction `W₂` with `‖W₂‖ = 1 / 2 < 1` and `W₂† ∘L W₂ ≠ W₂ ∘L W₂†` has
   `defectOp W₂ ≠ defectOp (W₂†)` and maps `1` via `operatorFrostman` to a non-trivial unitary
   rotation.

## Main declarations

* `VectorHardy.defectOp`: the positive square root `(1 - W† ∘L W).posSqrt`.
* `VectorHardy.comp_defectOp_eq`, `VectorHardy.defectOp_comp_adjoint`: Halmos intertwining
  relations for contractions.
* `VectorHardy.isUnit_one_sub_adjoint_comp`, `VectorHardy.isUnit_defectOp`,
  `VectorHardy.defectOpInv`: invertibility of `1 - W† ∘L W` and `defectOp W` for strict
  contractions.
* `VectorHardy.oneSubAdjointComp`: continuous linear equivalence `1 - T ∘L W†` for `‖W‖ < 1`,
  `‖T‖ ≤ 1`.
* `VectorHardy.operatorFrostman`: operator Frostman (M\"obius) transform `T^W`.
* `VectorHardy.operatorFrostman_factor_left`, `VectorHardy.operatorFrostman_factor_right`: left
  and right factorizations of `T^W`.
* `VectorHardy.potapov_defect_identity`, `VectorHardy.one_add_operatorFrostman_comp_adjoint`,
  `VectorHardy.crofoot_resolvent_identity_general`, `VectorHardy.crofoot_resolvent_identity`,
  `VectorHardy.crofoot_resolvent_identity_symm`,
  `VectorHardy.adjoint_operatorFrostman_comp_defectOp_symm`: Potapov and Crofoot identities.
* `VectorHardy.norm_operatorFrostman_le_one`, `VectorHardy.unitary_operatorFrostman`,
  `VectorHardy.norm_operatorFrostman_lt_one`, `VectorHardy.operatorFrostman_involution`:
  preservation of contractions, unitaries, strict contractions, and involution.
* `VectorHardy.exists_nonnormal_defectOp_frostman_witness`: non-degenerate 2D non-normal witness.
-/

public section

open scoped InnerProductSpace InnerProduct

namespace VectorHardy

private lemma one_comp_self {𝕜 E F : Type*} [Semiring 𝕜] [AddCommMonoid E] [AddCommMonoid F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F] (A : E →L[𝕜] F) :
    (1 : F →L[𝕜] F) ∘L A = A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma self_comp_one {𝕜 E F : Type*} [Semiring 𝕜] [AddCommMonoid E] [AddCommMonoid F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F] (A : E →L[𝕜] F) :
    A ∘L (1 : E →L[𝕜] E) = A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

section DefectOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma one_sub_comp_adjoint_nonneg {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) :
    0 ≤ 1 - W ∘L W† :=
  sub_nonneg.mpr ((ContinuousLinearMap.self_comp_adjoint_le_one_iff W).mpr hW)

private lemma one_sub_adjoint_comp_nonneg {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) :
    0 ≤ 1 - W† ∘L W := by
  have hWadj : ‖W†‖ ≤ 1 := by simpa using hW
  simpa using one_sub_comp_adjoint_nonneg hWadj

/-- The **contraction defect operator** `D_W = (1 - W† ∘L W)^{1/2}` of a bounded operator `W` on a
complex Hilbert space, defined via the positive square root `ContinuousLinearMap.posSqrt`. -/
noncomputable def defectOp (W : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - W† ∘L W).posSqrt

/-- Definitional unfolding of `defectOp`. -/
theorem defectOp_def (W : H →L[ℂ] H) : defectOp W = (1 - W† ∘L W).posSqrt :=
  (rfl)

/-- The defect operator `defectOp W` is nonnegative in the Loewner order. -/
theorem defectOp_nonneg (W : H →L[ℂ] H) : 0 ≤ defectOp W :=
  ContinuousLinearMap.posSqrt_nonneg _

/-- The defect operator `defectOp W` is positive. -/
theorem isPositive_defectOp (W : H →L[ℂ] H) : (defectOp W).IsPositive :=
  ContinuousLinearMap.isPositive_posSqrt _

/-- The defect operator `defectOp W` is self-adjoint. -/
theorem isSelfAdjoint_defectOp (W : H →L[ℂ] H) : IsSelfAdjoint (defectOp W) :=
  ContinuousLinearMap.isSelfAdjoint_posSqrt _

/-- The defect operator `defectOp W` equals its own adjoint. -/
@[simp]
theorem defectOp_adjoint (W : H →L[ℂ] H) : (defectOp W)† = defectOp W :=
  ContinuousLinearMap.adjoint_posSqrt _

/-- The defect operator of the zero operator is the identity. -/
@[simp]
theorem defectOp_zero : defectOp (0 : H →L[ℂ] H) = 1 := by
  simp [defectOp]

/-- Negating an operator leaves its defect operator unchanged. -/
@[simp]
theorem defectOp_neg (W : H →L[ℂ] H) : defectOp (-W) = defectOp W := by
  simp [defectOp]

/-- For a contraction `W`, the square of `defectOp W` equals `1 - W† ∘L W`. -/
theorem defectOp_sq {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) :
    defectOp W ∘L defectOp W = 1 - W† ∘L W :=
  ContinuousLinearMap.posSqrt_comp_posSqrt (one_sub_adjoint_comp_nonneg hW)

/-- Pointwise evaluation of `defectOp W ∘L defectOp W = 1 - W† ∘L W` for a contraction `W`. -/
theorem defectOp_comp_self {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) (x : H) :
    defectOp W (defectOp W x) = (1 - W† ∘L W) x :=
  ContinuousLinearMap.posSqrt_posSqrt_apply (one_sub_adjoint_comp_nonneg hW) x

/-- For a contraction `W`, the square of `defectOp (W†)` equals `1 - W ∘L W†`. -/
theorem defectOp_adjoint_sq {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) :
    defectOp (W†) ∘L defectOp (W†) = 1 - W ∘L W† := by
  have hWadj : ‖W†‖ ≤ 1 := by simpa using hW
  simpa using defectOp_sq hWadj

end DefectOperator

section HalmosIntertwining

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def blockDiag (A B : H →L[ℂ] H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    (A ∘L WithLp.fstL 2 ℂ H H).prod (B ∘L WithLp.sndL 2 ℂ H H)

omit [CompleteSpace H] in
private lemma blockDiag_apply (A B : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    blockDiag A B x = WithLp.toLp 2 (A (WithLp.ofLp x).1, B (WithLp.ofLp x).2) :=
  rfl

omit [CompleteSpace H] in
private lemma blockDiag_nonneg {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockDiag A B := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  have hAp : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hBp : B.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, blockDiag_apply, WithLp.prod_inner_apply,
      hAp.inner_left_eq_inner_right, hBp.inner_left_eq_inner_right]
  · simp only [ContinuousLinearMap.reApplyInnerSelf, blockDiag_apply, WithLp.prod_inner_apply,
      map_add]
    exact add_nonneg (hAp.re_inner_nonneg_left _) (hBp.re_inner_nonneg_left _)

/-- **Halmos intertwining relation.** Every contraction `W` (`‖W‖ ≤ 1`) intertwines its defect
operators via `W ∘L defectOp W = defectOp (W†) ∘L W`. -/
theorem comp_defectOp_eq {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) :
    W ∘L defectOp W = defectOp (W†) ∘L W := by
  let B : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockDiag (1 - W† ∘L W) (1 - W ∘L W†)
  let S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockDiag (defectOp W) (defectOp (W†))
  let X : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
      (0 : WithLp 2 (H × H) →L[ℂ] H).prod (W ∘L WithLp.fstL 2 ℂ H H)
  have hB : 0 ≤ B :=
    blockDiag_nonneg (one_sub_adjoint_comp_nonneg hW) (one_sub_comp_adjoint_nonneg hW)
  have hS : 0 ≤ S :=
    blockDiag_nonneg (defectOp_nonneg W) (defectOp_nonneg (W†))
  have hSsq : S ∘L S = B := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, S, B, blockDiag_apply]
    exact congrArg (WithLp.toLp 2) (Prod.ext (defectOp_comp_self hW _)
      (DFunLike.congr_fun (defectOp_adjoint_sq hW) (WithLp.ofLp x).2))
  have hBsqrt : S = B.posSqrt := (ContinuousLinearMap.eq_posSqrt_iff hB).mpr ⟨hS, hSsq⟩
  have hcomm : Commute B X := by
    rw [Commute, SemiconjBy]
    ext x
    simp [B, X, blockDiag_apply]
  have hcommS : Commute S X := by
    rw [hBsqrt, ContinuousLinearMap.posSqrt_eq_sqrt hB, CFC.sqrt_eq_cfc]
    exact hcomm.cfc_nnreal NNReal.sqrt
  ext x
  have hx := DFunLike.congr_fun hcommS.eq (WithLp.toLp 2 (x, (0 : H)))
  have hsnd := congrArg (fun p : WithLp 2 (H × H) ↦ (WithLp.ofLp p).2) hx
  simpa [S, X, blockDiag_apply, ContinuousLinearMap.mul_def] using hsnd.symm

/-- **Adjoint Halmos intertwining relation.** Every contraction `W` (`‖W‖ ≤ 1`) satisfies
`defectOp W ∘L W† = W† ∘L defectOp (W†)`. -/
theorem defectOp_comp_adjoint {W : H →L[ℂ] H} (hW : ‖W‖ ≤ 1) :
    defectOp W ∘L W† = W† ∘L defectOp (W†) := by
  have h := congrArg ContinuousLinearMap.adjoint (comp_defectOp_eq hW)
  simpa [ContinuousLinearMap.adjoint_comp] using h

end HalmosIntertwining

section StrictContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_adjoint_comp_self_lt_one {W : H →L[ℂ] H} (hW : ‖W‖ < 1) :
    ‖W† ∘L W‖ < 1 := by
  have hle : ‖W† ∘L W‖ ≤ ‖W‖ * ‖W‖ := by
    calc ‖W† ∘L W‖ ≤ ‖W†‖ * ‖W‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖W‖ * ‖W‖ := by simp
  nlinarith [norm_nonneg W]

private lemma norm_comp_adjoint_lt_one {W T : H →L[ℂ] H} (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    ‖T ∘L W†‖ < 1 := by
  calc ‖T ∘L W†‖ ≤ ‖T‖ * ‖W†‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖T‖ * ‖W‖ := by simp
    _ ≤ 1 * ‖W‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg W)
    _ < 1 := by linarith

/-- For a strict contraction `W` (`‖W‖ < 1`), the operator `1 - W† ∘L W` is invertible in
`H →L[ℂ] H`. -/
theorem isUnit_one_sub_adjoint_comp {W : H →L[ℂ] H} (hW : ‖W‖ < 1) :
    IsUnit (1 - W† ∘L W) :=
  (Units.oneSub (W† ∘L W) (norm_adjoint_comp_self_lt_one hW)).isUnit

/-- For a strict contraction `W` (`‖W‖ < 1`), the defect operator `defectOp W` is invertible in
`H →L[ℂ] H`. -/
theorem isUnit_defectOp {W : H →L[ℂ] H} (hW : ‖W‖ < 1) :
    IsUnit (defectOp W) := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_adjoint_comp hW
  have hsq : defectOp W * defectOp W = (u : H →L[ℂ] H) := by
    rw [hu]
    exact defectOp_sq hW.le
  have hright : defectOp W * (defectOp W * (↑u⁻¹ : H →L[ℂ] H)) = 1 := by
    rw [← mul_assoc, hsq, Units.mul_inv]
  have hleft : ((↑u⁻¹ : H →L[ℂ] H) * defectOp W) * defectOp W = 1 := by
    rw [mul_assoc, hsq, Units.inv_mul]
  have hinv_eq : (↑u⁻¹ : H →L[ℂ] H) * defectOp W = defectOp W * (↑u⁻¹ : H →L[ℂ] H) := by
    calc (↑u⁻¹ : H →L[ℂ] H) * defectOp W
        = ((↑u⁻¹ : H →L[ℂ] H) * defectOp W) *
            (defectOp W * (defectOp W * (↑u⁻¹ : H →L[ℂ] H))) := by rw [hright, mul_one]
      _ = (((↑u⁻¹ : H →L[ℂ] H) * defectOp W) * defectOp W) *
            (defectOp W * (↑u⁻¹ : H →L[ℂ] H)) := by simp only [mul_assoc]
      _ = defectOp W * (↑u⁻¹ : H →L[ℂ] H) := by rw [hleft, one_mul]
  exact ⟨⟨defectOp W, defectOp W * (↑u⁻¹ : H →L[ℂ] H), hright, by rw [← hinv_eq]; exact hleft⟩,
    rfl⟩

/-- For a strict contraction `W` (`‖W‖ < 1`), `defectOpInv W hW : H ≃L[ℂ] H` packages `defectOp W`
as a continuous linear equivalence on `H`. -/
noncomputable def defectOpInv (W : H →L[ℂ] H) (hW : ‖W‖ < 1) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofUnit (isUnit_defectOp hW).unit

/-- Definitional unfolding of `defectOpInv`. -/
theorem defectOpInv_def (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    defectOpInv W hW = ContinuousLinearEquiv.ofUnit (isUnit_defectOp hW).unit :=
  (rfl)

/-- Coercing `defectOpInv W hW` to a continuous linear map yields `defectOp W`. -/
@[simp]
theorem coe_defectOpInv (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    (defectOpInv W hW : H →L[ℂ] H) = defectOp W :=
  (isUnit_defectOp hW).unit_spec

/-- Pointwise evaluation of `defectOpInv W hW` coincides with `defectOp W`. -/
@[simp]
theorem defectOpInv_apply (W : H →L[ℂ] H) (hW : ‖W‖ < 1) (x : H) :
    defectOpInv W hW x = defectOp W x :=
  DFunLike.congr_fun (coe_defectOpInv W hW) x

/-- Left-inverse relation `D_W⁻¹ ∘L D_W = 1` for a strict contraction `W`. -/
theorem defectOpInv_symm_comp (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ((defectOpInv W hW).symm : H →L[ℂ] H) ∘L defectOp W = 1 := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ← defectOpInv_apply W hW x,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Right-inverse relation `D_W ∘L D_W⁻¹ = 1` for a strict contraction `W`. -/
theorem comp_defectOpInv_symm (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    defectOp W ∘L ((defectOpInv W hW).symm : H →L[ℂ] H) = 1 := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ← defectOpInv_apply W hW _,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The inverse defect operator `D_W⁻¹` is self-adjoint. -/
theorem defectOpInv_symm_adjoint (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ((defectOpInv W hW).symm : H →L[ℂ] H)† = ((defectOpInv W hW).symm : H →L[ℂ] H) := by
  set S : H →L[ℂ] H := ((defectOpInv W hW).symm : H →L[ℂ] H)
  have h1 : S† ∘L defectOp W = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint (comp_defectOpInv_symm W hW)
    simpa [S, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] using h
  calc S† = S† ∘L (defectOp W ∘L S) := by
        rw [comp_defectOpInv_symm W hW]; exact (mul_one (S†)).symm
    _ = (S† ∘L defectOp W) ∘L S := by rw [ContinuousLinearMap.comp_assoc]
    _ = S := by rw [h1]; exact one_mul S

/-- Inverse Halmos intertwining: `W ∘L D_W⁻¹ = D_{W*}⁻¹ ∘L W` for a strict contraction `W`. -/
theorem comp_defectOpInv_symm_eq (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    W ∘L ((defectOpInv W hW).symm : H →L[ℂ] H) =
      ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H) ∘L W := by
  set Di : H →L[ℂ] H := ((defectOpInv W hW).symm : H →L[ℂ] H)
  set Dsi : H →L[ℂ] H := ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H)
  calc W ∘L Di = (Dsi ∘L defectOp (W†)) ∘L W ∘L Di := by
        rw [defectOpInv_symm_comp (W†) (by simpa using hW)]; exact (one_mul (W ∘L Di)).symm
    _ = Dsi ∘L (defectOp (W†) ∘L W) ∘L Di := by simp only [ContinuousLinearMap.comp_assoc]
    _ = Dsi ∘L (W ∘L defectOp W) ∘L Di := by rw [comp_defectOp_eq hW.le]
    _ = Dsi ∘L W ∘L (defectOp W ∘L Di) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = Dsi ∘L W := by rw [comp_defectOpInv_symm W hW]; exact mul_one (Dsi ∘L W)

/-- Adjoint inverse Halmos intertwining: `D_W⁻¹ ∘L W† = W† ∘L D_{W*}⁻¹` for `‖W‖ < 1`. -/
theorem defectOpInv_symm_comp_adjoint (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ((defectOpInv W hW).symm : H →L[ℂ] H) ∘L W† =
      W† ∘L ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H) := by
  have h := congrArg ContinuousLinearMap.adjoint (comp_defectOpInv_symm_eq W hW)
  simpa [ContinuousLinearMap.adjoint_comp, defectOpInv_symm_adjoint] using h

private lemma defectOpInv_neg_symm (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ((defectOpInv (-W) (by simpa using hW)).symm : H →L[ℂ] H) =
      ((defectOpInv W hW).symm : H →L[ℂ] H) := by
  have hEq : defectOpInv (-W) (by simpa using hW) = defectOpInv W hW := by
    ext x
    simp
  rw [hEq]

/-- For a strict contraction `W` (`‖W‖ < 1`) and a contraction `T` (`‖T‖ ≤ 1`), Neumann inversion
packages `1 - T ∘L W†` as a continuous linear equivalence `H ≃L[ℂ] H`. -/
noncomputable def oneSubAdjointComp (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    H ≃L[ℂ] H :=
  ContinuousLinearMap.oneSub (T ∘L W†)
    ((ContinuousLinearMap.ringOpNorm_eq_opNorm _).trans_lt (norm_comp_adjoint_lt_one hW hT))

/-- Definitional unfolding of `oneSubAdjointComp`. -/
theorem oneSubAdjointComp_def (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    oneSubAdjointComp W T hW hT =
      ContinuousLinearMap.oneSub (T ∘L W†)
        ((ContinuousLinearMap.ringOpNorm_eq_opNorm _).trans_lt (by
          calc ‖T ∘L W†‖ ≤ ‖T‖ * ‖W†‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖T‖ * ‖W‖ := by simp
            _ ≤ 1 * ‖W‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg W)
            _ < 1 := by linarith)) :=
  (rfl)

/-- Coercing `oneSubAdjointComp W T hW hT` to a continuous linear map yields `1 - T ∘L W†`. -/
@[simp]
theorem coe_oneSubAdjointComp (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    (oneSubAdjointComp W T hW hT : H →L[ℂ] H) = 1 - T ∘L W† := by
  rw [oneSubAdjointComp_def, ContinuousLinearMap.coe_oneSub]

/-- Left-inverse relation `(1 - T ∘L W†)⁻¹ ∘L (1 - T ∘L W†) = 1`. -/
theorem oneSubAdjointComp_symm_comp (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L (1 - T ∘L W†) = 1 := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ← DFunLike.congr_fun (coe_oneSubAdjointComp W T hW hT) x]
  exact (oneSubAdjointComp W T hW hT).symm_apply_apply x

/-- Right-inverse relation `(1 - T ∘L W†) ∘L (1 - T ∘L W†)⁻¹ = 1`. -/
theorem comp_oneSubAdjointComp_symm (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    (1 - T ∘L W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) = 1 := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ← DFunLike.congr_fun (coe_oneSubAdjointComp W T hW hT) _]
  exact (oneSubAdjointComp W T hW hT).apply_symm_apply x

/-- Left-inverse relation for the adjoint resolvent:
`((1 - T ∘L W†)⁻¹)† ∘L (1 - W ∘L T†) = 1`. -/
theorem oneSubAdjointComp_symm_adjoint_comp (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L (1 - W ∘L T†) = 1 := by
  have h := congrArg ContinuousLinearMap.adjoint (comp_oneSubAdjointComp_symm W T hW hT)
  simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] using h

/-- Right-inverse relation for the adjoint resolvent:
`(1 - W ∘L T†) ∘L ((1 - T ∘L W†)⁻¹)† = 1`. -/
theorem comp_oneSubAdjointComp_symm_adjoint (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    (1 - W ∘L T†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† = 1 := by
  have h := congrArg ContinuousLinearMap.adjoint (oneSubAdjointComp_symm_comp W T hW hT)
  simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] using h

end StrictContraction

section OperatorFrostman

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **operator Frostman (M\"obius) transform** of a contraction `T` (`‖T‖ ≤ 1`) by a strict
contraction `W` (`‖W‖ < 1`):
`T^W = -W + D_{W*} ∘L (1 - T ∘L W†)⁻¹ ∘L T ∘L D_W`. -/
noncomputable def operatorFrostman (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    H →L[ℂ] H :=
  -W + defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L T ∘L defectOp W

/-- Definitional unfolding of `operatorFrostman`. -/
theorem operatorFrostman_def (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    operatorFrostman W T hW hT =
      -W + defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L T ∘L
        defectOp W :=
  (rfl)

/-- Applying the operator Frostman transform with `W = 0` leaves `T` unchanged. -/
@[simp]
theorem operatorFrostman_zero_left (T : H →L[ℂ] H) (h0 : ‖(0 : H →L[ℂ] H)‖ < 1)
    (hT : ‖T‖ ≤ 1) :
    operatorFrostman 0 T h0 hT = T := by
  have hR : ((oneSubAdjointComp 0 T h0 hT).symm : H →L[ℂ] H) = 1 := by
    have h := oneSubAdjointComp_symm_comp 0 T h0 hT
    simpa [ContinuousLinearMap.comp_zero, map_zero, sub_zero, self_comp_one] using h
  simp [operatorFrostman_def, hR, one_comp_self, self_comp_one]

/-- The operator Frostman transform of `0` by `W` equals `-W`. -/
@[simp]
theorem operatorFrostman_zero_right (W : H →L[ℂ] H) (hW : ‖W‖ < 1)
    (h0 : ‖(0 : H →L[ℂ] H)‖ ≤ 1) :
    operatorFrostman W 0 hW h0 = -W := by
  simp [operatorFrostman_def]

private lemma oneSubAdjointComp_symm_comp_self (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L T =
      T ∘L ((oneSubAdjointComp (W†) (T†) (by simpa using hW) (by simpa using hT)).symm :
        H →L[ℂ] H)† := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set Qs : H →L[ℂ] H :=
    ((oneSubAdjointComp (W†) (T†) (by simpa using hW) (by simpa using hT)).symm : H →L[ℂ] H)†
  have hQs_right : (1 - W† ∘L T) ∘L Qs = 1 := by
    simpa [Qs] using
      comp_oneSubAdjointComp_symm_adjoint (W†) (T†) (by simpa using hW) (by simpa using hT)
  have hmid : (1 - T ∘L W†) ∘L T = T ∘L (1 - W† ∘L T) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      one_comp_self, self_comp_one, ContinuousLinearMap.comp_assoc]
  calc R ∘L T = R ∘L T ∘L ((1 - W† ∘L T) ∘L Qs) := by
        rw [hQs_right, self_comp_one]
    _ = R ∘L (T ∘L (1 - W† ∘L T)) ∘L Qs := by simp only [ContinuousLinearMap.comp_assoc]
    _ = R ∘L ((1 - T ∘L W†) ∘L T) ∘L Qs := by rw [← hmid]
    _ = (R ∘L (1 - T ∘L W†)) ∘L T ∘L Qs := by simp only [ContinuousLinearMap.comp_assoc]
    _ = T ∘L Qs := by rw [oneSubAdjointComp_symm_comp W T hW hT, one_comp_self]

/-- Taking the adjoint of `operatorFrostman W T` coincides with `operatorFrostman (W†) (T†)`. -/
theorem operatorFrostman_adjoint (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    (operatorFrostman W T hW hT)† =
      operatorFrostman (W†) (T†) (by simpa using hW) (by simpa using hT) := by
  have hcomm := congrArg ContinuousLinearMap.adjoint (oneSubAdjointComp_symm_comp_self W T hW hT)
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hcomm
  rw [operatorFrostman_def, operatorFrostman_def]
  simp only [map_add, map_neg, ContinuousLinearMap.adjoint_comp, defectOp_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  have h1 : defectOp W ∘L (T† ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)†) ∘L
      defectOp (W†) =
      defectOp W ∘L (((oneSubAdjointComp (W†) (T†) (by simpa using hW)
        (by simpa using hT)).symm : H →L[ℂ] H) ∘L T†) ∘L defectOp (W†) := by
    rw [hcomm]
  simpa only [ContinuousLinearMap.comp_assoc] using congrArg (-W† + ·) h1

/-- **Left factorization of the operator Frostman transform:**
`T^W = D_{W*} ∘L (1 - T ∘L W†)⁻¹ ∘L (T - W) ∘L D_W⁻¹`. -/
theorem operatorFrostman_factor_left (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    operatorFrostman W T hW hT =
      defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L
        (T - W) ∘L ((defectOpInv W hW).symm : H →L[ℂ] H) := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set D : H →L[ℂ] H := defectOp W
  set Ds : H →L[ℂ] H := defectOp (W†)
  set Di : H →L[ℂ] H := ((defectOpInv W hW).symm : H →L[ℂ] H)
  have hW_eq : W = Ds ∘L R ∘L (1 - T ∘L W†) ∘L W ∘L Di := by
    calc W = W ∘L (D ∘L Di) := by rw [comp_defectOpInv_symm W hW, self_comp_one]
      _ = (W ∘L D) ∘L Di := by rw [ContinuousLinearMap.comp_assoc]
      _ = (Ds ∘L W) ∘L Di := by rw [comp_defectOp_eq hW.le]
      _ = Ds ∘L (R ∘L (1 - T ∘L W†)) ∘L W ∘L Di := by
        rw [oneSubAdjointComp_symm_comp W T hW hT, one_comp_self,
          ContinuousLinearMap.comp_assoc]
      _ = Ds ∘L R ∘L (1 - T ∘L W†) ∘L W ∘L Di := by simp only [ContinuousLinearMap.comp_assoc]
  have hT_eq : T ∘L D = (T - T ∘L W† ∘L W) ∘L Di := by
    calc T ∘L D = T ∘L (D ∘L D) ∘L Di := by
          rw [ContinuousLinearMap.comp_assoc, comp_defectOpInv_symm W hW, self_comp_one]
      _ = T ∘L (1 - W† ∘L W) ∘L Di := by rw [defectOp_sq hW.le]
      _ = (T - T ∘L W† ∘L W) ∘L Di := by
        simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
          one_comp_self, ContinuousLinearMap.comp_assoc]
  have hmid : -(1 - T ∘L W†) ∘L W + (T - T ∘L W† ∘L W) = T - W := by
    simp only [ContinuousLinearMap.sub_comp, one_comp_self, ContinuousLinearMap.comp_assoc]
    abel
  rw [operatorFrostman_def]
  calc -W + Ds ∘L R ∘L T ∘L D
      = -(Ds ∘L R ∘L (1 - T ∘L W†) ∘L W ∘L Di) +
          Ds ∘L R ∘L (T - T ∘L W† ∘L W) ∘L Di := by
        conv_lhs => rw [hW_eq, hT_eq]
    _ = Ds ∘L R ∘L (-(1 - T ∘L W†) ∘L W + (T - T ∘L W† ∘L W)) ∘L Di := by
      simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
    _ = Ds ∘L R ∘L (T - W) ∘L Di := by rw [hmid]

/-- **Right factorization of the operator Frostman transform:**
`T^W = D_{W*}⁻¹ ∘L (T - W) ∘L ((1 - T† ∘L W)⁻¹)† ∘L D_W`, where `((1 - T† ∘L W)⁻¹)†` is the
inverse of `1 - W† ∘L T`. -/
theorem operatorFrostman_factor_right (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    operatorFrostman W T hW hT =
      ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H) ∘L (T - W) ∘L
        ((oneSubAdjointComp (W†) (T†) (by simpa using hW) (by simpa using hT)).symm : H →L[ℂ] H)† ∘L
        defectOp W := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set Qs : H →L[ℂ] H :=
    ((oneSubAdjointComp (W†) (T†) (by simpa using hW) (by simpa using hT)).symm : H →L[ℂ] H)†
  set D : H →L[ℂ] H := defectOp W
  set Ds : H →L[ℂ] H := defectOp (W†)
  set Dsi : H →L[ℂ] H := ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H)
  have hQs_right : (1 - W† ∘L T) ∘L Qs = 1 := by
    simpa [Qs] using
      comp_oneSubAdjointComp_symm_adjoint (W†) (T†) (by simpa using hW) (by simpa using hT)
  have hW_eq : W = Dsi ∘L W ∘L (1 - W† ∘L T) ∘L Qs ∘L D := by
    calc W = (Dsi ∘L Ds) ∘L W := by
          rw [defectOpInv_symm_comp (W†) (by simpa using hW), one_comp_self]
      _ = Dsi ∘L (Ds ∘L W) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Dsi ∘L (W ∘L D) := by rw [← comp_defectOp_eq hW.le]
      _ = Dsi ∘L W ∘L ((1 - W† ∘L T) ∘L Qs) ∘L D := by
        rw [hQs_right, one_comp_self]
      _ = Dsi ∘L W ∘L (1 - W† ∘L T) ∘L Qs ∘L D := by simp only [ContinuousLinearMap.comp_assoc]
  have hRT : R ∘L T = T ∘L Qs := oneSubAdjointComp_symm_comp_self W T hW hT
  have hDs_eq : Ds ∘L R ∘L T ∘L D = Dsi ∘L ((1 - W ∘L W†) ∘L T) ∘L Qs ∘L D := by
    calc Ds ∘L R ∘L T ∘L D = (Dsi ∘L Ds) ∘L Ds ∘L (R ∘L T) ∘L D := by
          rw [defectOpInv_symm_comp (W†) (by simpa using hW), one_comp_self]
          simp only [ContinuousLinearMap.comp_assoc]
      _ = Dsi ∘L (Ds ∘L Ds) ∘L (T ∘L Qs) ∘L D := by
        rw [hRT]
        simp only [ContinuousLinearMap.comp_assoc]
      _ = Dsi ∘L ((1 - W ∘L W†) ∘L T) ∘L Qs ∘L D := by
        rw [defectOp_adjoint_sq hW.le]
        simp only [ContinuousLinearMap.comp_assoc]
  have hmid : -W ∘L (1 - W† ∘L T) + (1 - W ∘L W†) ∘L T = T - W := by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      one_comp_self, self_comp_one, ContinuousLinearMap.comp_assoc]
    abel
  rw [operatorFrostman_def]
  calc -W + Ds ∘L R ∘L T ∘L D
      = -(Dsi ∘L W ∘L (1 - W† ∘L T) ∘L Qs ∘L D) +
          Dsi ∘L ((1 - W ∘L W†) ∘L T) ∘L Qs ∘L D := by
        conv_lhs => rw [hW_eq, hDs_eq]
    _ = Dsi ∘L (-W ∘L (1 - W† ∘L T) + (1 - W ∘L W†) ∘L T) ∘L Qs ∘L D := by
      simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
    _ = Dsi ∘L (T - W) ∘L Qs ∘L D := by rw [hmid]

/-- **Potapov defect identity.** For any strict contraction `W` (`‖W‖ < 1`) and contraction `T`
(`‖T‖ ≤ 1`),
`1 - T^W ∘L (T^W)† = D_{W*} ∘L (1 - T W†)⁻¹ ∘L (1 - T T†) ∘L ((1 - T W†)⁻¹)† ∘L D_{W*}`. -/
theorem potapov_defect_identity (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    1 - operatorFrostman W T hW hT ∘L (operatorFrostman W T hW hT)† =
      defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L
        (1 - T ∘L T†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L
        defectOp (W†) := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set D : H →L[ℂ] H := defectOp W
  set Ds : H →L[ℂ] H := defectOp (W†)
  set Di : H →L[ℂ] H := ((defectOpInv W hW).symm : H →L[ℂ] H)
  set Dsi : H →L[ℂ] H := ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H)
  set P : H →L[ℂ] H := Dsi ∘L Dsi
  set Q : H →L[ℂ] H := Di ∘L Di
  have hWQ : W ∘L Q = P ∘L W := by
    calc W ∘L (Di ∘L Di) = (W ∘L Di) ∘L Di := by rw [ContinuousLinearMap.comp_assoc]
      _ = (Dsi ∘L W) ∘L Di := by rw [comp_defectOpInv_symm_eq W hW]
      _ = Dsi ∘L (W ∘L Di) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Dsi ∘L (Dsi ∘L W) := by rw [comp_defectOpInv_symm_eq W hW]
      _ = (Dsi ∘L Dsi) ∘L W := by rw [ContinuousLinearMap.comp_assoc]
  have hQWadj : Q ∘L W† = W† ∘L P := by
    calc (Di ∘L Di) ∘L W† = Di ∘L (Di ∘L W†) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Di ∘L (W† ∘L Dsi) := by rw [defectOpInv_symm_comp_adjoint W hW]
      _ = (Di ∘L W†) ∘L Dsi := by rw [ContinuousLinearMap.comp_assoc]
      _ = (W† ∘L Dsi) ∘L Dsi := by rw [defectOpInv_symm_comp_adjoint W hW]
      _ = W† ∘L (Dsi ∘L Dsi) := by rw [ContinuousLinearMap.comp_assoc]
  have hPdef : P - P ∘L W ∘L W† = 1 := by
    calc P - P ∘L W ∘L W† = P ∘L (1 - W ∘L W†) := by
          simp only [ContinuousLinearMap.comp_sub, self_comp_one]
      _ = (Dsi ∘L Dsi) ∘L (Ds ∘L Ds) := by rw [defectOp_adjoint_sq hW.le]
      _ = Dsi ∘L (Dsi ∘L Ds) ∘L Ds := by simp only [ContinuousLinearMap.comp_assoc]
      _ = 1 := by
        rw [defectOpInv_symm_comp (W†) (by simpa using hW), one_comp_self,
          defectOpInv_symm_comp (W†) (by simpa using hW)]
  have hQdef : Q - Q ∘L W† ∘L W = 1 := by
    calc Q - Q ∘L W† ∘L W = Q ∘L (1 - W† ∘L W) := by
          simp only [ContinuousLinearMap.comp_sub, self_comp_one]
      _ = (Di ∘L Di) ∘L (D ∘L D) := by rw [defectOp_sq hW.le]
      _ = Di ∘L (Di ∘L D) ∘L D := by simp only [ContinuousLinearMap.comp_assoc]
      _ = 1 := by
        rw [defectOpInv_symm_comp W hW, one_comp_self, defectOpInv_symm_comp W hW]
  have hcore : (1 - T ∘L W†) ∘L P ∘L (1 - W ∘L T†) - (T - W) ∘L Q ∘L (T† - W†) =
      1 - T ∘L T† := by
    have h1 : (1 - T ∘L W†) ∘L P ∘L (1 - W ∘L T†) =
        P - P ∘L W ∘L T† - T ∘L W† ∘L P + T ∘L Q ∘L W† ∘L W ∘L T† := by
      have hcross : T ∘L W† ∘L P ∘L W ∘L T† = T ∘L Q ∘L W† ∘L W ∘L T† := by
        have h' : (W† ∘L P) ∘L (W ∘L T†) = (Q ∘L W†) ∘L (W ∘L T†) := by rw [hQWadj]
        simpa only [ContinuousLinearMap.comp_assoc] using congrArg (T ∘L ·) h'
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        one_comp_self, self_comp_one, ContinuousLinearMap.comp_assoc]
      rw [hcross]
      abel
    have h2 : (T - W) ∘L Q ∘L (T† - W†) =
        T ∘L Q ∘L T† - T ∘L W† ∘L P - P ∘L W ∘L T† + P ∘L W ∘L W† := by
      have hc1 : T ∘L Q ∘L W† = T ∘L W† ∘L P := by
        simpa only [ContinuousLinearMap.comp_assoc] using congrArg (T ∘L ·) hQWadj
      have hc2 : W ∘L Q ∘L T† = P ∘L W ∘L T† := by
        simpa only [ContinuousLinearMap.comp_assoc] using congrArg (· ∘L T†) hWQ
      have hc3 : W ∘L Q ∘L W† = P ∘L W ∘L W† := by
        simpa only [ContinuousLinearMap.comp_assoc] using congrArg (· ∘L W†) hWQ
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hc1, hc2, hc3]
      abel
    rw [h1, h2]
    have hTdiff : T ∘L Q ∘L T† - T ∘L Q ∘L W† ∘L W ∘L T† = T ∘L T† := by
      calc T ∘L Q ∘L T† - T ∘L Q ∘L W† ∘L W ∘L T†
          = T ∘L (Q - Q ∘L W† ∘L W) ∘L T† := by
            simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
              ContinuousLinearMap.comp_assoc]
        _ = T ∘L T† := by rw [hQdef, one_comp_self]
    calc P - P ∘L W ∘L T† - T ∘L W† ∘L P + T ∘L Q ∘L W† ∘L W ∘L T† -
          (T ∘L Q ∘L T† - T ∘L W† ∘L P - P ∘L W ∘L T† + P ∘L W ∘L W†)
        = (P - P ∘L W ∘L W†) - (T ∘L Q ∘L T† - T ∘L Q ∘L W† ∘L W ∘L T†) := by abel
      _ = 1 - T ∘L T† := by rw [hPdef, hTdiff]
  have hone : (1 : H →L[ℂ] H) =
      Ds ∘L R ∘L ((1 - T ∘L W†) ∘L P ∘L (1 - W ∘L T†)) ∘L R† ∘L Ds := by
    calc (1 : H →L[ℂ] H)
        = (Ds ∘L Dsi) ∘L (Dsi ∘L Ds) := by
          rw [comp_defectOpInv_symm (W†) (by simpa using hW),
            defectOpInv_symm_comp (W†) (by simpa using hW), one_comp_self]
      _ = Ds ∘L (R ∘L (1 - T ∘L W†)) ∘L P ∘L ((1 - W ∘L T†) ∘L R†) ∘L Ds := by
        rw [oneSubAdjointComp_symm_comp W T hW hT, comp_oneSubAdjointComp_symm_adjoint W T hW hT]
        simp only [P, one_comp_self, ContinuousLinearMap.comp_assoc]
      _ = Ds ∘L R ∘L ((1 - T ∘L W†) ∘L P ∘L (1 - W ∘L T†)) ∘L R† ∘L Ds := by
        simp only [ContinuousLinearMap.comp_assoc]
  have hprod : operatorFrostman W T hW hT ∘L (operatorFrostman W T hW hT)† =
      Ds ∘L R ∘L ((T - W) ∘L Q ∘L (T† - W†)) ∘L R† ∘L Ds := by
    rw [operatorFrostman_factor_left W T hW hT]
    simp only [ContinuousLinearMap.adjoint_comp, map_sub, defectOp_adjoint,
      defectOpInv_symm_adjoint, ContinuousLinearMap.comp_assoc]
    rfl
  calc 1 - operatorFrostman W T hW hT ∘L (operatorFrostman W T hW hT)†
      = Ds ∘L R ∘L ((1 - T ∘L W†) ∘L P ∘L (1 - W ∘L T†)) ∘L R† ∘L Ds -
          Ds ∘L R ∘L ((T - W) ∘L Q ∘L (T† - W†)) ∘L R† ∘L Ds := by
        conv_lhs => rw [hone, hprod]
    _ = Ds ∘L R ∘L ((1 - T ∘L W†) ∘L P ∘L (1 - W ∘L T†) -
          (T - W) ∘L Q ∘L (T† - W†)) ∘L R† ∘L Ds := by
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc]
    _ = Ds ∘L R ∘L (1 - T ∘L T†) ∘L R† ∘L Ds := by rw [hcore]

/-- **Resolvent identity for the operator Frostman transform:**
`1 + T^W ∘L W† = D_{W*} ∘L (1 - T ∘L W†)⁻¹ ∘L D_{W*}`. -/
theorem one_add_operatorFrostman_comp_adjoint (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    1 + operatorFrostman W T hW hT ∘L W† =
      defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) ∘L defectOp (W†) := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set Ds : H →L[ℂ] H := defectOp (W†)
  have hR_add : 1 + R ∘L T ∘L W† = R := by
    calc 1 + R ∘L T ∘L W†
        = R ∘L (1 - T ∘L W†) + R ∘L (T ∘L W†) := by
          rw [oneSubAdjointComp_symm_comp W T hW hT]
      _ = R ∘L ((1 - T ∘L W†) + T ∘L W†) := by rw [ContinuousLinearMap.comp_add]
      _ = R := by rw [sub_add_cancel, self_comp_one]
  rw [operatorFrostman_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.neg_comp]
  calc 1 + (-W ∘L W† + (Ds ∘L R ∘L T ∘L defectOp W) ∘L W†)
      = (1 - W ∘L W†) + Ds ∘L R ∘L T ∘L (defectOp W ∘L W†) := by
        simp only [ContinuousLinearMap.comp_assoc, sub_eq_add_neg, add_assoc]
    _ = Ds ∘L Ds + Ds ∘L R ∘L T ∘L (W† ∘L Ds) := by
      rw [defectOp_adjoint_sq hW.le, defectOp_comp_adjoint hW.le]
    _ = Ds ∘L (1 + R ∘L T ∘L W†) ∘L Ds := by
      simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
        one_comp_self, ContinuousLinearMap.comp_assoc]
    _ = Ds ∘L R ∘L Ds := by rw [hR_add]

/-- **General Crofoot resolvent identity** for any strict contraction `W` (`‖W‖ < 1`) and
contraction `T` (`‖T‖ ≤ 1`):
`((1 - T W†)⁻¹)† ∘L (1 - W ∘L T† ∘L T ∘L W†) ∘L (1 - T W†)⁻¹ =`
`(1 - T W†)⁻¹ + ((1 - T W†)⁻¹)† ∘L W ∘L T†`. -/
theorem crofoot_resolvent_identity_general (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L (1 - W ∘L T† ∘L T ∘L W†) ∘L
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) =
      ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) +
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L W ∘L T† := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  have hmid : (1 - W ∘L T†) ∘L (R + R† ∘L W ∘L T†) ∘L (1 - T ∘L W†) =
      1 - W ∘L T† ∘L T ∘L W† := by
    have h1 : (1 - W ∘L T†) ∘L R ∘L (1 - T ∘L W†) = 1 - W ∘L T† := by
      rw [oneSubAdjointComp_symm_comp W T hW hT, self_comp_one]
    have h2 : (1 - W ∘L T†) ∘L (R† ∘L W ∘L T†) ∘L (1 - T ∘L W†) =
        W ∘L T† - W ∘L T† ∘L T ∘L W† := by
      calc (1 - W ∘L T†) ∘L (R† ∘L W ∘L T†) ∘L (1 - T ∘L W†)
          = ((1 - W ∘L T†) ∘L R†) ∘L (W ∘L T†) ∘L (1 - T ∘L W†) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = (W ∘L T†) ∘L (1 - T ∘L W†) := by
          rw [comp_oneSubAdjointComp_symm_adjoint W T hW hT, one_comp_self]
        _ = W ∘L T† - W ∘L T† ∘L T ∘L W† := by
          simp only [ContinuousLinearMap.comp_sub, self_comp_one,
            ContinuousLinearMap.comp_assoc]
    calc (1 - W ∘L T†) ∘L (R + R† ∘L W ∘L T†) ∘L (1 - T ∘L W†)
        = (1 - W ∘L T†) ∘L R ∘L (1 - T ∘L W†) +
            (1 - W ∘L T†) ∘L (R† ∘L W ∘L T†) ∘L (1 - T ∘L W†) := by
          simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      _ = (1 - W ∘L T†) + (W ∘L T† - W ∘L T† ∘L T ∘L W†) := by rw [h1, h2]
      _ = 1 - W ∘L T† ∘L T ∘L W† := by abel
  calc R† ∘L (1 - W ∘L T† ∘L T ∘L W†) ∘L R
      = R† ∘L ((1 - W ∘L T†) ∘L (R + R† ∘L W ∘L T†) ∘L (1 - T ∘L W†)) ∘L R := by rw [hmid]
    _ = (R† ∘L (1 - W ∘L T†)) ∘L (R + R† ∘L W ∘L T†) ∘L ((1 - T ∘L W†) ∘L R) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = R + R† ∘L W ∘L T† := by
      rw [oneSubAdjointComp_symm_adjoint_comp W T hW hT, comp_oneSubAdjointComp_symm W T hW hT,
        one_comp_self, self_comp_one]

/-- **Crofoot resolvent identity for isometries.** When `T† ∘L T = 1`,
`((1 - T W†)⁻¹)† ∘L (1 - W ∘L W†) ∘L (1 - T W†)⁻¹ = (1 - T W†)⁻¹ + ((1 - T W†)⁻¹)† ∘L W ∘L T†`. -/
theorem crofoot_resolvent_identity (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1)
    (hiso : T† ∘L T = 1) :
    ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L (1 - W ∘L W†) ∘L
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) =
      ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) +
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L W ∘L T† := by
  have h := crofoot_resolvent_identity_general W T hW hT
  have hmid : W ∘L T† ∘L T ∘L W† = W ∘L W† := by
    calc W ∘L T† ∘L T ∘L W† = W ∘L (T† ∘L T) ∘L W† := by simp only [ContinuousLinearMap.comp_assoc]
      _ = W ∘L W† := by rw [hiso, one_comp_self]
  rwa [hmid] at h

/-- **Symmetric Crofoot resolvent identity for isometries.** When `T† ∘L T = 1`,
`((1 - T W†)⁻¹)† ∘L (1 - W ∘L W†) ∘L (1 - T W†)⁻¹ = (1 - T W†)⁻¹ + ((1 - T W†)⁻¹)† - 1`. -/
theorem crofoot_resolvent_identity_symm (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1)
    (hiso : T† ∘L T = 1) :
    ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† ∘L (1 - W ∘L W†) ∘L
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) =
      ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) +
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)† - 1 := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  have hWT : R† ∘L W ∘L T† = R† - 1 := by
    have h1 : R† - R† ∘L W ∘L T† = 1 := by
      simpa only [R, ContinuousLinearMap.comp_sub, self_comp_one, ContinuousLinearMap.comp_assoc]
        using oneSubAdjointComp_symm_adjoint_comp W T hW hT
    calc R† ∘L W ∘L T† = R† - (R† - R† ∘L W ∘L T†) := by abel
      _ = R† - 1 := by rw [h1]
  rw [crofoot_resolvent_identity W T hW hT hiso, hWT, add_sub_assoc]

/-- **Crofoot intertwining identity for isometries.** When `T† ∘L T = 1`,
`(T^W)† ∘L D_{W*} ∘L (1 - T W†)⁻¹ = D_W ∘L (1 - T† W)⁻¹ ∘L T†`. -/
theorem adjoint_operatorFrostman_comp_defectOp_symm (W T : H →L[ℂ] H) (hW : ‖W‖ < 1)
    (hT : ‖T‖ ≤ 1) (hiso : T† ∘L T = 1) :
    (operatorFrostman W T hW hT)† ∘L defectOp (W†) ∘L
        ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H) =
      defectOp W ∘L
        ((oneSubAdjointComp (W†) (T†) (by simpa using hW) (by simpa using hT)).symm : H →L[ℂ] H) ∘L
        T† := by
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set Q : H →L[ℂ] H :=
    ((oneSubAdjointComp (W†) (T†) (by simpa using hW) (by simpa using hT)).symm : H →L[ℂ] H)
  have hadj : (operatorFrostman W T hW hT)† =
      defectOp W ∘L Q ∘L (T† - W†) ∘L
        ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H) := by
    have h := congrArg ContinuousLinearMap.adjoint (operatorFrostman_factor_right W T hW hT)
    simpa [Q, ContinuousLinearMap.adjoint_comp, map_sub, defectOp_adjoint,
      defectOpInv_symm_adjoint, ContinuousLinearMap.comp_assoc] using h
  have hfactor : (T† - W†) ∘L R = T† := by
    calc (T† - W†) ∘L R = (T† ∘L (1 - T ∘L W†)) ∘L R := by
          simp only [ContinuousLinearMap.comp_sub, self_comp_one]
          rw [← ContinuousLinearMap.comp_assoc, hiso, one_comp_self]
      _ = T† ∘L ((1 - T ∘L W†) ∘L R) := by rw [ContinuousLinearMap.comp_assoc]
      _ = T† := by rw [comp_oneSubAdjointComp_symm W T hW hT, self_comp_one]
  calc (operatorFrostman W T hW hT)† ∘L defectOp (W†) ∘L R
      = defectOp W ∘L Q ∘L (T† - W†) ∘L
          (((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H) ∘L defectOp (W†)) ∘L R := by
        rw [hadj]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = defectOp W ∘L Q ∘L ((T† - W†) ∘L R) := by
      rw [defectOpInv_symm_comp (W†) (by simpa using hW), one_comp_self]
    _ = defectOp W ∘L Q ∘L T† := by rw [hfactor]

/-- The operator Frostman transform preserves contractions: `‖T^W‖ ≤ 1` whenever `‖W‖ < 1` and
`‖T‖ ≤ 1`. -/
theorem norm_operatorFrostman_le_one (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    ‖operatorFrostman W T hW hT‖ ≤ 1 := by
  rw [← ContinuousLinearMap.self_comp_adjoint_le_one_iff, ← sub_nonneg,
    potapov_defect_identity W T hW hT, ContinuousLinearMap.nonneg_iff_isPositive]
  set A : H →L[ℂ] H := defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  have hpos : (1 - T ∘L T†).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (one_sub_comp_adjoint_nonneg hT)
  have hconj : (A ∘L (1 - T ∘L T†) ∘L A†).IsPositive := hpos.conj_adjoint A
  simpa only [A, ContinuousLinearMap.adjoint_comp, defectOp_adjoint,
    ContinuousLinearMap.comp_assoc] using hconj

/-- The operator Frostman transform preserves unitaries: if `T ∘L T† = 1` and `T† ∘L T = 1`, then
`T^W ∘L (T^W)† = 1` and `(T^W)† ∘L T^W = 1`. -/
theorem unitary_operatorFrostman (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1)
    (hU : T ∘L T† = 1 ∧ T† ∘L T = 1) :
    operatorFrostman W T hW hT ∘L (operatorFrostman W T hW hT)† = 1 ∧
      (operatorFrostman W T hW hT)† ∘L operatorFrostman W T hW hT = 1 := by
  have hright : ∀ (W' T' : H →L[ℂ] H) (hW' : ‖W'‖ < 1) (hT' : ‖T'‖ ≤ 1),
      T' ∘L T'† = 1 → operatorFrostman W' T' hW' hT' ∘L (operatorFrostman W' T' hW' hT')† = 1 := by
    intro W' T' hW' hT' h1
    have hp := potapov_defect_identity W' T' hW' hT'
    simp only [h1, sub_self, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at hp
    exact (sub_eq_zero.mp hp).symm
  refine ⟨hright W T hW hT hU.1, ?_⟩
  have hdual := hright (W†) (T†) (by simpa using hW) (by simpa using hT) (by simpa using hU.2)
  simpa [← operatorFrostman_adjoint W T hW hT] using hdual

/-- The operator Frostman transform preserves strict contractions: `‖T^W‖ < 1` whenever `‖W‖ < 1`
and `‖T‖ < 1`. -/
theorem norm_operatorFrostman_lt_one (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ < 1) :
    ‖operatorFrostman W T hW hT.le‖ < 1 := by
  set S : H →L[ℂ] H := operatorFrostman W T hW hT.le
  set A : H →L[ℂ] H := defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT.le).symm : H →L[ℂ] H)
  set Ainv : H →L[ℂ] H :=
    (1 - T ∘L W†) ∘L ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H)
  have hAAinv : A ∘L Ainv = 1 := by
    calc A ∘L Ainv
        = defectOp (W†) ∘L (((oneSubAdjointComp W T hW hT.le).symm : H →L[ℂ] H) ∘L
            (1 - T ∘L W†)) ∘L ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H) := by
          simp only [A, Ainv, ContinuousLinearMap.comp_assoc]
      _ = 1 := by
        rw [oneSubAdjointComp_symm_comp W T hW hT.le, one_comp_self,
          comp_defectOpInv_symm (W†) (by simpa using hW)]
  have hBleft : Ainv† ∘L A† = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint hAAinv
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] using h
  set M : ℝ := max ‖Ainv†‖ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hB_le_M : ‖Ainv†‖ ≤ M := le_max_left _ _
  set c : ℝ := (1 - ‖T‖ ^ 2) / M ^ 2
  have hTsq_lt : ‖T‖ ^ 2 < 1 := by nlinarith [norm_nonneg T]
  have hc_pos : 0 < c := div_pos (by linarith) (sq_pos_of_pos hMpos)
  have hc_le : c ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hMpos)]
    have hMsq : 1 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖T‖]
  have hbound : ∀ x : H, ‖(S†) x‖ ≤ Real.sqrt (1 - c) * ‖x‖ := by
    intro x
    set y : H := (A†) x
    have hx_le : ‖x‖ ≤ M * ‖y‖ := by
      have hx_eq : (Ainv†) y = x := by
        simpa [y] using DFunLike.congr_fun hBleft x
      calc ‖x‖ = ‖(Ainv†) y‖ := by rw [hx_eq]
        _ ≤ ‖Ainv†‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right hB_le_M (norm_nonneg y)
    have hy_sq : ‖x‖ ^ 2 / M ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hMpos)]
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hquad_S : ‖x‖ ^ 2 - ‖(S†) x‖ ^ 2 = RCLike.re ⟪(1 - S ∘L S†) x, x⟫_ℂ := by
      rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left, map_sub,
        inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
    have hquad_T : RCLike.re ⟪(1 - T ∘L T†) y, y⟫_ℂ = ‖y‖ ^ 2 - ‖(T†) y‖ ^ 2 := by
      rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left, map_sub,
        inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
    have hpot_x : ‖x‖ ^ 2 - ‖(S†) x‖ ^ 2 = ‖y‖ ^ 2 - ‖(T†) y‖ ^ 2 := by
      rw [hquad_S, potapov_defect_identity W T hW hT.le, ← hquad_T]
      have hAeq : defectOp (W†) ∘L ((oneSubAdjointComp W T hW hT.le).symm : H →L[ℂ] H) ∘L
          (1 - T ∘L T†) ∘L ((oneSubAdjointComp W T hW hT.le).symm : H →L[ℂ] H)† ∘L
          defectOp (W†) = A ∘L (1 - T ∘L T†) ∘L A† := by
        simp only [A, ContinuousLinearMap.adjoint_comp, defectOp_adjoint,
          ContinuousLinearMap.comp_assoc]
      have hA_eq_apply : (A ∘L (1 - T ∘L T†) ∘L A†) x = A ((1 - T ∘L T†) y) := rfl
      rw [hAeq, hA_eq_apply, ← ContinuousLinearMap.adjoint_inner_right]
    have hTy_le : ‖(T†) y‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : ‖(T†) y‖ ≤ ‖T‖ * ‖y‖ := by
        simpa using ContinuousLinearMap.le_opNorm (T†) y
      nlinarith [norm_nonneg ((T†) y), norm_nonneg T, norm_nonneg y]
    have hSsq_le : ‖(S†) x‖ ^ 2 ≤ (1 - c) * ‖x‖ ^ 2 := by
      have h1 : (1 - ‖T‖ ^ 2) * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖(S†) x‖ ^ 2 := by linarith
      have h2 : c * ‖x‖ ^ 2 ≤ (1 - ‖T‖ ^ 2) * ‖y‖ ^ 2 := by
        calc c * ‖x‖ ^ 2 = (1 - ‖T‖ ^ 2) * (‖x‖ ^ 2 / M ^ 2) := by
              dsimp only [c]; ring
          _ ≤ (1 - ‖T‖ ^ 2) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hy_sq (by linarith)
      linarith
    have hsq_eq : (Real.sqrt (1 - c) * ‖x‖) ^ 2 = (1 - c) * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      (hsq_eq ▸ hSsq_le)
  have hnorm_le : ‖S‖ ≤ Real.sqrt (1 - c) := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint S]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  have hsqrt_lt : Real.sqrt (1 - c) < 1 := by
    nth_rw 2 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact hnorm_le.trans_lt hsqrt_lt

/-- **Involution property of the operator Frostman transform:** `(T^W)^{-W} = T` for every strict
contraction `W` (`‖W‖ < 1`) and contraction `T` (`‖T‖ ≤ 1`). -/
theorem operatorFrostman_involution (W T : H →L[ℂ] H) (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1) :
    operatorFrostman (-W) (operatorFrostman W T hW hT) (by simpa using hW)
      (norm_operatorFrostman_le_one W T hW hT) = T := by
  set S : H →L[ℂ] H := operatorFrostman W T hW hT
  set hWn : ‖-W‖ < 1 := by simpa using hW
  set hS : ‖S‖ ≤ 1 := norm_operatorFrostman_le_one W T hW hT
  set R : H →L[ℂ] H := ((oneSubAdjointComp W T hW hT).symm : H →L[ℂ] H)
  set R' : H →L[ℂ] H := ((oneSubAdjointComp (-W) S hWn hS).symm : H →L[ℂ] H)
  set D : H →L[ℂ] H := defectOp W
  set Ds : H →L[ℂ] H := defectOp (W†)
  set Di : H →L[ℂ] H := ((defectOpInv W hW).symm : H →L[ℂ] H)
  set Dsi : H →L[ℂ] H := ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H)
  have hR'_inv : R' ∘L (Ds ∘L R ∘L Ds) = 1 := by
    have h1 := oneSubAdjointComp_symm_comp (-W) S hWn hS
    have h2 : 1 - S ∘L (-W)† = 1 + S ∘L W† := by
      simp [map_neg, ContinuousLinearMap.comp_neg, sub_neg_eq_add]
    rw [h2, one_add_operatorFrostman_comp_adjoint W T hW hT] at h1
    exact h1
  have hR'_eq : R' = Dsi ∘L (1 - T ∘L W†) ∘L Dsi := by
    have hmid : (Ds ∘L R ∘L Ds) ∘L (Dsi ∘L (1 - T ∘L W†) ∘L Dsi) = 1 := by
      calc (Ds ∘L R ∘L Ds) ∘L (Dsi ∘L (1 - T ∘L W†) ∘L Dsi)
          = Ds ∘L R ∘L (Ds ∘L Dsi) ∘L (1 - T ∘L W†) ∘L Dsi := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = Ds ∘L (R ∘L (1 - T ∘L W†)) ∘L Dsi := by
          rw [comp_defectOpInv_symm (W†) (by simpa using hW),
            one_comp_self, ContinuousLinearMap.comp_assoc]
        _ = 1 := by
          rw [oneSubAdjointComp_symm_comp W T hW hT, one_comp_self,
            comp_defectOpInv_symm (W†) (by simpa using hW)]
    calc R' = R' ∘L ((Ds ∘L R ∘L Ds) ∘L (Dsi ∘L (1 - T ∘L W†) ∘L Dsi)) := by
          rw [hmid, self_comp_one]
      _ = (R' ∘L (Ds ∘L R ∘L Ds)) ∘L (Dsi ∘L (1 - T ∘L W†) ∘L Dsi) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = Dsi ∘L (1 - T ∘L W†) ∘L Dsi := by
        rw [hR'_inv, one_comp_self]
  have hSW : S - (-W) = Ds ∘L R ∘L T ∘L D := by
    dsimp only [S]
    rw [sub_neg_eq_add, operatorFrostman_def]
    abel
  rw [operatorFrostman_factor_left (-W) S hWn hS]
  have hDneg : defectOp ((-W)†) = Ds := by simp [Ds]
  have hDineg : ((defectOpInv (-W) hWn).symm : H →L[ℂ] H) = Di := defectOpInv_neg_symm W hW
  rw [hDneg, hDineg, hSW]
  change Ds ∘L R' ∘L (Ds ∘L R ∘L T ∘L D) ∘L Di = T
  rw [hR'_eq]
  calc Ds ∘L (Dsi ∘L (1 - T ∘L W†) ∘L Dsi) ∘L (Ds ∘L R ∘L T ∘L D) ∘L Di
      = (Ds ∘L Dsi) ∘L (1 - T ∘L W†) ∘L (Dsi ∘L Ds) ∘L R ∘L T ∘L (D ∘L Di) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = ((1 - T ∘L W†) ∘L R) ∘L T := by
      rw [comp_defectOpInv_symm (W†) (by simpa using hW),
        defectOpInv_symm_comp (W†) (by simpa using hW),
        comp_defectOpInv_symm W hW, one_comp_self,
        one_comp_self, self_comp_one,
        ContinuousLinearMap.comp_assoc]
    _ = T := by rw [comp_oneSubAdjointComp_symm W T hW hT, one_comp_self]

end OperatorFrostman

section ConcreteWitness

open scoped ComplexOrder

private lemma euclFin2_ext {A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (h0 : A (EuclideanSpace.single 0 1) = B (EuclideanSpace.single 0 1))
    (h1 : A (EuclideanSpace.single 1 1) = B (EuclideanSpace.single 1 1)) : A = B := by
  ext x
  have hx : x = x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      x.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_add, map_smul, h0, h1]

/-- Non-degenerate 2D non-normal contraction witness on `EuclideanSpace ℂ (Fin 2)`: the off-diagonal
shift `W₂ (x₀, x₁) = (0, x₀ / 2)` satisfies `‖W₂‖ < 1`, `W₂† ∘L W₂ ≠ W₂ ∘L W₂†`,
`defectOp W₂ ≠ defectOp (W₂†)`, and its operator Frostman transform of `1` is the explicit
non-trivial unitary rotation sending `e₀ ↦ (√3 / 2) • e₀ - (1 / 2) • e₁` and
`e₁ ↦ (1 / 2) • e₀ + (√3 / 2) • e₁`. -/
theorem exists_nonnormal_defectOp_frostman_witness :
    ∃ (W T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hW : ‖W‖ < 1) (hT : ‖T‖ ≤ 1),
      W† ∘L W ≠ W ∘L W† ∧
      defectOp W ≠ defectOp (W†) ∧
      operatorFrostman W T hW hT ≠ T ∧
      operatorFrostman W T hW hT ≠ -W ∧
      operatorFrostman W T hW hT ∘L (operatorFrostman W T hW hT)† = 1 ∧
      operatorFrostman W T hW hT (EuclideanSpace.single 0 1) =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1 -
          (1 / 2 : ℂ) • EuclideanSpace.single 1 1 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
  let W : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / 2 : ℂ) • innerSL ℂ e₀).smulRight e₁
  have hWe₀ : W e₀ = (1 / 2 : ℂ) • e₁ := by simp [W, hnorm_e₀]
  have hWe₁ : W e₁ = 0 := by simp [W, he₀₁]
  have hWnorm : ‖W‖ < 1 := by
    have hle : ‖W‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound W (by norm_num) fun x ↦ ?_
      simp only [W, ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, norm_smul, hnorm_e₁, mul_one]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hcs : ‖⟪e₀, x⟫_ℂ‖ ≤ ‖x‖ := by
        simpa [hnorm_e₀] using norm_inner_le_norm e₀ x
      linarith
    linarith
  have hWadj_e₀ : (W†) e₀ = 0 := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [W, inner_smul_right, he₀₁]
  have hWadj_e₁ : (W†) e₁ = (1 / 2 : ℂ) • e₀ := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [W, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, inner_smul_right, inner_smul_left, he₁₁, mul_one, map_div₀, map_one,
      map_ofNat]
  have hnonnormal : W† ∘L W ≠ W ∘L W† := by
    intro heq
    have h0 := DFunLike.congr_fun heq e₀
    simp only [ContinuousLinearMap.comp_apply, hWe₀, map_smul, hWadj_e₁, hWadj_e₀, map_zero,
      smul_smul] at h0
    have hnorm := congrArg norm h0
    simp only [norm_smul, hnorm_e₀, norm_zero, mul_one] at hnorm
    norm_num at hnorm
  have hdef_ne : defectOp W ≠ defectOp (W†) := by
    intro heq
    have hsq : defectOp W ∘L defectOp W = defectOp (W†) ∘L defectOp (W†) := by rw [heq]
    rw [defectOp_sq hWnorm.le, defectOp_adjoint_sq hWnorm.le] at hsq
    exact hnonnormal (sub_right_inj.mp hsq)
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (innerSL ℂ e₀).smulRight e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (innerSL ℂ e₁).smulRight e₁
  have hP₀_pos : P₀.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, P₀, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left, inner_smul_right]
      rw [← inner_conj_symm e₀ x, starRingEnd_self_apply, mul_comm]
    · simp only [ContinuousLinearMap.reApplyInnerSelf, P₀, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left]
      rw [← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  have hP₁_pos : P₁.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, P₁, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left, inner_smul_right]
      rw [← inner_conj_symm e₁ x, starRingEnd_self_apply, mul_comm]
    · simp only [ContinuousLinearMap.reApplyInnerSelf, P₁, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left]
      rw [← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  have hP₀_e₀ : P₀ e₀ = e₀ := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he₀₀, one_smul]
  have hP₀_e₁ : P₀ e₁ = 0 := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he₀₁, zero_smul]
  have hP₁_e₀ : P₁ e₀ = 0 := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he₁₀, zero_smul]
  have hP₁_e₁ : P₁ e₁ = e₁ := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he₁₁, one_smul]
  let a : ℝ := Real.sqrt 3 / 2
  have ha_nonneg : 0 ≤ (a : ℂ) := Complex.zero_le_real.mpr (by positivity)
  have ha_sq : (a : ℂ) * (a : ℂ) = (3 / 4 : ℂ) := by
    have hreal : a * a = 3 / 4 := by
      dsimp only [a]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← Complex.ofReal_mul, hreal]
    norm_num
  let D₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (a : ℂ) • P₀ + P₁
  let D₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := P₀ + (a : ℂ) • P₁
  have hD₀_e₀ : D₀ e₀ = (a : ℂ) • e₀ := by
    rw [add_apply, smul_apply, hP₀_e₀, hP₁_e₀, add_zero]
  have hD₀_e₁ : D₀ e₁ = e₁ := by
    rw [add_apply, smul_apply, hP₀_e₁, hP₁_e₁, smul_zero, zero_add]
  have hD₁_e₀ : D₁ e₀ = e₀ := by
    rw [add_apply, smul_apply, hP₀_e₀, hP₁_e₀, smul_zero, add_zero]
  have hD₁_e₁ : D₁ e₁ = (a : ℂ) • e₁ := by
    rw [add_apply, smul_apply, hP₀_e₁, hP₁_e₁, zero_add]
  have hD₀_eq : defectOp W = D₀ := by
    refine ((ContinuousLinearMap.eq_posSqrt_iff (one_sub_adjoint_comp_nonneg hWnorm.le)).mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((hP₀_pos.smul_of_nonneg ha_nonneg).add hP₁_pos), ?_⟩).symm
    refine euclFin2_ext ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, hD₀_e₀, map_smul, hD₀_e₀, smul_smul, ha_sq,
        sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, hWe₀, map_smul, hWadj_e₁,
        smul_smul]
      ext i; fin_cases i <;> simp [e₀]; norm_num
    · rw [ContinuousLinearMap.comp_apply, hD₀_e₁, hD₀_e₁, sub_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, hWe₁, map_zero, sub_zero]
  have hD₁_eq : defectOp (W†) = D₁ := by
    have hpos : 0 ≤ 1 - (W†)† ∘L W† := by
      simpa using one_sub_comp_adjoint_nonneg hWnorm.le
    refine ((ContinuousLinearMap.eq_posSqrt_iff hpos).mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (hP₀_pos.add (hP₁_pos.smul_of_nonneg ha_nonneg)), ?_⟩).symm
    refine euclFin2_ext ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, hD₁_e₀, hD₁_e₀, sub_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_adjoint, hWadj_e₀, map_zero,
        sub_zero]
    · rw [ContinuousLinearMap.comp_apply, hD₁_e₁, map_smul, hD₁_e₁, smul_smul, ha_sq,
        sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_adjoint, hWadj_e₁, map_smul, hWe₀, smul_smul]
      ext i; fin_cases i <;> simp [e₁]; norm_num
  have hTnorm : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hWadj_sq : W† ∘L W† = 0 := by
    refine euclFin2_ext ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, hWadj_e₀, map_zero, zero_apply]
    · rw [ContinuousLinearMap.comp_apply, hWadj_e₁, map_smul, hWadj_e₀, smul_zero, zero_apply]
  have hR_eq : ((oneSubAdjointComp W 1 hWnorm hTnorm).symm :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 + W† := by
    have hprod : ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - 1 ∘L W†) ∘L
        (1 + W†) = 1 := by
      rw [one_comp_self, ContinuousLinearMap.sub_comp, one_comp_self,
        ContinuousLinearMap.comp_add, self_comp_one, hWadj_sq]
      abel
    calc ((oneSubAdjointComp W 1 hWnorm hTnorm).symm :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        = ((oneSubAdjointComp W 1 hWnorm hTnorm).symm :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
            ((1 - 1 ∘L W†) ∘L (1 + W†)) := by
          rw [hprod, self_comp_one]
      _ = (((oneSubAdjointComp W 1 hWnorm hTnorm).symm :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L (1 - 1 ∘L W†)) ∘L
            (1 + W†) := by
        rw [ContinuousLinearMap.comp_assoc]
      _ = 1 + W† := by
        rw [oneSubAdjointComp_symm_comp W 1 hWnorm hTnorm, one_comp_self]
  have hFe₀ : operatorFrostman W 1 hWnorm hTnorm e₀ =
      (a : ℂ) • e₀ - (1 / 2 : ℂ) • e₁ := by
    have hR_e₀ : ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + W†) e₀ = e₀ := by
      rw [add_apply, one_apply_eq_self, hWadj_e₀, add_zero]
    rw [operatorFrostman_def, hD₀_eq, hD₁_eq, hR_eq, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, hD₀_e₀, map_smul, hR_e₀, map_smul,
      hD₁_e₀, hWe₀]
    abel
  have hU : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
        ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))†) = 1 ∧
      ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))†) ∘L
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
    simp [ContinuousLinearMap.adjoint_one, one_comp_self]
  have hF_unit : operatorFrostman W 1 hWnorm hTnorm ∘L (operatorFrostman W 1 hWnorm hTnorm)† = 1 :=
    (unitary_operatorFrostman W 1 hWnorm hTnorm hU).1
  have hF_ne_one : operatorFrostman W 1 hWnorm hTnorm ≠ 1 := by
    intro heq
    have h0 : operatorFrostman W 1 hWnorm hTnorm e₀ = e₀ := by simp [heq]
    rw [hFe₀] at h0
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
    simp [e₀, e₁] at hcoord
  have hF_ne_negW : operatorFrostman W 1 hWnorm hTnorm ≠ -W := by
    intro heq
    have h0 : operatorFrostman W 1 hWnorm hTnorm e₀ = -(1 / 2 : ℂ) • e₁ := by
      simp [heq, hWe₀]
    rw [hFe₀] at h0
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    have ha_pos : a ≠ 0 := by
      dsimp only [a]
      positivity
    exact ha_pos (by simpa [e₀, e₁] using hcoord)
  exact ⟨W, 1, hWnorm, hTnorm, hnonnormal, hdef_ne, hF_ne_one, hF_ne_negW, hF_unit, hFe₀⟩

end ConcreteWitness

end VectorHardy
