module

public import PaperLib.Analysis.Matrix.Wirtinger
public import PaperLib.NumberTheory.Automorphic.Factor
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SiegelPicardDomain
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SimilitudeTubeDomain
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Canonical Automorphy Factors and Holomorphic Jacobians on Unitary Tubes

Canonical matrix-valued (`λ`, `μ`, and paired `GL × GL`) and Shimura weight-`(k₁, k₂)` automorphy
factors for positive similitude unitary groups `GU^+(J_I)` on `HermitianUpperHalfSpace I` and
`GU^+(S_{γ₀})` on general-signature unitary tube domains `UnitaryTubeSpace γ₀`, together with the
weight slash operators, Shimura's determinant relation, complex Fréchet derivatives and Jacobian
determinants, invariant Hermitian volume density, and pullback of top-degree holomorphic forms.

All results are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitarySimilitude.tubeLambdaGL`, `tubeMuGL`, `tubeAutomorphyFactor`,
  `tubeWeightFactor`, `tubeWeightSlash`
* `PaperLib.UnitarySimilitude.hermitianLambdaGL`, `hermitianMuGL`, `hermitianAutomorphyFactor`,
  `hermitianWeightFactor`, `hermitianWeightSlash`
* `PaperLib.UnitarySimilitude.hermitianLeftFactor`, `hermitianActFDeriv`, `tubeLeftFactor`,
  `tubeActFDeriv`, `matrixEntryBasis`

## Main results

* `PaperLib.UnitarySimilitude.det_mul_det_tubeLambda_eq_pow_mul_det_tubeMu`,
  `PaperLib.UnitarySimilitude.det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu`
* `PaperLib.UnitarySimilitude.hasFDerivAt_splitUnitaryAct`,
  `PaperLib.UnitarySimilitude.det_hermitianActFDeriv_eq_weightFactor`
* `PaperLib.UnitarySimilitude.hasFDerivAt_tubeAct`,
  `PaperLib.UnitarySimilitude.det_tubeActFDeriv_eq_weightFactor`,
  `PaperLib.UnitarySimilitude.invariant_hermitian_volume_density`
* `PaperLib.UnitarySimilitude.hermitianTopForm_pullback_eq_weightSlash`,
  `PaperLib.UnitarySimilitude.tubeTopForm_pullback_eq_weightSlash`

## References

* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs, vol. 82, American Mathematical Society, Providence, RI, 2000.
-/

public section

noncomputable section

open Matrix
open UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.UnitarySimilitude

private abbrev MTube (s t : Type*) := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ

private lemma mul_inv_mat {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (h : IsUnit M) : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp h)

private lemma inv_mul_mat {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (h : IsUnit M) : M⁻¹ * M = 1 := nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp h)

private lemma det_ne_zero_of_isUnit_mat {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hM).ne_zero

private lemma isUnitarySimilitude_GUPos {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} [HasFaithfulSMulForm S] (α : GUPos S) :
    IsUnitarySimilitude S (α.1.1 : Matrix m m ℂ) (similitudeReal α : ℂ) := by
  rw [isUnitarySimilitude_iff, ofReal_similitudeReal]; exact mul_form_mul_conjTranspose α.1

private lemma skewTubeForm_det_ne_zero (s : Type*) [Fintype s] [DecidableEq s]
    {t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) :
    (skewTubeForm s (γ₀ : Matrix t t ℂ)).det ≠ 0 := by
  rw [← coe_skewTubeFormGL s γ₀]; exact det_ne_zero_of_isUnit_mat (Units.isUnit _)

private lemma star_det_mul_det_of_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : S.det ≠ 0) {A : Matrix m m ℂ} {ν : ℂ}
    (hA : Aᴴ * S * A = ν • S) : A.det * star A.det = ν ^ Fintype.card m := by
  have hd := congrArg Matrix.det hA
  rw [det_mul, det_mul, det_conjTranspose, det_smul] at hd
  exact mul_right_cancel₀ hS (by linear_combination hd)

private lemma star_det_mul_det_of_isUnitarySimilitude {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : S.det ≠ 0) {A : Matrix m m ℂ} {ν : ℝ}
    (hA : IsUnitarySimilitude S A (ν : ℂ)) : A.det * star A.det = (ν : ℂ) ^ Fintype.card m :=
  mul_right_cancel₀ hS <| by
    have hd := congrArg Matrix.det (isUnitarySimilitude_iff.mp hA)
    rw [det_mul, det_mul, det_conjTranspose, det_smul] at hd; linear_combination hd

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma zpow_neg_field {K : Type*} [Field K] (z : K) (n : ℤ) : z ^ (-n) = (z ^ n)⁻¹ :=
  zpow_neg z n

private lemma zpow_mul_field {K : Type*} [Field K] (z : K) (a b : ℤ) :
    z ^ (a * b) = (z ^ a) ^ b := zpow_mul z a b

/-! ### 1. Denominator Invertibility, `MulAction`, and Shimura's Determinant Law -/

section SimilitudeTubeInvertibility
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

private lemma det_neg_gamma_ne_zero (γ₀ : GL t ℂ) : (-(γ₀ : Matrix t t ℂ)).det ≠ 0 := by
  rw [det_neg]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (det_ne_zero_of_isUnit_mat (Units.isUnit γ₀))

private lemma norm_sq_det_GUPos_tube [Nonempty s] {γ₀ : GL t ℂ}
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) :
    ‖(α.1.1 : MTube s t).det‖ ^ 2 = similitudeReal α ^ (2 * Fintype.card s + Fintype.card t) := by
  rw [norm_sq_eq_re_mul_star,
    star_det_mul_det_of_isUnitarySimilitude (skewTubeForm_det_ne_zero s γ₀)
    (isUnitarySimilitude_GUPos α), ← Complex.ofReal_pow, Complex.ofReal_re,
    show Fintype.card ((s ⊕ t) ⊕ s) = 2 * Fintype.card s + Fintype.card t by
      simp only [Fintype.card_sum]; omega]

/-- Under `-i γ₀ > 0` and `ν > 0`, `λ(α, Z)` is invertible on `UnitaryTubeDomain γ₀`. -/
theorem isUnit_tubeLambda_of_isUnitarySimilitude {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) {Z : Matrix (s ⊕ t) s ℂ}
    (hZ : IsInUnitaryTubeDomain γ₀ Z) {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix _ _ ℂ) (ν : ℂ)) : IsUnit (tubeLambda γ₀ (α : Matrix _ _ ℂ) Z) := by
  have hB := congrArg Matrix.det (mul_tubeBMatrix hγ_pos hZ hν hα)
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_tubeBMatrix, det_tubeBMatrix,
    det_smul, det_smul] at hB
  have hdet_conj : (tubeLambdaConj γ₀ (α : MTube s t) Z).det ≠ 0 := fun h0 ↦
    mul_ne_zero (det_ne_zero_of_isUnit_mat (Units.isUnit α)) (mul_ne_zero
      (det_neg_gamma_ne_zero γ₀) (mul_ne_zero (pow_ne_zero (Fintype.card s)
        (neg_ne_zero.mpr Complex.I_ne_zero))
        (det_ne_zero_of_isUnit_mat (isInUnitaryTubeDomain_iff.mp hZ).isUnit)))
      (by simpa [h0] using hB)
  rw [tubeLambda_def]; exact (RingHom.mapMatrix (starRingEnd ℂ)).isUnit_map
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_conj))

/-- Invertibility of `λ(α, Z)` for every `α ∈ GU^+(S_{γ₀})` and `Z : UnitaryTubeSpace γ₀`. -/
theorem isUnit_tubeLambda_of_pos_similitude [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    IsUnit (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val) :=
  isUnit_tubeLambda_of_isUnitarySimilitude hγ_pos Z.isIn_domain (similitudeReal_pos α)
    (isUnitarySimilitude_GUPos α)

/-- Invertibility of `μ(α, Z)` for every `α ∈ GU^+(S_{γ₀})` and `Z : UnitaryTubeSpace γ₀`. -/
theorem isUnit_tubeMu_of_pos_similitude [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    IsUnit (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val) :=
  isUnit_tubeMu hγ_pos Z.isIn_domain (similitudeReal_pos α) (isUnitarySimilitude_GUPos α)

/-- Shimura's determinant relation: `det(α) det λ(α, Z) = ν(α)^{|s| + |t|} det μ(α, Z)`. -/
theorem det_mul_det_tubeLambda_eq_pow_mul_det_tubeMu {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) {Z : Matrix (s ⊕ t) s ℂ}
    (hZ : IsInUnitaryTubeDomain γ₀ Z) {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ)) (α : Matrix _ _ ℂ) (ν : ℂ)) :
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ).det * (tubeLambda γ₀ (α : Matrix _ _ ℂ) Z).det =
      (ν : ℂ) ^ (Fintype.card s + Fintype.card t) * (tubeMu (α : Matrix _ _ ℂ) Z).det := by
  set A := (α : MTube s t); have hactZ := isInUnitaryTubeDomain_tubeAct hγ_pos hZ hν hα
  have hdet_norm := star_det_mul_det_of_isUnitarySimilitude (skewTubeForm_det_ne_zero s γ₀) hα
  have hB := congrArg Matrix.det (mul_tubeBMatrix hγ_pos hZ hν hα)
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_tubeBMatrix, det_tubeBMatrix, det_smul,
    det_smul] at hB
  have hkern := congrArg Matrix.det (tubeMu_conjTranspose_mul_tubeKernel_mul hγ_pos hZ hν hα)
  rw [det_mul, det_mul, det_conjTranspose, det_smul] at hkern
  have hB' : A.det * (tubeKernel γ₀ Z).det =
      (tubeKernel γ₀ (tubeAct A Z)).det * (tubeLambdaConj γ₀ A Z).det * (tubeMu A Z).det :=
    mul_left_cancel₀ (det_neg_gamma_ne_zero γ₀) (mul_left_cancel₀
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (by linear_combination hB))
  have hconj_rel : A.det * star (tubeMu A Z).det =
      (ν : ℂ) ^ Fintype.card s * (tubeLambdaConj γ₀ A Z).det :=
    mul_right_cancel₀ (det_ne_zero_of_isUnit_mat (isInUnitaryTubeDomain_iff.mp hactZ).isUnit)
      (mul_right_cancel₀ (det_ne_zero_of_isUnit_mat (isUnit_tubeMu hγ_pos hZ hν hα))
        (by linear_combination (ν : ℂ) ^ Fintype.card s * hB' + A.det * hkern))
  have hstar_rel := congrArg star hconj_rel
  have hdet_lam : (tubeLambda γ₀ A Z).det = star (tubeLambdaConj γ₀ A Z).det := by
    rw [tubeLambda_def]; exact ((starRingEnd ℂ).map_det (tubeLambdaConj γ₀ A Z)).symm
  rw [star_mul, star_mul, star_star, star_pow, show star (ν : ℂ) = (ν : ℂ) by
    rw [Complex.star_def, Complex.conj_ofReal], ← hdet_lam] at hstar_rel
  rw [show Fintype.card ((s ⊕ t) ⊕ s) = Fintype.card s + (Fintype.card s + Fintype.card t) by
    simp only [Fintype.card_sum]; omega, pow_add] at hdet_norm
  exact mul_left_cancel₀ (pow_ne_zero (Fintype.card s) (Complex.ofReal_ne_zero.mpr hν.ne'))
    (by linear_combination (tubeMu A Z).det * hdet_norm - A.det * hstar_rel)

/-- Shimura's `ν^{|s| + |t|}` determinant law for `α : GU^+(S_{γ₀})`. -/
theorem det_mul_det_tubeLambda_eq_det_tubeMu_of_pos_similitude [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (α.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ).det *
        (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det =
      (similitudeReal α : ℂ) ^ (Fintype.card s + Fintype.card t) *
        (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det :=
  det_mul_det_tubeLambda_eq_pow_mul_det_tubeMu hγ_pos Z.isIn_domain (similitudeReal_pos α)
    (isUnitarySimilitude_GUPos α)

/-- Norm-squared relation `‖det λ(α, Z)‖² = ν(α)^{|t|} * ‖det μ(α, Z)‖²`. -/
theorem norm_sq_det_tubeLambda_eq [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    ‖(tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det‖ ^ 2 =
      similitudeReal α ^ Fintype.card t * ‖(tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det‖ ^ 2 := by
  have hsq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
    (det_mul_det_tubeLambda_eq_det_tubeMu_of_pos_similitude hγ_pos α Z)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (similitudeReal_pos α).le, mul_pow, mul_pow, norm_sq_det_GUPos_tube α,
    ← pow_mul, show (Fintype.card s + Fintype.card t) * 2 =
      (2 * Fintype.card s + Fintype.card t) + Fintype.card t by omega,
    pow_add _ (2 * Fintype.card s + Fintype.card t) (Fintype.card t), mul_assoc] at hsq
  exact mul_left_cancel₀ (pow_ne_zero _ (similitudeReal_pos α).ne') hsq

end SimilitudeTubeInvertibility

section TubeMulActions
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- Explicit `MulAction` of `GU^+(S_{γ₀})` on `UnitaryTubeSpace γ₀` induced by `tubeGUPosAct`. -/
@[instance_reducible] noncomputable def mulActionGUPosUnitaryTubeSpace [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) : MulAction
    (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) :=
  { smul := tubeGUPosAct hγ_pos, one_smul := tubeGUPosAct_one hγ_pos
    mul_smul := tubeGUPosAct_mul hγ_pos }

/-- Left group action of `GU^+(S_{γ₀})` on `UnitaryTubeSpace γ₀` under `[Fact (-i γ₀).PosDef]`. -/
noncomputable instance instMulActionGUPosUnitaryTubeSpace [Nonempty s] {γ₀ : GL t ℂ}
    [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef] :
    MulAction (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) :=
  mulActionGUPosUnitaryTubeSpace hγ.out

/-- Explicit `MulAction` of `U(S_{γ₀})` on `UnitaryTubeSpace γ₀` induced by `tubeUAct`. -/
@[instance_reducible] noncomputable def mulActionUUnitaryTubeSpace {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) :
    MulAction (U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) :=
  { smul := tubeUAct hγ_pos, one_smul := tubeUAct_one hγ_pos, mul_smul := tubeUAct_mul hγ_pos }

/-- Left group action of `U(S_{γ₀})` on `UnitaryTubeSpace γ₀` under `[Fact (-i γ₀).PosDef]`. -/
noncomputable instance instMulActionUUnitaryTubeSpace {γ₀ : GL t ℂ}
    [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef] :
    MulAction (U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) :=
  mulActionUUnitaryTubeSpace hγ.out

theorem smul_GUPos_tube_eq [Nonempty s] {γ₀ : GL t ℂ}
    [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef] (α : GUPos
    (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    α • Z = tubeGUPosAct hγ.out α Z := by rfl

theorem smul_U_tube_eq {γ₀ : GL t ℂ} [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef]
    (g : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    g • Z = tubeUAct hγ.out g Z := by rfl

@[simp, grind =] theorem val_smul_GUPos_tube [Nonempty s] {γ₀ : GL t ℂ}
    [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef] (α : GUPos
    (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (α • Z).val = tubeAct (α.1.1 : Matrix _ _ ℂ) Z.val := by
  rw [smul_GUPos_tube_eq, val_tubeGUPosAct]

@[simp, grind =] theorem val_smul_U_tube {γ₀ : GL t ℂ}
    [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef]
    (g : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (g • Z).val = tubeAct (g.1 : Matrix _ _ ℂ) Z.val := by rw [smul_U_tube_eq, val_tubeUAct]

theorem uToGUPos_smul_tube [Nonempty s] {γ₀ : GL t ℂ}
    [hγ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef]
    (g : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) g • Z = g • Z := by
  rw [smul_GUPos_tube_eq, smul_U_tube_eq, tubeUAct_eq_tubeGUPosAct]

end TubeMulActions

/-! ### 2. Bundled `AutomorphyFactor` Objects and Shimura Weight Slash Operators -/

section BundledTubeAutomorphyFactors
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
variable [Nonempty s] {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)

/-- Invertible first automorphy factor `λ(α, Z) ∈ GL (s ⊕ t) ℂ`. -/
def tubeLambdaGL (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : GL (s ⊕ t) ℂ :=
  GeneralLinearGroup.mk'' (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val)
    ((isUnit_iff_isUnit_det _).mp (isUnit_tubeLambda_of_pos_similitude hγ_pos α Z))

@[simp, grind =] theorem coe_tubeLambdaGL (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : (tubeLambdaGL hγ_pos α Z : Matrix (s ⊕ t) (s ⊕ t) ℂ) =
      tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val := by unfold tubeLambdaGL; simp

/-- Invertible second automorphy factor `μ(α, Z) ∈ GL s ℂ`. -/
def tubeMuGL (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : GL s ℂ :=
  GeneralLinearGroup.mk'' (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val)
    ((isUnit_iff_isUnit_det _).mp (isUnit_tubeMu_of_pos_similitude hγ_pos α Z))

@[simp, grind =] theorem coe_tubeMuGL (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : (tubeMuGL hγ_pos α Z : Matrix s s ℂ) =
      tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val := by unfold tubeMuGL; simp

/-- Bundled `GL (s ⊕ t) ℂ`-valued factor of automorphy `λ(α, Z)` for `GU^+(S_{γ₀})`. -/
def tubeLambdaAutomorphyFactor : let _ := Fact.mk hγ_pos; AutomorphyFactor
    (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) (GL (s ⊕ t) ℂ) :=
  let _ := Fact.mk hγ_pos; ⟨tubeLambdaGL hγ_pos, fun _ ↦ Units.ext (by simp [tubeLambda_one]),
    fun α β Z ↦ Units.ext <| by
      simp only [coe_tubeLambdaGL, GeneralLinearGroup.coe_mul, val_smul_GUPos_tube]
      exact tubeLambda_mul hγ_pos Z.isIn_domain (similitudeReal_pos α) (similitudeReal_pos β)
        (isUnitarySimilitude_GUPos α) (isUnitarySimilitude_GUPos β)⟩

@[simp, grind =] theorem tubeLambdaAutomorphyFactor_apply
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeLambdaAutomorphyFactor hγ_pos α Z = tubeLambdaGL hγ_pos α Z := by rfl

theorem coe_tubeLambdaAutomorphyFactor_apply (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : (tubeLambdaAutomorphyFactor hγ_pos α Z :
      Matrix (s ⊕ t) (s ⊕ t) ℂ) = tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val := by
  rw [tubeLambdaAutomorphyFactor_apply, coe_tubeLambdaGL]

/-- Bundled `GL s ℂ`-valued factor of automorphy `μ(α, Z)` for `GU^+(S_{γ₀})`. -/
def tubeMuAutomorphyFactor : let _ := Fact.mk hγ_pos; AutomorphyFactor
    (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) (GL s ℂ) :=
  let _ := Fact.mk hγ_pos; ⟨tubeMuGL hγ_pos, fun _ ↦ Units.ext (by simp [tubeMu_one]),
    fun α β Z ↦ Units.ext <| by
      simp only [coe_tubeMuGL, GeneralLinearGroup.coe_mul, val_smul_GUPos_tube]
      exact tubeMu_mul hγ_pos Z.isIn_domain (similitudeReal_pos α) (similitudeReal_pos β)
        (isUnitarySimilitude_GUPos α) (isUnitarySimilitude_GUPos β)⟩

@[simp, grind =] theorem tubeMuAutomorphyFactor_apply
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeMuAutomorphyFactor hγ_pos α Z = tubeMuGL hγ_pos α Z := by rfl

theorem coe_tubeMuAutomorphyFactor_apply (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : (tubeMuAutomorphyFactor hγ_pos α Z : Matrix s s ℂ) =
      tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val := by rw [tubeMuAutomorphyFactor_apply, coe_tubeMuGL]

/-- Bundled `GL (s ⊕ t) ℂ × GL s ℂ`-valued factor `(λ(α, Z), μ(α, Z))` for `GU^+(S_{γ₀})`. -/
def tubeAutomorphyFactor : let _ := Fact.mk hγ_pos; AutomorphyFactor
    (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀)
    (GL (s ⊕ t) ℂ × GL s ℂ) :=
  let _ := Fact.mk hγ_pos; ⟨fun α Z ↦ (tubeLambdaGL hγ_pos α Z, tubeMuGL hγ_pos α Z),
    fun Z ↦ Prod.ext ((tubeLambdaAutomorphyFactor hγ_pos).map_one' Z)
      ((tubeMuAutomorphyFactor hγ_pos).map_one' Z),
    fun α β Z ↦ Prod.ext ((tubeLambdaAutomorphyFactor hγ_pos).map_mul' α β Z)
      ((tubeMuAutomorphyFactor hγ_pos).map_mul' α β Z)⟩

@[simp, grind =] theorem tubeAutomorphyFactor_apply
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeAutomorphyFactor hγ_pos α Z = (tubeLambdaGL hγ_pos α Z, tubeMuGL hγ_pos α Z) := by rfl

theorem tubeAutomorphyFactor_fst (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeAutomorphyFactor hγ_pos α Z).1 = tubeLambdaGL hγ_pos α Z := by rfl

theorem tubeAutomorphyFactor_snd (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeAutomorphyFactor hγ_pos α Z).2 = tubeMuGL hγ_pos α Z := by rfl

/-- Bundled `ℂˣ`-valued scalar automorphy factor `(det λ(α, Z))^{k₁} * (det μ(α, Z))^{k₂}`. -/
def tubeScalarAutomorphyFactor (k₁ k₂ : ℤ) : let _ := Fact.mk hγ_pos
    AutomorphyFactor (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
      (UnitaryTubeSpace (s := s) γ₀) ℂˣ :=
  let _ := Fact.mk hγ_pos; (tubeLambdaAutomorphyFactor hγ_pos).compMonoidHom
    GeneralLinearGroup.det ^ k₁ * (tubeMuAutomorphyFactor hγ_pos).compMonoidHom
      GeneralLinearGroup.det ^ k₂

@[simp, grind =] theorem val_tubeScalarAutomorphyFactor_apply (k₁ k₂ : ℤ)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeScalarAutomorphyFactor hγ_pos k₁ k₂ α Z : ℂ) =
      (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₁ *
        (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₂ := by
  let _ := Fact.mk hγ_pos; unfold tubeScalarAutomorphyFactor
  simp [Units.val_mul, Units.val_zpow_eq_zpow_val]

/-- Shimura weight-`(k₁, k₂)` factor `(det μ(α, Z))^{k₁} (det λ(α, Z))^{-k₂}` on
`UnitaryTubeSpace γ₀`. -/
def tubeWeightFactor (k₁ k₂ : ℤ) : let _ := Fact.mk hγ_pos; AutomorphyFactor
    (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (UnitaryTubeSpace (s := s) γ₀) ℂˣ :=
  let _ := Fact.mk hγ_pos; (tubeMuAutomorphyFactor hγ_pos).compMonoidHom
    GeneralLinearGroup.det ^ k₁ * (tubeLambdaAutomorphyFactor hγ_pos).compMonoidHom
      GeneralLinearGroup.det ^ (-k₂)

@[simp, grind =] theorem val_tubeWeightFactor_apply (k₁ k₂ : ℤ)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeWeightFactor hγ_pos k₁ k₂ α Z : ℂ) = (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₁ *
      (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-k₂) := by
  let _ := Fact.mk hγ_pos; unfold tubeWeightFactor
  simp [Units.val_mul, Units.val_zpow_eq_zpow_val]

theorem tubeWeightFactor_eq_tubeScalarAutomorphyFactor (k₁ k₂ : ℤ) : let _ := Fact.mk hγ_pos
    tubeWeightFactor (s := s) hγ_pos k₁ k₂ = tubeScalarAutomorphyFactor (s :=
      s) hγ_pos (-k₂) k₁ := by
  let _ := Fact.mk hγ_pos; ext α Z; simp [tubeWeightFactor, tubeScalarAutomorphyFactor, mul_comm]

section TubeSlash
variable (k₁ k₂ : ℤ) {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- Weight-`(k₁, k₂)` `ℂ`-linear right slash operator on `UnitaryTubeSpace γ₀ → V` under Shimura's
convention `(f ∣_{k₁, k₂} α)(Z) = (det μ(α, Z))^{-k₁} (det λ(α, Z))^{k₂} f(α • Z)`. -/
def tubeWeightSlash (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) :
    (UnitaryTubeSpace (s := s) γ₀ → V) →ₗ[ℂ] (UnitaryTubeSpace (s := s) γ₀ → V) :=
  let _ := Fact.mk hγ_pos; (tubeWeightFactor hγ_pos k₁ k₂).slashLinearMap 1 α

theorem tubeWeightSlash_eq_slashLinearMap (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) :
    tubeWeightSlash (V := V) hγ_pos k₁ k₂ α =
      let _ := Fact.mk hγ_pos; (tubeWeightFactor hγ_pos k₁ k₂).slashLinearMap 1 α := by rfl

@[simp, grind =] theorem tubeWeightSlash_apply (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (f : UnitaryTubeSpace (s := s) γ₀ → V) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeWeightSlash hγ_pos k₁ k₂ α f Z = ((tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-k₁) *
      (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₂) • f (tubeGUPosAct hγ_pos α Z) := by
  let _ := Fact.mk hγ_pos; rw [tubeWeightSlash_eq_slashLinearMap,
    AutomorphyFactor.slashLinearMap_apply, Units.smul_def, Units.val_zpow_eq_zpow_val,
    val_tubeWeightFactor_apply, smul_GUPos_tube_eq, mul_zpow, ← zpow_mul_field, ← zpow_mul_field,
    mul_neg_one, mul_neg_one, neg_neg]

@[simp] theorem tubeWeightSlash_one : tubeWeightSlash (V := V) hγ_pos k₁ k₂
    (1 : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) = LinearMap.id := by
  let _ := Fact.mk hγ_pos; exact (tubeWeightFactor hγ_pos k₁ k₂).slashLinearMap_one 1

theorem tubeWeightSlash_mul (α β : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (f : UnitaryTubeSpace (s := s) γ₀ → V) : tubeWeightSlash hγ_pos k₁ k₂ (α * β) f =
      tubeWeightSlash hγ_pos k₁ k₂ β (tubeWeightSlash hγ_pos k₁ k₂ α f) := by
  let _ := Fact.mk hγ_pos; exact (tubeWeightFactor hγ_pos k₁ k₂).slash_mul 1 α β f

theorem tubeWeightSlash_add (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (f₁ f₂ : UnitaryTubeSpace (s := s) γ₀ → V) : tubeWeightSlash hγ_pos k₁ k₂ α (f₁ + f₂) =
      tubeWeightSlash hγ_pos k₁ k₂ α f₁ + tubeWeightSlash hγ_pos k₁ k₂ α f₂ :=
  (tubeWeightSlash hγ_pos k₁ k₂ α).map_add f₁ f₂

theorem tubeWeightSlash_smul (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (c : ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) : tubeWeightSlash hγ_pos k₁ k₂ α (c • f) =
      c • tubeWeightSlash hγ_pos k₁ k₂ α f := (tubeWeightSlash hγ_pos k₁ k₂ α).map_smul c f

end TubeSlash
end BundledTubeAutomorphyFactors

section BundledHermitianAutomorphyFactors
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma similitude_J_blocks {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℂ}
    (hg : gᴴ * Matrix.J I ℂ * g = ν • Matrix.J I ℂ) :
    g.toBlocks₂₁ᴴ * g.toBlocks₁₁ = g.toBlocks₁₁ᴴ * g.toBlocks₂₁ ∧
      g.toBlocks₂₂ᴴ * g.toBlocks₁₂ = g.toBlocks₁₂ᴴ * g.toBlocks₂₂ ∧
      g.toBlocks₁₁ᴴ * g.toBlocks₂₂ - g.toBlocks₂₁ᴴ * g.toBlocks₁₂ = ν • 1 ∧
      g.toBlocks₂₂ᴴ * g.toBlocks₁₁ - g.toBlocks₁₂ᴴ * g.toBlocks₂₁ = ν • 1 := by
  conv_lhs at hg => rw [← fromBlocks_toBlocks g, fromBlocks_conjTranspose]
  rw [Matrix.J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul] at hg
  simp only [mul_zero, mul_neg, mul_one, zero_add, add_zero, neg_mul, ← sub_eq_add_neg,
    smul_zero, smul_neg, fromBlocks_inj] at hg
  exact ⟨sub_eq_zero.mp hg.1, sub_eq_zero.mp hg.2.2.2,
    by rw [← neg_sub (g.toBlocks₂₁ᴴ * g.toBlocks₁₂), hg.2.1, neg_neg], hg.2.2.1⟩

private lemma conjTranspose_mul_J_mul_GUPos [Nonempty I] (g : GUPos (Matrix.J I ℂ)) :
    (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)ᴴ * Matrix.J I ℂ * (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
      (similitudeReal g : ℂ) • Matrix.J I ℂ := by
  rw [ofReal_similitudeReal]; exact conjTranspose_mul_J_mul_of_mem_GU g.1

private lemma isUnit_hermitianMu_GUPos [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    IsUnit (hermitianMu (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) Z.val) :=
  isUnit_hermitianMu_of_pos_similitude (similitudeReal_pos g) (conjTranspose_mul_J_mul_GUPos g)
    Z.isHermitianUpperHalf

private lemma isUnit_hermitianLambda_GUPos [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    IsUnit (hermitianLambda (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) Z.val) :=
  isUnit_hermitianLambda_of_pos_similitude (similitudeReal_pos g) (conjTranspose_mul_J_mul_GUPos g)
    Z.isHermitianUpperHalf

private lemma J_det_ne_zero : (Matrix.J I ℂ).det ≠ 0 := by
  have hd := congrArg Matrix.det (show Matrix.J I ℂ * Matrix.J I ℂ = -1 by
    rw [Matrix.J, fromBlocks_multiply]; simp only [mul_zero, mul_neg, mul_one, zero_add, add_zero]
    rw [← fromBlocks_one, fromBlocks_neg, neg_zero])
  rw [det_mul, det_neg, det_one] at hd; intro h0; rw [h0, mul_zero] at hd
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero) hd.symm

private lemma isUnit_toBlocks21_mul_conjTranspose_add_toBlocks22 {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {ν : ℝ} (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) : IsUnit (g.toBlocks₂₁ * Zᴴ +
      g.toBlocks₂₂) := by
  have hmap := (RingHom.mapMatrix (starRingEnd ℂ)).isUnit_map
    (isUnit_hermitianLambda_of_pos_similitude hν hg hZ)
  rwa [← show (hermitianLambda g Z).map (starRingEnd ℂ) = g.toBlocks₂₁ * Zᴴ + g.toBlocks₂₂ by
    rw [hermitianLambda_def, map_map]; ext i j; simp]

/-- Conjugating `splitUnitaryAct g Z` commutes with `Z ↦ Zᴴ` for `gᴴ J g = ν J` (`ν > 0`). -/
theorem splitUnitaryAct_conjTranspose_eq_of_pos_similitude {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {ν : ℝ} (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) :
    (Matrix.splitUnitaryAct g Z)ᴴ = Matrix.splitUnitaryAct g Zᴴ := by
  obtain ⟨hCA, hDB, hAD, hDA⟩ := similitude_J_blocks hg
  have hQ : IsUnit (g.toBlocks₂₁ * Z + g.toBlocks₂₂) := by
    simpa only [← hermitianMu_def] using isUnit_hermitianMu_of_pos_similitude hν hg hZ
  have hQ' := isUnit_toBlocks21_mul_conjTranspose_add_toBlocks22 hν hg hZ
  set A := g.toBlocks₁₁; set B := g.toBlocks₁₂; set C := g.toBlocks₂₁; set D := g.toBlocks₂₂
  have hcross : (A * Z + B)ᴴ * (C * Zᴴ + D) = (C * Z + D)ᴴ * (A * Zᴴ + B) := sub_eq_zero.mp <| by
    rw [show (A * Z + B)ᴴ * (C * Zᴴ + D) - (C * Z + D)ᴴ * (A * Zᴴ + B) =
        Zᴴ * (Aᴴ * C - Cᴴ * A) * Zᴴ + Zᴴ * (Aᴴ * D - Cᴴ * B) + (Bᴴ * C - Dᴴ * A) * Zᴴ +
          (Bᴴ * D - Dᴴ * B) by simp only [conjTranspose_add, conjTranspose_mul, add_mul, mul_add,
        sub_mul, mul_sub, mul_assoc]; abel, sub_eq_zero.mpr hCA.symm, sub_eq_zero.mpr hDB.symm,
      hAD, show Bᴴ * C - Dᴴ * A = -((ν : ℂ) • 1) by rw [← neg_sub, hDA]]; simp
  calc (splitUnitaryAct g Z)ᴴ
      = ((C * Z + D)⁻¹)ᴴ * ((A * Z + B)ᴴ * (C * Zᴴ + D)) * (C * Zᴴ + D)⁻¹ := by
        rw [splitUnitaryAct_def, conjTranspose_mul, mul_assoc, mul_assoc, mul_inv_mat hQ', mul_one]
    _ = splitUnitaryAct g Zᴴ := by rw [hcross, ← mul_assoc, ← conjTranspose_mul, mul_inv_mat hQ,
        conjTranspose_one, one_mul, splitUnitaryAct_def]

private lemma det_fromBlocks_conjTranspose_one {M : Matrix I I ℂ} :
    (fromBlocks M Mᴴ (1 : Matrix I I ℂ) 1).det =
      (2 * Complex.I) ^ Fintype.card I * M.hermitianIm.det := by
  have hdet := congrArg Matrix.det (show fromBlocks M Mᴴ (1 : Matrix I I ℂ) 1 *
      fromBlocks (1 : Matrix I I ℂ) 0 (-1) 1 = fromBlocks (M - Mᴴ) Mᴴ 0 1 by
    rw [fromBlocks_multiply]; simp [sub_eq_add_neg])
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, mul_one] at hdet
  rw [hdet, mul_one, show M - Mᴴ = (2 * Complex.I) • M.hermitianIm by
    rw [hermitianIm_def, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul], det_smul]

/-- Shimura's determinant relation on `H_I` for `g : GL (I ⊕ I) ℂ` with `gᴴ J_I g = ν J_I`. -/
theorem det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu_of_pos_similitude
    {g : GL (I ⊕ I) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hg : (g : Matrix (I ⊕ I) (I ⊕ I) ℂ)ᴴ * Matrix.J I ℂ *
      (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) :
    (g : Matrix (I ⊕ I) (I ⊕ I) ℂ).det * (hermitianLambda (g : Matrix _ _ ℂ) Z).det =
      (ν : ℂ) ^ Fintype.card I * (hermitianMu (g : Matrix _ _ ℂ) Z).det := by
  set G : Matrix (I ⊕ I) (I ⊕ I) ℂ := (g : Matrix (I ⊕ I) (I ⊕ I) ℂ)
  have hμ := isUnit_hermitianMu_of_pos_similitude hν hg hZ
  have hQ' := isUnit_toBlocks21_mul_conjTranspose_add_toBlocks22 hν hg hZ
  have hblk : G * fromBlocks Z Zᴴ (1 : Matrix I I ℂ) 1 =
      fromBlocks (splitUnitaryAct G Z) (splitUnitaryAct G Z)ᴴ (1 : Matrix I I ℂ) 1 *
        fromBlocks (hermitianMu G Z) 0 0 (G.toBlocks₂₁ * Zᴴ + G.toBlocks₂₂) := by
    conv_lhs => arg 1; rw [← fromBlocks_toBlocks G]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      hermitianMu_def, fromBlocks_inj]
    exact ⟨by rw [splitUnitaryAct_def, Matrix.mul_assoc, inv_mul_mat (by rwa [← hermitianMu_def]),
      Matrix.mul_one], by rw [splitUnitaryAct_conjTranspose_eq_of_pos_similitude hν hg hZ,
      splitUnitaryAct_def, Matrix.mul_assoc, inv_mul_mat hQ', Matrix.mul_one], trivial, trivial⟩
  have hdet := congrArg Matrix.det hblk
  rw [det_mul, det_mul, det_fromBlocks_conjTranspose_one, det_fromBlocks_conjTranspose_one,
    det_fromBlocks_zero₁₂, hermitianIm_splitUnitaryAct_of_pos_similitude hν hg hZ, det_smul,
    det_mul, det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv',
    show (G.toBlocks₂₁ * Zᴴ + G.toBlocks₂₂).det = star (hermitianLambda G Z).det by
      rw [hermitianLambda_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Complex.star_def,
        star_star]] at hdet
  have hμ0 : (hermitianMu G Z).det ≠ 0 := det_ne_zero_of_isUnit_mat hμ
  have hcore : G.det = (ν : ℂ) ^ Fintype.card I * star (hermitianMu G Z).det⁻¹ *
      star (hermitianLambda G Z).det := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card I)
      (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero))
      hZ.posDef_hermitianIm.det_pos.ne') (by
    calc G.det * ((2 * Complex.I) ^ Fintype.card I * Z.hermitianIm.det)
        = (2 * Complex.I) ^ Fintype.card I * (ν : ℂ) ^ Fintype.card I *
            star (hermitianMu G Z).det⁻¹ * Z.hermitianIm.det * ((hermitianMu G Z).det⁻¹ *
            (hermitianMu G Z).det) * star (hermitianLambda G Z).det := by rw [hdet]; ring
      _ = _ := by rw [inv_mul_cancel₀ hμ0]; ring)
  have hstar_rel := congrArg star (show G.det * star (hermitianMu G Z).det =
      (ν : ℂ) ^ Fintype.card I * star (hermitianLambda G Z).det by
    rw [hcore, star_inv₀]; have hμs := star_ne_zero.mpr hμ0; field_simp [hμs])
  simp only [star_mul, star_star, star_pow,
    show star (ν : ℂ) = (ν : ℂ) by rw [Complex.star_def, Complex.conj_ofReal]] at hstar_rel
  have hdet_norm := star_det_mul_det_of_conjTranspose_mul (m := I ⊕ I) J_det_ne_zero hg
  rw [show Fintype.card (I ⊕ I) = Fintype.card I + Fintype.card I by simp [Fintype.card_sum],
    pow_add] at hdet_norm
  exact mul_left_cancel₀ (pow_ne_zero (Fintype.card I) (Complex.ofReal_ne_zero.mpr hν.ne'))
    (by linear_combination (hermitianMu G Z).det * hdet_norm - G.det * hstar_rel)

/-- Shimura's determinant relation on `H_I` for `g : GU^+(J_I)` and `Z : H_I`. -/
theorem det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu [Nonempty I]
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).det * (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det =
      (similitudeReal g : ℂ) ^ Fintype.card I * (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det :=
  det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu_of_pos_similitude
    (similitudeReal_pos g) (conjTranspose_mul_J_mul_GUPos g) Z.isHermitianUpperHalf

/-- Norm-squared equality `‖det λ(g, Z)‖² = ‖det μ(g, Z)‖²` on `H_I` for `g ∈ GU^+(J_I)`. -/
theorem norm_sq_det_hermitianLambda_eq [Nonempty I]
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    ‖(hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det‖ ^ 2 =
      ‖(hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det‖ ^ 2 := by
  have hnorm_g : ‖(g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).det‖ ^ 2 =
      similitudeReal g ^ (2 * Fintype.card I) := by
    rw [norm_sq_eq_re_mul_star, star_det_mul_det_of_conjTranspose_mul (m := I ⊕ I) J_det_ne_zero
        (conjTranspose_mul_J_mul_GUPos g), ← Complex.ofReal_pow, Complex.ofReal_re,
      show Fintype.card (I ⊕ I) = 2 * Fintype.card I by simp [Fintype.card_sum]; omega]
  have hsq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
    (det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu g Z)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (similitudeReal_pos g).le, mul_pow, mul_pow, hnorm_g, ← pow_mul,
    mul_comm (Fintype.card I) 2] at hsq
  exact mul_left_cancel₀ (pow_ne_zero _ (similitudeReal_pos g).ne') hsq

/-- Cocycle identity `hermitianMu (g₁ * g₂) Z = hermitianMu g₁ (g₂ • Z) * hermitianMu g₂ Z`. -/
theorem hermitianMu_mul [Nonempty I] (g₁ g₂ : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : hermitianMu ((g₁ * g₂).1.1 : Matrix _ _ ℂ) Z.val =
      hermitianMu (g₁.1.1 : Matrix _ _ ℂ) (g₂ • Z).val *
        hermitianMu (g₂.1.1 : Matrix _ _ ℂ) Z.val := by
  let g₁M : Matrix (I ⊕ I) (I ⊕ I) ℂ := g₁.1.1; let g₂M : Matrix (I ⊕ I) (I ⊕ I) ℂ := g₂.1.1
  rw [hermitianMu_def, hermitianMu_def, hermitianMu_def, val_smul_GUPos]
  exact toBlocks₂₁_mul_add_toBlocks₂₂_eq (g₁ := g₁M) (g₂ := g₂M)
    (by simpa only [← hermitianMu_def] using isUnit_hermitianMu_GUPos g₂ Z)

/-- Cocycle identity `hermitianLambda (g₁ * g₂) Z = λ(g₁, g₂ • Z) * λ(g₂, Z)`. -/
theorem hermitianLambda_mul [Nonempty I] (g₁ g₂ : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : hermitianLambda ((g₁ * g₂).1.1 : Matrix _ _ ℂ) Z.val =
      hermitianLambda (g₁.1.1 : Matrix _ _ ℂ) (g₂ • Z).val *
        hermitianLambda (g₂.1.1 : Matrix _ _ ℂ) Z.val := by
  let g₁M : Matrix (I ⊕ I) (I ⊕ I) ℂ := g₁.1.1; let g₂M : Matrix (I ⊕ I) (I ⊕ I) ℂ := g₂.1.1
  have hg₂ := conjTranspose_mul_J_mul_GUPos g₂
  have hblk := toBlocks₂₁_mul_add_toBlocks₂₂_eq (g₁ := g₁M) (g₂ := g₂M)
    (isUnit_toBlocks21_mul_conjTranspose_add_toBlocks22 (similitudeReal_pos g₂) hg₂
      Z.isHermitianUpperHalf)
  rw [← splitUnitaryAct_conjTranspose_eq_of_pos_similitude (similitudeReal_pos g₂) hg₂
    Z.isHermitianUpperHalf] at hblk
  simpa only [Matrix.map_mul, hermitianLambda_def, val_smul_GUPos, Subgroup.coe_mul,
    Units.val_mul] using congrArg (fun M : Matrix I I ℂ ↦ M.map (starRingEnd ℂ)) hblk

/-- Invertible `hermitianMu g Z ∈ GL I ℂ` for `g : GU^+(J_I)` and `Z : H_I`. -/
def hermitianMuGL [Nonempty I] (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    GL I ℂ := GeneralLinearGroup.mk'' (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val)
    ((isUnit_iff_isUnit_det _).mp (isUnit_hermitianMu_GUPos g Z))

@[simp, grind =] theorem coe_hermitianMuGL [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : (hermitianMuGL g Z : Matrix I I ℂ) =
      hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val := by unfold hermitianMuGL; simp

/-- Invertible `hermitianLambda g Z ∈ GL I ℂ` for `g : GU^+(J_I)`. -/
def hermitianLambdaGL [Nonempty I] (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    GL I ℂ := GeneralLinearGroup.mk'' (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val)
    ((isUnit_iff_isUnit_det _).mp (isUnit_hermitianLambda_GUPos g Z))

@[simp, grind =] theorem coe_hermitianLambdaGL [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : (hermitianLambdaGL g Z : Matrix I I ℂ) =
      hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val := by unfold hermitianLambdaGL; simp

section HermitianFactors
variable (I) [Nonempty I]

/-- Bundled `GL I ℂ`-valued factor of automorphy `hermitianMu` for `GU^+(J_I)`. -/
def hermitianMuAutomorphyFactor :
    AutomorphyFactor (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) (GL I ℂ) :=
  ⟨hermitianMuGL, fun _ ↦ Units.ext (by simp), fun g₁ g₂ Z ↦ Units.ext (hermitianMu_mul g₁ g₂ Z)⟩

@[simp, grind =] theorem hermitianMuAutomorphyFactor_apply (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : hermitianMuAutomorphyFactor I g Z = hermitianMuGL g Z := by
  rfl

/-- Bundled `GL I ℂ`-valued factor of automorphy `hermitianLambda` for `GU^+(J_I)`. -/
def hermitianLambdaAutomorphyFactor :
    AutomorphyFactor (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) (GL I ℂ) :=
  ⟨hermitianLambdaGL, fun _ ↦ Units.ext (by simp),
    fun g₁ g₂ Z ↦ Units.ext (hermitianLambda_mul g₁ g₂ Z)⟩

@[simp, grind =] theorem hermitianLambdaAutomorphyFactor_apply (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    hermitianLambdaAutomorphyFactor I g Z = hermitianLambdaGL g Z := by rfl

/-- Bundled `GL I ℂ × GL I ℂ`-valued factor `(λ(g, Z), μ(g, Z))` for `GU^+(J_I)`. -/
def hermitianAutomorphyFactor :
    AutomorphyFactor (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) (GL I ℂ × GL I ℂ) :=
  ⟨fun g Z ↦ (hermitianLambdaGL g Z, hermitianMuGL g Z),
    fun Z ↦ Prod.ext ((hermitianLambdaAutomorphyFactor I).map_one' Z)
      ((hermitianMuAutomorphyFactor I).map_one' Z),
    fun g₁ g₂ Z ↦ Prod.ext ((hermitianLambdaAutomorphyFactor I).map_mul' g₁ g₂ Z)
      ((hermitianMuAutomorphyFactor I).map_mul' g₁ g₂ Z)⟩

@[simp, grind =] theorem hermitianAutomorphyFactor_apply (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    hermitianAutomorphyFactor I g Z = (hermitianLambdaGL g Z, hermitianMuGL g Z) := by rfl

theorem hermitianAutomorphyFactor_fst (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (hermitianAutomorphyFactor I g Z).1 = hermitianLambdaGL g Z := by rfl

theorem hermitianAutomorphyFactor_snd (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (hermitianAutomorphyFactor I g Z).2 = hermitianMuGL g Z := by rfl

/-- Bundled `ℂˣ`-valued scalar automorphy factor `(det λ(g, Z))^{k₁} * (det μ(g, Z))^{k₂}`. -/
def hermitianScalarAutomorphyFactor (k₁ k₂ : ℤ) :
    AutomorphyFactor (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) ℂˣ :=
  (hermitianLambdaAutomorphyFactor I).compMonoidHom GeneralLinearGroup.det ^ k₁ *
    (hermitianMuAutomorphyFactor I).compMonoidHom GeneralLinearGroup.det ^ k₂

@[simp, grind =] theorem val_hermitianScalarAutomorphyFactor_apply (k₁ k₂ : ℤ)
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (hermitianScalarAutomorphyFactor I k₁ k₂ g Z : ℂ) =
      (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₁ *
        (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₂ := by
  unfold hermitianScalarAutomorphyFactor; simp [Units.val_mul, Units.val_zpow_eq_zpow_val]

/-- Shimura weight-`(k₁, k₂)` factor `(det μ(g, Z))^{k₁} (det λ(g, Z))^{-k₂}` on `H_I`. -/
def hermitianWeightFactor (k₁ k₂ : ℤ) :
    AutomorphyFactor (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) ℂˣ :=
  (hermitianMuAutomorphyFactor I).compMonoidHom GeneralLinearGroup.det ^ k₁ *
    (hermitianLambdaAutomorphyFactor I).compMonoidHom GeneralLinearGroup.det ^ (-k₂)

@[simp, grind =] theorem val_hermitianWeightFactor_apply (k₁ k₂ : ℤ)
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (hermitianWeightFactor I k₁ k₂ g Z : ℂ) = (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₁ *
      (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-k₂) := by
  unfold hermitianWeightFactor; simp [Units.val_mul, Units.val_zpow_eq_zpow_val]

end HermitianFactors

theorem hermitianWeightFactor_eq_hermitianScalarAutomorphyFactor [Nonempty I] (k₁ k₂ : ℤ) :
    hermitianWeightFactor I k₁ k₂ = hermitianScalarAutomorphyFactor I (-k₂) k₁ := by
  ext g Z; simp [hermitianWeightFactor, hermitianScalarAutomorphyFactor, mul_comm]

section HermitianSlash
variable (I) [Nonempty I] (k₁ k₂ : ℤ) {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- Weight-`(k₁, k₂)` `ℂ`-linear right slash operator on `HermitianUpperHalfSpace I → V` under
Shimura's convention `(f ∣_{k₁, k₂} g)(Z) = (det μ(g, Z))^{-k₁} (det λ(g, Z))^{k₂} f(g • Z)`. -/
def hermitianWeightSlash (g : GUPos (Matrix.J I ℂ)) :
    (HermitianUpperHalfSpace I → V) →ₗ[ℂ] (HermitianUpperHalfSpace I → V) :=
  (hermitianWeightFactor I k₁ k₂).slashLinearMap 1 g

theorem hermitianWeightSlash_eq_slashLinearMap (g : GUPos (Matrix.J I ℂ)) :
    hermitianWeightSlash I (V := V) k₁ k₂ g =
      (hermitianWeightFactor I k₁ k₂).slashLinearMap 1 g := by rfl

@[simp, grind =] theorem hermitianWeightSlash_apply (g : GUPos (Matrix.J I ℂ))
    (f : HermitianUpperHalfSpace I → V) (Z : HermitianUpperHalfSpace I) :
    hermitianWeightSlash I k₁ k₂ g f Z = ((hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-k₁) *
      (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ k₂) • f (g • Z) := by
  rw [hermitianWeightSlash_eq_slashLinearMap, AutomorphyFactor.slashLinearMap_apply, Units.smul_def,
    Units.val_zpow_eq_zpow_val, val_hermitianWeightFactor_apply, mul_zpow, ← zpow_mul_field,
    ← zpow_mul_field, mul_neg_one, mul_neg_one, neg_neg]

@[simp] theorem hermitianWeightSlash_one :
    hermitianWeightSlash I (V := V) k₁ k₂ 1 = LinearMap.id :=
  (hermitianWeightFactor I k₁ k₂).slashLinearMap_one 1

theorem hermitianWeightSlash_mul (g₁ g₂ : GUPos (Matrix.J I ℂ))
    (f : HermitianUpperHalfSpace I → V) : hermitianWeightSlash I k₁ k₂ (g₁ * g₂) f =
      hermitianWeightSlash I k₁ k₂ g₂ (hermitianWeightSlash I k₁ k₂ g₁ f) :=
  (hermitianWeightFactor I k₁ k₂).slash_mul 1 g₁ g₂ f

theorem hermitianWeightSlash_add (g : GUPos (Matrix.J I ℂ))
    (f₁ f₂ : HermitianUpperHalfSpace I → V) : hermitianWeightSlash I k₁ k₂ g (f₁ + f₂) =
      hermitianWeightSlash I k₁ k₂ g f₁ + hermitianWeightSlash I k₁ k₂ g f₂ :=
  (hermitianWeightSlash I k₁ k₂ g).map_add f₁ f₂

theorem hermitianWeightSlash_smul (g : GUPos (Matrix.J I ℂ)) (c : ℂ)
    (f : HermitianUpperHalfSpace I → V) : hermitianWeightSlash I k₁ k₂ g (c • f) =
      c • hermitianWeightSlash I k₁ k₂ g f := (hermitianWeightSlash I k₁ k₂ g).map_smul c f

end HermitianSlash
end BundledHermitianAutomorphyFactors

/-! ### 3. Complex Fréchet Derivatives and Jacobian Determinants -/

section ComplexMatrixFDeriv
open scoped Matrix.Norms.L2Operator

/-- Left multiplication by `A` as a continuous `ℂ`-linear map under the `ℓ²` operator norm. -/
def mulLeftCLMC {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℂ) : Matrix n k ℂ →L[ℂ] Matrix m k ℂ :=
  LinearMap.mkContinuous ⟨⟨(A * ·), Matrix.mul_add A⟩, Matrix.mul_smul A⟩ ‖A‖ (l2_opNorm_mul A)

@[simp, grind =] theorem mulLeftCLMC_apply {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℂ) (X : Matrix n k ℂ) :
    mulLeftCLMC A X = A * X := by rfl

/-- Right multiplication by `C` as a continuous `ℂ`-linear map under the `ℓ²` operator norm. -/
def mulRightCLMC {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (C : Matrix n k ℂ) : Matrix m n ℂ →L[ℂ] Matrix m k ℂ :=
  LinearMap.mkContinuous ⟨⟨(· * C), fun X Y ↦ Matrix.add_mul X Y C⟩,
    fun c X ↦ Matrix.smul_mul c X C⟩ ‖C‖ (fun X ↦ (l2_opNorm_mul X C).trans_eq (mul_comm _ _))

@[simp, grind =] theorem mulRightCLMC_apply {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (C : Matrix n k ℂ) (X : Matrix m n ℂ) :
    mulRightCLMC C X = X * C := by rfl

/-- Two-sided multiplication `X ↦ P * X * Q` as a continuous `ℂ`-linear map. -/
def mulLeftRightCLMC {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) : Matrix m n ℂ →L[ℂ] Matrix m n ℂ :=
  (mulRightCLMC Q).comp (mulLeftCLMC P)

@[simp, grind =] theorem mulLeftRightCLMC_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (X : Matrix m n ℂ) :
    mulLeftRightCLMC P Q X = P * X * Q := by unfold mulLeftRightCLMC; simp

/-- Rectangular complex matrix multiplication is a bounded `ℂ`-bilinear map under `‖·‖`. -/
theorem isBoundedBilinearMap_matrix_mul_complex {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] :
    IsBoundedBilinearMap ℂ (fun p : Matrix m n ℂ × Matrix n k ℂ ↦ p.1 * p.2) where
  add_left _ _ _ := Matrix.add_mul _ _ _; smul_left _ _ _ := Matrix.smul_mul _ _ _
  add_right _ _ _ := Matrix.mul_add _ _ _; smul_right _ _ _ := Matrix.mul_smul _ _ _
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using l2_opNorm_mul A B⟩

/-- Complex Fréchet derivative of a matrix product `z ↦ f z * g z`. -/
theorem hasFDerivAt_matrix_mul_complex {E m n k : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {f : E → Matrix m n ℂ} {g : E → Matrix n k ℂ} {f' : E →L[ℂ] Matrix m n ℂ}
    {g' : E →L[ℂ] Matrix n k ℂ} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun z ↦ f z * g z)
      ((mulLeftCLMC (f x)).comp g' + (mulRightCLMC (g x)).comp f') x := by
  refine ((isBoundedBilinearMap_matrix_mul_complex.hasFDerivAt (f x, g x)).comp x
    (hf.prodMk hg)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [IsBoundedBilinearMap.deriv_apply]

/-- Complex Fréchet derivative of matrix inversion `X ↦ X⁻¹` at an invertible `X`. -/
theorem hasFDerivAt_matrix_inv_complex {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsUnit X) :
    HasFDerivAt (fun Y : Matrix n n ℂ ↦ Y⁻¹) (-mulLeftRightCLMC X⁻¹ X⁻¹) X := by
  obtain ⟨u, rfl⟩ := hX; rw [show (fun Y : Matrix n n ℂ ↦ Y⁻¹) = Ring.inverse from
    funext nonsing_inv_eq_ringInverse]
  refine (hasFDerivAt_ringInverse (𝕜 := ℂ) u).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  rw [nonsing_inv_eq_ringInverse, Ring.inverse_unit]; simp

/-- Determinant of `mulLeftRightCLMC P Q`: `det(X ↦ P * X * Q) = P.det ^ |n| * Q.det ^ |m|`. -/
theorem det_mulLeftRightCLMC {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) : LinearMap.det (mulLeftRightCLMC P Q).toLinearMap =
      P.det ^ Fintype.card n * Q.det ^ Fintype.card m := by
  let L₁ : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ := ⟨⟨(P * ·), Matrix.mul_add P⟩, Matrix.mul_smul P⟩
  let L₂ : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ :=
    ⟨⟨(· * Q), fun U V ↦ Matrix.add_mul U V Q⟩, fun c M ↦ Matrix.smul_mul c M Q⟩
  let colE : Matrix m n ℂ ≃ₗ[ℂ] (n → m → ℂ) :=
    (transposeLinearEquiv m n ℂ ℂ).trans (ofLinearEquiv ℂ).symm
  let rowE : Matrix m n ℂ ≃ₗ[ℂ] (m → n → ℂ) := (ofLinearEquiv ℂ).symm
  rw [show (mulLeftRightCLMC P Q).toLinearMap = L₂.comp L₁ by
    ext M i j; simp [L₁, L₂, Matrix.mul_assoc], LinearMap.det_comp, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← LinearMap.det_conj L₁ colE, show colE.toLinearMap.comp (L₁.comp colE.symm.toLinearMap) =
        LinearMap.pi fun j : n ↦ (toLin' P).comp (LinearMap.proj j) by
      ext j i c b; simp [colE, L₁, Matrix.mul_apply, mulVec, dotProduct, mul_comm],
      LinearMap.det_pi, LinearMap.det_toLin', Finset.prod_const, Finset.card_univ]
  · rw [← LinearMap.det_conj L₂ rowE, show rowE.toLinearMap.comp (L₂.comp rowE.symm.toLinearMap) =
        LinearMap.pi fun i : m ↦ (toLin' Qᵀ).comp (LinearMap.proj i) by
      ext i j r b; simp [rowE, L₂, Matrix.mul_apply, mulVec, dotProduct, mul_comm],
      LinearMap.det_pi, LinearMap.det_toLin', det_transpose, Finset.prod_const, Finset.card_univ]

private lemma hasFDerivAt_matrix_frac_linear {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (P : Matrix a a ℂ) (Q : Matrix a b ℂ) (R : Matrix b a ℂ)
    (S : Matrix b b ℂ) {Z : Matrix a b ℂ} (hμ : IsUnit (R * Z + S)) :
    HasFDerivAt (fun Z' ↦ (P * Z' + Q) * (R * Z' + S)⁻¹)
      (mulLeftRightCLMC (P - (P * Z + Q) * (R * Z + S)⁻¹ * R) (R * Z + S)⁻¹) Z := by
  have hprod := hasFDerivAt_matrix_mul_complex (((mulLeftCLMC P).hasFDerivAt (x := Z)).add_const Q)
    ((hasFDerivAt_matrix_inv_complex hμ).comp Z (((mulLeftCLMC R).hasFDerivAt (x :=
      Z)).add_const S))
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, mulLeftRightCLMC_apply,
    mulLeftCLMC_apply, mulRightCLMC_apply, Matrix.mul_neg, Matrix.mul_assoc, Function.comp_def]
  rw [add_comm, ← sub_eq_add_neg, ← Matrix.mul_assoc (P * Z + Q),
    ← Matrix.mul_assoc ((P * Z + Q) * (R * Z + S)⁻¹), ← Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

private lemma fromBlocks_schur_block {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (G : Matrix (a ⊕ b) (a ⊕ b) ℂ) (Z : Matrix a b ℂ)
    (hμ : IsUnit (G.toBlocks₂₁ * Z + G.toBlocks₂₂)) :
    fromBlocks (1 : Matrix a a ℂ) (-((G.toBlocks₁₁ * Z + G.toBlocks₁₂) *
        (G.toBlocks₂₁ * Z + G.toBlocks₂₂)⁻¹)) 0 1 * G * fromBlocks 1 Z 0 (1 : Matrix b b ℂ) =
      fromBlocks (G.toBlocks₁₁ - (G.toBlocks₁₁ * Z + G.toBlocks₁₂) * (G.toBlocks₂₁ * Z +
        G.toBlocks₂₂)⁻¹ * G.toBlocks₂₁) 0 G.toBlocks₂₁ (G.toBlocks₂₁ * Z + G.toBlocks₂₂) := by
  set W := (G.toBlocks₁₁ * Z + G.toBlocks₁₂) * (G.toBlocks₂₁ * Z + G.toBlocks₂₂)⁻¹
  conv_lhs => arg 1; arg 2; rw [← fromBlocks_toBlocks G]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.neg_mul, ← sub_eq_add_neg, fromBlocks_inj]
  refine ⟨trivial, ?_, trivial, trivial⟩
  rw [Matrix.sub_mul, sub_add_sub_comm, show W * G.toBlocks₂₁ * Z + W * G.toBlocks₂₂ =
      G.toBlocks₁₁ * Z + G.toBlocks₁₂ by rw [Matrix.mul_assoc, ← Matrix.mul_add,
      show W = _ from rfl, Matrix.mul_assoc, inv_mul_mat hμ, Matrix.mul_one], sub_self]

end ComplexMatrixFDeriv

section HermitianActFDeriv
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Left Jacobian matrix factor `g₁₁ - (g • Z) g₂₁ ∈ M_I(ℂ)` of `splitUnitaryAct g` at `Z`. -/
def hermitianLeftFactor (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  g.toBlocks₁₁ - splitUnitaryAct g Z * g.toBlocks₂₁

theorem hermitianLeftFactor_def (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) :
    hermitianLeftFactor g Z = g.toBlocks₁₁ - splitUnitaryAct g Z * g.toBlocks₂₁ := by rfl

/-- Block-triangular Schur decomposition of `g : M_{I ⊕ I}(ℂ)` at `Z`. -/
theorem fromBlocks_mul_hermitian_mul_fromBlocks {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {Z : Matrix I I ℂ} (hμ : IsUnit (hermitianMu g Z)) :
    fromBlocks (1 : Matrix I I ℂ) (-splitUnitaryAct g Z) 0 1 * g *
        fromBlocks 1 Z 0 (1 : Matrix I I ℂ) =
      fromBlocks (hermitianLeftFactor g Z) 0 g.toBlocks₂₁ (hermitianMu g Z) := by
  simpa only [splitUnitaryAct_def, hermitianLeftFactor_def, hermitianMu_def] using
    fromBlocks_schur_block g Z (by rwa [← hermitianMu_def])

/-- Determinant relation `det (hermitianLeftFactor g Z) * det (hermitianMu g Z) = det g`. -/
theorem det_hermitianLeftFactor_mul_det_hermitianMu {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {Z : Matrix I I ℂ} (hμ : IsUnit (hermitianMu g Z)) :
    (hermitianLeftFactor g Z).det * (hermitianMu g Z).det = g.det := by
  have hd := congrArg Matrix.det (fromBlocks_mul_hermitian_mul_fromBlocks hμ)
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at hd
  simpa using hd.symm

/-- Invertibility of `hermitianLeftFactor g Z` for `g ∈ GU^+(J_I)` and `Z : H_I`. -/
theorem isUnit_hermitianLeftFactor_of_pos_similitude [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    IsUnit (hermitianLeftFactor (g.1.1 : Matrix _ _ ℂ) Z.val) := by
  have hdet := det_hermitianLeftFactor_mul_det_hermitianMu (isUnit_hermitianMu_GUPos g Z)
  refine (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
  rw [h0, zero_mul] at hdet; exact det_ne_zero_of_isUnit_mat (Units.isUnit g.1.1) hdet.symm

/-- Shimura determinant law: `det (hermitianLeftFactor g Z) * det λ(g, Z) = ν(g)^{|I|}`. -/
theorem det_hermitianLeftFactor_mul_det_hermitianLambda [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    (hermitianLeftFactor (g.1.1 : Matrix _ _ ℂ) Z.val).det *
        (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det =
      (similitudeReal g : ℂ) ^ Fintype.card I := by
  have hμ := isUnit_hermitianMu_GUPos g Z
  have hdet := det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu g Z
  rw [← det_hermitianLeftFactor_mul_det_hermitianMu hμ] at hdet
  exact mul_right_cancel₀ (det_ne_zero_of_isUnit_mat hμ) (by linear_combination hdet)

/-- Explicit determinant `det (hermitianLeftFactor g Z) = ν(g)^{|I|} * (det λ(g, Z))⁻¹`. -/
theorem det_hermitianLeftFactor_eq [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : (hermitianLeftFactor (g.1.1 : Matrix _ _ ℂ) Z.val).det =
      (similitudeReal g : ℂ) ^ Fintype.card I *
        (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det⁻¹ := by
  have hlam := det_ne_zero_of_isUnit_mat (isUnit_hermitianLambda_GUPos g Z)
  rw [← det_hermitianLeftFactor_mul_det_hermitianLambda g Z, mul_assoc, mul_inv_cancel₀ hlam,
    mul_one]

/-- Complex Fréchet differential `H ↦ hermitianLeftFactor g Z * H * μ(g, Z)⁻¹` of
`splitUnitaryAct g` at `Z`. -/
def hermitianActFDeriv [Nonempty I] (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    Matrix I I ℂ →L[ℂ] Matrix I I ℂ := mulLeftRightCLMC
  (hermitianLeftFactor (g.1.1 : Matrix _ _ ℂ) Z.val) ((hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val)⁻¹)

@[simp, grind =] theorem hermitianActFDeriv_apply [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) (H : Matrix I I ℂ) : hermitianActFDeriv g Z H =
      hermitianLeftFactor (g.1.1 : Matrix _ _ ℂ) Z.val * H *
        (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val)⁻¹ := by unfold hermitianActFDeriv; simp

/-- **Complex Fréchet derivative of `splitUnitaryAct`** at `Z ∈ HermitianUpperHalfSpace I`. -/
theorem hasFDerivAt_splitUnitaryAct [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    HasFDerivAt (splitUnitaryAct (g.1.1 : Matrix _ _ ℂ)) (hermitianActFDeriv g Z) Z.val := by
  set G : Matrix (I ⊕ I) (I ⊕ I) ℂ := (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)
  have h := hasFDerivAt_matrix_frac_linear G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂
    (by rw [← hermitianMu_def]; exact isUnit_hermitianMu_GUPos g Z)
  rw [show (fun Z' ↦ _) = splitUnitaryAct G from funext fun Z' ↦ (splitUnitaryAct_def G Z').symm]
    at h
  simpa only [hermitianActFDeriv, hermitianLeftFactor_def, splitUnitaryAct_def, hermitianMu_def]

/-- Left-factor form of the Jacobian determinant of `hermitianActFDeriv g Z`. -/
theorem det_hermitianActFDeriv_leftFactor [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : LinearMap.det (hermitianActFDeriv g Z).toLinearMap =
      (hermitianLeftFactor (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ Fintype.card I *
        (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-(Fintype.card I : ℤ)) := by
  change LinearMap.det (mulLeftRightCLMC _ _).toLinearMap = _
  rw [det_mulLeftRightCLMC, det_nonsing_inv, Ring.inverse_eq_inv', inv_pow,
    ← zpow_natCast ((hermitianMu _ Z.val).det), ← zpow_neg_field]

/-- Complex Jacobian determinant `det (hermitianActFDeriv g Z)` on `H_I`. -/
theorem det_hermitianActFDeriv [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : LinearMap.det (hermitianActFDeriv g Z).toLinearMap =
      (similitudeReal g : ℂ) ^ (Fintype.card I ^ 2) *
        (hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-(Fintype.card I : ℤ)) *
        (hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-(Fintype.card I : ℤ)) := by
  rw [det_hermitianActFDeriv_leftFactor, det_hermitianLeftFactor_eq g Z, mul_pow, ← pow_mul,
    ← sq, inv_pow, ← zpow_natCast ((hermitianLambda _ Z.val).det), ← zpow_neg_field]

/-- Relation between `det (hermitianActFDeriv g Z)` and `hermitianWeightFactor I |I| (-|I|)`. -/
theorem det_hermitianActFDeriv_eq_weightFactor [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : LinearMap.det (hermitianActFDeriv g Z).toLinearMap =
      (similitudeReal g : ℂ) ^ (Fintype.card I ^ 2) *
        (hermitianWeightFactor I (Fintype.card I) (-(Fintype.card I : ℤ)) g Z : ℂ)⁻¹ := by
  rw [det_hermitianActFDeriv, val_hermitianWeightFactor_apply, neg_neg, mul_inv,
    ← zpow_neg_field, ← zpow_neg_field]; ring

end HermitianActFDeriv

section TubeActFDerivAndDensity
open scoped Matrix.Norms.L2Operator
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- Left Jacobian matrix factor `α₁₁ - (α • Z) α₂₁ ∈ M_{s ⊕ t}(ℂ)` of `tubeAct α` at `Z`. -/
def tubeLeftFactor (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix (s ⊕ t) (s ⊕ t) ℂ := α.toBlocks₁₁ - tubeAct α Z * α.toBlocks₂₁

omit [DecidableEq t] in
theorem tubeLeftFactor_def (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    tubeLeftFactor α Z = α.toBlocks₁₁ - tubeAct α Z * α.toBlocks₂₁ := by rfl

/-- Block-triangular Schur decomposition of `α` at `Z`. -/
theorem fromBlocks_mul_alpha_mul_fromBlocks {α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ}
    {Z : Matrix (s ⊕ t) s ℂ} (hμ : IsUnit (tubeMu α Z)) :
    fromBlocks (1 : Matrix (s ⊕ t) (s ⊕ t) ℂ) (-tubeAct α Z) 0 1 * α *
        fromBlocks 1 Z 0 (1 : Matrix s s ℂ) =
      fromBlocks (tubeLeftFactor α Z) 0 α.toBlocks₂₁ (tubeMu α Z) := by
  simpa only [tubeAct_def, tubeLeftFactor_def, tubeMu_def] using
    fromBlocks_schur_block α Z (by rwa [← tubeMu_def])

/-- Determinant relation `det (tubeLeftFactor α Z) * det (tubeMu α Z) = det α`. -/
theorem det_tubeLeftFactor_mul_det_tubeMu {α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ}
    {Z : Matrix (s ⊕ t) s ℂ} (hμ : IsUnit (tubeMu α Z)) :
    (tubeLeftFactor α Z).det * (tubeMu α Z).det = α.det := by
  have hd := congrArg Matrix.det (fromBlocks_mul_alpha_mul_fromBlocks hμ)
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at hd
  simpa using hd.symm

/-- Invertibility of `tubeLeftFactor α Z` for `α ∈ GU^+(S_{γ₀})` and `Z : UnitaryTubeSpace γ₀`. -/
theorem isUnit_tubeLeftFactor_of_pos_similitude [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    IsUnit (tubeLeftFactor (α.1.1 : Matrix _ _ ℂ) Z.val) := by
  have hdet := det_tubeLeftFactor_mul_det_tubeMu (isUnit_tubeMu_of_pos_similitude hγ_pos α Z)
  refine (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
  rw [h0, zero_mul] at hdet; exact det_ne_zero_of_isUnit_mat (Units.isUnit α.1.1) hdet.symm

/-- Shimura determinant law: `det (tubeLeftFactor α Z) * det λ(α, Z) = ν(α)^{|s|+|t|}`. -/
theorem det_tubeLeftFactor_mul_det_tubeLambda [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeLeftFactor (α.1.1 : Matrix _ _ ℂ) Z.val).det *
        (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det =
      (similitudeReal α : ℂ) ^ (Fintype.card s + Fintype.card t) := by
  have hμ := isUnit_tubeMu_of_pos_similitude hγ_pos α Z
  have hdet := det_mul_det_tubeLambda_eq_det_tubeMu_of_pos_similitude hγ_pos α Z
  rw [← det_tubeLeftFactor_mul_det_tubeMu hμ] at hdet
  exact mul_right_cancel₀ (det_ne_zero_of_isUnit_mat hμ) (by linear_combination hdet)

/-- Explicit determinant `det (tubeLeftFactor α Z) = ν(α)^{|s| + |t|} * (det λ(α, Z))⁻¹`. -/
theorem det_tubeLeftFactor_eq [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeLeftFactor (α.1.1 : Matrix _ _ ℂ) Z.val).det =
      (similitudeReal α : ℂ) ^ (Fintype.card s + Fintype.card t) *
        (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det⁻¹ := by
  have hlam := det_ne_zero_of_isUnit_mat (isUnit_tubeLambda_of_pos_similitude hγ_pos α Z)
  rw [← det_tubeLeftFactor_mul_det_tubeLambda hγ_pos α Z, mul_assoc, mul_inv_cancel₀ hlam, mul_one]

variable (γ₀ : GL t ℂ)

/-- Complex Fréchet differential `H ↦ tubeLeftFactor α Z * H * μ(α, Z)⁻¹` of `tubeAct α`. -/
def tubeActFDeriv [Nonempty s] (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (Z : UnitaryTubeSpace (s := s) γ₀) : Matrix (s ⊕ t) s ℂ →L[ℂ] Matrix (s ⊕ t) s ℂ :=
  mulLeftRightCLMC (tubeLeftFactor (α.1.1 : Matrix _ _ ℂ) Z.val)
    ((tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val)⁻¹)

@[simp, grind =] theorem tubeActFDeriv_apply [Nonempty s]
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀)
    (H : Matrix (s ⊕ t) s ℂ) : tubeActFDeriv γ₀ α Z H =
      tubeLeftFactor (α.1.1 : Matrix _ _ ℂ) Z.val * H *
        (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val)⁻¹ := by unfold tubeActFDeriv; simp

/-- **Complex Fréchet derivative of `tubeAct`** at `Z ∈ UnitaryTubeSpace γ₀`. -/
theorem hasFDerivAt_tubeAct [Nonempty s] (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    HasFDerivAt (tubeAct (α.1.1 : Matrix _ _ ℂ)) (tubeActFDeriv γ₀ α Z) Z.val := by
  set A : MTube s t := (α.1.1 : MTube s t)
  have h := hasFDerivAt_matrix_frac_linear A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
    (by rw [← tubeMu_def]; exact isUnit_tubeMu_of_pos_similitude hγ_pos α Z)
  rw [show (fun Z' ↦ _) = tubeAct A from funext fun Z' ↦ by rw [tubeAct_def, tubeMu_def]] at h
  simpa only [tubeActFDeriv, tubeLeftFactor_def, tubeAct_def, tubeMu_def]

/-- Left-factor form of the Jacobian determinant of `tubeActFDeriv γ₀ α Z`. -/
theorem det_tubeActFDeriv_leftFactor [Nonempty s]
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    LinearMap.det (tubeActFDeriv γ₀ α Z).toLinearMap =
      (tubeLeftFactor (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ Fintype.card s *
        (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-((Fintype.card s + Fintype.card t : ℤ))) := by
  change LinearMap.det (mulLeftRightCLMC _ _).toLinearMap = _
  rw [det_mulLeftRightCLMC, det_nonsing_inv, Ring.inverse_eq_inv', inv_pow,
    Fintype.card_sum, ← zpow_natCast ((tubeMu _ Z.val).det), ← zpow_neg_field]; push_cast; rfl

/-- Complex Jacobian determinant `det (tubeActFDeriv γ₀ α Z)`. -/
theorem det_tubeActFDeriv [Nonempty s] (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    LinearMap.det (tubeActFDeriv γ₀ α Z).toLinearMap =
      (similitudeReal α : ℂ) ^ ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-(Fintype.card s : ℤ)) *
        (tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val).det ^ (-((Fintype.card s + Fintype.card t : ℤ))) := by
  rw [det_tubeActFDeriv_leftFactor, det_tubeLeftFactor_eq hγ_pos α Z, mul_pow, ← pow_mul, inv_pow,
    ← zpow_natCast ((tubeLambda γ₀ _ Z.val).det), ← zpow_neg_field]

/-- Relation between `det (tubeActFDeriv γ₀ α Z)` and `tubeWeightFactor hγ_pos (|s|+|t|) (-|s|)`. -/
theorem det_tubeActFDeriv_eq_weightFactor [Nonempty s]
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    LinearMap.det (tubeActFDeriv γ₀ α Z).toLinearMap =
      (similitudeReal α : ℂ) ^ ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeWeightFactor hγ_pos (Fintype.card s + Fintype.card t)
          (-(Fintype.card s : ℤ)) α Z : ℂ)⁻¹ := by
  rw [det_tubeActFDeriv γ₀ hγ_pos α Z, val_tubeWeightFactor_apply, neg_neg, mul_inv,
    ← zpow_neg_field, ← zpow_neg_field]; ring

/-- **Invariant Hermitian volume density** under `GU^+(S_{γ₀})`. -/
theorem invariant_hermitian_volume_density [Nonempty s]
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    let _ := Fact.mk hγ_pos
    ‖(tubeKernel γ₀ (α • Z).val).det‖ ^ (-(2 * Fintype.card s + Fintype.card t : ℤ)) *
        ‖LinearMap.det (tubeActFDeriv γ₀ α Z).toLinearMap‖ ^ (2 : ℤ) =
      ‖(tubeKernel γ₀ Z.val).det‖ ^ (-(2 * Fintype.card s + Fintype.card t : ℤ)) := by
  intro _; set A := (α.1.1 : MTube s t); set ν := similitudeReal α
  set r₁ : ℤ := (Fintype.card s : ℤ); set r₂ : ℤ := (Fintype.card t : ℤ); set w : ℤ := 2 * r₁ + r₂
  set dμ := ‖(tubeMu A Z.val).det‖; set dlam := ‖(tubeLambda γ₀ A Z.val).det‖
  have hν_pos := similitudeReal_pos α; have hν_ne : ν ≠ 0 := hν_pos.ne'
  have hμ_ne : dμ ≠ 0 :=
    norm_ne_zero_iff.mpr (det_ne_zero_of_isUnit_mat (isUnit_tubeMu_of_pos_similitude hγ_pos α Z))
  have hkern := congrArg (fun M ↦ ‖M.det‖) (tubeMu_conjTranspose_mul_tubeKernel_mul hγ_pos
    Z.isIn_domain hν_pos (isUnitarySimilitude_GUPos α))
  rw [det_mul, det_mul, det_conjTranspose, det_smul, norm_mul, norm_mul, norm_mul, norm_star,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hν_pos.le,
    ← val_smul_GUPos_tube (hγ := ⟨hγ_pos⟩)] at hkern
  have hact : ‖(tubeKernel γ₀ (α • Z).val).det‖ =
      ν ^ r₁ * dμ ^ (-2 : ℤ) * ‖(tubeKernel γ₀ Z.val).det‖ := by
    rw [← mul_one ‖(tubeKernel γ₀ (α • Z).val).det‖, ← mul_inv_cancel₀ (pow_ne_zero 2 hμ_ne),
      ← mul_assoc, show ‖(tubeKernel γ₀ (α • Z).val).det‖ * dμ ^ 2 =
        ν ^ r₁ * ‖(tubeKernel γ₀ Z.val).det‖ by
          rw [show r₁ = (Fintype.card s : ℤ) from rfl, zpow_natCast]; linear_combination hkern,
      ← zpow_natCast dμ 2, ← zpow_neg_field]; ring
  have hlam2 : dlam ^ (2 : ℤ) = ν ^ r₂ * dμ ^ (2 : ℤ) := by
    simpa only [r₂, zpow_natCast, zpow_ofNat] using norm_sq_det_tubeLambda_eq hγ_pos α Z
  have hjac : ‖LinearMap.det (tubeActFDeriv γ₀ α Z).toLinearMap‖ ^ (2 : ℤ) =
      ν ^ (w * r₁) * dμ ^ (-(2 * w)) := by
    have h := congrArg norm (det_tubeActFDeriv γ₀ hγ_pos α Z)
    rw [norm_mul, norm_mul, norm_pow, norm_zpow, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg hν_pos.le] at h
    rw [h, mul_zpow, mul_zpow, ← zpow_natCast ν, ← zpow_mul_field, ← zpow_mul_field dlam,
      ← zpow_mul_field dμ, mul_comm (-(Fintype.card s : ℤ)) 2, zpow_mul_field dlam 2, hlam2,
      mul_zpow, ← zpow_mul_field ν, ← zpow_mul_field dμ,
      show ∀ a b c d : ℝ, (a * (b * c)) * d = (a * b) * (c * d) by intros; ring,
      ← zpow_add₀ hν_ne, ← zpow_add₀ hμ_ne]
    refine congrArg₂ (· * ·) (congrArg (ν ^ ·) ?_) (congrArg (dμ ^ ·) ?_) <;>
      simp only [r₁, r₂, w] <;> push_cast <;> ring
  rw [show -(2 * Fintype.card s + Fintype.card t : ℤ) = -w by simp [w, r₁, r₂], hact, mul_zpow,
    mul_zpow, ← zpow_mul_field ν, ← zpow_mul_field dμ, hjac,
    show ∀ a b c d e : ℝ, (a * b * c) * (d * e) = (a * d) * (b * e) * c by intros; ring,
    ← zpow_add₀ hν_ne, ← zpow_add₀ hμ_ne, show r₁ * -w + w * r₁ = 0 by ring,
    show (-2 : ℤ) * -w + -(2 * w) = 0 by ring, zpow_zero, zpow_zero, one_mul, one_mul]

end TubeActFDerivAndDensity

/-! ### 4. Holomorphic Top-Degree Differential Forms and Canonical Bundle Weights -/

section TopDegreeDifferentialForms
open scoped Matrix.Norms.L2Operator

/-- Canonical matrix coordinate basis on `Matrix m n ℂ`, indexed by `m × n`. -/
def matrixEntryBasis (m n : Type*) [Fintype m] [Fintype n] :
    Module.Basis (m × n) ℂ (Matrix m n ℂ) := Matrix.stdBasis ℂ m n

theorem matrixEntryBasis_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) : matrixEntryBasis m n (i, j) = Matrix.single i j (1 : ℂ) := by
  unfold matrixEntryBasis; exact Matrix.stdBasis_eq_single ℂ i j

section HermitianTopForms
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private lemma hermitianWeightSlash_u_eq (g : U (Matrix.J I ℂ)) (f : HermitianUpperHalfSpace I → ℂ)
    (Z : HermitianUpperHalfSpace I) : f (g • Z) * ((similitudeReal (uToGUPos (Matrix.J I ℂ) g) :
        ℂ) ^ (Fintype.card I ^ 2) * (hermitianWeightFactor I (Fintype.card I)
        (-(Fintype.card I : ℤ)) (uToGUPos (Matrix.J I ℂ) g) Z : ℂ)⁻¹) =
      hermitianWeightSlash I (Fintype.card I) (-(Fintype.card I : ℤ))
        (uToGUPos (Matrix.J I ℂ) g) f Z := by
  rw [similitudeReal_uToGUPos, Complex.ofReal_one, one_pow, one_mul,
    hermitianWeightSlash_eq_slashLinearMap, AutomorphyFactor.slashLinearMap_apply, Units.smul_def,
    Units.val_zpow_eq_zpow_val, zpow_neg_field, zpow_one, uToGUPos_smul, smul_eq_mul, mul_comm]

/-- Pullback of a top-degree alternating form on `Matrix I I ℂ` along `hermitianActFDeriv g Z`
scales by `ν^{|I|²} * (hermitianWeightFactor I |I| (-|I|) g Z)⁻¹`. -/
theorem hermitianTopForm_compLinearMap (ω : Matrix I I ℂ [⋀^(I × I)]→ₗ[ℂ] ℂ)
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    ω.compLinearMap (hermitianActFDeriv g Z).toLinearMap = ((similitudeReal g : ℂ) ^
        (Fintype.card I ^ 2) * (hermitianWeightFactor I (Fintype.card I)
        (-(Fintype.card I : ℤ)) g Z : ℂ)⁻¹) • ω := by
  rw [ω.compLinearMap_eq_det_smul (matrixEntryBasis I I), det_hermitianActFDeriv_eq_weightFactor]

/-- Pullback of `ω Z = f Z • vol₀` on `H_I` by `g : U (Matrix.J I ℂ)` equals the canonical
bundle Shimura slash of weight `(|I|, -|I|)`. -/
theorem hermitianTopForm_pullback_eq_weightSlash (g : U (Matrix.J I ℂ))
    (f : HermitianUpperHalfSpace I → ℂ) (vol₀ : Matrix I I ℂ [⋀^(I × I)]→ₗ[ℂ] ℂ)
    (Z : HermitianUpperHalfSpace I) : (f (g • Z) • vol₀).compLinearMap
        (hermitianActFDeriv (uToGUPos (Matrix.J I ℂ) g) Z).toLinearMap =
      hermitianWeightSlash I (Fintype.card I) (-(Fintype.card I : ℤ))
        (uToGUPos (Matrix.J I ℂ) g) f Z • vol₀ := by
  change f (g • Z) • vol₀.compLinearMap _ = _
  rw [hermitianTopForm_compLinearMap, smul_smul, hermitianWeightSlash_u_eq]

/-- Continuous alternating form pullback on `Matrix I I ℂ` along `hermitianActFDeriv g Z`. -/
theorem hermitianContinuousTopForm_compContinuousLinearMap (ω : Matrix I I ℂ [⋀^(I × I)]→L[ℂ] ℂ)
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    ω.compContinuousLinearMap (hermitianActFDeriv g Z) = ((similitudeReal g : ℂ) ^
        (Fintype.card I ^ 2) * (hermitianWeightFactor I (Fintype.card I)
        (-(Fintype.card I : ℤ)) g Z : ℂ)⁻¹) • ω := by
  ext v; rw [(ω.compContinuousLinearMap (hermitianActFDeriv g Z)).apply_eq_det_mul
      (matrixEntryBasis I I) v, ContinuousAlternatingMap.compContinuousLinearMap_apply_basis,
    det_hermitianActFDeriv_eq_weightFactor, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ω.apply_eq_det_mul (matrixEntryBasis I I) v]; ring

/-- Canonical coordinate holomorphic volume form `dz` on `H_I` pulls back by
`det (hermitianActFDeriv g Z)`. -/
theorem hermitianContinuousDet_compContinuousLinearMap (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    (matrixEntryBasis I I).continuousDet.compContinuousLinearMap (hermitianActFDeriv g Z) =
      ((similitudeReal g : ℂ) ^ (Fintype.card I ^ 2) * (hermitianWeightFactor I (Fintype.card I)
        (-(Fintype.card I : ℤ)) g Z : ℂ)⁻¹) • (matrixEntryBasis I I).continuousDet :=
  hermitianContinuousTopForm_compContinuousLinearMap _ g Z

/-- Scalar coordinate `topFormEquiv` formula for pullback on `H_I`. -/
theorem hermitianTopFormEquiv_compContinuousLinearMap (ω : Matrix I I ℂ [⋀^(I × I)]→L[ℂ] ℂ)
    (g : GUPos (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (matrixEntryBasis I I).topFormEquiv (ω.compContinuousLinearMap (hermitianActFDeriv g Z)) =
      ((similitudeReal g : ℂ) ^ (Fintype.card I ^ 2) * (hermitianWeightFactor I (Fintype.card I)
        (-(Fintype.card I : ℤ)) g Z : ℂ)⁻¹) * (matrixEntryBasis I I).topFormEquiv ω := by
  rw [hermitianContinuousTopForm_compContinuousLinearMap, map_smul, smul_eq_mul]

/-- Continuous top-degree differential form pullback on `H_I` by `g : U (Matrix.J I ℂ)`. -/
theorem hermitianContinuousTopForm_pullback_eq_weightSlash (g : U (Matrix.J I ℂ))
    (f : HermitianUpperHalfSpace I → ℂ) (vol₀ : Matrix I I ℂ [⋀^(I × I)]→L[ℂ] ℂ)
    (Z : HermitianUpperHalfSpace I) : (f (g • Z) • vol₀).compContinuousLinearMap
        (hermitianActFDeriv (uToGUPos (Matrix.J I ℂ) g) Z) =
      hermitianWeightSlash I (Fintype.card I) (-(Fintype.card I : ℤ))
        (uToGUPos (Matrix.J I ℂ) g) f Z • vol₀ := by
  change f (g • Z) • vol₀.compContinuousLinearMap _ = _
  rw [hermitianContinuousTopForm_compContinuousLinearMap, smul_smul, hermitianWeightSlash_u_eq]

end HermitianTopForms

section TubeTopForms
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
variable [Nonempty s] {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)

private lemma tubeWeightSlash_u_eq (α : U (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (f : UnitaryTubeSpace (s := s) γ₀ → ℂ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    f (tubeUAct hγ_pos α Z) * ((similitudeReal (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) :
          ℂ) ^ ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeWeightFactor hγ_pos (Fintype.card s + Fintype.card t) (-(Fintype.card s : ℤ))
          (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) Z : ℂ)⁻¹) =
      tubeWeightSlash hγ_pos (Fintype.card s + Fintype.card t) (-(Fintype.card s : ℤ))
        (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) f Z := by
  let _ := Fact.mk hγ_pos
  rw [similitudeReal_uToGUPos, Complex.ofReal_one, one_pow, one_mul,
    tubeWeightSlash_eq_slashLinearMap, AutomorphyFactor.slashLinearMap_apply, Units.smul_def,
    Units.val_zpow_eq_zpow_val, zpow_neg_field, zpow_one, smul_GUPos_tube_eq,
    ← tubeUAct_eq_tubeGUPosAct hγ_pos α Z, smul_eq_mul, mul_comm]

/-- Pullback of a top-degree alternating form on `Matrix (s ⊕ t) s ℂ` along `tubeActFDeriv γ₀ α Z`
scales by `ν^{(|s| + |t|) * |s|} * (tubeWeightFactor hγ_pos (|s| + |t|) (-|s|) α Z)⁻¹`. -/
theorem tubeTopForm_compLinearMap (ω : Matrix (s ⊕ t) s ℂ [⋀^((s ⊕ t) × s)]→ₗ[ℂ] ℂ)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    ω.compLinearMap (tubeActFDeriv γ₀ α Z).toLinearMap = ((similitudeReal α : ℂ) ^
        ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeWeightFactor hγ_pos (Fintype.card s + Fintype.card t)
          (-(Fintype.card s : ℤ)) α Z : ℂ)⁻¹) • ω := by
  rw [ω.compLinearMap_eq_det_smul (matrixEntryBasis (s ⊕ t) s),
    det_tubeActFDeriv_eq_weightFactor γ₀ hγ_pos α Z]

/-- Pullback of `ω Z = f Z • vol₀` on `UnitaryTubeSpace γ₀` by `α : U (skewTubeForm s γ₀)`
equals the canonical bundle Shimura slash of weight `(|s| + |t|, -|s|)`. -/
theorem tubeTopForm_pullback_eq_weightSlash (α : U (skewTubeForm s (γ₀ : Matrix t t ℂ)))
    (f : UnitaryTubeSpace (s := s) γ₀ → ℂ) (vol₀ : Matrix (s ⊕ t) s ℂ [⋀^((s ⊕ t) × s)]→ₗ[ℂ] ℂ)
    (Z : UnitaryTubeSpace (s := s) γ₀) : (f (tubeUAct hγ_pos α Z) • vol₀).compLinearMap
        (tubeActFDeriv γ₀ (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) Z).toLinearMap =
      tubeWeightSlash hγ_pos (Fintype.card s + Fintype.card t) (-(Fintype.card s : ℤ))
        (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) f Z • vol₀ := by
  change f (tubeUAct hγ_pos α Z) • vol₀.compLinearMap _ = _
  rw [tubeTopForm_compLinearMap hγ_pos, smul_smul, tubeWeightSlash_u_eq]

/-- Continuous alternating form pullback on `Matrix (s ⊕ t) s ℂ` along `tubeActFDeriv γ₀ α Z`. -/
theorem tubeContinuousTopForm_compContinuousLinearMap
    (ω : Matrix (s ⊕ t) s ℂ [⋀^((s ⊕ t) × s)]→L[ℂ] ℂ)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    ω.compContinuousLinearMap (tubeActFDeriv γ₀ α Z) = ((similitudeReal α : ℂ) ^
        ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeWeightFactor hγ_pos (Fintype.card s + Fintype.card t)
          (-(Fintype.card s : ℤ)) α Z : ℂ)⁻¹) • ω := by
  ext v; rw [(ω.compContinuousLinearMap (tubeActFDeriv γ₀ α Z)).apply_eq_det_mul
      (matrixEntryBasis (s ⊕ t) s) v, ContinuousAlternatingMap.compContinuousLinearMap_apply_basis,
    det_tubeActFDeriv_eq_weightFactor γ₀ hγ_pos α Z, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, ω.apply_eq_det_mul (matrixEntryBasis (s ⊕ t) s) v]; ring

/-- Canonical coordinate holomorphic volume form `dz` on `UnitaryTubeSpace γ₀` pulls back by
`det (tubeActFDeriv γ₀ α Z)`. -/
theorem tubeContinuousDet_compContinuousLinearMap
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (matrixEntryBasis (s ⊕ t) s).continuousDet.compContinuousLinearMap (tubeActFDeriv γ₀ α Z) =
      ((similitudeReal α : ℂ) ^ ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeWeightFactor hγ_pos (Fintype.card s + Fintype.card t)
          (-(Fintype.card s : ℤ)) α Z : ℂ)⁻¹) • (matrixEntryBasis (s ⊕ t) s).continuousDet :=
  tubeContinuousTopForm_compContinuousLinearMap hγ_pos _ α Z

/-- Scalar coordinate `topFormEquiv` formula for pullback on `UnitaryTubeSpace γ₀`. -/
theorem tubeTopFormEquiv_compContinuousLinearMap
    (ω : Matrix (s ⊕ t) s ℂ [⋀^((s ⊕ t) × s)]→L[ℂ] ℂ)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (matrixEntryBasis (s ⊕ t) s).topFormEquiv (ω.compContinuousLinearMap (tubeActFDeriv γ₀ α Z)) =
      ((similitudeReal α : ℂ) ^ ((Fintype.card s + Fintype.card t) * Fintype.card s) *
        (tubeWeightFactor hγ_pos (Fintype.card s + Fintype.card t)
          (-(Fintype.card s : ℤ)) α Z : ℂ)⁻¹) * (matrixEntryBasis (s ⊕ t) s).topFormEquiv ω := by
  rw [tubeContinuousTopForm_compContinuousLinearMap hγ_pos ω α Z, map_smul, smul_eq_mul]

/-- Continuous top-degree differential form pullback on `UnitaryTubeSpace γ₀` by
`α : U (skewTubeForm s γ₀)`. -/
theorem tubeContinuousTopForm_pullback_eq_weightSlash
    (α : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (f : UnitaryTubeSpace (s := s) γ₀ → ℂ)
    (vol₀ : Matrix (s ⊕ t) s ℂ [⋀^((s ⊕ t) × s)]→L[ℂ] ℂ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (f (tubeUAct hγ_pos α Z) • vol₀).compContinuousLinearMap
        (tubeActFDeriv γ₀ (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) Z) =
      tubeWeightSlash hγ_pos (Fintype.card s + Fintype.card t) (-(Fintype.card s : ℤ))
        (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) α) f Z • vol₀ := by
  change f (tubeUAct hγ_pos α Z) • vol₀.compContinuousLinearMap _ = _
  rw [tubeContinuousTopForm_compContinuousLinearMap hγ_pos, smul_smul, tubeWeightSlash_u_eq]

end TubeTopForms
end TopDegreeDifferentialForms

/-! ### 5. Non-Degenerate Concrete Examples -/

section Examples

private abbrev exampleSplitMat (I : Type*) [DecidableEq I] :
    Matrix (I ⊕ I) (I ⊕ I) ℂ := fromBlocks ((3 : ℂ) • (1 : Matrix I I ℂ)) 1 1 1

private lemma exampleSplit_mul_J (I : Type*) [Fintype I] [DecidableEq I] :
    exampleSplitMat I * Matrix.J I ℂ * (exampleSplitMat I)ᴴ = (2 : ℂ) • Matrix.J I ℂ := by
  rw [exampleSplitMat, Matrix.J, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp <;> ring

private def exampleSplitGUPos (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    GUPos (Matrix.J I ℂ) :=
  let invM := fromBlocks ((2⁻¹ : ℂ) • (1 : Matrix I I ℂ)) (-(2⁻¹ : ℂ) • 1)
    (-(2⁻¹ : ℂ) • 1) ((3 / 2 : ℂ) • 1)
  have hinv : exampleSplitMat I * invM = 1 ∧ invM * exampleSplitMat I = 1 := by
    constructor <;> rw [exampleSplitMat, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp <;> ring
  let gGL : GL (I ⊕ I) ℂ := ⟨exampleSplitMat I, invM, hinv.1, hinv.2⟩
  have hGU : gGL ∈ GU (Matrix.J I ℂ) :=
    mem_GU_iff.mpr ⟨Units.mk0 2 (by norm_num), by simp, exampleSplit_mul_J I⟩
  ⟨⟨gGL, hGU⟩, mem_GUPos_iff.mpr <| by
    rw [(similitude_eq_iff ⟨gGL, hGU⟩ (Units.mk0 2 (by norm_num))).mpr (exampleSplit_mul_J I)]
    norm_num⟩

private lemma exampleSplit_checks (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (k₁ k₂ : ℤ) (ω : Matrix I I ℂ [⋀^(I × I)]→ₗ[ℂ] ℂ) :
    let g := exampleSplitGUPos I; let Z : HermitianUpperHalfSpace I := .imagOne
    similitudeReal g = 2 ∧ (hermitianWeightFactor I k₁ k₂ g Z : ℂ) =
        ((1 + Complex.I) ^ Fintype.card I) ^ k₁ * ((1 + Complex.I) ^ Fintype.card I) ^ (-k₂) ∧
      HasFDerivAt (splitUnitaryAct (g.1.1 : Matrix _ _ ℂ)) (hermitianActFDeriv g Z) Z.val ∧
      ω.compLinearMap (hermitianActFDeriv g Z).toLinearMap = ((2 : ℂ) ^ (Fintype.card I ^ 2) *
          (hermitianWeightFactor I (Fintype.card I) (-(Fintype.card I : ℤ)) g Z : ℂ)⁻¹) • ω := by
  intro g Z; have hM : (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) = exampleSplitMat I := rfl
  have hsim : similitudeReal g = 2 := Complex.ofReal_injective <| by
    rw [ofReal_similitudeReal]; exact (smul_form_eq_iff (Matrix.J I ℂ)).mp
      ((mul_form_mul_conjTranspose g.1).symm.trans (by rw [hM]; exact exampleSplit_mul_J I))
  have hml : hermitianMu (g.1.1 : Matrix _ _ ℂ) Z.val = (1 + Complex.I) • 1 ∧
      hermitianLambda (g.1.1 : Matrix _ _ ℂ) Z.val = (1 + Complex.I) • 1 := by
    rw [hM, exampleSplitMat, HermitianUpperHalfSpace.val_imagOne]
    constructor <;> [rw [hermitianMu_fromBlocks]; rw [hermitianLambda_fromBlocks]] <;>
      simp [add_smul, add_comm]
  exact ⟨hsim, by rw [val_hermitianWeightFactor_apply, hml.1, hml.2]; simp,
    hasFDerivAt_splitUnitaryAct g Z, by simpa [hsim] using hermitianTopForm_compLinearMap ω g Z⟩

-- Concrete `GU(1, 1)`, `GU(2, 2)`, and `GU(2, 1)` non-vacuity and Jacobian witnesses.
example (k₁ k₂ : ℤ) (ω₁ : Matrix (Fin 1) (Fin 1) ℂ [⋀^(Fin 1 × Fin 1)]→ₗ[ℂ] ℂ)
    (ω₂ : Matrix (Fin 2) (Fin 2) ℂ [⋀^(Fin 2 × Fin 2)]→ₗ[ℂ] ℂ) :
    let g₁ := exampleSplitGUPos (Fin 1); let g₂ := exampleSplitGUPos (Fin 2)
    (similitudeReal g₁ = 2 ∧ ω₁.compLinearMap (hermitianActFDeriv g₁ .imagOne).toLinearMap =
        ((2 : ℂ) * (hermitianWeightFactor (Fin 1) 1 (-1) g₁ .imagOne : ℂ)⁻¹) • ω₁) ∧
    (similitudeReal g₂ = 2 ∧ (hermitianWeightFactor (Fin 2) k₁ k₂ g₂ .imagOne : ℂ) =
        ((1 + Complex.I) ^ (2 : ℕ)) ^ k₁ * ((1 + Complex.I) ^ (2 : ℕ)) ^ (-k₂) ∧
      ω₂.compLinearMap (hermitianActFDeriv g₂ .imagOne).toLinearMap =
        ((2 : ℂ) ^ 4 * (hermitianWeightFactor (Fin 2) 2 (-2) g₂ .imagOne : ℂ)⁻¹) • ω₂) := by
  have h₁ := exampleSplit_checks (Fin 1) k₁ k₂ ω₁; have h₂ := exampleSplit_checks (Fin 2) k₁ k₂ ω₂
  exact ⟨⟨h₁.1, by simpa using h₁.2.2.2⟩, ⟨h₂.1, by simpa using h₂.2.1, by simpa using h₂.2.2.2⟩⟩

example (k₁ k₂ : ℤ) (ω : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ [⋀^((Fin 1 ⊕ Fin 1) × Fin 1)]→ₗ[ℂ] ℂ) :
    ∃ (γ₀ : GL (Fin 1) ℂ) (hγ : (-Complex.I • (γ₀ : Matrix (Fin 1) (Fin 1) ℂ)).PosDef)
      (α₁ α₂ : GUPos (skewTubeForm (Fin 1) (γ₀ : Matrix (Fin 1) (Fin 1) ℂ))),
      let _ := Fact.mk hγ; let Z₀ := UnitaryTubeSpace.origin (Fin 1) γ₀
      similitudeReal α₁ = 4 ∧ tubeWeightFactor hγ k₁ k₂ (α₁ * α₂) Z₀ =
          tubeWeightFactor hγ k₁ k₂ α₁ (α₂ • Z₀) * tubeWeightFactor hγ k₁ k₂ α₂ Z₀ ∧
        HasFDerivAt (tubeAct ((α₁ * α₂).1.1 : Matrix _ _ ℂ)) (tubeActFDeriv γ₀ (α₁ * α₂) Z₀)
          Z₀.val ∧ ω.compLinearMap (tubeActFDeriv γ₀ (α₁ * α₂) Z₀).toLinearMap =
          ((similitudeReal (α₁ * α₂) : ℂ) ^ 2 *
            (tubeWeightFactor hγ 2 (-1) (α₁ * α₂) Z₀ : ℂ)⁻¹) • ω := by
  let γ₀ : GL (Fin 1) ℂ := GeneralLinearGroup.mk'' (Complex.I • 1) (by simp [Complex.I_ne_zero])
  have hγ : (-Complex.I • (γ₀ : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
    rw [show (γ₀ : Matrix (Fin 1) (Fin 1) ℂ) = Complex.I • 1 by simp [γ₀], smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]; exact .one
  let _ := Fact.mk hγ; let _ : HasFaithfulSMulForm _ := .of_isUnit (Units.isUnit γ₀)
  let g2GL : GL (Fin 1) ℂ := GeneralLinearGroup.mk'' ((2 : ℂ) • 1) (by simp)
  have h2g : (g2GL : Matrix (Fin 1) (Fin 1) ℂ) * (γ₀ : Matrix (Fin 1) (Fin 1) ℂ) *
      (g2GL : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = (4 : ℂ) • (γ₀ : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; simp [g2GL, γ₀]; ring
  let g2 : GU (γ₀ : Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨g2GL, mem_GU_iff.mpr ⟨Units.mk0 4 (by norm_num), by simp, h2g⟩⟩
  let α₁ : GUPos (skewTubeForm (Fin 1) (γ₀ : Matrix (Fin 1) (Fin 1) ℂ)) := ⟨tubeLeviToGU _
    (1, g2), mem_GUPos_iff.mpr <| by rw [similitude_tubeLeviToGU,
      (similitude_eq_iff g2 (Units.mk0 4 (by norm_num))).mpr h2g]; norm_num⟩
  let α₂ : GUPos (skewTubeForm (Fin 1) (γ₀ : Matrix (Fin 1) (Fin 1) ℂ)) := uToGUPos _ <|
    tubeHeisenbergToU (s := Fin 1) (by simp [γ₀, conjTranspose_smul, neg_smul]) 1
      (z := 1) conjTranspose_one
  refine ⟨γ₀, hγ, α₁, α₂, Complex.ofReal_injective ?_,
    (tubeWeightFactor hγ k₁ k₂).apply_mul α₁ α₂ _, hasFDerivAt_tubeAct γ₀ hγ (α₁ * α₂) _, ?_⟩
  · rw [ofReal_similitudeReal]; change ((similitude _ (tubeLeviToGU _ _) : ℂˣ) : ℂ) = 4
    rw [similitude_tubeLeviToGU]; exact (smul_form_eq_iff _).mp
      ((mul_form_mul_conjTranspose g2).symm.trans h2g)
  · have h := tubeTopForm_compLinearMap hγ ω (α₁ * α₂) (UnitaryTubeSpace.origin (Fin 1) γ₀)
    simp only [Fintype.card_fin, Nat.cast_one] at h
    rw [show (1 + 1) * 1 = 2 from rfl, show (1 + 1 : ℤ) = 2 from rfl] at h; exact h

end Examples

end PaperLib.UnitarySimilitude
