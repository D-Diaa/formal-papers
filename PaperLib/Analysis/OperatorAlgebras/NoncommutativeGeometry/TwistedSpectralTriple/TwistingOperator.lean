module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.Commutator

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Twisting Operators, Chiral Projections, and Doubled Representations

Operator-algebraic theory of twisting operators `γ : H →L[ℂ] H` decomposing a representation `π`
of a real or complex `⋆`-algebra `A` into chiral components `π_+, π_-` and doubling `A` to `A × A`
with the flip `⋆`-automorphism `(a, a') ↦ (a', a)`. Covers exact characterizations of idempotence,
orthogonality, self-adjointness, multiplicativity, `⋆`-preservation, and non-vanishing eigenspaces,
twisted-commutator identities for bounded anticommuting operators and unbounded odd Dirac operators,
and finite-dimensional sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `NoncommutativeGeometry.chiralProjPos`, `NoncommutativeGeometry.chiralProjNeg`,
  `NoncommutativeGeometry.chiralProjPos_mul_self_iff`,
  `NoncommutativeGeometry.chiralProjNeg_mul_self_iff`,
  `NoncommutativeGeometry.chiralProjPos_mul_chiralProjNeg_eq_zero_iff`,
  `NoncommutativeGeometry.chiralProjNeg_mul_chiralProjPos_eq_zero_iff`,
  `NoncommutativeGeometry.isSelfAdjoint_chiralProjPos_iff`,
  `NoncommutativeGeometry.isSelfAdjoint_chiralProjNeg_iff`
* `NoncommutativeGeometry.flipStarAlgEquiv`, `NoncommutativeGeometry.twistingRepPosMap`,
  `NoncommutativeGeometry.twistingRepNegMap`, `NoncommutativeGeometry.doubledRepMap`
* `NoncommutativeGeometry.twistingRep_multiplicative_iff`,
  `NoncommutativeGeometry.doubledRepMap_mul_iff`,
  `NoncommutativeGeometry.twistingRep_map_star_iff`, `NoncommutativeGeometry.doubledStarAlgHom`,
  `NoncommutativeGeometry.twistingRepPosMap_ne_zero_iff`,
  `NoncommutativeGeometry.twistingRepNegMap_ne_zero_iff`
* `NoncommutativeGeometry.mul_twistingRepPosMap_of_anticommute`,
  `NoncommutativeGeometry.mul_twistingRepNegMap_of_anticommute`,
  `NoncommutativeGeometry.twistedCommutator_doubledRepMap_of_anticommute`,
  `NoncommutativeGeometry.twistedCommutator_doubledRepMap_eq_zero_of_commute`,
  `NoncommutativeGeometry.isTwistedOperatorLipschitz_chiralProj_add`,
  `NoncommutativeGeometry.twistedCommutatorCLM_chiralProj_add`,
  `NoncommutativeGeometry.isTwistedOperatorLipschitz_doubledRepMap`,
  `NoncommutativeGeometry.twistedCommutatorCLM_doubledRepMap`
* `NoncommutativeGeometry.exists_sq_eq_one_not_map_star_fin_two`,
  `NoncommutativeGeometry.exists_sq_eq_one_twistingRepNegMap_eq_zero_fin_two`,
  `NoncommutativeGeometry.exists_nontrivial_twistingOperator_fin_two`
-/

public section
noncomputable section
open Complex
open scoped ENNReal Topology InnerProductSpace ComplexStarModule

namespace NoncommutativeGeometry

section ChiralProjections
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The positive chiral operator `P_+(γ) := 2⁻¹ • (1 + γ)` associated with `γ : H →L[ℂ] H`. -/
def chiralProjPos (γ : H →L[ℂ] H) : H →L[ℂ] H := (2⁻¹ : ℂ) • (1 + γ)

/-- Definitional formula `chiralProjPos γ = (2⁻¹ : ℂ) • (1 + γ)`. -/
theorem chiralProjPos_def (γ : H →L[ℂ] H) : chiralProjPos γ = (2⁻¹ : ℂ) • (1 + γ) := by rfl

/-- Pointwise evaluation formula `chiralProjPos γ x = (2⁻¹ : ℂ) • (x + γ x)`. -/
@[simp, grind =] theorem chiralProjPos_apply (γ : H →L[ℂ] H) (x : H) :
    chiralProjPos γ x = (2⁻¹ : ℂ) • (x + γ x) := by rfl

/-- The negative chiral operator `P_-(γ) := 2⁻¹ • (1 - γ)` associated with `γ : H →L[ℂ] H`. -/
def chiralProjNeg (γ : H →L[ℂ] H) : H →L[ℂ] H := (2⁻¹ : ℂ) • (1 - γ)

/-- Definitional formula `chiralProjNeg γ = (2⁻¹ : ℂ) • (1 - γ)`. -/
theorem chiralProjNeg_def (γ : H →L[ℂ] H) : chiralProjNeg γ = (2⁻¹ : ℂ) • (1 - γ) := by rfl

/-- Pointwise evaluation formula `chiralProjNeg γ x = (2⁻¹ : ℂ) • (x - γ x)`. -/
@[simp, grind =] theorem chiralProjNeg_apply (γ : H →L[ℂ] H) (x : H) :
    chiralProjNeg γ x = (2⁻¹ : ℂ) • (x - γ x) := by rfl

private lemma inv_two_ne_zero : (2⁻¹ : ℂ) ≠ 0 := inv_ne_zero two_ne_zero

private lemma inv_four_ne_zero : (4⁻¹ : ℂ) ≠ 0 := inv_ne_zero (by norm_num)

/-- Resolution of the identity `chiralProjPos γ + chiralProjNeg γ = 1`. -/
@[simp] theorem chiralProjPos_add_chiralProjNeg (γ : H →L[ℂ] H) :
    chiralProjPos γ + chiralProjNeg γ = 1 := by
  rw [chiralProjPos_def, chiralProjNeg_def, ← smul_add,
    show (1 + γ) + (1 - γ) = (2 : ℂ) • (1 : H →L[ℂ] H) by rw [two_smul]; abel,
    inv_smul_smul₀ two_ne_zero]

/-- Commuted resolution of the identity `chiralProjNeg γ + chiralProjPos γ = 1`. -/
@[simp] theorem chiralProjNeg_add_chiralProjPos (γ : H →L[ℂ] H) :
    chiralProjNeg γ + chiralProjPos γ = 1 := by rw [add_comm, chiralProjPos_add_chiralProjNeg]

/-- Grading recovery `chiralProjPos γ - chiralProjNeg γ = γ`. -/
@[simp] theorem chiralProjPos_sub_chiralProjNeg (γ : H →L[ℂ] H) :
    chiralProjPos γ - chiralProjNeg γ = γ := by
  rw [chiralProjPos_def, chiralProjNeg_def, ← smul_sub,
    show (1 + γ) - (1 - γ) = (2 : ℂ) • γ by rw [two_smul]; abel, inv_smul_smul₀ two_ne_zero]

/-- Opposite grading recovery `chiralProjNeg γ - chiralProjPos γ = -γ`. -/
@[simp] theorem chiralProjNeg_sub_chiralProjPos (γ : H →L[ℂ] H) :
    chiralProjNeg γ - chiralProjPos γ = -γ := by rw [← neg_sub, chiralProjPos_sub_chiralProjNeg]

/-- Negating `γ` swaps `chiralProjPos` into `chiralProjNeg`. -/
@[simp] theorem chiralProjPos_neg (γ : H →L[ℂ] H) : chiralProjPos (-γ) = chiralProjNeg γ := by
  rw [chiralProjPos_def, chiralProjNeg_def, sub_eq_add_neg]

/-- Negating `γ` swaps `chiralProjNeg` into `chiralProjPos`. -/
@[simp] theorem chiralProjNeg_neg (γ : H →L[ℂ] H) : chiralProjNeg (-γ) = chiralProjPos γ := by
  rw [chiralProjNeg_def, chiralProjPos_def, sub_neg_eq_add]

/-- At `γ = 1`, `chiralProjPos 1 = 1`. -/
@[simp] theorem chiralProjPos_one : chiralProjPos (1 : H →L[ℂ] H) = 1 := by
  rw [chiralProjPos_def, ← two_smul ℂ (1 : H →L[ℂ] H), inv_smul_smul₀ two_ne_zero]

/-- At `γ = 1`, `chiralProjNeg 1 = 0`. -/
@[simp] theorem chiralProjNeg_one : chiralProjNeg (1 : H →L[ℂ] H) = 0 := by
  rw [chiralProjNeg_def, sub_self, smul_zero]

private lemma chiralProjPos_sq_sub (γ : H →L[ℂ] H) :
    chiralProjPos γ * chiralProjPos γ - chiralProjPos γ = (4⁻¹ : ℂ) • (γ * γ - 1) := by
  have h24 : (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ := by norm_num
  have h2 : (2⁻¹ : ℂ) = (4⁻¹ : ℂ) * 2 := by norm_num
  rw [chiralProjPos_def, smul_mul_smul_comm, h24]
  conv_lhs => rhs; rw [h2, mul_smul]
  rw [← smul_sub]; congr 1
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, two_smul]; abel

private lemma chiralProjNeg_sq_sub (γ : H →L[ℂ] H) :
    chiralProjNeg γ * chiralProjNeg γ - chiralProjNeg γ = (4⁻¹ : ℂ) • (γ * γ - 1) := by
  simpa only [chiralProjPos_neg, neg_mul_neg] using chiralProjPos_sq_sub (-γ)

private lemma chiralProjPos_mul_chiralProjNeg_eq (γ : H →L[ℂ] H) :
    chiralProjPos γ * chiralProjNeg γ = (4⁻¹ : ℂ) • (1 - γ * γ) := by
  have h24 : (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ := by norm_num
  rw [chiralProjPos_def, chiralProjNeg_def, smul_mul_smul_comm, h24]; congr 1
  rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]; abel

private lemma chiralProjNeg_mul_chiralProjPos_eq (γ : H →L[ℂ] H) :
    chiralProjNeg γ * chiralProjPos γ = (4⁻¹ : ℂ) • (1 - γ * γ) := by
  simpa only [chiralProjNeg_neg, chiralProjPos_neg, neg_mul_neg] using
    chiralProjPos_mul_chiralProjNeg_eq (-γ)

/-- `chiralProjPos γ` is idempotent if and only if `γ * γ = 1`. -/
@[simp, grind =] theorem chiralProjPos_mul_self_iff {γ : H →L[ℂ] H} :
    chiralProjPos γ * chiralProjPos γ = chiralProjPos γ ↔ γ * γ = 1 := by
  rw [← sub_eq_zero, chiralProjPos_sq_sub, smul_eq_zero, or_iff_right inv_four_ne_zero,
    sub_eq_zero]

/-- `chiralProjNeg γ` is idempotent if and only if `γ * γ = 1`. -/
@[simp, grind =] theorem chiralProjNeg_mul_self_iff {γ : H →L[ℂ] H} :
    chiralProjNeg γ * chiralProjNeg γ = chiralProjNeg γ ↔ γ * γ = 1 := by
  rw [← sub_eq_zero, chiralProjNeg_sq_sub, smul_eq_zero, or_iff_right inv_four_ne_zero,
    sub_eq_zero]

/-- `chiralProjPos γ * chiralProjNeg γ = 0` if and only if `γ * γ = 1`. -/
@[simp, grind =] theorem chiralProjPos_mul_chiralProjNeg_eq_zero_iff {γ : H →L[ℂ] H} :
    chiralProjPos γ * chiralProjNeg γ = 0 ↔ γ * γ = 1 := by
  rw [chiralProjPos_mul_chiralProjNeg_eq, smul_eq_zero, or_iff_right inv_four_ne_zero,
    sub_eq_zero, eq_comm]

/-- `chiralProjNeg γ * chiralProjPos γ = 0` if and only if `γ * γ = 1`. -/
@[simp, grind =] theorem chiralProjNeg_mul_chiralProjPos_eq_zero_iff {γ : H →L[ℂ] H} :
    chiralProjNeg γ * chiralProjPos γ = 0 ↔ γ * γ = 1 := by
  rw [chiralProjNeg_mul_chiralProjPos_eq, smul_eq_zero, or_iff_right inv_four_ne_zero,
    sub_eq_zero, eq_comm]

/-- `chiralProjPos γ` commutes with `T` on the left if and only if `γ` commutes with `T`. -/
@[grind =] theorem commute_chiralProjPos_left_iff {γ T : H →L[ℂ] H} :
    Commute (chiralProjPos γ) T ↔ Commute γ T := by
  rw [commute_iff_eq, commute_iff_eq, ← sub_eq_zero, ← sub_eq_zero (a := γ * T),
    chiralProjPos_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, one_mul, mul_add,
    mul_one, add_sub_add_left_eq_sub, smul_eq_zero, or_iff_right inv_two_ne_zero]

/-- `chiralProjNeg γ` commutes with `T` on the left if and only if `γ` commutes with `T`. -/
@[grind =] theorem commute_chiralProjNeg_left_iff {γ T : H →L[ℂ] H} :
    Commute (chiralProjNeg γ) T ↔ Commute γ T := by
  rw [← chiralProjPos_neg, commute_chiralProjPos_left_iff, Commute.neg_left_iff]

/-- `T` commutes with `chiralProjPos γ` on the right if and only if `T` commutes with `γ`. -/
@[grind =] theorem commute_chiralProjPos_right_iff {T γ : H →L[ℂ] H} :
    Commute T (chiralProjPos γ) ↔ Commute T γ := by
  rw [Commute.symm_iff, commute_chiralProjPos_left_iff, Commute.symm_iff]

/-- `T` commutes with `chiralProjNeg γ` on the right if and only if `T` commutes with `γ`. -/
@[grind =] theorem commute_chiralProjNeg_right_iff {T γ : H →L[ℂ] H} :
    Commute T (chiralProjNeg γ) ↔ Commute T γ := by
  rw [Commute.symm_iff, commute_chiralProjNeg_left_iff, Commute.symm_iff]

/-- If `Commute γ T`, then `Commute (chiralProjPos γ) T`. -/
theorem commute_chiralProjPos_left {γ T : H →L[ℂ] H} (h : Commute γ T) :
    Commute (chiralProjPos γ) T := commute_chiralProjPos_left_iff.mpr h

/-- If `Commute γ T`, then `Commute (chiralProjNeg γ) T`. -/
theorem commute_chiralProjNeg_left {γ T : H →L[ℂ] H} (h : Commute γ T) :
    Commute (chiralProjNeg γ) T := commute_chiralProjNeg_left_iff.mpr h

/-- If `Commute T γ`, then `Commute T (chiralProjPos γ)`. -/
theorem commute_chiralProjPos_right {T γ : H →L[ℂ] H} (h : Commute T γ) :
    Commute T (chiralProjPos γ) := commute_chiralProjPos_right_iff.mpr h

/-- If `Commute T γ`, then `Commute T (chiralProjNeg γ)`. -/
theorem commute_chiralProjNeg_right {T γ : H →L[ℂ] H} (h : Commute T γ) :
    Commute T (chiralProjNeg γ) := commute_chiralProjNeg_right_iff.mpr h

/-- `γ` always commutes with `chiralProjPos γ`. -/
theorem commute_chiralProjPos_self (γ : H →L[ℂ] H) : Commute γ (chiralProjPos γ) :=
  commute_chiralProjPos_right (Commute.refl γ)

/-- `γ` always commutes with `chiralProjNeg γ`. -/
theorem commute_chiralProjNeg_self (γ : H →L[ℂ] H) : Commute γ (chiralProjNeg γ) :=
  commute_chiralProjNeg_right (Commute.refl γ)

/-- Anticommutation swap: if `γ * M = -(M * γ)`, then
`M * chiralProjPos γ = chiralProjNeg γ * M`. -/
theorem mul_chiralProjPos_of_anticommute {γ M : H →L[ℂ] H} (hγM : γ * M = -(M * γ)) :
    M * chiralProjPos γ = chiralProjNeg γ * M := by
  have hMγ : M * γ = -(γ * M) := neg_eq_iff_eq_neg.mp hγM.symm
  rw [chiralProjPos_def, chiralProjNeg_def, mul_smul_comm, smul_mul_assoc, mul_add, mul_one,
    sub_mul, one_mul, hMγ, sub_eq_add_neg]

/-- Anticommutation swap: if `γ * M = -(M * γ)`, then
`M * chiralProjNeg γ = chiralProjPos γ * M`. -/
theorem mul_chiralProjNeg_of_anticommute {γ M : H →L[ℂ] H} (hγM : γ * M = -(M * γ)) :
    M * chiralProjNeg γ = chiralProjPos γ * M := by
  have hMγ : M * γ = -(γ * M) := neg_eq_iff_eq_neg.mp hγM.symm
  rw [chiralProjNeg_def, chiralProjPos_def, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one,
    add_mul, one_mul, hMγ, sub_neg_eq_add]

/-- Right anticommutation swap `chiralProjPos γ * M = M * chiralProjNeg γ`. -/
theorem chiralProjPos_mul_of_anticommute {γ M : H →L[ℂ] H} (hγM : γ * M = -(M * γ)) :
    chiralProjPos γ * M = M * chiralProjNeg γ := (mul_chiralProjNeg_of_anticommute hγM).symm

/-- Right anticommutation swap `chiralProjNeg γ * M = M * chiralProjPos γ`. -/
theorem chiralProjNeg_mul_of_anticommute {γ M : H →L[ℂ] H} (hγM : γ * M = -(M * γ)) :
    chiralProjNeg γ * M = M * chiralProjPos γ := (mul_chiralProjPos_of_anticommute hγM).symm

/-- When `γ * γ = 1`, `γ * chiralProjPos γ = chiralProjPos γ`. -/
theorem mul_chiralProjPos_of_sq_eq_one {γ : H →L[ℂ] H} (hγ2 : γ * γ = 1) :
    γ * chiralProjPos γ = chiralProjPos γ := by
  rw [chiralProjPos_def, mul_smul_comm, mul_add, mul_one, hγ2, add_comm]

/-- When `γ * γ = 1`, `chiralProjPos γ * γ = chiralProjPos γ`. -/
theorem chiralProjPos_mul_of_sq_eq_one {γ : H →L[ℂ] H} (hγ2 : γ * γ = 1) :
    chiralProjPos γ * γ = chiralProjPos γ := by
  rw [← (commute_chiralProjPos_self γ).eq, mul_chiralProjPos_of_sq_eq_one hγ2]

/-- When `γ * γ = 1`, `γ * chiralProjNeg γ = -chiralProjNeg γ`. -/
theorem mul_chiralProjNeg_of_sq_eq_one {γ : H →L[ℂ] H} (hγ2 : γ * γ = 1) :
    γ * chiralProjNeg γ = -chiralProjNeg γ := by
  rw [chiralProjNeg_def, mul_smul_comm, mul_sub, mul_one, hγ2, ← smul_neg, neg_sub]

/-- When `γ * γ = 1`, `chiralProjNeg γ * γ = -chiralProjNeg γ`. -/
theorem chiralProjNeg_mul_of_sq_eq_one {γ : H →L[ℂ] H} (hγ2 : γ * γ = 1) :
    chiralProjNeg γ * γ = -chiralProjNeg γ := by
  rw [← (commute_chiralProjNeg_self γ).eq, mul_chiralProjNeg_of_sq_eq_one hγ2]

/-- `chiralProjPos γ v = v` if and only if `γ v = v`. -/
theorem chiralProjPos_apply_eq_self_iff {γ : H →L[ℂ] H} {v : H} :
    chiralProjPos γ v = v ↔ γ v = v := by
  rw [chiralProjPos_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← two_smul ℂ v, inv_smul_smul₀ two_ne_zero]⟩
  have h2 := congrArg ((2 : ℂ) • ·) h
  rw [smul_inv_smul₀ two_ne_zero, two_smul] at h2; exact add_left_cancel h2

/-- `chiralProjNeg γ v = v` if and only if `γ v = -v`. -/
theorem chiralProjNeg_apply_eq_self_iff {γ : H →L[ℂ] H} {v : H} :
    chiralProjNeg γ v = v ↔ γ v = -v := by
  rw [← chiralProjPos_neg, chiralProjPos_apply_eq_self_iff, neg_apply, neg_eq_iff_eq_neg]

/-- When `γ * γ = 1`, `chiralProjPos γ ≠ 0` if and only if `γ` has a nonzero `+1`-eigenvector. -/
theorem chiralProjPos_ne_zero_iff {γ : H →L[ℂ] H} (hγ2 : γ * γ = 1) :
    chiralProjPos γ ≠ 0 ↔ ∃ v : H, v ≠ 0 ∧ γ v = v := by
  refine ⟨fun hne ↦ ?_, fun ⟨v, hv, hγv⟩ hzero ↦
    hv ((chiralProjPos_apply_eq_self_iff.mpr hγv).symm.trans (by simp [hzero]))⟩
  obtain ⟨w, hw⟩ : ∃ w : H, chiralProjPos γ w ≠ 0 := by
    by_contra! hall; exact hne (ContinuousLinearMap.ext hall)
  exact ⟨chiralProjPos γ w, hw,
    congrArg (fun L : H →L[ℂ] H ↦ L w) (mul_chiralProjPos_of_sq_eq_one hγ2)⟩

/-- When `γ * γ = 1`, `chiralProjNeg γ ≠ 0` if and only if `γ` has a nonzero `-1`-eigenvector. -/
theorem chiralProjNeg_ne_zero_iff {γ : H →L[ℂ] H} (hγ2 : γ * γ = 1) :
    chiralProjNeg γ ≠ 0 ↔ ∃ v : H, v ≠ 0 ∧ γ v = -v := by
  rw [← chiralProjPos_neg, chiralProjPos_ne_zero_iff (by rwa [neg_mul_neg])]
  simp only [neg_apply, neg_eq_iff_eq_neg]
end ChiralProjections

section ChiralProjectionsSelfAdjoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint of the positive chiral operator: `star (chiralProjPos γ) = chiralProjPos (star γ)`. -/
@[simp] theorem star_chiralProjPos (γ : H →L[ℂ] H) :
    star (chiralProjPos γ) = chiralProjPos (star γ) := by
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [chiralProjPos_def, chiralProjPos_def, star_smul, h2, star_add, star_one]

/-- Adjoint of the negative chiral operator: `star (chiralProjNeg γ) = chiralProjNeg (star γ)`. -/
@[simp] theorem star_chiralProjNeg (γ : H →L[ℂ] H) :
    star (chiralProjNeg γ) = chiralProjNeg (star γ) := by
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [chiralProjNeg_def, chiralProjNeg_def, star_smul, h2, star_sub, star_one]

/-- `chiralProjPos γ` is self-adjoint if and only if `γ` is self-adjoint. -/
@[simp, grind =] theorem isSelfAdjoint_chiralProjPos_iff {γ : H →L[ℂ] H} :
    IsSelfAdjoint (chiralProjPos γ) ↔ IsSelfAdjoint γ := by
  rw [isSelfAdjoint_iff, isSelfAdjoint_iff, star_chiralProjPos, ← sub_eq_zero,
    ← sub_eq_zero (a := star γ), chiralProjPos_def, chiralProjPos_def, ← smul_sub,
    add_sub_add_left_eq_sub, smul_eq_zero, or_iff_right inv_two_ne_zero]

/-- `chiralProjNeg γ` is self-adjoint if and only if `γ` is self-adjoint. -/
@[simp, grind =] theorem isSelfAdjoint_chiralProjNeg_iff {γ : H →L[ℂ] H} :
    IsSelfAdjoint (chiralProjNeg γ) ↔ IsSelfAdjoint γ := by
  rw [← chiralProjPos_neg, isSelfAdjoint_chiralProjPos_iff, isSelfAdjoint_iff,
    isSelfAdjoint_iff, star_neg, neg_inj]
end ChiralProjectionsSelfAdjoint

section FlipAndChiralMaps
/-- The involutive flip `⋆`-algebra equivalence `(a, a') ↦ (a', a)` on `A × A` over `𝕜`. -/
def flipStarAlgEquiv (𝕜 A : Type*) [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [Star A] : (A × A) ≃⋆ₐ[𝕜] (A × A) where
  toEquiv := Equiv.prodComm A A
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_star' _ := rfl

/-- Definitional coercion formula `(flipStarAlgEquiv 𝕜 A : A × A → A × A) = Prod.swap`. -/
theorem flipStarAlgEquiv_def (𝕜 A : Type*) [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [Star A] : (flipStarAlgEquiv 𝕜 A : A × A → A × A) = Prod.swap := by rfl

/-- Evaluation formula `flipStarAlgEquiv 𝕜 A p = p.swap`. -/
@[simp, grind =] theorem flipStarAlgEquiv_apply (𝕜 A : Type*) [CommSemiring 𝕜]
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A] (p : A × A) :
    flipStarAlgEquiv 𝕜 A p = p.swap := by rfl

/-- The inverse of `flipStarAlgEquiv 𝕜 A` is itself. -/
@[simp, grind =] theorem flipStarAlgEquiv_symm (𝕜 A : Type*) [CommSemiring 𝕜]
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A] :
    (flipStarAlgEquiv 𝕜 A).symm = flipStarAlgEquiv 𝕜 A := by rfl

/-- `flipStarAlgEquiv 𝕜 A` is an involution on `A × A`. -/
theorem involutive_flipStarAlgEquiv (𝕜 A : Type*) [CommSemiring 𝕜]
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A] :
    Function.Involutive (flipStarAlgEquiv 𝕜 A) := fun p ↦ by simp

variable {A H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Positive chiral component `π_+(a) := chiralProjPos γ * π a` of a map `π : A → H →L[ℂ] H`. -/
def twistingRepPosMap (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) : H →L[ℂ] H :=
  chiralProjPos γ * π a

/-- Definitional formula `twistingRepPosMap γ π a = chiralProjPos γ * π a`. -/
theorem twistingRepPosMap_def (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) :
    twistingRepPosMap γ π a = chiralProjPos γ * π a := by rfl

/-- Pointwise evaluation formula for `twistingRepPosMap γ π a` at `x : H`. -/
@[simp, grind =] theorem twistingRepPosMap_apply (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H)
    (a : A) (x : H) : twistingRepPosMap γ π a x = (2⁻¹ : ℂ) • (π a x + γ (π a x)) := by rfl

/-- Negative chiral component `π_-(a) := chiralProjNeg γ * π a` of a map `π : A → H →L[ℂ] H`. -/
def twistingRepNegMap (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) : H →L[ℂ] H :=
  chiralProjNeg γ * π a

/-- Definitional formula `twistingRepNegMap γ π a = chiralProjNeg γ * π a`. -/
theorem twistingRepNegMap_def (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) :
    twistingRepNegMap γ π a = chiralProjNeg γ * π a := by rfl

/-- Pointwise evaluation formula for `twistingRepNegMap γ π a` at `x : H`. -/
@[simp, grind =] theorem twistingRepNegMap_apply (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H)
    (a : A) (x : H) : twistingRepNegMap γ π a x = (2⁻¹ : ℂ) • (π a x - γ (π a x)) := by rfl

/-- Doubled map `(a, a') ↦ twistingRepPosMap γ π a + twistingRepNegMap γ π a'` on `A × A`. -/
def doubledRepMap (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (p : A × A) : H →L[ℂ] H :=
  twistingRepPosMap γ π p.1 + twistingRepNegMap γ π p.2

/-- Definitional formula `doubledRepMap γ π p = twistingRepPosMap γ π p.1 + ...`. -/
theorem doubledRepMap_def (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (p : A × A) :
    doubledRepMap γ π p = twistingRepPosMap γ π p.1 + twistingRepNegMap γ π p.2 := by rfl

/-- Pointwise evaluation formula for `doubledRepMap γ π p` at `x : H`. -/
@[simp, grind =] theorem doubledRepMap_apply (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H)
    (p : A × A) (x : H) : doubledRepMap γ π p x =
      (2⁻¹ : ℂ) • (π p.1 x + γ (π p.1 x)) + (2⁻¹ : ℂ) • (π p.2 x - γ (π p.2 x)) := by rfl

/-- Sum of chiral components recovers `π a`: `π_+(a) + π_-(a) = π(a)`. -/
@[simp] theorem twistingRepPosMap_add_twistingRepNegMap (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H)
    (a : A) : twistingRepPosMap γ π a + twistingRepNegMap γ π a = π a := by
  rw [twistingRepPosMap_def, twistingRepNegMap_def, ← add_mul, chiralProjPos_add_chiralProjNeg,
    one_mul]

/-- Difference of chiral components recovers `γ * π a`: `π_+(a) - π_-(a) = γ * π(a)`. -/
@[simp] theorem twistingRepPosMap_sub_twistingRepNegMap (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H)
    (a : A) : twistingRepPosMap γ π a - twistingRepNegMap γ π a = γ * π a := by
  rw [twistingRepPosMap_def, twistingRepNegMap_def, ← sub_mul, chiralProjPos_sub_chiralProjNeg]

/-- Along the diagonal `(a, a)`, `doubledRepMap γ π (a, a) = π a`. -/
@[simp, grind =] theorem doubledRepMap_diag (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) :
    doubledRepMap γ π (a, a) = π a := by
  rw [doubledRepMap_def]; exact twistingRepPosMap_add_twistingRepNegMap γ π a

/-- Negating `γ` swaps `twistingRepPosMap` into `twistingRepNegMap`. -/
@[simp] theorem twistingRepPosMap_neg_grading (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) :
    twistingRepPosMap (-γ) π a = twistingRepNegMap γ π a := by
  rw [twistingRepPosMap_def, twistingRepNegMap_def, chiralProjPos_neg]

/-- Negating `γ` swaps `twistingRepNegMap` into `twistingRepPosMap`. -/
@[simp] theorem twistingRepNegMap_neg_grading (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (a : A) :
    twistingRepNegMap (-γ) π a = twistingRepPosMap γ π a := by
  rw [twistingRepNegMap_def, twistingRepPosMap_def, chiralProjNeg_neg]

/-- At `γ = 1`, `twistingRepPosMap 1 π a = π a`. -/
@[simp] theorem twistingRepPosMap_one_grading (π : A → H →L[ℂ] H) (a : A) :
    twistingRepPosMap (1 : H →L[ℂ] H) π a = π a := by
  rw [twistingRepPosMap_def, chiralProjPos_one, one_mul]

/-- At `γ = 1`, `twistingRepNegMap 1 π a = 0`. -/
@[simp] theorem twistingRepNegMap_one_grading (π : A → H →L[ℂ] H) (a : A) :
    twistingRepNegMap (1 : H →L[ℂ] H) π a = 0 := by
  rw [twistingRepNegMap_def, chiralProjNeg_one, zero_mul]

/-- Negating `γ` composes `doubledRepMap` with `Prod.swap`. -/
@[simp] theorem doubledRepMap_neg_grading (γ : H →L[ℂ] H) (π : A → H →L[ℂ] H) (p : A × A) :
    doubledRepMap (-γ) π p = doubledRepMap γ π p.swap := by
  rw [doubledRepMap_def, doubledRepMap_def, twistingRepPosMap_neg_grading,
    twistingRepNegMap_neg_grading, add_comm]; rfl

/-- If `Commute γ (π a)`, then `twistingRepPosMap γ π a = π a * chiralProjPos γ`. -/
theorem twistingRepPosMap_eq_mul_chiralProjPos {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H} {a : A}
    (h : Commute γ (π a)) : twistingRepPosMap γ π a = π a * chiralProjPos γ := by
  rw [twistingRepPosMap_def]; exact (commute_chiralProjPos_left h).eq

/-- If `Commute γ (π a)`, then `twistingRepNegMap γ π a = π a * chiralProjNeg γ`. -/
theorem twistingRepNegMap_eq_mul_chiralProjNeg {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H} {a : A}
    (h : Commute γ (π a)) : twistingRepNegMap γ π a = π a * chiralProjNeg γ := by
  rw [twistingRepNegMap_def]; exact (commute_chiralProjNeg_left h).eq

/-- `twistingRepPosMap` preserves `0` whenever `π` preserves `0`. -/
@[simp] theorem twistingRepPosMap_zero {F : Type*} [Zero A] [FunLike F A (H →L[ℂ] H)]
    [ZeroHomClass F A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) : twistingRepPosMap γ π 0 = 0 := by
  rw [twistingRepPosMap_def, map_zero, mul_zero]

/-- `twistingRepNegMap` preserves `0` whenever `π` preserves `0`. -/
@[simp] theorem twistingRepNegMap_zero {F : Type*} [Zero A] [FunLike F A (H →L[ℂ] H)]
    [ZeroHomClass F A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) : twistingRepNegMap γ π 0 = 0 := by
  rw [twistingRepNegMap_def, map_zero, mul_zero]

/-- `doubledRepMap` preserves `0` whenever `π` preserves `0`. -/
@[simp] theorem doubledRepMap_zero {F : Type*} [Zero A] [FunLike F A (H →L[ℂ] H)]
    [ZeroHomClass F A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) : doubledRepMap γ π 0 = 0 := by
  rw [doubledRepMap_def, Prod.fst_zero, Prod.snd_zero, twistingRepPosMap_zero,
    twistingRepNegMap_zero, add_zero]

/-- `twistingRepPosMap` is additive whenever `π` is additive. -/
@[simp] theorem twistingRepPosMap_add {F : Type*} [Add A] [FunLike F A (H →L[ℂ] H)]
    [AddHomClass F A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) (a b : A) :
    twistingRepPosMap γ π (a + b) = twistingRepPosMap γ π a + twistingRepPosMap γ π b := by
  rw [twistingRepPosMap_def, twistingRepPosMap_def, twistingRepPosMap_def, map_add, mul_add]

/-- `twistingRepNegMap` is additive whenever `π` is additive. -/
@[simp] theorem twistingRepNegMap_add {F : Type*} [Add A] [FunLike F A (H →L[ℂ] H)]
    [AddHomClass F A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) (a b : A) :
    twistingRepNegMap γ π (a + b) = twistingRepNegMap γ π a + twistingRepNegMap γ π b := by
  rw [twistingRepNegMap_def, twistingRepNegMap_def, twistingRepNegMap_def, map_add, mul_add]

/-- `doubledRepMap` is additive whenever `π` is additive. -/
@[simp] theorem doubledRepMap_add {F : Type*} [Add A] [FunLike F A (H →L[ℂ] H)]
    [AddHomClass F A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) (p q : A × A) :
    doubledRepMap γ π (p + q) = doubledRepMap γ π p + doubledRepMap γ π q := by
  rw [doubledRepMap_def, doubledRepMap_def, doubledRepMap_def, Prod.fst_add, Prod.snd_add,
    twistingRepPosMap_add, twistingRepNegMap_add]; abel

/-- `twistingRepPosMap` is `𝕜`-homogeneous whenever `π` is `𝕜`-homogeneous (e.g. `𝕜 = ℝ` or `ℂ`). -/
@[simp] theorem twistingRepPosMap_smul {𝕜 F : Type*} [SMul 𝕜 A] [SMul 𝕜 (H →L[ℂ] H)] [SMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)] [FunLike F A (H →L[ℂ] H)]
    [MulActionHomClass F 𝕜 A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) (c : 𝕜) (a : A) :
    twistingRepPosMap γ π (c • a) = c • twistingRepPosMap γ π a := by
  rw [twistingRepPosMap_def, twistingRepPosMap_def, map_smul, ← smul_one_smul ℂ c (π a),
    mul_smul_comm, smul_one_smul]

/-- `twistingRepNegMap` is `𝕜`-homogeneous whenever `π` is `𝕜`-homogeneous (e.g. `𝕜 = ℝ` or `ℂ`). -/
@[simp] theorem twistingRepNegMap_smul {𝕜 F : Type*} [SMul 𝕜 A] [SMul 𝕜 (H →L[ℂ] H)] [SMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)] [FunLike F A (H →L[ℂ] H)]
    [MulActionHomClass F 𝕜 A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F) (c : 𝕜) (a : A) :
    twistingRepNegMap γ π (c • a) = c • twistingRepNegMap γ π a := by
  rw [twistingRepNegMap_def, twistingRepNegMap_def, map_smul, ← smul_one_smul ℂ c (π a),
    mul_smul_comm, smul_one_smul]

/-- `doubledRepMap` is `𝕜`-homogeneous whenever `π` is `𝕜`-homogeneous (e.g. `𝕜 = ℝ` or `ℂ`). -/
@[simp] theorem doubledRepMap_smul {𝕜 F : Type*} [Monoid 𝕜] [SMul 𝕜 A]
    [DistribMulAction 𝕜 (H →L[ℂ] H)] [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [FunLike F A (H →L[ℂ] H)] [MulActionHomClass F 𝕜 A (H →L[ℂ] H)] (γ : H →L[ℂ] H) (π : F)
    (c : 𝕜) (p : A × A) : doubledRepMap γ π (c • p) = c • doubledRepMap γ π p := by
  rw [doubledRepMap_def, doubledRepMap_def, Prod.smul_fst, Prod.smul_snd,
    twistingRepPosMap_smul, twistingRepNegMap_smul, smul_add]
end FlipAndChiralMaps

section TwistingOperatorCharacterizations
variable {A H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Orthogonality `π_+(a) * π_-(b) = 0` when `γ * γ = 1` and `Commute γ (π a)`. -/
theorem twistingRepPosMap_mul_twistingRepNegMap {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hcomm : ∀ a, Commute γ (π a)) (a b : A) :
    twistingRepPosMap γ π a * twistingRepNegMap γ π b = 0 := by
  rw [twistingRepPosMap_eq_mul_chiralProjPos (hcomm a), twistingRepNegMap_def, mul_assoc,
    ← mul_assoc (chiralProjPos γ), chiralProjPos_mul_chiralProjNeg_eq_zero_iff.mpr hγ2,
    zero_mul, mul_zero]

/-- Orthogonality `π_-(a) * π_+(b) = 0` when `γ * γ = 1` and `Commute γ (π a)`. -/
theorem twistingRepNegMap_mul_twistingRepPosMap {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hcomm : ∀ a, Commute γ (π a)) (a b : A) :
    twistingRepNegMap γ π a * twistingRepPosMap γ π b = 0 := by
  rw [twistingRepNegMap_eq_mul_chiralProjNeg (hcomm a), twistingRepPosMap_def, mul_assoc,
    ← mul_assoc (chiralProjNeg γ), chiralProjNeg_mul_chiralProjPos_eq_zero_iff.mpr hγ2,
    zero_mul, mul_zero]

/-- Multiplicativity of `twistingRepPosMap` when `γ * γ = 1` and `∀ a, Commute γ (π a)`. -/
theorem twistingRepPosMap_mul [Mul A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hcomm : ∀ a, Commute γ (π a))
    (hπmul : ∀ a b, π (a * b) = π a * π b) (a b : A) :
    twistingRepPosMap γ π (a * b) = twistingRepPosMap γ π a * twistingRepPosMap γ π b := by
  calc twistingRepPosMap γ π (a * b)
      = chiralProjPos γ * (π a * π b) := by rw [twistingRepPosMap_def, hπmul]
    _ = (chiralProjPos γ * chiralProjPos γ) * (π a * π b) := by
          rw [chiralProjPos_mul_self_iff.mpr hγ2]
    _ = chiralProjPos γ * (chiralProjPos γ * π a) * π b := by simp only [mul_assoc]
    _ = chiralProjPos γ * (π a * chiralProjPos γ) * π b := by
          rw [(commute_chiralProjPos_left (hcomm a)).eq]
    _ = twistingRepPosMap γ π a * twistingRepPosMap γ π b := by
          rw [twistingRepPosMap_def, twistingRepPosMap_def]; simp only [mul_assoc]

/-- Multiplicativity of `twistingRepNegMap` when `γ * γ = 1` and `∀ a, Commute γ (π a)`. -/
theorem twistingRepNegMap_mul [Mul A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hcomm : ∀ a, Commute γ (π a))
    (hπmul : ∀ a b, π (a * b) = π a * π b) (a b : A) :
    twistingRepNegMap γ π (a * b) = twistingRepNegMap γ π a * twistingRepNegMap γ π b := by
  simpa only [twistingRepPosMap_neg_grading] using
    twistingRepPosMap_mul (γ := -γ) (by rwa [neg_mul_neg]) (fun x ↦ (hcomm x).neg_left) hπmul a b

/-- Multiplicativity of `doubledRepMap` on `A × A` when `γ * γ = 1` and `∀ a, Commute γ (π a)`. -/
theorem doubledRepMap_mul [Mul A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hcomm : ∀ a, Commute γ (π a))
    (hπmul : ∀ a b, π (a * b) = π a * π b) (p q : A × A) :
    doubledRepMap γ π (p * q) = doubledRepMap γ π p * doubledRepMap γ π q := by
  rw [doubledRepMap_def, doubledRepMap_def, doubledRepMap_def, Prod.fst_mul, Prod.snd_mul,
    twistingRepPosMap_mul hγ2 hcomm hπmul, twistingRepNegMap_mul hγ2 hcomm hπmul, add_mul,
    mul_add, mul_add, twistingRepPosMap_mul_twistingRepNegMap hγ2 hcomm,
    twistingRepNegMap_mul_twistingRepPosMap hγ2 hcomm, add_zero, zero_add]

/-- For unital `A` with `π 1 = 1`, `twistingRepPosMap` and `twistingRepNegMap` are both
multiplicative if and only if `γ * γ = 1` and `γ` commutes with `π a` for all `a`. -/
theorem twistingRep_mul_iff [MulOneClass A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hπmul : ∀ a b, π (a * b) = π a * π b) (hπ1 : π 1 = 1) :
    ((∀ a b, twistingRepPosMap γ π (a * b) =
        twistingRepPosMap γ π a * twistingRepPosMap γ π b) ∧
      (∀ a b, twistingRepNegMap γ π (a * b) =
        twistingRepNegMap γ π a * twistingRepNegMap γ π b)) ↔
      γ * γ = 1 ∧ ∀ a, Commute γ (π a) := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun ⟨hγ2, hcomm⟩ ↦
    ⟨twistingRepPosMap_mul hγ2 hcomm hπmul, twistingRepNegMap_mul hγ2 hcomm hπmul⟩⟩
  have hp1 : twistingRepPosMap γ π 1 = chiralProjPos γ := by
    rw [twistingRepPosMap_def, hπ1, mul_one]
  have hn1 : twistingRepNegMap γ π 1 = chiralProjNeg γ := by
    rw [twistingRepNegMap_def, hπ1, mul_one]
  have hγ2 : γ * γ = 1 := by
    have h11 := hpos 1 1; rw [one_mul, hp1] at h11; exact chiralProjPos_mul_self_iff.mp h11.symm
  refine ⟨hγ2, fun a ↦ commute_chiralProjPos_left_iff.mp ?_⟩
  have hpa : chiralProjPos γ * π a = chiralProjPos γ * π a * chiralProjPos γ := by
    simpa only [mul_one, hp1, twistingRepPosMap_def] using hpos a 1
  have hna : chiralProjNeg γ * π a = chiralProjNeg γ * π a * chiralProjNeg γ := by
    simpa only [mul_one, hn1, twistingRepNegMap_def] using hneg a 1
  have hsum : π a = chiralProjPos γ * π a * chiralProjPos γ +
      chiralProjNeg γ * π a * chiralProjNeg γ := by
    rw [← hpa, ← hna, ← twistingRepPosMap_def, ← twistingRepNegMap_def,
      twistingRepPosMap_add_twistingRepNegMap]
  have hrhs : π a * chiralProjPos γ = chiralProjPos γ * π a * chiralProjPos γ := by
    conv_lhs => rw [hsum]
    rw [add_mul, mul_assoc (chiralProjPos γ * π a), chiralProjPos_mul_self_iff.mpr hγ2,
      mul_assoc (chiralProjNeg γ * π a), chiralProjNeg_mul_chiralProjPos_eq_zero_iff.mpr hγ2,
      mul_zero, add_zero]
  exact hpa.trans hrhs.symm

/-- **Multiplicativity characterization for twisting operators**: for unital `A` with `π 1 = 1`,
`π_+` and `π_-` are mutually commuting multiplicative maps if and only if `γ * γ = 1` and `γ`
commutes with `π a` for all `a`. -/
theorem twistingRep_multiplicative_iff [MulOneClass A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hπmul : ∀ a b, π (a * b) = π a * π b) (hπ1 : π 1 = 1) :
    ((∀ a b, twistingRepPosMap γ π (a * b) =
        twistingRepPosMap γ π a * twistingRepPosMap γ π b) ∧
      (∀ a b, twistingRepNegMap γ π (a * b) =
        twistingRepNegMap γ π a * twistingRepNegMap γ π b) ∧
      (∀ a b, Commute (twistingRepPosMap γ π a) (twistingRepNegMap γ π b))) ↔
      γ * γ = 1 ∧ ∀ a, Commute γ (π a) := by
  refine ⟨fun ⟨hpos, hneg, _⟩ ↦ (twistingRep_mul_iff hπmul hπ1).mp ⟨hpos, hneg⟩,
    fun ⟨hγ2, hcomm⟩ ↦ ⟨twistingRepPosMap_mul hγ2 hcomm hπmul,
      twistingRepNegMap_mul hγ2 hcomm hπmul, fun a b ↦ ?_⟩⟩
  rw [commute_iff_eq, twistingRepPosMap_mul_twistingRepNegMap hγ2 hcomm,
    twistingRepNegMap_mul_twistingRepPosMap hγ2 hcomm]

/-- For `A` with `0` and `1` satisfying `π 0 = 0` and `π 1 = 1`, `doubledRepMap γ π` is
multiplicative on `A × A` if and only if `γ * γ = 1` and `γ` commutes with `π a` for all `a`. -/
theorem doubledRepMap_mul_iff [MulZeroOneClass A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hπmul : ∀ a b, π (a * b) = π a * π b) (hπ0 : π 0 = 0) (hπ1 : π 1 = 1) :
    (∀ p q : A × A, doubledRepMap γ π (p * q) = doubledRepMap γ π p * doubledRepMap γ π q) ↔
      γ * γ = 1 ∧ ∀ a, Commute γ (π a) := by
  refine ⟨fun hmul ↦ (twistingRep_mul_iff hπmul hπ1).mp ?_,
    fun ⟨hγ2, hcomm⟩ ↦ doubledRepMap_mul hγ2 hcomm hπmul⟩
  have hpos0 (a : A) : doubledRepMap γ π (a, 0) = twistingRepPosMap γ π a := by
    rw [doubledRepMap_def, twistingRepNegMap_def, hπ0, mul_zero, add_zero]
  have hneg0 (a : A) : doubledRepMap γ π (0, a) = twistingRepNegMap γ π a := by
    rw [doubledRepMap_def, twistingRepPosMap_def, hπ0, mul_zero, zero_add]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have h := hmul (a, 0) (b, 0); rwa [Prod.mk_mul_mk, zero_mul, hpos0, hpos0, hpos0] at h
  · have h := hmul (0, a) (0, b); rwa [Prod.mk_mul_mk, zero_mul, hneg0, hneg0, hneg0] at h

/-- **Non-vanishing `+1`-eigenspace characterization**: when `γ * γ = 1` and `π 1 = 1`,
`twistingRepPosMap γ π` is non-zero if and only if `γ` admits a nonzero `+1`-eigenvector. -/
theorem twistingRepPosMap_ne_zero_iff [One A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hπ1 : π 1 = 1) :
    (∃ a, twistingRepPosMap γ π a ≠ 0) ↔ ∃ v : H, v ≠ 0 ∧ γ v = v := by
  rw [← chiralProjPos_ne_zero_iff hγ2]
  exact ⟨fun ⟨a, ha⟩ h0 ↦ ha (by rw [twistingRepPosMap_def, h0, zero_mul]),
    fun hne ↦ ⟨1, by rwa [twistingRepPosMap_def, hπ1, mul_one]⟩⟩

/-- **Non-vanishing `-1`-eigenspace characterization**: when `γ * γ = 1` and `π 1 = 1`,
`twistingRepNegMap γ π` is non-zero if and only if `γ` admits a nonzero `-1`-eigenvector. -/
theorem twistingRepNegMap_ne_zero_iff [One A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγ2 : γ * γ = 1) (hπ1 : π 1 = 1) :
    (∃ a, twistingRepNegMap γ π a ≠ 0) ↔ ∃ v : H, v ≠ 0 ∧ γ v = -v := by
  rw [← chiralProjNeg_ne_zero_iff hγ2]
  exact ⟨fun ⟨a, ha⟩ h0 ↦ ha (by rw [twistingRepNegMap_def, h0, zero_mul]),
    fun hne ↦ ⟨1, by rwa [twistingRepNegMap_def, hπ1, mul_one]⟩⟩

end TwistingOperatorCharacterizations

section StarAndBundledHom
variable {𝕜 A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `γ` is self-adjoint, `Commute γ (π (star a))`, and `π` preserves `star`, then
`star (twistingRepPosMap γ π a) = twistingRepPosMap γ π (star a)`. -/
theorem star_twistingRepPosMap [Star A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a))
    (hπstar : ∀ a, π (star a) = star (π a)) (a : A) :
    star (twistingRepPosMap γ π a) = twistingRepPosMap γ π (star a) := by
  rw [twistingRepPosMap_def, star_mul, ← hπstar, star_chiralProjPos, hγsa.star_eq,
    ← twistingRepPosMap_eq_mul_chiralProjPos (hcomm (star a))]

/-- If `γ` is self-adjoint, `Commute γ (π (star a))`, and `π` preserves `star`, then
`star (twistingRepNegMap γ π a) = twistingRepNegMap γ π (star a)`. -/
theorem star_twistingRepNegMap [Star A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a))
    (hπstar : ∀ a, π (star a) = star (π a)) (a : A) :
    star (twistingRepNegMap γ π a) = twistingRepNegMap γ π (star a) := by
  rw [twistingRepNegMap_def, star_mul, ← hπstar, star_chiralProjNeg, hγsa.star_eq,
    ← twistingRepNegMap_eq_mul_chiralProjNeg (hcomm (star a))]

/-- If `γ` is self-adjoint, `∀ a, Commute γ (π a)`, and `π` preserves `star`, then
`doubledRepMap γ π` preserves `star` on `A × A`. -/
theorem star_doubledRepMap [Star A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a))
    (hπstar : ∀ a, π (star a) = star (π a)) (p : A × A) :
    star (doubledRepMap γ π p) = doubledRepMap γ π (star p) := by
  rw [doubledRepMap_def, doubledRepMap_def, star_add,
    star_twistingRepPosMap hγsa hcomm hπstar, star_twistingRepNegMap hγsa hcomm hπstar]; rfl

/-- **`⋆`-preservation characterization**: for unital `A` with `π 1 = 1`, `∀ a, Commute γ (π a)`,
and `⋆`-preserving `π`, the chiral components `π_+` and `π_-` commute with `star` if and only if
`γ` is self-adjoint. -/
theorem twistingRep_map_star_iff [One A] [Star A] {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H}
    (hcomm : ∀ a, Commute γ (π a)) (hπstar : ∀ a, π (star a) = star (π a)) (hπ1 : π 1 = 1) :
    ((∀ a, star (twistingRepPosMap γ π a) = twistingRepPosMap γ π (star a)) ∧
      (∀ a, star (twistingRepNegMap γ π a) = twistingRepNegMap γ π (star a))) ↔
      IsSelfAdjoint γ := by
  refine ⟨fun ⟨hpos, _⟩ ↦ ?_, fun hγsa ↦
    ⟨star_twistingRepPosMap hγsa hcomm hπstar, star_twistingRepNegMap hγsa hcomm hπstar⟩⟩
  have h1 := hpos 1
  simp only [twistingRepPosMap_def, hπstar, hπ1, star_one, mul_one] at h1
  exact isSelfAdjoint_chiralProjPos_iff.mp h1

variable [CommSemiring 𝕜] [SMul 𝕜 ℂ] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [Module 𝕜 (H →L[ℂ] H)] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]

/-- Bundled positive chiral `⋆`-homomorphism `π_+ : A →⋆ₙₐ[𝕜] H →L[ℂ] H`. -/
def twistingRepPosStarAlgHom (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) :
    A →⋆ₙₐ[𝕜] H →L[ℂ] H where
  toFun := twistingRepPosMap γ π; map_smul' := twistingRepPosMap_smul γ π
  map_zero' := twistingRepPosMap_zero γ π; map_add' := twistingRepPosMap_add γ π
  map_mul' := twistingRepPosMap_mul hγ2 hcomm (map_mul π)
  map_star' a := (star_twistingRepPosMap hγsa hcomm (map_star π) a).symm

/-- Definitional coercion formula for `twistingRepPosStarAlgHom`. -/
theorem twistingRepPosStarAlgHom_def (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) :
    (twistingRepPosStarAlgHom γ π hγ2 hγsa hcomm : A → H →L[ℂ] H) = twistingRepPosMap γ π := by rfl

/-- Evaluation of `twistingRepPosStarAlgHom` at `a : A` is `twistingRepPosMap γ π a`. -/
@[simp, grind =] theorem twistingRepPosStarAlgHom_apply (γ : H →L[ℂ] H)
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ)
    (hcomm : ∀ a, Commute γ (π a)) (a : A) :
    twistingRepPosStarAlgHom γ π hγ2 hγsa hcomm a = twistingRepPosMap γ π a := by rfl

/-- Bundled negative chiral `⋆`-homomorphism `π_- : A →⋆ₙₐ[𝕜] H →L[ℂ] H`. -/
def twistingRepNegStarAlgHom (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) :
    A →⋆ₙₐ[𝕜] H →L[ℂ] H where
  toFun := twistingRepNegMap γ π; map_smul' := twistingRepNegMap_smul γ π
  map_zero' := twistingRepNegMap_zero γ π; map_add' := twistingRepNegMap_add γ π
  map_mul' := twistingRepNegMap_mul hγ2 hcomm (map_mul π)
  map_star' a := (star_twistingRepNegMap hγsa hcomm (map_star π) a).symm

/-- Definitional coercion formula for `twistingRepNegStarAlgHom`. -/
theorem twistingRepNegStarAlgHom_def (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) :
    (twistingRepNegStarAlgHom γ π hγ2 hγsa hcomm : A → H →L[ℂ] H) = twistingRepNegMap γ π := by rfl

/-- Evaluation of `twistingRepNegStarAlgHom` at `a : A` is `twistingRepNegMap γ π a`. -/
@[simp, grind =] theorem twistingRepNegStarAlgHom_apply (γ : H →L[ℂ] H)
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ)
    (hcomm : ∀ a, Commute γ (π a)) (a : A) :
    twistingRepNegStarAlgHom γ π hγ2 hγsa hcomm a = twistingRepNegMap γ π a := by rfl

/-- **Bundled doubled `⋆`-homomorphism** `(A × A) →⋆ₙₐ[𝕜] H →L[ℂ] H` induced by a self-adjoint
involution `γ` commuting with `π : A →⋆ₙₐ[𝕜] H →L[ℂ] H` (supporting both `𝕜 = ℝ` and `𝕜 = ℂ`). -/
def doubledStarAlgHom (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) :
    (A × A) →⋆ₙₐ[𝕜] H →L[ℂ] H where
  toFun := doubledRepMap γ π; map_smul' := doubledRepMap_smul γ π
  map_zero' := doubledRepMap_zero γ π; map_add' := doubledRepMap_add γ π
  map_mul' := doubledRepMap_mul hγ2 hcomm (map_mul π)
  map_star' p := (star_doubledRepMap hγsa hcomm (map_star π) p).symm

/-- Definitional coercion formula for `doubledStarAlgHom`. -/
theorem doubledStarAlgHom_def (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) :
    (doubledStarAlgHom γ π hγ2 hγsa hcomm : A × A → H →L[ℂ] H) = doubledRepMap γ π := by rfl

/-- Evaluation of `doubledStarAlgHom` at `p : A × A` is `doubledRepMap γ π p`. -/
@[simp, grind =] theorem doubledStarAlgHom_apply (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) (p : A × A) :
    doubledStarAlgHom γ π hγ2 hγsa hcomm p = doubledRepMap γ π p := by rfl

/-- Along the diagonal `(a, a)`, `doubledStarAlgHom γ π hγ2 hγsa hcomm (a, a) = π a`. -/
theorem doubledStarAlgHom_diag (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a)) (a : A) :
    doubledStarAlgHom γ π hγ2 hγsa hcomm (a, a) = π a := by
  rw [doubledStarAlgHom_apply, doubledRepMap_diag]

/-- Negating `γ` precomposes `doubledStarAlgHom` with `flipStarAlgEquiv 𝕜 A`. -/
theorem doubledStarAlgHom_neg_grading (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (π a))
    (hγ2' : (-γ) * (-γ) = 1) (hγsa' : IsSelfAdjoint (-γ)) (hcomm' : ∀ a, Commute (-γ) (π a)) :
    doubledStarAlgHom (-γ) π hγ2' hγsa' hcomm' =
      (doubledStarAlgHom γ π hγ2 hγsa hcomm).comp
        (flipStarAlgEquiv 𝕜 A).toNonUnitalStarAlgHom := by
  ext p : 1; simp
end StarAndBundledHom

section AnticommutingAndDiracTwistedCommutators
variable {A H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Bounded anticommuting operator identity on the positive chiral component:
`M * π_+(a) = π_-(a) * M + P_-(γ) * (M * π(a) - π(a) * M)`. -/
theorem mul_twistingRepPosMap_of_anticommute {γ M : H →L[ℂ] H} (π : A → H →L[ℂ] H)
    (hγM : γ * M = -(M * γ)) (a : A) :
    M * twistingRepPosMap γ π a =
      twistingRepNegMap γ π a * M + chiralProjNeg γ * (M * π a - π a * M) := by
  rw [twistingRepPosMap_def, twistingRepNegMap_def, ← mul_assoc,
    mul_chiralProjPos_of_anticommute hγM, mul_sub, mul_assoc, mul_assoc]; abel

/-- Bounded anticommuting operator identity on the negative chiral component:
`M * π_-(a) = π_+(a) * M + P_+(γ) * (M * π(a) - π(a) * M)`. -/
theorem mul_twistingRepNegMap_of_anticommute {γ M : H →L[ℂ] H} (π : A → H →L[ℂ] H)
    (hγM : γ * M = -(M * γ)) (a : A) :
    M * twistingRepNegMap γ π a =
      twistingRepPosMap γ π a * M + chiralProjPos γ * (M * π a - π a * M) := by
  rw [twistingRepNegMap_def, twistingRepPosMap_def, ← mul_assoc,
    mul_chiralProjNeg_of_anticommute hγM, mul_sub, mul_assoc, mul_assoc]; abel

/-- **Bounded flip-twisted commutator identity**: if `γ * M = -(M * γ)`, then
`M * doubledRepMap γ π p - doubledRepMap γ π p.swap * M` decomposes into the chiral-weighted
untwisted commutators of `M` with `π p.1` and `π p.2`. -/
theorem twistedCommutator_doubledRepMap_of_anticommute {γ M : H →L[ℂ] H} (π : A → H →L[ℂ] H)
    (hγM : γ * M = -(M * γ)) (p : A × A) :
    M * doubledRepMap γ π p - doubledRepMap γ π p.swap * M =
      chiralProjNeg γ * (M * π p.1 - π p.1 * M) + chiralProjPos γ * (M * π p.2 - π p.2 * M) := by
  rw [doubledRepMap_def, doubledRepMap_def, Prod.fst_swap, Prod.snd_swap, mul_add, add_mul,
    mul_twistingRepPosMap_of_anticommute π hγM p.1,
    mul_twistingRepNegMap_of_anticommute π hγM p.2]; abel

/-- **Transparency of bounded anticommuting operators**: if `γ * M = -(M * γ)` and `M` commutes
with both `π p.1` and `π p.2`, then the flip-twisted commutator vanishes identically. -/
theorem twistedCommutator_doubledRepMap_eq_zero_of_commute {γ M : H →L[ℂ] H}
    (π : A → H →L[ℂ] H) (hγM : γ * M = -(M * γ)) {p : A × A}
    (hM1 : Commute M (π p.1)) (hM2 : Commute M (π p.2)) :
    M * doubledRepMap γ π p - doubledRepMap γ π p.swap * M = 0 := by
  rw [twistedCommutator_doubledRepMap_of_anticommute π hγM p, sub_eq_zero.mpr hM1.eq,
    sub_eq_zero.mpr hM2.eq, mul_zero, mul_zero, add_zero]

/-- If `γ` preserves `D.domain`, then `chiralProjPos γ` preserves `D.domain`. -/
theorem chiralProjPos_mem_domain {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain) (x : D.domain) :
    chiralProjPos γ x ∈ D.domain := by
  rw [chiralProjPos_apply]; exact D.domain.smul_mem (2⁻¹ : ℂ) (D.domain.add_mem x.2 (hγdom x))

/-- If `γ` preserves `D.domain`, then `chiralProjNeg γ` preserves `D.domain`. -/
theorem chiralProjNeg_mem_domain {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain) (x : D.domain) :
    chiralProjNeg γ x ∈ D.domain := by
  rw [chiralProjNeg_apply]; exact D.domain.smul_mem (2⁻¹ : ℂ) (D.domain.sub_mem x.2 (hγdom x))

/-- Unbounded odd Dirac intertwining: `D (P_+(γ) x) = P_-(γ) (D x)` on `D.domain`. -/
theorem dirac_chiralProjPos {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) (x : D.domain) :
    D ⟨chiralProjPos γ x, chiralProjPos_mem_domain hγdom x⟩ = chiralProjNeg γ (D x) := by
  rw [show (⟨chiralProjPos γ x, chiralProjPos_mem_domain hγdom x⟩ : D.domain) =
      (2⁻¹ : ℂ) • (x + ⟨γ x, hγdom x⟩) from Subtype.ext (by simp),
    D.map_smul, D.map_add, hDγ x, ← sub_eq_add_neg, chiralProjNeg_apply]

/-- Unbounded odd Dirac intertwining: `D (P_-(γ) x) = P_+(γ) (D x)` on `D.domain`. -/
theorem dirac_chiralProjNeg {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) (x : D.domain) :
    D ⟨chiralProjNeg γ x, chiralProjNeg_mem_domain hγdom x⟩ = chiralProjPos γ (D x) := by
  rw [show (⟨chiralProjNeg γ x, chiralProjNeg_mem_domain hγdom x⟩ : D.domain) =
      (2⁻¹ : ℂ) • (x - ⟨γ x, hγdom x⟩) from Subtype.ext (by simp),
    D.map_smul, D.map_sub, hDγ x, sub_neg_eq_add, chiralProjPos_apply]

/-- For an odd unbounded operator `D`, `(chiralProjPos γ, chiralProjNeg γ)` is twisted
`D`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_chiralProjPos {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) :
    D.IsTwistedOperatorLipschitz (chiralProjPos γ) (chiralProjNeg γ) :=
  LinearPMap.IsTwistedOperatorLipschitz.of_intertwines (chiralProjPos_mem_domain hγdom)
    (dirac_chiralProjPos hγdom hDγ)

/-- For an odd unbounded operator `D`, `(chiralProjNeg γ, chiralProjPos γ)` is twisted
`D`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_chiralProjNeg {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) :
    D.IsTwistedOperatorLipschitz (chiralProjNeg γ) (chiralProjPos γ) :=
  LinearPMap.IsTwistedOperatorLipschitz.of_intertwines (chiralProjNeg_mem_domain hγdom)
    (dirac_chiralProjNeg hγdom hDγ)

/-- **Unbounded Dirac twisted-Lipschitzness of chiral combinations**: if `γ` preserves `D.domain`
with `D (γ x) = -γ (D x)` and `T, T'` are untwisted `D`-Lipschitz, then
`(P_+(γ) T + P_-(γ) T', P_+(γ) T' + P_-(γ) T)` is twisted `D`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_chiralProj_add {D : H →ₗ.[ℂ] H} {γ T T' : H →L[ℂ] H}
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x))
    (hT : D.IsOperatorLipschitz T) (hT' : D.IsOperatorLipschitz T') :
    D.IsTwistedOperatorLipschitz (chiralProjPos γ * T + chiralProjNeg γ * T')
      (chiralProjPos γ * T' + chiralProjNeg γ * T) := by
  have h1 := (isTwistedOperatorLipschitz_chiralProjPos hγdom hDγ).mul
    (LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr hT)
  have h2 := (isTwistedOperatorLipschitz_chiralProjNeg hγdom hDγ).mul
    (LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr hT')
  simpa only [add_comm (chiralProjNeg γ * T) (chiralProjPos γ * T')] using h1.add h2

/-- **Unbounded Dirac twisted-commutator formula for chiral combinations**:
`[D, P_+(γ) T + P_-(γ) T']_{P_+(γ) T' + P_-(γ) T} = P_-(γ) [D, T] + P_+(γ) [D, T']`. -/
theorem twistedCommutatorCLM_chiralProj_add [CompleteSpace H] {D : H →ₗ.[ℂ] H}
    {γ T T' : H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x))
    (hT : D.IsOperatorLipschitz T) (hT' : D.IsOperatorLipschitz T')
    (h : D.IsTwistedOperatorLipschitz (chiralProjPos γ * T + chiralProjNeg γ * T')
      (chiralProjPos γ * T' + chiralProjNeg γ * T)) :
    D.twistedCommutatorCLM hd h =
      chiralProjNeg γ * D.commutatorCLM hd hT + chiralProjPos γ * D.commutatorCLM hd hT' := by
  have hp := isTwistedOperatorLipschitz_chiralProjPos hγdom hDγ
  have hn := isTwistedOperatorLipschitz_chiralProjNeg hγdom hDγ
  have hTt := LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr hT
  have hT't := LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr hT'
  have hp0 : D.twistedCommutatorCLM hd hp = 0 :=
    D.twistedCommutatorCLM_eq_zero_of_intertwines hd hp (dirac_chiralProjPos hγdom hDγ)
  have hn0 : D.twistedCommutatorCLM hd hn = 0 :=
    D.twistedCommutatorCLM_eq_zero_of_intertwines hd hn (dirac_chiralProjNeg hγdom hDγ)
  rw [LinearPMap.twistedCommutatorCLM_congr hd h ((hp.mul hTt).add (hn.mul hT't)) rfl
      (add_comm _ _),
    D.twistedCommutatorCLM_add hd (hp.mul hTt) (hn.mul hT't),
    D.twistedCommutatorCLM_mul hd hp hTt, D.twistedCommutatorCLM_mul hd hn hT't,
    hp0, hn0, zero_mul, zero_mul, zero_add, zero_add,
    D.twistedCommutatorCLM_self hd hTt, D.twistedCommutatorCLM_self hd hT't]

/-- If `D` anticommutes with `γ` on `D.domain` and `π p.1, π p.2` are `D`-Lipschitz, then
`(doubledRepMap γ π p, doubledRepMap γ π p.swap)` is twisted `D`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_doubledRepMap {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    {π : A → H →L[ℂ] H} (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) {p : A × A}
    (h1 : D.IsOperatorLipschitz (π p.1)) (h2 : D.IsOperatorLipschitz (π p.2)) :
    D.IsTwistedOperatorLipschitz (doubledRepMap γ π p) (doubledRepMap γ π p.swap) := by
  exact isTwistedOperatorLipschitz_chiralProj_add hγdom hDγ h1 h2

/-- Explicit formula for the extended flip-twisted commutator of `D` with `doubledRepMap γ π p`:
`[D, ρ(p)]_{ρ(p.swap)} = P_-(γ) [D, π p.1] + P_+(γ) [D, π p.2]`. -/
theorem twistedCommutatorCLM_doubledRepMap [CompleteSpace H] {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H}
    {π : A → H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) {p : A × A}
    (h1 : D.IsOperatorLipschitz (π p.1)) (h2 : D.IsOperatorLipschitz (π p.2))
    (h : D.IsTwistedOperatorLipschitz (doubledRepMap γ π p) (doubledRepMap γ π p.swap)) :
    D.twistedCommutatorCLM hd h =
      chiralProjNeg γ * D.commutatorCLM hd h1 + chiralProjPos γ * D.commutatorCLM hd h2 := by
  exact twistedCommutatorCLM_chiralProj_add hd hγdom hDγ h1 h2 h

/-- Unbounded transparency: if `D` anticommutes with `γ` and intertwines `π p.1` and `π p.2` with
itself, then the extended flip-twisted commutator with `doubledRepMap γ π p` vanishes. -/
theorem twistedCommutatorCLM_doubledRepMap_eq_zero_of_intertwines [CompleteSpace H]
    {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H} {π : A → H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x)) {p : A × A}
    (hi1 : D.Intertwines D (π p.1)) (hi2 : D.Intertwines D (π p.2))
    (h : D.IsTwistedOperatorLipschitz (doubledRepMap γ π p) (doubledRepMap γ π p.swap)) :
    D.twistedCommutatorCLM hd h = 0 := by
  have h1 : D.IsOperatorLipschitz (π p.1) := LinearPMap.isOperatorLipschitz_iff.mpr
    ⟨hi1.mem_domain, 0, le_rfl, fun x ↦ by rw [← hi1.apply_eq x, sub_self, norm_zero, zero_mul]⟩
  have h2 : D.IsOperatorLipschitz (π p.2) := LinearPMap.isOperatorLipschitz_iff.mpr
    ⟨hi2.mem_domain, 0, le_rfl, fun x ↦ by rw [← hi2.apply_eq x, sub_self, norm_zero, zero_mul]⟩
  rw [twistedCommutatorCLM_doubledRepMap hd hγdom hDγ h1 h2 h,
    D.commutatorCLM_eq_zero_of_intertwines hd h1 hi1,
    D.commutatorCLM_eq_zero_of_intertwines hd h2 hi2, mul_zero, mul_zero, add_zero]
end AnticommutingAndDiracTwistedCommutators

section SharpnessWitnesses
open TauCeti

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

/-- **Sharpness of self-adjointness**: on `EuclideanSpace ℂ (Fin 2)`, there exists a bounded
involution `γ` (`γ * γ = 1`) commuting with a unital `⋆`-representation `π` of `ℂ` such that `γ`
is not self-adjoint and neither `twistingRepPosMap γ π` nor `twistingRepNegMap γ π` preserves
`star`. -/
theorem exists_sq_eq_one_not_map_star_fin_two :
    ∃ (γ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (π : ℂ →⋆ₙₐ[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      γ * γ = 1 ∧ π 1 = 1 ∧ (∀ a, Commute γ (π a)) ∧ ¬ IsSelfAdjoint γ ∧
        ¬ (∀ a, star (twistingRepPosMap γ π a) = twistingRepPosMap γ π (star a)) ∧
        ¬ (∀ a, star (twistingRepNegMap γ π a) = twistingRepNegMap γ π (star a)) := by
  let toCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] E2 →L[ℂ] E2 := Matrix.toEuclideanCLM
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 2; 0, -1]
  let γ : E2 →L[ℂ] E2 := toCLM M
  let π : ℂ →⋆ₙₐ[ℂ] E2 →L[ℂ] E2 := (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2)).toNonUnitalStarAlgHom
  have hM2 : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hγ2 : γ * γ = 1 := by rw [← map_mul, hM2, map_one]
  have hπ1 : π 1 = 1 := map_one (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2))
  have hcomm (a : ℂ) : Commute γ (π a) := (Algebra.commutes a γ).symm
  have hnot_sa : ¬ IsSelfAdjoint γ := by
    intro hsa
    have hMsa : IsSelfAdjoint M := by simpa [γ] using hsa.map toCLM.symm
    have h10 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N 1 0) hMsa.star_eq
    simp [M, Matrix.star_apply] at h10
  refine ⟨γ, π, hγ2, hπ1, hcomm, hnot_sa, fun hpos ↦ hnot_sa ?_, fun hneg ↦ hnot_sa ?_⟩
  · have h1 := hpos 1
    simp only [twistingRepPosMap_def, star_one, hπ1, mul_one] at h1
    exact isSelfAdjoint_chiralProjPos_iff.mp h1
  · have h1 := hneg 1
    simp only [twistingRepNegMap_def, star_one, hπ1, mul_one] at h1
    exact isSelfAdjoint_chiralProjNeg_iff.mp h1

/-- **Sharpness of eigenspace non-emptiness**: on `EuclideanSpace ℂ (Fin 2)`, choosing `γ = 1`
gives a self-adjoint involution commuting with a faithful unital `⋆`-representation `π` of `ℂ`
whose positive chiral component is non-zero whereas `twistingRepNegMap γ π` vanishes identically. -/
theorem exists_sq_eq_one_twistingRepNegMap_eq_zero_fin_two :
    ∃ (γ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (π : ℂ →⋆ₙₐ[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      γ * γ = 1 ∧ IsSelfAdjoint γ ∧ π 1 = 1 ∧ (∀ a, Commute γ (π a)) ∧
        (∃ a, twistingRepPosMap γ π a ≠ 0) ∧ ∀ a, twistingRepNegMap γ π a = 0 := by
  let π : ℂ →⋆ₙₐ[ℂ] E2 →L[ℂ] E2 := (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2)).toNonUnitalStarAlgHom
  have hπ1 : π 1 = 1 := map_one (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2))
  refine ⟨1, π, mul_one 1, IsSelfAdjoint.one _, hπ1, fun a ↦ Commute.one_left _, ⟨1, ?_⟩,
    twistingRepNegMap_one_grading π⟩
  rw [twistingRepPosMap_one_grading, hπ1]
  intro h0
  have heval := congrArg (fun L : E2 →L[ℂ] E2 ↦ L (EuclideanSpace.single 0 1) 0) h0
  simp at heval

/-- **Non-degenerate witness over both `ℝ` and `ℂ`**: on `EuclideanSpace ℂ (Fin 2)`, the Pauli
grading `σ_z` and odd operator `σ_x` form a non-degenerate twisting operator with non-zero positive
and negative chiral representations and injective doubled `⋆`-representations of `ℂ × ℂ` and
`ℝ × ℝ`. -/
theorem exists_nontrivial_twistingOperator_fin_two :
    ∃ (γ M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (πℂ : ℂ →⋆ₙₐ[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (πℝ : ℝ →⋆ₙₐ[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∃ (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ)
        (hcℂ : ∀ a, Commute γ (πℂ a)) (hcℝ : ∀ r, Commute γ (πℝ r)),
        γ * M = -(M * γ) ∧ (∃ a, twistingRepPosMap γ πℂ a ≠ 0) ∧
          (∃ a, twistingRepNegMap γ πℂ a ≠ 0) ∧
          Function.Injective (doubledStarAlgHom γ πℂ hγ2 hγsa hcℂ) ∧
          Function.Injective (doubledStarAlgHom γ πℝ hγ2 hγsa hcℝ) := by
  let toCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] E2 →L[ℂ] E2 := Matrix.toEuclideanCLM
  let σX : E2 →L[ℂ] E2 := toCLM (pauli ![1, 0, 0])
  let σZ : E2 →L[ℂ] E2 := toCLM (pauli ![0, 0, 1])
  let πℂ : ℂ →⋆ₙₐ[ℂ] E2 →L[ℂ] E2 := (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2)).toNonUnitalStarAlgHom
  let πℝ : ℝ →⋆ₙₐ[ℝ] E2 →L[ℂ] E2 := (StarAlgHom.ofId ℝ (E2 →L[ℂ] E2)).toNonUnitalStarAlgHom
  have hπℂ1 : πℂ 1 = 1 := map_one (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2))
  have hZsa : IsSelfAdjoint σZ := IsSelfAdjoint.map toCLM (isHermitian_pauli ![0, 0, 1])
  have hZ2 : σZ * σZ = 1 := by
    rw [← map_mul, pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  have hcℂ (a : ℂ) : Commute σZ (πℂ a) := (Algebra.commutes a σZ).symm
  have hcℝ (r : ℝ) : Commute σZ (πℝ r) := (Algebra.commutes r σZ).symm
  have hZX : σZ * σX = -(σX * σZ) := by
    rw [← map_mul toCLM, ← map_mul toCLM, ← map_neg toCLM]; congr 1
    rw [pauli_mul_pauli, pauli_mul_pauli, ← cross_anticomm, map_neg]
    simp [dotProduct, Fin.sum_univ_three]
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let e0 : E2 := b 0
  let e1 : E2 := b 1
  have he0_ne : e0 ≠ 0 := b.ne_zero 0
  have he1_ne : e1 ≠ 0 := b.ne_zero 1
  have hσZ_e0 : σZ e0 = e0 := by
    change (Matrix.toLin b b (pauli ![0, 0, 1])) (b 0) = b 0
    rw [Matrix.toLin_self]; simp [Fin.sum_univ_two, pauli_apply]
  have hσZ_e1 : σZ e1 = -e1 := by
    change (Matrix.toLin b b (pauli ![0, 0, 1])) (b 1) = -b 1
    rw [Matrix.toLin_self]; simp [Fin.sum_univ_two, pauli_apply]
  have hinjℂ : Function.Injective (doubledStarAlgHom σZ πℂ hZ2 hZsa hcℂ) := by
    intro p q hpq
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ b.repr (L e0) 0) hpq
    have h1 := congrArg (fun L : E2 →L[ℂ] E2 ↦ b.repr (L e1) 1) hpq
    have hp0 (z w : ℂ) : doubledRepMap σZ πℂ (z, w) e0 = z • e0 := by
      rw [doubledRepMap_apply]
      change (2⁻¹ : ℂ) • (z • e0 + σZ (z • e0)) + (2⁻¹ : ℂ) • (w • e0 - σZ (w • e0)) = z • e0
      rw [map_smul, map_smul, hσZ_e0, sub_self, smul_zero, add_zero, ← two_smul ℂ (z • e0),
        inv_smul_smul₀ two_ne_zero]
    have hp1 (z w : ℂ) : doubledRepMap σZ πℂ (z, w) e1 = w • e1 := by
      rw [doubledRepMap_apply]
      change (2⁻¹ : ℂ) • (z • e1 + σZ (z • e1)) + (2⁻¹ : ℂ) • (w • e1 - σZ (w • e1)) = w • e1
      rw [map_smul, map_smul, hσZ_e1, smul_neg, smul_neg, add_neg_cancel, smul_zero, zero_add,
        sub_neg_eq_add, ← two_smul ℂ (w • e1), inv_smul_smul₀ two_ne_zero]
    simp only [doubledStarAlgHom_apply] at h0 h1
    rw [hp0 p.1 p.2, hp0 q.1 q.2] at h0
    rw [hp1 p.1 p.2, hp1 q.1 q.2] at h1
    ext
    · simpa [e0] using h0
    · simpa [e1] using h1
  have hinjℝ : Function.Injective (doubledStarAlgHom σZ πℝ hZ2 hZsa hcℝ) := by
    intro p q hpq
    have hcast : doubledStarAlgHom σZ πℂ hZ2 hZsa hcℂ ((p.1 : ℂ), (p.2 : ℂ)) =
        doubledStarAlgHom σZ πℂ hZ2 hZsa hcℂ ((q.1 : ℂ), (q.2 : ℂ)) := by
      have heq (r s : ℝ) : doubledRepMap σZ πℂ ((r : ℂ), (s : ℂ)) =
          doubledRepMap σZ πℝ (r, s) := by
        ext v i; simp [πℂ, πℝ, Algebra.algebraMap_eq_smul_one, real_smul]
      simpa only [doubledStarAlgHom_apply, heq] using hpq
    have hinj := hinjℂ hcast
    ext
    · exact Complex.ofReal_injective (congrArg Prod.fst hinj)
    · exact Complex.ofReal_injective (congrArg Prod.snd hinj)
  refine ⟨σZ, σX, πℂ, πℝ, hZ2, hZsa, hcℂ, hcℝ, hZX,
    (twistingRepPosMap_ne_zero_iff hZ2 hπℂ1).mpr ⟨e0, he0_ne, hσZ_e0⟩,
    (twistingRepNegMap_ne_zero_iff hZ2 hπℂ1).mpr ⟨e1, he1_ne, hσZ_e1⟩,
    hinjℂ, hinjℝ⟩

end SharpnessWitnesses

end NoncommutativeGeometry
end
