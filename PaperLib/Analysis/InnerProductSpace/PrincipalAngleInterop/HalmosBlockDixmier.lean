/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.AscendingPrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.Projection.Acute
public import TauCeti.Analysis.InnerProductSpace.Projection.AngleOperator
public import TauCeti.Analysis.InnerProductSpace.Projection.Block

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Halmos Block Decomposition, Angle Operators, and Friedrichs–Dixmier Bounds

This module bridges `PaperLib.Analysis.InnerProductSpace.AscendingPrincipalAngle` and
`PaperLib.Analysis.InnerProductSpace.SubspaceAngle` with `TauCeti`'s
projection-block, angle-operator, and acute-subspace theories (`Projection.Block`,
`Projection.AngleOperator`, `Projection.Acute`):

1. **Full cosine angle operator and operator Pythagorean identity**: defines
   `fullCosAngleOperator U V = U.cosAngleOperator V + Uᗮ.cosAngleOperator Vᗮ`, establishes its
   positivity, orthogonality of its summands, commutation with `U.starProjection` and
   `U.sinAngleOperator V`, and proves the full-space Pythagorean identities
   `U.sinAngleOperator V ^ 2 + U.cosAngleOperator V ^ 2 + Uᗮ.cosAngleOperator Vᗮ ^ 2 = 1` and
   `U.sinAngleOperator V ^ 2 + fullCosAngleOperator U V ^ 2 = 1`.
2. **Halmos block identities and commutator norm formulas**: expresses `U.diagBlock (P_U - P_V)`,
   `U.offDiagBlock (P_U - P_V)`, and the commutator `P_U P_V - P_V P_U` via angle operators, and
   proves
   `‖P_U P_V - P_V P_U‖ = ‖U.offDiagBlock P_V‖ = ‖U.cosAngleOperator V * U.sinAngleOperator V‖`
   together with `‖U.offDiagBlock P_V‖ = ‖U.sinTwoAngleOperator V‖ / 2 ≤ 1 / 2`.
3. **Projection-difference norm, acuteness, principal tangents, and quarter-turn avoidance**:
   identifies `‖P_U - P_V‖ = sin (U.maxPrincipalAngle V)`, proves
   `U.IsAcute V ↔ max ‖P_{Vᗮ} P_U‖ ‖P_{Uᗮ} P_V‖ < 1` (plus `‖P_U - P_V‖ < 1`,
   `‖U.diagBlock (P_U - P_V)‖ < 1`, and `U.maxPrincipalAngle V < π / 2`), relates
   `U.principalTangents V i` to `tan (U.ascendingPrincipalAngle V (finrank U - 1 - i))`, and
   characterizes `U.AvoidsQuarterTurn V ↔ ‖U.offDiagBlock P_V‖ < 1 / 2`.
4. **Spectral identification of the cosine angle operator**: identifies the singular values and
   sorted eigenvalues of `U.cosAngleOperator V` and `(U.cosAngleOperator V) ^ 2` with
   `cos (U.ascendingPrincipalAngle V i)` and `cos (U.ascendingPrincipalAngle V i) ^ 2`, and
   identifies `‖U.cosAngleOperator V‖ = cos (U.ascendingPrincipalAngle V 0)`.
5. **Friedrichs–Dixmier inner-product cosine bounds and 2D witnesses**: proves the Hilbert-space
   Dixmier bound `‖⟪u, v⟫‖ ≤ ‖U.cosAngleOperator V‖ * ‖u‖ * ‖v‖`, its finite-dimensional
   specialization `cos (θ₀(U, V)) * ‖u‖ * ‖v‖` with unit-vector sharpness when `U, V ≠ ⊥`,
   Friedrichs's reduced-subspace bound `‖⟪u, v⟫‖ ≤ cos (θ_{dim(U ⊓ V)}(U, V)) * ‖u‖ * ‖v‖` for
   `u ∈ U ⊓ (U ⊓ V)ᗮ` and `v ∈ V ⊓ (U ⊓ V)ᗮ`, and concrete `EuclideanSpace 𝕜 (Fin 2)` witnesses.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Analysis.PrincipalAngleInterop

open ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace

/-! ### Section 1: Full Cosine Angle Operator and Operator Pythagorean Identities -/

section FullCosAngleOperator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

private lemma starProjection_comp_orthogonal_eq_zero :
    U.starProjection ∘L Uᗮ.starProjection = 0 :=
  (Submodule.isOrtho_orthogonal_right U).starProjection_comp_starProjection

private lemma orthogonal_starProjection_comp_eq_zero :
    Uᗮ.starProjection ∘L U.starProjection = 0 :=
  (Submodule.isOrtho_orthogonal_left U).starProjection_comp_starProjection

private lemma starProjection_mul_orthogonal_eq_zero :
    U.starProjection * Uᗮ.starProjection = 0 := by
  rw [ContinuousLinearMap.mul_def]
  exact starProjection_comp_orthogonal_eq_zero U

private lemma orthogonal_starProjection_mul_eq_zero :
    Uᗮ.starProjection * U.starProjection = 0 := by
  rw [ContinuousLinearMap.mul_def]
  exact orthogonal_starProjection_comp_eq_zero U

section Complete

variable [CompleteSpace E]

/-- The full cosine angle operator `|P_V P_U| + |P_{Vᗮ} P_{Uᗮ}|` on `E = U ⊕ Uᗮ`. -/
@[expose] def fullCosAngleOperator : E →L[𝕜] E :=
  U.cosAngleOperator V + Uᗮ.cosAngleOperator Vᗮ

/-- Definitional expansion of `fullCosAngleOperator`. -/
theorem fullCosAngleOperator_def :
    fullCosAngleOperator U V = U.cosAngleOperator V + Uᗮ.cosAngleOperator Vᗮ :=
  rfl

/-- On vectors in `U`, `fullCosAngleOperator U V` agrees with `U.cosAngleOperator V`. -/
@[simp]
theorem fullCosAngleOperator_apply_of_mem {x : E} (hx : x ∈ U) :
    fullCosAngleOperator U V x = U.cosAngleOperator V x := by
  have h0 : Uᗮ.cosAngleOperator Vᗮ x = 0 := by
    calc Uᗮ.cosAngleOperator Vᗮ x
        = (Uᗮ.cosAngleOperator Vᗮ * Uᗮ.starProjection) x := by
            rw [Uᗮ.cosAngleOperator_mul_starProjection Vᗮ]
      _ = Uᗮ.cosAngleOperator Vᗮ (Uᗮ.starProjection x) := rfl
      _ = 0 := by rw [U.starProjection_orthogonal_apply_eq_zero hx, map_zero]
  rw [fullCosAngleOperator_def, add_apply, h0, add_zero]

/-- On vectors in `Uᗮ`, `fullCosAngleOperator U V` agrees with `Uᗮ.cosAngleOperator Vᗮ`. -/
@[simp]
theorem fullCosAngleOperator_apply_of_mem_orthogonal {x : E} (hx : x ∈ Uᗮ) :
    fullCosAngleOperator U V x = Uᗮ.cosAngleOperator Vᗮ x := by
  have h0 : U.cosAngleOperator V x = 0 := by
    calc U.cosAngleOperator V x
        = (U.cosAngleOperator V * U.starProjection) x := by
            rw [U.cosAngleOperator_mul_starProjection V]
      _ = U.cosAngleOperator V (U.starProjection x) := rfl
      _ = 0 := by rw [(U.starProjection_apply_eq_zero_iff).2 hx, map_zero]
  rw [fullCosAngleOperator_def, add_apply, h0, zero_add]

/-- The full cosine angle operator of a subspace with itself is the identity operator. -/
@[simp]
theorem fullCosAngleOperator_self :
    fullCosAngleOperator U U = 1 := by
  rw [fullCosAngleOperator_def, U.cosAngleOperator_self, Uᗮ.cosAngleOperator_self,
    U.starProjection_orthogonal', add_sub_cancel]

private lemma cosAngleOperator_orthogonal_orthogonal :
    Uᗮᗮ.cosAngleOperator Vᗮᗮ = U.cosAngleOperator V := by
  rw [U.cosAngleOperator_def V]
  refine (@ContinuousLinearMap.eq_modulus_iff 𝕜 E E _ _ _ _ _ _ _
    (U.cosThetaMap V) (Uᗮᗮ.cosAngleOperator Vᗮᗮ)).2
    ⟨Uᗮᗮ.isPositive_cosAngleOperator Vᗮᗮ, ?_⟩
  have hU : (Uᗮᗮ.starProjection : E →L[𝕜] E) = U.starProjection := by
    rw [Uᗮ.starProjection_orthogonal', U.starProjection_orthogonal', sub_sub_cancel]
  have hV : (Vᗮᗮ.starProjection : E →L[𝕜] E) = V.starProjection := by
    rw [Vᗮ.starProjection_orthogonal', V.starProjection_orthogonal', sub_sub_cancel]
  have h1 : (Uᗮᗮ.cosAngleOperator Vᗮᗮ) ∘L (Uᗮᗮ.cosAngleOperator Vᗮᗮ) =
      U.starProjection * V.starProjection * U.starProjection := by
    rw [← ContinuousLinearMap.mul_def, ← sq, Uᗮᗮ.cosAngleOperator_sq Vᗮᗮ, hU, hV]
  have h2 : (U.cosThetaMap V)† ∘L U.cosThetaMap V =
      U.starProjection * V.starProjection * U.starProjection := by
    rw [← modulus_comp_modulus (U.cosThetaMap V), ← U.cosAngleOperator_def V,
      ← ContinuousLinearMap.mul_def, ← sq, U.cosAngleOperator_sq V]
  exact h1.trans h2.symm

/-- Passing to orthogonal complements preserves `fullCosAngleOperator`. -/
@[simp]
theorem fullCosAngleOperator_orthogonal :
    fullCosAngleOperator Uᗮ Vᗮ = fullCosAngleOperator U V := by
  rw [fullCosAngleOperator_def, cosAngleOperator_orthogonal_orthogonal U V,
    fullCosAngleOperator_def, add_comm]

/-- The two block summands `U.cosAngleOperator V` and `Uᗮ.cosAngleOperator Vᗮ` have zero
product in left-to-right order. -/
theorem cosAngleOperator_mul_orthogonal :
    U.cosAngleOperator V * Uᗮ.cosAngleOperator Vᗮ = 0 := by
  rw [← U.cosAngleOperator_mul_starProjection V, ← Uᗮ.starProjection_mul_cosAngleOperator Vᗮ,
    mul_assoc (U.cosAngleOperator V), ← mul_assoc U.starProjection,
    starProjection_mul_orthogonal_eq_zero U, zero_mul, mul_zero]

/-- The two block summands `Uᗮ.cosAngleOperator Vᗮ` and `U.cosAngleOperator V` have zero
product in right-to-left order. -/
theorem orthogonal_cosAngleOperator_mul :
    Uᗮ.cosAngleOperator Vᗮ * U.cosAngleOperator V = 0 := by
  rw [← Uᗮ.cosAngleOperator_mul_starProjection Vᗮ, ← U.starProjection_mul_cosAngleOperator V,
    mul_assoc (Uᗮ.cosAngleOperator Vᗮ), ← mul_assoc Uᗮ.starProjection,
    orthogonal_starProjection_mul_eq_zero U, zero_mul, mul_zero]

/-- The full cosine angle operator is positive. -/
theorem isPositive_fullCosAngleOperator :
    (fullCosAngleOperator U V).IsPositive :=
  (U.isPositive_cosAngleOperator V).add (Uᗮ.isPositive_cosAngleOperator Vᗮ)

/-- The square of `fullCosAngleOperator U V` is the sum of the squares of its two block
summands. -/
theorem fullCosAngleOperator_sq :
    fullCosAngleOperator U V ^ 2 =
      U.cosAngleOperator V ^ 2 + Uᗮ.cosAngleOperator Vᗮ ^ 2 := by
  rw [fullCosAngleOperator_def, sq, add_mul, mul_add, mul_add,
    cosAngleOperator_mul_orthogonal U V, orthogonal_cosAngleOperator_mul U V,
    add_zero, zero_add, ← sq, ← sq]

/-- **Operator Pythagorean identity (block sum form)**: on any Hilbert space,
`|P_V P_U|² + |P_{Vᗮ} P_{Uᗮ}|² + |P_U - P_V|² = 1`. -/
theorem sinSq_add_cosSq_angleOperator :
    U.sinAngleOperator V ^ 2 + U.cosAngleOperator V ^ 2 +
      Uᗮ.cosAngleOperator Vᗮ ^ 2 = 1 := by
  have h1 := U.cosAngleOperator_sq_add_sinAngleOperator_sq_mul_starProjection V
  have h2 := Uᗮ.cosAngleOperator_sq_add_sinAngleOperator_sq_mul_starProjection Vᗮ
  rw [U.sinAngleOperator_orthogonal V, U.starProjection_orthogonal'] at h2
  have hsum := congrArg₂ (· + ·) h1 h2
  have hsin : U.sinAngleOperator V ^ 2 * U.starProjection +
      U.sinAngleOperator V ^ 2 * (1 - U.starProjection) = U.sinAngleOperator V ^ 2 := by
    rw [← mul_add, add_sub_cancel, mul_one]
  calc U.sinAngleOperator V ^ 2 + U.cosAngleOperator V ^ 2 + Uᗮ.cosAngleOperator Vᗮ ^ 2
      = (U.sinAngleOperator V ^ 2 * U.starProjection +
          U.sinAngleOperator V ^ 2 * (1 - U.starProjection)) +
          U.cosAngleOperator V ^ 2 + Uᗮ.cosAngleOperator Vᗮ ^ 2 := by rw [hsin]
    _ = (U.cosAngleOperator V ^ 2 + U.sinAngleOperator V ^ 2 * U.starProjection) +
          (Uᗮ.cosAngleOperator Vᗮ ^ 2 +
            U.sinAngleOperator V ^ 2 * (1 - U.starProjection)) := by abel
    _ = U.starProjection + (1 - U.starProjection) := hsum
    _ = 1 := add_sub_cancel _ _

/-- **Operator Pythagorean identity (full cosine form)**:
`sin² Θ + cos_full² Θ = 1`. -/
theorem sinSq_add_fullCosSq_angleOperator :
    U.sinAngleOperator V ^ 2 + fullCosAngleOperator U V ^ 2 = 1 := by
  rw [fullCosAngleOperator_sq, ← add_assoc]
  exact sinSq_add_cosSq_angleOperator U V

/-- Compressed to `U`, the squares of the sine and cosine angle operators sum to `P_U`:
`(|P_U - P_V| P_U)² + |P_V P_U|² = P_U`. -/
theorem sinAngleOperator_mul_starProjection_sq_add_cosAngleOperator_sq :
    (U.sinAngleOperator V * U.starProjection) ^ 2 + U.cosAngleOperator V ^ 2 =
      U.starProjection := by
  have hc := U.commute_starProjection_sinAngleOperator V
  have hP := U.isIdempotentElem_starProjection.eq
  have hsq : (U.sinAngleOperator V * U.starProjection) ^ 2 =
      U.sinAngleOperator V ^ 2 * U.starProjection := by
    rw [sq, sq, mul_assoc, ← mul_assoc U.starProjection, hc.eq]
    simp only [mul_assoc, hP]
  rw [hsq, add_comm]
  exact U.cosAngleOperator_sq_add_sinAngleOperator_sq_mul_starProjection V

/-- The orthogonal projection `P_U` commutes with `fullCosAngleOperator U V`. -/
theorem commute_starProjection_fullCosAngleOperator :
    Commute U.starProjection (fullCosAngleOperator U V) := by
  rw [commute_iff_eq, fullCosAngleOperator_def, mul_add, add_mul]
  have h1 : U.starProjection * U.cosAngleOperator V =
      U.cosAngleOperator V * U.starProjection := by
    rw [U.starProjection_mul_cosAngleOperator V, U.cosAngleOperator_mul_starProjection V]
  have h2l : U.starProjection * Uᗮ.cosAngleOperator Vᗮ = 0 := by
    rw [← Uᗮ.starProjection_mul_cosAngleOperator Vᗮ, ← mul_assoc,
      starProjection_mul_orthogonal_eq_zero U, zero_mul]
  have h2r : Uᗮ.cosAngleOperator Vᗮ * U.starProjection = 0 := by
    rw [← Uᗮ.cosAngleOperator_mul_starProjection Vᗮ, mul_assoc,
      orthogonal_starProjection_mul_eq_zero U, mul_zero]
  rw [h1, h2l, h2r]

/-- The sine angle operator `|P_U - P_V|` commutes with `fullCosAngleOperator U V`. -/
theorem commute_sinAngleOperator_fullCosAngleOperator :
    Commute (U.sinAngleOperator V) (fullCosAngleOperator U V) := by
  rw [fullCosAngleOperator_def]
  refine Commute.add_right (U.commute_cosAngleOperator_sinAngleOperator V).symm ?_
  have hs := Uᗮ.commute_cosAngleOperator_sinAngleOperator Vᗮ
  rw [U.sinAngleOperator_orthogonal V] at hs
  exact hs.symm

end Complete

end FullCosAngleOperator

/-! ### Section 2: Halmos Block Formulas and Commutator Norm Identity -/

section HalmosBlocksAndCommutator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The off-diagonal block of `P_U - P_V` relative to `U ⊕ Uᗮ` is `-U.offDiagBlock P_V`. -/
theorem offDiagBlock_starProjection_sub :
    U.offDiagBlock (U.starProjection - V.starProjection) = -U.offDiagBlock V.starProjection := by
  rw [U.offDiagBlock_sub U.starProjection V.starProjection]
  have hself : U.offDiagBlock U.starProjection = 0 :=
    U.offDiagBlock_eq_zero_iff.2 (Commute.refl U.starProjection)
  rw [hself, zero_sub]

/-- The commutator `P_U P_V - P_V P_U` splits into the difference of the two off-diagonal
cross-blocks `P_U P_V P_{Uᗮ} - P_{Uᗮ} P_V P_U`. -/
theorem commutator_starProjection_eq_sub_crossBlocks :
    U.starProjection ∘L V.starProjection - V.starProjection ∘L U.starProjection =
      U.starProjection ∘L V.starProjection ∘L Uᗮ.starProjection -
        Uᗮ.starProjection ∘L V.starProjection ∘L U.starProjection := by
  simp only [U.starProjection_orthogonal', ← ContinuousLinearMap.mul_def]
  noncomm_ring

/-- Pointwise norm equality between the commutator `(P_U P_V - P_V P_U) x` and the off-diagonal
block `U.offDiagBlock P_V x`. -/
theorem norm_commutator_starProjection_apply_eq_offDiagBlock (x : E) :
    ‖(U.starProjection ∘L V.starProjection - V.starProjection ∘L U.starProjection) x‖ =
      ‖U.offDiagBlock V.starProjection x‖ := by
  set a := U.starProjection (V.starProjection (Uᗮ.starProjection x))
  set b := Uᗮ.starProjection (V.starProjection (U.starProjection x))
  have ha : a ∈ U := U.starProjection_apply_mem _
  have hb : b ∈ Uᗮ := Uᗮ.starProjection_apply_mem _
  have horth : ⟪a, b⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal ha hb
  have h1 : (U.starProjection ∘L V.starProjection - V.starProjection ∘L U.starProjection) x =
      a - b := by
    rw [commutator_starProjection_eq_sub_crossBlocks]
    rfl
  have h2 : U.offDiagBlock V.starProjection x = a + b := by
    rw [U.offDiagBlock_def]
    rfl
  rw [h1, h2, norm_sub_eq_norm_add (inner_eq_zero_symm.mp horth)]

/-- The commutator `P_U P_V - P_V P_U` vanishes if and only if `U.offDiagBlock P_V = 0`. -/
theorem commutator_starProjection_eq_zero_iff_offDiagBlock :
    U.starProjection ∘L V.starProjection - V.starProjection ∘L U.starProjection = 0 ↔
      U.offDiagBlock V.starProjection = 0 := by
  rw [U.offDiagBlock_eq_zero_iff, commute_iff_eq, sub_eq_zero, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def]

section CompleteSpace

variable [CompleteSpace E]

/-- The diagonal block of `P_U - P_V` relative to `U ⊕ Uᗮ` equals
`U.sinAngleOperator V ^ 2 * U.reflection`. -/
theorem diagBlock_starProjection_sub :
    U.diagBlock (U.starProjection - V.starProjection) =
      U.sinAngleOperator V ^ 2 * (U.reflection : E →L[𝕜] E) := by
  have hP := U.isIdempotentElem_starProjection.eq
  have hQ := V.isIdempotentElem_starProjection.eq
  rw [U.diagBlock_def, U.coe_reflection, U.starProjection_orthogonal',
    ← ContinuousLinearMap.mul_def, U.sinAngleOperator_sq]
  set P := U.starProjection
  set Q := V.starProjection
  have hPP : P * P = P := hP
  have hQQ : Q * Q = Q := hQ
  have hsq : (P - Q) ^ 2 = P + Q - P * Q - Q * P := by
    rw [sq]
    calc (P - Q) * (P - Q)
        = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P + Q - P * Q - Q * P := by rw [hPP, hQQ]; abel
  have h2mul : ∀ A B : E →L[𝕜] E, A * (2 • B) = 2 • (A * B) := fun A B ↦ by
    rw [two_nsmul, mul_add, two_nsmul]
  have hrhs : (P - Q) ^ 2 * (2 • P - 1) = P - Q + P * Q + Q * P - 2 • (P * Q * P) := by
    rw [mul_sub, mul_one, h2mul, U.starProjection_sub_starProjection_sq_mul_starProjection V,
      hsq, two_nsmul, two_nsmul]; abel
  have hlhs : P * (P - Q) * P + (1 - P) * (P - Q) * (1 - P) =
      P - Q + P * Q + Q * P - 2 • (P * Q * P) := by
    have hP3 : P * P * P = P := by rw [hPP, hPP]
    have h1 : P * (P - Q) * P = P - P * Q * P := by rw [mul_sub, sub_mul, hPP, hPP]
    have h2 : (1 - P) * (P - Q) * (1 - P) = -Q + P * Q + Q * P - P * Q * P := by
      calc (1 - P) * (P - Q) * (1 - P)
          = P - Q - P * P + P * Q - P * P + Q * P + P * P * P - P * Q * P := by noncomm_ring
        _ = P - Q - P + P * Q - P + Q * P + P - P * Q * P := by rw [hP3, hPP]
        _ = -Q + P * Q + Q * P - P * Q * P := by abel
    rw [h1, h2, two_nsmul]; abel
  exact hlhs.trans hrhs.symm

/-- The norm of `U.diagBlock (P_U - P_V)` equals `U.projectionGap V ^ 2`. -/
theorem norm_diagBlock_starProjection_sub :
    ‖U.diagBlock (U.starProjection - V.starProjection)‖ = U.projectionGap V ^ 2 := by
  have hrefl : ∀ x : E, ‖(U.reflection : E →L[𝕜] E) x‖ = ‖x‖ := U.reflection.norm_map
  have hnorm : ‖U.sinAngleOperator V ^ 2 * (U.reflection : E →L[𝕜] E)‖ =
      ‖U.sinAngleOperator V ^ 2‖ := le_antisymm
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [mul_apply_eq_comp]
      exact (le_opNorm _ _).trans_eq (by rw [hrefl]))
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have hx : ((U.sinAngleOperator V ^ 2 * (U.reflection : E →L[𝕜] E))
          ((U.reflection : E →L[𝕜] E) x)) = (U.sinAngleOperator V ^ 2) x := by
        rw [← mul_apply_eq_comp, mul_assoc, U.reflection_mul_self, mul_one]
      rw [← hx]
      exact (le_opNorm _ _).trans_eq (by rw [hrefl]))
  rw [diagBlock_starProjection_sub, hnorm, U.sinAngleOperator_sq]
  have hsa := (isSelfAdjoint_starProjection U).sub (isSelfAdjoint_starProjection V)
  rw [sq (U.starProjection - V.starProjection), hsa.norm_mul_self, U.projectionGap_def]

private lemma crossBlock_adjoint_eq :
    ContinuousLinearMap.adjoint (U.starProjection * V.starProjection * Uᗮ.starProjection) =
      Uᗮ.starProjection * V.starProjection * U.starProjection := by
  simp only [ContinuousLinearMap.mul_def, adjoint_comp,
    (isSelfAdjoint_starProjection U).adjoint_eq,
    (isSelfAdjoint_starProjection V).adjoint_eq,
    (isSelfAdjoint_starProjection Uᗮ).adjoint_eq, comp_assoc]

private lemma norm_offDiagBlock_starProjection_eq_crossBlock :
    ‖U.offDiagBlock V.starProjection‖ =
      ‖U.starProjection * V.starProjection * Uᗮ.starProjection‖ := by
  have hPU := U.isIdempotentElem_starProjection.eq
  have hPU_orth := Uᗮ.isIdempotentElem_starProjection.eq
  let A : E →L[𝕜] E := U.starProjection * V.starProjection * Uᗮ.starProjection
  let A_adj : E →L[𝕜] E := ContinuousLinearMap.adjoint A
  have hA_adj : A_adj = Uᗮ.starProjection * V.starProjection * U.starProjection :=
    crossBlock_adjoint_eq U V
  have hnorm_A_adj : ‖A_adj‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
  have hoff_eq : U.offDiagBlock V.starProjection = A + A_adj := by
    ext x; rw [U.offDiagBlock_def, hA_adj]; rfl
  have hA_mul : A * Uᗮ.starProjection = A := by
    change (U.starProjection * V.starProjection * Uᗮ.starProjection) * Uᗮ.starProjection = _
    rw [mul_assoc, hPU_orth]
  have hA_adj_mul : A_adj * U.starProjection = A_adj := by rw [hA_adj, mul_assoc, hPU]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hoff_apply : U.offDiagBlock V.starProjection x =
        A (Uᗮ.starProjection x) + A_adj (U.starProjection x) := by
      have h1 : U.offDiagBlock V.starProjection x = A x + A_adj x := by rw [hoff_eq, add_apply]
      rw [h1, ← mul_apply_eq_comp A, hA_mul, ← mul_apply_eq_comp A_adj, hA_adj_mul]
    have ha_mem : A (Uᗮ.starProjection x) ∈ U := by
      change (U.starProjection * (V.starProjection * Uᗮ.starProjection)) (Uᗮ.starProjection x) ∈ U
      rw [mul_apply_eq_comp]; exact U.starProjection_apply_mem _
    have hb_mem : A_adj (U.starProjection x) ∈ Uᗮ := by
      rw [hA_adj, mul_assoc, mul_apply_eq_comp]; exact Uᗮ.starProjection_apply_mem _
    have horth_ab := Submodule.inner_right_of_mem_orthogonal ha_mem hb_mem
    have hsq_off : ‖U.offDiagBlock V.starProjection x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      rw [hoff_apply, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_ab,
        ← sq, ← sq]
      have h1 : ‖A (Uᗮ.starProjection x)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖Uᗮ.starProjection x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm A _) 2
      have h2 : ‖A_adj (U.starProjection x)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖U.starProjection x‖ ^ 2 := by
        rw [← hnorm_A_adj, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm A_adj _) 2
      calc ‖A (Uᗮ.starProjection x)‖ ^ 2 + ‖A_adj (U.starProjection x)‖ ^ 2
          ≤ ‖A‖ ^ 2 * ‖Uᗮ.starProjection x‖ ^ 2 + ‖A‖ ^ 2 * ‖U.starProjection x‖ ^ 2 :=
              add_le_add h1 h2
        _ = ‖A‖ ^ 2 * (‖U.starProjection x‖ ^ 2 + ‖Uᗮ.starProjection x‖ ^ 2) := by ring
        _ = (‖A‖ * ‖x‖) ^ 2 := by rw [← U.norm_sq_eq_add_norm_sq_starProjection x]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hsq_off
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h0 : U.starProjection (Uᗮ.starProjection x) = 0 := by
      rw [← comp_apply, starProjection_comp_orthogonal_eq_zero, zero_apply]
    have h0_adj : A_adj (Uᗮ.starProjection x) = 0 := by
      rw [hA_adj, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, map_zero]
    have hA_eq : A x = U.offDiagBlock V.starProjection (Uᗮ.starProjection x) := by
      rw [hoff_eq, add_apply, h0_adj, add_zero, ← mul_apply_eq_comp A, hA_mul]
    rw [hA_eq]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      (Uᗮ.norm_starProjection_apply_le x) (norm_nonneg _))

/-- The norm of `U.offDiagBlock P_V` equals `‖U.cosAngleOperator V * U.sinAngleOperator V‖`. -/
theorem norm_offDiagBlock_starProjection_eq_norm_cos_mul_sin :
    ‖U.offDiagBlock V.starProjection‖ =
      ‖U.cosAngleOperator V * U.sinAngleOperator V‖ := by
  have hc1 := U.commute_cosAngleOperator_sinAngleOperator V
  have hc2 := U.commute_starProjection_sinAngleOperator V
  have hPU := U.isIdempotentElem_starProjection.eq
  have hPU_orth := Uᗮ.isIdempotentElem_starProjection.eq
  have hcs_sa : IsSelfAdjoint (U.cosAngleOperator V * U.sinAngleOperator V) := by
    rw [isSelfAdjoint_iff, star_mul, (U.isPositive_cosAngleOperator V).isSelfAdjoint.star_eq,
      (U.isPositive_sinAngleOperator V).isSelfAdjoint.star_eq, hc1.eq]
  have hcos_orth : U.cosAngleOperator V ^ 2 * Uᗮ.starProjection = 0 := by
    rw [U.cosAngleOperator_sq, mul_assoc, mul_assoc,
      starProjection_mul_orthogonal_eq_zero U, mul_zero, mul_zero]
  have hcs_sq_expand : (U.cosAngleOperator V * U.sinAngleOperator V) *
      (U.cosAngleOperator V * U.sinAngleOperator V) =
      U.starProjection * V.starProjection * Uᗮ.starProjection * V.starProjection *
        U.starProjection := by
    have hsplit : U.cosAngleOperator V ^ 2 * U.sinAngleOperator V ^ 2 =
        U.cosAngleOperator V ^ 2 * (U.sinAngleOperator V ^ 2 * U.starProjection) +
          U.cosAngleOperator V ^ 2 * (U.sinAngleOperator V ^ 2 * Uᗮ.starProjection) := by
      rw [← mul_add, ← mul_add, U.starProjection_orthogonal', add_sub_cancel, mul_one]
    have hterm2 : U.cosAngleOperator V ^ 2 * (U.sinAngleOperator V ^ 2 * Uᗮ.starProjection) =
      0 := by
      have hc_orth : Commute (U.sinAngleOperator V ^ 2) Uᗮ.starProjection := by
        rw [U.starProjection_orthogonal']
        exact (Commute.one_right _).sub_right (hc2.symm.pow_left 2)
      rw [hc_orth.eq, ← mul_assoc, hcos_orth, zero_mul]
    have hterm1 : U.cosAngleOperator V ^ 2 * (U.sinAngleOperator V ^ 2 * U.starProjection) =
        U.starProjection * V.starProjection * Uᗮ.starProjection * V.starProjection *
          U.starProjection := by
      rw [U.cosAngleOperator_sq, U.sinAngleOperator_sq,
        U.starProjection_sub_starProjection_sq_mul_starProjection V, U.starProjection_orthogonal']
      let P := U.starProjection
      let Q := V.starProjection
      change (P * Q * P) * (P - P * Q * P) = P * Q * (1 - P) * Q * P
      have h1 : (P * Q * P) * (P - P * Q * P) = P * Q * (P * P) - P * Q * (P * P) * Q * P := by
        noncomm_ring
      have h2 : P * Q * (1 - P) * Q * P = P * Q * Q * P - P * Q * P * Q * P := by noncomm_ring
      have hPQP : P * Q * P = P * Q * Q * P := by
        calc P * Q * P = P * (Q * Q) * P := by rw [V.isIdempotentElem_starProjection.eq]
          _ = P * Q * Q * P := by simp only [mul_assoc]
      rw [h1, hPU, h2, hPQP]
    rw [← sq, hc1.mul_pow 2, hsplit, hterm1, hterm2, add_zero]
  let A : E →L[𝕜] E := U.starProjection * V.starProjection * Uᗮ.starProjection
  let A_adj : E →L[𝕜] E := ContinuousLinearMap.adjoint A
  have hA_adj : A_adj = Uᗮ.starProjection * V.starProjection * U.starProjection :=
    crossBlock_adjoint_eq U V
  have hnorm_A : ‖A‖ = ‖U.cosAngleOperator V * U.sinAngleOperator V‖ := by
    have h1 : ‖A * A_adj‖ = ‖A‖ ^ 2 := by
      have hB : ‖ContinuousLinearMap.adjoint A_adj * A_adj‖ = ‖A_adj‖ ^ 2 := by
        rw [← ContinuousLinearMap.star_eq_adjoint, CStarRing.norm_star_mul_self, sq]
      rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint.norm_map] at hB
    have hAA : A * A_adj = (U.cosAngleOperator V * U.sinAngleOperator V) *
        (U.cosAngleOperator V * U.sinAngleOperator V) := by
      rw [hcs_sq_expand, hA_adj]
      calc (U.starProjection * V.starProjection * Uᗮ.starProjection) *
            (Uᗮ.starProjection * V.starProjection * U.starProjection)
          = U.starProjection * V.starProjection * (Uᗮ.starProjection * Uᗮ.starProjection) *
              V.starProjection * U.starProjection := by simp only [mul_assoc]
        _ = U.starProjection * V.starProjection * Uᗮ.starProjection *
              V.starProjection * U.starProjection := by rw [hPU_orth]
    rw [hAA, hcs_sa.norm_mul_self] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1.symm
  rw [norm_offDiagBlock_starProjection_eq_crossBlock, hnorm_A]

/-- The norm of `U.offDiagBlock P_V` equals half the norm of `U.sinTwoAngleOperator V`. -/
theorem norm_offDiagBlock_starProjection_eq_half_sinTwoAngle :
    ‖U.offDiagBlock V.starProjection‖ = ‖U.sinTwoAngleOperator V‖ / 2 := by
  let A : E →L[𝕜] E := U.starProjection * V.starProjection * Uᗮ.starProjection
  have hsin2 : U.sinTwoAngleOperator V = (2 : 𝕜) • ContinuousLinearMap.adjoint A := by
    rw [U.sinTwoAngleOperator_def, crossBlock_adjoint_eq U V]; rfl
  have hnorm_sin2 : ‖U.sinTwoAngleOperator V‖ = 2 * ‖A‖ := by
    rw [hsin2, norm_smul, RCLike.norm_ofNat, ContinuousLinearMap.adjoint.norm_map]
  rw [norm_offDiagBlock_starProjection_eq_crossBlock, hnorm_sin2,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The off-diagonal block norm `‖U.offDiagBlock P_V‖` is always at most `1 / 2`. -/
theorem norm_offDiagBlock_starProjection_le_half :
    ‖U.offDiagBlock V.starProjection‖ ≤ 1 / 2 := by
  rw [norm_offDiagBlock_starProjection_eq_half_sinTwoAngle]
  exact div_le_div_of_nonneg_right (U.norm_sinTwoAngleOperator_le_one V) (by norm_num)

/-- **Halmos block commutator norm formula**: in any Hilbert space,
`‖P_U P_V - P_V P_U‖ = ‖U.offDiagBlock P_V‖` and
`‖U.offDiagBlock P_V‖ = ‖U.cosAngleOperator V * U.sinAngleOperator V‖`. -/
theorem halmosBlock_commutator_norm_formula :
    ‖U.starProjection ∘L V.starProjection - V.starProjection ∘L U.starProjection‖ =
        ‖U.offDiagBlock V.starProjection‖ ∧
      ‖U.offDiagBlock V.starProjection‖ =
        ‖U.cosAngleOperator V * U.sinAngleOperator V‖ := by
  refine ⟨?_, norm_offDiagBlock_starProjection_eq_norm_cos_mul_sin U V⟩
  exact ContinuousLinearMap.opNorm_ext _ _
    (norm_commutator_starProjection_apply_eq_offDiagBlock U V)

end CompleteSpace

end HalmosBlocksAndCommutator

/-! ### Section 3: Projection-Difference Norm, Acuteness, Principal Tangents, and Quarter-Turn -/

section ProjectionDiffAcutenessAndTangents

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The operator norm of `P_U - P_V` equals `Real.sin (U.maxPrincipalAngle V)`. -/
theorem projectionDiff_norm_eq_sin_maxAngle :
    ‖U.starProjection - V.starProjection‖ = Real.sin (U.maxPrincipalAngle V) := by
  rw [U.sin_maxPrincipalAngle V, U.projectionGap_def]

/-- In a Hilbert space, the norm of the sine angle operator `U.sinAngleOperator V` equals
`Real.sin (U.maxPrincipalAngle V)`. -/
theorem norm_sinAngleOperator_eq_sin_maxAngle [CompleteSpace E] :
    ‖U.sinAngleOperator V‖ = Real.sin (U.maxPrincipalAngle V) := by
  rw [U.norm_sinAngleOperator V, U.sin_maxPrincipalAngle V]

/-- In a finite-dimensional inner product space, when `U` and `V` have equal positive
dimension `k`, `‖P_U - P_V‖ = Real.sin (U.ascendingPrincipalAngle V (k - 1))`. -/
theorem projectionDiff_norm_eq_sin_ascendingPrincipalAngle_last [FiniteDimensional 𝕜 E]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V)
    (hpos : 0 < Module.finrank 𝕜 U) :
    ‖U.starProjection - V.starProjection‖ =
      Real.sin (U.ascendingPrincipalAngle V (Module.finrank 𝕜 U - 1)) := by
  rw [U.ascendingPrincipalAngle_sub_one_eq_maxPrincipalAngle V hdim hpos,
    projectionDiff_norm_eq_sin_maxAngle]

/-- **Acuteness via cross-projection norms**: in a finite-dimensional inner product space,
`U` and `V` are acute if and only if `max ‖P_{Vᗮ} P_U‖ ‖P_{Uᗮ} P_V‖ < 1`. -/
theorem isAcute_iff_norm_offDiag_lt_one [FiniteDimensional 𝕜 E] :
    U.IsAcute V ↔
      max ‖Vᗮ.starProjection ∘L U.starProjection‖
        ‖Uᗮ.starProjection ∘L V.starProjection‖ < 1 := by
  rw [U.isAcute_iff_disjoint, ← U.directedProjectionGap_lt_one_iff V,
    ← V.directedProjectionGap_lt_one_iff U, U.directedProjectionGap_def V,
    V.directedProjectionGap_def U, max_lt_iff]

/-- In a finite-dimensional inner product space, `U.IsAcute V` holds if and only if
`‖P_U - P_V‖ < 1`. -/
theorem isAcute_iff_norm_projectionDiff_lt_one [FiniteDimensional 𝕜 E] :
    U.IsAcute V ↔ ‖U.starProjection - V.starProjection‖ < 1 := by
  rw [← U.projectionGap_def V, U.projectionGap_eq_max,
    U.directedProjectionGap_def V, V.directedProjectionGap_def U]
  exact isAcute_iff_norm_offDiag_lt_one U V

/-- In a finite-dimensional inner product space, `U.IsAcute V` holds if and only if the
diagonal block `U.diagBlock (P_U - P_V)` has norm `< 1`. -/
theorem isAcute_iff_norm_diagBlock_sub_lt_one [FiniteDimensional 𝕜 E] :
    U.IsAcute V ↔ ‖U.diagBlock (U.starProjection - V.starProjection)‖ < 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [norm_diagBlock_starProjection_sub,
    sq_lt_one_iff₀ (U.projectionGap_nonneg V), U.projectionGap_def]
  exact isAcute_iff_norm_projectionDiff_lt_one U V

/-- In a finite-dimensional inner product space, `U.IsAcute V` holds if and only if
`U.maxPrincipalAngle V < Real.pi / 2`. -/
theorem isAcute_iff_maxPrincipalAngle_lt_pi_div_two [FiniteDimensional 𝕜 E] :
    U.IsAcute V ↔ U.maxPrincipalAngle V < Real.pi / 2 := by
  rw [U.maxPrincipalAngle_lt_pi_div_two_iff, U.projectionGap_def]
  exact isAcute_iff_norm_projectionDiff_lt_one U V

omit [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
/-- For `i < finrank 𝕜 U`, the `i`-th principal tangent equals
`Real.tan (U.ascendingPrincipalAngle V (finrank 𝕜 U - 1 - i))`. -/
theorem principalTangents_apply_eq_tan_ascendingPrincipalAngle [FiniteDimensional 𝕜 E]
    {i : ℕ} (hi : i < Module.finrank 𝕜 U) :
    U.principalTangents V i =
      Real.tan (U.ascendingPrincipalAngle V (Module.finrank 𝕜 U - 1 - i)) := by
  have hsub : Module.finrank 𝕜 U - 1 - (Module.finrank 𝕜 U - 1 - i) = i := by omega
  have hi' : Module.finrank 𝕜 U - 1 - i < Module.finrank 𝕜 U := by omega
  rw [U.principalTangents_apply V i,
    U.ascendingPrincipalAngle_eq_principalAngles_sub V hi', hsub]

/-- When `finrank 𝕜 U = finrank 𝕜 V`, the largest principal tangent `U.principalTangents V 0`
equals `Real.tan (U.maxPrincipalAngle V)`. -/
theorem principalTangents_zero_eq_tan_maxPrincipalAngle [FiniteDimensional 𝕜 E]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    U.principalTangents V 0 = Real.tan (U.maxPrincipalAngle V) := by
  rw [U.principalTangents_apply V 0, U.maxPrincipalAngle_eq_principalAngles_zero V hdim]

private lemma sin_mul_cos_lt_half_of_ne {s c : ℝ} (hs0 : 0 ≤ s)
    (hsc : s ^ 2 + c ^ 2 = 1) (hne : s ≠ √2 / 2) :
    s * c < 1 / 2 := by
  have hle : s * c ≤ 1 / 2 := by nlinarith [sq_nonneg (s - c)]
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsc_eq : s = c := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hs_sq : s ^ 2 = 1 / 2 := by rw [← hsc_eq] at hsc; linarith
  have hsqrt : √(1 / 2 : ℝ) = √2 / 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hmul : (1 / √2) * (√2 / √2) = √2 / 2 := by
      calc (1 / √2) * (√2 / √2) = √2 / (√2 * √2) := by ring
        _ = √2 / 2 := by rw [Real.mul_self_sqrt zero_le_two]
    rwa [div_self (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)), mul_one] at hmul
  rw [← hs_sq, Real.sqrt_sq hs0] at hsqrt
  exact hsqrt

private lemma starProjection_eq_sum_orthonormal {m : ℕ} {X : Submodule 𝕜 E}
    [X.HasOrthogonalProjection] {u : Fin m → E} (hu : Orthonormal 𝕜 u)
    (hX : Submodule.span 𝕜 (Set.range u) = X) (x : E) :
    X.starProjection x = ∑ i : Fin m, ⟪u i, x⟫_𝕜 • u i := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem X fun i _ ↦ X.smul_mem _ (hX ▸ Submodule.subset_span (Set.mem_range_self i)))
    fun w hw ↦ ?_
  rw [← hX] at hw
  rcases (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hw with ⟨c, rfl⟩
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right, inner_sub_left, sum_inner]
  have h2 : ∑ i : Fin m, ⟪⟪u i, x⟫_𝕜 • u i, u j⟫_𝕜 = ⟪x, u j⟫_𝕜 := by
    simp_rw [inner_smul_left]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hm ↦ ?_)).trans ?_
    · rw [hu.inner_eq_zero hij, mul_zero]
    · exact False.elim (hm (Finset.mem_univ _))
    · have hu1 : ⟪u j, u j⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu.norm_eq_one j]; norm_num
      rw [hu1, mul_one, inner_conj_symm]
  rw [h2, sub_self, mul_zero]

private lemma norm_sq_sum_of_orthonormal {ι : Type*} [Fintype ι] {u : ι → E}
    (hu : Orthonormal 𝕜 u) (c : ι → 𝕜) :
    ‖∑ i : ι, c i • u i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h1 : (‖∑ i : ι, c i • u i‖ ^ 2 : 𝕜) = ⟪∑ i : ι, c i • u i, ∑ j : ι, c j • u j⟫_𝕜 :=
    (inner_self_eq_norm_sq_to_K _).symm
  rw [sum_inner] at h1
  have hterm : ∀ i : ι, ⟪c i • u i, ∑ j : ι, c j • u j⟫_𝕜 = ((‖c i‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
    rw [inner_smul_left, hu.inner_right_sum c (Finset.mem_univ i), RCLike.conj_mul]
    exact (RCLike.ofReal_pow ‖c i‖ 2).symm
  simp_rw [hterm] at h1
  rw [← RCLike.ofReal_pow, ← RCLike.ofReal_sum] at h1
  exact RCLike.ofReal_injective h1

private lemma positive_symm_apply_eq_of_sq_apply_eq [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] E) (hTpos : T.IsPositive) (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric)
    {x : E} {c : ℝ} (hc0 : 0 ≤ c) (hsq : (T ^ 2) x = ((c ^ 2 : ℝ) : 𝕜) • x) :
    T x = (c : 𝕜) • x := by
  let eb := hTsym.eigenvectorBasis (rfl : Module.finrank 𝕜 E = Module.finrank 𝕜 E)
  let lam := hTsym.eigenvalues (rfl : Module.finrank 𝕜 E = Module.finrank 𝕜 E)
  have hlam_nonneg : ∀ k : Fin (Module.finrank 𝕜 E), 0 ≤ lam k :=
    fun k ↦ hTpos.toLinearMap.nonneg_eigenvalues rfl k
  have heig_T : ∀ k : Fin (Module.finrank 𝕜 E), T (eb k) = (lam k : 𝕜) • eb k :=
    fun k ↦ hTsym.apply_eigenvectorBasis rfl k
  have hstep : ∀ (k : Fin (Module.finrank 𝕜 E)) (y : E),
      ⟪eb k, T y⟫_𝕜 = (lam k : 𝕜) * ⟪eb k, y⟫_𝕜 := fun k y ↦ by
    calc ⟪eb k, T y⟫_𝕜 = ⟪T (eb k), y⟫_𝕜 := (hTsym (eb k) y).symm
      _ = ⟪(lam k : 𝕜) • eb k, y⟫_𝕜 := by rw [heig_T k]
      _ = (lam k : 𝕜) * ⟪eb k, y⟫_𝕜 := by rw [inner_smul_left, RCLike.conj_ofReal]
  have hsq_coord : ∀ k : Fin (Module.finrank 𝕜 E),
      (lam k ^ 2 - c ^ 2) * ‖⟪eb k, x⟫_𝕜‖ ^ 2 = 0 := fun k ↦ by
    have h1 : ⟪eb k, (T ^ 2) x⟫_𝕜 = ((c ^ 2 : ℝ) : 𝕜) * ⟪eb k, x⟫_𝕜 := by
      rw [hsq, inner_smul_right]
    have h2 : ⟪eb k, (T ^ 2) x⟫_𝕜 = ((lam k ^ 2 : ℝ) : 𝕜) * ⟪eb k, x⟫_𝕜 := by
      have hsq_apply : (T ^ 2) x = T (T x) := rfl
      rw [hsq_apply, hstep k (T x), hstep k x, ← mul_assoc]; congr 1; push_cast; ring
    have hdiff : (((lam k ^ 2 - c ^ 2 : ℝ) : 𝕜)) * ⟪eb k, x⟫_𝕜 = 0 := by
      have heq : ((lam k ^ 2 : ℝ) : 𝕜) * ⟪eb k, x⟫_𝕜 = ((c ^ 2 : ℝ) : 𝕜) * ⟪eb k, x⟫_𝕜 :=
        h2.symm.trans h1
      calc (((lam k ^ 2 - c ^ 2 : ℝ) : 𝕜)) * ⟪eb k, x⟫_𝕜
          = (((lam k ^ 2 : ℝ) : 𝕜) - ((c ^ 2 : ℝ) : 𝕜)) * ⟪eb k, x⟫_𝕜 := by push_cast; rfl
        _ = ((lam k ^ 2 : ℝ) : 𝕜) * ⟪eb k, x⟫_𝕜 - ((c ^ 2 : ℝ) : 𝕜) * ⟪eb k, x⟫_𝕜 :=
              sub_mul _ _ _
        _ = 0 := sub_eq_zero.mpr heq
    have hnorm := congrArg norm hdiff
    rw [norm_mul, norm_zero, RCLike.norm_ofReal] at hnorm
    rcases mul_eq_zero.mp hnorm with hz | hz
    · rw [abs_eq_zero.mp hz, zero_mul]
    · rw [hz, zero_pow two_ne_zero, mul_zero]
  have hexpand : x = ∑ k : Fin (Module.finrank 𝕜 E), ⟪eb k, x⟫_𝕜 • eb k :=
    (eb.sum_repr' x).symm
  have hTx : T x =
      ∑ k : Fin (Module.finrank 𝕜 E), ((lam k : ℝ) : 𝕜) • (⟪eb k, x⟫_𝕜 • eb k) := by
    conv_lhs => rw [hexpand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, heig_T k, smul_comm]
  have hcx : (c : 𝕜) • x =
      ∑ k : Fin (Module.finrank 𝕜 E), ((c : ℝ) : 𝕜) • (⟪eb k, x⟫_𝕜 • eb k) := by
    conv_lhs => rw [hexpand, Finset.smul_sum]
  rw [← sub_eq_zero, hTx, hcx, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hsub : ((lam k : ℝ) : 𝕜) • (⟪eb k, x⟫_𝕜 • eb k) -
      ((c : ℝ) : 𝕜) • (⟪eb k, x⟫_𝕜 • eb k) =
      ((lam k - c : ℝ) : 𝕜) • (⟪eb k, x⟫_𝕜 • eb k) := by
    rw [← sub_smul]; congr 1; push_cast; rfl
  rw [hsub]
  rcases mul_eq_zero.mp (hsq_coord k) with hsq0 | hnorm0
  · rw [(sq_eq_sq₀ (hlam_nonneg k) hc0).1 (sub_eq_zero.mp hsq0),
      sub_self, RCLike.ofReal_zero, zero_smul]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), zero_smul, smul_zero]

private lemma cosAngleOperator_apply_biorthogonal [CompleteSpace E] [FiniteDimensional 𝕜 E]
    (u : Fin (Module.finrank 𝕜 U) → E) (v : Fin (Module.finrank 𝕜 V) → E)
    (hu : Orthonormal 𝕜 u) (hU : Submodule.span 𝕜 (Set.range u) = U)
    (hv : Orthonormal 𝕜 v) (hV : Submodule.span 𝕜 (Set.range v) = V)
    (huv : ∀ i : Fin (Module.finrank 𝕜 U), ∀ j : Fin (Module.finrank 𝕜 V),
      ⟪u i, v j⟫_𝕜 = if (i : ℕ) = j then (U.principalCosines V i : 𝕜) else 0)
    (i : Fin (Module.finrank 𝕜 U)) :
    U.cosAngleOperator V (u i) = ((U.principalCosines V i : ℝ) : 𝕜) • u i := by
  have hcos_apply : ∀ k : Fin (Module.finrank 𝕜 U),
      V.starProjection (u k) =
        if hk : (k : ℕ) < Module.finrank 𝕜 V then
          (U.principalCosines V k : 𝕜) • v ⟨k, hk⟩
        else 0 := fun k ↦ by
    rw [starProjection_eq_sum_orthonormal hv hV (u k)]
    have hvu : ∀ j : Fin (Module.finrank 𝕜 V),
        ⟪v j, u k⟫_𝕜 = if (k : ℕ) = j then (U.principalCosines V k : 𝕜) else 0 := fun j ↦ by
      rw [← inner_conj_symm, huv k j]; split_ifs <;> simp [RCLike.conj_ofReal]
    simp_rw [hvu]
    split_ifs with hk
    · refine (Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ ?_) (fun hm ↦ ?_)).trans ?_
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj (Fin.ext h.symm))), zero_smul]
      · exact False.elim (hm (Finset.mem_univ _))
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (h ▸ j.isLt)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj h)), zero_smul]
  have hproj_u : ∀ j : Fin (Module.finrank 𝕜 V),
      U.starProjection (v j) =
        if hj : (j : ℕ) < Module.finrank 𝕜 U then
          (U.principalCosines V j : 𝕜) • u ⟨j, hj⟩
        else 0 := fun j ↦ by
    rw [starProjection_eq_sum_orthonormal hu hU (v j)]
    simp_rw [huv]
    split_ifs with hj
    · refine (Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk ↦ ?_) (fun hm ↦ ?_)).trans ?_
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (Fin.ext h))), zero_smul]
      · exact False.elim (hm (Finset.mem_univ _))
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hj (h ▸ k.isLt)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj h)), zero_smul]
  have hC2 : (U.cosAngleOperator V ^ 2) (u i) =
      ((U.principalCosines V i ^ 2 : ℝ) : 𝕜) • u i := by
    have hPui : U.starProjection (u i) = u i :=
      (U.starProjection_eq_self_iff).2 (hU ▸ Submodule.subset_span (Set.mem_range_self i))
    rw [U.cosAngleOperator_sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      comp_apply, comp_apply, hPui, hcos_apply i]
    split_ifs with hi
    · have hproj_i := hproj_u ⟨i, hi⟩
      rw [dite_eq_left (i.isLt : (⟨(i : ℕ), hi⟩ : Fin (Module.finrank 𝕜 V)).val <
        Module.finrank 𝕜 U)] at hproj_i
      rw [map_smul, hproj_i, Fin.eta, smul_smul]; congr 1; push_cast; ring
    · rw [map_zero, U.principalCosines_of_min_le V (min_le_of_right_le (not_lt.mp hi))]; simp
  have hCpos := U.isPositive_cosAngleOperator V
  exact positive_symm_apply_eq_of_sq_apply_eq (U.cosAngleOperator V) hCpos
    hCpos.toLinearMap.isSymmetric (U.principalCosines_nonneg V i) hC2

private lemma cosAngleOperator_apply_orthogonal [CompleteSpace E] :
    ∀ x ∈ Uᗮ, U.cosAngleOperator V x = 0 := fun x hx ↦ by
  calc U.cosAngleOperator V x
      = (U.cosAngleOperator V * U.starProjection) x := by rw [U.cosAngleOperator_mul_starProjection]
    _ = U.cosAngleOperator V (U.starProjection x) := rfl
    _ = 0 := by rw [(U.starProjection_apply_eq_zero_iff).2 hx, map_zero]

private lemma norm_offDiagBlock_lt_half_iff [CompleteSpace E] [FiniteDimensional 𝕜 E] :
    ‖U.offDiagBlock V.starProjection‖ < 1 / 2 ↔
      ∀ i : ℕ, U.principalSines V i ≠ √2 / 2 := by
  obtain ⟨u, v, hu, hU_span, hv, hV_span, huv⟩ :=
    U.exists_orthonormal_span_inner_eq_principalCosines V
  have hcos_u := cosAngleOperator_apply_biorthogonal U V u v hu hU_span hv hV_span huv
  have hsin_sq_u : ∀ i : Fin (Module.finrank 𝕜 U),
      (U.sinAngleOperator V ^ 2) (u i) =
        ((1 - U.principalCosines V i ^ 2 : ℝ) : 𝕜) • u i := fun i ↦ by
    have hpyth := U.cosAngleOperator_sq_add_sinAngleOperator_sq_mul_starProjection V
    have hPui : U.starProjection (u i) = u i :=
      (U.starProjection_eq_self_iff).2 (hU_span ▸ Submodule.subset_span (Set.mem_range_self i))
    have hsum : (U.cosAngleOperator V ^ 2) (u i) + (U.sinAngleOperator V ^ 2) (u i) = u i := by
      have h1 := DFunLike.congr_fun hpyth (u i)
      simp only [add_apply, mul_apply_eq_comp, hPui] at h1; exact h1
    have hC2 : (U.cosAngleOperator V ^ 2) (u i) =
        ((U.principalCosines V i ^ 2 : ℝ) : 𝕜) • u i := by
      calc (U.cosAngleOperator V ^ 2) (u i)
          = U.cosAngleOperator V (U.cosAngleOperator V (u i)) := rfl
        _ = U.cosAngleOperator V (((U.principalCosines V i : ℝ) : 𝕜) • u i) := by rw [hcos_u i]
        _ = ((U.principalCosines V i : ℝ) : 𝕜) • U.cosAngleOperator V (u i) := map_smul _ _ _
        _ = ((U.principalCosines V i ^ 2 : ℝ) : 𝕜) • u i := by
              rw [hcos_u i, smul_smul]; congr 1; push_cast; ring
    rw [hC2] at hsum
    calc (U.sinAngleOperator V ^ 2) (u i)
        = (1 : 𝕜) • u i - ((U.principalCosines V i ^ 2 : ℝ) : 𝕜) • u i := by
            rw [one_smul]; exact eq_sub_of_add_eq' hsum
      _ = ((1 - U.principalCosines V i ^ 2 : ℝ) : 𝕜) • u i := by
            rw [← sub_smul]; congr 1; push_cast; rfl
  have hsin_u : ∀ i : Fin (Module.finrank 𝕜 U),
      U.sinAngleOperator V (u i) =
        ((√(1 - U.principalCosines V i ^ 2) : ℝ) : 𝕜) • u i := fun i ↦ by
    have hSpos := U.isPositive_sinAngleOperator V
    have hs_sq : √(1 - U.principalCosines V i ^ 2) ^ 2 = 1 - U.principalCosines V i ^ 2 :=
      Real.sq_sqrt (by nlinarith [U.principalCosines_nonneg V i, U.principalCosines_le_one V i])
    exact positive_symm_apply_eq_of_sq_apply_eq (U.sinAngleOperator V) hSpos
      hSpos.toLinearMap.isSymmetric (Real.sqrt_nonneg _) (by rw [hsin_sq_u i, hs_sq])
  have hCS_u : ∀ i : Fin (Module.finrank 𝕜 U),
      (U.cosAngleOperator V * U.sinAngleOperator V) (u i) =
        ((U.principalCosines V i * √(1 - U.principalCosines V i ^ 2) : ℝ) : 𝕜) • u i := fun i ↦ by
    calc (U.cosAngleOperator V * U.sinAngleOperator V) (u i)
        = U.cosAngleOperator V (U.sinAngleOperator V (u i)) := rfl
      _ = U.cosAngleOperator V (((√(1 - U.principalCosines V i ^ 2) : ℝ) : 𝕜) • u i) := by
            rw [hsin_u i]
      _ = ((√(1 - U.principalCosines V i ^ 2) : ℝ) : 𝕜) • U.cosAngleOperator V (u i) :=
            map_smul _ _ _
      _ = ((U.principalCosines V i * √(1 - U.principalCosines V i ^ 2) : ℝ) : 𝕜) • u i := by
            rw [hcos_u i, smul_smul]; congr 1; push_cast; ring
  have hCS_orth : ∀ y ∈ Uᗮ, (U.cosAngleOperator V * U.sinAngleOperator V) y = 0 := fun y hy ↦ by
    calc (U.cosAngleOperator V * U.sinAngleOperator V) y
        = (U.sinAngleOperator V * U.cosAngleOperator V) y := by
            rw [(U.commute_cosAngleOperator_sinAngleOperator V).eq]
      _ = U.sinAngleOperator V (U.cosAngleOperator V y) := rfl
      _ = 0 := by rw [cosAngleOperator_apply_orthogonal U V y hy, map_zero]
  have hnorm_CS : ‖U.cosAngleOperator V * U.sinAngleOperator V‖ < 1 / 2 ↔
      ∀ i : Fin (Module.finrank 𝕜 U),
        U.principalCosines V i * √(1 - U.principalCosines V i ^ 2) < 1 / 2 := by
    constructor
    · intro hlt i
      have hnonneg : 0 ≤ U.principalCosines V i * √(1 - U.principalCosines V i ^ 2) :=
        mul_nonneg (U.principalCosines_nonneg V i) (Real.sqrt_nonneg _)
      have hnorm_val : ‖(U.cosAngleOperator V * U.sinAngleOperator V) (u i)‖ =
          U.principalCosines V i * √(1 - U.principalCosines V i ^ 2) := by
        rw [hCS_u i, norm_smul, hu.norm_eq_one i, mul_one, RCLike.norm_ofReal,
          abs_of_nonneg hnonneg]
      rw [← hnorm_val]
      exact (le_opNorm _ (u i)).trans_lt (by rw [hu.norm_eq_one i, mul_one]; exact hlt)
    · intro hlt
      by_cases hm : Module.finrank 𝕜 U = 0
      · have hcos0 : U.cosAngleOperator V = 0 := (U.cosAngleOperator_eq_zero_iff V).2
          (by rw [Submodule.finrank_eq_zero.mp hm]; exact Submodule.isOrtho_bot_left)
        rw [hcos0, zero_mul, norm_zero]; norm_num
      · have hm_pos : 0 < Module.finrank 𝕜 U := Nat.pos_of_ne_zero hm
        let f : Fin (Module.finrank 𝕜 U) → ℝ :=
          fun i ↦ U.principalCosines V i * √(1 - U.principalCosines V i ^ 2)
        have hne : (Finset.univ : Finset (Fin (Module.finrank 𝕜 U))).Nonempty :=
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        let M : ℝ := Finset.univ.sup' hne f
        have hM_nonneg : 0 ≤ M := le_trans
          (mul_nonneg (U.principalCosines_nonneg V 0) (Real.sqrt_nonneg _))
          (Finset.le_sup' f (Finset.mem_univ ⟨0, hm_pos⟩))
        have hM_lt : M < 1 / 2 := (Finset.sup'_lt_iff hne).2 fun i _ ↦ hlt i
        have hop_le : ‖U.cosAngleOperator V * U.sinAngleOperator V‖ ≤ M := by
          refine opNorm_le_bound _ hM_nonneg fun x ↦ ?_
          have hPidem : U.starProjection (U.starProjection x) = U.starProjection x := by
            change (U.starProjection * U.starProjection) x = U.starProjection x
            rw [U.isIdempotentElem_starProjection.eq]
          have hxU : U.starProjection x =
              ∑ i : Fin (Module.finrank 𝕜 U), ⟪u i, U.starProjection x⟫_𝕜 • u i := by
            have h1 := starProjection_eq_sum_orthonormal hu hU_span (U.starProjection x)
            rwa [hPidem] at h1
          have happly : (U.cosAngleOperator V * U.sinAngleOperator V) x =
              ∑ i : Fin (Module.finrank 𝕜 U),
                (((f i : ℝ) : 𝕜) * ⟪u i, U.starProjection x⟫_𝕜) • u i := by
            conv_lhs => rw [← U.starProjection_add_starProjection_orthogonal x]
            rw [map_add, hCS_orth _ (Uᗮ.starProjection_apply_mem x), add_zero]
            conv_lhs => rw [hxU]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hCS_u i, smul_smul, mul_comm]
          have hsq_apply : ‖(U.cosAngleOperator V * U.sinAngleOperator V) x‖ ^ 2 ≤
              (M * ‖x‖) ^ 2 := by
            rw [happly, norm_sq_sum_of_orthonormal hu]
            have hsum_le : ∑ i : Fin (Module.finrank 𝕜 U),
                ‖(((f i : ℝ) : 𝕜) * ⟪u i, U.starProjection x⟫_𝕜)‖ ^ 2 ≤
                M ^ 2 * ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪u i, U.starProjection x⟫_𝕜‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hci : 0 ≤ f i := mul_nonneg (U.principalCosines_nonneg V i) (Real.sqrt_nonneg _)
              rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hci, mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hci (Finset.le_sup' f (Finset.mem_univ i)) 2) (sq_nonneg _)
            have hU_sq : ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪u i, U.starProjection x⟫_𝕜‖ ^ 2 =
                ‖U.starProjection x‖ ^ 2 := by
              have h1 := norm_sq_sum_of_orthonormal hu (fun i ↦ ⟪u i, U.starProjection x⟫_𝕜)
              rw [← hxU] at h1; exact h1.symm
            calc ∑ i : Fin (Module.finrank 𝕜 U),
                  ‖(((f i : ℝ) : 𝕜) * ⟪u i, U.starProjection x⟫_𝕜)‖ ^ 2
                ≤ M ^ 2 * ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪u i, U.starProjection x⟫_𝕜‖ ^ 2 :=
                    hsum_le
              _ = M ^ 2 * ‖U.starProjection x‖ ^ 2 := by rw [hU_sq]
              _ ≤ M ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le x) 2)
                    (sq_nonneg M)
              _ = (M * ‖x‖) ^ 2 := by ring
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))).1 hsq_apply
        exact hop_le.trans_lt hM_lt
  rw [norm_offDiagBlock_starProjection_eq_norm_cos_mul_sin, hnorm_CS]
  set m := Module.finrank 𝕜 U
  constructor
  · intro h i
    by_cases hi : i < m
    · have hj : m - 1 - i < m := by omega
      have hlt := h ⟨m - 1 - i, hj⟩
      have hsq : U.principalSines V i ^ 2 + U.principalCosines V (m - 1 - i) ^ 2 = 1 :=
        U.principalSines_sq_add_principalCosines_sub_sq V hi
      have hsqrt_eq : √(1 - U.principalCosines V (m - 1 - i) ^ 2) = U.principalSines V i := by
        rw [show 1 - U.principalCosines V (m - 1 - i) ^ 2 = U.principalSines V i ^ 2 by linarith,
          Real.sqrt_sq (U.principalSines_nonneg V i)]
      rw [hsqrt_eq, mul_comm] at hlt
      intro heq
      rw [heq] at hlt hsq
      have hhalf : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      have hcos_eq : U.principalCosines V (m - 1 - i) = √2 / 2 :=
        (sq_eq_sq₀ (U.principalCosines_nonneg V _) (by positivity)).1 (by linarith)
      rw [hcos_eq, ← sq, hhalf] at hlt
      exact lt_irrefl (1 / 2) hlt
    · rw [U.principalSines_of_finrank_le V (not_lt.mp hi)]; exact ne_of_lt (by positivity)
  · intro h i
    have hj : m - 1 - (i : ℕ) < m := by omega
    have hidx : m - 1 - (m - 1 - (i : ℕ)) = (i : ℕ) := by omega
    have hsq := U.principalSines_sq_add_principalCosines_sub_sq V hj
    rw [hidx] at hsq
    have hsqrt_eq : √(1 - U.principalCosines V i ^ 2) =
        U.principalSines V (m - 1 - (i : ℕ)) := by
      rw [show 1 - U.principalCosines V i ^ 2 =
        U.principalSines V (m - 1 - (i : ℕ)) ^ 2 by linarith,
        Real.sqrt_sq (U.principalSines_nonneg V _)]
    rw [hsqrt_eq, mul_comm]
    exact sin_mul_cos_lt_half_of_ne (U.principalSines_nonneg V _) hsq (h _)

/-- In a finite-dimensional inner product space, `U` and `V` avoid a quarter turn
(`U.AvoidsQuarterTurn V`, i.e., no principal angle equals `π / 4`) if and only if
`‖U.offDiagBlock P_V‖ < 1 / 2`. -/
theorem avoidsQuarterTurn_iff_norm_offDiagBlock_lt_half [FiniteDimensional 𝕜 E] :
    U.AvoidsQuarterTurn V ↔ ‖U.offDiagBlock V.starProjection‖ < 1 / 2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [U.avoidsQuarterTurn_iff V]
  exact (norm_offDiagBlock_lt_half_iff U V).symm

end ProjectionDiffAcutenessAndTangents

/-! ### Section 4: Spectral Identification of the Cosine Angle Operator -/

section SpectralCosAngleOperator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E]

private lemma singularValues_cosAngleOperator_eq_cosThetaMap
    (U V : Submodule 𝕜 E) :
    ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E).singularValues =
      ((U.cosThetaMap V : E →L[𝕜] E) : E →ₗ[𝕜] E).singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    U.norm_cosAngleOperator_apply V x, U.cosThetaMap_apply V x]

/-- In a finite-dimensional inner product space, the `i`-th singular value of
`U.cosAngleOperator V` equals `Real.cos (U.ascendingPrincipalAngle V i)`. -/
theorem singularValues_cosAngleOperator_eq_cos_ascendingPrincipalAngle
    (U V : Submodule 𝕜 E) (i : ℕ) :
    ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E).singularValues i =
      Real.cos (U.ascendingPrincipalAngle V i) := by
  have h1 : ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E).singularValues =
      U.principalCosines V := by
    rw [singularValues_cosAngleOperator_eq_cosThetaMap, ← U.principalCosines_def V]
  rw [h1, U.cos_ascendingPrincipalAngle V i]

/-- **Spectral identification of the cosine angle operator**: in a finite-dimensional inner
product space of dimension `n`, the `i`-th sorted eigenvalue of `U.cosAngleOperator V` equals
`Real.cos (U.ascendingPrincipalAngle V i)`. -/
theorem cosAngleOperator_eigenvalue_ascendingAngle
    (U V : Submodule 𝕜 E)
    (hC : ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hC.eigenvalues hn i = Real.cos (U.ascendingPrincipalAngle V i) := by
  let C : E →ₗ[𝕜] E := ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E)
  let eb := hC.eigenvectorBasis hn
  have heig : ∀ k : Fin n,
      (LinearMap.adjoint C ∘ₗ C) (eb k) = ((hC.eigenvalues hn k ^ 2 : ℝ) : 𝕜) • eb k := by
    intro k
    rw [LinearMap.comp_apply, hC.adjoint_eq, hC.apply_eigenvectorBasis hn k,
      map_smul, hC.apply_eigenvectorBasis hn k, smul_smul]
    congr 1; push_cast; ring
  have hnonneg_eig : ∀ k : Fin n, 0 ≤ hC.eigenvalues hn k :=
    fun k ↦ (U.isPositive_cosAngleOperator V).toLinearMap.nonneg_eigenvalues hn k
  have hantitone_sq : Antitone fun k : Fin n ↦ hC.eigenvalues hn k ^ 2 :=
    fun _ b hab ↦ pow_le_pow_left₀ (hnonneg_eig b) (hC.eigenvalues_antitone hn hab) 2
  have hsq_sv : C.singularValues i ^ 2 = hC.eigenvalues hn i ^ 2 :=
    C.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eb hantitone_sq heig i
  have hnonneg_sv : 0 ≤ C.singularValues i := C.singularValues_nonneg i
  have heq : hC.eigenvalues hn i = C.singularValues i :=
    (sq_eq_sq₀ (hnonneg_eig i) hnonneg_sv).1 hsq_sv.symm
  rw [heq]
  exact singularValues_cosAngleOperator_eq_cos_ascendingPrincipalAngle U V i

/-- In a finite-dimensional inner product space of dimension `n`, the `i`-th sorted eigenvalue
of `U.cosAngleOperator V ^ 2` equals `Real.cos (U.ascendingPrincipalAngle V i) ^ 2`. -/
theorem cosAngleOperator_sq_eigenvalue_ascendingAngle
    (U V : Submodule 𝕜 E)
    (hC2 : ((U.cosAngleOperator V ^ 2 : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hC2.eigenvalues hn i = Real.cos (U.ascendingPrincipalAngle V i) ^ 2 := by
  let C2 : E →ₗ[𝕜] E := ((U.cosAngleOperator V ^ 2 : E →L[𝕜] E) : E →ₗ[𝕜] E)
  change hC2.eigenvalues hn i = Real.cos (U.ascendingPrincipalAngle V i) ^ 2
  have hC : ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric :=
    (U.isPositive_cosAngleOperator V).toLinearMap.isSymmetric
  let C : E →ₗ[𝕜] E := ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E)
  have hsv : C.singularValues i = Real.cos (U.ascendingPrincipalAngle V i) :=
    singularValues_cosAngleOperator_eq_cos_ascendingPrincipalAngle U V i
  have hC2_eq : C ∘ₗ LinearMap.adjoint C = C2 := by
    ext x; rw [LinearMap.comp_apply, hC.adjoint_eq]; rfl
  let eb := hC2.eigenvectorBasis hn
  have heig : ∀ k : Fin n,
      (LinearMap.adjoint C ∘ₗ C) (eb k) = ((hC2.eigenvalues hn k : ℝ) : 𝕜) • eb k := by
    intro k
    have hcomm : LinearMap.adjoint C ∘ₗ C = C ∘ₗ LinearMap.adjoint C := by rw [hC.adjoint_eq]
    rw [hcomm, hC2_eq]
    exact hC2.apply_eigenvectorBasis hn k
  have hsq_sv : C.singularValues i ^ 2 = hC2.eigenvalues hn i :=
    C.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eb (hC2.eigenvalues_antitone hn) heig i
  rw [← hsq_sv, hsv]

/-- In a finite-dimensional inner product space, the operator norm of `U.cosAngleOperator V`
equals `Real.cos (U.ascendingPrincipalAngle V 0)`. -/
theorem norm_cosAngleOperator_eq_cos_ascendingPrincipalAngle_zero
    (U V : Submodule 𝕜 E) :
    ‖U.cosAngleOperator V‖ = Real.cos (U.ascendingPrincipalAngle V 0) := by
  let C : E →ₗ[𝕜] E := ((U.cosAngleOperator V : E →L[𝕜] E) : E →ₗ[𝕜] E)
  have hto : LinearMap.toContinuousLinearMap C = U.cosAngleOperator V := by ext x; rfl
  have h1 : ‖U.cosAngleOperator V‖ = C.singularValues 0 := by
    rw [← hto]; exact C.norm_toContinuousLinearMap_eq_singularValues_zero
  rw [h1]
  exact singularValues_cosAngleOperator_eq_cos_ascendingPrincipalAngle U V 0

end SpectralCosAngleOperator

/-! ### Section 5: Friedrichs–Dixmier Inner-Product Cosine Bounds and Sharpness -/

section FriedrichsDixmierBounds

/-- **Dixmier inner-product cosine bound (general Hilbert space)**: for `u ∈ U` and `v ∈ V`,
`‖⟪u, v⟫_𝕜‖ ≤ ‖U.cosAngleOperator V‖ * ‖u‖ * ‖v‖`. -/
theorem dixmier_inner_le_norm_cosAngleOperator {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {u v : E} (hu : u ∈ U) (hv : v ∈ V) :
    ‖⟪u, v⟫_𝕜‖ ≤ ‖U.cosAngleOperator V‖ * ‖u‖ * ‖v‖ := by
  have hinner : ⟪u, v⟫_𝕜 = ⟪V.starProjection (U.starProjection u), v⟫_𝕜 := by
    have hdiff : ⟪v, u - V.starProjection u⟫_𝕜 = 0 := by
      rw [inner_eq_zero_symm]; exact V.starProjection_inner_eq_zero u v hv
    rw [inner_sub_right, sub_eq_zero] at hdiff
    calc ⟪u, v⟫_𝕜 = starRingEnd 𝕜 ⟪v, u⟫_𝕜 := (inner_conj_symm _ _).symm
      _ = starRingEnd 𝕜 ⟪v, V.starProjection u⟫_𝕜 := by rw [hdiff]
      _ = ⟪V.starProjection u, v⟫_𝕜 := inner_conj_symm _ _
      _ = ⟪V.starProjection (U.starProjection u), v⟫_𝕜 := by
        rw [(U.starProjection_eq_self_iff).2 hu]
  rw [hinner]
  calc ‖⟪V.starProjection (U.starProjection u), v⟫_𝕜‖
      ≤ ‖V.starProjection (U.starProjection u)‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = ‖U.cosAngleOperator V u‖ * ‖v‖ := by rw [U.norm_cosAngleOperator_apply V u]
    _ ≤ (‖U.cosAngleOperator V‖ * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ u) (norm_nonneg v)
    _ = ‖U.cosAngleOperator V‖ * ‖u‖ * ‖v‖ := by ring

/-- **Dixmier inner-product cosine bound (finite-dimensional)**: for `u ∈ U` and `v ∈ V`,
`‖⟪u, v⟫_𝕜‖ ≤ Real.cos (U.ascendingPrincipalAngle V 0) * ‖u‖ * ‖v‖`. -/
theorem dixmier_inner_le_cos_ascendingPrincipalAngle_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (U V : Submodule 𝕜 E) {u v : E} (hu : u ∈ U) (hv : v ∈ V) :
    ‖⟪u, v⟫_𝕜‖ ≤ Real.cos (U.ascendingPrincipalAngle V 0) * ‖u‖ * ‖v‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [← norm_cosAngleOperator_eq_cos_ascendingPrincipalAngle_zero U V]
  exact dixmier_inner_le_norm_cosAngleOperator U V hu hv

/-- **Friedrichs reduced-subspace cosine bound**: for `u ∈ U ⊓ (U ⊓ V)ᗮ` and
`v ∈ V ⊓ (U ⊓ V)ᗮ`,
`‖⟪u, v⟫_𝕜‖ ≤ Real.cos (U.ascendingPrincipalAngle V (Module.finrank 𝕜 ↥(U ⊓ V))) * ‖u‖ * ‖v‖`. -/
theorem friedrichs_inner_le_cos_ascendingPrincipalAngle {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (U V : Submodule 𝕜 E) {u v : E}
    (hu : u ∈ U ⊓ (U ⊓ V)ᗮ) (hv : v ∈ V ⊓ (U ⊓ V)ᗮ) :
    ‖⟪u, v⟫_𝕜‖ ≤
      Real.cos (U.ascendingPrincipalAngle V (Module.finrank 𝕜 ↥(U ⊓ V))) * ‖u‖ * ‖v‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨bu, bv, hbu, hU_span, hbv, hV_span, huv⟩ :=
    U.exists_orthonormal_span_inner_eq_principalCosines V
  set k : ℕ := Module.finrank 𝕜 ↥(U ⊓ V)
  have hk_le_n : k ≤ Module.finrank 𝕜 V := Submodule.finrank_mono inf_le_right
  have hu_coord_lt : ∀ i : Fin (Module.finrank 𝕜 U), (i : ℕ) < k → ⟪bu i, u⟫_𝕜 = 0 := by
    intro i hi
    let j : Fin (Module.finrank 𝕜 V) := ⟨i, lt_of_lt_of_le hi hk_le_n⟩
    have hinner1 : ⟪bu i, bv j⟫_𝕜 = 1 := by
      rw [huv i j, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        U.principalCosines_eq_one_of_lt_finrank_inf V hi, RCLike.ofReal_one]
    have hre1 : RCLike.re ⟪bu i, bv j⟫_𝕜 = 1 := by rw [hinner1, RCLike.one_re]
    have hdiff_sq : ‖bu i - bv j‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hbu.norm_eq_one i, hbv.norm_eq_one j, hre1]; norm_num
    have hvec_eq : bu i = bv j :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hmem_inf : bu i ∈ U ⊓ V := Submodule.mem_inf.mpr
      ⟨hU_span ▸ Submodule.subset_span (Set.mem_range_self i),
        hV_span ▸ hvec_eq ▸ Submodule.subset_span (Set.mem_range_self j)⟩
    exact (Submodule.mem_orthogonal (U ⊓ V) u).1 hu.2 (bu i) hmem_inf
  have hu_expand : u = ∑ i : Fin (Module.finrank 𝕜 U), ⟪bu i, u⟫_𝕜 • bu i :=
    ((U.starProjection_eq_self_iff).2 hu.1).symm.trans
      (starProjection_eq_sum_orthonormal hbu hU_span u)
  have hv_expand : v = ∑ j : Fin (Module.finrank 𝕜 V), ⟪bv j, v⟫_𝕜 • bv j :=
    ((V.starProjection_eq_self_iff).2 hv.1).symm.trans
      (starProjection_eq_sum_orthonormal hbv hV_span v)
  let term : Fin (Module.finrank 𝕜 U) → 𝕜 := fun i ↦
    if hi : k ≤ (i : ℕ) ∧ (i : ℕ) < Module.finrank 𝕜 V then
      (U.principalCosines V i : 𝕜) * starRingEnd 𝕜 ⟪bu i, u⟫_𝕜 * ⟪bv ⟨i, hi.2⟩, v⟫_𝕜
    else 0
  have hinner_uv : ⟪u, v⟫_𝕜 = ∑ i : Fin (Module.finrank 𝕜 U), term i := by
    conv_lhs => rw [hu_expand, hv_expand]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    dsimp only [term]
    by_cases hik : (i : ℕ) < k
    · rw [dite_eq_right (fun h ↦ Nat.not_lt.mpr h.1 hik)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [inner_smul_left, hu_coord_lt i hik, map_zero, zero_mul]
    · by_cases hin : (i : ℕ) < Module.finrank 𝕜 V
      · rw [dite_eq_left ⟨Nat.not_lt.mp hik, hin⟩]
        let j₀ : Fin (Module.finrank 𝕜 V) := ⟨i, hin⟩
        refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hm ↦ ?_)).trans ?_
        · rw [inner_smul_left, inner_smul_right, huv i j,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hj (Fin.ext h.symm))), mul_zero, mul_zero]
        · exact False.elim (hm (Finset.mem_univ _))
        · rw [inner_smul_left, inner_smul_right, huv i j₀,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]; ring
      · rw [dite_eq_right (fun h ↦ hin h.2)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hin (h ▸ j.isLt)
        rw [inner_smul_left, inner_smul_right, huv i j,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), mul_zero, mul_zero]
  set c : ℝ := U.principalCosines V k
  have hc_nonneg : 0 ≤ c := U.principalCosines_nonneg V k
  let w : Fin (Module.finrank 𝕜 U) → ℝ := fun i ↦
    if hi : (i : ℕ) < Module.finrank 𝕜 V then ‖⟪bv ⟨i, hi⟩, v⟫_𝕜‖ else 0
  have hnorm_le_sum : ‖⟪u, v⟫_𝕜‖ ≤ c * ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bu i, u⟫_𝕜‖ * w i := by
    rw [hinner_uv]
    calc ‖∑ i : Fin (Module.finrank 𝕜 U), term i‖
        ≤ ∑ i : Fin (Module.finrank 𝕜 U), ‖term i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (Module.finrank 𝕜 U), c * (‖⟪bu i, u⟫_𝕜‖ * w i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            dsimp only [term, w]
            by_cases hkn : k ≤ (i : ℕ) ∧ (i : ℕ) < Module.finrank 𝕜 V
            · rw [dite_eq_left hkn, dite_eq_left hkn.2, norm_mul, norm_mul, RCLike.norm_ofReal,
                abs_of_nonneg (U.principalCosines_nonneg V i), RCLike.norm_conj, mul_assoc]
              exact mul_le_mul_of_nonneg_right (U.principalCosines_antitone V hkn.1)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            · rw [dite_eq_right hkn, norm_zero]
              by_cases hn : (i : ℕ) < Module.finrank 𝕜 V
              · rw [dite_eq_left hn]
                exact mul_nonneg hc_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              · rw [dite_eq_right hn, mul_zero, mul_zero]
      _ = c * ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bu i, u⟫_𝕜‖ * w i :=
            (Finset.mul_sum _ _ _).symm
  have hCS_sum : ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bu i, u⟫_𝕜‖ * w i ≤ ‖u‖ * ‖v‖ := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (Module.finrank 𝕜 U)))
      (fun i ↦ ‖⟪bu i, u⟫_𝕜‖) w
    have hu_sq : ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bu i, u⟫_𝕜‖ ^ 2 = ‖u‖ ^ 2 := by
      have hsq := norm_sq_sum_of_orthonormal hbu (fun i ↦ ⟪bu i, u⟫_𝕜)
      rw [← hu_expand] at hsq; exact hsq.symm
    have hv_sq_le : ∑ i : Fin (Module.finrank 𝕜 U), w i ^ 2 ≤ ‖v‖ ^ 2 := by
      have hv_eq : ∑ j : Fin (Module.finrank 𝕜 V), ‖⟪bv j, v⟫_𝕜‖ ^ 2 = ‖v‖ ^ 2 := by
        have hsq := norm_sq_sum_of_orthonormal hbv (fun j ↦ ⟪bv j, v⟫_𝕜)
        rw [← hv_expand] at hsq; exact hsq.symm
      by_cases hUV : Module.finrank 𝕜 U ≤ Module.finrank 𝕜 V
      · have hw_eq : ∑ i : Fin (Module.finrank 𝕜 U), w i ^ 2 =
            ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bv (Fin.castLE hUV i), v⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w]; rw [dite_eq_left (lt_of_lt_of_le i.isLt hUV)]; rfl
        have hmap : ∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bv (Fin.castLE hUV i), v⟫_𝕜‖ ^ 2 =
            ∑ j ∈ Finset.univ.map (Fin.castLEEmb hUV), ‖⟪bv j, v⟫_𝕜‖ ^ 2 := by
          rw [Finset.sum_map]; rfl
        rw [hw_eq, hmap, ← hv_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      · have hVU : Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U := le_of_not_ge hUV
        let s : Finset (Fin (Module.finrank 𝕜 U)) := Finset.univ.map (Fin.castLEEmb hVU)
        have hsum_s : ∑ i : Fin (Module.finrank 𝕜 U), w i ^ 2 = ∑ i ∈ s, w i ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_).symm
          have hnot : ¬(i : ℕ) < Module.finrank 𝕜 V := fun hi ↦
            his (Finset.mem_map.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
          dsimp only [w]; rw [dite_eq_right hnot, zero_pow two_ne_zero]
        have hs_eq : ∑ i ∈ s, w i ^ 2 =
            ∑ j : Fin (Module.finrank 𝕜 V), ‖⟪bv j, v⟫_𝕜‖ ^ 2 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_lt : ((Fin.castLEEmb hVU j : Fin (Module.finrank 𝕜 U)) : ℕ) <
              Module.finrank 𝕜 V := j.isLt
          dsimp only [w]; rw [dite_eq_left hj_lt]; rfl
        exact (hsum_s.trans hs_eq).trans_le hv_eq.le
    have hsqrt_u : √(∑ i : Fin (Module.finrank 𝕜 U), ‖⟪bu i, u⟫_𝕜‖ ^ 2) = ‖u‖ := by
      rw [hu_sq, Real.sqrt_sq (norm_nonneg u)]
    have hsqrt_v : √(∑ i : Fin (Module.finrank 𝕜 U), w i ^ 2) ≤ ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v)]; exact Real.sqrt_le_sqrt hv_sq_le
    rw [hsqrt_u] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_v (norm_nonneg u))
  rw [U.cos_ascendingPrincipalAngle V k, mul_assoc]
  exact hnorm_le_sum.trans (mul_le_mul_of_nonneg_left hCS_sum hc_nonneg)

/-- **Sharpness of the Dixmier cosine bound**: whenever `U ≠ ⊥` and `V ≠ ⊥` in a
finite-dimensional inner product space, there exist unit vectors `u ∈ U` and `v ∈ V`
achieving `‖⟪u, v⟫_𝕜‖ = Real.cos (U.ascendingPrincipalAngle V 0)`. -/
theorem exists_unit_inner_eq_cos_ascendingPrincipalAngle_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (U V : Submodule 𝕜 E) (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    ∃ u ∈ U, ∃ v ∈ V,
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖⟪u, v⟫_𝕜‖ = Real.cos (U.ascendingPrincipalAngle V 0) := by
  obtain ⟨bu, bv, hbu, hU_span, hbv, hV_span, huv⟩ :=
    U.exists_orthonormal_span_inner_eq_principalCosines V
  have hm_pos : 0 < Module.finrank 𝕜 U :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU)
  have hn_pos : 0 < Module.finrank 𝕜 V :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV)
  let i₀ : Fin (Module.finrank 𝕜 U) := ⟨0, hm_pos⟩
  let j₀ : Fin (Module.finrank 𝕜 V) := ⟨0, hn_pos⟩
  refine ⟨bu i₀, ?_, bv j₀, ?_, hbu.norm_eq_one i₀, hbv.norm_eq_one j₀, ?_⟩
  · rw [← hU_span]; exact Submodule.subset_span (Set.mem_range_self i₀)
  · rw [← hV_span]; exact Submodule.subset_span (Set.mem_range_self j₀)
  · rw [huv i₀ j₀, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), RCLike.norm_ofReal,
      abs_of_nonneg (U.principalCosines_nonneg V 0), U.cos_ascendingPrincipalAngle V 0]

end FriedrichsDixmierBounds

/-! ### Section 6: Concrete Finite-Dimensional Witnesses -/

section ConcreteWitnesses

/-- Concrete non-vacuity witness in `EuclideanSpace 𝕜 (Fin 2)`: the lines `U = 𝕜 ∙ e₀` and
`V = 𝕜 ∙ (e₀ + e₁)` are acute (`U.IsAcute V`), satisfy
`max ‖P_{Vᗮ} P_U‖ ‖P_{Uᗮ} P_V‖ = √2 / 2 < 1`, have `‖P_U - P_V‖ = √2 / 2`, and attain the
critical quarter-turn value `‖U.offDiagBlock P_V‖ = 1 / 2` (so `¬U.AvoidsQuarterTurn V`). -/
theorem acute_finTwo_quarterTurn_witness (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
    let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀}
    let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀ + e₁}
    U.IsAcute V ∧
      max ‖Vᗮ.starProjection ∘L U.starProjection‖
        ‖Uᗮ.starProjection ∘L V.starProjection‖ = √2 / 2 ∧
      ‖U.starProjection - V.starProjection‖ = √2 / 2 ∧
      ‖U.offDiagBlock V.starProjection‖ = 1 / 2 ∧
      ¬U.AvoidsQuarterTurn V := by
  dsimp only
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
  let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀}
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀ + e₁}
  have hmax : U.maxPrincipalAngle V = Real.pi / 4 :=
    (Submodule.maxPrincipalAngle_finTwo_pi_div_four_witness 𝕜).1
  have hgap : U.projectionGap V = √2 / 2 := by
    rw [← U.sin_maxPrincipalAngle V, hmax, Real.sin_pi_div_four]
  have hdiff : ‖U.starProjection - V.starProjection‖ = √2 / 2 := by
    rw [← U.projectionGap_def V, hgap]
  have hcross : max ‖Vᗮ.starProjection ∘L U.starProjection‖
      ‖Uᗮ.starProjection ∘L V.starProjection‖ = √2 / 2 := by
    rw [← U.directedProjectionGap_def V, ← V.directedProjectionGap_def U,
      ← U.projectionGap_eq_max V, hgap]
  have hacute : U.IsAcute V := by
    rw [isAcute_iff_norm_projectionDiff_lt_one, hdiff]
    have hlt2 : √2 < 2 := (sq_lt_sq₀ (Real.sqrt_nonneg 2) zero_le_two).1
      (by rw [Real.sq_sqrt zero_le_two]; norm_num)
    linarith
  have he0 : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hdimU : Module.finrank 𝕜 U = 1 := finrank_span_singleton fun h0 ↦ by
    rw [h0, norm_zero] at he0; exact zero_ne_one he0
  have hdimV : Module.finrank 𝕜 V = 1 := finrank_span_singleton fun h0 ↦ by
    have he1 : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
    have horth : ⟪e₀, e₁⟫_𝕜 = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.single]
    have hmul := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ horth
    rw [h0, norm_zero, he0, he1] at hmul; norm_num at hmul
  have hnot_qt : ¬U.AvoidsQuarterTurn V := by
    rw [U.avoidsQuarterTurn_iff_principalAngles V, not_forall]
    refine ⟨0, ?_⟩
    rw [← U.maxPrincipalAngle_eq_principalAngles_zero V (hdimU.trans hdimV.symm), hmax, not_not]
  have hoff : ‖U.offDiagBlock V.starProjection‖ = 1 / 2 := by
    refine le_antisymm (norm_offDiagBlock_starProjection_le_half U V) ?_
    by_contra! hlt
    exact hnot_qt ((avoidsQuarterTurn_iff_norm_offDiagBlock_lt_half U V).2 hlt)
  exact ⟨hacute, hcross, hdiff, hoff, hnot_qt⟩

/-- Concrete non-vacuity witness in `EuclideanSpace 𝕜 (Fin 2)` for non-acute orthogonal lines
`U = 𝕜 ∙ e₀` and `V = 𝕜 ∙ e₁`: `¬U.IsAcute V`, `‖P_U - P_V‖ = 1`,
`max ‖P_{Vᗮ} P_U‖ ‖P_{Uᗮ} P_V‖ = 1`, and `‖U.offDiagBlock P_V‖ = 0`. -/
theorem nonAcute_finTwo_orthogonal_witness (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
    let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀}
    let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₁}
    ¬U.IsAcute V ∧
      ‖U.starProjection - V.starProjection‖ = 1 ∧
      max ‖Vᗮ.starProjection ∘L U.starProjection‖
        ‖Uᗮ.starProjection ∘L V.starProjection‖ = 1 ∧
      ‖U.offDiagBlock V.starProjection‖ = 0 := by
  dsimp only
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
  let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₀}
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e₁}
  have hgap : U.projectionGap V = 1 := by
    rw [← U.sin_maxPrincipalAngle V, Submodule.maxPrincipalAngle_finTwo_pi_div_two_witness 𝕜,
      Real.sin_pi_div_two]
  have hdiff : ‖U.starProjection - V.starProjection‖ = 1 := by
    rw [← U.projectionGap_def V, hgap]
  have hcross : max ‖Vᗮ.starProjection ∘L U.starProjection‖
      ‖Uᗮ.starProjection ∘L V.starProjection‖ = 1 := by
    rw [← U.directedProjectionGap_def V, ← V.directedProjectionGap_def U,
      ← U.projectionGap_eq_max V, hgap]
  have hnot_acute : ¬U.IsAcute V := by
    rw [isAcute_iff_norm_projectionDiff_lt_one, hdiff]; exact lt_irrefl 1
  have horth_UV : U ⟂ V := Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy ↦ by
    rcases Submodule.mem_span_singleton.1 hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.1 hy with ⟨b, rfl⟩
    have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.single]
    rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
  have hoff_zero : ‖U.offDiagBlock V.starProjection‖ = 0 := by
    have hcomm : Commute U.starProjection V.starProjection := by
      rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        horth_UV.starProjection_comp_starProjection,
        horth_UV.symm.starProjection_comp_starProjection]
    rw [U.offDiagBlock_eq_zero_iff.2 hcomm, norm_zero]
  exact ⟨hnot_acute, hdiff, hcross, hoff_zero⟩

end ConcreteWitnesses

end Analysis.PrincipalAngleInterop
