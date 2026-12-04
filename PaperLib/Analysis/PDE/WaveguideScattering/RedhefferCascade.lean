module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Two-Port Waveguide Block Scattering and the Redheffer Star Product

Heterogeneous loop resolvent symmetry and intertwining formulas, transparent two-port scattering
operators, the Redheffer star product of two-port `L²` block scattering operators, unique internal
junction wave amplitudes, passivity/isometry/adjoint/unitary closure, and associativity of
multi-segment waveguide cascades.

## Main declarations

* `PaperLib.ContinuousLinearMap.inverse_one_sub_comp_eq`,
  `PaperLib.ContinuousLinearMap.comp_inverse_one_sub_comp`,
  `PaperLib.ContinuousLinearMap.inverse_one_sub_comp_comp`: generalized inverse formula and
  intertwining identities for heterogeneous loop operators `1 - A ∘L B` and `1 - B ∘L A`
  (complementing `ContinuousLinearMap.isUnit_one_sub_comp_comm`).
* `PaperLib.ContinuousLinearMap.isUnit_one_sub_blockEntry22_comp_blockEntry11`,
  `PaperLib.ContinuousLinearMap.isUnit_one_sub_blockEntry11_comp_blockEntry22`,
  `PaperLib.ContinuousLinearMap.one_mem_unitary_and_not_isUnit_loop`: sub-unitary reflection Neumann
  sufficiency and resonant Fabry-Pérot cavity obstruction on nontrivial Hilbert spaces.
* `PaperLib.ContinuousLinearMap.transparentScattering`,
  `PaperLib.ContinuousLinearMap.redhefferStar`: reflectionless swap scattering operator
  `[[0, I], [I, 0]]` and the Redheffer star product `S₁ ⋆ S₂`.
* `PaperLib.ContinuousLinearMap.internalRightWave`,
  `PaperLib.ContinuousLinearMap.internalLeftWave`,
  `PaperLib.ContinuousLinearMap.internalRightWave_spec`,
  `PaperLib.ContinuousLinearMap.internalLeftWave_spec`,
  `PaperLib.ContinuousLinearMap.redhefferStar_apply_of_coupled`,
  `PaperLib.ContinuousLinearMap.existsUnique_internalJunction_and_redhefferStar`: transparent
  identity laws and unique internal junction wave characterization.
* `PaperLib.ContinuousLinearMap.opNorm_redhefferStar_le_one`,
  `PaperLib.ContinuousLinearMap.isometry_redhefferStar`,
  `PaperLib.ContinuousLinearMap.isUnit_one_sub_adjoint_loop`,
  `PaperLib.ContinuousLinearMap.adjoint_redhefferStar`,
  `PaperLib.ContinuousLinearMap.redhefferStar_mem_unitary`,
  `PaperLib.ContinuousLinearMap.redhefferStar_assoc`: contraction, isometry, adjoint, unitary
  closure, and associativity of Redheffer cascades.
-/

public section
noncomputable section

open _root_.ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

section LoopResolvent
variable {𝕜 E F : Type*} [Ring 𝕜]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]

/-- When `1 - A ∘L B` is invertible on `E`, the dual loop operator `1 - B ∘L A` on `F` has inverse
`1 + B ∘L Ring.inverse (1 - A ∘L B) ∘L A`. -/
theorem inverse_one_sub_comp_eq {A : F →L[𝕜] E} {B : E →L[𝕜] F}
    (h : IsUnit (1 - A ∘L B)) :
    Ring.inverse (1 - B ∘L A) = 1 + B ∘L Ring.inverse (1 - A ∘L B) ∘L A := by
  have hBA : IsUnit (1 - B ∘L A) := (isUnit_one_sub_comp_comm A B).mp h
  obtain ⟨uBA, huBA⟩ := hBA
  have hmul : (1 - B ∘L A) * (1 + B ∘L Ring.inverse (1 - A ∘L B) ∘L A) = 1 := by
    have hR : (1 - A ∘L B) * Ring.inverse (1 - A ∘L B) = 1 := Ring.mul_inverse_cancel _ h
    ext x
    have hx := congrArg B (DFunLike.congr_fun hR (A x))
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, comp_apply, map_add,
      map_sub] at hx ⊢
    exact sub_eq_zero.mp (.trans (by abel) (sub_eq_zero.mpr hx))
  rw [← huBA, Ring.inverse_unit uBA]
  calc
    (↑uBA⁻¹ : F →L[𝕜] F)
        = (↑uBA⁻¹ : F →L[𝕜] F) * ((1 - B ∘L A) * (1 + B ∘L Ring.inverse (1 - A ∘L B) ∘L A)) := by
          rw [hmul, mul_one]
    _ = ((↑uBA⁻¹ : F →L[𝕜] F) * ↑uBA) * (1 + B ∘L Ring.inverse (1 - A ∘L B) ∘L A) := by
          rw [huBA, mul_assoc]
    _ = 1 + B ∘L Ring.inverse (1 - A ∘L B) ∘L A := by rw [uBA.inv_mul, one_mul]

/-- Left intertwining identity `B ∘L (1 - A ∘L B)⁻¹ = (1 - B ∘L A)⁻¹ ∘L B` for heterogeneous loop
resolvents. -/
theorem comp_inverse_one_sub_comp {A : F →L[𝕜] E} {B : E →L[𝕜] F}
    (h : IsUnit (1 - A ∘L B)) :
    B ∘L Ring.inverse (1 - A ∘L B) = Ring.inverse (1 - B ∘L A) ∘L B := by
  rw [inverse_one_sub_comp_eq h]
  have hL : Ring.inverse (1 - A ∘L B) * (1 - A ∘L B) = 1 := Ring.inverse_mul_cancel _ h
  ext x
  have hx := congrArg B (DFunLike.congr_fun hL x)
  simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, comp_apply, map_sub]
    at hx ⊢
  exact sub_eq_zero.mp (.trans (by abel) (sub_eq_zero.mpr hx))

/-- Right intertwining identity `(1 - A ∘L B)⁻¹ ∘L A = A ∘L (1 - B ∘L A)⁻¹` for heterogeneous loop
resolvents. -/
theorem inverse_one_sub_comp_comp {A : F →L[𝕜] E} {B : E →L[𝕜] F}
    (h : IsUnit (1 - A ∘L B)) :
    Ring.inverse (1 - A ∘L B) ∘L A = A ∘L Ring.inverse (1 - B ∘L A) :=
  (comp_inverse_one_sub_comp ((isUnit_one_sub_comp_comm A B).mp h)).symm

end LoopResolvent

section SubUnitaryLoop
variable {𝕜 H₁ H₂ H₃ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup H₁] [NormedAddCommGroup H₂] [SeminormedAddCommGroup H₃]
  [NormedSpace 𝕜 H₁] [NormedSpace 𝕜 H₂] [NormedSpace 𝕜 H₃] [CompleteSpace H₂]

/-- Sub-unitary reflection sufficiency (left loop): if `‖S₁‖ ≤ 1`, `‖S₂‖ ≤ 1`, and either internal
reflection block has operator norm strictly below `1`, then `1 - S₁.blockEntry22 ∘L S₂.blockEntry11`
is invertible on the complete space `H₂`. -/
theorem isUnit_one_sub_blockEntry22_comp_blockEntry11
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1)
    (hStrict : ‖S₁.blockEntry22‖ < 1 ∨ ‖S₂.blockEntry11‖ < 1) :
    IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) := by
  have h22 : ‖S₁.blockEntry22‖ ≤ 1 := (opNorm_blockEntry22_le S₁).trans hS₁
  have h11 : ‖S₂.blockEntry11‖ ≤ 1 := (opNorm_blockEntry11_le S₂).trans hS₂
  have hprod : ‖S₁.blockEntry22 ∘L S₂.blockEntry11‖ < 1 := by
    refine (opNorm_comp_le S₁.blockEntry22 S₂.blockEntry11).trans_lt ?_
    rcases hStrict with hlt | hlt
    · nlinarith [norm_nonneg S₁.blockEntry22, norm_nonneg S₂.blockEntry11]
    · nlinarith [norm_nonneg S₁.blockEntry22, norm_nonneg S₂.blockEntry11]
  exact isUnit_one_sub_of_norm_lt_one hprod

/-- Sub-unitary reflection sufficiency (right loop): if `‖S₁‖ ≤ 1`, `‖S₂‖ ≤ 1`, and either internal
reflection block has operator norm strictly below `1`, then `1 - S₂.blockEntry11 ∘L S₁.blockEntry22`
is invertible on the complete space `H₂`. -/
theorem isUnit_one_sub_blockEntry11_comp_blockEntry22
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1)
    (hStrict : ‖S₁.blockEntry22‖ < 1 ∨ ‖S₂.blockEntry11‖ < 1) :
    IsUnit (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) :=
  (isUnit_one_sub_comp_comm S₁.blockEntry22 S₂.blockEntry11).mp
    (isUnit_one_sub_blockEntry22_comp_blockEntry11 hS₁ hS₂ hStrict)

/-- Combined sub-unitary reflection sufficiency: under `‖S₁‖ ≤ 1`, `‖S₂‖ ≤ 1`, and
`‖S₁.blockEntry22‖ < 1 ∨ ‖S₂.blockEntry11‖ < 1`, both internal loop operators are invertible. -/
theorem isUnit_one_sub_blockEntry22_and_blockEntry11
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hS₁ : ‖S₁‖ ≤ 1) (hS₂ : ‖S₂‖ ≤ 1)
    (hStrict : ‖S₁.blockEntry22‖ < 1 ∨ ‖S₂.blockEntry11‖ < 1) :
    IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∧
      IsUnit (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) :=
  ⟨isUnit_one_sub_blockEntry22_comp_blockEntry11 hS₁ hS₂ hStrict,
    isUnit_one_sub_blockEntry11_comp_blockEntry22 hS₁ hS₂ hStrict⟩

end SubUnitaryLoop

section CavityResonance
variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Resonant Fabry-Pérot cavity obstruction on any nontrivial inner product space `H`: the
total-reflection operators `S₁ = S₂ = 1` have operator norm `1`, yet their internal loop operator
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11 = 0` is not invertible. -/
theorem not_isUnit_one_sub_one_loop [Nontrivial H] :
    let S₁ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := 1
    let S₂ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := 1
    ‖S₁‖ = 1 ∧ ‖S₂‖ = 1 ∧ ¬ IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) := by
  refine ⟨norm_one, norm_one, ?_⟩
  have h0 : (1 : H →L[𝕜] H) - (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)).blockEntry22 ∘L
      (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)).blockEntry11 = 0 := by
    rw [← blockOp_one, blockEntry22_blockOp, blockEntry11_blockOp]
    ext x; simp
  rw [h0]
  exact not_isUnit_zero

/-- Unitary Fabry-Pérot cavity obstruction on any nontrivial complete Hilbert space `H`: the
total-reflection operators `S₁ = S₂ = 1` are unitary of operator norm `1`, yet their internal loop
operator `1 - S₁.blockEntry22 ∘L S₂.blockEntry11` is not invertible. -/
theorem one_mem_unitary_and_not_isUnit_loop [CompleteSpace H] [Nontrivial H] :
    let S₁ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := 1
    let S₂ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) := 1
    ‖S₁‖ = 1 ∧ ‖S₂‖ = 1 ∧ S₁ ∈ unitary _ ∧ S₂ ∈ unitary _ ∧
      ¬ IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) := by
  obtain ⟨h1, h2, hnot⟩ := not_isUnit_one_sub_one_loop 𝕜 H
  exact ⟨h1, h2, Submonoid.one_mem _, Submonoid.one_mem _, hnot⟩

end CavityResonance

section TransparentScattering
variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The reflectionless swap (transparent) two-port scattering operator `[[0, I], [I, 0]]` on
`WithLp 2 (H × H)`. -/
@[expose] def transparentScattering : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp 0 (.id 𝕜 H) (.id 𝕜 H) 0

/-- Definitional `2 × 2` block representation of `transparentScattering`. -/
theorem transparentScattering_def :
    transparentScattering 𝕜 H = blockOp 0 (.id 𝕜 H) (.id 𝕜 H) 0 := rfl

/-- Pointwise action of `transparentScattering` swaps the two components of `WithLp.toLp 2 x`. -/
@[simp, grind =]
theorem transparentScattering_apply (x : H × H) :
    transparentScattering 𝕜 H (WithLp.toLp 2 x) = WithLp.toLp 2 (x.2, x.1) :=
  WithLp.ofLp_injective 2 <| Prod.ext (zero_add x.2) (add_zero x.1)

/-- First component of `transparentScattering 𝕜 H w`. -/
@[simp, grind =]
theorem fst_transparentScattering_apply (w : WithLp 2 (H × H)) :
    (transparentScattering 𝕜 H w).fst = w.snd :=
  zero_add w.snd

/-- Second component of `transparentScattering 𝕜 H w`. -/
@[simp, grind =]
theorem snd_transparentScattering_apply (w : WithLp 2 (H × H)) :
    (transparentScattering 𝕜 H w).snd = w.fst :=
  add_zero w.fst

/-- Top-left `(1, 1)` block entry of `transparentScattering`. -/
@[simp, grind =]
theorem blockEntry11_transparentScattering :
    (transparentScattering 𝕜 H).blockEntry11 = 0 :=
  blockEntry11_blockOp _ _ _ _

/-- Top-right `(1, 2)` block entry of `transparentScattering`. -/
@[simp, grind =]
theorem blockEntry12_transparentScattering :
    (transparentScattering 𝕜 H).blockEntry12 = .id 𝕜 H :=
  blockEntry12_blockOp _ _ _ _

/-- Bottom-left `(2, 1)` block entry of `transparentScattering`. -/
@[simp, grind =]
theorem blockEntry21_transparentScattering :
    (transparentScattering 𝕜 H).blockEntry21 = .id 𝕜 H :=
  blockEntry21_blockOp _ _ _ _

/-- Bottom-right `(2, 2)` block entry of `transparentScattering`. -/
@[simp, grind =]
theorem blockEntry22_transparentScattering :
    (transparentScattering 𝕜 H).blockEntry22 = 0 :=
  blockEntry22_blockOp _ _ _ _

/-- On a complete Hilbert space, `transparentScattering` is self-adjoint. -/
@[simp]
theorem adjoint_transparentScattering [CompleteSpace H] :
    (transparentScattering 𝕜 H).adjoint = transparentScattering 𝕜 H := by
  rw [transparentScattering_def, adjoint_blockOp, map_zero, adjoint_id]

/-- `transparentScattering` is an involution under operator composition. -/
@[simp]
theorem transparentScattering_comp_self :
    transparentScattering 𝕜 H ∘L transparentScattering 𝕜 H = .id 𝕜 (WithLp 2 (H × H)) := by
  rw [transparentScattering_def, blockOp_comp_blockOp]
  simp

/-- `transparentScattering` preserves the `L²` direct-sum norm. -/
theorem isometry_transparentScattering : Isometry (transparentScattering 𝕜 H) := by
  refine (AddMonoidHomClass.isometry_iff_norm (transparentScattering 𝕜 H)).mpr fun w ↦ ?_
  have hsq : ‖transparentScattering 𝕜 H w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      fst_transparentScattering_apply, snd_transparentScattering_apply, add_comm]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- On a complete Hilbert space, `transparentScattering` is unitary. -/
theorem transparentScattering_mem_unitary [CompleteSpace H] :
    transparentScattering 𝕜 H ∈ unitary (WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) := by
  rw [Unitary.mem_iff, star_eq_adjoint, adjoint_transparentScattering]
  exact ⟨transparentScattering_comp_self 𝕜 H, transparentScattering_comp_self 𝕜 H⟩

end TransparentScattering

section RedhefferStar
variable {𝕜 H₁ H₂ H₃ H₄ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace 𝕜 H₄]

/-- The Redheffer star product `S₁ ⋆ S₂ : WithLp 2 (H₁ × H₃) →L[𝕜] WithLp 2 (H₁ × H₃)` of two-port
block scattering operators `S₁` on `H₁ ⊕₂ H₂` and `S₂` on `H₂ ⊕₂ H₃`, expressed via generalized
inverses `Ring.inverse` of the internal multiple-reflection loop operators
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11` and `1 - S₂.blockEntry11 ∘L S₁.blockEntry22`. -/
@[expose] def redhefferStar (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) :
    WithLp 2 (H₁ × H₃) →L[𝕜] WithLp 2 (H₁ × H₃) :=
  blockOp
    (S₁.blockEntry11 + S₁.blockEntry12 ∘L S₂.blockEntry11 ∘L
      Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∘L S₁.blockEntry21)
    (S₁.blockEntry12 ∘L
      Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) ∘L S₂.blockEntry12)
    (S₂.blockEntry21 ∘L
      Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∘L S₁.blockEntry21)
    (S₂.blockEntry22 + S₂.blockEntry21 ∘L S₁.blockEntry22 ∘L
      Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) ∘L S₂.blockEntry12)

/-- Definitional `2 × 2` block formula for `redhefferStar`. -/
theorem redhefferStar_def (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) :
    redhefferStar S₁ S₂ =
      blockOp
        (S₁.blockEntry11 + S₁.blockEntry12 ∘L S₂.blockEntry11 ∘L
          Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∘L S₁.blockEntry21)
        (S₁.blockEntry12 ∘L
          Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) ∘L S₂.blockEntry12)
        (S₂.blockEntry21 ∘L
          Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∘L S₁.blockEntry21)
        (S₂.blockEntry22 + S₂.blockEntry21 ∘L S₁.blockEntry22 ∘L
          Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) ∘L S₂.blockEntry12) := rfl

/-- Top-left `(1, 1)` block entry of `redhefferStar S₁ S₂`. -/
@[simp, grind =]
theorem blockEntry11_redhefferStar (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) :
    (redhefferStar S₁ S₂).blockEntry11 =
      S₁.blockEntry11 + S₁.blockEntry12 ∘L S₂.blockEntry11 ∘L
        Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∘L S₁.blockEntry21 :=
  blockEntry11_blockOp _ _ _ _

/-- Top-right `(1, 2)` block entry of `redhefferStar S₁ S₂`. -/
@[simp, grind =]
theorem blockEntry12_redhefferStar (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) :
    (redhefferStar S₁ S₂).blockEntry12 =
      S₁.blockEntry12 ∘L
        Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) ∘L S₂.blockEntry12 :=
  blockEntry12_blockOp _ _ _ _

/-- Bottom-left `(2, 1)` block entry of `redhefferStar S₁ S₂`. -/
@[simp, grind =]
theorem blockEntry21_redhefferStar (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) :
    (redhefferStar S₁ S₂).blockEntry21 =
      S₂.blockEntry21 ∘L
        Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) ∘L S₁.blockEntry21 :=
  blockEntry21_blockOp _ _ _ _

/-- Bottom-right `(2, 2)` block entry of `redhefferStar S₁ S₂`. -/
@[simp, grind =]
theorem blockEntry22_redhefferStar (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) :
    (redhefferStar S₁ S₂).blockEntry22 =
      S₂.blockEntry22 + S₂.blockEntry21 ∘L S₁.blockEntry22 ∘L
        Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) ∘L S₂.blockEntry12 :=
  blockEntry22_blockOp _ _ _ _

/-- Left identity law: `transparentScattering 𝕜 H₁` is a left unit for `redhefferStar`. -/
@[simp]
theorem transparentScattering_redhefferStar
    (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    redhefferStar (transparentScattering 𝕜 H₁) S = S := by
  rw [redhefferStar_def, blockEntry11_transparentScattering, blockEntry12_transparentScattering,
    blockEntry21_transparentScattering, blockEntry22_transparentScattering]
  simp only [zero_comp, comp_zero, sub_zero, Ring.inverse_one]
  simp only [one_def, id_comp, comp_id, zero_add, add_zero, blockOp_blockEntries]

/-- Right identity law: `transparentScattering 𝕜 H₂` is a right unit for `redhefferStar`. -/
@[simp]
theorem redhefferStar_transparentScattering
    (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    redhefferStar S (transparentScattering 𝕜 H₂) = S := by
  rw [redhefferStar_def, blockEntry11_transparentScattering, blockEntry12_transparentScattering,
    blockEntry21_transparentScattering, blockEntry22_transparentScattering]
  simp only [zero_comp, comp_zero, sub_zero, Ring.inverse_one]
  simp only [one_def, id_comp, comp_id, zero_add, add_zero, blockOp_blockEntries]

/-- Internal rightward junction wave amplitude `b₁ ∈ H₂` excited inside the `S₁`–`S₂` interface by
external incoming amplitudes `(a₁, b₃) ∈ H₁ × H₃`. -/
@[expose] def internalRightWave (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) (a₁ : H₁) (b₃ : H₃) : H₂ :=
  Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)
    (S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃))

/-- Internal leftward junction wave amplitude `a₂ ∈ H₂` excited inside the `S₁`–`S₂` interface by
external incoming amplitudes `(a₁, b₃) ∈ H₁ × H₃`. -/
@[expose] def internalLeftWave (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) (a₁ : H₁) (b₃ : H₃) : H₂ :=
  S₂.blockEntry11 (internalRightWave S₁ S₂ a₁ b₃) + S₂.blockEntry12 b₃

/-- Definitional formula for `internalRightWave`. -/
theorem internalRightWave_def (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) (a₁ : H₁) (b₃ : H₃) :
    internalRightWave S₁ S₂ a₁ b₃ =
      Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)
        (S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃)) := rfl

/-- Definitional formula for `internalLeftWave`. -/
theorem internalLeftWave_def (S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)) (a₁ : H₁) (b₃ : H₃) :
    internalLeftWave S₁ S₂ a₁ b₃ =
      S₂.blockEntry11 (internalRightWave S₁ S₂ a₁ b₃) + S₂.blockEntry12 b₃ := rfl

private lemma block_apply_pair {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) (x₁ : E₁) (x₂ : E₂) :
    M (WithLp.toLp 2 (x₁, x₂)) =
      WithLp.toLp 2 (M.blockEntry11 x₁ + M.blockEntry12 x₂,
        M.blockEntry21 x₁ + M.blockEntry22 x₂) := by
  conv_lhs => rw [← blockOp_blockEntries M]
  rfl

private lemma internalLeftWave_eq_of_isUnit
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) (a₁ : H₁) (b₃ : H₃) :
    internalLeftWave S₁ S₂ a₁ b₃ =
      S₂.blockEntry11 (Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)
        (S₁.blockEntry21 a₁)) +
      Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) (S₂.blockEntry12 b₃) := by
  rw [internalLeftWave_def, internalRightWave_def, map_add, map_add, inverse_one_sub_comp_eq hLoop]
  simp only [add_apply, one_apply_eq_self, comp_apply]
  abel

private lemma internalRightWave_eq_of_isUnit
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) (a₁ : H₁) (b₃ : H₃) :
    internalRightWave S₁ S₂ a₁ b₃ =
      Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) (S₁.blockEntry21 a₁) +
      S₁.blockEntry22 (Ring.inverse (1 - S₂.blockEntry11 ∘L S₁.blockEntry22)
        (S₂.blockEntry12 b₃)) := by
  have hcomm := DFunLike.congr_fun (inverse_one_sub_comp_comp hLoop) (S₂.blockEntry12 b₃)
  rw [internalRightWave_def, map_add]
  simpa only [comp_apply] using congrArg
    (Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) (S₁.blockEntry21 a₁) + ·) hcomm

/-- First coupled interface equation: `S₁` maps `(a₁, internalLeftWave S₁ S₂ a₁ b₃)` to the left
outgoing wave `((S₁ ⋆ S₂)(a₁, b₃)).fst` and the internal rightward wave
`internalRightWave S₁ S₂ a₁ b₃`. -/
theorem internalRightWave_spec
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) (a₁ : H₁) (b₃ : H₃) :
    S₁ (WithLp.toLp 2 (a₁, internalLeftWave S₁ S₂ a₁ b₃)) =
      WithLp.toLp 2 ((redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, b₃))).fst,
        internalRightWave S₁ S₂ a₁ b₃) := by
  rw [block_apply_pair S₁, block_apply_pair (redhefferStar S₁ S₂)]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.toLp_fst, blockEntry11_redhefferStar, blockEntry12_redhefferStar,
      internalLeftWave_eq_of_isUnit hLoop, map_add, add_apply, comp_apply, add_assoc]
  · simp only [internalLeftWave_def, map_add]
    have hmul : (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) (internalRightWave S₁ S₂ a₁ b₃) =
        S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃) := by
      have hR := DFunLike.congr_fun
        (Ring.mul_inverse_cancel (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) hLoop)
        (S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃))
      simpa only [mul_apply_eq_comp, one_apply_eq_self, internalRightWave_def] using hR
    simp only [sub_apply, one_apply_eq_self, comp_apply] at hmul
    calc
      S₁.blockEntry21 a₁ + (S₁.blockEntry22 (S₂.blockEntry11 (internalRightWave S₁ S₂ a₁ b₃)) +
          S₁.blockEntry22 (S₂.blockEntry12 b₃))
          = (S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃)) +
              S₁.blockEntry22 (S₂.blockEntry11 (internalRightWave S₁ S₂ a₁ b₃)) := by abel
      _ = internalRightWave S₁ S₂ a₁ b₃ := by rw [← hmul, sub_add_cancel]

/-- Second coupled interface equation: `S₂` maps `(internalRightWave S₁ S₂ a₁ b₃, b₃)` to the
internal leftward wave `internalLeftWave S₁ S₂ a₁ b₃` and the right outgoing wave
`((S₁ ⋆ S₂)(a₁, b₃)).snd`. -/
theorem internalLeftWave_spec
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) (a₁ : H₁) (b₃ : H₃) :
    S₂ (WithLp.toLp 2 (internalRightWave S₁ S₂ a₁ b₃, b₃)) =
      WithLp.toLp 2 (internalLeftWave S₁ S₂ a₁ b₃,
        (redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, b₃))).snd) := by
  rw [block_apply_pair S₂, block_apply_pair (redhefferStar S₁ S₂)]
  refine WithLp.ofLp_injective 2 <| Prod.ext rfl ?_
  simp only [WithLp.toLp_snd, blockEntry21_redhefferStar, blockEntry22_redhefferStar,
    internalRightWave_eq_of_isUnit hLoop, map_add, add_apply, comp_apply]
  abel

private lemma coupled_internal_waves_unique
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    {a₁ b₀ : H₁} {b₁ a₂ : H₂} {b₃ b₂ : H₃}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11))
    (h₁ : S₁ (WithLp.toLp 2 (a₁, a₂)) = WithLp.toLp 2 (b₀, b₁))
    (h₂ : S₂ (WithLp.toLp 2 (b₁, b₃)) = WithLp.toLp 2 (a₂, b₂)) :
    b₁ = internalRightWave S₁ S₂ a₁ b₃ ∧ a₂ = internalLeftWave S₁ S₂ a₁ b₃ := by
  rw [block_apply_pair S₁] at h₁
  rw [block_apply_pair S₂] at h₂
  have hb₁ : S₁.blockEntry21 a₁ + S₁.blockEntry22 a₂ = b₁ :=
    congrArg (fun x : WithLp 2 (H₁ × H₂) ↦ x.snd) h₁
  have ha₂ : S₂.blockEntry11 b₁ + S₂.blockEntry12 b₃ = a₂ :=
    congrArg (fun x : WithLp 2 (H₂ × H₃) ↦ x.fst) h₂
  have hlin : (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) b₁ =
      S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃) := by
    simp only [sub_apply, one_apply_eq_self, comp_apply]
    calc
      b₁ - S₁.blockEntry22 (S₂.blockEntry11 b₁)
          = (S₁.blockEntry21 a₁ + S₁.blockEntry22 a₂) -
              S₁.blockEntry22 (S₂.blockEntry11 b₁) := by rw [hb₁]
      _ = S₁.blockEntry21 a₁ + (S₁.blockEntry22 (S₂.blockEntry11 b₁) +
              S₁.blockEntry22 (S₂.blockEntry12 b₃)) -
              S₁.blockEntry22 (S₂.blockEntry11 b₁) := by rw [← ha₂, map_add]
      _ = S₁.blockEntry21 a₁ + S₁.blockEntry22 (S₂.blockEntry12 b₃) := by abel
  have hb₁_eq : b₁ = internalRightWave S₁ S₂ a₁ b₃ := by
    have hL := DFunLike.congr_fun
      (Ring.inverse_mul_cancel (1 - S₁.blockEntry22 ∘L S₂.blockEntry11) hLoop) b₁
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hL
    change Ring.inverse (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)
      ((1 - S₁.blockEntry22 ∘L S₂.blockEntry11) b₁) = b₁ at hL
    rw [hlin] at hL
    exact hL.symm
  exact ⟨hb₁_eq, by rw [← ha₂, hb₁_eq, internalLeftWave_def]⟩

/-- Forward evaluation criterion for `redhefferStar`: whenever `(b₀, b₁) = S₁ (a₁, a₂)` and
`(a₂, b₂) = S₂ (b₁, b₃)` satisfy the coupled junction equations under loop invertibility, the
external outgoing pair is `(b₀, b₂) = (S₁ ⋆ S₂)(a₁, b₃)`. -/
theorem redhefferStar_apply_of_coupled
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    {a₁ b₀ : H₁} {b₁ a₂ : H₂} {b₃ b₂ : H₃}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11))
    (h₁ : S₁ (WithLp.toLp 2 (a₁, a₂)) = WithLp.toLp 2 (b₀, b₁))
    (h₂ : S₂ (WithLp.toLp 2 (b₁, b₃)) = WithLp.toLp 2 (a₂, b₂)) :
    redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, b₃)) = WithLp.toLp 2 (b₀, b₂) := by
  obtain ⟨rfl, rfl⟩ := coupled_internal_waves_unique hLoop h₁ h₂
  have hspec₁ := (internalRightWave_spec hLoop a₁ b₃).symm.trans h₁
  have hspec₂ := (internalLeftWave_spec hLoop a₁ b₃).symm.trans h₂
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (congrArg (fun x : WithLp 2 (H₁ × H₂) ↦ x.fst) hspec₁)
    (congrArg (fun x : WithLp 2 (H₂ × H₃) ↦ x.snd) hspec₂)

/-- Unique internal junction state and outgoing amplitude characterization: when
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11` is invertible, every external incoming pair `(a₁, b₃)`
admits a unique internal amplitude pair `(b₁, a₂)` solving `(b₀, b₁) = S₁(a₁, a₂)` and
`(a₂, b₂) = S₂(b₁, b₃)` for some `(b₀, b₂)`, and any such solution satisfies
`(S₁ ⋆ S₂)(a₁, b₃) = (b₀, b₂)`. -/
theorem existsUnique_internalJunction_and_redhefferStar
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) (a₁ : H₁) (b₃ : H₃) :
    (∃! p : H₂ × H₂, ∃ b₀ : H₁, ∃ b₂ : H₃,
      S₁ (WithLp.toLp 2 (a₁, p.2)) = WithLp.toLp 2 (b₀, p.1) ∧
        S₂ (WithLp.toLp 2 (p.1, b₃)) = WithLp.toLp 2 (p.2, b₂)) ∧
    (∀ b₁ a₂ : H₂, ∀ b₀ : H₁, ∀ b₂ : H₃,
      S₁ (WithLp.toLp 2 (a₁, a₂)) = WithLp.toLp 2 (b₀, b₁) →
      S₂ (WithLp.toLp 2 (b₁, b₃)) = WithLp.toLp 2 (a₂, b₂) →
      redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, b₃)) = WithLp.toLp 2 (b₀, b₂)) := by
  refine ⟨⟨(internalRightWave S₁ S₂ a₁ b₃, internalLeftWave S₁ S₂ a₁ b₃),
    ⟨(redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, b₃))).fst,
      (redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, b₃))).snd,
      internalRightWave_spec hLoop a₁ b₃, internalLeftWave_spec hLoop a₁ b₃⟩, ?_⟩,
    fun b₁ a₂ b₀ b₂ h₁ h₂ ↦ redhefferStar_apply_of_coupled hLoop h₁ h₂⟩
  rintro ⟨b₁, a₂⟩ ⟨b₀, b₂, h₁, h₂⟩
  obtain ⟨hb₁, ha₂⟩ := coupled_internal_waves_unique hLoop h₁ h₂
  exact Prod.ext hb₁ ha₂

/-- Passivity (contraction) closure of the Redheffer star product: if `‖S₁‖ ≤ 1`, `‖S₂‖ ≤ 1`, and
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11` is invertible, then `‖redhefferStar S₁ S₂‖ ≤ 1`. -/
theorem opNorm_redhefferStar_le_one
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11))
    (h₁ : ‖S₁‖ ≤ 1) (h₂ : ‖S₂‖ ≤ 1) :
    ‖redhefferStar S₁ S₂‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  set a₁ : H₁ := w.fst
  set b₃ : H₃ := w.snd
  set b₁ : H₂ := internalRightWave S₁ S₂ a₁ b₃
  set a₂ : H₂ := internalLeftWave S₁ S₂ a₁ b₃
  have hw : WithLp.toLp 2 (a₁, b₃) = w := rfl
  have hn₁ : ‖S₁ (WithLp.toLp 2 (a₁, a₂))‖ ^ 2 ≤ ‖WithLp.toLp 2 (a₁, a₂)‖ ^ 2 := by
    have hb : ‖S₁ (WithLp.toLp 2 (a₁, a₂))‖ ≤ ‖WithLp.toLp 2 (a₁, a₂)‖ :=
      (le_opNorm S₁ _).trans (by simpa using mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hn₂ : ‖S₂ (WithLp.toLp 2 (b₁, b₃))‖ ^ 2 ≤ ‖WithLp.toLp 2 (b₁, b₃)‖ ^ 2 := by
    have hb : ‖S₂ (WithLp.toLp 2 (b₁, b₃))‖ ≤ ‖WithLp.toLp 2 (b₁, b₃)‖ :=
      (le_opNorm S₂ _).trans (by simpa using mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [internalRightWave_spec hLoop a₁ b₃, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2] at hn₁
  rw [internalLeftWave_spec hLoop a₁ b₃, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2] at hn₂
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hw] at hn₁ hn₂
  have hsum : ‖redhefferStar S₁ S₂ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsum

/-- Isometry closure of the Redheffer star product: if `S₁` and `S₂` are linear isometries and
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11` is invertible, then `redhefferStar S₁ S₂` is an
isometry. -/
theorem isometry_redhefferStar
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11))
    (h₁ : Isometry S₁) (h₂ : Isometry S₂) :
    Isometry (redhefferStar S₁ S₂) := by
  refine (AddMonoidHomClass.isometry_iff_norm (redhefferStar S₁ S₂)).mpr fun w ↦ ?_
  set a₁ : H₁ := w.fst
  set b₃ : H₃ := w.snd
  set b₁ : H₂ := internalRightWave S₁ S₂ a₁ b₃
  set a₂ : H₂ := internalLeftWave S₁ S₂ a₁ b₃
  have hw : WithLp.toLp 2 (a₁, b₃) = w := rfl
  have hn₁ : ‖S₁ (WithLp.toLp 2 (a₁, a₂))‖ ^ 2 = ‖WithLp.toLp 2 (a₁, a₂)‖ ^ 2 :=
    congrArg (· ^ 2) ((AddMonoidHomClass.isometry_iff_norm S₁).mp h₁ _)
  have hn₂ : ‖S₂ (WithLp.toLp 2 (b₁, b₃))‖ ^ 2 = ‖WithLp.toLp 2 (b₁, b₃)‖ ^ 2 :=
    congrArg (· ^ 2) ((AddMonoidHomClass.isometry_iff_norm S₂).mp h₂ _)
  rw [internalRightWave_spec hLoop a₁ b₃, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2] at hn₁
  rw [internalLeftWave_spec hLoop a₁ b₃, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2] at hn₂
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hw] at hn₁ hn₂
  have hsum : ‖redhefferStar S₁ S₂ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsum

/-- Associativity of three-segment Redheffer cascades: whenever the pairwise and composite loop
operators at both internal junctions are invertible, `(S₁ ⋆ S₂) ⋆ S₃ = S₁ ⋆ (S₂ ⋆ S₃)`. -/
theorem redhefferStar_assoc
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    {S₃ : WithLp 2 (H₃ × H₄) →L[𝕜] WithLp 2 (H₃ × H₄)}
    (h₁₂ : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11))
    (h₁₂₃ : IsUnit (1 - (redhefferStar S₁ S₂).blockEntry22 ∘L S₃.blockEntry11))
    (h₂₃ : IsUnit (1 - S₂.blockEntry22 ∘L S₃.blockEntry11))
    (h₁_₂₃ : IsUnit (1 - S₁.blockEntry22 ∘L (redhefferStar S₂ S₃).blockEntry11)) :
    redhefferStar (redhefferStar S₁ S₂) S₃ = redhefferStar S₁ (redhefferStar S₂ S₃) := by
  ext w
  set a₁ : H₁ := w.fst
  set b₄ : H₄ := w.snd
  have hw : WithLp.toLp 2 (a₁, b₄) = w := rfl
  set out := redhefferStar (redhefferStar S₁ S₂) S₃ (WithLp.toLp 2 (a₁, b₄))
  set b₂ : H₃ := internalRightWave (redhefferStar S₁ S₂) S₃ a₁ b₄
  set a₃ : H₃ := internalLeftWave (redhefferStar S₁ S₂) S₃ a₁ b₄
  have hOuter₁ : redhefferStar S₁ S₂ (WithLp.toLp 2 (a₁, a₃)) = WithLp.toLp 2 (out.fst, b₂) :=
    internalRightWave_spec h₁₂₃ a₁ b₄
  have hOuter₂ : S₃ (WithLp.toLp 2 (b₂, b₄)) = WithLp.toLp 2 (a₃, out.snd) :=
    internalLeftWave_spec h₁₂₃ a₁ b₄
  set b₁ : H₂ := internalRightWave S₁ S₂ a₁ a₃
  set a₂ : H₂ := internalLeftWave S₁ S₂ a₁ a₃
  have hInner₁ : S₁ (WithLp.toLp 2 (a₁, a₂)) = WithLp.toLp 2 (out.fst, b₁) := by
    simpa only [hOuter₁, WithLp.toLp_fst] using internalRightWave_spec h₁₂ a₁ a₃
  have hInner₂ : S₂ (WithLp.toLp 2 (b₁, a₃)) = WithLp.toLp 2 (a₂, b₂) := by
    simpa only [hOuter₁, WithLp.toLp_snd] using internalLeftWave_spec h₁₂ a₁ a₃
  have hMid : redhefferStar S₂ S₃ (WithLp.toLp 2 (b₁, b₄)) = WithLp.toLp 2 (a₂, out.snd) :=
    redhefferStar_apply_of_coupled h₂₃ hInner₂ hOuter₂
  have hRight :
      redhefferStar S₁ (redhefferStar S₂ S₃) (WithLp.toLp 2 (a₁, b₄)) =
        WithLp.toLp 2 (out.fst, out.snd) :=
    redhefferStar_apply_of_coupled h₁_₂₃ hInner₁ hMid
  have hout : WithLp.toLp 2 (out.fst, out.snd) = out := rfl
  rw [← hw, hRight, hout]

end RedhefferStar

section AdjointAndUnitary
variable {𝕜 H₁ H₂ H₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]

section AdjointBlocks
variable {E₁ E₂ F₁ F₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

/-- Top-left `(1, 1)` block entry of `M.adjoint`. -/
@[simp, grind =]
theorem blockEntry11_adjoint (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) :
    M.adjoint.blockEntry11 = M.blockEntry11.adjoint := by
  conv_lhs => rw [← blockOp_blockEntries M, adjoint_blockOp, blockEntry11_blockOp]

/-- Top-right `(1, 2)` block entry of `M.adjoint`. -/
@[simp, grind =]
theorem blockEntry12_adjoint (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) :
    M.adjoint.blockEntry12 = M.blockEntry21.adjoint := by
  conv_lhs => rw [← blockOp_blockEntries M, adjoint_blockOp, blockEntry12_blockOp]

/-- Bottom-left `(2, 1)` block entry of `M.adjoint`. -/
@[simp, grind =]
theorem blockEntry21_adjoint (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) :
    M.adjoint.blockEntry21 = M.blockEntry12.adjoint := by
  conv_lhs => rw [← blockOp_blockEntries M, adjoint_blockOp, blockEntry21_blockOp]

/-- Bottom-right `(2, 2)` block entry of `M.adjoint`. -/
@[simp, grind =]
theorem blockEntry22_adjoint (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) :
    M.adjoint.blockEntry22 = M.blockEntry22.adjoint := by
  conv_lhs => rw [← blockOp_blockEntries M, adjoint_blockOp, blockEntry22_blockOp]

end AdjointBlocks

/-- Invertibility of the internal loop operator `1 - S₁.blockEntry22 ∘L S₂.blockEntry11` implies
invertibility of the adjoint cascade's loop operator
`1 - S₁.adjoint.blockEntry22 ∘L S₂.adjoint.blockEntry11`. -/
theorem isUnit_one_sub_adjoint_loop
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) :
    IsUnit (1 - S₁.adjoint.blockEntry22 ∘L S₂.adjoint.blockEntry11) := by
  have hR : IsUnit (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) :=
    (isUnit_one_sub_comp_comm S₁.blockEntry22 S₂.blockEntry11).mp hLoop
  have hEq : 1 - S₁.adjoint.blockEntry22 ∘L S₂.adjoint.blockEntry11 =
      star (1 - S₂.blockEntry11 ∘L S₁.blockEntry22) := by
    rw [star_sub, star_one, blockEntry22_adjoint, blockEntry11_adjoint, ← star_eq_adjoint,
      ← star_eq_adjoint, ← mul_def, ← mul_def, star_mul]
  rw [hEq]
  exact hR.star

/-- Adjoint functoriality of the Redheffer star product: when
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11` is invertible, `(S₁ ⋆ S₂)† = S₁† ⋆ S₂†`. -/
theorem adjoint_redhefferStar
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11)) :
    (redhefferStar S₁ S₂).adjoint = redhefferStar S₁.adjoint S₂.adjoint := by
  have hadjL : IsUnit (1 - S₁.blockEntry22.adjoint ∘L S₂.blockEntry11.adjoint) := by
    simpa only [blockEntry22_adjoint, blockEntry11_adjoint] using isUnit_one_sub_adjoint_loop hLoop
  have hadjR : IsUnit (1 - S₂.blockEntry11.adjoint ∘L S₁.blockEntry22.adjoint) :=
    (isUnit_one_sub_comp_comm _ _).mp hadjL
  have hl1 : (1 - S₁.blockEntry22 ∘L S₂.blockEntry11).adjoint =
      1 - S₂.blockEntry11.adjoint ∘L S₁.blockEntry22.adjoint := by
    rw [map_sub, adjoint_one, adjoint_comp]
  have hl2 : (1 - S₂.blockEntry11 ∘L S₁.blockEntry22).adjoint =
      1 - S₁.blockEntry22.adjoint ∘L S₂.blockEntry11.adjoint := by
    rw [map_sub, adjoint_one, adjoint_comp]
  rw [redhefferStar_def, redhefferStar_def, adjoint_blockOp, blockOp_eq_iff]
  simp only [blockEntry11_adjoint, blockEntry12_adjoint, blockEntry21_adjoint, blockEntry22_adjoint,
    map_add, adjoint_comp, ← ringInverse_adjoint, hl1, hl2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (comp_inverse_one_sub_comp hadjL).symm
    ext x; simp only [add_apply, comp_apply]
    exact congrArg (S₁.blockEntry11.adjoint x + S₁.blockEntry21.adjoint ·)
      (DFunLike.congr_fun h1 (S₁.blockEntry12.adjoint x))
  · rw [comp_assoc]
  · rw [comp_assoc]
  · have h4 := (comp_inverse_one_sub_comp hadjR).symm
    ext x; simp only [add_apply, comp_apply]
    exact congrArg (S₂.blockEntry22.adjoint x + S₂.blockEntry12.adjoint ·)
      (DFunLike.congr_fun h4 (S₂.blockEntry21.adjoint x))

/-- Unitary closure of the Redheffer star product: if `S₁` and `S₂` are unitary and
`1 - S₁.blockEntry22 ∘L S₂.blockEntry11` is invertible, then `redhefferStar S₁ S₂` is unitary. -/
theorem redhefferStar_mem_unitary
    {S₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    {S₂ : WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃)}
    (hLoop : IsUnit (1 - S₁.blockEntry22 ∘L S₂.blockEntry11))
    (h₁ : S₁ ∈ unitary (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)))
    (h₂ : S₂ ∈ unitary (WithLp 2 (H₂ × H₃) →L[𝕜] WithLp 2 (H₂ × H₃))) :
    redhefferStar S₁ S₂ ∈ unitary (WithLp 2 (H₁ × H₃) →L[𝕜] WithLp 2 (H₁ × H₃)) := by
  rw [Unitary.mem_iff, star_eq_adjoint] at h₁ h₂ ⊢
  have h₁L : Isometry S₁ := S₁.isometry_iff_adjoint_comp_self.mpr h₁.1
  have h₁R : Isometry S₁.adjoint :=
    S₁.adjoint.isometry_iff_adjoint_comp_self.mpr (by rw [adjoint_adjoint]; exact h₁.2)
  have h₂L : Isometry S₂ := S₂.isometry_iff_adjoint_comp_self.mpr h₂.1
  have h₂R : Isometry S₂.adjoint :=
    S₂.adjoint.isometry_iff_adjoint_comp_self.mpr (by rw [adjoint_adjoint]; exact h₂.2)
  refine ⟨(redhefferStar S₁ S₂).isometry_iff_adjoint_comp_self.mp
      (isometry_redhefferStar hLoop h₁L h₂L), ?_⟩
  have hR := (redhefferStar S₁ S₂).adjoint.isometry_iff_adjoint_comp_self.mp
    (by rw [adjoint_redhefferStar hLoop]
        exact isometry_redhefferStar (isUnit_one_sub_adjoint_loop hLoop) h₁R h₂R)
  rwa [adjoint_adjoint] at hR

end AdjointAndUnitary

end PaperLib.ContinuousLinearMap
