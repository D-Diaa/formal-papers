/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization
public import PaperLib.Topology.Circle.Bruschlinsky
public import PaperLib.Topology.Circle.MapDegree
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Global Homeomorphism Type, Deformation Retraction, and Loop Winding of `SL(2, ℝ)`

This module establishes the global topology, strong deformation retraction, fundamental group, loop
winding homomorphism, free homotopy classification, and closed-disk extension criterion for
`SL(2, ℝ)` induced by its global shear--scale--rotation (`NAK`) decomposition:

1. **Circle rotation subgroup (`circleRotation`, `circleRotationMap`)**: the continuous injective
   group homomorphism `Circle →* SL(2, ℝ)` sending `z = x + i y ∈ Circle` to
   `!![x, y; -y, x]`, compatible with `Circle.exp` and `Matrix.SpecialLinearGroup.rotation`.
2. **Normalized first-row map (`rowUnitCircle`)**: the continuous retraction
   `C(SL(2, ℝ), Circle)` sending `A` to `(A 0 0 + A 0 1 * I) / A.rowScale`, satisfying
   `circleRotation (rowUnitCircle A) = rotation A.rowAngle`, `rowUnitCircle (circleRotation z) = z`,
   and the global factorization
   `A = lowerShear A.rowShear * dilation (2 * A.logRowScale) * circleRotation (rowUnitCircle A)`.
3. **Global `NAK` homeomorphism and path-connectedness (`nakHomeomorph`,
   `instPathConnectedSpaceSL2Real`)**: the global homeomorphism `ℝ × ℝ × Circle ≃ₜ SL(2, ℝ)` sending
   `(κ, η, z)` to `lowerShear κ * dilation (2 * η) * circleRotation z` with inverse
   `A ↦ (A.rowShear, A.logRowScale, rowUnitCircle A)`, implying `PathConnectedSpace SL(2, ℝ)`.
4. **Strong deformation retraction onto `SO(2)` (`nakHomotopy`, `circleHomotopyEquiv`)**: linear
   contraction of `A.rowShear` and `A.logRowScale` defines a `HomotopyRel` from
   `ContinuousMap.id SL(2, ℝ)` to `circleRotationMap.comp rowUnitCircle` relative to
   `Set.range circleRotation`, inducing `circleHomotopyEquiv : Circle ≃ₕ SL(2, ℝ)`.
5. **Fundamental group (`fundamentalGroupMulEquivInt`)**: explicit group isomorphism
   `FundamentalGroup SL(2, ℝ) 1 ≃* Multiplicative ℤ` induced by the pointed homotopy equivalence
   `(SL(2, ℝ), 1) ≃ (Circle, 1)` and `Circle.fundamentalGroupMulEquiv 1`.
6. **Loop winding classification (`windingLoop`, `loopWinding`, `loopWindingMonoidHom`,
   `homotopicQuotientMulEquivInt`, `nakNullhomotopicFactor`)**: the degree `loopWinding g =
   (rowUnitCircle.comp g).circleDegree` is a surjective group homomorphism `C(Circle, SL(2, ℝ)) →
   ℤ` classifying free homotopy classes `[Circle, SL(2, ℝ)] ≃* Multiplicative ℤ`, and every loop
   `g` factors pointwise as `nakNullhomotopicFactor g z * circleRotation (rowUnitCircle (g z))` with
   `nakNullhomotopicFactor g` nullhomotopic (`loopWinding = 0`).
7. **Closed-disk extension criterion
   (`exists_continuous_closedBall_extension_iff_loopWinding_eq_zero`)**: a continuous loop
   `g : C(Circle, SL(2, ℝ))` extends continuously to `Metric.closedBall (0 : ℂ) 1` if and only if
   `loopWinding g = 0`.

## Main declarations

* `Matrix.SpecialLinearGroup.circleRotation`, `Matrix.SpecialLinearGroup.circleRotationMap`,
  `Matrix.SpecialLinearGroup.circleRotation_exp`,
  `Matrix.SpecialLinearGroup.continuous_circleRotation`,
  `Matrix.SpecialLinearGroup.circleRotation_injective`: circle rotation embedding
  `Circle →* SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.continuous_rowScale`,
  `Matrix.SpecialLinearGroup.continuous_logRowScale`,
  `Matrix.SpecialLinearGroup.continuous_rowShear`,
  `Matrix.SpecialLinearGroup.rowUnitCircle`,
  `Matrix.SpecialLinearGroup.circleRotation_rowUnitCircle`,
  `Matrix.SpecialLinearGroup.rowUnitCircle_circleRotation`,
  `Matrix.SpecialLinearGroup.eq_lowerShear_mul_dilation_mul_circleRotation`: continuity of `NAK`
  coordinate extractors and normalized first-row retraction `C(SL(2, ℝ), Circle)`.
* `Matrix.SpecialLinearGroup.nakHomeomorph`,
  `Matrix.SpecialLinearGroup.instPathConnectedSpaceSL2Real`: global homeomorphism
  `ℝ × ℝ × Circle ≃ₜ SL(2, ℝ)` and path-connectedness of `SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.nakHomotopy`, `Matrix.SpecialLinearGroup.circleHomotopyEquiv`: strong
  deformation retraction of `SL(2, ℝ)` onto `Set.range circleRotation` and homotopy equivalence
  `Circle ≃ₕ SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.fundamentalGroupMulEquivInt`,
  `Matrix.SpecialLinearGroup.fundamentalGroupMulEquivInt_fromPath`,
  `Matrix.SpecialLinearGroup.not_simplyConnectedSpace_sl2`: group isomorphism
  `FundamentalGroup SL(2, ℝ) 1 ≃* Multiplicative ℤ`, based-loop degree formula, and
  non-simple-connectivity of `SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.windingLoop`, `Matrix.SpecialLinearGroup.loopWinding`,
  `Matrix.SpecialLinearGroup.loopWinding_mul`, `Matrix.SpecialLinearGroup.loopWinding_inv`,
  `Matrix.SpecialLinearGroup.loopWindingMonoidHom`,
  `Matrix.SpecialLinearGroup.homotopic_windingLoop_loopWinding`,
  `Matrix.SpecialLinearGroup.homotopic_iff_loopWinding_eq`,
  `Matrix.SpecialLinearGroup.nullhomotopic_iff_loopWinding_eq_zero`,
  `Matrix.SpecialLinearGroup.homotopicQuotientMulEquivInt`,
  `Matrix.SpecialLinearGroup.nakNullhomotopicFactor`,
  `Matrix.SpecialLinearGroup.exists_nullhomotopic_mul_circleRotation`: loop winding homomorphism,
  free homotopy group isomorphism `[Circle, SL(2, ℝ)] ≃* Multiplicative ℤ`, and global `NAK` loop
  factorization.
* `Matrix.SpecialLinearGroup.exists_continuous_closedBall_extension_iff_loopWinding_eq_zero`,
  `Matrix.SpecialLinearGroup.not_exists_continuous_closedBall_extension_windingLoop`,
  `Matrix.SpecialLinearGroup.not_exists_continuous_closedBall_extension_windingLoop_one`,
  `Matrix.SpecialLinearGroup.exists_continuous_closedBall_extension_nakNullhomotopicFactor`,
  `Matrix.SpecialLinearGroup.exists_nonconst_continuous_closedBall_extension`:
  closed unit disk extension characterization and explicit examples.
-/

public section

noncomputable section

open Metric Real Set Topology
open scoped ContinuousMap MatrixGroups unitInterval

namespace Matrix.SpecialLinearGroup

/-! ### 1. Circle rotation subgroup `Circle →* SL(2, ℝ)` -/

/-- The circle rotation group embedding `Circle →* SL(2, ℝ)` sending `z = x + i y ∈ Circle` to the
planar rotation matrix `!![x, y; -y, x]`. -/
def circleRotation : Circle →* SL(2, ℝ) where
  toFun z :=
    ⟨!![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re], by
      rw [Matrix.det_fin_two_of]
      have hsq : ‖(z : ℂ)‖ ^ 2 = 1 := by simp
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z₁ z₂ :=
    Subtype.ext <| by
      change !![(↑(z₁ * z₂) : ℂ).re, (↑(z₁ * z₂) : ℂ).im;
          -(↑(z₁ * z₂) : ℂ).im, (↑(z₁ * z₂) : ℂ).re] =
        !![(z₁ : ℂ).re, (z₁ : ℂ).im; -(z₁ : ℂ).im, (z₁ : ℂ).re] *
          !![(z₂ : ℂ).re, (z₂ : ℂ).im; -(z₂ : ℂ).im, (z₂ : ℂ).re]
      rw [Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit `2 × 2` matrix entries of `circleRotation z`. -/
theorem circleRotation_def (z : Circle) :
    (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] :=
  (rfl)

@[simp, grind =]
theorem circleRotation_apply_zero_zero (z : Circle) : (circleRotation z) 0 0 = (z : ℂ).re := (rfl)

@[simp, grind =]
theorem circleRotation_apply_zero_one (z : Circle) : (circleRotation z) 0 1 = (z : ℂ).im := (rfl)

@[simp, grind =]
theorem circleRotation_apply_one_zero (z : Circle) : (circleRotation z) 1 0 = -(z : ℂ).im := (rfl)

@[simp, grind =]
theorem circleRotation_apply_one_one (z : Circle) : (circleRotation z) 1 1 = (z : ℂ).re := (rfl)

/-- On `Circle.exp θ`, `circleRotation` agrees with `Matrix.SpecialLinearGroup.rotation θ`. -/
theorem circleRotation_exp (θ : ℝ) : circleRotation (Circle.exp θ) = rotation θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Circle.coe_exp]

/-- Continuity of `circleRotation : Circle → SL(2, ℝ)`. -/
@[fun_prop]
theorem continuous_circleRotation : Continuous circleRotation :=
  Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop) _

/-- The circle rotation homomorphism `circleRotation : Circle →* SL(2, ℝ)` is injective. -/
theorem circleRotation_injective : Function.Injective circleRotation := by
  intro z₁ z₂ h
  have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := by
    simpa using congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h
  have him : (z₁ : ℂ).im = (z₂ : ℂ).im := by
    simpa using congrArg (fun M : SL(2, ℝ) ↦ M 0 1) h
  exact Circle.ext (Complex.ext hre him)

@[simp]
theorem circleRotation_inj {z₁ z₂ : Circle} :
    circleRotation z₁ = circleRotation z₂ ↔ z₁ = z₂ :=
  circleRotation_injective.eq_iff

/-- `circleRotation` packaged as a bundled continuous map `C(Circle, SL(2, ℝ))`. -/
def circleRotationMap : C(Circle, SL(2, ℝ)) :=
  ⟨circleRotation, continuous_circleRotation⟩

/-- Explicit continuous-map characterization of `circleRotationMap`. -/
theorem circleRotationMap_def :
    circleRotationMap = ⟨circleRotation, continuous_circleRotation⟩ := (rfl)

@[simp, grind =]
theorem circleRotationMap_apply (z : Circle) : circleRotationMap z = circleRotation z := (rfl)

theorem circleRotationMap_one : circleRotationMap 1 = 1 :=
  circleRotation.map_one

/-! ### 2. Continuity of `NAK` parameters and normalized first-row map `rowUnitCircle` -/

private lemma continuous_entry (i j : Fin 2) :
    Continuous (fun A : SL(2, ℝ) ↦ A i j) :=
  (_root_.continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i)

/-- Continuity of the first-row Euclidean norm `rowScale : SL(2, ℝ) → ℝ`. -/
@[fun_prop]
theorem continuous_rowScale : Continuous rowScale := by
  have hfun : rowScale = fun A : SL(2, ℝ) ↦ √(A 0 0 ^ 2 + A 0 1 ^ 2) := by
    funext A
    exact rowScale_def A
  rw [hfun]
  have h00 := continuous_entry 0 0
  have h01 := continuous_entry 0 1
  fun_prop

/-- Continuity of the logarithmic scale coordinate `logRowScale : SL(2, ℝ) → ℝ`. -/
@[fun_prop]
theorem continuous_logRowScale : Continuous logRowScale := by
  have hfun : logRowScale = fun A : SL(2, ℝ) ↦ Real.log A.rowScale := by
    funext A
    exact logRowScale_def A
  rw [hfun]
  exact Continuous.log continuous_rowScale fun A ↦ rowScale_ne_zero A

/-- Continuity of the shear coordinate `rowShear : SL(2, ℝ) → ℝ`. -/
@[fun_prop]
theorem continuous_rowShear : Continuous rowShear := by
  have hfun : rowShear =
      fun A : SL(2, ℝ) ↦ (A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 0 0 ^ 2 + A 0 1 ^ 2) := by
    funext A
    exact rowShear_def A
  rw [hfun]
  have h00 := continuous_entry 0 0
  have h01 := continuous_entry 0 1
  have h10 := continuous_entry 1 0
  have h11 := continuous_entry 1 1
  exact ((h00.mul h10).add (h01.mul h11)).div ((h00.pow 2).add (h01.pow 2)) fun A ↦ by
    rw [← rowScale_sq A]
    exact pow_ne_zero 2 (rowScale_ne_zero A)

/-- The normalized first-row map `C(SL(2, ℝ), Circle)` sending `A` to
`((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I) / (A.rowScale : ℂ)`. -/
def rowUnitCircle : C(SL(2, ℝ), Circle) where
  toFun A :=
    ⟨((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I) / (rowScale A : ℂ),
      mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (rowScale_pos A).le]
        have hnorm : ‖(A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I‖ = rowScale A := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (rowScale_pos A).le, Complex.sq_norm,
            Complex.normSq_add_mul_I, rowScale_sq A]
        rw [hnorm, div_self (rowScale_ne_zero A)]⟩
  continuous_toFun := by
    have h00 := Complex.continuous_ofReal.comp (continuous_entry 0 0)
    have h01 := Complex.continuous_ofReal.comp (continuous_entry 0 1)
    have hs := Complex.continuous_ofReal.comp continuous_rowScale
    exact Continuous.subtype_mk
      ((h00.add (h01.mul continuous_const)).div hs fun A ↦
        Complex.ofReal_ne_zero.mpr (rowScale_ne_zero A)) _

/-- Coercion to `ℂ` of `rowUnitCircle A`. -/
theorem rowUnitCircle_def (A : SL(2, ℝ)) :
    (rowUnitCircle A : ℂ) = ((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I) / (rowScale A : ℂ) :=
  (rfl)

@[simp, grind =]
theorem coe_rowUnitCircle_re (A : SL(2, ℝ)) :
    (rowUnitCircle A : ℂ).re = A 0 0 / rowScale A := by
  rw [rowUnitCircle_def, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
  simp [div_eq_mul_inv, mul_comm]

@[simp, grind =]
theorem coe_rowUnitCircle_im (A : SL(2, ℝ)) :
    (rowUnitCircle A : ℂ).im = A 0 1 / rowScale A := by
  rw [rowUnitCircle_def, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
  simp [div_eq_mul_inv, mul_comm]

/-- Applying `circleRotation` to `rowUnitCircle A` recovers `rotation A.rowAngle`. -/
theorem circleRotation_rowUnitCircle (A : SL(2, ℝ)) :
    circleRotation (rowUnitCircle A) = rotation (rowAngle A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cos_rowAngle, sin_rowAngle]

/-- Exact global `NAK` decomposition with unit-circle rotation parameter: every `A : SL(2, ℝ)`
factors as
`lowerShear A.rowShear * dilation (2 * A.logRowScale) * circleRotation (rowUnitCircle A)`. -/
theorem eq_lowerShear_mul_dilation_mul_circleRotation (A : SL(2, ℝ)) :
    A = lowerShear (rowShear A) * dilation (2 * logRowScale A) *
      circleRotation (rowUnitCircle A) := by
  rw [circleRotation_rowUnitCircle, ← canonicalParam_def, ← eq_canonicalParam]

@[simp, grind =]
theorem rowShear_lowerShear_mul_dilation_mul_circleRotation (κ η : ℝ) (z : Circle) :
    rowShear (lowerShear κ * dilation (2 * η) * circleRotation z) = κ := by
  rw [← Circle.exp_arg z, circleRotation_exp, ← canonicalParam_def, rowShear_canonicalParam]

@[simp, grind =]
theorem logRowScale_lowerShear_mul_dilation_mul_circleRotation (κ η : ℝ) (z : Circle) :
    logRowScale (lowerShear κ * dilation (2 * η) * circleRotation z) = η := by
  rw [← Circle.exp_arg z, circleRotation_exp, ← canonicalParam_def, logRowScale_canonicalParam]

@[simp, grind =]
theorem rowScale_lowerShear_mul_dilation_mul_circleRotation (κ η : ℝ) (z : Circle) :
    rowScale (lowerShear κ * dilation (2 * η) * circleRotation z) = Real.exp η := by
  rw [← Circle.exp_arg z, circleRotation_exp, ← canonicalParam_def, rowScale_canonicalParam]

/-- Extracting `rowUnitCircle` from `lowerShear κ * dilation (2 * η) * circleRotation z` recovers
`z`. -/
@[simp, grind =]
theorem rowUnitCircle_lowerShear_mul_dilation_mul_circleRotation (κ η : ℝ) (z : Circle) :
    rowUnitCircle (lowerShear κ * dilation (2 * η) * circleRotation z) = z := by
  apply circleRotation_injective
  rw [circleRotation_rowUnitCircle, ← Circle.exp_arg z, circleRotation_exp,
    ← canonicalParam_def, rotation_rowAngle_canonicalParam, ← circleRotation_exp, Circle.exp_arg]

@[simp, grind =]
theorem rowShear_circleRotation (z : Circle) : rowShear (circleRotation z) = 0 := by
  simpa using rowShear_lowerShear_mul_dilation_mul_circleRotation 0 0 z

@[simp, grind =]
theorem logRowScale_circleRotation (z : Circle) : logRowScale (circleRotation z) = 0 := by
  simpa using logRowScale_lowerShear_mul_dilation_mul_circleRotation 0 0 z

@[simp, grind =]
theorem rowScale_circleRotation (z : Circle) : rowScale (circleRotation z) = 1 := by
  simpa using rowScale_lowerShear_mul_dilation_mul_circleRotation 0 0 z

/-- `rowUnitCircle` is a left inverse to `circleRotation`. -/
@[simp, grind =]
theorem rowUnitCircle_circleRotation (z : Circle) :
    rowUnitCircle (circleRotation z) = z := by
  simpa using rowUnitCircle_lowerShear_mul_dilation_mul_circleRotation 0 0 z

/-- As continuous maps, `rowUnitCircle.comp circleRotationMap = ContinuousMap.id Circle`. -/
@[simp]
theorem rowUnitCircle_comp_circleRotationMap :
    rowUnitCircle.comp circleRotationMap = ContinuousMap.id Circle := by
  ext z
  simp

@[simp, grind =]
theorem rowUnitCircle_one : rowUnitCircle 1 = 1 := by
  rw [← circleRotation.map_one, rowUnitCircle_circleRotation]

/-! ### 3. Global `NAK` homeomorphism `ℝ × ℝ × Circle ≃ₜ SL(2, ℝ)` and path-connectedness -/

/-- The global `NAK` homeomorphism `ℝ × ℝ × Circle ≃ₜ SL(2, ℝ)` sending `(κ, η, z)` to
`lowerShear κ * dilation (2 * η) * circleRotation z`, with inverse
`A ↦ (A.rowShear, A.logRowScale, rowUnitCircle A)`. -/
def nakHomeomorph : ℝ × ℝ × Circle ≃ₜ SL(2, ℝ) where
  toFun p := lowerShear p.1 * dilation (2 * p.2.1) * circleRotation p.2.2
  invFun A := (rowShear A, logRowScale A, rowUnitCircle A)
  left_inv := by
    rintro ⟨κ, η, z⟩
    simp
  right_inv A := (eq_lowerShear_mul_dilation_mul_circleRotation A).symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Underlying equivalence characterization of `nakHomeomorph`. -/
theorem nakHomeomorph_def :
    nakHomeomorph.toEquiv =
      { toFun := fun p ↦ lowerShear p.1 * dilation (2 * p.2.1) * circleRotation p.2.2
        invFun := fun A ↦ (rowShear A, logRowScale A, rowUnitCircle A)
        left_inv := fun ⟨κ, η, z⟩ ↦ by simp
        right_inv := fun A ↦ (eq_lowerShear_mul_dilation_mul_circleRotation A).symm } :=
  (rfl)

@[simp, grind =]
theorem nakHomeomorph_apply (p : ℝ × ℝ × Circle) :
    nakHomeomorph p = lowerShear p.1 * dilation (2 * p.2.1) * circleRotation p.2.2 :=
  (rfl)

@[simp, grind =]
theorem nakHomeomorph_symm_apply (A : SL(2, ℝ)) :
    nakHomeomorph.symm A = (rowShear A, logRowScale A, rowUnitCircle A) :=
  (rfl)

theorem nakHomeomorph_zero_zero_one : nakHomeomorph (0, 0, 1) = 1 := by
  simp

/-- `SL(2, ℝ)` is path-connected, being homeomorphic to `ℝ × ℝ × Circle`. -/
scoped instance instPathConnectedSpaceSL2Real : PathConnectedSpace SL(2, ℝ) := by
  have hcircle : PathConnectedSpace Circle :=
    (Function.Surjective.pathConnectedSpace (f := Circle.exp)
      (fun z ↦ ⟨Complex.arg z, Circle.exp_arg z⟩) Circle.exp.continuous)
  exact nakHomeomorph.surjective.pathConnectedSpace nakHomeomorph.continuous

/-! ### 4. Strong deformation retraction onto `SO(2)` and `Circle ≃ₕ SL(2, ℝ)` -/

/-- Strong deformation retraction of `SL(2, ℝ)` onto `Set.range circleRotation` (`SO(2)`),
contracting the shear and logarithmic scale coordinates linearly to `0` while keeping the rotation
component fixed. -/
def nakHomotopy :
    (ContinuousMap.id SL(2, ℝ)).HomotopyRel (circleRotationMap.comp rowUnitCircle)
      (Set.range circleRotation) where
  toFun p :=
    lowerShear ((1 - (p.1 : ℝ)) * rowShear p.2) *
      dilation (2 * ((1 - (p.1 : ℝ)) * logRowScale p.2)) *
      circleRotation (rowUnitCircle p.2)
  continuous_toFun := by fun_prop
  map_zero_left A := by
    simp only [Icc.coe_zero, sub_zero, one_mul, ContinuousMap.id_apply]
    exact (eq_lowerShear_mul_dilation_mul_circleRotation A).symm
  map_one_left A := by
    simp
  prop' := by
    rintro t _ ⟨z, rfl⟩
    simp

/-- Explicit formula for `nakHomotopy` at `(t, A) : I × SL(2, ℝ)`. -/
@[simp, grind =]
theorem nakHomotopy_apply (t : I) (A : SL(2, ℝ)) :
    nakHomotopy (t, A) =
      lowerShear ((1 - (t : ℝ)) * rowShear A) *
        dilation (2 * ((1 - (t : ℝ)) * logRowScale A)) *
        circleRotation (rowUnitCircle A) :=
  (rfl)

/-- `nakHomotopy` fixes the identity matrix `1 : SL(2, ℝ)` at every time `t : I`. -/
theorem nakHomotopy_apply_one_right (t : I) : nakHomotopy (t, 1) = 1 := by
  rw [← circleRotation.map_one]
  exact nakHomotopy.prop t _ ⟨1, rfl⟩

/-- Homotopy equivalence `Circle ≃ₕ SL(2, ℝ)` with forward map `circleRotationMap` and homotopy
inverse `rowUnitCircle`. -/
def circleHomotopyEquiv : Circle ≃ₕ SL(2, ℝ) where
  toFun := circleRotationMap
  invFun := rowUnitCircle
  left_inv := rowUnitCircle_comp_circleRotationMap ▸ .refl _
  right_inv := ⟨nakHomotopy.toHomotopy.symm⟩

/-- Explicit characterization of `circleHomotopyEquiv`. -/
theorem circleHomotopyEquiv_def :
    circleHomotopyEquiv =
      { toFun := circleRotationMap
        invFun := rowUnitCircle
        left_inv := rowUnitCircle_comp_circleRotationMap ▸ .refl _
        right_inv := ⟨nakHomotopy.toHomotopy.symm⟩ } :=
  (rfl)

@[simp, grind =]
theorem circleHomotopyEquiv_toFun : circleHomotopyEquiv.toFun = circleRotationMap := (rfl)

@[simp, grind =]
theorem circleHomotopyEquiv_invFun : circleHomotopyEquiv.invFun = rowUnitCircle := (rfl)

/-! ### 5. Fundamental group isomorphism `π₁(SL(2, ℝ), 1) ≃* Multiplicative ℤ` -/

private lemma homotopicRel_circleRotationMap_comp_rowUnitCircle_one :
    (circleRotationMap.comp rowUnitCircle).HomotopicRel (.id SL(2, ℝ)) {(1 : SL(2, ℝ))} :=
  (ContinuousMap.HomotopicRel.mono ⟨nakHomotopy⟩
    (Set.singleton_subset_iff.mpr ⟨1, circleRotation.map_one⟩)).symm

private lemma homotopicRel_rowUnitCircle_comp_circleRotationMap_one :
    (rowUnitCircle.comp circleRotationMap).HomotopicRel (.id Circle) {(1 : Circle)} :=
  rowUnitCircle_comp_circleRotationMap ▸ .refl _

private lemma leftInverse_mapOfEq_of_homotopicRel {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x) (hgf : (g.comp f).HomotopicRel (.id X) {x}) :
    Function.LeftInverse (FundamentalGroup.mapOfEq g hg) (FundamentalGroup.mapOfEq f hf) :=
  fun p ↦ by
    rw [FundamentalGroup.mapOfEq_comp g f hf hg p]
    exact (DFunLike.congr_fun
      (FundamentalGroup.mapOfEq_eq_of_homotopicRel _ (rfl : ContinuousMap.id X x = x)
        (Set.mem_singleton x) hgf) p).trans
      (FundamentalGroup.mapOfEq_id rfl p)

/-- Group isomorphism `FundamentalGroup SL(2, ℝ) 1 ≃* FundamentalGroup Circle 1` induced by the
pointed homotopy equivalence `(rowUnitCircle, circleRotationMap)` at `1`. -/
def fundamentalGroupCircleMulEquiv :
    FundamentalGroup SL(2, ℝ) 1 ≃* FundamentalGroup Circle 1 where
  toFun := FundamentalGroup.mapOfEq rowUnitCircle rowUnitCircle_one
  invFun := FundamentalGroup.mapOfEq circleRotationMap circleRotationMap_one
  left_inv := leftInverse_mapOfEq_of_homotopicRel rowUnitCircle_one circleRotationMap_one
    homotopicRel_circleRotationMap_comp_rowUnitCircle_one
  right_inv := leftInverse_mapOfEq_of_homotopicRel circleRotationMap_one rowUnitCircle_one
    homotopicRel_rowUnitCircle_comp_circleRotationMap_one
  map_mul' := (FundamentalGroup.mapOfEq rowUnitCircle rowUnitCircle_one).map_mul

@[simp, grind =]
theorem fundamentalGroupCircleMulEquiv_apply (γ : FundamentalGroup SL(2, ℝ) 1) :
    fundamentalGroupCircleMulEquiv γ =
      FundamentalGroup.mapOfEq rowUnitCircle rowUnitCircle_one γ := (rfl)

@[simp, grind =]
theorem fundamentalGroupCircleMulEquiv_symm_apply (δ : FundamentalGroup Circle 1) :
    fundamentalGroupCircleMulEquiv.symm δ =
      FundamentalGroup.mapOfEq circleRotationMap circleRotationMap_one δ := (rfl)

/-- Group isomorphism `FundamentalGroup SL(2, ℝ) 1 ≃* Multiplicative ℤ` obtained by composing
`fundamentalGroupCircleMulEquiv` with `Circle.fundamentalGroupMulEquiv 1`. -/
def fundamentalGroupMulEquivInt : FundamentalGroup SL(2, ℝ) 1 ≃* Multiplicative ℤ :=
  fundamentalGroupCircleMulEquiv.trans (Circle.fundamentalGroupMulEquiv 1)

/-- Explicit decomposition of `fundamentalGroupMulEquivInt`. -/
theorem fundamentalGroupMulEquivInt_def :
    fundamentalGroupMulEquivInt =
      fundamentalGroupCircleMulEquiv.trans (Circle.fundamentalGroupMulEquiv 1) := (rfl)

@[simp, grind =]
theorem fundamentalGroupMulEquivInt_apply (γ : FundamentalGroup SL(2, ℝ) 1) :
    fundamentalGroupMulEquivInt γ =
      Circle.fundamentalGroupMulEquiv 1
        (FundamentalGroup.mapOfEq rowUnitCircle rowUnitCircle_one γ) := (rfl)

@[simp, grind =]
theorem fundamentalGroupMulEquivInt_symm_apply (n : Multiplicative ℤ) :
    fundamentalGroupMulEquivInt.symm n =
      FundamentalGroup.mapOfEq circleRotationMap circleRotationMap_one
        ((Circle.fundamentalGroupMulEquiv 1).symm n) := (rfl)

/-- `fundamentalGroupMulEquivInt` sends the homotopy class of any loop `γ : Path (1 : SL(2, ℝ)) 1`
to the degree of its projected circle loop `γ.map rowUnitCircle.continuous`. -/
theorem fundamentalGroupMulEquivInt_fromPath (γ : Path (1 : SL(2, ℝ)) 1) :
    fundamentalGroupMulEquivInt (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (Circle.degree (γ.map rowUnitCircle.continuous)) := by
  rw [fundamentalGroupMulEquivInt_apply]
  let δ : Path (1 : Circle) 1 :=
    (γ.map rowUnitCircle.continuous).cast rowUnitCircle_one.symm rowUnitCircle_one.symm
  have hcast :
      FundamentalGroup.mapOfEq rowUnitCircle rowUnitCircle_one
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := by
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  rw [hcast, Circle.fundamentalGroupMulEquiv_fromPath]
  exact congrArg Multiplicative.ofAdd (Circle.degree_congr _ _ fun _ ↦ rfl)

/-- The fundamental group of `SL(2, ℝ)` at `1` is nontrivial. -/
scoped instance instNontrivialFundamentalGroupSL2Real :
    Nontrivial (FundamentalGroup SL(2, ℝ) 1) :=
  fundamentalGroupMulEquivInt.toEquiv.nontrivial

/-- The fundamental group of `SL(2, ℝ)` at `1` is infinite. -/
scoped instance instInfiniteFundamentalGroupSL2Real :
    Infinite (FundamentalGroup SL(2, ℝ) 1) :=
  Infinite.of_injective _ fundamentalGroupMulEquivInt.symm.injective

/-- `SL(2, ℝ)` is not simply connected. -/
theorem not_simplyConnectedSpace_sl2 : ¬ SimplyConnectedSpace SL(2, ℝ) := by
  intro _
  exact not_subsingleton (FundamentalGroup SL(2, ℝ) 1) inferInstance

/-! ### 6. Loop winding homomorphism and free homotopy classification `[Circle, SL(2, ℝ)] ≃* ℤ` -/

/-- The standard `n`-winding rotation loop `z ↦ circleRotation (z ^ n)` in `C(Circle, SL(2, ℝ))`. -/
def windingLoop (n : ℤ) : C(Circle, SL(2, ℝ)) :=
  circleRotationMap.comp (Circle.zpowContinuousMap n)

/-- Explicit composition definition of `windingLoop`. -/
theorem windingLoop_def (n : ℤ) :
    windingLoop n = circleRotationMap.comp (Circle.zpowContinuousMap n) := (rfl)

@[simp, grind =]
theorem windingLoop_apply (n : ℤ) (z : Circle) :
    windingLoop n z = circleRotation (z ^ n) := by simp [windingLoop_def]

@[simp]
theorem windingLoop_zero : windingLoop 0 = 1 := by
  apply ContinuousMap.ext; intro z; simp

@[simp]
theorem windingLoop_one : windingLoop 1 = circleRotationMap := by
  apply ContinuousMap.ext; intro z; simp

theorem windingLoop_add (m n : ℤ) : windingLoop (m + n) = windingLoop m * windingLoop n := by
  apply ContinuousMap.ext
  intro z
  simp [_root_.zpow_add]

@[simp]
theorem windingLoop_neg (n : ℤ) : windingLoop (-n) = (windingLoop n)⁻¹ := by
  apply ContinuousMap.ext
  intro z
  simp

/-- The **loop winding number** `w(g) ∈ ℤ` of a continuous loop `g : C(Circle, SL(2, ℝ))`, defined
as the circle mapping degree `(rowUnitCircle.comp g).circleDegree`. -/
def loopWinding (g : C(Circle, SL(2, ℝ))) : ℤ :=
  (rowUnitCircle.comp g).circleDegree

/-- Explicit definition of `loopWinding`. -/
theorem loopWinding_def (g : C(Circle, SL(2, ℝ))) :
    loopWinding g = (rowUnitCircle.comp g).circleDegree :=
  (rfl)

@[simp, grind =]
theorem loopWinding_const (A : SL(2, ℝ)) :
    loopWinding (ContinuousMap.const Circle A) = 0 := by
  rw [loopWinding_def]
  have hcomp : rowUnitCircle.comp (ContinuousMap.const Circle A) =
      ContinuousMap.const Circle (rowUnitCircle A) := by
    ext z
    rfl
  rw [hcomp, ContinuousMap.circleDegree_const]

@[simp, grind =]
theorem loopWinding_one : loopWinding 1 = 0 :=
  loopWinding_const 1

@[simp, grind =]
theorem loopWinding_circleRotationMap_comp (f : C(Circle, Circle)) :
    loopWinding (circleRotationMap.comp f) = f.circleDegree := by
  rw [loopWinding_def, ← ContinuousMap.comp_assoc, rowUnitCircle_comp_circleRotationMap,
    ContinuousMap.id_comp]

@[simp, grind =]
theorem loopWinding_circleRotationMap : loopWinding circleRotationMap = 1 := by
  simpa using loopWinding_circleRotationMap_comp (.id Circle)

@[simp, grind =]
theorem loopWinding_windingLoop (n : ℤ) : loopWinding (windingLoop n) = n := by
  rw [windingLoop_def, loopWinding_circleRotationMap_comp,
    ContinuousMap.circleDegree_zpowContinuousMap]

/-- Freely homotopic loops in `C(Circle, SL(2, ℝ))` have equal `loopWinding`. -/
theorem loopWinding_eq_of_homotopic {g₁ g₂ : C(Circle, SL(2, ℝ))} (h : g₁.Homotopic g₂) :
    loopWinding g₁ = loopWinding g₂ :=
  ContinuousMap.circleDegree_eq_of_homotopic ((ContinuousMap.Homotopic.refl rowUnitCircle).comp h)

/-- Every continuous loop `g : C(Circle, SL(2, ℝ))` is freely homotopic to its `SO(2)` projection
`circleRotationMap.comp (rowUnitCircle.comp g)` via `nakHomotopy`. -/
theorem homotopic_circleRotationMap_comp_rowUnitCircle (g : C(Circle, SL(2, ℝ))) :
    g.Homotopic (circleRotationMap.comp (rowUnitCircle.comp g)) :=
  ⟨nakHomotopy.toHomotopy.compContinuousMap g⟩

/-- Every continuous loop `g : C(Circle, SL(2, ℝ))` is freely homotopic to the model rotation loop
`windingLoop (loopWinding g)`. -/
theorem homotopic_windingLoop_loopWinding (g : C(Circle, SL(2, ℝ))) :
    g.Homotopic (windingLoop (loopWinding g)) :=
  (homotopic_circleRotationMap_comp_rowUnitCircle g).trans <|
    (ContinuousMap.Homotopic.refl circleRotationMap).comp
      (ContinuousMap.homotopic_zpowContinuousMap_circleDegree (rowUnitCircle.comp g))

/-- **Free Homotopy Classification for `C(Circle, SL(2, ℝ))`**: two continuous maps from `Circle`
into `SL(2, ℝ)` are freely homotopic if and only if they have the same `loopWinding`. -/
theorem homotopic_iff_loopWinding_eq {g₁ g₂ : C(Circle, SL(2, ℝ))} :
    g₁.Homotopic g₂ ↔ loopWinding g₁ = loopWinding g₂ := by
  refine ⟨loopWinding_eq_of_homotopic, fun h ↦ ?_⟩
  exact (homotopic_windingLoop_loopWinding g₁).trans
    (h ▸ (homotopic_windingLoop_loopWinding g₂).symm)

/-- A continuous loop `g : C(Circle, SL(2, ℝ))` is nullhomotopic if and only if
`loopWinding g = 0`. -/
theorem nullhomotopic_iff_loopWinding_eq_zero {g : C(Circle, SL(2, ℝ))} :
    g.Nullhomotopic ↔ loopWinding g = 0 := by
  refine ⟨fun ⟨A, hA⟩ ↦ (loopWinding_eq_of_homotopic hA).trans (loopWinding_const A), fun h ↦ ?_⟩
  refine ⟨1, homotopic_iff_loopWinding_eq.mpr ?_⟩
  rw [h, loopWinding_const]

/-- **Multiplicativity of `loopWinding`**: under pointwise multiplication in `C(Circle, SL(2, ℝ))`,
`loopWinding (g₁ * g₂) = loopWinding g₁ + loopWinding g₂`. -/
@[simp, grind =]
theorem loopWinding_mul (g₁ g₂ : C(Circle, SL(2, ℝ))) :
    loopWinding (g₁ * g₂) = loopWinding g₁ + loopWinding g₂ := by
  have hmul : (g₁ * g₂).Homotopic
      ((circleRotationMap.comp (rowUnitCircle.comp g₁)) *
        (circleRotationMap.comp (rowUnitCircle.comp g₂))) :=
    ContinuousMap.Homotopic.mul
      (homotopic_circleRotationMap_comp_rowUnitCircle g₁)
      (homotopic_circleRotationMap_comp_rowUnitCircle g₂)
  have hhom : (circleRotationMap.comp (rowUnitCircle.comp g₁)) *
      (circleRotationMap.comp (rowUnitCircle.comp g₂)) =
        circleRotationMap.comp ((rowUnitCircle.comp g₁) * (rowUnitCircle.comp g₂)) := by
    apply ContinuousMap.ext
    intro z
    simp [circleRotation.map_mul]
  rw [loopWinding_eq_of_homotopic hmul, hhom, loopWinding_circleRotationMap_comp,
    ContinuousMap.circleDegree_mul, ← loopWinding_def, ← loopWinding_def]

/-- `loopWinding` packaged as a group homomorphism `C(Circle, SL(2, ℝ)) →* Multiplicative ℤ`. -/
def loopWindingMonoidHom : C(Circle, SL(2, ℝ)) →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (loopWinding g)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [ofAdd_add]

/-- Explicit characterization of `loopWindingMonoidHom`. -/
theorem loopWindingMonoidHom_def :
    ⇑loopWindingMonoidHom = fun g : C(Circle, SL(2, ℝ)) ↦ Multiplicative.ofAdd (loopWinding g) :=
  (rfl)

@[simp, grind =]
theorem loopWindingMonoidHom_apply (g : C(Circle, SL(2, ℝ))) :
    loopWindingMonoidHom g = Multiplicative.ofAdd (loopWinding g) := (rfl)

@[simp, grind =]
theorem loopWinding_inv (g : C(Circle, SL(2, ℝ))) :
    loopWinding g⁻¹ = -loopWinding g := by
  simpa using congrArg Multiplicative.toAdd (loopWindingMonoidHom.map_inv g)

@[simp, grind =]
theorem loopWinding_div (g₁ g₂ : C(Circle, SL(2, ℝ))) :
    loopWinding (g₁ / g₂) = loopWinding g₁ - loopWinding g₂ := by
  rw [div_eq_mul_inv, loopWinding_mul, loopWinding_inv, sub_eq_add_neg]

@[simp, grind =]
theorem loopWinding_pow (g : C(Circle, SL(2, ℝ))) (n : ℕ) :
    loopWinding (g ^ n) = n * loopWinding g := by
  have h := congrArg Multiplicative.toAdd (loopWindingMonoidHom.map_pow g n)
  simpa [nsmul_eq_mul] using h

@[simp, grind =]
theorem loopWinding_zpow (g : C(Circle, SL(2, ℝ))) (n : ℤ) :
    loopWinding (g ^ n) = n * loopWinding g := by
  have h := congrArg Multiplicative.toAdd (loopWindingMonoidHom.map_zpow g n)
  simpa [zsmul_eq_mul] using h

/-- Homomorphism `Multiplicative ℤ →* [Circle, SL(2, ℝ)]` sending `n` to `[windingLoop n.toAdd]`. -/
def windingLoopQuotientMonoidHom :
    Multiplicative ℤ →* ContinuousMap.Homotopic.Quotient Circle SL(2, ℝ) where
  toFun n := ContinuousMap.Homotopic.Quotient.mk (windingLoop n.toAdd)
  map_one' := by simp
  map_mul' m n := by simp [toAdd_mul, windingLoop_add]

@[simp, grind =]
theorem windingLoopQuotientMonoidHom_apply (n : Multiplicative ℤ) :
    windingLoopQuotientMonoidHom n =
      ContinuousMap.Homotopic.Quotient.mk (windingLoop n.toAdd) := (rfl)

theorem windingLoopQuotientMonoidHom_bijective :
    Function.Bijective windingLoopQuotientMonoidHom := by
  refine ⟨fun m n h ↦ ?_, fun q ↦ ?_⟩
  · apply Multiplicative.toAdd.injective
    have hhom := ContinuousMap.Homotopic.Quotient.exact h
    have hw := loopWinding_eq_of_homotopic hhom
    rwa [loopWinding_windingLoop, loopWinding_windingLoop] at hw
  · induction q using ContinuousMap.Homotopic.Quotient.ind with | h g =>
    refine ⟨Multiplicative.ofAdd (loopWinding g), ?_⟩
    rw [windingLoopQuotientMonoidHom_apply, toAdd_ofAdd]
    exact (ContinuousMap.Homotopic.Quotient.sound (homotopic_windingLoop_loopWinding g)).symm

/-- **Free Homotopy Group Classification**: `loopWinding` descends to a group isomorphism
`[Circle, SL(2, ℝ)] ≃* Multiplicative ℤ`, with inverse `n ↦ [windingLoop n.toAdd]`. -/
def homotopicQuotientMulEquivInt :
    ContinuousMap.Homotopic.Quotient Circle SL(2, ℝ) ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective windingLoopQuotientMonoidHom windingLoopQuotientMonoidHom_bijective).symm

/-- Explicit characterization of `homotopicQuotientMulEquivInt`. -/
theorem homotopicQuotientMulEquivInt_def :
    homotopicQuotientMulEquivInt =
      (MulEquiv.ofBijective windingLoopQuotientMonoidHom
        windingLoopQuotientMonoidHom_bijective).symm := (rfl)

@[simp, grind =]
theorem homotopicQuotientMulEquivInt_symm_apply (n : Multiplicative ℤ) :
    homotopicQuotientMulEquivInt.symm n =
      ContinuousMap.Homotopic.Quotient.mk (windingLoop n.toAdd) := (rfl)

@[simp, grind =]
theorem homotopicQuotientMulEquivInt_mk (g : C(Circle, SL(2, ℝ))) :
    homotopicQuotientMulEquivInt (ContinuousMap.Homotopic.Quotient.mk g) =
      Multiplicative.ofAdd (loopWinding g) := by
  apply homotopicQuotientMulEquivInt.symm.injective
  rw [MulEquiv.symm_apply_apply, homotopicQuotientMulEquivInt_symm_apply, toAdd_ofAdd]
  exact ContinuousMap.Homotopic.Quotient.sound (homotopic_windingLoop_loopWinding g)

/-- The shear--scale factor `z ↦ lowerShear (g z).rowShear * dilation (2 * (g z).logRowScale)` of a
continuous loop `g : C(Circle, SL(2, ℝ))`. -/
def nakNullhomotopicFactor (g : C(Circle, SL(2, ℝ))) : C(Circle, SL(2, ℝ)) :=
  ⟨fun z ↦ lowerShear (rowShear (g z)) * dilation (2 * logRowScale (g z)), by fun_prop⟩

/-- Explicit characterization of `nakNullhomotopicFactor`. -/
theorem nakNullhomotopicFactor_def (g : C(Circle, SL(2, ℝ))) :
    nakNullhomotopicFactor g =
      ⟨fun z ↦ lowerShear (rowShear (g z)) * dilation (2 * logRowScale (g z)), by fun_prop⟩ :=
  (rfl)

@[simp, grind =]
theorem nakNullhomotopicFactor_apply (g : C(Circle, SL(2, ℝ))) (z : Circle) :
    nakNullhomotopicFactor g z =
      lowerShear (rowShear (g z)) * dilation (2 * logRowScale (g z)) :=
  (rfl)

theorem rowUnitCircle_nakNullhomotopicFactor (g : C(Circle, SL(2, ℝ))) (z : Circle) :
    rowUnitCircle (nakNullhomotopicFactor g z) = 1 := by
  have h1 : nakNullhomotopicFactor g z =
      lowerShear (rowShear (g z)) * dilation (2 * logRowScale (g z)) * circleRotation 1 := by
    simp
  rw [h1, rowUnitCircle_lowerShear_mul_dilation_mul_circleRotation]

@[simp, grind =]
theorem loopWinding_nakNullhomotopicFactor (g : C(Circle, SL(2, ℝ))) :
    loopWinding (nakNullhomotopicFactor g) = 0 := by
  rw [loopWinding_def]
  have hconst : rowUnitCircle.comp (nakNullhomotopicFactor g) = ContinuousMap.const Circle 1 := by
    apply ContinuousMap.ext
    intro z
    exact rowUnitCircle_nakNullhomotopicFactor g z
  rw [hconst, ContinuousMap.circleDegree_const]

/-- For every loop `g : C(Circle, SL(2, ℝ))`, `nakNullhomotopicFactor g` is nullhomotopic. -/
theorem nullhomotopic_nakNullhomotopicFactor (g : C(Circle, SL(2, ℝ))) :
    (nakNullhomotopicFactor g).Nullhomotopic :=
  nullhomotopic_iff_loopWinding_eq_zero.mpr (loopWinding_nakNullhomotopicFactor g)

/-- Pointwise global `NAK` loop factorization:
`g z = nakNullhomotopicFactor g z * circleRotation (rowUnitCircle (g z))`. -/
theorem eq_nakNullhomotopicFactor_mul (g : C(Circle, SL(2, ℝ))) (z : Circle) :
    g z = nakNullhomotopicFactor g z * circleRotation (rowUnitCircle (g z)) :=
  eq_lowerShear_mul_dilation_mul_circleRotation (g z)

/-- Every continuous loop `g : C(Circle, SL(2, ℝ))` factors as a nullhomotopic loop `h₀` (of
winding number `0`) multiplied pointwise by `z ↦ circleRotation (rowUnitCircle (g z))`. -/
theorem exists_nullhomotopic_mul_circleRotation (g : C(Circle, SL(2, ℝ))) :
    ∃ h₀ : C(Circle, SL(2, ℝ)),
      h₀.Nullhomotopic ∧ loopWinding h₀ = 0 ∧
        ∀ z : Circle, g z = h₀ z * circleRotation (rowUnitCircle (g z)) :=
  ⟨nakNullhomotopicFactor g, nullhomotopic_nakNullhomotopicFactor g,
    loopWinding_nakNullhomotopicFactor g, eq_nakNullhomotopicFactor_mul g⟩

/-! ### 7. Closed unit disk extension criterion -/

private def polarClosedDiskMap : C(I × Circle, closedBall (0 : ℂ) 1) where
  toFun p :=
    ⟨(p.1 : ℝ) • (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (unitInterval.nonneg p.1),
        Circle.norm_coe, mul_one]
      exact unitInterval.le_one p.1⟩
  continuous_toFun := by fun_prop

private lemma polarClosedDiskMap_surjective : Function.Surjective polarClosedDiskMap := by
  intro w
  by_cases hw : (w : ℂ) = 0
  · refine ⟨(0, 1), Subtype.ext ?_⟩
    simp [polarClosedDiskMap, hw]
  · have hpos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw
    have hle : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    let r : I := ⟨‖(w : ℂ)‖, hpos.le, hle⟩
    let z : Circle :=
      ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ),
        mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩
    refine ⟨(r, z), Subtype.ext ?_⟩
    change (‖(w : ℂ)‖ : ℝ) • ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = (w : ℂ)
    rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

/-- **Closed-Disk Extension Criterion**: a continuous loop `g : C(Circle, SL(2, ℝ))` extends
continuously to the closed unit disk `Metric.closedBall (0 : ℂ) 1` if and only if
`loopWinding g = 0`. -/
theorem exists_continuous_closedBall_extension_iff_loopWinding_eq_zero
    (g : C(Circle, SL(2, ℝ))) :
    (∃ G : C(closedBall (0 : ℂ) 1, SL(2, ℝ)),
      ∀ z : Circle, G ⟨(z : ℂ), by simp⟩ = g z) ↔
      loopWinding g = 0 := by
  constructor
  · rintro ⟨G, hG⟩
    let radial : C(I × Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) • (p.2 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (unitInterval.one_sub_nonneg p.1), Circle.norm_coe, mul_one]
        exact sub_le_self 1 (unitInterval.nonneg p.1)⟩, by fun_prop⟩
    let F : g.Homotopy (ContinuousMap.const Circle (G ⟨0, by simp⟩)) :=
      { toContinuousMap := G.comp radial
        map_zero_left := fun z ↦ by
          change G ⟨(1 - (0 : ℝ)) • (z : ℂ), _⟩ = g z
          simpa using hG z
        map_one_left := fun z ↦ by
          change G ⟨(1 - (1 : ℝ)) • (z : ℂ), _⟩ = G ⟨0, _⟩
          congr 1
          ext
          simp }
    exact nullhomotopic_iff_loopWinding_eq_zero.mp ⟨G ⟨0, by simp⟩, ⟨F⟩⟩
  · intro hg
    have h1g : (1 : C(Circle, SL(2, ℝ))).Homotopic g :=
      homotopic_iff_loopWinding_eq.mpr (loopWinding_one.trans hg.symm)
    obtain ⟨K⟩ := h1g
    have hq : Topology.IsQuotientMap polarClosedDiskMap :=
      polarClosedDiskMap.continuous.isClosedMap.isQuotientMap polarClosedDiskMap.continuous
        polarClosedDiskMap_surjective
    have hfac : Function.FactorsThrough K.toContinuousMap polarClosedDiskMap := by
      rintro ⟨r₁, z₁⟩ ⟨r₂, z₂⟩ hp
      have hval : (r₁ : ℝ) • (z₁ : ℂ) = (r₂ : ℝ) • (z₂ : ℂ) := congrArg Subtype.val hp
      have hr_real : (r₁ : ℝ) = (r₂ : ℝ) := by
        have hn := congrArg norm hval
        simpa [norm_smul, Real.norm_of_nonneg (unitInterval.nonneg _)] using hn
      have hr : r₁ = r₂ := Subtype.ext hr_real
      subst hr
      by_cases hr0 : r₁ = 0
      · subst hr0
        change K (0, z₁) = K (0, z₂)
        rw [K.apply_zero, K.apply_zero]
        simp
      · have hr_ne : (r₁ : ℝ) ≠ 0 := fun h ↦ hr0 (Subtype.ext h)
        have hz_coe : (z₁ : ℂ) = (z₂ : ℂ) := smul_right_injective ℂ hr_ne hval
        have hz : z₁ = z₂ := Circle.ext hz_coe
        rw [hz]
    refine ⟨hq.lift K.toContinuousMap hfac, fun z ↦ ?_⟩
    have hp1 : polarClosedDiskMap (1, z) = ⟨(z : ℂ), by simp⟩ := by
      ext
      simp [polarClosedDiskMap]
    rw [← hp1]
    exact (DFunLike.congr_fun (hq.lift_comp K.toContinuousMap hfac) (1, z)).trans (K.apply_one z)

/-- A continuous loop `g : C(Circle, SL(2, ℝ))` with `loopWinding g ≠ 0` admits no continuous
extension to `Metric.closedBall (0 : ℂ) 1`. -/
theorem not_exists_continuous_closedBall_extension_of_loopWinding_ne_zero
    {g : C(Circle, SL(2, ℝ))} (hg : loopWinding g ≠ 0) :
    ¬ ∃ G : C(closedBall (0 : ℂ) 1, SL(2, ℝ)),
      ∀ z : Circle, G ⟨(z : ℂ), by simp⟩ = g z :=
  mt (exists_continuous_closedBall_extension_iff_loopWinding_eq_zero g).mp hg

/-- For every nonzero integer `n ≠ 0`, the rotation loop `windingLoop n` admits no continuous
extension to `Metric.closedBall (0 : ℂ) 1`. -/
theorem not_exists_continuous_closedBall_extension_windingLoop {n : ℤ} (hn : n ≠ 0) :
    ¬ ∃ G : C(closedBall (0 : ℂ) 1, SL(2, ℝ)),
      ∀ z : Circle, G ⟨(z : ℂ), by simp⟩ = windingLoop n z :=
  not_exists_continuous_closedBall_extension_of_loopWinding_ne_zero
    (by rwa [loopWinding_windingLoop])

/-- The generator loop `windingLoop 1` (`circleRotationMap`) has winding number `1 ≠ 0` and admits
no continuous extension to `Metric.closedBall (0 : ℂ) 1`. -/
theorem not_exists_continuous_closedBall_extension_windingLoop_one :
    ¬ ∃ G : C(closedBall (0 : ℂ) 1, SL(2, ℝ)),
      ∀ z : Circle, G ⟨(z : ℂ), by simp⟩ = windingLoop 1 z :=
  not_exists_continuous_closedBall_extension_windingLoop one_ne_zero

/-- For every continuous loop `g : C(Circle, SL(2, ℝ))`, its shear--scale factor
`nakNullhomotopicFactor g` extends continuously to `Metric.closedBall (0 : ℂ) 1`. -/
theorem exists_continuous_closedBall_extension_nakNullhomotopicFactor
    (g : C(Circle, SL(2, ℝ))) :
    ∃ G : C(closedBall (0 : ℂ) 1, SL(2, ℝ)),
      ∀ z : Circle, G ⟨(z : ℂ), by simp⟩ = nakNullhomotopicFactor g z :=
  (exists_continuous_closedBall_extension_iff_loopWinding_eq_zero (nakNullhomotopicFactor g)).mpr
    (loopWinding_nakNullhomotopicFactor g)

/-- There exists a non-constant loop in `SL(2, ℝ)` with zero winding number that extends
continuously to `Metric.closedBall (0 : ℂ) 1`. -/
theorem exists_nonconst_continuous_closedBall_extension :
    ∃ g : C(Circle, SL(2, ℝ)),
      g 1 ≠ g (-1) ∧ loopWinding g = 0 ∧
        ∃ G : C(closedBall (0 : ℂ) 1, SL(2, ℝ)),
          ∀ z : Circle, G ⟨(z : ℂ), by simp⟩ = g z := by
  let g : C(Circle, SL(2, ℝ)) :=
    ⟨fun z ↦ lowerShear (z : ℂ).re, continuous_lowerShear.comp
      (Complex.continuous_re.comp continuous_subtype_val)⟩
  have hrow : rowUnitCircle.comp g = ContinuousMap.const Circle 1 := by
    apply ContinuousMap.ext
    intro z
    have h0 : g z = lowerShear (z : ℂ).re * dilation (2 * (0 : ℝ)) * circleRotation 1 := by
      simp [g]
    rw [ContinuousMap.comp_apply, h0, rowUnitCircle_lowerShear_mul_dilation_mul_circleRotation,
      ContinuousMap.const_apply]
  have hne : g 1 ≠ g (-1) := by
    intro h
    have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
    simp [g] at h10
    linarith
  have hw : loopWinding g = 0 := by
    rw [loopWinding_def, hrow, ContinuousMap.circleDegree_const]
  exact ⟨g, hne, hw,
    (exists_continuous_closedBall_extension_iff_loopWinding_eq_zero g).mpr hw⟩

end Matrix.SpecialLinearGroup

end
