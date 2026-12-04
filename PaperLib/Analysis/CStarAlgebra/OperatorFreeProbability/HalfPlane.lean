module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# C⋆-Algebra Upper and Lower Half-Planes, Positivity Bounds, and Inversion

This module develops the operator-valued upper and lower half-planes of a unital C⋆-algebra `B`
(`PaperLib.CStarAlgebra.upperHalfPlane B`, `PaperLib.CStarAlgebra.lowerHalfPlane B`), their
quantitative slices `upperHalfPlaneAt B γ` and `lowerHalfPlaneAt B γ`, quantitative interior balls
`ballHalfPlane`, and bounded half-plane-ball domains `upperHalfPlaneBall`.

An element `b : B` belongs to `upperHalfPlane B` when its imaginary part `(ℑ b : B)` is bounded
below by a strictly positive scalar multiple `algebraMap ℝ B ε` (`0 < ε`), equivalently when
`IsStrictlyPositive (ℑ b : B)` (so `0 < x` for all `x ∈ spectrum ℝ (ℑ b : B)` when `B` is
nontrivial). Every `b ∈ upperHalfPlane B` is invertible (`IsUnit b`), its ring inverse `b⁻¹ʳ` lies
in `lowerHalfPlane B`, and its norm satisfies `‖b⁻¹ʳ‖ ≤ ‖(ℑ b : B)⁻¹ʳ‖ ≤ γ⁻¹` whenever
`algebraMap ℝ B γ ≤ (ℑ b : B)` with `0 < γ`.

## Main definitions

* `PaperLib.CStarAlgebra.upperHalfPlaneAt`, `PaperLib.CStarAlgebra.lowerHalfPlaneAt`,
  `PaperLib.CStarAlgebra.upperHalfPlane`, `PaperLib.CStarAlgebra.lowerHalfPlane`: C⋆-algebra
  half-planes and uniform imaginary-part slices, with `_def` and `_iff` APIs and `ℂ`
  specializations.
* `PaperLib.CStarAlgebra.ballHalfPlane`, `PaperLib.CStarAlgebra.upperHalfPlaneBall`: quantitative
  interior balls `Metric.ball b₀ (σ * ‖(ℑ b₀ : B)⁻¹ʳ‖⁻¹)` and bounded open convex half-plane
  domains.

## Main results

* `PaperLib.CStarAlgebra.isOpen_upperHalfPlane`, `PaperLib.CStarAlgebra.isOpen_lowerHalfPlane`,
  `PaperLib.CStarAlgebra.isClosed_upperHalfPlaneAt`,
  `PaperLib.CStarAlgebra.isClosed_lowerHalfPlaneAt`,
  `PaperLib.CStarAlgebra.convex_upperHalfPlane`, `PaperLib.CStarAlgebra.convex_lowerHalfPlane`:
  topological and convex-cone properties, scaling, and self-adjoint translation invariance.
* `PaperLib.CStarAlgebra.isUnit_of_mem_upperHalfPlane`,
  `PaperLib.CStarAlgebra.isUnit_of_mem_lowerHalfPlane`,
  `PaperLib.CStarAlgebra.ringInverse_mem_lowerHalfPlane_of_mem_upperHalfPlane`,
  `PaperLib.CStarAlgebra.ringInverse_mem_upperHalfPlane_of_mem_lowerHalfPlane`,
  `PaperLib.CStarAlgebra.norm_ringInverse_le_norm_im_ringInverse_of_mem_upperHalfPlane`,
  `PaperLib.CStarAlgebra.norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt`: invertibility,
  half-plane inversion duality, and sharp resolvent-type norm bounds via `Ring.inverse`.
* `PaperLib.StarAlgHom.map_mem_upperHalfPlane`,
  `PaperLib.CStarConditionalExpectation.map_mem_upperHalfPlane`: preservation of half-planes under
  unital `⋆`-homomorphisms and C⋆-conditional expectations.

## References

* [A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*][nica_speicher_2006]
* [J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*][mingo_speicher_2017]
* [J. W. Helton, R. Rashidi Far, and R. Speicher, *Operator-valued Semicircular Elements: Solving
  A Quadratic Matrix Equation with Positivity Constraints*, IMRN 2007][helton_rashidi_speicher_2007]
* [J. D. Williams, *Analytic function theory for operator-valued free probability*,
  J. Reine Angew. Math. 2015][williams_2015]
-/

noncomputable section

open Complex ComplexStarModule Metric Set
open scoped CStarAlgebra ComplexOrder ComplexStarModule Ring

namespace PaperLib

public section

namespace CStarAlgebra

section Definitions

/-- The uniform C⋆-algebra upper half-plane at height `γ : ℝ`: elements `b : B` whose imaginary
part `(ℑ b : B)` satisfies `algebraMap ℝ B γ ≤ (ℑ b : B)`. -/
@[expose]
def upperHalfPlaneAt (B : Type*) [CStarAlgebra B] [PartialOrder B] (γ : ℝ) : Set B :=
  {b : B | algebraMap ℝ B γ ≤ (ℑ b : B)}

/-- The uniform C⋆-algebra lower half-plane at depth `γ : ℝ`: elements `b : B` whose imaginary
part satisfies `algebraMap ℝ B γ ≤ -(ℑ b : B)` (equivalently `(ℑ b : B) ≤ -(algebraMap ℝ B γ)`). -/
@[expose]
def lowerHalfPlaneAt (B : Type*) [CStarAlgebra B] [PartialOrder B] (γ : ℝ) : Set B :=
  {b : B | algebraMap ℝ B γ ≤ -(ℑ b : B)}

/-- The open upper half-plane of a unital C⋆-algebra `B`: elements `b : B` whose imaginary part
is bounded below by `algebraMap ℝ B ε` for some `ε > 0`. -/
@[expose]
def upperHalfPlane (B : Type*) [CStarAlgebra B] [PartialOrder B] : Set B :=
  {b : B | ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ B ε ≤ (ℑ b : B)}

/-- The open lower half-plane of a unital C⋆-algebra `B`: elements `b : B` whose imaginary part
satisfies `algebraMap ℝ B ε ≤ -(ℑ b : B)` for some `ε > 0`. -/
@[expose]
def lowerHalfPlane (B : Type*) [CStarAlgebra B] [PartialOrder B] : Set B :=
  {b : B | ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ B ε ≤ -(ℑ b : B)}

/-- The quantitative open ball around `b₀ : B` of radius `σ * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹`, lying inside
the upper half-plane whenever `b₀ ∈ upperHalfPlane B` and `0 < σ < 1`. -/
@[expose]
def ballHalfPlane {B : Type*} [CStarAlgebra B] (b₀ : B) (σ : ℝ) : Set B :=
  Metric.ball b₀ (σ * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹)

/-- The open, bounded, convex half-plane ball `{b : B | b - I • algebraMap ℝ B ε ∈ upperHalfPlane B}
∩ Metric.ball 0 R` inside `upperHalfPlane B` for `0 < ε` and `0 < R`. -/
@[expose]
def upperHalfPlaneBall (B : Type*) [CStarAlgebra B] [PartialOrder B] (ε R : ℝ) : Set B :=
  {b : B | b - Complex.I • algebraMap ℝ B ε ∈ upperHalfPlane B} ∩ Metric.ball (0 : B) R

section DefLemmas

variable (B : Type*) [CStarAlgebra B]

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ballHalfPlane`. -/
theorem ballHalfPlane_def (b₀ : B) (σ : ℝ) :
    ballHalfPlane b₀ σ = Metric.ball b₀ (σ * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹) := rfl

/-- Membership characterization for `PaperLib.CStarAlgebra.ballHalfPlane`. -/
@[simp, grind =]
theorem mem_ballHalfPlane_iff {b₀ b : B} {σ : ℝ} :
    b ∈ ballHalfPlane b₀ σ ↔ ‖b - b₀‖ < σ * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹ := by
  simp [ballHalfPlane_def, Metric.mem_ball, dist_eq_norm]

variable [PartialOrder B]

/-- Definitional unfolding of `PaperLib.CStarAlgebra.upperHalfPlaneAt`. -/
theorem upperHalfPlaneAt_def (γ : ℝ) :
    upperHalfPlaneAt B γ = {b : B | algebraMap ℝ B γ ≤ (ℑ b : B)} := rfl

/-- Definitional unfolding of `PaperLib.CStarAlgebra.lowerHalfPlaneAt`. -/
theorem lowerHalfPlaneAt_def (γ : ℝ) :
    lowerHalfPlaneAt B γ = {b : B | algebraMap ℝ B γ ≤ -(ℑ b : B)} := rfl

/-- Definitional unfolding of `PaperLib.CStarAlgebra.upperHalfPlane`. -/
theorem upperHalfPlane_def :
    upperHalfPlane B = {b : B | ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ B ε ≤ (ℑ b : B)} := rfl

/-- Definitional unfolding of `PaperLib.CStarAlgebra.lowerHalfPlane`. -/
theorem lowerHalfPlane_def :
    lowerHalfPlane B = {b : B | ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ B ε ≤ -(ℑ b : B)} := rfl

/-- Definitional unfolding of `PaperLib.CStarAlgebra.upperHalfPlaneBall`. -/
theorem upperHalfPlaneBall_def (ε R : ℝ) :
    upperHalfPlaneBall B ε R =
      {b : B | b - Complex.I • algebraMap ℝ B ε ∈ upperHalfPlane B} ∩ Metric.ball (0 : B) R := rfl

variable {B}

/-- Membership characterization for `PaperLib.CStarAlgebra.upperHalfPlaneAt`. -/
@[grind =]
theorem mem_upperHalfPlaneAt_iff {γ : ℝ} {b : B} :
    b ∈ upperHalfPlaneAt B γ ↔ algebraMap ℝ B γ ≤ (ℑ b : B) := Iff.rfl

/-- Membership characterization for `PaperLib.CStarAlgebra.lowerHalfPlaneAt`. -/
@[grind =]
theorem mem_lowerHalfPlaneAt_iff {γ : ℝ} {b : B} :
    b ∈ lowerHalfPlaneAt B γ ↔ algebraMap ℝ B γ ≤ -(ℑ b : B) := Iff.rfl

/-- Membership characterization for `PaperLib.CStarAlgebra.upperHalfPlane`. -/
@[grind =]
theorem mem_upperHalfPlane_iff {b : B} :
    b ∈ upperHalfPlane B ↔ ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ B ε ≤ (ℑ b : B) := Iff.rfl

/-- Membership characterization for `PaperLib.CStarAlgebra.lowerHalfPlane`. -/
@[grind =]
theorem mem_lowerHalfPlane_iff {b : B} :
    b ∈ lowerHalfPlane B ↔ ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ B ε ≤ -(ℑ b : B) := Iff.rfl

/-- Membership characterization for `PaperLib.CStarAlgebra.upperHalfPlaneBall`. -/
@[grind =]
theorem mem_upperHalfPlaneBall_iff {ε R : ℝ} {b : B} :
    b ∈ upperHalfPlaneBall B ε R ↔
      b - Complex.I • algebraMap ℝ B ε ∈ upperHalfPlane B ∧ ‖b‖ < R := by
  simp [upperHalfPlaneBall_def, Metric.mem_ball, dist_zero_right]

end DefLemmas

end Definitions

section BasicAPI

variable {B : Type*} [CStarAlgebra B] [PartialOrder B]

/-- `upperHalfPlane B` is the union of `upperHalfPlaneAt B γ` over `γ > 0`. -/
theorem mem_upperHalfPlane_iff_exists_upperHalfPlaneAt {b : B} :
    b ∈ upperHalfPlane B ↔ ∃ γ > 0, b ∈ upperHalfPlaneAt B γ := Iff.rfl

/-- `lowerHalfPlane B` is the union of `lowerHalfPlaneAt B γ` over `γ > 0`. -/
theorem mem_lowerHalfPlane_iff_exists_lowerHalfPlaneAt {b : B} :
    b ∈ lowerHalfPlane B ↔ ∃ γ > 0, b ∈ lowerHalfPlaneAt B γ := Iff.rfl

/-- Every `upperHalfPlaneAt B γ` with `γ > 0` lies in `upperHalfPlane B`. -/
theorem upperHalfPlaneAt_subset_upperHalfPlane {γ : ℝ} (hγ : 0 < γ) :
    upperHalfPlaneAt B γ ⊆ upperHalfPlane B :=
  fun _ hb ↦ ⟨γ, hγ, hb⟩

/-- Every `lowerHalfPlaneAt B γ` with `γ > 0` lies in `lowerHalfPlane B`. -/
theorem lowerHalfPlaneAt_subset_lowerHalfPlane {γ : ℝ} (hγ : 0 < γ) :
    lowerHalfPlaneAt B γ ⊆ lowerHalfPlane B :=
  fun _ hb ↦ ⟨γ, hγ, hb⟩

/-- Negation swaps `upperHalfPlaneAt` and `lowerHalfPlaneAt`. -/
@[simp]
theorem neg_mem_lowerHalfPlaneAt_iff {γ : ℝ} {b : B} :
    -b ∈ lowerHalfPlaneAt B γ ↔ b ∈ upperHalfPlaneAt B γ := by
  simp [lowerHalfPlaneAt_def, upperHalfPlaneAt_def]

/-- Negation swaps `lowerHalfPlaneAt` and `upperHalfPlaneAt`. -/
@[simp]
theorem neg_mem_upperHalfPlaneAt_iff {γ : ℝ} {b : B} :
    -b ∈ upperHalfPlaneAt B γ ↔ b ∈ lowerHalfPlaneAt B γ := by
  simp [lowerHalfPlaneAt_def, upperHalfPlaneAt_def]

/-- Negation swaps `upperHalfPlane` and `lowerHalfPlane`. -/
@[simp]
theorem neg_mem_lowerHalfPlane_iff {b : B} :
    -b ∈ lowerHalfPlane B ↔ b ∈ upperHalfPlane B := by
  simp [lowerHalfPlane_def, upperHalfPlane_def]

/-- Negation swaps `lowerHalfPlane` and `upperHalfPlane`. -/
@[simp]
theorem neg_mem_upperHalfPlane_iff {b : B} :
    -b ∈ upperHalfPlane B ↔ b ∈ lowerHalfPlane B := by
  simp [lowerHalfPlane_def, upperHalfPlane_def]

omit [PartialOrder B] in
private lemma imaginaryPart_star_coe (b : B) : (ℑ (star b) : B) = -(ℑ b : B) := by
  rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_star,
    ← neg_sub b (star b), smul_neg, smul_neg]

/-- Adjoint `star` swaps `upperHalfPlaneAt` and `lowerHalfPlaneAt`. -/
@[simp]
theorem star_mem_lowerHalfPlaneAt_iff {γ : ℝ} {b : B} :
    star b ∈ lowerHalfPlaneAt B γ ↔ b ∈ upperHalfPlaneAt B γ := by
  simp [lowerHalfPlaneAt_def, upperHalfPlaneAt_def, imaginaryPart_star_coe]

/-- Adjoint `star` swaps `lowerHalfPlaneAt` and `upperHalfPlaneAt`. -/
@[simp]
theorem star_mem_upperHalfPlaneAt_iff {γ : ℝ} {b : B} :
    star b ∈ upperHalfPlaneAt B γ ↔ b ∈ lowerHalfPlaneAt B γ := by
  simp [lowerHalfPlaneAt_def, upperHalfPlaneAt_def, imaginaryPart_star_coe]

/-- Adjoint `star` swaps `upperHalfPlane` and `lowerHalfPlane`. -/
@[simp]
theorem star_mem_lowerHalfPlane_iff {b : B} :
    star b ∈ lowerHalfPlane B ↔ b ∈ upperHalfPlane B := by
  simp [lowerHalfPlane_def, upperHalfPlane_def, imaginaryPart_star_coe]

/-- Adjoint `star` swaps `lowerHalfPlane` and `upperHalfPlane`. -/
@[simp]
theorem star_mem_upperHalfPlane_iff {b : B} :
    star b ∈ upperHalfPlane B ↔ b ∈ lowerHalfPlane B := by
  simp [lowerHalfPlane_def, upperHalfPlane_def, imaginaryPart_star_coe]

section Ordered

variable [StarOrderedRing B]

/-- Monotonicity of `upperHalfPlaneAt B γ` in `γ`. -/
theorem upperHalfPlaneAt_anti {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    upperHalfPlaneAt B γ₂ ⊆ upperHalfPlaneAt B γ₁ := fun _ hb ↦ by
  refine le_trans ?_ hb
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right h zero_le_one

/-- Monotonicity of `lowerHalfPlaneAt B γ` in `γ`. -/
theorem lowerHalfPlaneAt_anti {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    lowerHalfPlaneAt B γ₂ ⊆ lowerHalfPlaneAt B γ₁ := fun _ hb ↦ by
  refine le_trans ?_ hb
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right h zero_le_one

/-- Characterization of `upperHalfPlane B` via strict positivity of `(ℑ b : B)`. -/
theorem mem_upperHalfPlane_iff_isStrictlyPositive {b : B} :
    b ∈ upperHalfPlane B ↔ IsStrictlyPositive (ℑ b : B) := by
  obtain hsub | hnontriv := subsingleton_or_nontrivial B
  · simp only [mem_upperHalfPlane_iff, Subsingleton.elim (ℑ b : B) 0]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨1, one_pos, le_of_eq (Subsingleton.elim _ _)⟩⟩
    rw [IsStrictlyPositive.iff_of_unital]
    exact ⟨le_rfl, isUnit_of_subsingleton _⟩
  · rw [mem_upperHalfPlane_iff, CFC.exists_pos_algebraMap_le_iff _ (ℑ b).property,
      _root_.CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos]
    exact ⟨fun h ↦ ⟨(ℑ b).property, h⟩, fun h ↦ h.2⟩

/-- Characterization of `lowerHalfPlane B` via strict positivity of `-(ℑ b : B)`. -/
theorem mem_lowerHalfPlane_iff_isStrictlyPositive {b : B} :
    b ∈ lowerHalfPlane B ↔ IsStrictlyPositive (-(ℑ b : B)) := by
  rw [← neg_mem_upperHalfPlane_iff, mem_upperHalfPlane_iff_isStrictlyPositive]
  simp

/-- The imaginary part of an element in `upperHalfPlane B` is strictly positive. -/
theorem isStrictlyPositive_im_of_mem_upperHalfPlane {b : B} (hb : b ∈ upperHalfPlane B) :
    IsStrictlyPositive (ℑ b : B) :=
  mem_upperHalfPlane_iff_isStrictlyPositive.mp hb

/-- The imaginary part of an element in `upperHalfPlane B` is a unit. -/
theorem isUnit_im_of_mem_upperHalfPlane {b : B} (hb : b ∈ upperHalfPlane B) :
    IsUnit (ℑ b : B) :=
  (isStrictlyPositive_im_of_mem_upperHalfPlane hb).isUnit

/-- The imaginary part of an element in `lowerHalfPlane B` is a unit. -/
theorem isUnit_im_of_mem_lowerHalfPlane {b : B} (hb : b ∈ lowerHalfPlane B) :
    IsUnit (ℑ b : B) := by
  rw [← IsUnit.neg_iff]
  exact (mem_lowerHalfPlane_iff_isStrictlyPositive.mp hb).isUnit

/-- In a nontrivial unital C⋆-algebra, an element `b ∈ upperHalfPlane B` satisfies the sharp
scalar lower bound `algebraMap ℝ B ‖((ℑ b : B))⁻¹ʳ‖⁻¹ ≤ (ℑ b : B)`. -/
theorem algebraMap_norm_inv_im_le_im_of_mem_upperHalfPlane [Nontrivial B]
    {b : B} (hb : b ∈ upperHalfPlane B) :
    algebraMap ℝ B ‖((ℑ b : B))⁻¹ʳ‖⁻¹ ≤ (ℑ b : B) := by
  have hpos : IsStrictlyPositive (ℑ b : B) := isStrictlyPositive_im_of_mem_upperHalfPlane hb
  have hinv_pos : IsStrictlyPositive ((ℑ b : B)⁻¹ʳ) := hpos.ringInverse
  have hnorm_pos : 0 < ‖((ℑ b : B))⁻¹ʳ‖ := norm_pos_iff.mpr hinv_pos.isUnit.ne_zero
  have hle : ((ℑ b : B)⁻¹ʳ) ≤ algebraMap ℝ B ‖((ℑ b : B))⁻¹ʳ‖ :=
    hinv_pos.isSelfAdjoint.le_algebraMap_norm_self
  have hanti := _root_.CStarAlgebra.ringInverse_le_ringInverse hle hinv_pos
  have hmap_inv : (algebraMap ℝ B ‖((ℑ b : B))⁻¹ʳ‖)⁻¹ʳ = algebraMap ℝ B ‖((ℑ b : B))⁻¹ʳ‖⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hunit : IsUnit (‖((ℑ b : B))⁻¹ʳ‖ • (1 : B)) :=
      (isStrictlyPositive_one.smul hnorm_pos).isUnit
    have hmul : (‖((ℑ b : B))⁻¹ʳ‖ • (1 : B)) * (‖((ℑ b : B))⁻¹ʳ‖⁻¹ • (1 : B)) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hnorm_pos.ne', one_mul, one_smul]
    simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hunit).mpr hmul.symm
  rw [Ring.inverse_inverse hpos.isUnit, hmap_inv] at hanti
  exact hanti

/-- In a nontrivial unital C⋆-algebra, every `b ∈ upperHalfPlane B` lies in `upperHalfPlaneAt B`
at height `‖((ℑ b : B))⁻¹ʳ‖⁻¹ > 0`. -/
theorem mem_upperHalfPlaneAt_norm_inv_im_of_mem_upperHalfPlane [Nontrivial B]
    {b : B} (hb : b ∈ upperHalfPlane B) :
    b ∈ upperHalfPlaneAt B ‖((ℑ b : B))⁻¹ʳ‖⁻¹ :=
  algebraMap_norm_inv_im_le_im_of_mem_upperHalfPlane hb

end Ordered

end BasicAPI

section TopologyAndCone

variable {B : Type*} [CStarAlgebra B]

private lemma imaginaryPart_coe_continuous :
    Continuous (fun b : B ↦ (ℑ b : B)) := by
  have hlin : (fun b : B ↦ (ℑ b : B)) =
      fun b : B ↦ (-Complex.I) • (2 : ℝ)⁻¹ • (b - star b) := by
    ext1 b
    exact imaginaryPart_apply_coe b
  rw [hlin]
  exact ((continuous_id.sub continuous_star).const_smul (2 : ℝ)⁻¹).const_smul (-Complex.I)

/-- `ballHalfPlane b₀ σ` is open in `B`. -/
theorem isOpen_ballHalfPlane (b₀ : B) (σ : ℝ) : IsOpen (ballHalfPlane b₀ σ) :=
  Metric.isOpen_ball

variable [PartialOrder B]

/-- `upperHalfPlaneBall B ε R` is bounded in `B`. -/
theorem isBounded_upperHalfPlaneBall (ε R : ℝ) :
    Bornology.IsBounded (upperHalfPlaneBall B ε R) :=
  Metric.isBounded_ball.subset Set.inter_subset_right

variable [StarOrderedRing B]

/-- Quantitative ball inclusion in `upperHalfPlaneAt`: if `b ∈ upperHalfPlaneAt B γ`, then
`Metric.ball b δ ⊆ upperHalfPlaneAt B (γ - δ)`. -/
theorem ball_subset_upperHalfPlaneAt_sub {b : B} {γ δ : ℝ}
    (hb : b ∈ upperHalfPlaneAt B γ) :
    Metric.ball b δ ⊆ upperHalfPlaneAt B (γ - δ) := by
  intro c hc
  rw [Metric.mem_ball, dist_eq_norm] at hc
  rw [mem_upperHalfPlaneAt_iff] at hb ⊢
  have hnorm_im : ‖(ℑ (c - b) : B)‖ ≤ ‖c - b‖ := imaginaryPart.norm_le (c - b)
  have hle_im : -(algebraMap ℝ B ‖c - b‖) ≤ (ℑ (c - b) : B) := by
    have h1 : -(algebraMap ℝ B ‖(ℑ (c - b) : B)‖) ≤ (ℑ (c - b) : B) :=
      (ℑ (c - b)).property.neg_algebraMap_norm_le_self
    have h2 : algebraMap ℝ B ‖(ℑ (c - b) : B)‖ ≤ algebraMap ℝ B ‖c - b‖ := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right hnorm_im zero_le_one
    exact (neg_le_neg h2).trans h1
  have hdiff : -(algebraMap ℝ B δ) ≤ (ℑ (c - b) : B) := by
    have h2 : algebraMap ℝ B ‖c - b‖ ≤ algebraMap ℝ B δ := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right hc.le zero_le_one
    exact (neg_le_neg h2).trans hle_im
  have him_split : (ℑ c : B) = (ℑ b : B) + (ℑ (c - b) : B) := by
    have h := congrArg (fun x : selfAdjoint B ↦ (x : B)) (map_sub (ℑ : B →ₗ[ℝ] selfAdjoint B) c b)
    exact eq_add_of_sub_eq' h.symm
  rw [map_sub, sub_eq_add_neg, him_split]
  exact add_le_add hb hdiff

/-- If `b ∈ upperHalfPlaneAt B γ`, then `Metric.ball b γ ⊆ upperHalfPlane B`. -/
theorem ball_subset_upperHalfPlane_of_mem_upperHalfPlaneAt {b : B} {γ : ℝ}
    (hb : b ∈ upperHalfPlaneAt B γ) :
    Metric.ball b γ ⊆ upperHalfPlane B := by
  intro c hc
  rw [Metric.mem_ball, dist_eq_norm] at hc
  refine ⟨γ - ‖c - b‖, sub_pos.mpr hc, ?_⟩
  have hnorm_im : ‖(ℑ (c - b) : B)‖ ≤ ‖c - b‖ := imaginaryPart.norm_le (c - b)
  have hle_im : -(algebraMap ℝ B ‖c - b‖) ≤ (ℑ (c - b) : B) := by
    have h1 : -(algebraMap ℝ B ‖(ℑ (c - b) : B)‖) ≤ (ℑ (c - b) : B) :=
      (ℑ (c - b)).property.neg_algebraMap_norm_le_self
    have h2 : algebraMap ℝ B ‖(ℑ (c - b) : B)‖ ≤ algebraMap ℝ B ‖c - b‖ := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right hnorm_im zero_le_one
    exact (neg_le_neg h2).trans h1
  have him_split : (ℑ c : B) = (ℑ b : B) + (ℑ (c - b) : B) := by
    have h := congrArg (fun x : selfAdjoint B ↦ (x : B)) (map_sub (ℑ : B →ₗ[ℝ] selfAdjoint B) c b)
    exact eq_add_of_sub_eq' h.symm
  rw [map_sub, sub_eq_add_neg, him_split]
  exact add_le_add hb hle_im

/-- `upperHalfPlane B` is open in `B`. -/
theorem isOpen_upperHalfPlane : IsOpen (upperHalfPlane B) := by
  rw [Metric.isOpen_iff]
  intro b ⟨γ, hγ, hb⟩
  exact ⟨γ, hγ, ball_subset_upperHalfPlane_of_mem_upperHalfPlaneAt hb⟩

/-- `lowerHalfPlane B` is open in `B`. -/
theorem isOpen_lowerHalfPlane : IsOpen (lowerHalfPlane B) := by
  have heq : lowerHalfPlane B = (Neg.neg) ⁻¹' upperHalfPlane B := by
    ext b
    simp
  rw [heq]
  exact isOpen_upperHalfPlane.preimage continuous_neg

/-- `upperHalfPlaneAt B γ` is closed in `B`. -/
theorem isClosed_upperHalfPlaneAt (γ : ℝ) : IsClosed (upperHalfPlaneAt B γ) := by
  have heq : upperHalfPlaneAt B γ = (fun b : B ↦ (ℑ b : B) - algebraMap ℝ B γ) ⁻¹' Set.Ici 0 := by
    ext b
    simp [upperHalfPlaneAt_def, sub_nonneg]
  rw [heq]
  exact isClosed_Ici.preimage (imaginaryPart_coe_continuous.sub continuous_const)

/-- `lowerHalfPlaneAt B γ` is closed in `B`. -/
theorem isClosed_lowerHalfPlaneAt (γ : ℝ) : IsClosed (lowerHalfPlaneAt B γ) := by
  have heq : lowerHalfPlaneAt B γ = (Neg.neg) ⁻¹' upperHalfPlaneAt B γ := by
    ext b
    simp
  rw [heq]
  exact (isClosed_upperHalfPlaneAt γ).preimage continuous_neg

/-- `ballHalfPlane b₀ σ` lies inside `upperHalfPlaneAt B ((1 - σ) * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹)` when
`b₀ ∈ upperHalfPlane B` and `Nontrivial B`. -/
theorem ballHalfPlane_subset_upperHalfPlaneAt [Nontrivial B] {b₀ : B} {σ : ℝ}
    (hb₀ : b₀ ∈ upperHalfPlane B) :
    ballHalfPlane b₀ σ ⊆ upperHalfPlaneAt B ((1 - σ) * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹) := by
  have hsub := ball_subset_upperHalfPlaneAt_sub
    (δ := σ * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹) (mem_upperHalfPlaneAt_norm_inv_im_of_mem_upperHalfPlane hb₀)
  refine hsub.trans ?_
  intro b hb
  simpa only [mem_upperHalfPlaneAt_iff, show ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹ - σ * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹ =
    (1 - σ) * ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹ by ring] using hb

/-- `ballHalfPlane b₀ σ` lies inside `upperHalfPlane B` when `b₀ ∈ upperHalfPlane B` and `σ ≤ 1`. -/
theorem ballHalfPlane_subset_upperHalfPlane {b₀ : B} {σ : ℝ}
    (hb₀ : b₀ ∈ upperHalfPlane B) (hσ : σ ≤ 1) :
    ballHalfPlane b₀ σ ⊆ upperHalfPlane B := by
  obtain hsub | hnontriv := subsingleton_or_nontrivial B
  · intro b hb
    rw [mem_ballHalfPlane_iff, Subsingleton.elim b b₀, sub_self, norm_zero,
      Subsingleton.elim ((ℑ b₀ : B)⁻¹ʳ) 0, norm_zero, inv_zero, mul_zero] at hb
    exact absurd hb (lt_irrefl 0)
  · intro b hb
    rw [mem_ballHalfPlane_iff] at hb
    have hpos : 0 < ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (isUnit_im_of_mem_upperHalfPlane hb₀).ringInverse.ne_zero)
    by_cases hσ0 : σ ≤ 0
    · have hnorm_neg : ‖b - b₀‖ < 0 := hb.trans_le (mul_nonpos_of_nonpos_of_nonneg hσ0 hpos.le)
      exact absurd hnorm_neg (not_lt_of_ge (norm_nonneg _))
    · have hmem := ball_subset_upperHalfPlane_of_mem_upperHalfPlaneAt
        (mem_upperHalfPlaneAt_norm_inv_im_of_mem_upperHalfPlane hb₀)
      refine hmem (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm]
      exact hb.trans_le (mul_le_of_le_one_left hpos.le hσ)

/-- In a nontrivial unital C⋆-algebra, `b₀ ∈ ballHalfPlane b₀ σ` whenever `b₀ ∈ upperHalfPlane B`
and `0 < σ`. -/
theorem mem_ballHalfPlane_self [Nontrivial B] {b₀ : B} {σ : ℝ}
    (hb₀ : b₀ ∈ upperHalfPlane B) (hσ : 0 < σ) :
    b₀ ∈ ballHalfPlane b₀ σ := by
  rw [mem_ballHalfPlane_iff, sub_self, norm_zero]
  have hpos : 0 < ‖((ℑ b₀ : B))⁻¹ʳ‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (isUnit_im_of_mem_upperHalfPlane hb₀).ringInverse.ne_zero)
  exact mul_pos hσ hpos

/-- `upperHalfPlaneAt B γ` is closed under addition with `upperHalfPlaneAt B δ`. -/
theorem add_mem_upperHalfPlaneAt {b₁ b₂ : B} {γ₁ γ₂ : ℝ}
    (hb₁ : b₁ ∈ upperHalfPlaneAt B γ₁) (hb₂ : b₂ ∈ upperHalfPlaneAt B γ₂) :
    b₁ + b₂ ∈ upperHalfPlaneAt B (γ₁ + γ₂) := by
  rw [mem_upperHalfPlaneAt_iff, map_add]
  have him : (ℑ (b₁ + b₂) : B) = (ℑ b₁ : B) + (ℑ b₂ : B) := by
    have h := congrArg (fun x : selfAdjoint B ↦ (x : B)) (map_add (ℑ : B →ₗ[ℝ] selfAdjoint B) b₁ b₂)
    exact h
  rw [him]
  exact add_le_add hb₁ hb₂

/-- `lowerHalfPlaneAt B γ` is closed under addition with `lowerHalfPlaneAt B δ`. -/
theorem add_mem_lowerHalfPlaneAt {b₁ b₂ : B} {γ₁ γ₂ : ℝ}
    (hb₁ : b₁ ∈ lowerHalfPlaneAt B γ₁) (hb₂ : b₂ ∈ lowerHalfPlaneAt B γ₂) :
    b₁ + b₂ ∈ lowerHalfPlaneAt B (γ₁ + γ₂) := by
  rw [← neg_mem_upperHalfPlaneAt_iff, neg_add]
  exact add_mem_upperHalfPlaneAt (neg_mem_upperHalfPlaneAt_iff.mpr hb₁)
    (neg_mem_upperHalfPlaneAt_iff.mpr hb₂)

/-- `upperHalfPlane B` is closed under addition. -/
theorem add_mem_upperHalfPlane {b₁ b₂ : B}
    (hb₁ : b₁ ∈ upperHalfPlane B) (hb₂ : b₂ ∈ upperHalfPlane B) :
    b₁ + b₂ ∈ upperHalfPlane B := by
  obtain ⟨γ₁, hγ₁, hb₁'⟩ := hb₁
  obtain ⟨γ₂, hγ₂, hb₂'⟩ := hb₂
  exact ⟨γ₁ + γ₂, add_pos hγ₁ hγ₂, add_mem_upperHalfPlaneAt hb₁' hb₂'⟩

/-- `lowerHalfPlane B` is closed under addition. -/
theorem add_mem_lowerHalfPlane {b₁ b₂ : B}
    (hb₁ : b₁ ∈ lowerHalfPlane B) (hb₂ : b₂ ∈ lowerHalfPlane B) :
    b₁ + b₂ ∈ lowerHalfPlane B := by
  rw [← neg_mem_upperHalfPlane_iff, neg_add]
  exact add_mem_upperHalfPlane (neg_mem_upperHalfPlane_iff.mpr hb₁)
    (neg_mem_upperHalfPlane_iff.mpr hb₂)

/-- Positive real scaling on `upperHalfPlaneAt B γ`. -/
theorem smul_mem_upperHalfPlaneAt {t γ : ℝ} (ht : 0 ≤ t) {b : B}
    (hb : b ∈ upperHalfPlaneAt B γ) :
    t • b ∈ upperHalfPlaneAt B (t * γ) := by
  rw [mem_upperHalfPlaneAt_iff, Algebra.algebraMap_eq_smul_one, mul_smul]
  have him : (ℑ (t • b) : B) = t • (ℑ b : B) := by
    have h := congrArg (fun x : selfAdjoint B ↦ (x : B)) (map_smul (ℑ : B →ₗ[ℝ] selfAdjoint B) t b)
    exact h
  rw [him, ← Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_left hb ht

/-- Positive real scaling preserves `upperHalfPlane B`. -/
theorem smul_mem_upperHalfPlane {t : ℝ} (ht : 0 < t) {b : B} (hb : b ∈ upperHalfPlane B) :
    t • b ∈ upperHalfPlane B := by
  obtain ⟨γ, hγ, hb'⟩ := hb
  exact ⟨t * γ, mul_pos ht hγ, smul_mem_upperHalfPlaneAt ht.le hb'⟩

/-- Positive real scaling preserves `lowerHalfPlane B`. -/
theorem smul_mem_lowerHalfPlane {t : ℝ} (ht : 0 < t) {b : B} (hb : b ∈ lowerHalfPlane B) :
    t • b ∈ lowerHalfPlane B := by
  rw [← neg_mem_upperHalfPlane_iff, ← smul_neg]
  exact smul_mem_upperHalfPlane ht (neg_mem_upperHalfPlane_iff.mpr hb)

/-- `upperHalfPlaneAt B γ` is convex over `ℝ`. -/
theorem convex_upperHalfPlaneAt (γ : ℝ) : Convex ℝ (upperHalfPlaneAt B γ) := by
  intro x hx y hy a b ha hb hab
  have h := add_mem_upperHalfPlaneAt (smul_mem_upperHalfPlaneAt ha hx)
    (smul_mem_upperHalfPlaneAt hb hy)
  have hcomb : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
  rwa [hcomb] at h

/-- `lowerHalfPlaneAt B γ` is convex over `ℝ`. -/
theorem convex_lowerHalfPlaneAt (γ : ℝ) : Convex ℝ (lowerHalfPlaneAt B γ) := by
  intro x hx y hy a b ha hb hab
  rw [← neg_mem_upperHalfPlaneAt_iff, neg_add, ← smul_neg, ← smul_neg]
  exact convex_upperHalfPlaneAt γ (neg_mem_upperHalfPlaneAt_iff.mpr hx)
    (neg_mem_upperHalfPlaneAt_iff.mpr hy) ha hb hab

/-- `upperHalfPlane B` is convex over `ℝ`. -/
theorem convex_upperHalfPlane : Convex ℝ (upperHalfPlane B) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨γ₁, hγ₁, hx'⟩ := hx
  obtain ⟨γ₂, hγ₂, hy'⟩ := hy
  refine ⟨a * γ₁ + b * γ₂, ?_, add_mem_upperHalfPlaneAt (smul_mem_upperHalfPlaneAt ha hx')
    (smul_mem_upperHalfPlaneAt hb hy')⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp [hγ₂]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hγ₁) (mul_nonneg hb hγ₂.le)

/-- `lowerHalfPlane B` is convex over `ℝ`. -/
theorem convex_lowerHalfPlane : Convex ℝ (lowerHalfPlane B) := by
  intro x hx y hy a b ha hb hab
  rw [← neg_mem_upperHalfPlane_iff, neg_add, ← smul_neg, ← smul_neg]
  exact convex_upperHalfPlane (neg_mem_upperHalfPlane_iff.mpr hx)
    (neg_mem_upperHalfPlane_iff.mpr hy) ha hb hab

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the left preserves `upperHalfPlaneAt B γ`. -/
@[simp]
theorem selfAdjoint_add_mem_upperHalfPlaneAt_iff {a b : B} (ha : IsSelfAdjoint a) {γ : ℝ} :
    a + b ∈ upperHalfPlaneAt B γ ↔ b ∈ upperHalfPlaneAt B γ := by
  have him : (ℑ (a + b) : B) = (ℑ b : B) := by
    have h := congrArg (fun x : selfAdjoint B ↦ (x : B)) (map_add (ℑ : B →ₗ[ℝ] selfAdjoint B) a b)
    rw [AddSubgroup.coe_add, ha.imaginaryPart, ZeroMemClass.coe_zero, zero_add] at h
    exact h
  rw [mem_upperHalfPlaneAt_iff, him]
  rfl

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the right preserves `upperHalfPlaneAt B γ`. -/
@[simp]
theorem add_selfAdjoint_mem_upperHalfPlaneAt_iff {a b : B} (ha : IsSelfAdjoint a) {γ : ℝ} :
    b + a ∈ upperHalfPlaneAt B γ ↔ b ∈ upperHalfPlaneAt B γ := by
  rw [add_comm]
  exact selfAdjoint_add_mem_upperHalfPlaneAt_iff ha

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the left preserves `upperHalfPlane B`. -/
@[simp]
theorem selfAdjoint_add_mem_upperHalfPlane_iff {a b : B} (ha : IsSelfAdjoint a) :
    a + b ∈ upperHalfPlane B ↔ b ∈ upperHalfPlane B := by
  rw [mem_upperHalfPlane_iff_exists_upperHalfPlaneAt,
    mem_upperHalfPlane_iff_exists_upperHalfPlaneAt]
  simp only [selfAdjoint_add_mem_upperHalfPlaneAt_iff ha]

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the right preserves `upperHalfPlane B`. -/
@[simp]
theorem add_selfAdjoint_mem_upperHalfPlane_iff {a b : B} (ha : IsSelfAdjoint a) :
    b + a ∈ upperHalfPlane B ↔ b ∈ upperHalfPlane B := by
  rw [add_comm]
  exact selfAdjoint_add_mem_upperHalfPlane_iff ha

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the left preserves `lowerHalfPlaneAt B γ`. -/
@[simp]
theorem selfAdjoint_add_mem_lowerHalfPlaneAt_iff {a b : B} (ha : IsSelfAdjoint a) {γ : ℝ} :
    a + b ∈ lowerHalfPlaneAt B γ ↔ b ∈ lowerHalfPlaneAt B γ := by
  rw [← neg_mem_upperHalfPlaneAt_iff, neg_add,
    selfAdjoint_add_mem_upperHalfPlaneAt_iff ha.neg, neg_mem_upperHalfPlaneAt_iff]

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the right preserves `lowerHalfPlaneAt B γ`. -/
@[simp]
theorem add_selfAdjoint_mem_lowerHalfPlaneAt_iff {a b : B} (ha : IsSelfAdjoint a) {γ : ℝ} :
    b + a ∈ lowerHalfPlaneAt B γ ↔ b ∈ lowerHalfPlaneAt B γ := by
  rw [add_comm]
  exact selfAdjoint_add_mem_lowerHalfPlaneAt_iff ha

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the left preserves `lowerHalfPlane B`. -/
@[simp]
theorem selfAdjoint_add_mem_lowerHalfPlane_iff {a b : B} (ha : IsSelfAdjoint a) :
    a + b ∈ lowerHalfPlane B ↔ b ∈ lowerHalfPlane B := by
  rw [← neg_mem_upperHalfPlane_iff, neg_add,
    selfAdjoint_add_mem_upperHalfPlane_iff ha.neg, neg_mem_upperHalfPlane_iff]

omit [StarOrderedRing B] in
/-- Adding a self-adjoint element on the right preserves `lowerHalfPlane B`. -/
@[simp]
theorem add_selfAdjoint_mem_lowerHalfPlane_iff {a b : B} (ha : IsSelfAdjoint a) :
    b + a ∈ lowerHalfPlane B ↔ b ∈ lowerHalfPlane B := by
  rw [add_comm]
  exact selfAdjoint_add_mem_lowerHalfPlane_iff ha

/-- Adding an element with nonnegative imaginary part stays in `upperHalfPlaneAt B γ`. -/
theorem add_mem_upperHalfPlaneAt_of_nonneg_im {b h : B} {γ : ℝ}
    (hb : b ∈ upperHalfPlaneAt B γ) (hh : 0 ≤ (ℑ h : B)) :
    b + h ∈ upperHalfPlaneAt B γ := by
  have h1 : h ∈ upperHalfPlaneAt B 0 := by simpa [upperHalfPlaneAt_def] using hh
  simpa using add_mem_upperHalfPlaneAt hb h1

/-- Adding an element with nonnegative imaginary part stays in `upperHalfPlane B`. -/
theorem add_mem_upperHalfPlane_of_nonneg_im {b h : B}
    (hb : b ∈ upperHalfPlane B) (hh : 0 ≤ (ℑ h : B)) :
    b + h ∈ upperHalfPlane B := by
  obtain ⟨γ, hγ, hb'⟩ := hb
  exact ⟨γ, hγ, add_mem_upperHalfPlaneAt_of_nonneg_im hb' hh⟩

/-- `upperHalfPlaneBall B ε R` is open in `B`. -/
theorem isOpen_upperHalfPlaneBall (ε R : ℝ) : IsOpen (upperHalfPlaneBall B ε R) :=
  (isOpen_upperHalfPlane.preimage (continuous_id.sub continuous_const)).inter Metric.isOpen_ball

/-- `upperHalfPlaneBall B ε R` is convex over `ℝ`. -/
theorem convex_upperHalfPlaneBall (ε R : ℝ) : Convex ℝ (upperHalfPlaneBall B ε R) := by
  refine Convex.inter ?_ (convex_ball (0 : B) R)
  intro x hx y hy a b ha hb hab
  have hcomb : a • x + b • y - Complex.I • algebraMap ℝ B ε =
      a • (x - Complex.I • algebraMap ℝ B ε) + b • (y - Complex.I • algebraMap ℝ B ε) := by
    simp only [smul_sub]
    calc a • x + b • y - Complex.I • algebraMap ℝ B ε
        = a • x + b • y - (a + b) • (Complex.I • algebraMap ℝ B ε) := by rw [hab, one_smul]
      _ = a • x - a • (Complex.I • algebraMap ℝ B ε) +
            (b • y - b • (Complex.I • algebraMap ℝ B ε)) := by
          rw [add_smul]; abel
  rw [Set.mem_ofPred_eq, hcomb]
  exact convex_upperHalfPlane hx hy ha hb hab

omit [PartialOrder B] [StarOrderedRing B] in
private lemma isSelfAdjoint_algebraMap_real (r : ℝ) : IsSelfAdjoint (algebraMap ℝ B r) := by
  rw [Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, star_one, star_trivial]

omit [PartialOrder B] [StarOrderedRing B] in
private lemma imaginaryPart_I_smul_algebraMap (ε : ℝ) :
    (ℑ (Complex.I • algebraMap ℝ B ε) : B) = algebraMap ℝ B ε := by
  have hsa : IsSelfAdjoint (algebraMap ℝ B ε) := isSelfAdjoint_algebraMap_real ε
  rw [imaginaryPart_apply_coe, star_smul, Complex.star_def, Complex.conj_I, hsa.star_eq,
    ← sub_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  have hcoeff : -Complex.I * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.I - -Complex.I) = 1 := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hcoeff, one_smul]

/-- Every element of `upperHalfPlaneBall B ε R` lies in `upperHalfPlaneAt B ε`. -/
theorem upperHalfPlaneBall_subset_upperHalfPlaneAt (ε R : ℝ) :
    upperHalfPlaneBall B ε R ⊆ upperHalfPlaneAt B ε := by
  intro b hb
  rw [mem_upperHalfPlaneBall_iff] at hb
  obtain ⟨δ, hδ, hle⟩ := hb.1
  have him : (ℑ (b - Complex.I • algebraMap ℝ B ε) : B) = (ℑ b : B) - algebraMap ℝ B ε := by
    have h1 := congrArg (fun x : selfAdjoint B ↦ (x : B))
      (map_sub (ℑ : B →ₗ[ℝ] selfAdjoint B) b (Complex.I • algebraMap ℝ B ε))
    rw [AddSubgroupClass.coe_sub, imaginaryPart_I_smul_algebraMap] at h1
    exact h1
  rw [him, le_sub_iff_add_le, ← map_add] at hle
  refine le_trans ?_ hle
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right (by linarith) zero_le_one

/-- Every element of `upperHalfPlaneBall B ε R` lies in `upperHalfPlane B` when `0 < ε`. -/
theorem upperHalfPlaneBall_subset_upperHalfPlane {ε R : ℝ} (hε : 0 < ε) :
    upperHalfPlaneBall B ε R ⊆ upperHalfPlane B :=
  (upperHalfPlaneBall_subset_upperHalfPlaneAt ε R).trans
    (upperHalfPlaneAt_subset_upperHalfPlane hε)

/-- Membership criterion for `upperHalfPlaneBall B ε R`: if `b ∈ upperHalfPlaneAt B γ` with
`ε < γ` and `‖b‖ < R`, then `b ∈ upperHalfPlaneBall B ε R`. -/
theorem mem_upperHalfPlaneBall_of_mem_upperHalfPlaneAt {b : B} {ε γ R : ℝ}
    (hεγ : ε < γ) (hb : b ∈ upperHalfPlaneAt B γ) (hnorm : ‖b‖ < R) :
    b ∈ upperHalfPlaneBall B ε R := by
  refine mem_upperHalfPlaneBall_iff.mpr ⟨⟨γ - ε, sub_pos.mpr hεγ, ?_⟩, hnorm⟩
  have h1 := congrArg (fun x : selfAdjoint B ↦ (x : B))
    (map_sub (ℑ : B →ₗ[ℝ] selfAdjoint B) b (Complex.I • algebraMap ℝ B ε))
  rw [AddSubgroupClass.coe_sub, imaginaryPart_I_smul_algebraMap] at h1
  rw [h1, map_sub]
  exact sub_le_sub_right hb (algebraMap ℝ B ε)

end TopologyAndCone

section Inversion

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder B] [StarOrderedRing B] in
/-- For any unit `b : B`, `-(ℑ (b⁻¹ʳ) : B) = b⁻¹ʳ * (ℑ b : B) * star (b⁻¹ʳ)`. -/
theorem imaginaryPart_neg_ringInverse_eq_mul_im_mul_star {b : B} (hb : IsUnit b) :
    -(ℑ (b⁻¹ʳ) : B) = b⁻¹ʳ * (ℑ b : B) * star (b⁻¹ʳ) := by
  have hinv_l : b⁻¹ʳ * b = 1 := Ring.inverse_mul_cancel b hb
  have hstar_r : star b * star (b⁻¹ʳ) = 1 := by
    rw [← star_mul, hinv_l, star_one]
  have hsub : b⁻¹ʳ - star (b⁻¹ʳ) = b⁻¹ʳ * (star b - b) * star (b⁻¹ʳ) := by
    calc b⁻¹ʳ - star (b⁻¹ʳ)
        = b⁻¹ʳ * 1 - 1 * star (b⁻¹ʳ) := by rw [mul_one, one_mul]
      _ = b⁻¹ʳ * (star b * star (b⁻¹ʳ)) - (b⁻¹ʳ * b) * star (b⁻¹ʳ) := by
          rw [hstar_r, hinv_l]
      _ = b⁻¹ʳ * (star b - b) * star (b⁻¹ʳ) := by noncomm_ring
  have him_b : (ℑ b : B) = Complex.I • (2 : ℝ)⁻¹ • (star b - b) := by
    rw [imaginaryPart_apply_coe, ← neg_sub (star b) b, smul_neg, smul_neg, ← neg_smul, neg_neg]
  have him_inv : -(ℑ (b⁻¹ʳ) : B) = Complex.I • (2 : ℝ)⁻¹ • (b⁻¹ʳ - star (b⁻¹ʳ)) := by
    rw [imaginaryPart_apply_coe, ← neg_smul, neg_neg]
  rw [him_inv, hsub, him_b]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

omit [PartialOrder B] [StarOrderedRing B] in
/-- For any unit `b : B`, `-(ℑ (b⁻¹ʳ) : B) = star (b⁻¹ʳ) * (ℑ b : B) * b⁻¹ʳ`. -/
theorem imaginaryPart_neg_ringInverse_eq_star_mul_im_mul {b : B} (hb : IsUnit b) :
    -(ℑ (b⁻¹ʳ) : B) = star (b⁻¹ʳ) * (ℑ b : B) * b⁻¹ʳ := by
  have hinv_r : b * b⁻¹ʳ = 1 := Ring.mul_inverse_cancel b hb
  have hstar_l : star (b⁻¹ʳ) * star b = 1 := by
    rw [← star_mul, hinv_r, star_one]
  have hsub : b⁻¹ʳ - star (b⁻¹ʳ) = star (b⁻¹ʳ) * (star b - b) * b⁻¹ʳ := by
    calc b⁻¹ʳ - star (b⁻¹ʳ)
        = 1 * b⁻¹ʳ - star (b⁻¹ʳ) * 1 := by rw [one_mul, mul_one]
      _ = (star (b⁻¹ʳ) * star b) * b⁻¹ʳ - star (b⁻¹ʳ) * (b * b⁻¹ʳ) := by
          rw [hstar_l, hinv_r]
      _ = star (b⁻¹ʳ) * (star b - b) * b⁻¹ʳ := by noncomm_ring
  have him_b : (ℑ b : B) = Complex.I • (2 : ℝ)⁻¹ • (star b - b) := by
    rw [imaginaryPart_apply_coe, ← neg_sub (star b) b, smul_neg, smul_neg, ← neg_smul, neg_neg]
  have him_inv : -(ℑ (b⁻¹ʳ) : B) = Complex.I • (2 : ℝ)⁻¹ • (b⁻¹ʳ - star (b⁻¹ʳ)) := by
    rw [imaginaryPart_apply_coe, ← neg_smul, neg_neg]
  rw [him_inv, hsub, him_b]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private lemma isUnit_and_norm_ringInverse_of_c_add_I {c : B} (hc : IsSelfAdjoint c) :
    IsUnit (c + Complex.I • (1 : B)) ∧ ‖(c + Complex.I • (1 : B))⁻¹ʳ‖ ≤ 1 := by
  have hI_sq : (Complex.I • (1 : B)) * (Complex.I • (1 : B)) = -1 := by
    rw [Algebra.mul_smul_comm, mul_one, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hIc : (Complex.I • (1 : B)) * c = Complex.I • c := by
    rw [Algebra.smul_mul_assoc, one_mul]
  have hcI : c * (Complex.I • (1 : B)) = Complex.I • c := by
    rw [Algebra.mul_smul_comm, mul_one]
  have hprod_pos : (c + Complex.I • (1 : B)) * (c - Complex.I • (1 : B)) = c ^ 2 + 1 := by
    rw [mul_sub, add_mul, add_mul, hcI, hIc, hI_sq, ← sq]
    abel
  have hprod_rev : (c - Complex.I • (1 : B)) * (c + Complex.I • (1 : B)) = c ^ 2 + 1 := by
    rw [sub_mul, mul_add, mul_add, hcI, hIc, hI_sq, ← sq]
    abel
  have hcomm : Commute (c + Complex.I • (1 : B)) (c - Complex.I • (1 : B)) :=
    hprod_pos.trans hprod_rev.symm
  have hsq_nonneg : 0 ≤ c ^ 2 := hc.sq_nonneg
  have h1_le : (1 : B) ≤ c ^ 2 + 1 := le_add_of_nonneg_left hsq_nonneg
  have hpos_prod : IsStrictlyPositive (c ^ 2 + 1) := isStrictlyPositive_one.of_le h1_le
  have hunit_prod : IsUnit ((c + Complex.I • (1 : B)) * (c - Complex.I • (1 : B))) :=
    hprod_pos ▸ hpos_prod.isUnit
  have hu : IsUnit (c + Complex.I • (1 : B)) :=
    (hcomm.isUnit_mul_iff.mp hunit_prod).1
  refine ⟨hu, ?_⟩
  have hstar_eq : star (c + Complex.I • (1 : B)) = c - Complex.I • (1 : B) := by
    rw [star_add, hc.star_eq, star_smul, Complex.star_def, Complex.conj_I, star_one, neg_smul,
      sub_eq_add_neg]
  have hstar_prod : star (c + Complex.I • (1 : B)) * (c + Complex.I • (1 : B)) = c ^ 2 + 1 := by
    rw [hstar_eq, hprod_rev]
  have hinv_star :
      ((c + Complex.I • (1 : B))⁻¹ʳ) * star ((c + Complex.I • (1 : B))⁻¹ʳ) =
        (c ^ 2 + 1)⁻¹ʳ := by
    rw [← Ring.inverse_star, ← Ring.inverse_mul (Or.inr hu), hstar_prod]
  have hle_one : (c ^ 2 + 1)⁻¹ʳ ≤ (1 : B) := by
    have h := _root_.CStarAlgebra.ringInverse_le_ringInverse h1_le isStrictlyPositive_one
    simpa [Ring.inverse_one] using h
  have hnorm_sq : ‖(c + Complex.I • (1 : B))⁻¹ʳ‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_self_mul_star, hinv_star]
    have hnn : 0 ≤ (c ^ 2 + 1)⁻¹ʳ := hpos_prod.ringInverse.nonneg
    exact (_root_.CStarAlgebra.norm_le_one_iff_of_nonneg _ hnn).mpr hle_one
  nlinarith [norm_nonneg ((c + Complex.I • (1 : B))⁻¹ʳ)]

private lemma cfc_sqrt_conjugate_eq_of_mem_upperHalfPlane {b : B}
    (hb : b ∈ upperHalfPlane B) :
    let y : B := (ℑ b : B)
    let u : B := CFC.sqrt y
    let c : B := u⁻¹ʳ * (ℜ b : B) * u⁻¹ʳ
    IsSelfAdjoint c ∧ IsUnit u ∧ u * u = y ∧ b = u * (c + Complex.I • 1) * u := by
  have hy_pos : IsStrictlyPositive (ℑ b : B) := isStrictlyPositive_im_of_mem_upperHalfPlane hb
  set y : B := (ℑ b : B)
  set u : B := CFC.sqrt y
  set c : B := u⁻¹ʳ * (ℜ b : B) * u⁻¹ʳ
  have hu_pos : IsStrictlyPositive u := hy_pos.sqrt
  have hu_unit : IsUnit u := hu_pos.isUnit
  have hu_inv_sa : IsSelfAdjoint u⁻¹ʳ := hu_pos.ringInverse.isSelfAdjoint
  have hu_sq : u * u = y := CFC.sqrt_mul_sqrt_self y hy_pos.nonneg
  have hc_sa : IsSelfAdjoint c := by
    change star (u⁻¹ʳ * (ℜ b : B) * u⁻¹ʳ) = u⁻¹ʳ * (ℜ b : B) * u⁻¹ʳ
    rw [star_mul, star_mul, hu_inv_sa.star_eq, (ℜ b).property.star_eq, mul_assoc]
  have hb_eq : b = u * (c + Complex.I • 1) * u := by
    have hcancel_l : u * u⁻¹ʳ = 1 := Ring.mul_inverse_cancel u hu_unit
    have hcancel_r : u⁻¹ʳ * u = 1 := Ring.inverse_mul_cancel u hu_unit
    calc b = (ℜ b : B) + Complex.I • y := (realPart_add_I_smul_imaginaryPart b).symm
      _ = 1 * (ℜ b : B) * 1 + Complex.I • (u * u) := by rw [one_mul, mul_one, hu_sq]
      _ = (u * u⁻¹ʳ) * (ℜ b : B) * (u⁻¹ʳ * u) + u * (Complex.I • 1) * u := by
          rw [hcancel_l, hcancel_r, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
            mul_one]
      _ = u * (c + Complex.I • 1) * u := by
          dsimp only [c]
          noncomm_ring
  exact ⟨hc_sa, hu_unit, hu_sq, hb_eq⟩

/-- Every element of `upperHalfPlane B` is a unit (`IsUnit b`). -/
theorem isUnit_of_mem_upperHalfPlane {b : B} (hb : b ∈ upperHalfPlane B) : IsUnit b := by
  obtain ⟨hc_sa, hu_unit, _, hb_eq⟩ := cfc_sqrt_conjugate_eq_of_mem_upperHalfPlane hb
  have hw := (isUnit_and_norm_ringInverse_of_c_add_I hc_sa).1
  rw [hb_eq]
  exact (hu_unit.mul hw).mul hu_unit

/-- Every element of `lowerHalfPlane B` is a unit (`IsUnit b`). -/
theorem isUnit_of_mem_lowerHalfPlane {b : B} (hb : b ∈ lowerHalfPlane B) : IsUnit b := by
  rw [← IsUnit.neg_iff]
  exact isUnit_of_mem_upperHalfPlane (neg_mem_upperHalfPlane_iff.mpr hb)

/-- Sharp norm inequality on `upperHalfPlane B`: `‖b⁻¹ʳ‖ ≤ ‖((ℑ b : B))⁻¹ʳ‖`. -/
theorem norm_ringInverse_le_norm_im_ringInverse_of_mem_upperHalfPlane
    {b : B} (hb : b ∈ upperHalfPlane B) :
    ‖b⁻¹ʳ‖ ≤ ‖((ℑ b : B))⁻¹ʳ‖ := by
  obtain ⟨hc_sa, hu_unit, hu_sq, hb_eq⟩ := cfc_sqrt_conjugate_eq_of_mem_upperHalfPlane hb
  set y : B := (ℑ b : B)
  set u : B := CFC.sqrt y
  set c : B := u⁻¹ʳ * (ℜ b : B) * u⁻¹ʳ
  obtain ⟨_, hw_norm⟩ := isUnit_and_norm_ringInverse_of_c_add_I hc_sa
  have hinv_eq : b⁻¹ʳ = u⁻¹ʳ * (c + Complex.I • 1)⁻¹ʳ * u⁻¹ʳ := by
    rw [hb_eq, Ring.inverse_mul (Or.inr hu_unit), Ring.inverse_mul (Or.inl hu_unit), mul_assoc]
  have hu_inv_sa : IsSelfAdjoint u⁻¹ʳ :=
    (isStrictlyPositive_im_of_mem_upperHalfPlane hb).sqrt.ringInverse.isSelfAdjoint
  have hu_inv_sq : u⁻¹ʳ * u⁻¹ʳ = y⁻¹ʳ := by
    rw [← hu_sq, Ring.inverse_mul (Or.inl hu_unit)]
  have hnorm_u_sq : ‖u⁻¹ʳ‖ * ‖u⁻¹ʳ‖ = ‖y⁻¹ʳ‖ := by
    rw [← hu_inv_sq, ← CStarRing.norm_star_mul_self, hu_inv_sa.star_eq]
  calc ‖b⁻¹ʳ‖ = ‖u⁻¹ʳ * (c + Complex.I • 1)⁻¹ʳ * u⁻¹ʳ‖ := by rw [hinv_eq]
    _ ≤ ‖u⁻¹ʳ * (c + Complex.I • 1)⁻¹ʳ‖ * ‖u⁻¹ʳ‖ := norm_mul_le _ _
    _ ≤ (‖u⁻¹ʳ‖ * ‖(c + Complex.I • 1)⁻¹ʳ‖) * ‖u⁻¹ʳ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖u⁻¹ʳ‖ * 1) * ‖u⁻¹ʳ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)) (norm_nonneg _)
    _ = ‖u⁻¹ʳ‖ * ‖u⁻¹ʳ‖ := by rw [mul_one]
    _ = ‖((ℑ b : B))⁻¹ʳ‖ := hnorm_u_sq

/-- Quantitative resolvent-type norm bound on `upperHalfPlaneAt B γ`: if `0 < γ` and
`b ∈ upperHalfPlaneAt B γ`, then `‖b⁻¹ʳ‖ ≤ γ⁻¹`. -/
theorem norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt {γ : ℝ} (hγ : 0 < γ)
    {b : B} (hb : b ∈ upperHalfPlaneAt B γ) :
    ‖b⁻¹ʳ‖ ≤ γ⁻¹ := by
  have hb_uhp : b ∈ upperHalfPlane B := ⟨γ, hγ, hb⟩
  have h1 := norm_ringInverse_le_norm_im_ringInverse_of_mem_upperHalfPlane hb_uhp
  have hy_pos : IsStrictlyPositive (ℑ b : B) := isStrictlyPositive_im_of_mem_upperHalfPlane hb_uhp
  have hγ_pos : IsStrictlyPositive (algebraMap ℝ B γ) := isStrictlyPositive_algebraMap hγ
  have hinv_le : ((ℑ b : B)⁻¹ʳ) ≤ (algebraMap ℝ B γ)⁻¹ʳ :=
    _root_.CStarAlgebra.ringInverse_le_ringInverse hb hγ_pos
  have hmap_inv : (algebraMap ℝ B γ)⁻¹ʳ = algebraMap ℝ B γ⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hu : IsUnit (γ • (1 : B)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact hγ_pos.isUnit
    have hmul : (γ • (1 : B)) * (γ⁻¹ • (1 : B)) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ.ne', one_mul, one_smul]
    simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu).mpr hmul.symm
  rw [hmap_inv] at hinv_le
  have hnorm_y : ‖((ℑ b : B))⁻¹ʳ‖ ≤ γ⁻¹ :=
    (_root_.CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_nonneg.mpr hγ.le)
      hy_pos.ringInverse.nonneg).mpr hinv_le
  exact h1.trans hnorm_y

/-- Quantitative inversion stability: if `b ∈ upperHalfPlaneAt B γ` with `0 < γ`, then
`b⁻¹ʳ ∈ lowerHalfPlaneAt B (γ * (‖b‖ ^ 2 + 1)⁻¹)`. -/
theorem ringInverse_mem_lowerHalfPlaneAt_of_mem_upperHalfPlaneAt {γ : ℝ} (hγ : 0 < γ)
    {b : B} (hb : b ∈ upperHalfPlaneAt B γ) :
    b⁻¹ʳ ∈ lowerHalfPlaneAt B (γ * (‖b‖ ^ 2 + 1)⁻¹) := by
  have hb_uhp : b ∈ upperHalfPlane B := ⟨γ, hγ, hb⟩
  have hb_unit : IsUnit b := isUnit_of_mem_upperHalfPlane hb_uhp
  have hstar_mul : star b * b ≤ algebraMap ℝ B (‖b‖ ^ 2 + 1) := by
    refine (_root_.CStarAlgebra.star_mul_le_algebraMap_norm_sq b).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right (by linarith) zero_le_one
  have hpos_r : 0 < ‖b‖ ^ 2 + 1 := by positivity
  have hpos_alg : IsStrictlyPositive (algebraMap ℝ B (‖b‖ ^ 2 + 1)) :=
    isStrictlyPositive_algebraMap hpos_r
  have hstar_mul_pos : IsStrictlyPositive (star b * b) :=
    (hb_unit.star.mul hb_unit).isStrictlyPositive (star_mul_self_nonneg b)
  have hinv_star_mul : (star b * b)⁻¹ʳ = b⁻¹ʳ * star (b⁻¹ʳ) := by
    rw [Ring.inverse_mul (Or.inr hb_unit), Ring.inverse_star]
  have hinv_alg : (algebraMap ℝ B (‖b‖ ^ 2 + 1))⁻¹ʳ = algebraMap ℝ B (‖b‖ ^ 2 + 1)⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hu : IsUnit ((‖b‖ ^ 2 + 1) • (1 : B)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact hpos_alg.isUnit
    have hmul : ((‖b‖ ^ 2 + 1) • (1 : B)) * ((‖b‖ ^ 2 + 1)⁻¹ • (1 : B)) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hpos_r.ne', one_mul, one_smul]
    simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu).mpr hmul.symm
  have hle_bstar : algebraMap ℝ B (‖b‖ ^ 2 + 1)⁻¹ ≤ b⁻¹ʳ * star (b⁻¹ʳ) := by
    rw [← hinv_star_mul, ← hinv_alg]
    exact _root_.CStarAlgebra.ringInverse_le_ringInverse hstar_mul hstar_mul_pos
  have hconj : b⁻¹ʳ * algebraMap ℝ B γ * star (b⁻¹ʳ) ≤ b⁻¹ʳ * (ℑ b : B) * star (b⁻¹ʳ) :=
    star_right_conjugate_le_conjugate hb b⁻¹ʳ
  have hleft : b⁻¹ʳ * algebraMap ℝ B γ * star (b⁻¹ʳ) = γ • (b⁻¹ʳ * star (b⁻¹ʳ)) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
  have hsmul : algebraMap ℝ B (γ * (‖b‖ ^ 2 + 1)⁻¹) ≤ γ • (b⁻¹ʳ * star (b⁻¹ʳ)) := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul, ← Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_left hle_bstar hγ.le
  rw [mem_lowerHalfPlaneAt_iff, imaginaryPart_neg_ringInverse_eq_mul_im_mul_star hb_unit]
  exact hsmul.trans (hleft ▸ hconj)

/-- Inversion sends `upperHalfPlane B` into `lowerHalfPlane B`. -/
theorem ringInverse_mem_lowerHalfPlane_of_mem_upperHalfPlane
    {b : B} (hb : b ∈ upperHalfPlane B) :
    b⁻¹ʳ ∈ lowerHalfPlane B := by
  obtain ⟨γ, hγ, hb'⟩ := hb
  exact ⟨γ * (‖b‖ ^ 2 + 1)⁻¹, mul_pos hγ (inv_pos.mpr (by positivity)),
    ringInverse_mem_lowerHalfPlaneAt_of_mem_upperHalfPlaneAt hγ hb'⟩

/-- Inversion sends `lowerHalfPlane B` into `upperHalfPlane B`. -/
theorem ringInverse_mem_upperHalfPlane_of_mem_lowerHalfPlane
    {b : B} (hb : b ∈ lowerHalfPlane B) :
    b⁻¹ʳ ∈ upperHalfPlane B := by
  have hb_neg : -b ∈ upperHalfPlane B := neg_mem_upperHalfPlane_iff.mpr hb
  have hinv := ringInverse_mem_lowerHalfPlane_of_mem_upperHalfPlane hb_neg
  have hneg_inv : (-b)⁻¹ʳ = -(b⁻¹ʳ) := by
    obtain ⟨u, hu⟩ := isUnit_of_mem_lowerHalfPlane hb
    rw [← hu]
    change ((-u : Bˣ) : B)⁻¹ʳ = -((u : B)⁻¹ʳ)
    rw [Ring.inverse_unit (-u), Ring.inverse_unit u]
    simp
  rw [hneg_inv, neg_mem_lowerHalfPlane_iff] at hinv
  exact hinv

/-- Sharp norm inequality on `lowerHalfPlane B`: `‖b⁻¹ʳ‖ ≤ ‖((ℑ b : B))⁻¹ʳ‖`. -/
theorem norm_ringInverse_le_norm_im_ringInverse_of_mem_lowerHalfPlane
    {b : B} (hb : b ∈ lowerHalfPlane B) :
    ‖b⁻¹ʳ‖ ≤ ‖((ℑ b : B))⁻¹ʳ‖ := by
  have hneg := norm_ringInverse_le_norm_im_ringInverse_of_mem_upperHalfPlane
    (neg_mem_upperHalfPlane_iff.mpr hb)
  have hneg_inv : (-b)⁻¹ʳ = -(b⁻¹ʳ) := by
    obtain ⟨u, hu⟩ := isUnit_of_mem_lowerHalfPlane hb
    rw [← hu]
    change ((-u : Bˣ) : B)⁻¹ʳ = -((u : B)⁻¹ʳ)
    rw [Ring.inverse_unit (-u), Ring.inverse_unit u]
    simp
  have hneg_im : ((ℑ (-b) : B))⁻¹ʳ = -(((ℑ b : B))⁻¹ʳ) := by
    have him : (ℑ (-b) : B) = -(ℑ b : B) := by
      have h := congrArg (fun x : selfAdjoint B ↦ (x : B)) (map_neg (ℑ : B →ₗ[ℝ] selfAdjoint B) b)
      exact h
    rw [him]
    obtain ⟨u, hu⟩ := isUnit_im_of_mem_lowerHalfPlane hb
    rw [← hu]
    change ((-u : Bˣ) : B)⁻¹ʳ = -((u : B)⁻¹ʳ)
    rw [Ring.inverse_unit (-u), Ring.inverse_unit u]
    simp
  rw [hneg_inv, hneg_im, norm_neg, norm_neg] at hneg
  exact hneg

/-- Quantitative resolvent-type norm bound on `lowerHalfPlaneAt B γ`: if `0 < γ` and
`b ∈ lowerHalfPlaneAt B γ`, then `‖b⁻¹ʳ‖ ≤ γ⁻¹`. -/
theorem norm_ringInverse_le_inv_of_mem_lowerHalfPlaneAt {γ : ℝ} (hγ : 0 < γ)
    {b : B} (hb : b ∈ lowerHalfPlaneAt B γ) :
    ‖b⁻¹ʳ‖ ≤ γ⁻¹ := by
  have hneg := norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt hγ
    (neg_mem_upperHalfPlaneAt_iff.mpr hb)
  have hneg_inv : (-b)⁻¹ʳ = -(b⁻¹ʳ) := by
    obtain ⟨u, hu⟩ := isUnit_of_mem_lowerHalfPlane ⟨γ, hγ, hb⟩
    rw [← hu]
    change ((-u : Bˣ) : B)⁻¹ʳ = -((u : B)⁻¹ʳ)
    rw [Ring.inverse_unit (-u), Ring.inverse_unit u]
    simp
  simpa [hneg_inv, norm_neg] using hneg

end Inversion

end CStarAlgebra

section ComplexSpecialization

private lemma complex_imaginaryPart_coe (z : ℂ) : (ℑ z : ℂ) = (z.im : ℂ) := by
  have h := realPart_add_I_smul_imaginaryPart z
  have him' := congrArg _root_.Complex.im h
  have hre_im : ((ℜ z : ℂ)).im = 0 :=
    _root_.Complex.conj_eq_iff_im.mp (ℜ z).property.star_eq
  have him_im : ((ℑ z : ℂ)).im = 0 :=
    _root_.Complex.conj_eq_iff_im.mp (ℑ z).property.star_eq
  have him_re : ((ℑ z : ℂ)).re = z.im := by
    simpa [_root_.Complex.add_im, _root_.Complex.smul_im, hre_im, him_im] using him'
  exact _root_.Complex.ext (by simpa using him_re) him_im

/-- On `ℂ`, `PaperLib.CStarAlgebra.upperHalfPlane ℂ` is `{z : ℂ | 0 < z.im}`. -/
@[simp]
theorem Complex.mem_upperHalfPlane_iff {z : ℂ} :
    z ∈ CStarAlgebra.upperHalfPlane ℂ ↔ 0 < z.im := by
  rw [CStarAlgebra.mem_upperHalfPlane_iff]
  simp only [complex_imaginaryPart_coe, _root_.Complex.coe_algebraMap,
    _root_.Complex.real_le_real]
  exact ⟨fun ⟨ε, hε, hle⟩ ↦ lt_of_lt_of_le hε hle, fun hz ↦ ⟨z.im, hz, le_rfl⟩⟩

/-- On `ℂ`, `PaperLib.CStarAlgebra.lowerHalfPlane ℂ` is `{z : ℂ | z.im < 0}`. -/
@[simp]
theorem Complex.mem_lowerHalfPlane_iff {z : ℂ} :
    z ∈ CStarAlgebra.lowerHalfPlane ℂ ↔ z.im < 0 := by
  rw [← CStarAlgebra.neg_mem_upperHalfPlane_iff, PaperLib.Complex.mem_upperHalfPlane_iff,
    _root_.Complex.neg_im, neg_pos]

/-- On `ℂ`, `PaperLib.CStarAlgebra.upperHalfPlaneAt ℂ γ` is `{z : ℂ | γ ≤ z.im}`. -/
@[simp]
theorem Complex.mem_upperHalfPlaneAt_iff {γ : ℝ} {z : ℂ} :
    z ∈ CStarAlgebra.upperHalfPlaneAt ℂ γ ↔ γ ≤ z.im := by
  rw [CStarAlgebra.mem_upperHalfPlaneAt_iff]
  simp [complex_imaginaryPart_coe, _root_.Complex.real_le_real]

/-- On `ℂ`, `PaperLib.CStarAlgebra.lowerHalfPlaneAt ℂ γ` is `{z : ℂ | z.im ≤ -γ}`. -/
@[simp]
theorem Complex.mem_lowerHalfPlaneAt_iff {γ : ℝ} {z : ℂ} :
    z ∈ CStarAlgebra.lowerHalfPlaneAt ℂ γ ↔ z.im ≤ -γ := by
  rw [← CStarAlgebra.neg_mem_upperHalfPlaneAt_iff, PaperLib.Complex.mem_upperHalfPlaneAt_iff,
    _root_.Complex.neg_im, le_neg]

/-- `Complex.I` lies in `PaperLib.CStarAlgebra.upperHalfPlane ℂ`. -/
theorem Complex.I_mem_upperHalfPlane : _root_.Complex.I ∈ CStarAlgebra.upperHalfPlane ℂ := by
  simp

/-- `-Complex.I` lies in `PaperLib.CStarAlgebra.lowerHalfPlane ℂ`. -/
theorem Complex.neg_I_mem_lowerHalfPlane :
    -_root_.Complex.I ∈ CStarAlgebra.lowerHalfPlane ℂ := by
  simp

/-- `(1 : ℂ)` does not lie in `PaperLib.CStarAlgebra.upperHalfPlane ℂ`. -/
theorem Complex.one_notMem_upperHalfPlane :
    (1 : ℂ) ∉ CStarAlgebra.upperHalfPlane ℂ := by
  simp

/-- `(_root_.Complex.I)⁻¹ʳ` lies in `PaperLib.CStarAlgebra.lowerHalfPlane ℂ`. -/
theorem Complex.ringInverse_I_mem_lowerHalfPlane :
    (_root_.Complex.I)⁻¹ʳ ∈ CStarAlgebra.lowerHalfPlane ℂ :=
  CStarAlgebra.ringInverse_mem_lowerHalfPlane_of_mem_upperHalfPlane
    PaperLib.Complex.I_mem_upperHalfPlane

end ComplexSpecialization

section MapsPreservingHalfPlanes

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma map_imaginaryPart_coe {F : Type*} [FunLike F B A]
    [LinearMapClass F ℂ B A] [StarHomClass F B A] (f : F) (b : B) :
    (ℑ (f b) : A) = f (ℑ b : B) :=
  (map_imaginaryPart f b).symm

private lemma map_algebraMap_real {F : Type*} [FunLike F B A]
    [LinearMapClass F ℂ B A] [OneHomClass F B A] (f : F) (r : ℝ) :
    f (algebraMap ℝ B r) = algebraMap ℝ A r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← _root_.Complex.coe_smul,
    ← _root_.Complex.coe_smul, map_smul, map_one]

variable [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]

/-- Unital `⋆`-algebra homomorphisms preserve `upperHalfPlaneAt`. -/
theorem StarAlgHom.map_mem_upperHalfPlaneAt (ι : B →⋆ₐ[ℂ] A) {γ : ℝ} {b : B}
    (hb : b ∈ CStarAlgebra.upperHalfPlaneAt B γ) :
    ι b ∈ CStarAlgebra.upperHalfPlaneAt A γ := by
  rw [CStarAlgebra.mem_upperHalfPlaneAt_iff, map_imaginaryPart_coe, ← map_algebraMap_real ι γ]
  exact PositiveLinearMap.ofClass ι |>.monotone hb

/-- Unital `⋆`-algebra homomorphisms preserve `lowerHalfPlaneAt`. -/
theorem StarAlgHom.map_mem_lowerHalfPlaneAt (ι : B →⋆ₐ[ℂ] A) {γ : ℝ} {b : B}
    (hb : b ∈ CStarAlgebra.lowerHalfPlaneAt B γ) :
    ι b ∈ CStarAlgebra.lowerHalfPlaneAt A γ := by
  rw [← CStarAlgebra.neg_mem_upperHalfPlaneAt_iff, ← map_neg]
  exact StarAlgHom.map_mem_upperHalfPlaneAt ι (CStarAlgebra.neg_mem_upperHalfPlaneAt_iff.mpr hb)

/-- Unital `⋆`-algebra homomorphisms preserve `upperHalfPlane`. -/
theorem StarAlgHom.map_mem_upperHalfPlane (ι : B →⋆ₐ[ℂ] A) {b : B}
    (hb : b ∈ CStarAlgebra.upperHalfPlane B) :
    ι b ∈ CStarAlgebra.upperHalfPlane A := by
  obtain ⟨γ, hγ, hb'⟩ := hb
  exact ⟨γ, hγ, StarAlgHom.map_mem_upperHalfPlaneAt ι hb'⟩

/-- Unital `⋆`-algebra homomorphisms preserve `lowerHalfPlane`. -/
theorem StarAlgHom.map_mem_lowerHalfPlane (ι : B →⋆ₐ[ℂ] A) {b : B}
    (hb : b ∈ CStarAlgebra.lowerHalfPlane B) :
    ι b ∈ CStarAlgebra.lowerHalfPlane A := by
  obtain ⟨γ, hγ, hb'⟩ := hb
  exact ⟨γ, hγ, StarAlgHom.map_mem_lowerHalfPlaneAt ι hb'⟩

/-- C⋆-conditional expectations preserve `upperHalfPlaneAt`. -/
theorem CStarConditionalExpectation.map_mem_upperHalfPlaneAt {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {γ : ℝ} {a : A}
    (ha : a ∈ CStarAlgebra.upperHalfPlaneAt A γ) :
    E a ∈ CStarAlgebra.upperHalfPlaneAt B γ := by
  rw [CStarAlgebra.mem_upperHalfPlaneAt_iff, map_imaginaryPart_coe, ← map_algebraMap_real E γ]
  exact OrderHomClass.mono E ha

/-- C⋆-conditional expectations preserve `lowerHalfPlaneAt`. -/
theorem CStarConditionalExpectation.map_mem_lowerHalfPlaneAt {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {γ : ℝ} {a : A}
    (ha : a ∈ CStarAlgebra.lowerHalfPlaneAt A γ) :
    E a ∈ CStarAlgebra.lowerHalfPlaneAt B γ := by
  rw [← CStarAlgebra.neg_mem_upperHalfPlaneAt_iff, ← map_neg]
  exact CStarConditionalExpectation.map_mem_upperHalfPlaneAt E
    (CStarAlgebra.neg_mem_upperHalfPlaneAt_iff.mpr ha)

/-- C⋆-conditional expectations preserve `upperHalfPlane`. -/
theorem CStarConditionalExpectation.map_mem_upperHalfPlane {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A}
    (ha : a ∈ CStarAlgebra.upperHalfPlane A) :
    E a ∈ CStarAlgebra.upperHalfPlane B := by
  obtain ⟨γ, hγ, ha'⟩ := ha
  exact ⟨γ, hγ, CStarConditionalExpectation.map_mem_upperHalfPlaneAt E ha'⟩

/-- C⋆-conditional expectations preserve `lowerHalfPlane`. -/
theorem CStarConditionalExpectation.map_mem_lowerHalfPlane {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A}
    (ha : a ∈ CStarAlgebra.lowerHalfPlane A) :
    E a ∈ CStarAlgebra.lowerHalfPlane B := by
  obtain ⟨γ, hγ, ha'⟩ := ha
  exact ⟨γ, hγ, CStarConditionalExpectation.map_mem_lowerHalfPlaneAt E ha'⟩

end MapsPreservingHalfPlanes

end -- public section

section MatrixWitnesses

private lemma twoByTwo_witness_mem_upperHalfPlaneAt :
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 + _root_.Complex.I : ℂ) else 1)
        else (if j = 0 then 1 else 2 * _root_.Complex.I)) ∈
      CStarAlgebra.upperHalfPlaneAt (CStarMatrix (Fin 2) (Fin 2) ℂ) 1 := by
  let M : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 + _root_.Complex.I : ℂ) else 1)
      else (if j = 0 then 1 else 2 * _root_.Complex.I))
  rw [CStarAlgebra.mem_upperHalfPlaneAt_iff, ← sub_nonneg, map_one]
  have hdiff : (ℑ M : CStarMatrix (Fin 2) (Fin 2) ℂ) - 1 =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 1 ∧ j = 1 then (1 : ℂ) else 0) := by
    rw [imaginaryPart_apply_coe, ← _root_.Complex.coe_smul]
    ext i j
    rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.smul_apply,
      CStarMatrix.sub_apply, CStarMatrix.star_apply, CStarMatrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [M, _root_.Complex.ext_iff] <;> norm_num
  rw [hdiff, CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  simp only [Fin.sum_univ_two, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.isValue]
  norm_num
  exact star_mul_self_nonneg (x 1)

-- Non-diagonal `2 × 2` C⋆-matrix witness in `upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) ℂ)`:
-- `M = [[1 + i, 1], [1, 2i]]` has imaginary part `diag(1, 2) ≥ 1`.
example :
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 + _root_.Complex.I : ℂ) else 1)
        else (if j = 0 then 1 else 2 * _root_.Complex.I)) ∈
      CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  ⟨1, one_pos, twoByTwo_witness_mem_upperHalfPlaneAt⟩

-- Non-diagonal `2 × 2` C⋆-matrix inversion witness: `M⁻¹ʳ` lies in `lowerHalfPlane` and has
-- `‖M⁻¹ʳ‖ ≤ 1`.
example :
    (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 + _root_.Complex.I : ℂ) else 1)
        else (if j = 0 then 1 else 2 * _root_.Complex.I)))⁻¹ʳ ∈
        CStarAlgebra.lowerHalfPlane (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      ‖(CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 + _root_.Complex.I : ℂ) else 1)
        else (if j = 0 then 1 else 2 * _root_.Complex.I)))⁻¹ʳ‖ ≤ 1 :=
  ⟨CStarAlgebra.ringInverse_mem_lowerHalfPlane_of_mem_upperHalfPlane
      ⟨1, one_pos, twoByTwo_witness_mem_upperHalfPlaneAt⟩,
    (CStarAlgebra.norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt one_pos
      twoByTwo_witness_mem_upperHalfPlaneAt).trans_eq inv_one⟩

end MatrixWitnesses

end PaperLib

end
