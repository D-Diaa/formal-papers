/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.AdmissibleGNS.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# GNS Commutant, Hereditary Admissibility, and Sakai–Radon–Nikodym Order Isomorphism

For a Hilbert-admissible positive linear functional `φ` on a unital complex $*$-algebra `A`, this
module constructs the GNS commutant `φ.gnsCommutant hφ` (closed under algebraic operations,
adjoints, and continuous functional calculus `cfc` / `CFC.sqrt`), the forward functional map
`φ.functionalOfCommutant hφ`, and the inverse Radon–Nikodym operator `φ.radonNikodymOperator ψ`
for dominated functionals `ψ ≤ φ`.

Using the square root `CFC.sqrt (φ.radonNikodymOperator ψ)` inside `φ.gnsCommutant hφ`, we prove
automatic hereditary admissibility (`IsAdmissible.of_le`), GNS operator-norm contraction
(`norm_boundedRepresentation_le_of_le`), and the Sakai–Radon–Nikodym order isomorphism
`commutantUnitIntervalOrderIso` between `{T ∈ φ.gnsCommutant hφ // 0 ≤ T ∧ T ≤ 1}` and
`{ψ : StarPositiveFunctional A // ψ ≤ φ}`.

## Main declarations

* `TauCeti.StarPositiveFunctional.gnsCommutant`,
  `TauCeti.StarPositiveFunctional.cfc_mem_gnsCommutant`,
  `TauCeti.StarPositiveFunctional.sqrt_mem_gnsCommutant`: the GNS commutant and its closure under
  adjoints and continuous functional calculus.
* `TauCeti.StarPositiveFunctional.functionalOfCommutant`,
  `TauCeti.StarPositiveFunctional.radonNikodymOperator`: forward and backward Radon–Nikodym maps.
* `TauCeti.StarPositiveFunctional.IsAdmissible.of_le`,
  `TauCeti.StarPositiveFunctional.norm_boundedRepresentation_le_of_le`: automatic hereditary
  admissibility and GNS norm contraction under domination.
* `TauCeti.StarPositiveFunctional.commutantUnitIntervalOrderIso`: Sakai–Radon–Nikodym order
  isomorphism between the unit interval of the GNS commutant and dominated positive functionals.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProduct InnerProductSpace NNReal

namespace TauCeti.StarPositiveFunctional

section HilbertCLMHelper
private theorem clm_le_one_of_opNorm_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {W : E →L[ℂ] F} (hW : ‖W‖ ≤ 1) : W† ∘L W ≤ 1 := by
  have hpos : 0 ≤ W† ∘L W := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self W)
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos]
  calc ‖W† ∘L W‖ ≤ ‖(W†)‖ * ‖W‖ := ContinuousLinearMap.opNorm_comp_le (W†) W
    _ = ‖W‖ * ‖W‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 := by nlinarith [norm_nonneg W]
end HilbertCLMHelper

section RadonNikodym
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Local topological-ring bridge for bounded operators on `φ.HilbertGNS`. -/
local instance instIsTopologicalRingHilbertGNSCLM (φ : StarPositiveFunctional A) :
    IsTopologicalRing (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) _

/-- Local complex continuous functional calculus bridge for normal operators on `φ.HilbertGNS`. -/
local instance instCFCComplexHilbertGNSCLM (φ : StarPositiveFunctional A) :
    ContinuousFunctionalCalculus ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) IsStarNormal :=
  (@IsStarNormal.instIsometricContinuousFunctionalCalculus
    (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) _).toContinuousFunctionalCalculus

/-- The **GNS commutant** $\pi_\varphi(A)' \subseteq \mathcal{B}(\mathcal{H}_\varphi)$. -/
def gnsCommutant (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible) :
    Set (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) :=
  {T | ∀ a : A, T * φ.boundedRepresentation hφ a = φ.boundedRepresentation hφ a * T}

/-- Definitional equality unfolding `φ.gnsCommutant hφ`. -/
theorem gnsCommutant_def (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible) :
    φ.gnsCommutant hφ =
      {T | ∀ a : A, T * φ.boundedRepresentation hφ a = φ.boundedRepresentation hφ a * T} := rfl

/-- Membership characterization of `φ.gnsCommutant hφ`. -/
@[simp, grind =] theorem mem_gnsCommutant_iff {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} :
    T ∈ φ.gnsCommutant hφ ↔
      ∀ a : A, T * φ.boundedRepresentation hφ a = φ.boundedRepresentation hφ a * T := Iff.rfl

/-- The zero operator belongs to `φ.gnsCommutant hφ`. -/
theorem zero_mem_gnsCommutant (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible) :
    (0 : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) ∈ φ.gnsCommutant hφ := fun _ ↦ by simp

/-- The identity operator belongs to `φ.gnsCommutant hφ`. -/
theorem one_mem_gnsCommutant (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible) :
    (1 : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) ∈ φ.gnsCommutant hφ := fun _ ↦ by simp

/-- Every scalar operator `algebraMap ℂ _ c` belongs to `φ.gnsCommutant hφ`. -/
theorem algebraMap_mem_gnsCommutant (φ : StarPositiveFunctional A) (hφ : φ.IsAdmissible)
    (c : ℂ) : algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) c ∈ φ.gnsCommutant hφ :=
  fun a ↦ Algebra.commutes c (φ.boundedRepresentation hφ a)

/-- The GNS commutant `φ.gnsCommutant hφ` is closed under operator addition. -/
theorem add_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {S T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hS : S ∈ φ.gnsCommutant hφ)
    (hT : T ∈ φ.gnsCommutant hφ) : S + T ∈ φ.gnsCommutant hφ :=
  fun a ↦ by rw [add_mul, mul_add, hS a, hT a]

/-- The GNS commutant `φ.gnsCommutant hφ` is closed under operator subtraction. -/
theorem sub_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {S T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hS : S ∈ φ.gnsCommutant hφ)
    (hT : T ∈ φ.gnsCommutant hφ) : S - T ∈ φ.gnsCommutant hφ :=
  fun a ↦ by rw [sub_mul, mul_sub, hS a, hT a]

/-- The GNS commutant `φ.gnsCommutant hφ` is closed under operator composition. -/
theorem mul_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {S T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hS : S ∈ φ.gnsCommutant hφ)
    (hT : T ∈ φ.gnsCommutant hφ) : S * T ∈ φ.gnsCommutant hφ :=
  fun a ↦ by rw [mul_assoc, hT a, ← mul_assoc, hS a, mul_assoc]

/-- The GNS commutant `φ.gnsCommutant hφ` is closed under complex scalar multiplication. -/
theorem smul_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    (c : ℂ) {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hT : T ∈ φ.gnsCommutant hφ) :
    c • T ∈ φ.gnsCommutant hφ := fun a ↦ by rw [smul_mul_assoc, mul_smul_comm, hT a]

/-- Because `π_φ(A)` is $*$-closed, `gnsCommutant` is closed under `star` (adjoint). -/
theorem star_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hT : T ∈ φ.gnsCommutant hφ) :
    star T ∈ φ.gnsCommutant hφ := fun a ↦ by
  have h := congrArg ContinuousLinearMap.adjoint (hT (star a))
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, ← StarHomClass.map_star, star_star,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def] at h
  exact h.symm

/-- The GNS commutant `φ.gnsCommutant hφ` is closed under the Hilbert-space adjoint `T†`. -/
theorem adjoint_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hT : T ∈ φ.gnsCommutant hφ) :
    T† ∈ φ.gnsCommutant hφ := ContinuousLinearMap.star_eq_adjoint T ▸ star_mem_gnsCommutant hT

/-- `gnsCommutant` is closed under complex continuous functional calculus `cfc`. -/
theorem cfc_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hT : T ∈ φ.gnsCommutant hφ) (f : ℂ → ℂ) :
    cfc f T ∈ φ.gnsCommutant hφ := fun a ↦ by
  have hs : Commute (star T) (φ.boundedRepresentation hφ a) := φ.star_mem_gnsCommutant hT a
  exact Commute.cfc (hT a) hs f

/-- `gnsCommutant` is closed under real continuous functional calculus `cfc`. -/
theorem cfc_real_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hT : T ∈ φ.gnsCommutant hφ) (f : ℝ → ℝ) :
    cfc f T ∈ φ.gnsCommutant hφ := fun a ↦ Commute.cfc_real (hT a) f

/-- `gnsCommutant` is closed under the positive C⋆-algebra square root `CFC.sqrt`. -/
theorem sqrt_mem_gnsCommutant {φ : StarPositiveFunctional A} {hφ : φ.IsAdmissible}
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS} (hT : T ∈ φ.gnsCommutant hφ) :
    CFC.sqrt T ∈ φ.gnsCommutant hφ := fun a ↦ by
  have : NonUnitalContinuousFunctionalCalculus ℝ≥0 (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) (0 ≤ ·) :=
    Nonneg.instNonUnitalContinuousFunctionalCalculus
  rw [CFC.sqrt]; exact Commute.cfcₙ_nnreal (hT a) NNReal.sqrt

/-- For `T ∈ φ.gnsCommutant hφ` with `0 ≤ T`, `a ↦ ⟪Ω_φ, T [a]_φ⟫` is a positive functional. -/
def functionalOfCommutant {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) (hT_comm : T ∈ φ.gnsCommutant hφ) (hT_pos : 0 ≤ T) :
    StarPositiveFunctional A where
  toLinearMap :=
    ((innerSL ℂ φ.hilbertCyclicVector).toLinearMap.comp T.toLinearMap).comp φ.hilbertClassMap
  square_nonneg a := by
    change 0 ≤ ⟪φ.hilbertCyclicVector, T (φ.hilbertClassMap (star a * a))⟫_ℂ
    rw [← φ.boundedRepresentation_hilbertCyclicVector hφ, map_mul, mul_apply_eq_comp,
      ← mul_apply_eq_comp T, hT_comm (star a), mul_apply_eq_comp, StarHomClass.map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      φ.boundedRepresentation_hilbertCyclicVector hφ]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT_pos).inner_nonneg_right _

/-- Pointwise evaluation of `φ.functionalOfCommutant hφ T hT_comm hT_pos`. -/
@[simp, grind =] theorem functionalOfCommutant_apply {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) (hT_comm : T ∈ φ.gnsCommutant hφ)
    (hT_pos : 0 ≤ T) (a : A) :
    φ.functionalOfCommutant hφ T hT_comm hT_pos a =
      ⟪φ.hilbertCyclicVector, T (φ.hilbertClassMap a)⟫_ℂ := rfl

/-- Sesquilinear evaluation of `functionalOfCommutant` on `star a * b`. -/
theorem functionalOfCommutant_star_mul {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) (hT_comm : T ∈ φ.gnsCommutant hφ) (hT_pos : 0 ≤ T)
    (a b : A) :
    φ.functionalOfCommutant hφ T hT_comm hT_pos (star a * b) =
      ⟪φ.hilbertClassMap a, T (φ.hilbertClassMap b)⟫_ℂ := by
  rw [functionalOfCommutant_apply, ← φ.boundedRepresentation_hilbertCyclicVector hφ (star a * b),
    map_mul, mul_apply_eq_comp, ← mul_apply_eq_comp T, hT_comm (star a), mul_apply_eq_comp,
    StarHomClass.map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, φ.boundedRepresentation_hilbertCyclicVector hφ,
    φ.boundedRepresentation_hilbertCyclicVector hφ]

/-- Order-embedding property of `functionalOfCommutant` on positive operators in the commutant. -/
theorem functionalOfCommutant_le_iff {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    {T₁ T₂ : φ.HilbertGNS →L[ℂ] φ.HilbertGNS}
    (hT₁_comm : T₁ ∈ φ.gnsCommutant hφ) (hT₁_pos : 0 ≤ T₁)
    (hT₂_comm : T₂ ∈ φ.gnsCommutant hφ) (hT₂_pos : 0 ≤ T₂) :
    φ.functionalOfCommutant hφ T₁ hT₁_comm hT₁_pos ≤
      φ.functionalOfCommutant hφ T₂ hT₂_comm hT₂_pos ↔ T₁ ≤ T₂ := by
  rw [le_iff, ContinuousLinearMap.le_def]
  have hsa : IsSelfAdjoint (T₂ - T₁) :=
    (IsSelfAdjoint.of_nonneg hT₂_pos).sub (IsSelfAdjoint.of_nonneg hT₁_pos)
  rw [ContinuousLinearMap.isPositive_iff', and_iff_right hsa]
  have hsymm (η : φ.HilbertGNS) : ⟪(T₂ - T₁) η, η⟫_ℂ = ⟪η, (T₂ - T₁) η⟫_ℂ := hsa.isSymmetric η η
  refine ⟨fun h ξ ↦ ?_, fun h a ↦ ?_⟩
  · rw [hsymm ξ]
    refine φ.denseRange_hilbertClassMap.induction_on ξ
      (isClosed_le continuous_const (continuous_id.inner (T₂ - T₁).continuous)) fun a ↦ ?_
    change 0 ≤ ⟪φ.hilbertClassMap a, (T₂ - T₁) (φ.hilbertClassMap a)⟫_ℂ
    rw [sub_apply, inner_sub_right, ← functionalOfCommutant_star_mul hφ T₂ hT₂_comm hT₂_pos,
      ← functionalOfCommutant_star_mul hφ T₁ hT₁_comm hT₁_pos]
    exact sub_nonneg.mpr (h a)
  · have ha := h (φ.hilbertClassMap a)
    rw [hsymm (φ.hilbertClassMap a), sub_apply, inner_sub_right,
      ← functionalOfCommutant_star_mul hφ T₂ hT₂_comm hT₂_pos,
      ← functionalOfCommutant_star_mul hφ T₁ hT₁_comm hT₁_pos] at ha
    exact sub_nonneg.mp ha

/-- Applying `functionalOfCommutant` to the identity operator `1` recovers `φ`. -/
@[simp] theorem functionalOfCommutant_one {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible) :
    φ.functionalOfCommutant hφ 1 (φ.one_mem_gnsCommutant hφ) zero_le_one = φ := by ext a; simp

/-- Any positive commutant contraction `0 ≤ T ≤ 1` induces a functional dominated by `φ`. -/
theorem functionalOfCommutant_le_self {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) (hT_comm : T ∈ φ.gnsCommutant hφ)
    (hT_pos : 0 ≤ T) (hT_le : T ≤ 1) : φ.functionalOfCommutant hφ T hT_comm hT_pos ≤ φ := by
  simpa only [functionalOfCommutant_one] using
    (φ.functionalOfCommutant_le_iff hφ hT_comm hT_pos
      (φ.one_mem_gnsCommutant hφ) zero_le_one).mpr hT_le

private theorem domExtension_bound {φ ψ : StarPositiveFunctional A} (hψ : ψ ≤ φ) (a : A) :
    ‖ψ.hilbertClassMap a‖ ≤ 1 * ‖φ.hilbertClassMap a‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ψ.norm_hilbertClassMap_sq, φ.norm_hilbertClassMap_sq]; exact (hψ a).1

/-- The Radon–Nikodym operator $T_\psi = W_\psi^* W_\psi \in \mathcal{B}(\mathcal{H}_\varphi)$
associated with a dominated positive functional `ψ ≤ φ`. -/
def radonNikodymOperator (φ ψ : StarPositiveFunctional A) : φ.HilbertGNS →L[ℂ] φ.HilbertGNS :=
  (ψ.hilbertClassMap.extendOfNorm φ.hilbertClassMap)† ∘L
    ψ.hilbertClassMap.extendOfNorm φ.hilbertClassMap

/-- Matrix-element identity for `φ.radonNikodymOperator ψ` when `ψ ≤ φ`. -/
theorem radonNikodymOperator_inner_hilbertClassMap {φ ψ : StarPositiveFunctional A} (hψ : ψ ≤ φ)
    (a b : A) :
    ⟪φ.hilbertClassMap a, φ.radonNikodymOperator ψ (φ.hilbertClassMap b)⟫_ℂ = ψ (star a * b) := by
  rw [radonNikodymOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearMap.extendOfNorm_eq φ.denseRange_hilbertClassMap ⟨1, domExtension_bound hψ⟩,
    LinearMap.extendOfNorm_eq φ.denseRange_hilbertClassMap ⟨1, domExtension_bound hψ⟩,
    ψ.inner_hilbertClassMap]

/-- The Radon–Nikodym operator `φ.radonNikodymOperator ψ` is positive (`0 ≤ T_ψ`). -/
theorem radonNikodymOperator_nonneg (φ ψ : StarPositiveFunctional A) :
    0 ≤ φ.radonNikodymOperator ψ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

/-- When `ψ ≤ φ`, the Radon–Nikodym operator satisfies `φ.radonNikodymOperator ψ ≤ 1`. -/
theorem radonNikodymOperator_le_one {φ ψ : StarPositiveFunctional A} (hψ : ψ ≤ φ) :
    φ.radonNikodymOperator ψ ≤ 1 :=
  clm_le_one_of_opNorm_le <|
    LinearMap.opNorm_extendOfNorm_le φ.denseRange_hilbertClassMap zero_le_one
      (domExtension_bound hψ)

/-- When `φ` is admissible and `ψ ≤ φ`, `φ.radonNikodymOperator ψ` lies in `φ.gnsCommutant hφ`. -/
theorem radonNikodymOperator_mem_gnsCommutant {φ ψ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (hψ : ψ ≤ φ) : φ.radonNikodymOperator ψ ∈ φ.gnsCommutant hφ := fun a ↦
  φ.hilbertClassMap_clm_ext fun y ↦ ext_inner_left ℂ fun ξ ↦
    φ.denseRange_hilbertClassMap.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by
      have hadj : φ.boundedRepresentation hφ a = (φ.boundedRepresentation hφ (star a))† := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← StarHomClass.map_star, star_star]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, φ.boundedRepresentation_hilbertClassMap hφ a y,
        radonNikodymOperator_inner_hilbertClassMap hψ, hadj,
        ContinuousLinearMap.adjoint_inner_right,
        φ.boundedRepresentation_hilbertClassMap hφ (star a) x,
        radonNikodymOperator_inner_hilbertClassMap hψ, star_mul, star_star, mul_assoc]

/-- Evaluating `functionalOfCommutant` at `φ.radonNikodymOperator ψ` recovers `ψ`. -/
@[simp] theorem functionalOfCommutant_radonNikodymOperator {φ ψ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (hψ : ψ ≤ φ) :
    φ.functionalOfCommutant hφ (φ.radonNikodymOperator ψ)
      (φ.radonNikodymOperator_mem_gnsCommutant hφ hψ)
      (φ.radonNikodymOperator_nonneg ψ) = ψ := by
  ext a
  rw [functionalOfCommutant_apply, φ.hilbertCyclicVector_def,
    radonNikodymOperator_inner_hilbertClassMap hψ, star_one, one_mul]

private theorem dominated_apply_star_mul_self_le {φ ψ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (hψ : ψ ≤ φ) (a b : A) :
    ψ (star b * star a * a * b) ≤ (‖φ.boundedRepresentation hφ a‖ : ℂ) ^ 2 * ψ (star b * b) := by
  let T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS := φ.radonNikodymOperator ψ
  let S : φ.HilbertGNS →L[ℂ] φ.HilbertGNS := CFC.sqrt T
  have hS_adj : S† = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq]
  have hS_sq : S * S = T := CFC.sqrt_mul_sqrt_self T (φ.radonNikodymOperator_nonneg ψ)
  have hS_comm : S ∈ φ.gnsCommutant hφ :=
    φ.sqrt_mem_gnsCommutant (φ.radonNikodymOperator_mem_gnsCommutant hφ hψ)
  have hnorm_sq (x : A) : ψ (star x * x) = ((‖S (φ.hilbertClassMap x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← radonNikodymOperator_inner_hilbertClassMap hψ x x]
    change ⟪φ.hilbertClassMap x, T (φ.hilbertClassMap x)⟫_ℂ = _
    rw [← hS_sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hS_adj,
      inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hlhs : ψ (star b * star a * a * b) =
      ((‖φ.boundedRepresentation hφ a (S (φ.hilbertClassMap b))‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star b * star a * a * b = star (a * b) * (a * b) by simp [mul_assoc],
      hnorm_sq (a * b), ← φ.boundedRepresentation_hilbertClassMap hφ a b,
      ← mul_apply_eq_comp S, hS_comm a, mul_apply_eq_comp]
  rw [hlhs, hnorm_sq b, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.real_le_real, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((φ.boundedRepresentation hφ a).le_opNorm (S (φ.hilbertClassMap b))) 2

namespace IsAdmissible

/-- **Automatic hereditary admissibility.** Every positive functional `ψ ≤ φ` dominated by an
admissible functional `φ` on a unital complex $*$-algebra is automatically Hilbert-admissible. -/
theorem of_le {φ ψ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (hψ : ψ ≤ φ) : ψ.IsAdmissible :=
  isAdmissible_iff_forall_exists_bound.mpr fun a ↦
    ⟨‖φ.boundedRepresentation hφ a‖, norm_nonneg (φ.boundedRepresentation hφ a),
      dominated_apply_star_mul_self_le hφ hψ a⟩

end IsAdmissible
/-- Dominated functionals have smaller GNS operator norms:
`‖ψ.boundedRepresentation (hφ.of_le hψ) a‖ ≤ ‖φ.boundedRepresentation hφ a‖`. -/
theorem norm_boundedRepresentation_le_of_le {φ ψ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (hψ : ψ ≤ φ) (a : A) :
    ‖ψ.boundedRepresentation (hφ.of_le hψ) a‖ ≤ ‖φ.boundedRepresentation hφ a‖ := by
  rw [ψ.boundedRepresentation_apply (hA := hφ.of_le hψ),
    ψ.norm_hilbertLeftMul_le_iff (hφ.of_le hψ a) (norm_nonneg (φ.boundedRepresentation hφ a))]
  exact dominated_apply_star_mul_self_le hφ hψ a

/-- **Sakai–Radon–Nikodym commutant order isomorphism** between
`{T ∈ φ.gnsCommutant hφ // 0 ≤ T ∧ T ≤ 1}` and `{ψ : StarPositiveFunctional A // ψ ≤ φ}`. -/
def commutantUnitIntervalOrderIso {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible) :
    {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS // T ∈ φ.gnsCommutant hφ ∧ 0 ≤ T ∧ T ≤ 1} ≃o
      {ψ : StarPositiveFunctional A // ψ ≤ φ} where
  toFun T := ⟨φ.functionalOfCommutant hφ T.1 T.2.1 T.2.2.1,
    φ.functionalOfCommutant_le_self hφ T.1 T.2.1 T.2.2.1 T.2.2.2⟩
  invFun ψ := ⟨φ.radonNikodymOperator ψ.1, φ.radonNikodymOperator_mem_gnsCommutant hφ ψ.2,
    φ.radonNikodymOperator_nonneg ψ.1, φ.radonNikodymOperator_le_one ψ.2⟩
  left_inv T := by
    apply Subtype.ext
    have hle := φ.functionalOfCommutant_le_self hφ T.1 T.2.1 T.2.2.1 T.2.2.2
    have hfunc := φ.functionalOfCommutant_radonNikodymOperator hφ hle
    exact le_antisymm ((φ.functionalOfCommutant_le_iff hφ _ _ T.2.1 T.2.2.1).mp hfunc.le)
      ((φ.functionalOfCommutant_le_iff hφ T.2.1 T.2.2.1 _ _).mp hfunc.ge)
  right_inv ψ := Subtype.ext (φ.functionalOfCommutant_radonNikodymOperator hφ ψ.2)
  map_rel_iff' {T₁ T₂} := φ.functionalOfCommutant_le_iff hφ T₁.2.1 T₁.2.2.1 T₂.2.1 T₂.2.2.1

/-- Pointwise evaluation of the forward Sakai–Radon–Nikodym order isomorphism. -/
@[simp, grind =] theorem commutantUnitIntervalOrderIso_apply {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible)
    (T : {T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS // T ∈ φ.gnsCommutant hφ ∧ 0 ≤ T ∧ T ≤ 1}) (a : A) :
    ((φ.commutantUnitIntervalOrderIso hφ T : {ψ : StarPositiveFunctional A // ψ ≤ φ}) :
      StarPositiveFunctional A) a = ⟪φ.hilbertCyclicVector, T.1 (φ.hilbertClassMap a)⟫_ℂ := rfl

/-- The inverse of `commutantUnitIntervalOrderIso` evaluates to `φ.radonNikodymOperator ψ.1`. -/
@[simp, grind =] theorem commutantUnitIntervalOrderIso_symm_apply {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (ψ : {ψ : StarPositiveFunctional A // ψ ≤ φ}) :
    ((φ.commutantUnitIntervalOrderIso hφ).symm ψ : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) =
      φ.radonNikodymOperator ψ.1 := rfl

/-- Sesquilinear matrix-element identity for the inverse of `commutantUnitIntervalOrderIso`. -/
theorem inner_commutantUnitIntervalOrderIso_symm {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (ψ : {ψ : StarPositiveFunctional A // ψ ≤ φ}) (a b : A) :
    ⟪φ.hilbertClassMap a,
      ((φ.commutantUnitIntervalOrderIso hφ).symm ψ : φ.HilbertGNS →L[ℂ] φ.HilbertGNS)
        (φ.hilbertClassMap b)⟫_ℂ = ψ.1 (star a * b) :=
  φ.radonNikodymOperator_inner_hilbertClassMap ψ.2 a b
end RadonNikodym

end TauCeti.StarPositiveFunctional
