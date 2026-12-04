/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveHomogeneous.OneParameterGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Positive Homogeneous Functions, Symmetry Groups, and Homogeneous Order

This module develops the structural theory of positive homogeneous functions on real normed spaces
relative to multiplicative one-parameter operator groups `r ^ E := E.rpowEnd r` (`r > 0`) from
`PaperLib.Analysis.PositiveHomogeneous.OneParameterGroup`.

A function `P : V → F` (`[SMul ℝ F]`, covering `ℝ` and `ℂ`) is homogeneous with respect to
`E : V →L[ℝ] V` (`IsHomogeneousWith E P`) if `P (E.rpowEnd t x) = t • P x` for all `t > 0` and
`x : V`. The collection of all such generators is the exponent set `exponentSet P`. A real-valued
function `P : V → ℝ` is positive definite (`IsPositiveDefinite P`) if `P x ≥ 0` everywhere and
`P x = 0 → x = 0`, and positive homogeneous (`IsPositiveHomogeneous P`) if it is continuous,
positive definite, has nonempty `exponentSet P`, and has compact unital level set
`unitalLevelSet P := {η | P η = 1}`.

In finite dimensions we prove:
* the Lyapunov spectral characterization `isContractingGroup_iff_forall_re_pos` of contracting
  one-parameter groups;
* the 5-way equivalence `isPositiveHomogeneous_tfae` characterizing compactness of
  `unitalLevelSet P`, coercivity outside a ball, contraction of all or some `E ∈ exponentSet P`,
  and `Tendsto P (cobounded V) atTop`;
* boundedness, openness, measurability, positivity/finiteness of Haar volume, and exact volume
  scaling `volume.real (sublevelSet P τ) = τ ^ homogeneousOrder P * volume.real (sublevelSet P 1)`
  for sublevel sets `sublevelSet P τ := {ξ | P ξ < τ}`;
* compactness of the symmetry set `symSet P` (`symSubgroup P ≤ (V →L[ℝ] V)ˣ`), unimodularity
  `|(O : V →ₗ[ℝ] V).det| = 1`, invariance and positivity of `tr E` across `exponentSet P`, and
  the well-defined homogeneous order `homogeneousOrder P`;
* equality `exponentSet Q = exponentSet (fun x ↦ |Q x|)` for continuous `Q : V → ℝ` whose
  absolute value is positive homogeneous;
* canonical benchmarks (`x ↦ ‖x‖ ^ ν`, `exponentSet_norm_rpow`, `x ↦ |x| ^ ν`, even powers on
  `ℝ`, and positive definite semi-elliptic polynomials on `EuclideanSpace ℝ (Fin d)`) together
  with the non-positive-definite negative witness `(x, y) ↦ x ^ 2` on `ℝ × ℝ`.

## Main declarations

* `ContinuousLinearMap.IsHomogeneousWith`, `ContinuousLinearMap.exponentSet`,
  `ContinuousLinearMap.IsPositiveDefinite`,
  `ContinuousLinearMap.IsPositiveDefinite.map_zero_of_mem_exponentSet`: one-parameter homogeneity,
  exponent sets, and positive definiteness.
* `ContinuousLinearMap.unitalLevelSet`, `ContinuousLinearMap.sublevelSet`,
  `ContinuousLinearMap.rpowEnd_image_sublevelSet`,
  `ContinuousLinearMap.rpowEnd_symm_mem_unitalLevelSet`: level sets and radial rescaling.
* `ContinuousLinearMap.IsPositiveHomogeneous`, `ContinuousLinearMap.isPositiveHomogeneous_tfae`,
  `ContinuousLinearMap.isContractingGroup_iff_forall_re_pos`: positive homogeneous functions and
  the 5-way characterization.
* `ContinuousLinearMap.IsPositiveHomogeneous.isBounded_sublevelSet`,
  `ContinuousLinearMap.IsPositiveHomogeneous.measurableSet_sublevelSet`,
  `ContinuousLinearMap.IsPositiveHomogeneous.volume_sublevelSet_pos`,
  `ContinuousLinearMap.IsPositiveHomogeneous.volume_sublevelSet_lt_top`,
  `ContinuousLinearMap.IsPositiveHomogeneous.volume_real_sublevelSet`: sublevel measure and
  homogeneous volume scaling.
* `ContinuousLinearMap.symSet`, `ContinuousLinearMap.symSubgroup`,
  `ContinuousLinearMap.IsPositiveHomogeneous.isCompact_symSet`,
  `ContinuousLinearMap.IsPositiveHomogeneous.abs_det_eq_one_of_mem_symSet`,
  `ContinuousLinearMap.IsPositiveHomogeneous.trace_eq_of_mem_exponentSet`,
  `ContinuousLinearMap.IsPositiveHomogeneous.trace_pos_of_mem_exponentSet`,
  `ContinuousLinearMap.homogeneousOrder`,
  `ContinuousLinearMap.IsPositiveHomogeneous.homogeneousOrder_eq_trace`,
  `ContinuousLinearMap.IsPositiveHomogeneous.homogeneousOrder_pos`: symmetry group and
  homogeneous order.
* `ContinuousLinearMap.exponentSet_abs`: equality of exponent sets of `Q` and `|Q|`.
* `ContinuousLinearMap.norm_rpow_isPositiveHomogeneous`,
  `ContinuousLinearMap.exponentSet_norm_rpow`,
  `ContinuousLinearMap.rpow_abs_real_isPositiveHomogeneous`,
  `ContinuousLinearMap.even_pow_real_isPositiveHomogeneous`,
  `ContinuousLinearMap.semiElliptic_isPositiveHomogeneous`,
  `ContinuousLinearMap.not_isPositiveHomogeneous_fst_sq`: canonical benchmarks and negative witness.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Homogeneity with Respect to One-Parameter Groups and Exponent Sets -/

section Homogeneous

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℝ F]

/-- A function `P : V → F` is homogeneous with respect to the one-parameter group generated by
`E : V →L[ℝ] V` if `P (E.rpowEnd t x) = t • P x` for all `t > 0` and `x : V`. -/
def IsHomogeneousWith (E : V →L[ℝ] V) (P : V → F) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : V, P (E.rpowEnd t x) = t • P x

/-- Definitional characterization of `IsHomogeneousWith`. -/
theorem isHomogeneousWith_def (E : V →L[ℝ] V) (P : V → F) :
    IsHomogeneousWith E P ↔ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : V, P (E.rpowEnd t x) = t • P x :=
  Iff.rfl

@[grind =]
theorem isHomogeneousWith_iff (E : V →L[ℝ] V) (P : V → F) :
    IsHomogeneousWith E P ↔ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : V, P (E.rpowEnd t x) = t • P x :=
  Iff.rfl

/-- Evaluation lemma for `IsHomogeneousWith`. -/
theorem IsHomogeneousWith.apply {E : V →L[ℝ] V} {P : V → F} (h : IsHomogeneousWith E P)
    {t : ℝ} (ht : 0 < t) (x : V) : P (E.rpowEnd t x) = t • P x :=
  h ht x

/-- The exponent set of `P : V → F`: all generators `E : V →L[ℝ] V` such that `P` is homogeneous
with respect to `{t ^ E}_{t > 0}`. -/
def exponentSet (P : V → F) : Set (V →L[ℝ] V) :=
  {E | IsHomogeneousWith E P}

/-- Definitional formula for `exponentSet`. -/
theorem exponentSet_def (P : V → F) :
    exponentSet P = {E | IsHomogeneousWith E P} :=
  rfl

@[simp, grind =]
theorem mem_exponentSet_iff (E : V →L[ℝ] V) (P : V → F) :
    E ∈ exponentSet P ↔ IsHomogeneousWith E P :=
  Iff.rfl

/-- Applying `IsHomogeneousWith` via membership in `exponentSet`. -/
theorem apply_rpowEnd_of_mem_exponentSet {E : V →L[ℝ] V} {P : V → F}
    (hE : E ∈ exponentSet P) {t : ℝ} (ht : 0 < t) (x : V) :
    P (E.rpowEnd t x) = t • P x :=
  hE ht x

/-- Negative scaling identity for `E ∈ exponentSet P`. -/
theorem IsHomogeneousWith.rpowEnd_inv {E : V →L[ℝ] V} {P : V → F}
    (h : IsHomogeneousWith E P) {t : ℝ} (ht : 0 < t) (x : V) :
    P (E.rpowEnd t⁻¹ x) = t⁻¹ • P x :=
  h (inv_pos.mpr ht) x

/-- Every function `P : V → F` into a real vector space with a nonempty exponent set vanishes at
the origin. -/
theorem map_zero_of_mem_exponentSet {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    {E : V →L[ℝ] V} {P : V → F'} (hE : E ∈ exponentSet P) : P 0 = 0 := by
  have h2 : P (E.rpowEnd 2 0) = (2 : ℝ) • P 0 := hE (by positivity) 0
  rw [map_zero] at h2
  have hsub : ((2 : ℝ) - 1) • P 0 = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hsub
  exact hsub

end Homogeneous

section HomogeneousAlgebra

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Homogeneity with respect to `E` is closed under addition. -/
theorem IsHomogeneousWith.add [AddCommMonoid F] [DistribMulAction ℝ F] {E : V →L[ℝ] V}
    {P Q : V → F} (hP : IsHomogeneousWith E P) (hQ : IsHomogeneousWith E Q) :
    IsHomogeneousWith E (P + Q) := fun _ ht x ↦ by
  simp [hP ht x, hQ ht x, smul_add]

/-- Homogeneity with respect to `E` is closed under negation. -/
theorem IsHomogeneousWith.neg [AddCommGroup F] [DistribMulAction ℝ F] {E : V →L[ℝ] V}
    {P : V → F} (hP : IsHomogeneousWith E P) : IsHomogeneousWith E (-P) := fun _ ht x ↦ by
  simp [hP ht x]

/-- Homogeneity with respect to `E` is closed under real scalar multiplication. -/
theorem IsHomogeneousWith.smul [MulAction ℝ F] {c : ℝ} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsHomogeneousWith E P) : IsHomogeneousWith E (fun x ↦ c • P x) := fun t ht x ↦ by
  dsimp only
  rw [hP ht x, smul_smul, smul_smul, mul_comm]

end HomogeneousAlgebra

/-! ### 2. Positive Definiteness, Unital Level Sets, and Sublevel Sets -/

section PositiveDefinite

/-- A real-valued function `P : V → ℝ` is positive definite if `P x ≥ 0` for all `x` and
`P x = 0` holds only at `x = 0`. -/
def IsPositiveDefinite {V : Type*} [Zero V] (P : V → ℝ) : Prop :=
  (∀ x : V, 0 ≤ P x) ∧ ∀ x : V, P x = 0 → x = 0

/-- Definitional characterization of `IsPositiveDefinite`. -/
theorem isPositiveDefinite_def {V : Type*} [Zero V] (P : V → ℝ) :
    IsPositiveDefinite P ↔ (∀ x : V, 0 ≤ P x) ∧ ∀ x : V, P x = 0 → x = 0 :=
  Iff.rfl

@[grind =]
theorem isPositiveDefinite_iff {V : Type*} [Zero V] (P : V → ℝ) :
    IsPositiveDefinite P ↔ (∀ x : V, 0 ≤ P x) ∧ ∀ x : V, P x = 0 → x = 0 :=
  Iff.rfl

/-- A positive definite function is everywhere nonnegative. -/
theorem IsPositiveDefinite.nonneg {V : Type*} [Zero V] {P : V → ℝ}
    (hP : IsPositiveDefinite P) (x : V) : 0 ≤ P x :=
  hP.1 x

/-- A positive definite function vanishes only at `0`. -/
theorem IsPositiveDefinite.eq_zero_of_apply_eq_zero {V : Type*} [Zero V] {P : V → ℝ}
    (hP : IsPositiveDefinite P) {x : V} (hx : P x = 0) : x = 0 :=
  hP.2 x hx

/-- A positive definite function is strictly positive away from `0`. -/
theorem IsPositiveDefinite.pos_of_ne_zero {V : Type*} [Zero V] {P : V → ℝ}
    (hP : IsPositiveDefinite P) {x : V} (hx : x ≠ 0) : 0 < P x :=
  lt_of_le_of_ne (hP.nonneg x) fun h0 ↦ hx (hP.eq_zero_of_apply_eq_zero h0.symm)

/-- A positive definite function with a member in its exponent set vanishes at `0`. -/
theorem IsPositiveDefinite.map_zero_of_mem_exponentSet {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : V → ℝ} (hP : IsPositiveDefinite P) {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) : P 0 = 0 := by
  have h2 : P (E.rpowEnd 2 0) = (2 : ℝ) • P 0 := hE (by positivity) 0
  rw [map_zero, smul_eq_mul] at h2
  exact le_antisymm (by linarith) (hP.nonneg 0)

/-- The unital level set `S_P := {η | P η = 1}` of `P : V → ℝ`. -/
def unitalLevelSet {V : Type*} (P : V → ℝ) : Set V :=
  {η | P η = 1}

/-- Definitional formula for `unitalLevelSet`. -/
theorem unitalLevelSet_def {V : Type*} (P : V → ℝ) :
    unitalLevelSet P = {η | P η = 1} :=
  rfl

@[simp, grind =]
theorem mem_unitalLevelSet_iff {V : Type*} (P : V → ℝ) (η : V) :
    η ∈ unitalLevelSet P ↔ P η = 1 :=
  Iff.rfl

/-- The sublevel set `B_P(τ) := {ξ | P ξ < τ}` of `P : V → ℝ`. -/
def sublevelSet {V : Type*} (P : V → ℝ) (τ : ℝ) : Set V :=
  {ξ | P ξ < τ}

/-- Definitional formula for `sublevelSet`. -/
theorem sublevelSet_def {V : Type*} (P : V → ℝ) (τ : ℝ) :
    sublevelSet P τ = {ξ | P ξ < τ} :=
  rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {V : Type*} (P : V → ℝ) (τ : ℝ) (ξ : V) :
    ξ ∈ sublevelSet P τ ↔ P ξ < τ :=
  Iff.rfl

/-- Sublevel sets are monotone in the cutoff `τ`. -/
theorem sublevelSet_mono {V : Type*} (P : V → ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    sublevelSet P τ₁ ⊆ sublevelSet P τ₂ := fun _ hξ ↦
  lt_of_lt_of_le hξ h

section LevelScaling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Preimage of a sublevel set under `E.rpowEnd t` (`t > 0`) for `E ∈ exponentSet P`. -/
theorem rpowEnd_preimage_sublevelSet {P : V → ℝ} {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {t : ℝ} (ht : 0 < t) (τ : ℝ) :
    E.rpowEnd t ⁻¹' sublevelSet P τ = sublevelSet P (t⁻¹ * τ) := by
  ext x
  simp only [mem_preimage, mem_sublevelSet_iff, hE ht x, smul_eq_mul]
  exact ⟨fun h ↦ (lt_inv_mul_iff₀ ht).mpr h, fun h ↦ (lt_inv_mul_iff₀ ht).mp h⟩

/-- Image of a sublevel set under `E.rpowEnd t` (`t > 0`) for `E ∈ exponentSet P`. -/
theorem rpowEnd_image_sublevelSet [CompleteSpace V] {P : V → ℝ} {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) {t : ℝ} (ht : 0 < t) (τ : ℝ) :
    E.rpowEnd t '' sublevelSet P τ = sublevelSet P (t * τ) := by
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sublevelSet_iff, hE ht x, smul_eq_mul]
    exact mul_lt_mul_of_pos_left hx ht
  · intro hy
    refine ⟨E.rpowEnd t⁻¹ y, ?_, E.rpowEnd_apply_inv t y⟩
    rw [mem_sublevelSet_iff, hE (inv_pos.mpr ht) y, smul_eq_mul]
    rwa [inv_mul_lt_iff₀ ht]

/-- Radial projection onto the unital level set: for `ξ ≠ 0`, `(P ξ)⁻¹ ^ E ξ ∈ unitalLevelSet P`. -/
theorem rpowEnd_symm_mem_unitalLevelSet {P : V → ℝ} (hP : IsPositiveDefinite P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {ξ : V} (hξ : ξ ≠ 0) :
    E.rpowEnd (P ξ)⁻¹ ξ ∈ unitalLevelSet P := by
  have hpos : 0 < P ξ := hP.pos_of_ne_zero hξ
  rw [mem_unitalLevelSet_iff, hE (inv_pos.mpr hpos) ξ, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

/-- Polar parametrization of nonzero points in a sublevel set. -/
theorem sublevelSet_diff_zero_eq [CompleteSpace V] {P : V → ℝ} (hP : IsPositiveDefinite P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) (τ : ℝ) :
    sublevelSet P τ \ {0} =
      {ξ | ∃ t ∈ Ioo (0 : ℝ) τ, ∃ η ∈ unitalLevelSet P, ξ = E.rpowEnd t η} := by
  ext ξ
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_Ioo, mem_unitalLevelSet_iff]
  constructor
  · rintro ⟨hξτ, hξ0⟩
    have hpos : 0 < P ξ := hP.pos_of_ne_zero hξ0
    refine ⟨P ξ, ⟨hpos, hξτ⟩, E.rpowEnd (P ξ)⁻¹ ξ, ?_, (E.rpowEnd_apply_inv (P ξ) ξ).symm⟩
    exact rpowEnd_symm_mem_unitalLevelSet hP hE hξ0
  · rintro ⟨t, ⟨ht0, htτ⟩, η, hη, rfl⟩
    have hη0 : η ≠ 0 := by
      rintro rfl
      have h0 := ContinuousLinearMap.map_zero_of_mem_exponentSet hE
      linarith
    refine ⟨?_, fun hzero ↦ hη0 ?_⟩
    · simpa [hE ht0 η, hη] using htτ
    · have := congrArg (E.rpowEnd t⁻¹) hzero
      simpa using this

end LevelScaling

end PositiveDefinite

/-! ### 3. Positive Homogeneous Functions -/

section PositiveHomogeneous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real-valued function `P : V → ℝ` is positive homogeneous if it is continuous, positive
definite, has a nonempty exponent set, and has a compact unital level set. -/
structure IsPositiveHomogeneous (P : V → ℝ) : Prop where
  /-- Continuity of `P` on `V`. -/
  continuous : Continuous P
  /-- Positive definiteness of `P`. -/
  posDef : IsPositiveDefinite P
  /-- Nonemptiness of the exponent set `exponentSet P`. -/
  nonempty_exponentSet : (exponentSet P).Nonempty
  /-- Compactness of the unital level set `unitalLevelSet P`. -/
  isCompact_unitalLevelSet : IsCompact (unitalLevelSet P)

/-- Definitional characterization of `IsPositiveHomogeneous`. -/
theorem isPositiveHomogeneous_def (P : V → ℝ) :
    IsPositiveHomogeneous P ↔
      Continuous P ∧ IsPositiveDefinite P ∧ (exponentSet P).Nonempty ∧
        IsCompact (unitalLevelSet P) :=
  ⟨fun h ↦ ⟨h.continuous, h.posDef, h.nonempty_exponentSet, h.isCompact_unitalLevelSet⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

@[grind =]
theorem isPositiveHomogeneous_iff (P : V → ℝ) :
    IsPositiveHomogeneous P ↔
      Continuous P ∧ IsPositiveDefinite P ∧ (exponentSet P).Nonempty ∧
        IsCompact (unitalLevelSet P) :=
  isPositiveHomogeneous_def P

/-- Every positive homogeneous function vanishes at `0`. -/
theorem IsPositiveHomogeneous.map_zero {P : V → ℝ} (hP : IsPositiveHomogeneous P) : P 0 = 0 :=
  let ⟨_, hE⟩ := hP.nonempty_exponentSet
  hP.posDef.map_zero_of_mem_exponentSet hE

/-- On a nontrivial normed space, the unital level set of a positive homogeneous function is
nonempty. -/
theorem IsPositiveHomogeneous.nonempty_unitalLevelSet [Nontrivial V] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : (unitalLevelSet P).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
  exact ⟨E.rpowEnd (P v)⁻¹ v, rpowEnd_symm_mem_unitalLevelSet hP.posDef hE hv⟩

/-- Sublevel sets of a positive homogeneous function are open. -/
theorem IsPositiveHomogeneous.isOpen_sublevelSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    (τ : ℝ) : IsOpen (sublevelSet P τ) :=
  hP.continuous.isOpen_preimage _ isOpen_Iio

/-- Sublevel sets of a positive homogeneous function are measurable. -/
theorem IsPositiveHomogeneous.measurableSet_sublevelSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    [MeasurableSpace V] [OpensMeasurableSpace V] (τ : ℝ) :
    MeasurableSet (sublevelSet P τ) :=
  (hP.isOpen_sublevelSet τ).measurableSet

end PositiveHomogeneous

/-! ### 4. Spectral Characterization and Five-Way Equivalence -/

section SpectralAndTFAE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private instance instFiniteDimensionalComplexification :
    FiniteDimensional ℂ (TauCeti.Complexification V) := by
  let : FiniteDimensional ℝ (TauCeti.Complexification V) :=
    (TauCeti.Complexification.equivProd V).symm.toLinearEquiv.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (TauCeti.Complexification V)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma complexification_nontrivial [Nontrivial V] :
    Nontrivial (TauCeti.Complexification V) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact ⟨⟨TauCeti.Complexification.ofReal x, TauCeti.Complexification.ofReal y,
    fun h ↦ hxy (by simpa using congrArg TauCeti.Complexification.re h)⟩⟩

private theorem complexify_rpowEnd (E : V →L[ℝ] V) (r : ℝ) :
    (E.rpowEnd r).complexify = NormedSpace.exp ((Real.log r : ℂ) • E.complexify) := by
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (TauCeti.Complexification V →L[ℂ] TauCeti.Complexification V) :=
    .restrictScalars ℚ ℂ _
  have hmap := NormedSpace.map_exp (complexifyAlgHom V).toRingHom
    (continuous_complexifyAlgHom (X := V)) (Real.log r • E)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, complexifyAlgHom_apply] at hmap
  rw [rpowEnd_def, hmap, ← complexifyₗᵢ_apply, (complexifyₗᵢ V V).map_smul,
    complexifyₗᵢ_apply, Complex.coe_smul]

/-- Lyapunov's theorem on finite-dimensional real normed spaces: `E` generates a contracting
one-parameter group if and only if every complex eigenvalue of `E.complexify` has strictly
positive real part. -/
theorem isContractingGroup_iff_forall_re_pos (E : V →L[ℝ] V) :
    E.IsContractingGroup ↔ ∀ μ ∈ spectrum ℂ E.complexify, 0 < μ.re := by
  refine ⟨fun hE μ hμ ↦ hE.re_pos_of_mem_spectrum_complexify hμ, fun hpos ↦ ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨?_⟩
    have h0 : ∀ r : ℝ, ‖E.rpowEnd r‖ = 0 := fun r ↦ by
      have : E.rpowEnd r = 0 := Subsingleton.elim _ _
      simp [this]
    simp [h0]
  let : Nontrivial (TauCeti.Complexification V) := complexification_nontrivial
  let B := NormedSpace.exp (-E.complexify)
  have hspec_ne : (spectrum ℂ E.complexify).Nonempty := spectrum.nonempty E.complexify
  obtain ⟨μ₀, hμ₀, hmin⟩ := (spectrum.isCompact E.complexify).exists_isMinOn hspec_ne
    Complex.continuous_re.continuousOn
  have hμ₀_pos : 0 < μ₀.re := hpos μ₀ hμ₀
  have hlt1 : Real.exp (-μ₀.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ₀_pos)
  let c : ℝ := (Real.exp (-μ₀.re) + 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  let bnd : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hspec_B : ∀ z ∈ spectrum ℂ B, ‖z‖₊ < bnd := by
    intro z hz
    dsimp [B] at hz
    rw [ContinuousLinearMap.spectrum_exp] at hz
    obtain ⟨lam, hlam, rfl⟩ := hz
    have hlam_spec : -lam ∈ spectrum ℂ E.complexify := by
      rw [← spectrum.neg_eq] at hlam
      simpa using hlam
    have hlam_le : Real.exp lam.re ≤ Real.exp (-μ₀.re) := by
      rw [Real.exp_le_exp]
      have hre : μ₀.re ≤ (-lam).re := hmin hlam_spec
      simpa using neg_le_neg hre
    rw [← NNReal.coe_lt_coe, coe_nnNorm, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
    change Real.exp lam.re < c
    dsimp [c]
    linarith
  have hrad : spectralRadius ℂ B < bnd := spectrum.spectralRadius_lt_of_forall_lt B hspec_B
  have htend := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hrad))
  have hpow (n : ℕ) (hn : N + 1 ≤ n) : ‖B ^ n‖ ≤ c ^ n := by
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hlt := (hN n (by omega)).le
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_rpow, coe_nnNorm] at hlt
    have hpow_le := Real.rpow_le_rpow (by positivity) hlt (by positivity : (0 : ℝ) ≤ n)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow_le
    exact hpow_le
  have hc_pow : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt1
  have hfloor : Tendsto (fun r : ℝ ↦ ⌊Real.log r⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  have hmaj : Tendsto (fun r : ℝ ↦ c ^ ⌊Real.log r⁻¹⌋₊ * Real.exp ‖E‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_mul] using (hc_pow.comp hfloor).mul_const (Real.exp ‖E‖)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-(N + 1 : ℝ)))] with r hr
  have hr_pos : 0 < r := hr.1
  have hlog_gt : (N + 1 : ℝ) < Real.log r⁻¹ := by
    have hexp_lt : Real.exp (N + 1 : ℝ) < r⁻¹ := by
      rw [← inv_inv (Real.exp (N + 1 : ℝ)), ← Real.exp_neg]
      exact (inv_lt_inv₀ (Real.exp_pos _) hr_pos).mpr hr.2
    exact (Real.lt_log_iff_exp_lt (inv_pos.mpr hr_pos)).mpr hexp_lt
  have hn : N + 1 ≤ ⌊Real.log r⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hlog_gt.le)
  let n : ℕ := ⌊Real.log r⁻¹⌋₊
  let s : ℝ := Real.log r⁻¹ - n
  have hlog_nonneg : 0 ≤ Real.log r⁻¹ := by linarith
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hlog_nonneg)
  have hs1 : s ≤ 1 := by linarith [Nat.lt_floor_add_one (Real.log r⁻¹)]
  have hsplit : (Real.log r : ℂ) • E.complexify =
      (n : ℂ) • (-E.complexify) + (s : ℂ) • (-E.complexify) := by
    have hlogr : Real.log r = -((n : ℝ) + s) := by
      dsimp [s]
      have hli : Real.log r = -Real.log r⁻¹ := by rw [Real.log_inv, neg_neg]
      linarith
    rw [hlogr]
    push_cast
    module
  have hexp_split :
      (E.rpowEnd r).complexify = B ^ n * NormedSpace.exp ((s : ℂ) • (-E.complexify)) := by
    let +nondep : NormedAlgebra ℚ (TauCeti.Complexification V →L[ℂ] TauCeti.Complexification V) :=
      .restrictScalars ℚ ℂ _
    rw [complexify_rpowEnd, hsplit]
    have hcomm : Commute ((n : ℂ) • (-E.complexify)) ((s : ℂ) • (-E.complexify)) :=
      ((Commute.refl _).smul_left _).smul_right _
    rw [NormedSpace.exp_add_of_commute hcomm, Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  have hBn : ‖B ^ n‖ ≤ c ^ n := hpow n hn
  have hBs : ‖NormedSpace.exp ((s : ℂ) • (-E.complexify))‖ ≤ Real.exp ‖E‖ := by
    refine (TauCeti.norm_exp_smul_le norm_id_le (-E.complexify) (s : ℂ)).trans ?_
    rw [Real.exp_le_exp, norm_neg, norm_complexify, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_right (norm_nonneg E) hs1
  calc ‖E.rpowEnd r‖
      = ‖(E.rpowEnd r).complexify‖ := (norm_complexify _).symm
    _ ≤ ‖B ^ n‖ * ‖NormedSpace.exp ((s : ℂ) • (-E.complexify))‖ := by
        rw [hexp_split]
        exact norm_mul_le _ _
    _ ≤ c ^ n * Real.exp ‖E‖ := by gcongr

/-- If `P` is continuous, positive definite, and homogeneous with respect to `E` on a
finite-dimensional normed space, every complex eigenvalue of `E.complexify` has strictly
positive real part. -/
theorem IsPositiveDefinite.re_pos_of_mem_spectrum_complexify {P : V → ℝ} (hcont : Continuous P)
    (hpd : IsPositiveDefinite P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ E.complexify) : 0 < μ.re := by
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eig : E.complexify v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hnorm (r : ℝ) (hr : 0 < r) : ‖(E.rpowEnd r).complexify v‖ = r ^ μ.re * ‖v‖ := by
    have heig : ((Real.log r : ℂ) • E.complexify) v = ((Real.log r : ℂ) * μ) • v := by
      rw [smul_apply, hv_eig, smul_smul]
    have hexp := exp_apply_of_apply_eq_smul ((Real.log r : ℂ) • E.complexify) heig
    rw [← complexify_rpowEnd, ← Complex.exp_eq_exp_ℂ] at hexp
    rw [hexp, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Real.rpow_def_of_pos hr]
  by_contra! hle
  have hbound_re (r : ℝ) (hr : 1 ≤ r) : E.rpowEnd r v.re ∈ closedBall (0 : V) ‖v‖ := by
    rw [mem_closedBall_zero_iff]
    calc ‖E.rpowEnd r v.re‖
        = ‖((E.rpowEnd r).complexify v).re‖ := by rw [complexify_apply_re]
      _ ≤ ‖(E.rpowEnd r).complexify v‖ := TauCeti.Complexification.norm_re_le _
      _ = r ^ μ.re * ‖v‖ := hnorm r (zero_lt_one.trans_le hr)
      _ ≤ 1 * ‖v‖ := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hr hle
      _ = ‖v‖ := one_mul _
  have hbound_im (r : ℝ) (hr : 1 ≤ r) : E.rpowEnd r v.im ∈ closedBall (0 : V) ‖v‖ := by
    rw [mem_closedBall_zero_iff]
    calc ‖E.rpowEnd r v.im‖
        = ‖((E.rpowEnd r).complexify v).im‖ := by rw [complexify_apply_im]
      _ ≤ ‖(E.rpowEnd r).complexify v‖ := TauCeti.Complexification.norm_im_le _
      _ = r ^ μ.re * ‖v‖ := hnorm r (zero_lt_one.trans_le hr)
      _ ≤ 1 * ‖v‖ := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hr hle
      _ = ‖v‖ := one_mul _
  have hne : v.re ≠ 0 ∨ v.im ≠ 0 := by
    by_contra! h0
    exact hv.2 (TauCeti.Complexification.ext h0.1 h0.2)
  obtain ⟨z, hz, hzbnd⟩ : ∃ z : V, z ≠ 0 ∧ ∀ r ≥ 1, E.rpowEnd r z ∈ closedBall (0 : V) ‖v‖ := by
    rcases hne with hre | him
    · exact ⟨v.re, hre, hbound_re⟩
    · exact ⟨v.im, him, hbound_im⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V) ‖v‖).bddAbove_image hcont.continuousOn
  have hPz : 0 < P z := hpd.pos_of_ne_zero hz
  let r : ℝ := max 1 ((B + 1) / P z)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hle_B : r * P z ≤ B := by
    rw [← smul_eq_mul, ← hE hr_pos z]
    exact hB ⟨E.rpowEnd r z, hzbnd r hr1, rfl⟩
  have hgt_B : B < r * P z := by
    calc B < B + 1 := lt_add_one B
      _ = ((B + 1) / P z) * P z := (div_mul_cancel₀ _ hPz.ne').symm
      _ ≤ r * P z := by gcongr; exact le_max_right _ _
  linarith

/-- In finite dimensions, any generator in the exponent set of a continuous positive definite
function generates a contracting one-parameter group. -/
theorem IsPositiveDefinite.isContractingGroup_of_mem_exponentSet {P : V → ℝ}
    (hcont : Continuous P) (hpd : IsPositiveDefinite P) {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) : E.IsContractingGroup :=
  (isContractingGroup_iff_forall_re_pos E).mpr fun _ hμ ↦
    hpd.re_pos_of_mem_spectrum_complexify hcont hE hμ

private theorem exists_norm_ge_one_lt_of_isContractingGroup {P : V → ℝ} (hcont : Continuous P)
    (hpd : IsPositiveDefinite P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (hEc : E.IsContractingGroup) :
    ∃ M > 0, ∀ ξ : V, M ≤ ‖ξ‖ → 1 < P ξ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨1, one_pos, fun ξ hξ ↦ ?_⟩
    have h0 : ξ = 0 := Subsingleton.elim _ _
    simp [h0] at hξ
    linarith
  have hS_ne : (sphere (0 : V) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne hcont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    simp [h0] at hu₀
  have hPu₀ : 0 < P u₀ := hpd.pos_of_ne_zero hu₀_ne
  let m : ℝ := min (P u₀) 1
  have hm_pos : 0 < m := lt_min hPu₀ one_pos
  have hm_le1 : m ≤ 1 := min_le_right _ _
  have hm_le_P : ∀ u ∈ sphere (0 : V) 1, m ≤ P u := fun u hu ↦
    (min_le_left _ _).trans (hmin hu)
  let M : ℝ := (m⁻¹) ^ ‖E‖ + 1
  have hm_inv_ge1 : 1 ≤ m⁻¹ := (one_le_inv₀ hm_pos).mpr hm_le1
  have hpow_ge1 : 1 ≤ (m⁻¹) ^ ‖E‖ := Real.one_le_rpow hm_inv_ge1 (norm_nonneg E)
  have hM_pos : 0 < M := by positivity
  have hM_gt1 : 1 < M := by dsimp [M]; linarith
  refine ⟨M, hM_pos, fun ξ hξM ↦ ?_⟩
  by_contra! hPξ
  have hξ_gt1 : 1 < ‖ξ‖ := hM_gt1.trans_le hξM
  let g : ℝ → ℝ := fun r ↦ ‖E.rpowEnd r ξ‖
  have hlt1 : ∀ᶠ r in 𝓝[>] 0, g r < 1 :=
    (hEc.tendsto_apply ξ).eventually (gt_mem_nhds one_pos)
  obtain ⟨r₀, hr₀_pos, hr₀_lt1, hr₀_g⟩ : ∃ r₀, 0 < r₀ ∧ r₀ < 1 ∧ g r₀ < 1 := by
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis 0).eventually_iff.mp hlt1
    refine ⟨min (δ / 2) (1 / 2), by positivity, by linarith [min_le_right (δ / 2) (1 / 2)], ?_⟩
    exact hδ ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)⟩
  have hg_cont : ContinuousOn g (Icc r₀ 1) :=
    continuous_norm.comp_continuousOn <|
      (E.continuousOn_rpowEnd.mono fun _ (hx : _ ∈ Icc r₀ 1) ↦
        hr₀_pos.trans_le hx.1).clm_apply continuousOn_const
  have h1_mem : (1 : ℝ) ∈ Icc (g r₀) (g 1) := by
    refine ⟨hr₀_g.le, ?_⟩
    dsimp [g]
    rw [rpowEnd_one_apply]
    exact hξ_gt1.le
  obtain ⟨r, hr_mem, hgr⟩ := intermediate_value_Icc hr₀_lt1.le hg_cont h1_mem
  have hr_pos : 0 < r := hr₀_pos.trans_le hr_mem.1
  have hr_le1 : r ≤ 1 := hr_mem.2
  have hu_mem : E.rpowEnd r ξ ∈ sphere (0 : V) 1 := by simpa [g, mem_sphere_zero_iff_norm] using hgr
  have hm_le_r : m ≤ r := by
    have h1 := hm_le_P (E.rpowEnd r ξ) hu_mem
    rw [hE hr_pos ξ, smul_eq_mul] at h1
    have hPξ_nonneg : 0 ≤ P ξ := hpd.nonneg ξ
    nlinarith
  have hinv_ge1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le1
  have hinv_le : r⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hr_pos hm_pos).mpr hm_le_r
  have hnorm_inv : ‖E.rpowEnd r⁻¹‖ ≤ (m⁻¹) ^ ‖E‖ := by
    refine (E.norm_rpowEnd_le hinv_ge1).trans ?_
    exact Real.rpow_le_rpow (by positivity) hinv_le (norm_nonneg E)
  have hξ_le : ‖ξ‖ ≤ (m⁻¹) ^ ‖E‖ := by
    calc ‖ξ‖
        = ‖E.rpowEnd r⁻¹ (E.rpowEnd r ξ)‖ := by rw [rpowEnd_inv_apply]
      _ ≤ ‖E.rpowEnd r⁻¹‖ * ‖E.rpowEnd r ξ‖ := (E.rpowEnd r⁻¹).le_opNorm _
      _ = ‖E.rpowEnd r⁻¹‖ * g r := rfl
      _ = ‖E.rpowEnd r⁻¹‖ * 1 := by rw [hgr]
      _ ≤ (m⁻¹) ^ ‖E‖ := by simpa using hnorm_inv
  linarith [hξ_le, hξM]

/-- Five-way characterization of positive homogeneous functions on finite-dimensional real normed
spaces. -/
theorem isPositiveHomogeneous_tfae {P : V → ℝ} (hcont : Continuous P)
    (hpd : IsPositiveDefinite P) (hexp : (exponentSet P).Nonempty) :
    List.TFAE
      [ IsCompact (unitalLevelSet P)
      , ∃ M > 0, ∀ ξ : V, M ≤ ‖ξ‖ → 1 < P ξ
      , ∀ E ∈ exponentSet P, E.IsContractingGroup
      , ∃ E ∈ exponentSet P, E.IsContractingGroup
      , Tendsto P (cobounded V) atTop
      ] := by
  tfae_have 1 → 3 := fun _ E hE ↦ hpd.isContractingGroup_of_mem_exponentSet hcont hE
  tfae_have 3 → 4 := fun h3 ↦ let ⟨E, hE⟩ := hexp; ⟨E, hE, h3 E hE⟩
  tfae_have 4 → 2 := by
    rintro ⟨E, hE, hEc⟩
    exact exists_norm_ge_one_lt_of_isContractingGroup hcont hpd hE hEc
  tfae_have 2 → 1 := by
    rintro ⟨M, _, hM⟩
    have hclosed : IsClosed (unitalLevelSet P) := isClosed_singleton.preimage hcont
    have hbdd : Bornology.IsBounded (unitalLevelSet P) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨M, fun η hη ↦ ?_⟩
      by_contra! hlt
      have := hM η hlt.le
      rw [mem_unitalLevelSet_iff] at hη
      linarith
    exact isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  tfae_have 4 → 5 := by
    rintro ⟨E, hE, hEc⟩
    obtain ⟨M, hM_pos, hM⟩ := exists_norm_ge_one_lt_of_isContractingGroup hcont hpd hE hEc
    rw [Filter.tendsto_atTop]
    intro b
    let A : ℝ := max b 1
    have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    let R : ℝ := ‖E.rpowEnd A‖ * M + 1
    filter_upwards [eventually_cobounded_le_norm R] with ξ hξR
    let ζ : V := E.rpowEnd A⁻¹ ξ
    have hnorm_lt : ‖E.rpowEnd A‖ * M < ‖E.rpowEnd A‖ * ‖ζ‖ := by
      calc ‖E.rpowEnd A‖ * M
          < R := by dsimp [R]; linarith
        _ ≤ ‖ξ‖ := hξR
        _ = ‖E.rpowEnd A ζ‖ := by dsimp [ζ]; rw [rpowEnd_apply_inv]
        _ ≤ ‖E.rpowEnd A‖ * ‖ζ‖ := (E.rpowEnd A).le_opNorm ζ
    have hM_lt : M < ‖ζ‖ := lt_of_mul_lt_mul_left hnorm_lt (norm_nonneg _)
    have h1_lt : 1 < P ζ := hM ζ hM_lt.le
    have hPξ : P ξ = A * P ζ := by
      calc P ξ = P (E.rpowEnd A ζ) := by dsimp [ζ]; rw [rpowEnd_apply_inv]
        _ = A * P ζ := by rw [hE hA_pos ζ, smul_eq_mul]
    have hA_lt : A < P ξ := by
      rw [hPξ]
      exact lt_mul_of_one_lt_right hA_pos h1_lt
    exact (le_max_left b 1).trans hA_lt.le
  tfae_have 5 → 2 := by
    intro h5
    have hev : ∀ᶠ ξ in cobounded V, 1 < P ξ := h5.eventually (eventually_gt_atTop 1)
    obtain ⟨C, _, hC⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
    refine ⟨max C 1, by positivity, fun ξ hξ ↦ hC ((le_max_left C 1).trans hξ)⟩
  tfae_finish

/-- Every generator in the exponent set of a positive homogeneous function on a finite-dimensional
space generates a contracting one-parameter group. -/
theorem IsPositiveHomogeneous.isContractingGroup {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) : E.IsContractingGroup := by
  have hiff := (isPositiveHomogeneous_tfae hP.continuous hP.posDef hP.nonempty_exponentSet).out 1 3
  exact (hiff.mp hP.isCompact_unitalLevelSet) E hE

/-- Coercivity outside a ball for a positive homogeneous function on a finite-dimensional space. -/
theorem IsPositiveHomogeneous.exists_norm_ge_one_lt {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    ∃ M > 0, ∀ ξ : V, M ≤ ‖ξ‖ → 1 < P ξ :=
  ((isPositiveHomogeneous_tfae hP.continuous hP.posDef hP.nonempty_exponentSet).out 1 2).mp
    hP.isCompact_unitalLevelSet

/-- A positive homogeneous function on a finite-dimensional space tends to `+∞` along
`cobounded`. -/
theorem IsPositiveHomogeneous.tendsto_cobounded {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    Tendsto P (cobounded V) atTop :=
  ((isPositiveHomogeneous_tfae hP.continuous hP.posDef hP.nonempty_exponentSet).out 1 5).mp
    hP.isCompact_unitalLevelSet

/-- Every sublevel set `sublevelSet P τ` of a positive homogeneous function in finite dimensions is
bounded. -/
theorem IsPositiveHomogeneous.isBounded_sublevelSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    (τ : ℝ) : Bornology.IsBounded (sublevelSet P τ) := by
  rcases le_or_gt τ 0 with hτ | hτ
  · have hempty : sublevelSet P τ = ∅ := by
      ext ξ
      simp only [mem_sublevelSet_iff, mem_empty_iff_false, iff_false, not_lt]
      exact hτ.trans (hP.posDef.nonneg ξ)
    rw [hempty]
    exact Bornology.isBounded_empty
  · obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
    obtain ⟨M, _, hM⟩ := hP.exists_norm_ge_one_lt
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖E.rpowEnd τ‖ * M, fun ξ hξ ↦ ?_⟩
    have hPinv : P (E.rpowEnd τ⁻¹ ξ) < 1 := by
      rw [hE (inv_pos.mpr hτ) ξ, smul_eq_mul]
      exact (inv_mul_lt_iff₀ hτ).mpr (by simpa using hξ)
    have hnorm_inv : ‖E.rpowEnd τ⁻¹ ξ‖ < M := by
      by_contra! hle
      exact absurd (hM _ hle) hPinv.not_gt
    calc ‖ξ‖
        = ‖E.rpowEnd τ (E.rpowEnd τ⁻¹ ξ)‖ := by rw [rpowEnd_apply_inv]
      _ ≤ ‖E.rpowEnd τ‖ * ‖E.rpowEnd τ⁻¹ ξ‖ := (E.rpowEnd τ).le_opNorm _
      _ ≤ ‖E.rpowEnd τ‖ * M := by gcongr

end SpectralAndTFAE

/-! ### 5. Symmetry Group and Homogeneous Order -/

section SymmetryAndOrder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The symmetry set `Sym(P)` of linear endomorphisms preserving `P`: `P (O ξ) = P ξ`. -/
def symSet (P : V → ℝ) : Set (V →L[ℝ] V) :=
  {O | ∀ ξ : V, P (O ξ) = P ξ}

/-- Definitional formula for `symSet`. -/
theorem symSet_def (P : V → ℝ) :
    symSet P = {O | ∀ ξ : V, P (O ξ) = P ξ} :=
  rfl

@[simp, grind =]
theorem mem_symSet_iff (P : V → ℝ) (O : V →L[ℝ] V) :
    O ∈ symSet P ↔ ∀ ξ : V, P (O ξ) = P ξ :=
  Iff.rfl

private lemma units_mul_inv_apply (u : (V →L[ℝ] V)ˣ) (ξ : V) :
    (u : V →L[ℝ] V) (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ξ) = ξ := by
  rw [← comp_apply, ← mul_def, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self]

/-- The symmetry group `Sym(P)` as a subgroup of `(V →L[ℝ] V)ˣ`. -/
def symSubgroup (P : V → ℝ) : Subgroup (V →L[ℝ] V)ˣ where
  carrier := {u | ∀ ξ : V, P ((u : V →L[ℝ] V) ξ) = P ξ}
  one_mem' _ := rfl
  mul_mem' {u v} hu hv ξ := by
    change P ((u : V →L[ℝ] V) ((v : V →L[ℝ] V) ξ)) = P ξ
    rw [hu, hv]
  inv_mem' {u} hu ξ := by
    rw [← hu (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ξ), units_mul_inv_apply]

@[simp, grind =]
theorem mem_symSubgroup_iff (P : V → ℝ) (u : (V →L[ℝ] V)ˣ) :
    u ∈ symSubgroup P ↔ ∀ ξ : V, P ((u : V →L[ℝ] V) ξ) = P ξ :=
  Iff.rfl

/-- For a continuous function `P : V → ℝ`, `symSet P` is closed in `V →L[ℝ] V`. -/
theorem isClosed_symSet {P : V → ℝ} (hcont : Continuous P) : IsClosed (symSet P) := by
  have heq : symSet P = ⋂ ξ : V, {O : V →L[ℝ] V | P (O ξ) = P ξ} := by
    ext O
    simp
  rw [heq]
  refine isClosed_iInter fun ξ ↦ isClosed_eq ?_ continuous_const
  exact hcont.comp (ContinuousLinearMap.apply ℝ V ξ).continuous

variable [FiniteDimensional ℝ V]

/-- For a positive homogeneous function on a finite-dimensional space, `symSet P` is bounded. -/
theorem IsPositiveHomogeneous.isBounded_symSet {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    Bornology.IsBounded (symSet P) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨0, fun O _ ↦ ?_⟩
    have h0 : O = 0 := Subsingleton.elim _ _
    simp [h0]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) 1).bddAbove_image hP.continuous.continuousOn
  let C' : ℝ := max C 1
  obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (hP.tendsto_cobounded.eventually (eventually_gt_atTop C'))
  let M : ℝ := max R₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, fun O hO ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound O hM_pos.le fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hu_mem : ‖x‖⁻¹ • x ∈ closedBall (0 : V) 1 := by
    simp [norm_smul, hx]
  have hPu : P (O (‖x‖⁻¹ • x)) ≤ C' := by
    rw [hO]
    exact (hC ⟨‖x‖⁻¹ • x, hu_mem, rfl⟩).trans (le_max_left _ _)
  have hO_lt : ‖O (‖x‖⁻¹ • x)‖ < M := by
    by_contra! hle
    have hgt := hR₀ ((le_max_left R₀ 1).trans hle)
    linarith
  have hnorm_smul : ‖O (‖x‖⁻¹ • x)‖ = ‖x‖⁻¹ * ‖O x‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  rw [hnorm_smul, inv_mul_lt_iff₀ (norm_pos_iff.mpr hx)] at hO_lt
  linarith

/-- For a positive homogeneous function on a finite-dimensional space, `symSet P` is compact. -/
theorem IsPositiveHomogeneous.isCompact_symSet {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    IsCompact (symSet P) :=
  isCompact_iff_isClosed_bounded.mpr ⟨isClosed_symSet hP.continuous, hP.isBounded_symSet⟩

/-- Every element of `symSet P` for a positive homogeneous function in finite dimensions is a
unit in `V →L[ℝ] V`. -/
theorem IsPositiveHomogeneous.isUnit_of_mem_symSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {O : V →L[ℝ] V} (hO : O ∈ symSet P) : IsUnit O := by
  have hinj : Function.Injective (O : V →ₗ[ℝ] V) := by
    intro x y hxy
    have hsub : (O : V →ₗ[ℝ] V) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hPsub : P (x - y) = 0 := by
      calc P (x - y) = P (O (x - y)) := (hO (x - y)).symm
        _ = P 0 := by rw [show O (x - y) = (O : V →ₗ[ℝ] V) (x - y) from rfl, hsub]
        _ = 0 := hP.map_zero
    exact sub_eq_zero.mp (hP.posDef.eq_zero_of_apply_eq_zero hPsub)
  have hbij : Function.Bijective (O : V →ₗ[ℝ] V) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : V ≃L[ℝ] V := (LinearEquiv.ofBijective (O : V →ₗ[ℝ] V) hbij).toContinuousLinearEquiv
  let u : (V →L[ℝ] V)ˣ :=
    { val := O
      inv := (e.symm : V →L[ℝ] V)
      val_inv := ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
      inv_val := ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x }
  exact ⟨u, rfl⟩

/-- Every symmetry `O ∈ symSet P` of a positive homogeneous function in finite dimensions is
unimodular: `|(O : V →ₗ[ℝ] V).det| = 1`. -/
theorem IsPositiveHomogeneous.abs_det_eq_one_of_mem_symSet {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {O : V →L[ℝ] V} (hO : O ∈ symSet P) :
    |(O : V →ₗ[ℝ] V).det| = 1 := by
  have hpow_mem (T : V →L[ℝ] V) (hT : T ∈ symSet P) : ∀ n : ℕ, T ^ n ∈ symSet P := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
        intro ξ
        rw [pow_succ, mul_apply_eq_comp, ih (T ξ), hT ξ]
  have hdet_cont : Continuous fun T : V →L[ℝ] V ↦ |T.det| :=
    continuous_abs.comp ContinuousLinearMap.continuous_det
  obtain ⟨B, hB⟩ := hP.isCompact_symSet.bddAbove_image hdet_cont.continuousOn
  have hdet_le_one (T : V →L[ℝ] V) (hT : T ∈ symSet P) : |T.det| ≤ 1 := by
    by_contra! hgt
    have htend : Tendsto (fun n : ℕ ↦ |T.det| ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop B)).exists
    have hmem : |(T ^ n).det| ≤ B := hB ⟨T ^ n, hpow_mem T hT n, rfl⟩
    have hpow_det : |(T ^ n).det| = |T.det| ^ n := by
      change |LinearMap.det ((T ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)| = _
      rw [ContinuousLinearMap.toLinearMap_pow, LinearMap.det.map_pow, abs_pow]
    linarith
  obtain ⟨u, rfl⟩ := hP.isUnit_of_mem_symSet hO
  have hu_inv_mem : ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∈ symSet P := fun ξ ↦ by
    rw [← hO (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ξ), units_mul_inv_apply]
  have h1 : |(u : V →L[ℝ] V).det| ≤ 1 := hdet_le_one (u : V →L[ℝ] V) hO
  have h2 : |((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V).det| ≤ 1 := hdet_le_one _ hu_inv_mem
  have hprod : |(u : V →L[ℝ] V).det| * |((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V).det| = 1 := by
    rw [← abs_mul]
    change |LinearMap.det ((u : V →L[ℝ] V) : V →ₗ[ℝ] V) *
        LinearMap.det (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) : V →ₗ[ℝ] V)| = 1
    rw [← LinearMap.det.map_mul, ← ContinuousLinearMap.toLinearMap_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, ContinuousLinearMap.toLinearMap_one, LinearMap.det.map_one,
      abs_one]
  nlinarith [abs_nonneg (u : V →L[ℝ] V).det,
    abs_nonneg ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V).det]

/-- All generators in `exponentSet P` of a positive homogeneous function on a finite-dimensional
space have the same trace. -/
theorem IsPositiveHomogeneous.trace_eq_of_mem_exponentSet {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E₁ E₂ : V →L[ℝ] V} (hE₁ : E₁ ∈ exponentSet P)
    (hE₂ : E₂ ∈ exponentSet P) :
    LinearMap.trace ℝ V (E₁ : V →ₗ[ℝ] V) = LinearMap.trace ℝ V (E₂ : V →ₗ[ℝ] V) := by
  let O : V →L[ℝ] V := E₁.rpowEnd 2 * E₂.rpowEnd 2⁻¹
  have hO : O ∈ symSet P := fun ξ ↦ by
    dsimp [O]
    rw [mul_apply_eq_comp, hE₁ (by positivity), hE₂ (by positivity), smul_eq_mul, smul_eq_mul]
    ring
  have hdet1 : |O.det| = 1 := hP.abs_det_eq_one_of_mem_symSet hO
  have hOdet : O.det = (2 : ℝ) ^ (LinearMap.trace ℝ V (E₁ : V →ₗ[ℝ] V) -
      LinearMap.trace ℝ V (E₂ : V →ₗ[ℝ] V)) := by
    dsimp [O]
    change LinearMap.det ((E₁.rpowEnd 2 * E₂.rpowEnd 2⁻¹ : V →L[ℝ] V) : V →ₗ[ℝ] V) = _
    rw [ContinuousLinearMap.toLinearMap_mul, LinearMap.det.map_mul]
    change (E₁.rpowEnd 2).det * (E₂.rpowEnd 2⁻¹).det = _
    rw [det_rpowEnd E₁ (by positivity), det_rpowEnd E₂ (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity), sub_eq_add_neg]
  rw [hOdet, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)] at hdet1
  have hinj : (2 : ℝ) ^ (LinearMap.trace ℝ V (E₁ : V →ₗ[ℝ] V) -
      LinearMap.trace ℝ V (E₂ : V →ₗ[ℝ] V)) = (2 : ℝ) ^ (0 : ℝ) := by
    simpa using hdet1
  have hsub := (Real.rpow_right_inj (by positivity) (by norm_num)).mp hinj
  exact sub_eq_zero.mp hsub

/-- On a nontrivial finite-dimensional space, every generator in `exponentSet P` of a positive
homogeneous function has strictly positive trace. -/
theorem IsPositiveHomogeneous.trace_pos_of_mem_exponentSet [Nontrivial V] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    0 < LinearMap.trace ℝ V (E : V →ₗ[ℝ] V) :=
  (hP.isContractingGroup hE).trace_pos

end SymmetryAndOrder

section HomogeneousOrder

/-- The homogeneous order `μ_P` of a positive homogeneous function `P` on a real normed space,
defined as the trace `tr E` for `E ∈ exponentSet P` (invariant across `exponentSet P` in finite
dimensions), and guarded to `0` when `P` is not positive homogeneous. -/
noncomputable def homogeneousOrder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V → ℝ) : ℝ :=
  @dite ℝ (IsPositiveHomogeneous P) (Classical.propDecidable _)
    (fun h ↦ LinearMap.trace ℝ V (h.nonempty_exponentSet.some : V →ₗ[ℝ] V))
    (fun _ ↦ 0)

/-- Definitional formula for `homogeneousOrder`. -/
theorem homogeneousOrder_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V → ℝ) :
    homogeneousOrder P =
      @dite ℝ (IsPositiveHomogeneous P) (Classical.propDecidable _)
        (fun h ↦ LinearMap.trace ℝ V (h.nonempty_exponentSet.some : V →ₗ[ℝ] V))
        (fun _ ↦ 0) :=
  rfl

/-- When `P` is not positive homogeneous, `homogeneousOrder P` defaults to `0`. -/
theorem homogeneousOrder_eq_of_not_isPositiveHomogeneous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : V → ℝ}
    (hP : ¬ IsPositiveHomogeneous P) : homogeneousOrder P = 0 := by
  rw [homogeneousOrder_def]
  split_ifs
  rfl

/-- For a positive homogeneous function `P` in finite dimensions, `homogeneousOrder P` equals
`tr E` for every `E ∈ exponentSet P`. -/
theorem IsPositiveHomogeneous.homogeneousOrder_eq_trace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    homogeneousOrder P = LinearMap.trace ℝ V (E : V →ₗ[ℝ] V) := by
  rw [homogeneousOrder_def]
  split_ifs
  exact hP.trace_eq_of_mem_exponentSet hP.nonempty_exponentSet.some_mem hE

/-- On a nontrivial finite-dimensional space, the homogeneous order of a positive homogeneous
function is strictly positive. -/
theorem IsPositiveHomogeneous.homogeneousOrder_pos {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) : 0 < homogeneousOrder P := by
  obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
  rw [hP.homogeneousOrder_eq_trace hE]
  exact hP.trace_pos_of_mem_exponentSet hE

end HomogeneousOrder

/-! ### 6. Volume of Sublevel Sets and Homogeneous Scaling -/

section VolumeScaling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)]

/-- For `τ > 0`, the sublevel set `sublevelSet P τ` of a positive homogeneous function has strictly
positive Haar measure. -/
theorem IsPositiveHomogeneous.volume_sublevelSet_pos {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {τ : ℝ} (hτ : 0 < τ) : 0 < volume (sublevelSet P τ) :=
  (hP.isOpen_sublevelSet τ).measure_pos volume ⟨0, by simpa [hP.map_zero] using hτ⟩

variable [FiniteDimensional ℝ V]

/-- Every sublevel set of a positive homogeneous function in finite dimensions has finite Haar
measure. -/
theorem IsPositiveHomogeneous.volume_sublevelSet_lt_top {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) (τ : ℝ) : volume (sublevelSet P τ) < ⊤ := by
  obtain ⟨R, hR⟩ := (hP.isBounded_sublevelSet τ).subset_closedBall 0
  exact (measure_mono hR).trans_lt (isCompact_closedBall (0 : V) R).measure_lt_top

/-- For `τ > 0`, the real-valued Haar volume of `sublevelSet P τ` is strictly positive. -/
theorem IsPositiveHomogeneous.volume_real_sublevelSet_pos {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {τ : ℝ} (hτ : 0 < τ) :
    0 < volume.real (sublevelSet P τ) :=
  ENNReal.toReal_pos (hP.volume_sublevelSet_pos hτ).ne'
    (hP.volume_sublevelSet_lt_top τ).ne

variable [BorelSpace V]

/-- Exact `ℝ≥0∞`-valued volume scaling of sublevel sets for `τ > 0`. -/
theorem IsPositiveHomogeneous.volume_sublevelSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {τ : ℝ} (hτ : 0 < τ) :
    volume (sublevelSet P τ) =
      ENNReal.ofReal (τ ^ homogeneousOrder P) * volume (sublevelSet P 1) := by
  obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
  have him : sublevelSet P τ = E.rpowEnd τ '' sublevelSet P 1 := by
    rw [rpowEnd_image_sublevelSet hE hτ 1, mul_one]
  rw [him, Measure.addHaar_image_continuousLinearMap volume (E.rpowEnd τ) (sublevelSet P 1)]
  rw [show LinearMap.det (E.rpowEnd τ : V →ₗ[ℝ] V) = (E.rpowEnd τ).det from rfl,
    det_rpowEnd E hτ, hP.homogeneousOrder_eq_trace hE,
    abs_of_pos (Real.rpow_pos_of_pos hτ _)]

/-- Exact real-valued volume scaling of sublevel sets for `τ > 0`:
`volume.real (sublevelSet P τ) = τ ^ homogeneousOrder P * volume.real (sublevelSet P 1)`. -/
theorem IsPositiveHomogeneous.volume_real_sublevelSet {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {τ : ℝ} (hτ : 0 < τ) :
    volume.real (sublevelSet P τ) = τ ^ homogeneousOrder P * volume.real (sublevelSet P 1) := by
  simp only [Measure.real, hP.volume_sublevelSet hτ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hτ _).le]

end VolumeScaling

/-! ### 7. Exponent Sets of Signed Functions and Their Absolute Values -/

section AbsExponentSet

/-- If `Q : V → ℝ` is continuous and `x ↦ |Q x|` is positive homogeneous, then `Q` and `|Q|`
have the exact same exponent set in every complete real normed space. -/
theorem exponentSet_abs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Q : V → ℝ} (hQ : Continuous Q) (habs : IsPositiveHomogeneous (fun x ↦ |Q x|)) :
    exponentSet Q = exponentSet (fun x ↦ |Q x|) := by
  ext E
  simp only [mem_exponentSet_iff, isHomogeneousWith_iff, smul_eq_mul]
  constructor
  · intro hE t ht x
    rw [hE ht x, abs_mul, abs_of_pos ht]
  · intro hE t ht x
    rcases eq_or_ne x 0 with rfl | hx
    · have hQ0 : Q 0 = 0 := abs_eq_zero.mp habs.map_zero
      rw [map_zero, hQ0, mul_zero]
    · have hQx : Q x ≠ 0 := fun h0 ↦ hx (habs.posDef.eq_zero_of_apply_eq_zero (by simp [h0]))
      let g : ℝ → ℝ := fun s ↦ Q (E.rpowEnd s x) / (s * Q x)
      have hg_cont : ContinuousOn g (Ioi 0) :=
        (hQ.continuousOn.comp (E.continuousOn_rpowEnd.clm_apply continuousOn_const)
          (fun _ _ ↦ mem_univ _)).div
          ((continuous_id.mul continuous_const).continuousOn)
          (fun s hs ↦ mul_ne_zero (ne_of_gt hs) hQx)
      have hg1 : g 1 = 1 := by
        dsimp [g]
        rw [rpowEnd_one_apply, one_mul, div_self hQx]
      have hg_abs (s : ℝ) (hs : 0 < s) : |g s| = 1 := by
        dsimp [g]
        rw [abs_div, hE hs x, abs_mul, abs_of_pos hs,
          div_self (mul_ne_zero hs.ne' (abs_ne_zero.mpr hQx))]
      have hgt : g t = 1 := by
        rcases eq_or_ne (g t) 1 with h1 | hne
        · exact h1
        · have hneg1 : g t = -1 := by
            rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp (hg_abs t ht) with h1 | hm1
            · exact absurd h1 hne
            · exact hm1
          rcases lt_trichotomy t 1 with hlt | rfl | hgt
          · have hsub : Icc t 1 ⊆ Ioi 0 := fun _ hs ↦ lt_of_lt_of_le ht hs.1
            have h0 : (0 : ℝ) ∈ Icc (g t) (g 1) := by rw [hneg1, hg1]; norm_num
            obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hlt.le (hg_cont.mono hsub) h0
            have habs_s := hg_abs s (hsub hs)
            rw [hgs, abs_zero] at habs_s
            norm_num at habs_s
          · exact absurd hg1 hne
          · have hsub : Icc 1 t ⊆ Ioi 0 := fun _ hs ↦ lt_of_lt_of_le one_pos hs.1
            have h0 : (0 : ℝ) ∈ Icc (g t) (g 1) := by rw [hneg1, hg1]; norm_num
            obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hgt.le (hg_cont.mono hsub) h0
            have habs_s := hg_abs s (hsub hs)
            rw [hgs, abs_zero] at habs_s
            norm_num at habs_s
      have hden : t * Q x ≠ 0 := mul_ne_zero ht.ne' hQx
      exact (div_eq_one_iff_eq hden).mp hgt

end AbsExponentSet

/-! ### 8. Canonical Benchmarks and Negative Witness -/

section Benchmarks

section NormPower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `ν⁻¹ • 1` lies in the exponent set of `x ↦ ‖x‖ ^ ν` for every `ν > 0`. -/
theorem smul_one_mem_exponentSet_norm_rpow {ν : ℝ} (hν : 0 < ν) :
    (ν⁻¹ • (1 : V →L[ℝ] V)) ∈ exponentSet (fun x : V ↦ ‖x‖ ^ ν) := by
  intro t ht x
  simp only [rpowEnd_smul_one ν⁻¹ ht, smul_apply, one_apply_eq_self, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le, smul_eq_mul,
    Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (norm_nonneg x),
    ← Real.rpow_mul ht.le, inv_mul_cancel₀ hν.ne', Real.rpow_one]

/-- In finite dimensions, `x ↦ ‖x‖ ^ ν` (`ν > 0`) is positive homogeneous. -/
theorem norm_rpow_isPositiveHomogeneous [FiniteDimensional ℝ V] {ν : ℝ} (hν : 0 < ν) :
    IsPositiveHomogeneous (fun x : V ↦ ‖x‖ ^ ν) where
  continuous := continuous_norm.rpow_const fun _ ↦ Or.inr hν.le
  posDef :=
    ⟨fun x ↦ Real.rpow_nonneg (norm_nonneg x) ν, fun x hx ↦ by
      rw [Real.rpow_eq_zero (norm_nonneg x) hν.ne'] at hx
      exact norm_eq_zero.mp hx⟩
  nonempty_exponentSet := ⟨ν⁻¹ • 1, smul_one_mem_exponentSet_norm_rpow hν⟩
  isCompact_unitalLevelSet := by
    have heq : unitalLevelSet (fun x : V ↦ ‖x‖ ^ ν) = sphere (0 : V) 1 := by
      ext x
      simp only [mem_unitalLevelSet_iff, mem_sphere_zero_iff_norm]
      constructor
      · intro hx
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Real.rpow_lt_one (norm_nonneg x) hlt hν
          linarith
        · have := Real.one_lt_rpow hgt hν
          linarith
      · intro hx
        simp [hx]
    rw [heq]
    exact isCompact_sphere 0 1

/-- Homogeneous order of `x ↦ ‖x‖ ^ ν` (`ν > 0`) is `dim V / ν`. -/
theorem homogeneousOrder_norm_rpow [FiniteDimensional ℝ V] {ν : ℝ} (hν : 0 < ν) :
    homogeneousOrder (fun x : V ↦ ‖x‖ ^ ν) = (Module.finrank ℝ V : ℝ) / ν := by
  have hP := norm_rpow_isPositiveHomogeneous (V := V) hν
  rw [hP.homogeneousOrder_eq_trace (smul_one_mem_exponentSet_norm_rpow hν)]
  change LinearMap.trace ℝ V (ν⁻¹ • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, inv_mul_eq_div]

end NormPower

section InnerNormPower

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem eq_zero_of_isSelfAdjoint_of_inner_eq_zero {T : V →L[ℝ] V}
    (hadj : T.adjoint = T) (hquad : ∀ x : V, ⟪T x, x⟫_ℝ = 0) : T = 0 := by
  have hbilin (x y : V) : ⟪T x, y⟫_ℝ = 0 := by
    have hadd := hquad (x + y)
    have hsub := hquad (x - y)
    have hsym : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, real_inner_comm]
    have h4 : 4 * ⟪T x, y⟫_ℝ = 0 := by
      have hexp : ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ =
          2 * ⟪T x, y⟫_ℝ + 2 * ⟪T y, x⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        ring
      rw [hadd, hsub, sub_self, hsym] at hexp
      linarith
    linarith
  ext x
  have hnorm : ‖T x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hbilin x (T x)]
  have hx0 : ‖T x‖ = 0 := sq_eq_zero_iff.mp hnorm
  exact norm_eq_zero.mp hx0

/-- On a real Hilbert space, `E ∈ exponentSet (fun x ↦ ‖x‖ ^ ν)` (`ν > 0`) if and only if
`E + E† = (2 / ν) • 1` (equivalently `E - ν⁻¹ • 1` is skew-adjoint). -/
theorem exponentSet_norm_rpow {ν : ℝ} (hν : 0 < ν) (E : V →L[ℝ] V) :
    E ∈ exponentSet (fun x : V ↦ ‖x‖ ^ ν) ↔ E + E.adjoint = (2 / ν) • 1 := by
  constructor
  · intro hE
    have hsq (t : ℝ) (ht : 0 < t) (x : V) :
        ⟪E.rpowEnd t x, E.rpowEnd t x⟫_ℝ = t ^ (2 / ν) * ⟪x, x⟫_ℝ := by
      have h1 : ‖E.rpowEnd t x‖ ^ ν = t * ‖x‖ ^ ν := by simpa using hE ht x
      have h2 := congrArg (fun a : ℝ ↦ a ^ (2 / ν)) h1
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hν.ne',
        Real.mul_rpow ht.le (Real.rpow_nonneg (norm_nonneg x) ν),
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hν.ne'] at h2
      simpa only [real_inner_self_eq_norm_sq, Real.rpow_two] using h2
    have hquad (x : V) : ⟪(E + E.adjoint - (2 / ν) • 1) x, x⟫_ℝ = 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪E.rpowEnd t x, E.rpowEnd t x⟫_ℝ)
          (⟪x, E x⟫_ℝ + ⟪E x, x⟫_ℝ) 1 := by
        have hd := (E.hasDerivAt_rpowEnd_apply one_pos x).inner ℝ
          (E.hasDerivAt_rpowEnd_apply one_pos x)
        simpa [rpowEnd_one_apply] using hd
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (2 / ν) * ⟪x, x⟫_ℝ) ((2 / ν) * ⟪x, x⟫_ℝ) 1 := by
        have hp := (Real.hasDerivAt_rpow_const (p := 2 / ν) (Or.inl one_ne_zero)).mul_const
          ⟪x, x⟫_ℝ
        simpa using hp
      have hev : (fun t : ℝ ↦ t ^ (2 / ν) * ⟪x, x⟫_ℝ) =ᶠ[𝓝 1]
          fun t : ℝ ↦ ⟪E.rpowEnd t x, E.rpowEnd t x⟫_ℝ := by
        filter_upwards [isOpen_Ioi.mem_nhds one_pos] with t ht
        exact (hsq t ht x).symm
      have heq := (hd1.congr_of_eventuallyEq hev).unique hd2
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_left,
        inner_add_left, real_inner_smul_left, real_inner_comm x (E x)] at heq ⊢
      rw [ContinuousLinearMap.adjoint_inner_left]
      linarith
    have hadj : (E + E.adjoint - (2 / ν) • (1 : V →L[ℝ] V)).adjoint =
        E + E.adjoint - (2 / ν) • (1 : V →L[ℝ] V) := by
      simp only [map_sub, map_add, ContinuousLinearMap.adjoint_adjoint, map_smul,
        ContinuousLinearMap.adjoint_one]
      abel
    exact sub_eq_zero.mp (eq_zero_of_isSelfAdjoint_of_inner_eq_zero hadj hquad)
  · intro hsum t ht x
    have hadj_eq : E.adjoint = (2 / ν) • 1 - E := eq_sub_of_add_eq' hsum
    have hcomm : Commute E.adjoint E := by
      rw [hadj_eq]
      exact ((Commute.one_left E).smul_left (2 / ν)).sub_left (Commute.refl E)
    have hprod : (E.rpowEnd t).adjoint * E.rpowEnd t = (t ^ (2 / ν)) • (1 : V →L[ℝ] V) := by
      rw [rpowEnd_adjoint, rpowEnd_add_of_commute hcomm t, add_comm, hsum, rpowEnd_smul_one _ ht]
    have hsq : ‖E.rpowEnd t x‖ ^ 2 = t ^ (2 / ν) * ‖x‖ ^ 2 := by
      calc ‖E.rpowEnd t x‖ ^ 2
          = ⟪E.rpowEnd t x, E.rpowEnd t x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪((E.rpowEnd t).adjoint * E.rpowEnd t) x, x⟫_ℝ := by
            rw [mul_def, comp_apply, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪((t ^ (2 / ν)) • (1 : V →L[ℝ] V)) x, x⟫_ℝ := by rw [hprod]
        _ = t ^ (2 / ν) * ‖x‖ ^ 2 := by
            simp [real_inner_smul_left]
    have hr := congrArg (fun a : ℝ ↦ a ^ (ν / 2)) hsq
    rw [← Real.rpow_natCast ‖E.rpowEnd t x‖ 2, ← Real.rpow_natCast ‖x‖ 2] at hr
    push_cast at hr
    rw [← Real.rpow_mul (norm_nonneg _),
      Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (Real.rpow_nonneg (norm_nonneg x) 2),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul (norm_nonneg _)] at hr
    simpa [show (2 : ℝ) * (ν / 2) = ν by ring,
      show (2 / ν) * (ν / 2) = 1 by field_simp] using hr

end InnerNormPower

section RealOneD

/-- On `ℝ`, `x ↦ |x| ^ ν` (`ν > 0`) is positive homogeneous. -/
theorem rpow_abs_real_isPositiveHomogeneous {ν : ℝ} (hν : 0 < ν) :
    IsPositiveHomogeneous (fun x : ℝ ↦ |x| ^ ν) := by
  simpa only [Real.norm_eq_abs] using norm_rpow_isPositiveHomogeneous (V := ℝ) hν

/-- On `ℝ`, `x ↦ |x| ^ ν` (`ν > 0`) has homogeneous order `ν⁻¹`. -/
theorem homogeneousOrder_rpow_abs_real {ν : ℝ} (hν : 0 < ν) :
    homogeneousOrder (fun x : ℝ ↦ |x| ^ ν) = ν⁻¹ := by
  have h := homogeneousOrder_norm_rpow (V := ℝ) hν
  simpa only [Real.norm_eq_abs, Module.finrank_self, Nat.cast_one, one_div] using h

/-- On `ℝ`, every positive even power `x ↦ x ^ m` (`0 < m`, `Even m`) is positive homogeneous. -/
theorem even_pow_real_isPositiveHomogeneous {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m) :
    IsPositiveHomogeneous (fun x : ℝ ↦ x ^ m) := by
  have heq : (fun x : ℝ ↦ x ^ m) = fun x : ℝ ↦ |x| ^ (m : ℝ) := by
    ext x
    rw [Real.rpow_natCast, ← hm_even.pow_abs]
  rw [heq]
  exact rpow_abs_real_isPositiveHomogeneous (Nat.cast_pos.mpr hm_pos)

/-- On `ℝ`, `x ↦ x ^ m` (`0 < m`, `Even m`) has homogeneous order `(m : ℝ)⁻¹`. -/
theorem homogeneousOrder_even_pow_real {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m) :
    homogeneousOrder (fun x : ℝ ↦ x ^ m) = (m : ℝ)⁻¹ := by
  have heq : (fun x : ℝ ↦ x ^ m) = fun x : ℝ ↦ |x| ^ (m : ℝ) := by
    ext x
    rw [Real.rpow_natCast, ← hm_even.pow_abs]
  rw [heq]
  exact homogeneousOrder_rpow_abs_real (Nat.cast_pos.mpr hm_pos)

end RealOneD

section SemiElliptic

/-- Action of the one-parameter group generated by a diagonal operator on
`EuclideanSpace ℝ (Fin d)`. -/
theorem rpowEnd_toEuclideanCLM_diagonal {d : ℕ} (w : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)).rpowEnd r x) j = r ^ w j * x j := by
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)
  have hpow (n : ℕ) :
      D ^ n = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ (w i) ^ n) := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)) ^ n = _
    rw [← map_pow, Matrix.diagonal_pow]
    rfl
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) x)
  have hL_pow (n : ℕ) : L ((Real.log r • D) ^ n) = (Real.log r * w j) ^ n * x j := by
    rw [smul_pow, L.map_smul, hpow n]
    change Real.log r ^ n *
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ w i ^ n) x).ofLp) j) = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, mul_pow, mul_assoc]
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (Real.log r • D) ^ n)
      (NormedSpace.exp (Real.log r • D)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.log r • D)
  have hmap := hsum.mapL L
  simp only [L.map_smul, smul_eq_mul, hL_pow] at hmap
  have hscalar : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ * ((Real.log r * w j) ^ n * x j))
      (Real.exp (Real.log r * w j) * x j) := by
    have hs :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.log r * w j)).mul_right (x j)
    simpa [Real.exp_eq_exp_ℝ, mul_assoc] using hs
  have heq := hmap.unique hscalar
  rw [rpowEnd_def, Real.rpow_def_of_pos hr]
  exact heq

/-- Trace of a diagonal operator on `EuclideanSpace ℝ (Fin d)`. -/
theorem trace_toEuclideanCLM_diagonal {d : ℕ} (w : Fin d → ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = ∑ j : Fin d, w j := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change LinearMap.toMatrix b b
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) j j = w j
  rw [LinearMap.toMatrix_apply]
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)
    (EuclideanSpace.basisFun (Fin d) ℝ j)).ofLp) j = w j
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_diagonal,
    Pi.single_eq_same, mul_one]

/-- A diagonal operator with strictly positive diagonal entries generates a contracting
one-parameter group on `EuclideanSpace ℝ (Fin d)`. -/
theorem isContractingGroup_toEuclideanCLM_diagonal {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j : Fin d, 0 < w j) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)).IsContractingGroup := by
  rw [isContractingGroup_iff_tendsto_apply]
  intro ξ
  have hcoord (j : Fin d) :
      Tendsto (fun r : ℝ ↦
          (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)).rpowEnd r ξ j) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun r : ℝ ↦ r ^ w j) (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ w j = 0 := Real.zero_rpow (hw j).ne'
      simpa [h0] using
        (Real.continuousAt_rpow_const 0 (w j) (Or.inr (hw j).le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hsq : Tendsto (fun r : ℝ ↦ (r ^ w j * ξ j) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hrpow.mul_const (ξ j)).pow 2)
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [rpowEnd_toEuclideanCLM_diagonal w hr ξ j]
  have hsum : Tendsto (fun r : ℝ ↦ ∑ j : Fin d,
      ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)).rpowEnd r ξ) j‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.norm_eq_abs, sq_abs, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ ↦ hcoord j
  have hsqrt : Tendsto (fun r : ℝ ↦ √(∑ j : Fin d,
      ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w)).rpowEnd r ξ) j‖ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hsum.sqrt
  refine hsqrt.congr fun r ↦ ?_
  exact (EuclideanSpace.norm_eq _).symm

/-- The diagonal generator `diag w` lies in the exponent set of every weighted homogeneous
polynomial `∑_{α ∈ s} a α * ∏ j, ξ j ^ α j` with `∑ j, α j * w j = 1`. -/
theorem weightedHomogeneous_mem_exponentSet {d : ℕ} (w : Fin d → ℝ)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, ∑ j : Fin d, (α j : ℝ) * w j = 1)
    (a : (Fin d → ℕ) → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal w) ∈
      exponentSet (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j)) := by
  intro t ht ξ
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hprod : (∏ j : Fin d, (((Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal w)).rpowEnd t ξ) j) ^ (α j)) =
      t * ∏ j : Fin d, (ξ j) ^ (α j) := by
    have hterm (j : Fin d) :
        (((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal w)).rpowEnd t ξ) j) ^ (α j) =
          t ^ ((α j : ℝ) * w j) * (ξ j) ^ (α j) := by
      rw [rpowEnd_toEuclideanCLM_diagonal _ ht ξ j, mul_pow]
      congr 1
      rw [← Real.rpow_natCast (t ^ w j) (α j), ← Real.rpow_mul ht.le, mul_comm]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht, hs α hα, Real.rpow_one]
  rw [hprod]
  ring

/-- The diagonal generator `diag (m₁⁻¹, ..., m_d⁻¹)` lies in the exponent set of every
weighted homogeneous polynomial `∑_{α ∈ s} a α * ∏ j, ξ j ^ α j` with `|α : m| = 1`. -/
theorem semiElliptic_mem_exponentSet {d : ℕ} (m : Fin d → ℕ)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, ∑ j : Fin d, (α j : ℝ) / (m j : ℝ) = 1)
    (a : (Fin d → ℕ) → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (m j : ℝ)⁻¹) ∈
      exponentSet (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j)) :=
  weightedHomogeneous_mem_exponentSet (fun j ↦ (m j : ℝ)⁻¹) s
    (fun α hα ↦ by simpa [div_eq_mul_inv] using hs α hα) a

/-- Every positive definite semi-elliptic polynomial `∑_{|α : m| = 1} a_α ξ^α` on
`EuclideanSpace ℝ (Fin d)` (`m_j > 0`) is positive homogeneous. -/
theorem semiElliptic_isPositiveHomogeneous {d : ℕ} (m : Fin d → ℕ) (hm : ∀ j, 0 < m j)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, ∑ j : Fin d, (α j : ℝ) / (m j : ℝ) = 1)
    (a : (Fin d → ℕ) → ℝ)
    (hpd : IsPositiveDefinite
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j))) :
    IsPositiveHomogeneous
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j)) := by
  have hcont : Continuous
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j)) := by
    refine continuous_finsetSum s fun α _ ↦ continuous_const.mul ?_
    refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).continuous.pow _
  let E := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j : Fin d ↦ (m j : ℝ)⁻¹)
  have hE : E ∈ exponentSet
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j)) :=
    semiElliptic_mem_exponentSet m s hs a
  have hEc : E.IsContractingGroup :=
    isContractingGroup_toEuclideanCLM_diagonal fun j ↦ inv_pos.mpr (Nat.cast_pos.mpr (hm j))
  have hcomp : IsCompact (unitalLevelSet
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j))) := by
    refine ((isPositiveHomogeneous_tfae hcont hpd ⟨E, hE⟩).out 4 1).mp ?_
    exact ⟨E, hE, hEc⟩
  exact ⟨hcont, hpd, ⟨E, hE⟩, hcomp⟩

/-- Homogeneous order of a positive definite semi-elliptic polynomial with weights `m` is
`∑ j, (m j)⁻¹`. -/
theorem semiElliptic_homogeneousOrder {d : ℕ} (m : Fin d → ℕ) (hm : ∀ j, 0 < m j)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, ∑ j : Fin d, (α j : ℝ) / (m j : ℝ) = 1)
    (a : (Fin d → ℕ) → ℝ)
    (hpd : IsPositiveDefinite
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j))) :
    homogeneousOrder
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ α ∈ s, a α * ∏ j, (ξ j) ^ (α j)) =
      ∑ j : Fin d, (m j : ℝ)⁻¹ := by
  have hP := semiElliptic_isPositiveHomogeneous m hm s hs a hpd
  rw [hP.homogeneousOrder_eq_trace (semiElliptic_mem_exponentSet m s hs a),
    trace_toEuclideanCLM_diagonal]

end SemiElliptic

section NegativeWitness

/-- Negative witness: `(x, y) ↦ x ^ 2` on `ℝ × ℝ` is continuous and homogeneous with contracting
generator `2⁻¹ • 1`, yet fails to be positive homogeneous because it vanishes at `(0, 1) ≠ 0`. -/
theorem not_isPositiveHomogeneous_fst_sq :
    ¬ IsPositiveHomogeneous (fun p : ℝ × ℝ ↦ p.1 ^ 2) := by
  intro hP
  have h01 : ((0 : ℝ), (1 : ℝ)) = (0 : ℝ × ℝ) :=
    hP.posDef.eq_zero_of_apply_eq_zero (by norm_num)
  have : (1 : ℝ) = 0 := congrArg Prod.snd h01
  norm_num at this

end NegativeWitness

end Benchmarks

end ContinuousLinearMap
