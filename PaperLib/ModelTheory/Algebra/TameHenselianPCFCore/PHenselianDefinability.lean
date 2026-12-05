module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.CanonicalPHenselian
public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.RingTheory.HahnSeries.Henselian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs

import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.RingTheory.HahnSeries.ValuationSubring
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FinCases

/-!
# Rigid Subgroups, Kummer Norm Forms, and Uniform $\emptyset$-Definability of Canonical
`p`-Henselian Valuations

This module develops the Galois-theoretic rigid-subgroup and Kummer norm-form machinery underlying
uniform parameter-free $\mathcal{L}_{\mathrm{ring}}$-definability of canonical `p`-Henselian
valuations (following Ware, Arason--Elman--Jacob, Koenigsmann, and Jahnke--Koenigsmann) under
standard Lean axioms.

## Main declarations

- **Rigid subgroups and induced valuation subrings (`ValuationSubring`)**:
  `IsRigidSubgroup`, `rigidO₁`, `rigidO₂`, `pPowerSubgroup`, `ofRigidSubgroup`,
  `ofRigidSubgroupOfSqMem`, `ofValuationUnitsSubset`, `one_add_maximalIdeal_subset_ofRigidSubgroup`,
  `units_subset_ofRigidSubgroup`.
- **Uniform parameter-free $\mathcal{L}_{\mathrm{ring}}$-formulas (`ValuationSubring`)**:
  `pPowerRigidFormula`, `realize_pPowerRigidFormula`, `kummerNormMatrix`, `kummerNormPoly`,
  `kummerNormFormula`, `realize_kummerNormFormula`, `kummerNormMatrix_det_eq_algebraNorm`,
  `realize_kummerNormFormula_iff_exists_norm`.
- **Uniform $\emptyset$-definability in the `p`-closed-residue ($H_2$) case (`ValuationSubring`)**:
  `exists_isCanonicalPHenselian_zeroDefined_of_pClosedResidue`.
- **Concrete positive and negative witnesses (`ValuationSubring`)**:
  `pPowerRigidFormula_defines_hahnSeries_algClosure_rat`,
  `pPowerRigidFormula_defines_top_algClosure_rat`,
  `isRigidSubgroup_zmodFive_squares_and_not_closed_neg`.
-/

public section

universe u

open Polynomial IsLocalRing FirstOrder FirstOrder.Language
open scoped IntermediateField

open ValuationSubring

namespace PaperLib.ValuationSubring

section RigidSubgroups

/-- A subgroup `T ≤ Kˣ` is rigid if `-1 ∈ T` and for every `x ∈ Kˣ \ T` with `1 + x ≠ 0`,
either `1 + x ∈ T` or `(1 + x) * x⁻¹ ∈ T`. -/
def IsRigidSubgroup {K : Type u} [Field K] (T : Subgroup Kˣ) : Prop :=
  (-1 : Kˣ) ∈ T ∧ ∀ x : Kˣ, x ∉ T → 1 + (x : K) ≠ 0 →
    ∃ u : Kˣ, (u : K) = 1 + (x : K) ∧ (u ∈ T ∨ u * x⁻¹ ∈ T)

/-- Definitional equality for `ValuationSubring.IsRigidSubgroup`. -/
theorem isRigidSubgroup_def {K : Type u} [Field K] (T : Subgroup Kˣ) :
    IsRigidSubgroup T =
      ((-1 : Kˣ) ∈ T ∧ ∀ x : Kˣ, x ∉ T → 1 + (x : K) ≠ 0 →
        ∃ u : Kˣ, (u : K) = 1 + (x : K) ∧ (u ∈ T ∨ u * x⁻¹ ∈ T)) := by
  rfl

/-- Characterization of `ValuationSubring.IsRigidSubgroup`. -/
theorem isRigidSubgroup_iff {K : Type u} [Field K] {T : Subgroup Kˣ} :
    IsRigidSubgroup T ↔
      (-1 : Kˣ) ∈ T ∧ ∀ x : Kˣ, x ∉ T → 1 + (x : K) ≠ 0 →
        ∃ u : Kˣ, (u : K) = 1 + (x : K) ∧ (u ∈ T ∨ u * x⁻¹ ∈ T) :=
  Iff.rfl

/-- The non-`T` part $O_1(T) = \{x \in K \setminus T \mid 1 + x \in T\}$ associated with a
subgroup `T ≤ Kˣ`. -/
def rigidO₁ {K : Type u} [Field K] (T : Subgroup Kˣ) : Set K :=
  {x : K | (∀ u : Kˣ, (u : K) = x → u ∉ T) ∧ ∃ u : Kˣ, (u : K) = 1 + x ∧ u ∈ T}

/-- Definitional equality for `ValuationSubring.rigidO₁`. -/
theorem rigidO₁_def {K : Type u} [Field K] (T : Subgroup Kˣ) :
    rigidO₁ T =
      {x : K | (∀ u : Kˣ, (u : K) = x → u ∉ T) ∧ ∃ u : Kˣ, (u : K) = 1 + x ∧ u ∈ T} := by
  rfl

/-- Membership characterization for `ValuationSubring.rigidO₁`. -/
theorem mem_rigidO₁_iff {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K} :
    x ∈ rigidO₁ T ↔ (∀ u : Kˣ, (u : K) = x → u ∉ T) ∧ ∃ u : Kˣ, (u : K) = 1 + x ∧ u ∈ T :=
  Iff.rfl

/-- The `T`-part $O_2(T) = \{x \in T \mid x \cdot O_1(T) \subseteq O_1(T)\}$ associated with a
subgroup `T ≤ Kˣ`. -/
def rigidO₂ {K : Type u} [Field K] (T : Subgroup Kˣ) : Set K :=
  {x : K | (∃ u : Kˣ, (u : K) = x ∧ u ∈ T) ∧ ∀ y ∈ rigidO₁ T, x * y ∈ rigidO₁ T}

/-- Definitional equality for `ValuationSubring.rigidO₂`. -/
theorem rigidO₂_def {K : Type u} [Field K] (T : Subgroup Kˣ) :
    rigidO₂ T =
      {x : K | (∃ u : Kˣ, (u : K) = x ∧ u ∈ T) ∧ ∀ y ∈ rigidO₁ T, x * y ∈ rigidO₁ T} := by
  rfl

/-- Membership characterization for `ValuationSubring.rigidO₂`. -/
theorem mem_rigidO₂_iff {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K} :
    x ∈ rigidO₂ T ↔ (∃ u : Kˣ, (u : K) = x ∧ u ∈ T) ∧ ∀ y ∈ rigidO₁ T, x * y ∈ rigidO₁ T :=
  Iff.rfl

/-- The subgroup `(Kˣ)^p` of nonzero `p`-th powers in a field `K`. -/
def pPowerSubgroup (K : Type u) [Field K] (p : ℕ) : Subgroup Kˣ :=
  (powMonoidHom p : Kˣ →* Kˣ).range

/-- Definitional equality for `ValuationSubring.pPowerSubgroup`. -/
theorem pPowerSubgroup_def (K : Type u) [Field K] (p : ℕ) :
    pPowerSubgroup K p = (powMonoidHom p : Kˣ →* Kˣ).range := by
  rfl

/-- Membership characterization for `ValuationSubring.pPowerSubgroup`. -/
theorem mem_pPowerSubgroup_iff {K : Type u} [Field K] {p : ℕ} {u : Kˣ} :
    u ∈ pPowerSubgroup K p ↔ ∃ z : Kˣ, z ^ p = u :=
  Iff.rfl

private abbrev inSubgroup {K : Type u} [Field K] (T : Subgroup Kˣ) (x : K) : Prop :=
  ∃ u : Kˣ, (u : K) = x ∧ u ∈ T

private theorem not_inSubgroup_iff {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K} :
    ¬ inSubgroup T x ↔ ∀ u : Kˣ, (u : K) = x → u ∉ T := by simp [inSubgroup]

private theorem inSubgroup_ne_zero {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K}
    (h : inSubgroup T x) : x ≠ 0 := by obtain ⟨u, rfl, _⟩ := h; exact u.ne_zero

private theorem inSubgroup_one {K : Type u} [Field K] (T : Subgroup Kˣ) : inSubgroup T 1 :=
  ⟨1, rfl, T.one_mem⟩

private theorem inSubgroup_mul {K : Type u} [Field K] {T : Subgroup Kˣ} {x y : K}
    (hx : inSubgroup T x) (hy : inSubgroup T y) : inSubgroup T (x * y) := by
  obtain ⟨u, rfl, hu⟩ := hx; obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u * v, Units.val_mul u v, T.mul_mem hu hv⟩

private theorem inSubgroup_inv {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K}
    (hx : inSubgroup T x) : inSubgroup T x⁻¹ := by
  obtain ⟨u, rfl, hu⟩ := hx; exact ⟨u⁻¹, Units.val_inv_eq_inv_val u, T.inv_mem hu⟩

private theorem inSubgroup_neg {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hneg1 : (-1 : Kˣ) ∈ T) {x : K} (hx : inSubgroup T x) : inSubgroup T (-x) := by
  simpa using inSubgroup_mul ⟨-1, rfl, hneg1⟩ hx

private theorem not_inSubgroup_mul_left {K : Type u} [Field K] {T : Subgroup Kˣ} {t x : K}
    (ht : inSubgroup T t) (hx : ¬ inSubgroup T x) : ¬ inSubgroup T (t * x) := fun htx ↦
  hx (by have h1 := inSubgroup_mul (inSubgroup_inv ht) htx
         rwa [inv_mul_cancel_left₀ (inSubgroup_ne_zero ht)] at h1)

private theorem not_inSubgroup_mul_right {K : Type u} [Field K] {T : Subgroup Kˣ} {x t : K}
    (hx : ¬ inSubgroup T x) (ht : inSubgroup T t) : ¬ inSubgroup T (x * t) := by
  rw [mul_comm]; exact not_inSubgroup_mul_left ht hx

private theorem not_inSubgroup_inv {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K}
    (hx : ¬ inSubgroup T x) : ¬ inSubgroup T x⁻¹ := fun hinv ↦
  hx (by simpa using inSubgroup_inv hinv)

private theorem not_inSubgroup_neg {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hneg1 : (-1 : Kˣ) ∈ T) {x : K} (hx : ¬ inSubgroup T x) : ¬ inSubgroup T (-x) := fun hn ↦
  hx (by simpa using inSubgroup_neg hneg1 hn)

private theorem zero_mem_rigidO₁ {K : Type u} [Field K] (T : Subgroup Kˣ) : (0 : K) ∈ rigidO₁ T :=
  ⟨fun u hu _ ↦ u.ne_zero hu, 1, by simp, T.one_mem⟩

private theorem one_mem_rigidO₂ {K : Type u} [Field K] (T : Subgroup Kˣ) : (1 : K) ∈ rigidO₂ T :=
  ⟨inSubgroup_one T, fun y hy ↦ by simpa using hy⟩

private theorem rigidO₂_mul_mem {K : Type u} [Field K] {T : Subgroup Kˣ} {x y : K}
    (hx : x ∈ rigidO₂ T) (hy : y ∈ rigidO₂ T) : x * y ∈ rigidO₂ T :=
  ⟨inSubgroup_mul hx.1 hy.1, fun z hz ↦ by rw [mul_assoc]; exact hx.2 _ (hy.2 z hz)⟩

private theorem rigidO₁_or_inv_mem_of_not_inSubgroup {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hT : IsRigidSubgroup T) {x : K} (hx0 : x ≠ 0) (hx : ¬ inSubgroup T x) :
    x ∈ rigidO₁ T ∨ x⁻¹ ∈ rigidO₁ T := by
  let u : Kˣ := Units.mk0 x hx0
  have huT : u ∉ T := fun h ↦ hx ⟨u, rfl, h⟩
  have h1x : 1 + x ≠ 0 := fun h0 ↦ hx ⟨-1, by
    simp only [Units.val_neg, Units.val_one]; linear_combination -h0, hT.1⟩
  obtain ⟨v, hv, hvT | hvx⟩ := hT.2 u huT h1x
  · left; exact ⟨not_inSubgroup_iff.mp hx, v, hv, hvT⟩
  · right
    refine ⟨not_inSubgroup_iff.mp (not_inSubgroup_inv hx), v * u⁻¹, ?_, hvx⟩
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hv]
    change (1 + x) * x⁻¹ = 1 + x⁻¹
    rw [add_mul, one_mul, mul_inv_cancel₀ hx0, add_comm]

private theorem not_inv_mem_rigidO₁_of_mem {K : Type u} [Field K] {T : Subgroup Kˣ} {x : K}
    (hx0 : x ≠ 0) (hx : x ∈ rigidO₁ T) : x⁻¹ ∉ rigidO₁ T := by
  rintro ⟨_, v, hv, hvT⟩
  obtain ⟨hx_not, w, hw, hwT⟩ := hx
  have h1 : (w * v⁻¹ : Kˣ) = (Units.mk0 x hx0 : Kˣ) := Units.ext (by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hw, hv]
    change (1 + x) * (1 + x⁻¹)⁻¹ = x
    have h1x : 1 + x⁻¹ ≠ 0 := by rw [← hv]; exact v.ne_zero
    exact mul_right_cancel₀ h1x (by
      rw [inv_mul_cancel_right₀ h1x, mul_add, mul_one, mul_inv_cancel₀ hx0, add_comm]))
  exact hx_not (w * v⁻¹) (by rw [h1]; rfl) (T.mul_mem hwT (T.inv_mem hvT))

private theorem rigidO₁_mul_of_not_inSubgroup {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    {x y : K} (hx : x ∈ rigidO₁ T) (hy : y ∈ rigidO₁ T) (hxy : ¬ inSubgroup T (x * y)) :
    x * y ∈ rigidO₁ T := by
  have h1y : 1 - y ∈ rigidO₂ T := by
    have := (hunit (-y) (hneg y hy)).1; rwa [← sub_eq_add_neg] at this
  have hx1y : x * (1 - y) ∈ rigidO₁ T := by
    rw [mul_comm]; exact h1y.2 x hx
  have hterm : -((1 + x)⁻¹ * (x * (1 - y))) ∈ rigidO₁ T :=
    hneg _ ((hunit x hx).2.2 _ hx1y)
  have h1x : inSubgroup T (1 + x) := hx.2
  have h1x0 : 1 + x ≠ 0 := inSubgroup_ne_zero h1x
  have hprod : inSubgroup T ((1 + x) * (1 + -((1 + x)⁻¹ * (x * (1 - y))))) :=
    inSubgroup_mul h1x hterm.2
  have heq : (1 + x) * (1 + -((1 + x)⁻¹ * (x * (1 - y)))) = 1 + x * y := by
    rw [mul_add, mul_one, mul_neg, mul_inv_cancel_left₀ h1x0]; ring
  rw [heq] at hprod
  exact ⟨not_inSubgroup_iff.mp hxy, hprod⟩

private theorem one_sub_mul_mem_rigidO₂ {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    {y z : K} (hy : y ∈ rigidO₁ T) (hz : z ∈ rigidO₁ T) :
    1 - y * z ∈ rigidO₂ T := by
  have h1y : 1 - y ∈ rigidO₂ T := by
    have := (hunit (-y) (hneg y hy)).1; rwa [← sub_eq_add_neg] at this
  have h1y_inv : (1 - y)⁻¹ ∈ rigidO₂ T := by
    have := (hunit (-y) (hneg y hy)).2; rwa [← sub_eq_add_neg] at this
  have h1z : 1 - z ∈ rigidO₂ T := by
    have := (hunit (-z) (hneg z hz)).1; rwa [← sub_eq_add_neg] at this
  have hw : (1 - y)⁻¹ * (y * (1 - z)) ∈ rigidO₁ T :=
    h1y_inv.2 _ (by rw [mul_comm]; exact h1z.2 y hy)
  have hprod : (1 - y) * (1 + (1 - y)⁻¹ * (y * (1 - z))) ∈ rigidO₂ T :=
    rigidO₂_mul_mem h1y (hunit _ hw).1
  have h1y0 : 1 - y ≠ 0 := inSubgroup_ne_zero h1y.1
  have heq : (1 - y) * (1 + (1 - y)⁻¹ * (y * (1 - z))) = 1 - y * z := by
    rw [mul_add, mul_one, mul_inv_cancel_left₀ h1y0]; ring
  rwa [heq] at hprod

private theorem rigidO₁_mul_of_inSubgroup {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    {x y : K} (hx : x ∈ rigidO₁ T) (hy : y ∈ rigidO₁ T) (hxy : inSubgroup T (x * y)) :
    x * y ∈ rigidO₂ T := by
  refine ⟨hxy, fun z hz ↦ ?_⟩
  have hxyz_not : ¬ inSubgroup T (x * y * z) :=
    not_inSubgroup_mul_left hxy (not_inSubgroup_iff.mpr hz.1)
  have h1yz : 1 - y * z ∈ rigidO₂ T := one_sub_mul_mem_rigidO₂ hneg hunit hy hz
  have hx1yz : x * (1 - y * z) ∈ rigidO₁ T := by rw [mul_comm]; exact h1yz.2 x hx
  have hterm : -((1 + x)⁻¹ * (x * (1 - y * z))) ∈ rigidO₁ T :=
    hneg _ ((hunit x hx).2.2 _ hx1yz)
  have h1x : inSubgroup T (1 + x) := hx.2
  have h1x0 : 1 + x ≠ 0 := inSubgroup_ne_zero h1x
  have hprod : inSubgroup T ((1 + x) * (1 + -((1 + x)⁻¹ * (x * (1 - y * z))))) :=
    inSubgroup_mul h1x hterm.2
  have heq : (1 + x) * (1 + -((1 + x)⁻¹ * (x * (1 - y * z)))) = 1 + x * y * z := by
    rw [mul_add, mul_one, mul_neg, mul_inv_cancel_left₀ h1x0]; ring
  rw [heq] at hprod
  exact ⟨not_inSubgroup_iff.mp hxyz_not, hprod⟩

private theorem rigid_mul_mem_union {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    {x y : K} (hx : x ∈ rigidO₁ T ∪ rigidO₂ T) (hy : y ∈ rigidO₁ T ∪ rigidO₂ T) :
    x * y ∈ rigidO₁ T ∪ rigidO₂ T := by
  rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
  · by_cases hxy : inSubgroup T (x * y)
    · exact Or.inr (rigidO₁_mul_of_inSubgroup hneg hunit hx1 hy1 hxy)
    · exact Or.inl (rigidO₁_mul_of_not_inSubgroup hneg hunit hx1 hy1 hxy)
  · left; rw [mul_comm]; exact hy2.2 x hx1
  · left; exact hx2.2 y hy1
  · right; exact rigidO₂_mul_mem hx2 hy2

private theorem rigid_mem_or_inv_mem {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hT : IsRigidSubgroup T)
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T) (x : K) :
    x ∈ rigidO₁ T ∪ rigidO₂ T ∨ x⁻¹ ∈ rigidO₁ T ∪ rigidO₂ T := by
  by_cases hx0 : x = 0
  · subst hx0; exact Or.inl (Or.inl (zero_mem_rigidO₁ T))
  by_cases hxT : inSubgroup T x
  · by_cases hx2 : x ∈ rigidO₂ T
    · exact Or.inl (Or.inr hx2)
    · right; right
      have hnot : ¬ ∀ y ∈ rigidO₁ T, x * y ∈ rigidO₁ T := fun h ↦ hx2 ⟨hxT, h⟩
      push Not at hnot
      obtain ⟨y, hy1, hxy_not⟩ := hnot
      have hxy0 : x * y ≠ 0 := fun h0 ↦ hxy_not (h0 ▸ zero_mem_rigidO₁ T)
      have hxy_notT : ¬ inSubgroup T (x * y) :=
        not_inSubgroup_mul_left hxT (not_inSubgroup_iff.mpr hy1.1)
      have hinv1 : (x * y)⁻¹ ∈ rigidO₁ T :=
        (rigidO₁_or_inv_mem_of_not_inSubgroup hT hxy0 hxy_notT).resolve_left hxy_not
      have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
      have hprod : y * (x * y)⁻¹ = x⁻¹ := by
        rw [mul_inv, mul_comm x⁻¹ y⁻¹, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
      rw [← hprod]
      exact rigidO₁_mul_of_inSubgroup hneg hunit hy1 hinv1 (hprod ▸ inSubgroup_inv hxT)
  · exact (rigidO₁_or_inv_mem_of_not_inSubgroup hT hx0 hxT).imp Or.inl Or.inl

private theorem rigid_one_add_mem {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hT : IsRigidSubgroup T)
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    {u : K} (hu : u ∈ rigidO₁ T ∪ rigidO₂ T) :
    1 + u ∈ rigidO₁ T ∪ rigidO₂ T := by
  rcases hu with hu1 | hu2
  · exact Or.inr (hunit u hu1).1
  · by_cases h1u : inSubgroup T (1 + u)
    · right
      refine ⟨h1u, fun y hy ↦ ?_⟩
      have huy : u * y ∈ rigidO₁ T := hu2.2 y hy
      have hterm : (1 + y)⁻¹ * (u * y) ∈ rigidO₁ T := (hunit y hy).2.2 _ huy
      have h1y0 : 1 + y ≠ 0 := inSubgroup_ne_zero hy.2
      have hprod : inSubgroup T ((1 + y) * (1 + (1 + y)⁻¹ * (u * y))) :=
        inSubgroup_mul hy.2 hterm.2
      have heq : (1 + y) * (1 + (1 + y)⁻¹ * (u * y)) = 1 + (1 + u) * y := by
        rw [mul_add, mul_one, mul_inv_cancel_left₀ h1y0]; ring
      rw [heq] at hprod
      exact ⟨not_inSubgroup_iff.mp (not_inSubgroup_mul_left h1u (not_inSubgroup_iff.mpr hy.1)),
        hprod⟩
    · left
      by_cases h1u0 : 1 + u = 0
      · rw [h1u0]; exact zero_mem_rigidO₁ T
      · refine (rigidO₁_or_inv_mem_of_not_inSubgroup hT h1u0 h1u).resolve_right fun hinv ↦ ?_
        have huinv : u * (1 + u)⁻¹ ∈ rigidO₁ T := hu2.2 _ hinv
        have hneg_inv : -(1 + u)⁻¹ ∈ rigidO₁ T := hneg _ hinv
        have heq : u * (1 + u)⁻¹ = 1 + -(1 + u)⁻¹ :=
          mul_right_cancel₀ h1u0 (by
            rw [inv_mul_cancel_right₀ h1u0, add_mul, one_mul, neg_mul,
              inv_mul_cancel₀ h1u0]; ring)
        exact not_inSubgroup_iff.mpr huinv.1 (heq ▸ hneg_inv.2)

/-- **Arason--Elman--Jacob / Ware Rigid Subgroup Construction**: given a rigid subgroup `T ≤ Kˣ`
whose `O₁(T)` is closed under negation and satisfies `1 + O₁(T), (1 + O₁(T))⁻¹ ⊆ O₂(T)`, the union
`O₁(T) ∪ O₂(T)` is a genuine `ValuationSubring K`. -/
def ofRigidSubgroup {K : Type u} [Field K] (T : Subgroup Kˣ)
    (hT : IsRigidSubgroup T)
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T) :
    ValuationSubring K where
  carrier := rigidO₁ T ∪ rigidO₂ T
  zero_mem' := Or.inl (zero_mem_rigidO₁ T)
  one_mem' := Or.inr (one_mem_rigidO₂ T)
  neg_mem' := fun {x} hx ↦ by
    have hneg1 : (-1 : K) ∈ rigidO₂ T :=
      ⟨⟨-1, rfl, hT.1⟩, fun y hy ↦ by simpa using hneg y hy⟩
    rcases hx with hx1 | hx2
    · exact Or.inl (hneg x hx1)
    · exact Or.inr (by simpa using rigidO₂_mul_mem hneg1 hx2)
  mul_mem' := fun {x y} hx hy ↦ rigid_mul_mem_union hneg hunit hx hy
  add_mem' := fun {a b} ha hb ↦ by
    by_cases ha0 : a = 0
    · simpa [ha0] using hb
    by_cases hb0 : b = 0
    · simpa [hb0] using ha
    rcases rigid_mem_or_inv_mem hT hneg hunit (b * a⁻¹) with hba | hab
    · have h1 := rigid_mul_mem_union hneg hunit ha (rigid_one_add_mem hT hneg hunit hba)
      rwa [mul_add, mul_one, mul_comm b a⁻¹, mul_inv_cancel_left₀ ha0] at h1
    · have hinv : (b * a⁻¹)⁻¹ = a * b⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
      rw [hinv] at hab
      have h1 := rigid_mul_mem_union hneg hunit hb (rigid_one_add_mem hT hneg hunit hab)
      rwa [mul_add, mul_one, mul_comm a b⁻¹, mul_inv_cancel_left₀ hb0, add_comm] at h1
  mem_or_inv_mem' := rigid_mem_or_inv_mem hT hneg hunit

/-- Membership in `ValuationSubring.ofRigidSubgroup`. -/
@[simp]
theorem mem_ofRigidSubgroup_iff {K : Type u} [Field K] (T : Subgroup Kˣ)
    (hT : IsRigidSubgroup T)
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T) (x : K) :
    x ∈ ofRigidSubgroup T hT hneg hunit ↔ x ∈ rigidO₁ T ∪ rigidO₂ T :=
  Iff.rfl

/-- Every unit of `ValuationSubring.ofRigidSubgroup` lies in `T`. -/
theorem units_subset_ofRigidSubgroup {K : Type u} [Field K] (T : Subgroup Kˣ)
    (hT : IsRigidSubgroup T)
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    (u : (ofRigidSubgroup T hT hneg hunit)ˣ) :
    ∃ v : Kˣ, (v : K) = ((u : ofRigidSubgroup T hT hneg hunit) : K) ∧ v ∈ T := by
  let V := ofRigidSubgroup T hT hneg hunit
  have huV : ((u : V) : K) ∈ rigidO₁ T ∪ rigidO₂ T := u.1.2
  have huinvV : (((u⁻¹ : Vˣ) : V) : K) ∈ rigidO₁ T ∪ rigidO₂ T := u⁻¹.1.2
  have hmul1 : ((u : V) : K) * (((u⁻¹ : Vˣ) : V) : K) = 1 := by
    exact_mod_cast congrArg Subtype.val (Units.mul_inv u)
  have hu0 : ((u : V) : K) ≠ 0 := left_ne_zero_of_mul_eq_one hmul1
  have hinv_eq : (((u⁻¹ : Vˣ) : V) : K) = ((u : V) : K)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul1
  rw [hinv_eq] at huinvV
  rcases huV with hu1 | hu2
  · exfalso
    rcases huinvV with h1 | h2
    · exact not_inv_mem_rigidO₁_of_mem hu0 hu1 h1
    · exact not_inSubgroup_iff.mpr hu1.1 (by simpa using inSubgroup_inv h2.1)
  · exact hu2.1

private theorem isUnit_one_add_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {m : R} (hm : m ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 + m) := by
  by_contra hnot
  have h1 : 1 + m ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnot
  have h2 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    simpa using (IsLocalRing.maximalIdeal R).sub_mem h1 hm
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h2 isUnit_one)

/-- The `1 + maximalIdeal` subgroup of `ValuationSubring.ofRigidSubgroup` is contained in `T`. -/
theorem one_add_maximalIdeal_subset_ofRigidSubgroup {K : Type u} [Field K] (T : Subgroup Kˣ)
    (hT : IsRigidSubgroup T)
    (hneg : ∀ x ∈ rigidO₁ T, -x ∈ rigidO₁ T)
    (hunit : ∀ x ∈ rigidO₁ T, 1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T)
    (m : ofRigidSubgroup T hT hneg hunit)
    (hm : m ∈ IsLocalRing.maximalIdeal (ofRigidSubgroup T hT hneg hunit)) :
    ∃ u : Kˣ, (u : K) = 1 + (m : K) ∧ u ∈ T := by
  let V := ofRigidSubgroup T hT hneg hunit
  have h1m_unit : IsUnit ((1 : V) + m) := isUnit_one_add_of_mem_maximalIdeal hm
  exact units_subset_ofRigidSubgroup T hT hneg hunit h1m_unit.unit

private theorem rigidO₁_neg_of_sq_mem {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hT : IsRigidSubgroup T) (hsq : ∀ x : Kˣ, x ^ 2 ∈ T → x ∈ T)
    {x : K} (hx : x ∈ rigidO₁ T) : -x ∈ rigidO₁ T := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using zero_mem_rigidO₁ T
  have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hx_not : ¬ inSubgroup T x := not_inSubgroup_iff.mpr hx.1
  have hnx_not : ¬ inSubgroup T (-x) := not_inSubgroup_neg hT.1 hx_not
  refine (rigidO₁_or_inv_mem_of_not_inSubgroup hT hnx0 hnx_not).resolve_right fun hinv ↦ ?_
  have h1mx : inSubgroup T (1 + (-x)⁻¹) := hinv.2
  have hdiff : inSubgroup T ((1 + x) * (1 + (-x)⁻¹)) := inSubgroup_mul hx.2 h1mx
  have heq : (1 + x) * (1 + (-x)⁻¹) = x - x⁻¹ := by
    rw [inv_neg, ← sub_eq_add_neg, mul_sub, mul_one, add_mul, one_mul, mul_inv_cancel₀ hx0]; ring
  rw [heq] at hdiff
  have hxsq_not : ¬ inSubgroup T (x ^ 2) := fun ⟨u, hu, huT⟩ ↦
    hx_not ⟨Units.mk0 x hx0, rfl, hsq (Units.mk0 x hx0) (by
      have : (Units.mk0 x hx0) ^ 2 = u := Units.ext (by simpa [sq] using hu.symm)
      rwa [this])⟩
  have h1x2_ne : 1 + -(x ^ 2) ≠ 0 := fun h0 ↦
    hxsq_not ⟨1, by simp only [Units.val_one]; linear_combination h0, T.one_mem⟩
  let w : Kˣ := Units.mk0 (-(x ^ 2)) (neg_ne_zero.mpr (pow_ne_zero 2 hx0))
  have hw_not : w ∉ T := fun h ↦ not_inSubgroup_neg hT.1 hxsq_not ⟨w, rfl, h⟩
  obtain ⟨v, hv, hcases⟩ := hT.2 w hw_not h1x2_ne
  have h1mx2 : (v : K) = -x * (x - x⁻¹) := by
    rw [hv]; change 1 + -(x ^ 2) = -x * (x - x⁻¹)
    rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hx0]; ring
  rcases hcases with hvT | hvw
  · exact hx_not (by
      have h1 : inSubgroup T (-x * (x - x⁻¹)) := ⟨v, h1mx2, hvT⟩
      have h2 := inSubgroup_mul h1 (inSubgroup_inv hdiff)
      rw [mul_inv_cancel_right₀ (inSubgroup_ne_zero hdiff)] at h2
      simpa using inSubgroup_neg hT.1 h2)
  · exact hx_not (by
      have h1 : inSubgroup T ((-x * (x - x⁻¹)) * (-(x ^ 2))⁻¹) := by
        refine ⟨v * w⁻¹, ?_, hvw⟩
        rw [Units.val_mul, Units.val_inv_eq_inv_val, h1mx2]; rfl
      have h2 := inSubgroup_mul h1 (inSubgroup_inv hdiff)
      have heq2 : -x * (x - x⁻¹) * (-(x ^ 2))⁻¹ * (x - x⁻¹)⁻¹ = x⁻¹ := by
        have hdm : x - x⁻¹ ≠ 0 := inSubgroup_ne_zero hdiff
        have hneg2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hx0)
        rw [mul_comm (-x * (x - x⁻¹)) (-(x ^ 2))⁻¹, mul_assoc (-(x ^ 2))⁻¹,
          mul_assoc (-x), mul_inv_cancel₀ hdm, mul_one]
        field_simp [hx0, hneg2]
      rw [heq2] at h2
      simpa using inSubgroup_inv h2)

private theorem rigidO₁_mul_one_add_of_not_inSubgroup {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hT : IsRigidSubgroup T) {a b : K} (ha : a ∈ rigidO₁ T) (hb : b ∈ rigidO₁ T)
    (hab : ¬ inSubgroup T (a * b)) : (1 + a) * b ∈ rigidO₁ T := by
  by_cases hb0 : b = 0
  · subst hb0; simpa using zero_mem_rigidO₁ T
  have h1a : inSubgroup T (1 + a) := ha.2
  have h1b : inSubgroup T (1 + b) := hb.2
  have h1b0 : 1 + b ≠ 0 := inSubgroup_ne_zero h1b
  have hprod_not : ¬ inSubgroup T ((1 + a) * b) :=
    not_inSubgroup_mul_left h1a (not_inSubgroup_iff.mpr hb.1)
  have hprod0 : (1 + a) * b ≠ 0 := mul_ne_zero (inSubgroup_ne_zero h1a) hb0
  refine (rigidO₁_or_inv_mem_of_not_inSubgroup hT hprod0 hprod_not).resolve_right fun hinv ↦ ?_
  have h1 : inSubgroup T ((1 + ((1 + a) * b)⁻¹) * ((1 + a) * b) * b⁻¹) := by
    have h1' := inSubgroup_mul hinv.2 h1a
    have heq : (1 + ((1 + a) * b)⁻¹) * (1 + a) = (1 + ((1 + a) * b)⁻¹) * ((1 + a) * b) * b⁻¹ := by
      field_simp [hb0]
    rwa [heq] at h1'
  have h2 : (1 + ((1 + a) * b)⁻¹) * ((1 + a) * b) * b⁻¹ = (1 + (1 + a) * b) * b⁻¹ := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hprod0, add_comm]
  rw [h2] at h1
  have hab1b : ¬ inSubgroup T (a * b * (1 + b)⁻¹) :=
    not_inSubgroup_mul_right hab (inSubgroup_inv h1b)
  have hab1b0 : a * b * (1 + b)⁻¹ ≠ 0 := fun h0 ↦ hab (by
    have : a * b = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (inv_ne_zero h1b0)
    exfalso; exact hinv.1 1 (by
      have := mul_eq_zero.mp this
      rcases this with ha0 | hb0'
      · exfalso; rw [ha0] at hprod_not; exact hprod_not (by
          have := hb.1; exfalso; exact hb0 (by
            have h3 := hinv.2; rw [ha0] at h3; simp only [add_zero, one_mul] at h3
            exact absurd ⟨not_inSubgroup_iff.mp (not_inSubgroup_inv (not_inSubgroup_iff.mpr hb.1)),
              h3⟩ (not_inv_mem_rigidO₁_of_mem hb0 hb)))
      · exact absurd hb0' hb0) T.one_mem)
  let u : Kˣ := Units.mk0 (a * b * (1 + b)⁻¹) hab1b0
  have hu_not : u ∉ T := fun h ↦ hab1b ⟨u, rfl, h⟩
  have h1u : 1 + (u : K) ≠ 0 := fun h0 ↦ hab1b ⟨-1, by
    simp only [Units.val_neg, Units.val_one]
    change -1 = (u : K); linear_combination -h0, hT.1⟩
  obtain ⟨v, hv, hcases⟩ := hT.2 u hu_not h1u
  have hveq : (v : K) = (1 + (1 + a) * b) * (1 + b)⁻¹ := by
    rw [hv]; change 1 + a * b * (1 + b)⁻¹ = (1 + (1 + a) * b) * (1 + b)⁻¹
    field_simp [h1b0]; ring
  rcases hcases with hvT | hvu
  · exact not_inSubgroup_iff.mpr hb.1 (by
      have h3 := inSubgroup_mul (inSubgroup_mul ⟨v, hveq, hvT⟩ h1b) (inSubgroup_inv h1)
      have heq3 : (1 + (1 + a) * b) * (1 + b)⁻¹ * (1 + b) * ((1 + (1 + a) * b) * b⁻¹)⁻¹ = b := by
        have hnz : 1 + (1 + a) * b ≠ 0 := by
          intro h0; exact (inSubgroup_ne_zero h1) (by simp [h0])
        field_simp [h1b0, hb0, hnz]
      rwa [heq3] at h3)
  · exact not_inSubgroup_iff.mpr ha.1 (by
      have h3 : inSubgroup T (((1 + (1 + a) * b) * (1 + b)⁻¹) * (a * b * (1 + b)⁻¹)⁻¹) :=
        ⟨v * u⁻¹, by rw [Units.val_mul, Units.val_inv_eq_inv_val, hveq]; rfl, hvu⟩
      have h4 := inSubgroup_mul h1 (inSubgroup_inv h3)
      have heq4 : (1 + (1 + a) * b) * b⁻¹ *
          ((1 + (1 + a) * b) * (1 + b)⁻¹ * (a * b * (1 + b)⁻¹)⁻¹)⁻¹ = a := by
        have hnz : 1 + (1 + a) * b ≠ 0 := fun h0 ↦ (inSubgroup_ne_zero h1) (by simp [h0])
        have ha0 : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hab1b0)
        field_simp [h1b0, hb0, hnz, ha0]
      rwa [heq4] at h4)

private theorem rigidO₁_inv_one_add_mul_of_not_inSubgroup {K : Type u} [Field K]
    {T : Subgroup Kˣ} (hT : IsRigidSubgroup T) {a b : K} (ha : a ∈ rigidO₁ T) (hb : b ∈ rigidO₁ T)
    (hab : ¬ inSubgroup T (a * b⁻¹)) : (1 + a)⁻¹ * b ∈ rigidO₁ T := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using hb
  by_cases hb0 : b = 0
  · subst hb0; simpa using zero_mem_rigidO₁ T
  have h1a : inSubgroup T (1 + a) := ha.2
  have h1b : inSubgroup T (1 + b) := hb.2
  have h1a0 : 1 + a ≠ 0 := inSubgroup_ne_zero h1a
  have h1b0 : 1 + b ≠ 0 := inSubgroup_ne_zero h1b
  have hsum0 : 1 + a + b ≠ 0 := fun h0 ↦ not_inSubgroup_iff.mpr hb.1
    (by have : b = -(1 + a) := by linear_combination h0
        rw [this]; exact inSubgroup_neg hT.1 h1a)
  have h1 : inSubgroup T (1 + a + b) ∨ inSubgroup T ((1 + a + b) * b⁻¹) := by
    let u : Kˣ := Units.mk0 (b * (1 + a)⁻¹) (mul_ne_zero hb0 (inv_ne_zero h1a0))
    have hu_not : u ∉ T := fun h ↦
      not_inSubgroup_mul_right (not_inSubgroup_iff.mpr hb.1) (inSubgroup_inv h1a) ⟨u, rfl, h⟩
    have h1u : 1 + (u : K) ≠ 0 := fun h0 ↦ hsum0 (by
      have : (1 + a) * (1 + b * (1 + a)⁻¹) = 0 := by rw [show 1 + b * (1 + a)⁻¹ = 1 + (u : K) from
        rfl, h0, mul_zero]
      rw [mul_add, mul_one, mul_comm b (1 + a)⁻¹, mul_inv_cancel_left₀ h1a0] at this; exact this)
    obtain ⟨v, hv, hcases⟩ := hT.2 u hu_not h1u
    have hveq : (v : K) = (1 + a + b) * (1 + a)⁻¹ := by
      rw [hv]; change 1 + b * (1 + a)⁻¹ = (1 + a + b) * (1 + a)⁻¹; field_simp [h1a0]
    rcases hcases with hvT | hvu
    · left
      have h := inSubgroup_mul ⟨v, hveq, hvT⟩ h1a
      rwa [inv_mul_cancel_right₀ h1a0] at h
    · right
      have h : inSubgroup T (((1 + a + b) * (1 + a)⁻¹) * (b * (1 + a)⁻¹)⁻¹) :=
        ⟨v * u⁻¹, by rw [Units.val_mul, Units.val_inv_eq_inv_val, hveq]; rfl, hvu⟩
      have heq : (1 + a + b) * (1 + a)⁻¹ * (b * (1 + a)⁻¹)⁻¹ = (1 + a + b) * b⁻¹ := by
        field_simp [h1a0, hb0]
      rwa [heq] at h
  have h2 : inSubgroup T (1 + a + b) ∨ inSubgroup T ((1 + a + b) * a⁻¹) := by
    let u : Kˣ := Units.mk0 (a * (1 + b)⁻¹) (mul_ne_zero ha0 (inv_ne_zero h1b0))
    have hu_not : u ∉ T := fun h ↦
      not_inSubgroup_mul_right (not_inSubgroup_iff.mpr ha.1) (inSubgroup_inv h1b) ⟨u, rfl, h⟩
    have h1u : 1 + (u : K) ≠ 0 := fun h0 ↦ hsum0 (by
      have : (1 + b) * (1 + a * (1 + b)⁻¹) = 0 := by rw [show 1 + a * (1 + b)⁻¹ = 1 + (u : K) from
        rfl, h0, mul_zero]
      rw [mul_add, mul_one, mul_comm a (1 + b)⁻¹, mul_inv_cancel_left₀ h1b0] at this
      linear_combination this)
    obtain ⟨v, hv, hcases⟩ := hT.2 u hu_not h1u
    have hveq : (v : K) = (1 + a + b) * (1 + b)⁻¹ := by
      rw [hv]; change 1 + a * (1 + b)⁻¹ = (1 + a + b) * (1 + b)⁻¹; field_simp [h1b0]; ring
    rcases hcases with hvT | hvu
    · left
      have h := inSubgroup_mul ⟨v, hveq, hvT⟩ h1b
      rwa [inv_mul_cancel_right₀ h1b0] at h
    · right
      have h : inSubgroup T (((1 + a + b) * (1 + b)⁻¹) * (a * (1 + b)⁻¹)⁻¹) :=
        ⟨v * u⁻¹, by rw [Units.val_mul, Units.val_inv_eq_inv_val, hveq]; rfl, hvu⟩
      have heq : (1 + a + b) * (1 + b)⁻¹ * (a * (1 + b)⁻¹)⁻¹ = (1 + a + b) * a⁻¹ := by
        field_simp [h1b0, ha0]
      rwa [heq] at h
  have hsumT : inSubgroup T (1 + a + b) := by
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2
      · exfalso; apply hab
        have h3 := inSubgroup_mul h1 (inSubgroup_inv h2)
        have heq3 : (1 + a + b) * b⁻¹ * ((1 + a + b) * a⁻¹)⁻¹ = a * b⁻¹ := by
          field_simp [hsum0, ha0, hb0]
        rwa [heq3] at h3
  refine ⟨not_inSubgroup_iff.mp
    (not_inSubgroup_mul_left (inSubgroup_inv h1a) (not_inSubgroup_iff.mpr hb.1)), ?_⟩
  have h3 := inSubgroup_mul hsumT (inSubgroup_inv h1a)
  have heq3 : (1 + a + b) * (1 + a)⁻¹ = 1 + (1 + a)⁻¹ * b := by field_simp [h1a0]
  rwa [heq3] at h3

private theorem rigidO₁_unit_of_sq_mem {K : Type u} [Field K] {T : Subgroup Kˣ}
    (hT : IsRigidSubgroup T) (hsq : ∀ x : Kˣ, x ^ 2 ∈ T → x ∈ T)
    {x : K} (hx : x ∈ rigidO₁ T) :
    1 + x ∈ rigidO₂ T ∧ (1 + x)⁻¹ ∈ rigidO₂ T := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using one_mem_rigidO₂ T
  have hx_not : ¬ inSubgroup T x := not_inSubgroup_iff.mpr hx.1
  have hxsq_not : ¬ inSubgroup T (x ^ 2) := fun ⟨u, hu, huT⟩ ↦
    hx_not ⟨Units.mk0 x hx0, rfl, hsq (Units.mk0 x hx0) (by
      have : (Units.mk0 x hx0) ^ 2 = u := Units.ext (by simpa [sq] using hu.symm)
      rwa [this])⟩
  constructor
  · refine ⟨hx.2, fun y hy ↦ ?_⟩
    by_contra hnot
    have hxyT : inSubgroup T (x * y) := by
      by_contra hxy; exact hnot (rigidO₁_mul_one_add_of_not_inSubgroup hT hx hy hxy)
    have hy0 : y ≠ 0 := right_ne_zero_of_mul (inSubgroup_ne_zero hxyT)
    have hprod0 : (1 + x) * y ≠ 0 := mul_ne_zero (inSubgroup_ne_zero hx.2) hy0
    have hprod_not : ¬ inSubgroup T ((1 + x) * y) :=
      not_inSubgroup_mul_left hx.2 (not_inSubgroup_iff.mpr hy.1)
    let z : K := ((1 + x) * y)⁻¹
    have hz : z ∈ rigidO₁ T :=
      (rigidO₁_or_inv_mem_of_not_inSubgroup hT hprod0 hprod_not).resolve_left hnot
    have hxzT : inSubgroup T (x * z) := by
      by_contra hxz
      have h1 := rigidO₁_mul_one_add_of_not_inSubgroup hT hx hz hxz
      have heq : (1 + x) * z = y⁻¹ := by
        dsimp [z]; rw [mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (inSubgroup_ne_zero hx.2), one_mul]
      rw [heq] at h1
      exact not_inv_mem_rigidO₁_of_mem hy0 hy h1
    have hxyinvT : inSubgroup T (x * y⁻¹) := by
      have h1 := inSubgroup_mul hxzT hx.2
      have heq : x * z * (1 + x) = x * y⁻¹ := by
        dsimp [z]; field_simp [inSubgroup_ne_zero hx.2, hy0]
      rwa [heq] at h1
    have h2 := inSubgroup_mul hxyT hxyinvT
    have heq2 : x * y * (x * y⁻¹) = x ^ 2 := by field_simp [hy0]
    exact hxsq_not (heq2 ▸ h2)
  · refine ⟨inSubgroup_inv hx.2, fun y hy ↦ ?_⟩
    by_contra hnot
    have hxyinvT : inSubgroup T (x * y⁻¹) := by
      by_contra hxy; exact hnot (rigidO₁_inv_one_add_mul_of_not_inSubgroup hT hx hy hxy)
    have hy0 : y ≠ 0 := fun h0 ↦ (inSubgroup_ne_zero hxyinvT) (by simp [h0])
    have hprod0 : (1 + x)⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero (inSubgroup_ne_zero hx.2)) hy0
    have hprod_not : ¬ inSubgroup T ((1 + x)⁻¹ * y) :=
      not_inSubgroup_mul_left (inSubgroup_inv hx.2) (not_inSubgroup_iff.mpr hy.1)
    let z : K := ((1 + x)⁻¹ * y)⁻¹
    have hz : z ∈ rigidO₁ T :=
      (rigidO₁_or_inv_mem_of_not_inSubgroup hT hprod0 hprod_not).resolve_left hnot
    have hxzinvT : inSubgroup T (x * z⁻¹) := by
      by_contra hxz
      have h1 := rigidO₁_inv_one_add_mul_of_not_inSubgroup hT hx hz hxz
      have heq : (1 + x)⁻¹ * z = y⁻¹ := by
        dsimp [z]; rw [mul_inv, inv_inv, ← mul_assoc,
          inv_mul_cancel₀ (inSubgroup_ne_zero hx.2), one_mul]
      rw [heq] at h1
      exact not_inv_mem_rigidO₁_of_mem hy0 hy h1
    have hxyT : inSubgroup T (x * y) := by
      have h1 := inSubgroup_mul hxzinvT hx.2
      have heq : x * z⁻¹ * (1 + x) = x * y := by
        dsimp [z]; rw [inv_inv]; field_simp [inSubgroup_ne_zero hx.2]
      rwa [heq] at h1
    have h2 := inSubgroup_mul hxyT hxyinvT
    have heq2 : x * y * (x * y⁻¹) = x ^ 2 := by field_simp [hy0]
    exact hxsq_not (heq2 ▸ h2)

/-- **Odd-Order / 2-Torsion-Free Rigid Subgroup Theorem**: if `T ≤ Kˣ` is rigid and `Kˣ / T` has
no elements of order `2` (in particular for `T = (Kˣ)^p` with `p` an odd prime), then
`O₁(T) ∪ O₂(T)` is unconditionally a `ValuationSubring K` with `1 + maximalIdeal ⊆ T`. -/
def ofRigidSubgroupOfSqMem {K : Type u} [Field K] (T : Subgroup Kˣ)
    (hT : IsRigidSubgroup T) (hsq : ∀ x : Kˣ, x ^ 2 ∈ T → x ∈ T) : ValuationSubring K :=
  ofRigidSubgroup T hT (fun _ hx ↦ rigidO₁_neg_of_sq_mem hT hsq hx)
    (fun _ hx ↦ rigidO₁_unit_of_sq_mem hT hsq hx)

/-- Membership in `ValuationSubring.ofRigidSubgroupOfSqMem`. -/
@[simp]
theorem mem_ofRigidSubgroupOfSqMem_iff {K : Type u} [Field K] (T : Subgroup Kˣ)
    (hT : IsRigidSubgroup T) (hsq : ∀ x : Kˣ, x ^ 2 ∈ T → x ∈ T) (x : K) :
    x ∈ ofRigidSubgroupOfSqMem T hT hsq ↔ x ∈ rigidO₁ T ∪ rigidO₂ T :=
  Iff.rfl

/-- If `A` is a valuation subring of `K` with `Aˣ ⊆ T`, then `T` is rigid. -/
theorem isRigidSubgroup_of_units_subset {K : Type u} [Field K] {T : Subgroup Kˣ}
    (A : ValuationSubring K)
    (hA : ∀ u : Aˣ, ∃ v : Kˣ, (v : K) = ((u : A) : K) ∧ v ∈ T) :
    IsRigidSubgroup T := by
  have hneg1 : (-1 : Kˣ) ∈ T := by
    obtain ⟨v, hv, hvT⟩ := hA (-1 : Aˣ)
    have hveq : v = -1 := Units.ext (by simpa using hv)
    rwa [← hveq]
  refine ⟨hneg1, fun x hxT h1x ↦ ?_⟩
  have hnot_unit : ¬ (A.valuation (x : K) = 1) := fun h1 ↦ by
    have hxA : (x : K) ∈ A := (A.valuation_le_one_iff _).mp h1.le
    have hxinvA : ((x⁻¹ : Kˣ) : K) ∈ A := (A.valuation_le_one_iff _).mp (by
      rw [Units.val_inv_eq_inv_val, map_inv₀, h1, inv_one])
    let uA : Aˣ := ⟨⟨x, hxA⟩, ⟨(x⁻¹ : Kˣ), hxinvA⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
    obtain ⟨v, hv, hvT⟩ := hA uA
    have hveq : v = x := Units.ext hv
    exact hxT (hveq ▸ hvT)
  rcases lt_or_gt_of_ne hnot_unit with hlt | hgt
  · have h1x_unit : IsUnit ((1 : A) + ⟨(x : K), (A.valuation_le_one_iff _).mp hlt.le⟩) :=
      isUnit_one_add_of_mem_maximalIdeal ((A.valuation_lt_one_iff _).mpr hlt)
    obtain ⟨v, hv, hvT⟩ := hA h1x_unit.unit
    exact ⟨v, hv, Or.inl hvT⟩
  · have hinv_lt : A.valuation ((x⁻¹ : Kˣ) : K) < 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have h1xinv_unit : IsUnit ((1 : A) + ⟨((x⁻¹ : Kˣ) : K),
        (A.valuation_le_one_iff _).mp hinv_lt.le⟩) :=
      isUnit_one_add_of_mem_maximalIdeal ((A.valuation_lt_one_iff _).mpr hinv_lt)
    obtain ⟨w, hw, hwT⟩ := hA h1xinv_unit.unit
    refine ⟨w * x, ?_, Or.inr (by simpa using hwT)⟩
    rw [Units.val_mul, hw, IsUnit.unit_spec]
    change (1 + ((x⁻¹ : Kˣ) : K)) * (x : K) = 1 + (x : K)
    rw [Units.val_inv_eq_inv_val, add_mul, one_mul, inv_mul_cancel₀ x.ne_zero, add_comm]

private theorem mem_rigidO₁_iff_of_units_subset {K : Type u} [Field K] {T : Subgroup Kˣ}
    (A : ValuationSubring K)
    (hA : ∀ u : Aˣ, ∃ v : Kˣ, (v : K) = ((u : A) : K) ∧ v ∈ T) {x : K} :
    x ∈ rigidO₁ T ↔ A.valuation x < 1 ∧ ¬ inSubgroup T x := by
  constructor
  · rintro ⟨hx_not, w, hw, hwT⟩
    have hx_notT : ¬ inSubgroup T x := not_inSubgroup_iff.mpr hx_not
    refine ⟨?_, hx_notT⟩
    by_contra hge
    rw [not_lt] at hge
    rcases eq_or_lt_of_le hge with h1 | hgt
    · have hxA : x ∈ A := (A.valuation_le_one_iff _).mp h1.symm.le
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h1
      have hxinvA : x⁻¹ ∈ A := (A.valuation_le_one_iff _).mp (by rw [map_inv₀, ← h1, inv_one])
      let uA : Aˣ := ⟨⟨x, hxA⟩, ⟨x⁻¹, hxinvA⟩,
        Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩
      exact hx_notT (hA uA)
    · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      have hinv_lt : A.valuation x⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have h1xinv_unit : IsUnit ((1 : A) + ⟨x⁻¹, (A.valuation_le_one_iff _).mp hinv_lt.le⟩) :=
        isUnit_one_add_of_mem_maximalIdeal ((A.valuation_lt_one_iff _).mpr hinv_lt)
      obtain ⟨v, hv, hvT⟩ := hA h1xinv_unit.unit
      exact not_inv_mem_rigidO₁_of_mem hx0 ⟨hx_not, w, hw, hwT⟩
        ⟨not_inSubgroup_iff.mp (not_inSubgroup_inv hx_notT), v, hv, hvT⟩
  · rintro ⟨hlt, hx_notT⟩
    have h1x_unit : IsUnit ((1 : A) + ⟨x, (A.valuation_le_one_iff _).mp hlt.le⟩) :=
      isUnit_one_add_of_mem_maximalIdeal ((A.valuation_lt_one_iff _).mpr hlt)
    exact ⟨not_inSubgroup_iff.mp hx_notT, hA h1x_unit.unit⟩

/-- Given a valuation subring `A` of `K` with `Aˣ ⊆ T`, `O₁(T) ∪ O₂(T)` is a valuation subring of
`K` coarsening `A`. -/
def ofValuationUnitsSubset {K : Type u} [Field K] (T : Subgroup Kˣ)
    (A : ValuationSubring K)
    (hA : ∀ u : Aˣ, ∃ v : Kˣ, (v : K) = ((u : A) : K) ∧ v ∈ T) : ValuationSubring K :=
  ofRigidSubgroup T (isRigidSubgroup_of_units_subset A hA)
    (fun x hx ↦ by
      rw [mem_rigidO₁_iff_of_units_subset A hA] at hx ⊢
      exact ⟨by simpa using hx.1,
        not_inSubgroup_neg (isRigidSubgroup_of_units_subset A hA).1 hx.2⟩)
    (fun x hx ↦ by
      have hx' := (mem_rigidO₁_iff_of_units_subset A hA).mp hx
      have h1x_unit : IsUnit ((1 : A) + ⟨x, (A.valuation_le_one_iff _).mp hx'.1.le⟩) :=
        isUnit_one_add_of_mem_maximalIdeal ((A.valuation_lt_one_iff _).mpr hx'.1)
      have h1x_val : A.valuation (1 + x) = 1 := by
        rw [A.valuation.map_add_eq_of_lt_left (by simpa using hx'.1), map_one]
      have h1xT : inSubgroup T (1 + x) := hA h1x_unit.unit
      constructor
      · refine ⟨h1xT, fun y hy ↦ ?_⟩
        rw [mem_rigidO₁_iff_of_units_subset A hA] at hy ⊢
        exact ⟨by rw [map_mul, h1x_val, one_mul]; exact hy.1,
          not_inSubgroup_mul_left h1xT hy.2⟩
      · refine ⟨inSubgroup_inv h1xT, fun y hy ↦ ?_⟩
        rw [mem_rigidO₁_iff_of_units_subset A hA] at hy ⊢
        exact ⟨by rw [map_mul, map_inv₀, h1x_val, inv_one, one_mul]; exact hy.1,
          not_inSubgroup_mul_left (inSubgroup_inv h1xT) hy.2⟩)

/-- Membership in `ValuationSubring.ofValuationUnitsSubset`. -/
@[simp]
theorem mem_ofValuationUnitsSubset_iff {K : Type u} [Field K] (T : Subgroup Kˣ)
    (A : ValuationSubring K)
    (hA : ∀ u : Aˣ, ∃ v : Kˣ, (v : K) = ((u : A) : K) ∧ v ∈ T) (x : K) :
    x ∈ ofValuationUnitsSubset T A hA ↔ x ∈ rigidO₁ T ∪ rigidO₂ T :=
  Iff.rfl

/-- Every valuation subring `W` with `Wˣ ⊆ T` is contained in `O₁(T) ∪ O₂(T)`. -/
theorem subset_rigidO₁_union_rigidO₂_of_units_subset {K : Type u} [Field K] {T : Subgroup Kˣ}
    (W : ValuationSubring K)
    (hW : ∀ u : Wˣ, ∃ v : Kˣ, (v : K) = ((u : W) : K) ∧ v ∈ T) :
    (W : Set K) ⊆ rigidO₁ T ∪ rigidO₂ T := fun x hxW ↦ by
  by_cases hxT : inSubgroup T x
  · right
    refine ⟨hxT, fun y hy ↦ ?_⟩
    rw [mem_rigidO₁_iff_of_units_subset W hW] at hy ⊢
    have hxle : W.valuation x ≤ 1 := (W.valuation_le_one_iff x).mpr hxW
    exact ⟨by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hxle).trans_lt hy.1,
      not_inSubgroup_mul_left hxT hy.2⟩
  · left
    rw [mem_rigidO₁_iff_of_units_subset W hW]
    refine ⟨?_, hxT⟩
    have hxle : W.valuation x ≤ 1 := (W.valuation_le_one_iff x).mpr hxW
    refine lt_of_le_of_ne hxle fun h1 ↦ hxT ?_
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h1
    have hxinvW : x⁻¹ ∈ W := (W.valuation_le_one_iff _).mp (by rw [map_inv₀, h1, inv_one])
    exact hW ⟨⟨x, hxW⟩, ⟨x⁻¹, hxinvW⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩

/-- `A ≤ ofValuationUnitsSubset T A hA`. -/
theorem le_ofValuationUnitsSubset {K : Type u} [Field K] (T : Subgroup Kˣ)
    (A : ValuationSubring K)
    (hA : ∀ u : Aˣ, ∃ v : Kˣ, (v : K) = ((u : A) : K) ∧ v ∈ T) :
    A ≤ ofValuationUnitsSubset T A hA :=
  subset_rigidO₁_union_rigidO₂_of_units_subset A hA

end RigidSubgroups

section Formulas

private noncomputable def isNonzeroPPowerOfFree {α : Type*} (p : ℕ)
    (t : FreeCommRing α) : Language.ring.Formula α :=
  ∼(Term.equal (FirstOrder.Ring.termOfFreeCommRing t) (FirstOrder.Ring.termOfFreeCommRing 0)) ⊓
    Formula.iExs (Fin 1)
      (Term.equal
        (FirstOrder.Ring.termOfFreeCommRing ((FreeCommRing.of (Sum.inr 0)) ^ p))
        (FirstOrder.Ring.termOfFreeCommRing (FreeCommRing.map Sum.inl t)))

private theorem realize_isNonzeroPPowerOfFree {K : Type u} [Field K] {α : Type*} {p : ℕ}
    (hp : p ≠ 0) (t : FreeCommRing α) (v : α → K) :
    @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
      (isNonzeroPPowerOfFree p t) v ↔ inSubgroup (pPowerSubgroup K p) (FreeCommRing.lift v t) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have hlift : ∀ z : Fin 1 → K,
      FreeCommRing.lift (Sum.elim v z) (FreeCommRing.map Sum.inl t) = FreeCommRing.lift v t :=
    fun z ↦ RingHom.congr_fun
      (FreeCommRing.hom_ext (f :=
        (FreeCommRing.lift (Sum.elim v z)).comp (FreeCommRing.map Sum.inl))
        (g := FreeCommRing.lift v) fun a ↦ by simp) t
  simp only [isNonzeroPPowerOfFree, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_iExs]
  change (¬ Formula.Realize
      (Term.equal (FirstOrder.Ring.termOfFreeCommRing t) (FirstOrder.Ring.termOfFreeCommRing 0)) v ∧
    ∃ z : Fin 1 → K, Formula.Realize
      (Term.equal
        (FirstOrder.Ring.termOfFreeCommRing ((FreeCommRing.of (Sum.inr 0)) ^ p))
        (FirstOrder.Ring.termOfFreeCommRing (FreeCommRing.map Sum.inl t))) (Sum.elim v z)) ↔ _
  simp only [Formula.realize_equal, FirstOrder.Ring.realize_termOfFreeCommRing, map_zero, map_pow,
    FreeCommRing.lift_of, Sum.elim_inr, hlift]
  constructor
  · rintro ⟨hne, ⟨z, hz⟩⟩
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hne (by rw [← hz, h0, zero_pow hp])
    exact ⟨Units.mk0 _ hne, rfl, ⟨Units.mk0 (z 0) hz0, Units.ext hz⟩⟩
  · rintro ⟨u, hu, ⟨z, rfl⟩⟩
    exact ⟨by rw [← hu]; exact (z ^ p).ne_zero, ⟨fun _ ↦ (z : K), by rw [← hu]; simp⟩⟩

private noncomputable def rigidO₁OfFree {α : Type*} (p : ℕ)
    (t : FreeCommRing α) : Language.ring.Formula α :=
  ∼(isNonzeroPPowerOfFree p t) ⊓ isNonzeroPPowerOfFree p (1 + t)

private theorem realize_rigidO₁OfFree {K : Type u} [Field K] {α : Type*} {p : ℕ}
    (hp : p ≠ 0) (t : FreeCommRing α) (v : α → K) :
    @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
      (rigidO₁OfFree p t) v ↔ FreeCommRing.lift v t ∈ rigidO₁ (pPowerSubgroup K p) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  simp only [rigidO₁OfFree, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_not]
  rw [show BoundedFormula.Realize (isNonzeroPPowerOfFree p t) v default ↔
      Formula.Realize (isNonzeroPPowerOfFree p t) v from Iff.rfl,
    show BoundedFormula.Realize (isNonzeroPPowerOfFree p (1 + t)) v default ↔
      Formula.Realize (isNonzeroPPowerOfFree p (1 + t)) v from Iff.rfl,
    realize_isNonzeroPPowerOfFree hp t v, realize_isNonzeroPPowerOfFree hp (1 + t) v,
    map_add, map_one, mem_rigidO₁_iff, not_inSubgroup_iff]

/-- Parameter-free $\mathcal{L}_{\mathrm{ring}}$-formula encoding the rigid-subgroup set
$O_1((K^\times)^p) \cup O_2((K^\times)^p)$ in any field `K`. -/
noncomputable def pPowerRigidFormula (p : ℕ) : Language.ring.Formula (Fin 1) :=
  rigidO₁OfFree p (FreeCommRing.of 0) ⊔
    (isNonzeroPPowerOfFree p (FreeCommRing.of 0) ⊓
      Formula.iAlls (Fin 1)
        (rigidO₁OfFree p (FreeCommRing.of (Sum.inr 0)) ⟹
          rigidO₁OfFree p (FreeCommRing.of (Sum.inl 0) * FreeCommRing.of (Sum.inr 0))))

/-- Explicit realization of `ValuationSubring.pPowerRigidFormula` in any field `K`. -/
theorem realize_pPowerRigidFormula {K : Type u} [Field K] {p : ℕ} (hp : p ≠ 0) (x : K) :
    @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
      (pPowerRigidFormula p) ![x] ↔
      x ∈ rigidO₁ (pPowerSubgroup K p) ∪ rigidO₂ (pPowerSubgroup K p) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  simp only [pPowerRigidFormula, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_iAlls, BoundedFormula.realize_imp]
  change (Formula.Realize (rigidO₁OfFree p (FreeCommRing.of 0)) ![x] ∨
    (Formula.Realize (isNonzeroPPowerOfFree p (FreeCommRing.of 0)) ![x] ∧
      ∀ y : Fin 1 → K,
        Formula.Realize (rigidO₁OfFree p (FreeCommRing.of (Sum.inr 0))) (Sum.elim ![x] y) →
        Formula.Realize (rigidO₁OfFree p
          (FreeCommRing.of (Sum.inl 0) * FreeCommRing.of (Sum.inr 0))) (Sum.elim ![x] y))) ↔ _
  rw [realize_rigidO₁OfFree hp, realize_isNonzeroPPowerOfFree hp]
  simp only [realize_rigidO₁OfFree hp, map_mul, FreeCommRing.lift_of, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Set.mem_union, mem_rigidO₂_iff]
  constructor
  · rintro (h1 | ⟨hT, hall⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨hT, fun y hy ↦ hall ![y] hy⟩
  · rintro (h1 | ⟨hT, hall⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨hT, fun y hy ↦ hall (y 0) hy⟩

/-- The `p × p` left-multiplication matrix of `∑ j, c_j α^j` in `R[α]/(α^p - a)`. -/
def kummerNormMatrix {R : Type*} [CommRing R] (p : ℕ) (a : R) (c : Fin p → R) :
    Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i k ↦
    if h : (k : ℕ) ≤ (i : ℕ) then c ⟨(i : ℕ) - (k : ℕ), by omega⟩
    else a * c ⟨p + (i : ℕ) - (k : ℕ), by omega⟩

/-- Entry evaluation lemma for `ValuationSubring.kummerNormMatrix`. -/
@[simp]
theorem kummerNormMatrix_apply {R : Type*} [CommRing R] (p : ℕ) (a : R) (c : Fin p → R)
    (i k : Fin p) :
    kummerNormMatrix p a c i k =
      if h : (k : ℕ) ≤ (i : ℕ) then c ⟨(i : ℕ) - (k : ℕ), by omega⟩
      else a * c ⟨p + (i : ℕ) - (k : ℕ), by omega⟩ := by
  rfl

/-- The universal degree-`p` Kummer cyclic norm form polynomial in `FreeCommRing (Fin 2 ⊕ Fin p)`.
Here `Sum.inl 0` is the parameter `a`, `Sum.inl 1` is the target norm `x`, and `Sum.inr j` are the
`p` coordinate variables `c_j`. -/
noncomputable def kummerNormPoly (p : ℕ) : FreeCommRing (Fin 2 ⊕ Fin p) :=
  (kummerNormMatrix p (FreeCommRing.of (Sum.inl 0)) (fun j ↦ FreeCommRing.of (Sum.inr j))).det

/-- Parameter-free $\mathcal{L}_{\mathrm{ring}}$-formula `kummerNormFormula p` in two free
variables `(a, x)` expressing that `x` is a value of the Kummer cyclic norm form
$N_{K(\sqrt[p]{a})/K}(\sum_{j=0}^{p-1} c_j \alpha^j) = x$. -/
noncomputable def kummerNormFormula (p : ℕ) : Language.ring.Formula (Fin 2) :=
  Formula.iExs (Fin p)
    (Term.equal (FirstOrder.Ring.termOfFreeCommRing (kummerNormPoly p))
      (Term.var (Sum.inl 1)))

/-- Realization of `ValuationSubring.kummerNormFormula` in terms of the Kummer norm matrix. -/
theorem realize_kummerNormFormula {K : Type u} [Field K] (p : ℕ) (a x : K) :
    @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
      (kummerNormFormula p) ![a, x] ↔
      ∃ c : Fin p → K, (kummerNormMatrix p a c).det = x := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  simp only [kummerNormFormula, Formula.Realize, BoundedFormula.realize_iExs]
  refine exists_congr fun c ↦ ?_
  change Formula.Realize (Term.equal (FirstOrder.Ring.termOfFreeCommRing (kummerNormPoly p))
      (Term.var (Sum.inl 1))) (Sum.elim ![a, x] c) ↔ _
  simp only [Formula.realize_equal, Term.realize_var, FirstOrder.Ring.realize_termOfFreeCommRing,
    Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdet : FreeCommRing.lift (Sum.elim ![a, x] c) (kummerNormPoly p) =
      (kummerNormMatrix p a c).det := by
    rw [kummerNormPoly, RingHom.map_det]
    congr 1; ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, kummerNormMatrix_apply]
    split_ifs <;> simp
  rw [hdet]

/-- The determinant of `kummerNormMatrix p a c` equals the algebra norm of
`∑ j, c_j α^j` in `AdjoinRoot (X ^ p - C a)`. -/
theorem kummerNormMatrix_det_eq_algebraNorm {K : Type u} [Field K] {p : ℕ} (hp : 0 < p)
    (a : K) (c : Fin p → K) :
    (kummerNormMatrix p a c).det =
      Algebra.norm K (∑ j : Fin p,
        algebraMap K (AdjoinRoot (X ^ p - C a)) (c j) *
          (AdjoinRoot.root (X ^ p - C a)) ^ (j : ℕ)) := by
  let f : K[X] := X ^ p - C a
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C a hp.ne'
  have hdeg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C a
  let pb := AdjoinRoot.powerBasis' hf_mon
  let e : Fin p ≃ Fin pb.dim := finCongr (by rw [AdjoinRoot.powerBasis'_dim, hdeg])
  let b : Module.Basis (Fin p) K (AdjoinRoot f) := pb.basis.reindex e.symm
  let α : AdjoinRoot f := AdjoinRoot.root f
  let y : AdjoinRoot f := ∑ j : Fin p, algebraMap K (AdjoinRoot f) (c j) * α ^ (j : ℕ)
  have hb_apply : ∀ j : Fin p, b j = α ^ (j : ℕ) := fun j ↦ by
    simp [b, pb, e, α, AdjoinRoot.powerBasis'_gen]
  have hαp : α ^ p = algebraMap K (AdjoinRoot f) a := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  rw [Algebra.norm_eq_matrix_det b y]
  congr 1; ext i k
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb_apply k]
  have hmul : y * α ^ (k : ℕ) =
      ∑ j : Fin p,
        if h : (j : ℕ) + (k : ℕ) < p then
          c j • b ⟨(j : ℕ) + (k : ℕ), h⟩
        else
          (a * c j) • b ⟨(j : ℕ) + (k : ℕ) - p, by omega⟩ := by
    dsimp [y]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← pow_add]
    change algebraMap K (AdjoinRoot f) (c j) * α ^ ((j : ℕ) + (k : ℕ)) = _
    rw [← Algebra.smul_def]
    split_ifs with h
    · rw [hb_apply]
    · have hge : p ≤ (j : ℕ) + (k : ℕ) := not_lt.mp h
      rw [hb_apply]; dsimp only
      conv_lhs => rw [show (j : ℕ) + (k : ℕ) = p + ((j : ℕ) + (k : ℕ) - p) by omega]
      rw [pow_add, hαp, ← Algebra.smul_def, smul_smul, mul_comm]
  rw [hmul, map_sum]
  change kummerNormMatrix p a c i k =
    Finsupp.applyAddHom i (∑ x : Fin p, b.repr _)
  rw [map_sum]
  have hterm : ∀ j : Fin p,
      b.repr (if h : (j : ℕ) + (k : ℕ) < p then c j • b ⟨(j : ℕ) + (k : ℕ), h⟩
        else (a * c j) • b ⟨(j : ℕ) + (k : ℕ) - p, by omega⟩) i =
      if j = (if hk : (k : ℕ) ≤ (i : ℕ) then ⟨(i : ℕ) - (k : ℕ), by omega⟩
        else ⟨p + (i : ℕ) - (k : ℕ), by omega⟩) then kummerNormMatrix p a c i k else 0 := by
    intro j
    by_cases hk : (k : ℕ) ≤ (i : ℕ)
    · simp only [kummerNormMatrix_apply, hk, ↓reduceDIte]
      by_cases h1 : (j : ℕ) + (k : ℕ) < p
      · simp only [h1, ↓reduceDIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_apply, Fin.ext_iff]
        by_cases hj : (j : ℕ) = (i : ℕ) - (k : ℕ)
        · have hsum : (j : ℕ) + (k : ℕ) = (i : ℕ) := by omega
          simp only [hsum, ↓reduceIte, mul_one]
          simp only [hj, ↓reduceIte]
          exact congrArg c (Fin.ext hj)
        · have hsum : (j : ℕ) + (k : ℕ) ≠ (i : ℕ) := by omega
          simp only [hsum, hj, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceDIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_apply, Fin.ext_iff]
        have hj : (j : ℕ) ≠ (i : ℕ) - (k : ℕ) := by omega
        have hsum : (j : ℕ) + (k : ℕ) - p ≠ (i : ℕ) := by omega
        simp only [hsum, hj, ↓reduceIte, mul_zero]
    · simp only [kummerNormMatrix_apply, hk, ↓reduceDIte]
      by_cases h1 : (j : ℕ) + (k : ℕ) < p
      · simp only [h1, ↓reduceDIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_apply, Fin.ext_iff]
        have hj : (j : ℕ) ≠ p + (i : ℕ) - (k : ℕ) := by omega
        have hsum : (j : ℕ) + (k : ℕ) ≠ (i : ℕ) := by omega
        simp only [hsum, hj, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceDIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_apply, Fin.ext_iff]
        by_cases hj : (j : ℕ) = p + (i : ℕ) - (k : ℕ)
        · have hsum : (j : ℕ) + (k : ℕ) - p = (i : ℕ) := by omega
          simp only [hsum, ↓reduceIte, mul_one]
          simp only [hj, ↓reduceIte]
          exact congrArg (a * c ·) (Fin.ext hj)
        · have hsum : (j : ℕ) + (k : ℕ) - p ≠ (i : ℕ) := by omega
          simp only [hsum, hj, ↓reduceIte, mul_zero]
  simp only [Finsupp.applyAddHom_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Realization of `ValuationSubring.kummerNormFormula` as exact norm membership for
`AdjoinRoot (X ^ p - C a)` (in particular when `X ^ p - C a` is irreducible). -/
theorem realize_kummerNormFormula_iff_exists_norm {K : Type u} [Field K] {p : ℕ} (hp : 0 < p)
    (a x : K) :
    @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
      (kummerNormFormula p) ![a, x] ↔
      ∃ y : AdjoinRoot (X ^ p - C a), Algebra.norm K y = x := by
  rw [realize_kummerNormFormula]
  let f : K[X] := X ^ p - C a
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C a hp.ne'
  have hdeg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C a
  let pb := AdjoinRoot.powerBasis' hf_mon
  let e : Fin p ≃ Fin pb.dim := finCongr (by rw [AdjoinRoot.powerBasis'_dim, hdeg])
  let b : Module.Basis (Fin p) K (AdjoinRoot f) := pb.basis.reindex e.symm
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (kummerNormMatrix_det_eq_algebraNorm hp a c).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨fun j ↦ b.repr y j, ?_⟩
    rw [kummerNormMatrix_det_eq_algebraNorm hp a (fun j ↦ b.repr y j)]
    congr 1
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (b.sum_repr y)
    rw [Algebra.smul_def]
    simp only [b, pb, e, Module.Basis.reindex_apply, PowerBasis.coe_basis,
      AdjoinRoot.powerBasis'_gen, Equiv.symm_symm, finCongr_apply, Fin.val_cast]
    rfl

end Formulas

section UniformDefinability

private theorem isPrimitiveRoot_residue_local {K : Type u} [Field K] {A : ValuationSubring K}
    {p : ℕ} (hp : p.Prime) (hchar : (p : ResidueField A) ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (hζA : ζ ∈ A) :
    IsPrimitiveRoot (residue A ⟨ζ, hζA⟩) p := by
  have hpow1 : (residue A ⟨ζ, hζA⟩) ^ p = 1 := by
    rw [← map_pow, show (⟨ζ, hζA⟩ : A) ^ p = 1 from Subtype.ext (by simpa using hζ.pow_eq_one),
      map_one]
  refine (IsPrimitiveRoot.iff_def _ p).mpr ⟨hpow1, fun l hl ↦ ?_⟩
  by_contra hnd
  have h1 : (residue A ⟨ζ, hζA⟩) ^ Nat.gcd l p = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hl) (orderOf_dvd_of_pow_eq_one hpow1))
  rw [(hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one, pow_one] at h1
  exact residue_primitiveRoot_ne_one hp hchar hζ hζA h1

private theorem units_subset_pPowerSubgroup_of_isPHenselian {K : Type u} [Field K] {p : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (W : ValuationSubring K) (hW : W.IsPHenselian p)
    (hcharW : (p : ResidueField W) ≠ 0)
    (hresW : ¬ HasDegreePGaloisExt (ResidueField W) p) :
    ∀ u : Wˣ, ∃ v : Kˣ, (v : K) = ((u : W) : K) ∧ v ∈ pPowerSubgroup K p := by
  intro u
  have hζW : ζ ∈ W := primitiveRoot_mem_valuationSubring W hp hζ
  have hζ_res : IsPrimitiveRoot (residue W ⟨ζ, hζW⟩) p :=
    isPrimitiveRoot_residue_local hp hcharW hζ hζW
  have hres_ne : residue W (u : W) ≠ 0 := by
    intro h0
    have hmem : (u : W) ∈ maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).mp h0
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem u.isUnit
  have hres_pow : ∃ r : ResidueField W, r ^ p = residue W (u : W) := by
    by_contra hno; push Not at hno
    have _ : Fact (Irreducible (X ^ p - C (residue W (u : W)))) :=
      ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
    have ⟨hfin, hdim, hgal⟩ := isGalois_adjoinRoot_X_pow_sub_C hp hζ_res hno
    exact hresW ⟨AdjoinRoot (X ^ p - C (residue W (u : W))), inferInstance, inferInstance,
      hfin, hgal, hdim⟩
  obtain ⟨r, hr⟩ := hres_pow
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := W) r
  have hy_unit : IsUnit y := by
    by_contra hnot
    have h0 : residue W y = 0 := (IsLocalRing.residue_eq_zero_iff y).mpr
      ((IsLocalRing.mem_maximalIdeal y).mpr hnot)
    rw [hy] at h0; rw [h0, zero_pow hp.ne_zero] at hr; exact hres_ne hr.symm
  let w : W := (u : W) * ((hy_unit.unit⁻¹ : Wˣ) : W) ^ p
  have hw_sub : w - 1 ∈ maximalIdeal W := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    have hinv : residue W ((hy_unit.unit⁻¹ : Wˣ) : W) = r⁻¹ := by
      apply mul_left_cancel₀ (show r ≠
        0 from fun h0 ↦ hres_ne (by rw [← hr, h0, zero_pow hp.ne_zero]))
      rw [mul_inv_cancel₀ (fun h0 ↦ hres_ne (by rw [← hr, h0, zero_pow hp.ne_zero])), ← hy,
        ← map_mul, show y * ((hy_unit.unit⁻¹ : Wˣ) : W) = 1 from hy_unit.unit.mul_inv, map_one]
    simp only [w, map_mul, map_pow, hinv, inv_pow, hr,
      mul_inv_cancel₀ hres_ne]
  obtain ⟨s, hs⟩ := one_add_maximalIdeal_subset_pow_of_isPHenselian hp hW hcharW ⟨ζ, hζ⟩ hw_sub
  have hys_pow : ((y : K) * (s : K)) ^ p = ((u : W) : K) := by
    rw [mul_pow, show (s : K) ^ p = (w : K) from congrArg Subtype.val hs]
    have hmul : (y : K) * (((hy_unit.unit⁻¹ : Wˣ) : W) : K) = 1 :=
      congrArg Subtype.val hy_unit.unit.mul_inv
    simp only [w]
    calc (y : K) ^ p * (((u : W) : K) * (((hy_unit.unit⁻¹ : Wˣ) : W) : K) ^ p)
        = ((u : W) : K) * ((y : K) * (((hy_unit.unit⁻¹ : Wˣ) : W) : K)) ^ p := by
          rw [mul_pow]; ring
      _ = ((u : W) : K) := by rw [hmul, one_pow, mul_one]
  have hu0 : ((u : W) : K) ≠ 0 := fun h0 ↦
    hres_ne (by rw [show (u : W) = 0 from Subtype.ext h0, map_zero])
  have hys0 : (y : K) * (s : K) ≠ 0 := fun h0 ↦ hu0 (by rw [← hys_pow, h0, zero_pow hp.ne_zero])
  exact ⟨Units.mk0 _ hu0, rfl, ⟨Units.mk0 _ hys0, Units.ext hys_pow⟩⟩

private theorem not_hasDegreePGaloisExt_of_forall_pow {K : Type u} [Field K] {p : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hchar : (p : K) ≠ 0)
    (hpow : ∀ a : K, a ≠ 0 → ∃ z : K, z ^ p = a) : ¬ HasDegreePGaloisExt K p := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p : K) := ⟨hchar⟩
  rintro ⟨L, _, _, _, _, hdim⟩
  have hcard : Nat.card (L ≃ₐ[K] L) = p := (IsGalois.card_aut_eq_finrank K L).trans hdim
  have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  obtain ⟨a, β, hβp, hβ_top⟩ :=
    (PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq
      (K := K) (L := L) (n := p)
      ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩).mp ⟨inferInstance, inferInstance, hcyc, hdim.dvd⟩
  have hnotbot : ¬ K⟮β⟯ ≤ ⊥ := fun hle ↦ by
    rw [hβ_top] at hle
    have h1 := congrArg (fun E : IntermediateField K L ↦ Module.finrank K E)
      (le_antisymm hle bot_le)
    rw [(LinearEquiv.finrank_eq (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv).trans
      hdim, IntermediateField.finrank_bot] at h1
    exact hp.ne_one h1
  have hβ0 : β ≠ 0 := fun h0 ↦ hnotbot (IntermediateField.adjoin_simple_le_iff.mpr
    (h0 ▸ (⊥ : IntermediateField K L).zero_mem))
  have ha0 : a ≠ 0 := fun h0 ↦ pow_ne_zero p hβ0 (by rw [hβp, h0, map_zero])
  obtain ⟨z, hz⟩ := hpow a ha0
  have hz0 : z ≠ 0 := fun h0 ↦ ha0 (by rw [← hz, h0, zero_pow hp.ne_zero])
  obtain ⟨k, _, hk⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one
    (show (β * (algebraMap K L z)⁻¹) ^ p = 1 by
      rw [mul_pow, inv_pow, ← map_pow, hz, hβp,
        mul_inv_cancel₀ (by simpa [← hβp] using pow_ne_zero p hβ0)])
  exact hnotbot (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr
    ⟨ζ ^ k * z, by
      rw [map_mul, map_pow, hk, mul_assoc, inv_mul_cancel₀ (by simpa using hz0), mul_one]⟩))

private theorem cast_ne_zero_residueField_of_le {K : Type u} [Field K] {A W : ValuationSubring K}
    (hAW : A ≤ W) {p : ℕ} (hcharA : (p : ResidueField A) ≠ 0) : (p : ResidueField W) ≠ 0 := by
  intro h0
  let A0 : ValuationSubring (ResidueField W) := W.mapResidue A hAW
  have hA0_zero : (p : A0) = 0 := Subtype.ext (by simpa using h0)
  have hres0 : (p : ResidueField A0) = 0 := by
    rw [← map_natCast (residue A0), hA0_zero, map_zero]
  let e : ResidueField A0 ≃+* ResidueField A := (W.residueFieldComapResidueEquiv A0).symm.trans
    (ResidueField.mapEquiv (RingEquiv.subringCongr
      (congrArg ValuationSubring.toSubring (W.comapResidue_mapResidue A hAW))))
  exact hcharA (by rw [← map_natCast e, hres0, map_zero])

/-- **Uniform $\emptyset$-Definability of Canonical `p`-Henselian Valuations in the
`p`-Closed-Residue ($H_2$) Case**: for every prime `p`, every field `K` of characteristic `≠ p`
containing a primitive `p`-th root of unity `ζ`, and every `p`-Henselian valuation subring `A` of
`K` whose residue field has characteristic `≠ p` and admits no Galois extension of degree `p`,
there exists a canonical `p`-Henselian valuation subring `V ≥ A` uniformly $\emptyset$-defined in
$\mathcal{L}_{\mathrm{ring}}$ by `pPowerRigidFormula p`. -/
theorem exists_isCanonicalPHenselian_zeroDefined_of_pClosedResidue {K : Type u} [Field K]
    {p : ℕ} (hp : p.Prime) (ζ : K) (hζ : IsPrimitiveRoot ζ p)
    (A : ValuationSubring K) (hA : A.IsPHenselian p)
    (hcharA : (p : ResidueField A) ≠ 0)
    (hres : ¬ HasDegreePGaloisExt (ResidueField A) p) :
    ∃ V : ValuationSubring K, A ≤ V ∧ V.IsCanonicalPHenselian p ∧
      (∀ x : K, x ∈ V ↔
        @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
          (pPowerRigidFormula p) ![x]) ∧
      V.IsZeroDefinable := by
  have hA_units := units_subset_pPowerSubgroup_of_isPHenselian hp hζ A hA hcharA hres
  let V : ValuationSubring K := ofValuationUnitsSubset (pPowerSubgroup K p) A hA_units
  have hAV : A ≤ V := le_ofValuationUnitsSubset (pPowerSubgroup K p) A hA_units
  have hV_p : V.IsPHenselian p := isPHenselian_of_le_of_isPHenselian hAV hA
  have hV_def : ∀ x : K, x ∈ V ↔
      @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (pPowerRigidFormula p) ![x] := fun x ↦
    (realize_pPowerRigidFormula hp.ne_zero x).symm
  refine ⟨V, hAV, ⟨hV_p, fun U hU ↦ ?_, fun hK _ hVtop ↦ ?_⟩, hV_def,
    ⟨pPowerRigidFormula p, hV_def⟩⟩
  · by_cases hsup : HasDegreePGaloisExt (ResidueField (V ⊔ U : ValuationSubring K)) p
    · exact comparable_of_isPHenselian_of_hasDegreePGaloisExt_residueField hp hV_p hU hsup
    · right
      let W : ValuationSubring K := V ⊔ U
      have hAW : A ≤ W := hAV.trans le_sup_left
      have hW_p : W.IsPHenselian p := isPHenselian_of_le_of_isPHenselian le_sup_left hV_p
      have hW_units := units_subset_pPowerSubgroup_of_isPHenselian hp hζ W hW_p
        (cast_ne_zero_residueField_of_le hAW hcharA) hsup
      have hWV : W ≤ V := subset_rigidO₁_union_rigidO₂_of_units_subset W hW_units
      exact le_sup_right.trans hWV
  · have hcharK : (p : K) ≠ 0 := fun h0 ↦ hcharA (by
      have hA0 : (p : A) = 0 := Subtype.ext (by simpa using h0)
      rw [← map_natCast (residue A), hA0, map_zero])
    refine not_hasDegreePGaloisExt_of_forall_pow hp hζ hcharK (fun a ha0 ↦ ?_) hK
    have haV : a ∈ V := hVtop.symm ▸ trivial
    have hainvV : a⁻¹ ∈ V := hVtop.symm ▸ trivial
    let uV : Vˣ := ⟨⟨a, haV⟩, ⟨a⁻¹, hainvV⟩,
      Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩
    obtain ⟨v, hv, ⟨z, hz⟩⟩ := units_subset_ofRigidSubgroup _ _ _ _ uV
    dsimp [powMonoidHom] at hz
    exact ⟨(z : K), by rw [← Units.val_pow_eq_pow_val, hz, hv]⟩

end UniformDefinability

section Witnesses

private theorem hahnSeries_order_pow {R : Type*} [Field R] {z : HahnSeries ℤ R} (hz : z ≠ 0) :
    ∀ n : ℕ, (z ^ n).order = n • z.order
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero n hz) hz, hahnSeries_order_pow hz n,
      add_nsmul, one_nsmul]

private theorem exists_isPrimitiveRoot_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} (hp : p.Prime) (hchar : (p : K) ≠ 0) : ∃ ζ : K, IsPrimitiveRoot ζ p := by
  let g : K[X] := ∑ i ∈ Finset.range p, X ^ i
  have hcoeff : g.coeff (p - 1) = 1 := by
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.sub_lt hp.pos one_pos, ite_true]
  have hdeg_pos : 0 < g.natDegree := lt_of_lt_of_le (Nat.sub_pos_of_lt hp.one_lt)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg_pos)]
    exact_mod_cast hdeg_pos.ne')
  have hsum0 : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    have h1 : Polynomial.evalRingHom ζ g = 0 := hζ_root
    simpa only [g, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X] using h1
  have hpow1 : ζ ^ p = 1 := sub_eq_zero.mp (by rw [← geom_sum_mul, hsum0, zero_mul])
  have hne1 : ζ ≠ 1 := fun h1 ↦ hchar (by simpa [h1] using hsum0)
  refine ⟨ζ, (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hpow1, fun l hl ↦ ?_⟩⟩
  by_contra hnd
  have h1 : ζ ^ Nat.gcd l p = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hl) (orderOf_dvd_of_pow_eq_one hpow1))
  rw [(hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one, pow_one] at h1
  exact hne1 h1

/-- Positive witness: on the Hahn series field `HahnSeries ℤ (AlgebraicClosure ℚ)`, for every prime
`p`, `pPowerRigidFormula p` uniformly $\emptyset$-defines the nontrivial canonical `p`-Henselian
Hahn valuation subring. -/
theorem pPowerRigidFormula_defines_hahnSeries_algClosure_rat {p : ℕ} (hp : p.Prime) :
    let K := HahnSeries ℤ (AlgebraicClosure ℚ)
    let V := (HahnSeries.valuation ℤ (AlgebraicClosure ℚ)).valuationSubring
    V ≠ ⊤ ∧ V.IsCanonicalPHenselian p ∧
      (∀ x : K, x ∈ V ↔
        @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
          (pPowerRigidFormula p) ![x]) ∧
      V.IsZeroDefinable := by
  dsimp only
  let K := HahnSeries ℤ (AlgebraicClosure ℚ)
  let V := (HahnSeries.valuation ℤ (AlgebraicClosure ℚ)).valuationSubring
  have hV_ne : V ≠ ⊤ := HahnSeries.ne_top_valuationSubring_of_nontrivial ℤ (AlgebraicClosure ℚ)
  have hp_ne_alg : (p : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := AlgebraicClosure ℚ) hp hp_ne_alg
  have hζ : IsPrimitiveRoot (HahnSeries.C ζ₀ : K) p :=
    hζ₀.map_of_injective HahnSeries.C_injective
  have hV_p : V.IsPHenselian p := by
    refine isPHenselian_of_one_add_maximalIdeal_subset_pow hp ⟨HahnSeries.C ζ₀, hζ⟩ fun u hu ↦ ?_
    have hlt : 0 < ((u : K) - 1).orderTop := by
      have hnotu : ¬ IsUnit (u - 1) := (IsLocalRing.mem_maximalIdeal _).mp hu
      have hmem : (u : K) - 1 ∈ V := (u - 1).2
      have hge : 0 ≤ ((u : K) - 1).orderTop :=
        (HahnSeries.mem_valuation_valuationSubring_iff _).mp hmem
      refine lt_of_le_of_ne hge fun h0 ↦ hnotu ?_
      have hne0 : (u : K) - 1 ≠ 0 := fun hz ↦ by simp [hz] at h0
      have hinv : ((u : K) - 1)⁻¹ ∈ V := by
        rw [HahnSeries.mem_valuation_valuationSubring_iff]
        have hord : ((u : K) - 1).order = 0 := by
          have := HahnSeries.order_eq_orderTop_of_ne_zero hne0
          rw [← h0] at this; exact WithTop.coe_injective this
        have hinv_ord : (((u : K) - 1)⁻¹).order = 0 := by
          have h1 := HahnSeries.order_mul hne0 (inv_ne_zero hne0)
          rw [mul_inv_cancel₀ hne0, HahnSeries.order_one, hord, zero_add] at h1
          exact h1.symm
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hne0), hinv_ord]; exact le_rfl
      exact isUnit_iff_exists_inv.mpr ⟨⟨((u : K) - 1)⁻¹, hinv⟩,
        Subtype.ext (mul_inv_cancel₀ hne0)⟩
    obtain ⟨v, ⟨hv_pow, _⟩, _⟩ := HahnSeries.existsUnique_pow_eq_of_orderTop_sub_one_pos
      (isUnit_iff_ne_zero.mpr hp_ne_alg) hlt
    exact ⟨⟨v, mem_of_pow_mem_valuationSubring hp.ne_zero (hv_pow.symm ▸ u.2)⟩,
      Subtype.ext hv_pow⟩
  let eRes : ResidueField V ≃+* AlgebraicClosure ℚ :=
    HahnSeries.residueFieldValuationSubringEquiv ℤ (AlgebraicClosure ℚ)
  have hcharV : (p : ResidueField V) ≠ 0 := fun h0 ↦
    hp_ne_alg (by rw [← map_natCast eRes, h0, map_zero])
  have hres_no : ¬ HasDegreePGaloisExt (ResidueField V) p :=
    not_hasDegreePGaloisExt_of_forall_pow hp (hζ₀.map_of_injective eRes.symm.injective) hcharV
      fun a _ ↦ by
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eRes a) hp.pos
        exact ⟨eRes.symm z, by rw [← map_pow, hz, eRes.symm_apply_apply]⟩
  obtain ⟨W, hVW, hW_can, hW_def, hW_zero⟩ :=
    exists_isCanonicalPHenselian_zeroDefined_of_pClosedResidue hp (HahnSeries.C ζ₀) hζ
      V hV_p hcharV hres_no
  have hVW_eq : V = W := by
    refine le_antisymm hVW fun x hxW ↦ ?_
    by_contra hxV
    have hx0 : x ≠ 0 := fun h0 ↦ hxV (h0 ▸ V.zero_mem)
    have hord_neg : x.order < 0 := by
      by_contra hge
      exact hxV ((HahnSeries.mem_valuation_valuationSubring_iff x).mpr (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0]
        exact WithTop.coe_le_coe.mpr (not_lt.mp hge)))
    have hW_mem := (hW_def x).mp hxW
    rw [realize_pPowerRigidFormula hp.ne_zero] at hW_mem
    have hV_units := units_subset_pPowerSubgroup_of_isPHenselian hp hζ V hV_p hcharV hres_no
    rcases hW_mem with hx1 | hx2
    · have hlt := ((mem_rigidO₁_iff_of_units_subset V hV_units).mp hx1).1
      exact hxV ((V.valuation_le_one_iff x).mp hlt.le)
    · let t : K := HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure ℚ)
      have ht0 : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
      have ht_ord : t.order = 1 := HahnSeries.order_single one_ne_zero
      have ht_notT : ¬ inSubgroup (pPowerSubgroup K p) t := by
        rintro ⟨u, hu, ⟨z, hz⟩⟩
        dsimp [powMonoidHom] at hz
        have hz_pow : (z : K) ^ p = t := by rw [← Units.val_pow_eq_pow_val, hz, hu]
        have hord_eq : p • (z : K).order = t.order := by
          rw [← hz_pow, hahnSeries_order_pow z.ne_zero p]
        rw [ht_ord, nsmul_eq_mul] at hord_eq
        have h1 : (p : ℤ) ∣ 1 := ⟨(z : K).order, hord_eq.symm⟩
        have h2 := Int.isUnit_iff.mp (isUnit_of_dvd_one h1)
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        omega
      have ht_lt : V.valuation t < 1 := by
        have htV : t ∈ V := (HahnSeries.mem_valuation_valuationSubring_iff t).mpr (by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht0, ht_ord]
          exact WithTop.coe_le_coe.mpr (by omega))
        refine lt_of_le_of_ne ((V.valuation_le_one_iff t).mpr htV) fun h1 ↦ ht_notT ?_
        have htinvV : t⁻¹ ∈ V := (V.valuation_le_one_iff _).mp (by rw [map_inv₀, h1, inv_one])
        exact hV_units ⟨⟨t, htV⟩, ⟨t⁻¹, htinvV⟩, Subtype.ext (mul_inv_cancel₀ ht0),
          Subtype.ext (inv_mul_cancel₀ ht0)⟩
      have ht1 : t ∈ rigidO₁ (pPowerSubgroup K p) :=
        (mem_rigidO₁_iff_of_units_subset V hV_units).mpr ⟨ht_lt, ht_notT⟩
      have hxt1 : x * t ∈ rigidO₁ (pPowerSubgroup K p) := hx2.2 t ht1
      have hxt_lt : V.valuation (x * t) < 1 :=
        ((mem_rigidO₁_iff_of_units_subset V hV_units).mp hxt1).1
      have hxtV : x * t ∈ V := (V.valuation_le_one_iff _).mp hxt_lt.le
      have hxt0 : x * t ≠ 0 := mul_ne_zero hx0 ht0
      have hxt_ord_nonneg : 0 ≤ (x * t).order := by
        have h := (HahnSeries.mem_valuation_valuationSubring_iff (x * t)).mp hxtV
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hxt0] at h
        exact WithTop.coe_le_coe.mp h
      have hord_add : (x * t).order = x.order + 1 := by
        rw [HahnSeries.order_mul hx0 ht0, ht_ord]
      obtain ⟨u, hu, ⟨z, hz⟩⟩ := hx2.1
      dsimp [powMonoidHom] at hz
      have hz_pow : (z : K) ^ p = x := by rw [← Units.val_pow_eq_pow_val, hz, hu]
      have hx_ord_eq : p • (z : K).order = x.order := by
        rw [← hz_pow, hahnSeries_order_pow z.ne_zero p]
      rw [nsmul_eq_mul] at hx_ord_eq
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have hz_neg : (z : K).order ≤ -1 := by nlinarith
      nlinarith
  change V ≠ ⊤ ∧ V.IsCanonicalPHenselian p ∧
    (∀ x : K, x ∈ V ↔
      @Formula.Realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (pPowerRigidFormula p) ![x]) ∧ V.IsZeroDefinable
  rw [hVW_eq]
  exact ⟨hVW_eq ▸ hV_ne, hW_can, hW_def, hW_zero⟩

/-- Positive witness: on `AlgebraicClosure ℚ`, for every prime `p`, `pPowerRigidFormula p`
uniformly $\emptyset$-defines the trivial canonical `p`-Henselian valuation subring `⊤`. -/
theorem pPowerRigidFormula_defines_top_algClosure_rat {p : ℕ} (hp : p.Prime) :
    (⊤ : ValuationSubring (AlgebraicClosure ℚ)).IsCanonicalPHenselian p ∧
      (∀ x : AlgebraicClosure ℚ, x ∈ (⊤ : ValuationSubring (AlgebraicClosure ℚ)) ↔
        @Formula.Realize Language.ring (AlgebraicClosure ℚ)
          (FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure ℚ)).toStructure _
          (pPowerRigidFormula p) ![x]) := by
  have hp_ne : (p : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := AlgebraicClosure ℚ) hp hp_ne
  have hno : ¬ HasDegreePGaloisExt (AlgebraicClosure ℚ) p :=
    not_hasDegreePGaloisExt_of_forall_pow hp hζ₀ hp_ne
      (fun a _ ↦ IsAlgClosed.exists_pow_nat_eq a hp.pos)
  refine ⟨isCanonicalPHenselian_top_of_not_hasDegreePGaloisExt hno, fun x ↦ ?_⟩
  rw [realize_pPowerRigidFormula hp.ne_zero]
  simp only [ValuationSubring.mem_top, true_iff]
  by_cases hx0 : x = 0
  · subst hx0; exact Or.inl (zero_mem_rigidO₁ (pPowerSubgroup (AlgebraicClosure ℚ) p))
  · right
    have hall : ∀ y : AlgebraicClosure ℚ, y ≠ 0 → inSubgroup (pPowerSubgroup _ p) y :=
      fun y hy0 ↦ by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hp.pos
      have hz0 : z ≠ 0 := fun h0 ↦ hy0 (by rw [← hz, h0, zero_pow hp.ne_zero])
      exact ⟨Units.mk0 y hy0, rfl, ⟨Units.mk0 z hz0, Units.ext hz⟩⟩
    refine ⟨hall x hx0, fun y hy ↦ ?_⟩
    have hy0 : y = 0 := by
      by_contra hne; exact not_inSubgroup_iff.mpr hy.1 (hall y hne)
    subst hy0; rw [mul_zero]; exact zero_mem_rigidO₁ (pPowerSubgroup (AlgebraicClosure ℚ) p)

/-- Negative / sharpness witness for the rigid-subgroup hypothesis: in `ZMod 5`, the index-`2`
square subgroup `T = ((ZMod 5)ˣ)^2 = {1, -1}` satisfies `IsRigidSubgroup T`, yet `3 ∈ rigidO₁ T`
while `-3 ∉ rigidO₁ T ∪ rigidO₂ T`, showing that `IsRigidSubgroup T` alone does not make
`O₁(T) ∪ O₂(T)` a valuation subring without excluding the index-`2` exception. -/
theorem isRigidSubgroup_zmodFive_squares_and_not_closed_neg :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let T := pPowerSubgroup (ZMod 5) 2
    IsRigidSubgroup T ∧ (3 : ZMod 5) ∈ rigidO₁ T ∧
      (-3 : ZMod 5) ∉ rigidO₁ T ∪ rigidO₂ T := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  let T := pPowerSubgroup (ZMod 5) 2
  have hsq_iff : ∀ u : (ZMod 5)ˣ, u ∈ T ↔ u = 1 ∨ u = -1 := fun u ↦ by
    constructor
    · rintro ⟨z, rfl⟩; fin_cases z <;> decide
    · rintro (rfl | rfl)
      · exact ⟨1, by decide⟩
      · exact ⟨Units.mk0 (2 : ZMod 5) (by decide), by decide⟩
  refine ⟨⟨(hsq_iff (-1)).mpr (Or.inr rfl), fun x hx h1x ↦ ?_⟩, ?_, ?_⟩
  · have hx_ne : x ≠ 1 ∧ x ≠ -1 := ⟨fun h ↦ hx ((hsq_iff x).mpr (Or.inl h)),
      fun h ↦ hx ((hsq_iff x).mpr (Or.inr h))⟩
    refine ⟨Units.mk0 (1 + (x : ZMod 5)) h1x, rfl, ?_⟩
    rw [hsq_iff, hsq_iff]
    fin_cases x
    · exact absurd rfl hx_ne.1
    · right; right; apply Units.ext; change (1 + 2 : ZMod 5) * 3 = -1; decide
    · left; right; apply Units.ext; change (1 + 3 : ZMod 5) = -1; decide
    · exact absurd rfl hx_ne.2
  · refine ⟨fun u hu huT ↦ ?_, ⟨-1, by decide, (hsq_iff (-1)).mpr (Or.inr rfl)⟩⟩
    rcases (hsq_iff u).mp huT with rfl | rfl <;> exact absurd hu (by decide)
  · rintro (h1 | h2)
    · obtain ⟨_, u, hu, huT⟩ := h1
      rcases (hsq_iff u).mp huT with rfl | rfl <;> exact absurd hu (by decide)
    · obtain ⟨⟨u, hu, huT⟩, _⟩ := h2
      rcases (hsq_iff u).mp huT with rfl | rfl <;> exact absurd hu (by decide)

end Witnesses

end PaperLib.ValuationSubring
