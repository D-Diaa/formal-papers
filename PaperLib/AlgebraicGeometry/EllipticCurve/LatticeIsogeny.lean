/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.RealWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Complex Lattice Isogenies, Conjugation, and Complex Multiplication

This module develops the theory of self-conjugate lattices, isogeny subgroups, endomorphism rings,
complex multiplication (CM), and real Weierstrass coordinates for complex period lattices
represented by `PeriodPair`, building on the complex-conjugation API (`PeriodPair.conj`) from
`PaperLib.Analysis.SpecialFunctions.RealWeierstrass`.

## Main definitions
- `PeriodPair.IsSelfConjugate`: predicate expressing `L.conj.lattice = L.lattice`.
- `PeriodPair.isogAddSubgroup`: additive subgroup of complex multipliers sending `L₁` into `L₂`.
- `PeriodPair.IsIsogenous`: existence of a nonzero multiplier in `isogAddSubgroup L₁ L₂`.
- `PeriodPair.endSubring`: endomorphism subring of `L` in `ℂ`.
- `PeriodPair.IsCM`: existence of a non-integer endomorphism of `L`.
- `PeriodPair.realWeierstrassP`: real coordinate map
  `(x, y) ↦ (Re ℘[L](x + iy), Im ℘[L](x + iy))`.

## Main results
- `PeriodPair.lattice_conj`, `PeriodPair.conj_smul`: lattice-map and rescaling compatibility for
  complex conjugation of period pairs.
- `PeriodPair.IsSelfConjugate.weierstrassCurve_j_im`: self-conjugate lattices have real
  `j`-invariant.
- `PeriodPair.equivalence_isIsogenous`: isogeny is an equivalence relation on `PeriodPair`.
- `PeriodPair.finrank_isogAddSubgroup_le_two`: `isogAddSubgroup L₁ L₂` is a free `ℤ`-module of rank
  at most `2`.
- `PeriodPair.exists_quadratic_eq_zero_of_mem_endSubring`: every endomorphism satisfies a monic
  quadratic equation over `ℤ`.
- `PeriodPair.isCM_iff_finrank_eq_two`, `PeriodPair.isCM_iff_finrank_endSubring_eq_two`,
  `PeriodPair.IsIsogenous.isCM_iff`, `PeriodPair.IsCM.isIsogenous_conj`: rank characterizations,
  isogeny invariance, and conjugate isogeny for CM lattices.
- `PeriodPair.exists_cyclic_generator_isogAddSubgroup_of_not_isCM`: for a non-CM lattice `L₁`
  isogenous to `L₂`, `isogAddSubgroup L₁ L₂` is infinite cyclic.
- `PeriodPair.realWeierstrassP_baseChange`: base-change compatibility between `realWeierstrassP`,
  `℘[L]`, and `℘[L.conj]`.
- `PeriodPair.exists_selfConjugate_not_isCM`, `PeriodPair.exists_not_isCM_not_isIsogenous_conj`:
  examples separating CM self-conjugate lattices, non-CM self-conjugate lattices, and non-CM
  lattices not isogenous to their conjugates.
-/

public section

open Module UpperHalfPlane

noncomputable section

namespace PeriodPair

/-! ### Complex conjugation of period pairs -/

/-- The lattice of `L.conj` is the image of `L.lattice` under complex conjugation. -/
theorem lattice_conj (L : PeriodPair) :
    L.conj.lattice = L.lattice.map (Complex.conjAe.toLinearMap.restrictScalars ℤ) := by
  simp [lattice, Submodule.map_span]

/-- Conjugate lattices coincide whenever the original lattices coincide. -/
theorem lattice_conj_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.conj.lattice = L'.conj.lattice := by
  rw [lattice_conj, lattice_conj, h]

@[simp]
theorem conj_smul (c : ℂˣ) (L : PeriodPair) : (c • L).conj = star c • L.conj := by
  ext <;> simp

/-! ### Self-conjugate lattices -/

/-- A period pair is self-conjugate when its lattice is stable under complex conjugation. -/
def IsSelfConjugate (L : PeriodPair) : Prop :=
  L.conj.lattice = L.lattice

/-- Unfolding lemma for `PeriodPair.IsSelfConjugate`. -/
theorem isSelfConjugate_def (L : PeriodPair) :
    L.IsSelfConjugate ↔ L.conj.lattice = L.lattice := Iff.rfl

/-- A period pair is self-conjugate iff its lattice is closed under complex conjugation. -/
theorem isSelfConjugate_iff (L : PeriodPair) :
    L.IsSelfConjugate ↔ ∀ z : ℂ, z ∈ L.lattice → star z ∈ L.lattice := by
  rw [isSelfConjugate_def, SetLike.ext_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z ↦ ?_⟩
  · simpa [Complex.star_def] using (L.mem_conj_lattice_iff).mp ((h z).mpr hz)
  · rw [mem_conj_lattice_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by simpa [Complex.star_def] using h z hz⟩
    simpa [Complex.star_def] using h (star z) (by simpa [Complex.star_def] using hz)

/-- The Eisenstein invariant `g₂` of a self-conjugate lattice is real. -/
theorem IsSelfConjugate.g₂_im {L : PeriodPair} (h : L.IsSelfConjugate) : L.g₂.im = 0 := by
  have hg := (g₂_eq_and_g₃_eq_of_lattice_eq h).1
  rw [conj_g₂] at hg
  exact Complex.conj_eq_iff_im.mp hg

/-- The Eisenstein invariant `g₃` of a self-conjugate lattice is real. -/
theorem IsSelfConjugate.g₃_im {L : PeriodPair} (h : L.IsSelfConjugate) : L.g₃.im = 0 := by
  have hg := (g₂_eq_and_g₃_eq_of_lattice_eq h).2
  rw [conj_g₃] at hg
  exact Complex.conj_eq_iff_im.mp hg

/-- The `j`-invariant of a self-conjugate lattice is real. -/
theorem IsSelfConjugate.weierstrassCurve_j_im {L : PeriodPair} (h : L.IsSelfConjugate) :
    L.weierstrassCurve.j.im = 0 := by
  have hg := g₂_eq_and_g₃_eq_of_lattice_eq h
  rw [conj_g₂, conj_g₃] at hg
  apply Complex.conj_eq_iff_im.mp
  rw [weierstrassCurve_j]
  simp only [map_div₀, map_mul, map_sub, map_pow, map_ofNat]
  rw [hg.1, hg.2]

/-- Any purely imaginary point `τ ∈ ℍ` yields a self-conjugate period pair. -/
theorem isSelfConjugate_periodPair_of_re_eq_zero {τ : ℍ} (h : (τ : ℂ).re = 0) :
    τ.periodPair.IsSelfConjugate := by
  have hstar : star (τ : ℂ) = -(τ : ℂ) := by
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re, Complex.neg_re, h, neg_zero]
    · simp
  rw [isSelfConjugate_iff]
  intro z hz
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one, star_add, star_mul', star_intCast, hstar]
  have hmem := intCast_mul_add_intCast_mem_lattice_periodPair τ (-m) n
  simpa [mul_comm, neg_mul] using hmem

/-- The square lattice `ℤ i + ℤ` is self-conjugate. -/
theorem isSelfConjugate_periodPair_I : UpperHalfPlane.I.periodPair.IsSelfConjugate :=
  isSelfConjugate_periodPair_of_re_eq_zero rfl

/-! ### Lattice isogeny subgroups and isogeny equivalence -/

/-- The additive subgroup of complex multipliers mapping `L₁.lattice` into `L₂.lattice`. -/
def isogAddSubgroup (L₁ L₂ : PeriodPair) : AddSubgroup ℂ where
  carrier := {α : ℂ | ∀ z ∈ L₁.lattice, α * z ∈ L₂.lattice}
  add_mem' {α β} hα hβ z hz := by
    rw [add_mul]
    exact add_mem (hα z hz) (hβ z hz)
  zero_mem' z _ := by
    simp
  neg_mem' {α} hα z hz := by
    rw [neg_mul]
    exact neg_mem (hα z hz)

/-- Unfolding lemma for `PeriodPair.isogAddSubgroup`. -/
theorem isogAddSubgroup_def (L₁ L₂ : PeriodPair) :
    (isogAddSubgroup L₁ L₂ : Set ℂ) = {α : ℂ | ∀ z ∈ L₁.lattice, α * z ∈ L₂.lattice} := by
  ext α
  rfl

/-- Membership characterization for `PeriodPair.isogAddSubgroup`. -/
theorem mem_isogAddSubgroup_iff {L₁ L₂ : PeriodPair} {α : ℂ} :
    α ∈ isogAddSubgroup L₁ L₂ ↔ ∀ z ∈ L₁.lattice, α * z ∈ L₂.lattice := Iff.rfl

/-- A complex number lies in `isogAddSubgroup L₁ L₂` iff it sends both generators of `L₁` into
`L₂.lattice`. -/
theorem mem_isogAddSubgroup_iff_generators {L₁ L₂ : PeriodPair} {α : ℂ} :
    α ∈ isogAddSubgroup L₁ L₂ ↔ α * L₁.ω₁ ∈ L₂.lattice ∧ α * L₁.ω₂ ∈ L₂.lattice := by
  refine ⟨fun h ↦ ⟨h L₁.ω₁ L₁.ω₁_mem_lattice, h L₁.ω₂ L₁.ω₂_mem_lattice⟩, fun ⟨h₁, h₂⟩ z hz ↦ ?_⟩
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  have hmul : α * ((m : ℂ) * L₁.ω₁ + (n : ℂ) * L₁.ω₂) =
      m • (α * L₁.ω₁) + n • (α * L₁.ω₂) := by
    simp only [zsmul_eq_mul]
    ring
  rw [hmul]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

/-- `isogAddSubgroup L₁ L₂` depends only on the underlying lattices of `L₁` and `L₂`. -/
theorem isogAddSubgroup_eq_of_lattice_eq {L₁ L₁' L₂ L₂' : PeriodPair}
    (h₁ : L₁.lattice = L₁'.lattice) (h₂ : L₂.lattice = L₂'.lattice) :
    isogAddSubgroup L₁ L₂ = isogAddSubgroup L₁' L₂' := by
  ext α
  simp [mem_isogAddSubgroup_iff, h₁, h₂]

theorem mem_isogAddSubgroup_smul_left {c : ℂˣ} {L₁ L₂ : PeriodPair} {α : ℂ} :
    α ∈ isogAddSubgroup (c • L₁) L₂ ↔ α * c ∈ isogAddSubgroup L₁ L₂ := by
  simp only [mem_isogAddSubgroup_iff_generators, smul_ω₁, smul_ω₂, mul_assoc]

theorem mem_isogAddSubgroup_smul_right {c : ℂˣ} {L₁ L₂ : PeriodPair} {α : ℂ} :
    α ∈ isogAddSubgroup L₁ (c • L₂) ↔ (c : ℂ)⁻¹ * α ∈ isogAddSubgroup L₁ L₂ := by
  simp only [mem_isogAddSubgroup_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz' := h z hz
    rw [← mul_mem_lattice_smul_iff (c := c)]
    simpa [mul_assoc, Units.mul_inv_cancel_left] using hz'
  · have hz' := h z hz
    rw [← mul_mem_lattice_smul_iff (c := c)] at hz'
    simpa [mul_assoc, Units.mul_inv_cancel_left] using hz'

theorem mem_isogAddSubgroup_conj_iff {L₁ L₂ : PeriodPair} {α : ℂ} :
    α ∈ isogAddSubgroup L₁.conj L₂.conj ↔ star α ∈ isogAddSubgroup L₁ L₂ := by
  simp only [mem_isogAddSubgroup_iff_generators, conj_ω₁, conj_ω₂, mem_conj_lattice_iff,
    ← Complex.star_def, star_mul', star_star, mul_comm]

/-- Complex conjugation maps `isogAddSubgroup L₁ L₂` onto `isogAddSubgroup L₁.conj L₂.conj`. -/
theorem isogAddSubgroup_conj (L₁ L₂ : PeriodPair) :
    isogAddSubgroup L₁.conj L₂.conj =
      (isogAddSubgroup L₁ L₂).map (starRingEnd ℂ).toAddMonoidHom := by
  ext α
  rw [AddSubgroup.mem_map, mem_isogAddSubgroup_conj_iff]
  refine ⟨fun h ↦ ⟨star α, h, by simp⟩, ?_⟩
  rintro ⟨β, hβ, rfl⟩
  simpa using hβ

/-- Every nonzero isogeny `α : L₁ → L₂` admits a dual isogeny of the form `D * α⁻¹ : L₂ → L₁`
for a nonzero integer `D` (the determinant of the action on period bases). -/
theorem exists_int_ne_zero_mul_inv_mem_isogAddSubgroup {L₁ L₂ : PeriodPair} {α : ℂ}
    (hα0 : α ≠ 0) (hα : α ∈ isogAddSubgroup L₁ L₂) :
    ∃ D : ℤ, D ≠ 0 ∧ (D : ℂ) * α⁻¹ ∈ isogAddSubgroup L₂ L₁ := by
  obtain ⟨h₁, h₂⟩ := mem_isogAddSubgroup_iff_generators.mp hα
  obtain ⟨a, b, hab⟩ := mem_lattice.mp h₁
  obtain ⟨c, d, hcd⟩ := mem_lattice.mp h₂
  set D : ℤ := a * d - b * c
  have hD₁ : (D : ℂ) * L₂.ω₁ = α * ((d : ℂ) * L₁.ω₁ - (b : ℂ) * L₁.ω₂) := by
    push_cast [D]
    linear_combination (d : ℂ) * hab - (b : ℂ) * hcd
  have hD₂ : (D : ℂ) * L₂.ω₂ = α * (-(c : ℂ) * L₁.ω₁ + (a : ℂ) * L₁.ω₂) := by
    push_cast [D]
    linear_combination -(c : ℂ) * hab + (a : ℂ) * hcd
  have hD0 : D ≠ 0 := by
    intro hD
    have hD_c : (D : ℂ) = 0 := by exact_mod_cast hD
    have hlin₁ : (d : ℝ) • L₁.ω₁ + (-b : ℝ) • L₁.ω₂ = 0 := by
      have h0 : (d : ℂ) * L₁.ω₁ - (b : ℂ) * L₁.ω₂ = 0 :=
        mul_left_cancel₀ hα0 (by rw [← hD₁, hD_c, zero_mul, mul_zero])
      simpa [Complex.real_smul, sub_eq_add_neg] using h0
    have hlin₂ : (-c : ℝ) • L₁.ω₁ + (a : ℝ) • L₁.ω₂ = 0 := by
      have h0 : -(c : ℂ) * L₁.ω₁ + (a : ℂ) * L₁.ω₂ = 0 :=
        mul_left_cancel₀ hα0 (by rw [← hD₂, hD_c, zero_mul, mul_zero])
      simpa [Complex.real_smul] using h0
    have hdb := LinearIndependent.pair_iff.mp L₁.indep d (-b) hlin₁
    have hca := LinearIndependent.pair_iff.mp L₁.indep (-c) a hlin₂
    have ha : a = 0 := by exact_mod_cast hca.2
    have hb : b = 0 := by exact_mod_cast neg_eq_zero.mp hdb.2
    rw [ha, hb] at hab
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    exact mul_ne_zero hα0 L₁.ω₁_ne_zero hab.symm
  refine ⟨D, hD0, mem_isogAddSubgroup_iff_generators.mpr ⟨?_, ?_⟩⟩
  · have heq : (D : ℂ) * α⁻¹ * L₂.ω₁ = ((d : ℤ) : ℂ) * L₁.ω₁ + ((-b : ℤ) : ℂ) * L₁.ω₂ := by
      rw [mul_comm (D : ℂ) α⁻¹, mul_assoc, hD₁, inv_mul_cancel_left₀ hα0]
      push_cast
      ring
    rw [heq]
    exact mem_lattice.mpr ⟨d, -b, rfl⟩
  · have heq : (D : ℂ) * α⁻¹ * L₂.ω₂ = ((-c : ℤ) : ℂ) * L₁.ω₁ + ((a : ℤ) : ℂ) * L₁.ω₂ := by
      rw [mul_comm (D : ℂ) α⁻¹, mul_assoc, hD₂, inv_mul_cancel_left₀ hα0]
      push_cast
      ring
    rw [heq]
    exact mem_lattice.mpr ⟨-c, a, rfl⟩

/-- Every nonzero isogeny `α : L₁ → L₂` admits a dual isogeny `n * α⁻¹ : L₂ → L₁` for a positive
natural number `n`. -/
theorem exists_nat_pos_mul_inv_mem_isogAddSubgroup {L₁ L₂ : PeriodPair} {α : ℂ}
    (hα0 : α ≠ 0) (hα : α ∈ isogAddSubgroup L₁ L₂) :
    ∃ n : ℕ, 0 < n ∧ (n : ℂ) * α⁻¹ ∈ isogAddSubgroup L₂ L₁ := by
  obtain ⟨D, hD0, hD⟩ := exists_int_ne_zero_mul_inv_mem_isogAddSubgroup hα0 hα
  refine ⟨D.natAbs, Int.natAbs_pos.mpr hD0, ?_⟩
  rcases Int.natAbs_eq D with h | h
  · have hcast : (D.natAbs : ℂ) = (D : ℂ) := by
      rw [← Int.cast_natCast]
      exact congrArg Int.cast h.symm
    rwa [hcast]
  · have hcast : (D.natAbs : ℂ) = -(D : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]
      exact congrArg Int.cast (neg_eq_iff_eq_neg.mpr h).symm
    rw [hcast, neg_mul]
    exact neg_mem hD

/-- Two period pairs are isogenous when there exists a nonzero complex multiplier sending the
first lattice into the second. -/
def IsIsogenous (L₁ L₂ : PeriodPair) : Prop :=
  ∃ α : ℂ, α ≠ 0 ∧ α ∈ isogAddSubgroup L₁ L₂

/-- Unfolding lemma for `PeriodPair.IsIsogenous`. -/
theorem isIsogenous_def (L₁ L₂ : PeriodPair) :
    L₁.IsIsogenous L₂ ↔ ∃ α : ℂ, α ≠ 0 ∧ α ∈ isogAddSubgroup L₁ L₂ := Iff.rfl

/-- Reflexivity of lattice isogeny. -/
theorem IsIsogenous.refl (L : PeriodPair) : L.IsIsogenous L :=
  ⟨1, one_ne_zero, fun z hz ↦ by simpa using hz⟩

/-- Symmetry of lattice isogeny via the dual isogeny. -/
theorem IsIsogenous.symm {L₁ L₂ : PeriodPair} (h : L₁.IsIsogenous L₂) : L₂.IsIsogenous L₁ := by
  obtain ⟨α, hα0, hα⟩ := h
  obtain ⟨D, hD0, hD⟩ := exists_int_ne_zero_mul_inv_mem_isogAddSubgroup hα0 hα
  exact ⟨(D : ℂ) * α⁻¹, mul_ne_zero (Int.cast_ne_zero.mpr hD0) (inv_ne_zero hα0), hD⟩

/-- Transitivity of lattice isogeny via product of multipliers. -/
theorem IsIsogenous.trans {L₁ L₂ L₃ : PeriodPair} (h₁₂ : L₁.IsIsogenous L₂)
    (h₂₃ : L₂.IsIsogenous L₃) : L₁.IsIsogenous L₃ := by
  obtain ⟨α, hα0, hα⟩ := h₁₂
  obtain ⟨β, hβ0, hβ⟩ := h₂₃
  refine ⟨β * α, mul_ne_zero hβ0 hα0, fun z hz ↦ ?_⟩
  rw [mul_assoc]
  exact hβ _ (hα z hz)

/-- Lattice isogeny is an equivalence relation on `PeriodPair`. -/
theorem equivalence_isIsogenous : Equivalence IsIsogenous :=
  ⟨IsIsogenous.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Rescaling a period pair by `c : ℂˣ` produces an isogenous period pair. -/
theorem isIsogenous_smul (c : ℂˣ) (L : PeriodPair) : (c • L).IsIsogenous L := by
  refine ⟨(c : ℂ)⁻¹, inv_ne_zero c.ne_zero, ?_⟩
  rw [mem_isogAddSubgroup_smul_left, inv_mul_cancel₀ c.ne_zero]
  exact fun z hz ↦ by simpa using hz

@[simp]
theorem isIsogenous_smul_left_iff (c : ℂˣ) (L₁ L₂ : PeriodPair) :
    (c • L₁).IsIsogenous L₂ ↔ L₁.IsIsogenous L₂ :=
  ⟨fun h ↦ (isIsogenous_smul c L₁).symm.trans h, fun h ↦ (isIsogenous_smul c L₁).trans h⟩

@[simp]
theorem isIsogenous_smul_right_iff (c : ℂˣ) (L₁ L₂ : PeriodPair) :
    L₁.IsIsogenous (c • L₂) ↔ L₁.IsIsogenous L₂ :=
  ⟨fun h ↦ h.trans (isIsogenous_smul c L₂), fun h ↦ h.trans (isIsogenous_smul c L₂).symm⟩

@[simp]
theorem isIsogenous_conj_iff (L₁ L₂ : PeriodPair) :
    L₁.conj.IsIsogenous L₂.conj ↔ L₁.IsIsogenous L₂ := by
  refine ⟨fun ⟨α, hα0, hα⟩ ↦ ⟨star α, star_ne_zero.mpr hα0, mem_isogAddSubgroup_conj_iff.mp hα⟩,
    fun ⟨α, hα0, hα⟩ ↦ ⟨star α, star_ne_zero.mpr hα0, ?_⟩⟩
  rw [mem_isogAddSubgroup_conj_iff, star_star]
  exact hα

/-- Every self-conjugate period pair is isogenous (with multiplier `1`) to its conjugate. -/
theorem IsSelfConjugate.isIsogenous_conj {L : PeriodPair} (h : L.IsSelfConjugate) :
    L.IsIsogenous L.conj := by
  refine ⟨1, one_ne_zero, fun z hz ↦ ?_⟩
  rw [one_mul, h]
  exact hz

/-! ### `ℤ`-module structure of isogeny subgroups -/

/-- Evaluation of an isogeny multiplier at the first period `L₁.ω₁`, valued in `L₂.lattice`. -/
@[expose]
def isogEvalLinearMap (L₁ L₂ : PeriodPair) : isogAddSubgroup L₁ L₂ →ₗ[ℤ] L₂.lattice where
  toFun α := ⟨(α : ℂ) * L₁.ω₁, (mem_isogAddSubgroup_iff.mp α.2) L₁.ω₁ L₁.ω₁_mem_lattice⟩
  map_add' α β := by
    apply Subtype.ext
    simp [add_mul]
  map_smul' n α := by
    apply Subtype.ext
    simp [zsmul_eq_mul, mul_assoc]

/-- Unfolding lemma for `PeriodPair.isogEvalLinearMap`. -/
theorem isogEvalLinearMap_def (L₁ L₂ : PeriodPair) (α : isogAddSubgroup L₁ L₂) :
    isogEvalLinearMap L₁ L₂ α =
      ⟨(α : ℂ) * L₁.ω₁, (mem_isogAddSubgroup_iff.mp α.2) L₁.ω₁ L₁.ω₁_mem_lattice⟩ := rfl

@[simp]
theorem coe_isogEvalLinearMap (L₁ L₂ : PeriodPair) (α : isogAddSubgroup L₁ L₂) :
    (isogEvalLinearMap L₁ L₂ α : ℂ) = (α : ℂ) * L₁.ω₁ := rfl

/-- Evaluating multipliers at `L₁.ω₁` is injective on `isogAddSubgroup L₁ L₂`. -/
theorem isogEvalLinearMap_injective (L₁ L₂ : PeriodPair) :
    Function.Injective (isogEvalLinearMap L₁ L₂) := by
  intro α β h
  apply Subtype.ext
  have h' : (α : ℂ) * L₁.ω₁ = (β : ℂ) * L₁.ω₁ := congrArg Subtype.val h
  exact mul_right_cancel₀ L₁.ω₁_ne_zero h'

/-- The isogeny subgroup `isogAddSubgroup L₁ L₂` is a finitely generated `ℤ`-module. -/
theorem isogAddSubgroup_moduleFinite (L₁ L₂ : PeriodPair) :
    Module.Finite ℤ (isogAddSubgroup L₁ L₂) := by
  have : Module.Finite ℤ L₂.lattice := Module.Finite.of_basis L₂.latticeBasis
  have : Module.Finite ℤ (LinearMap.range (isogEvalLinearMap L₁ L₂)) := inferInstance
  exact Module.Finite.equiv
    (LinearEquiv.ofInjective (isogEvalLinearMap L₁ L₂) (isogEvalLinearMap_injective L₁ L₂)).symm

/-- The isogeny subgroup `isogAddSubgroup L₁ L₂` is a free `ℤ`-module. -/
theorem isogAddSubgroup_moduleFree (L₁ L₂ : PeriodPair) :
    Module.Free ℤ (isogAddSubgroup L₁ L₂) := by
  have : Module.Free ℤ L₂.lattice := Module.Free.of_basis L₂.latticeBasis
  have : Module.Free ℤ (LinearMap.range (isogEvalLinearMap L₁ L₂)) :=
    Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv
    (LinearEquiv.ofInjective (isogEvalLinearMap L₁ L₂) (isogEvalLinearMap_injective L₁ L₂)).symm

/-- The `ℤ`-rank of `isogAddSubgroup L₁ L₂` is at most `2`. -/
theorem finrank_isogAddSubgroup_le_two (L₁ L₂ : PeriodPair) :
    Module.finrank ℤ (isogAddSubgroup L₁ L₂) ≤ 2 := by
  have : Module.Finite ℤ L₂.lattice := Module.Finite.of_basis L₂.latticeBasis
  calc
    Module.finrank ℤ (isogAddSubgroup L₁ L₂) ≤ Module.finrank ℤ L₂.lattice :=
      LinearMap.finrank_le_finrank_of_injective (isogEvalLinearMap_injective L₁ L₂)
    _ = 2 := L₂.finrank_lattice

/-- If `L₁` and `L₂` are isogenous, then `isogAddSubgroup L₁ L₂` has `ℤ`-rank at least `1`. -/
theorem one_le_finrank_isogAddSubgroup_of_isIsogenous {L₁ L₂ : PeriodPair}
    (h : L₁.IsIsogenous L₂) : 1 ≤ Module.finrank ℤ (isogAddSubgroup L₁ L₂) := by
  obtain ⟨α, hα0, hα⟩ := h
  have : Module.Finite ℤ (isogAddSubgroup L₁ L₂) := isogAddSubgroup_moduleFinite L₁ L₂
  have : Module.Free ℤ (isogAddSubgroup L₁ L₂) := isogAddSubgroup_moduleFree L₁ L₂
  have : Nontrivial (isogAddSubgroup L₁ L₂) :=
    ⟨⟨⟨α, hα⟩, 0, fun heq ↦ hα0 (congrArg Subtype.val heq)⟩⟩
  exact Module.finrank_pos (R := ℤ) (M := isogAddSubgroup L₁ L₂)

/-! ### Endomorphism ring and quadratic integrality -/

/-- The endomorphism ring of a period pair, viewed as a subring of `ℂ`. -/
def endSubring (L : PeriodPair) : Subring ℂ where
  carrier := {α : ℂ | ∀ z ∈ L.lattice, α * z ∈ L.lattice}
  one_mem' z hz := by simpa using hz
  mul_mem' {α β} hα hβ z hz := by
    rw [mul_assoc]
    exact hα _ (hβ z hz)
  zero_mem' z _ := by simp
  add_mem' {α β} hα hβ z hz := by
    rw [add_mul]
    exact add_mem (hα z hz) (hβ z hz)
  neg_mem' {α} hα z hz := by
    rw [neg_mul]
    exact neg_mem (hα z hz)

/-- Unfolding lemma for `PeriodPair.endSubring`. -/
theorem endSubring_def (L : PeriodPair) :
    (L.endSubring : Set ℂ) = {α : ℂ | ∀ z ∈ L.lattice, α * z ∈ L.lattice} := by
  ext α
  rfl

/-- Membership characterization for `PeriodPair.endSubring`. -/
theorem mem_endSubring_iff {L : PeriodPair} {α : ℂ} :
    α ∈ L.endSubring ↔ ∀ z ∈ L.lattice, α * z ∈ L.lattice := Iff.rfl

theorem mem_endSubring_iff_mem_isogAddSubgroup {L : PeriodPair} {α : ℂ} :
    α ∈ L.endSubring ↔ α ∈ isogAddSubgroup L L := Iff.rfl

/-- Every integer acts as an endomorphism of any period lattice. -/
theorem intCast_mem_endSubring (L : PeriodPair) (n : ℤ) : (n : ℂ) ∈ L.endSubring :=
  intCast_mem L.endSubring n

@[simp]
theorem endSubring_smul (c : ℂˣ) (L : PeriodPair) : (c • L).endSubring = L.endSubring := by
  ext α
  rw [mem_endSubring_iff_mem_isogAddSubgroup, mem_endSubring_iff_mem_isogAddSubgroup,
    mem_isogAddSubgroup_smul_left, mem_isogAddSubgroup_smul_right]
  simp [mul_comm]

theorem mem_endSubring_conj_iff {L : PeriodPair} {α : ℂ} :
    α ∈ L.conj.endSubring ↔ star α ∈ L.endSubring :=
  mem_isogAddSubgroup_conj_iff

/-- Every lattice endomorphism satisfies a monic quadratic equation with integer coefficients. -/
theorem exists_quadratic_eq_zero_of_mem_endSubring {L : PeriodPair} {α : ℂ}
    (hα : α ∈ L.endSubring) :
    ∃ t n : ℤ, α ^ 2 - (t : ℂ) * α + (n : ℂ) = 0 := by
  obtain ⟨h₁, h₂⟩ := mem_isogAddSubgroup_iff_generators.mp hα
  obtain ⟨a, b, hab⟩ := mem_lattice.mp h₁
  obtain ⟨c, d, hcd⟩ := mem_lattice.mp h₂
  refine ⟨a + d, a * d - b * c, ?_⟩
  apply mul_right_cancel₀ L.ω₁_ne_zero
  rw [zero_mul]
  push_cast
  linear_combination (α - (d : ℂ)) * hab.symm + (b : ℂ) * hcd.symm

/-- Any endomorphism that is not an integer has nonzero imaginary part. -/
theorem im_ne_zero_of_mem_endSubring_of_not_intCast {L : PeriodPair} {α : ℂ}
    (hα : α ∈ L.endSubring) (h : ∀ n : ℤ, α ≠ n) : α.im ≠ 0 := by
  intro him
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (hα L.ω₁ L.ω₁_mem_lattice)
  have hαre : α = (α.re : ℂ) := Complex.ext rfl (by simp [him])
  have hlin : (α.re - a : ℝ) • L.ω₁ + (-b : ℝ) • L.ω₂ = 0 := by
    have h0 : ((α.re : ℂ) - (a : ℂ)) * L.ω₁ + (-(b : ℂ)) * L.ω₂ = 0 := by
      have hab' : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ = (α.re : ℂ) * L.ω₁ := by
        rw [hab, ← hαre]
      calc
        ((α.re : ℂ) - (a : ℂ)) * L.ω₁ + (-(b : ℂ)) * L.ω₂
            = (α.re : ℂ) * L.ω₁ - ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) := by ring
        _ = 0 := by rw [hab', sub_self]
    simpa [Complex.real_smul, sub_eq_add_neg] using h0
  have hpair := LinearIndependent.pair_iff.mp L.indep (α.re - a) (-b) hlin
  have ha : α.re = a := sub_eq_zero.mp hpair.1
  exact h a (by rw [hαre, ha]; simp)

/-- The endomorphism ring of any period lattice is closed under complex conjugation. -/
theorem star_mem_endSubring {L : PeriodPair} {α : ℂ} (hα : α ∈ L.endSubring) :
    star α ∈ L.endSubring := by
  by_cases him : α.im = 0
  · have hstar : star α = α := Complex.conj_eq_iff_im.mpr him
    rwa [hstar]
  · obtain ⟨t, n, hq⟩ := exists_quadratic_eq_zero_of_mem_endSubring hα
    have himq := congrArg Complex.im hq
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, sq, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at himq
    have hre : 2 * α.re = t := by
      have hfac : (2 * α.re - t) * α.im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right him)
    have hstar : star α = (t : ℂ) - α := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re, Complex.sub_re, Complex.intCast_re]
        linarith
      · simp
    rw [hstar]
    exact sub_mem (intCast_mem_endSubring L t) hα

/-! ### Complex multiplication (CM) lattices -/

/-- A period pair has complex multiplication (CM) when its endomorphism ring strictly contains
`ℤ`. -/
def IsCM (L : PeriodPair) : Prop :=
  ∃ α ∈ L.endSubring, ∀ n : ℤ, α ≠ n

/-- Unfolding lemma for `PeriodPair.IsCM`. -/
theorem isCM_def (L : PeriodPair) :
    L.IsCM ↔ ∃ α ∈ L.endSubring, ∀ n : ℤ, α ≠ n := Iff.rfl

/-- A period pair has CM iff its endomorphism group `isogAddSubgroup L L` has `ℤ`-rank `2`. -/
theorem isCM_iff_finrank_eq_two (L : PeriodPair) :
    L.IsCM ↔ Module.finrank ℤ (isogAddSubgroup L L) = 2 := by
  have : Module.Finite ℤ (isogAddSubgroup L L) := isogAddSubgroup_moduleFinite L L
  have : Module.Free ℤ (isogAddSubgroup L L) := isogAddSubgroup_moduleFree L L
  refine ⟨fun ⟨α, hα, hαZ⟩ ↦ ?_, fun hrank ↦ ?_⟩
  · have him : α.im ≠ 0 := im_ne_zero_of_mem_endSubring_of_not_intCast hα hαZ
    let v : Fin 2 → isogAddSubgroup L L := ![⟨1, L.endSubring.one_mem⟩, ⟨α, hα⟩]
    have hv : LinearIndependent ℤ v := by
      rw [LinearIndependent.pair_iff]
      intro m n hmn
      have hval : (m : ℂ) + (n : ℂ) * α = 0 := by
        have := congrArg Subtype.val hmn
        simpa [v, zsmul_eq_mul] using this
      have him0 : (n : ℝ) * α.im = 0 := by
        have := congrArg Complex.im hval
        simpa using this
      have hn : n = 0 := by
        exact_mod_cast (mul_eq_zero.mp him0).resolve_right him
      subst hn
      simp only [Int.cast_zero, zero_mul, add_zero] at hval
      exact ⟨by exact_mod_cast hval, rfl⟩
    have hge : 2 ≤ Module.finrank ℤ (isogAddSubgroup L L) := by
      simpa using hv.fintype_card_le_finrank
    exact le_antisymm (finrank_isogAddSubgroup_le_two L L) hge
  · by_contra hncm
    have hsurj : Function.Surjective
        (fun n : ℤ ↦ (⟨(n : ℂ), intCast_mem_endSubring L n⟩ : isogAddSubgroup L L)) := by
      intro x
      by_contra hx
      push Not at hx
      exact hncm ⟨x.1, x.2, fun n hn ↦ hx n (Subtype.ext hn.symm)⟩
    let f : ℤ →ₗ[ℤ] isogAddSubgroup L L :=
      { toFun := fun n ↦ ⟨(n : ℂ), intCast_mem_endSubring L n⟩
        map_add' := fun m n ↦ Subtype.ext (by simp)
        map_smul' := fun m n ↦ Subtype.ext (by simp [zsmul_eq_mul]) }
    have hinj : Function.Injective f := by
      intro m n h
      have h' : (m : ℂ) = (n : ℂ) := congrArg Subtype.val h
      exact Int.cast_injective h'
    let e : ℤ ≃ₗ[ℤ] isogAddSubgroup L L :=
      LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
    have h1 : Module.finrank ℤ (isogAddSubgroup L L) = 1 := by
      rw [← e.finrank_eq, Module.finrank_self]
    omega

@[simp]
theorem isCM_smul_iff (c : ℂˣ) (L : PeriodPair) : (c • L).IsCM ↔ L.IsCM := by
  simp only [IsCM, endSubring_smul]

@[simp]
theorem isCM_conj_iff (L : PeriodPair) : L.conj.IsCM ↔ L.IsCM := by
  refine ⟨fun ⟨α, hα, hαZ⟩ ↦ ⟨star α, mem_endSubring_conj_iff.mp hα, fun n hn ↦ hαZ n ?_⟩,
    fun ⟨α, hα, hαZ⟩ ↦ ⟨star α, ?_, fun n hn ↦ hαZ n ?_⟩⟩
  · simpa using congrArg star hn
  · rw [mem_endSubring_conj_iff, star_star]
    exact hα
  · simpa using congrArg star hn

/-- Having complex multiplication is invariant under lattice isogeny. -/
theorem IsIsogenous.isCM_iff {L₁ L₂ : PeriodPair} (h : L₁.IsIsogenous L₂) :
    L₁.IsCM ↔ L₂.IsCM := by
  suffices ∀ {A B : PeriodPair}, A.IsIsogenous B → A.IsCM → B.IsCM from
    ⟨this h, this h.symm⟩
  intro A B ⟨β, hβ0, hβ⟩ ⟨α, hα, hαZ⟩
  obtain ⟨D, hD0, hD⟩ := exists_int_ne_zero_mul_inv_mem_isogAddSubgroup hβ0 hβ
  have him : α.im ≠ 0 := im_ne_zero_of_mem_endSubring_of_not_intCast hα hαZ
  refine ⟨(D : ℂ) * α, fun z hz ↦ ?_, fun n hn ↦ ?_⟩
  · have hstep : β * (α * ((D : ℂ) * β⁻¹ * z)) ∈ B.lattice := hβ _ (hα _ (hD z hz))
    have heq : β * (α * ((D : ℂ) * β⁻¹ * z)) = (D : ℂ) * α * z := by
      field_simp [hβ0]
    rwa [heq] at hstep
  · have him0 : (D : ℝ) * α.im = 0 := by
      have := congrArg Complex.im hn
      simpa using this
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hD0) him) him0

/-- Every CM period lattice is isogenous to its complex conjugate. -/
theorem IsCM.isIsogenous_conj {L : PeriodPair} (h : L.IsCM) : L.IsIsogenous L.conj := by
  obtain ⟨α, hα, hαZ⟩ := h
  have him : α.im ≠ 0 := im_ne_zero_of_mem_endSubring_of_not_intCast hα hαZ
  obtain ⟨t, n, hq⟩ := exists_quadratic_eq_zero_of_mem_endSubring hα
  have hstar : star α = (t : ℂ) - α := by
    have himq := congrArg Complex.im hq
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, sq, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at himq
    have hre : 2 * α.re = t := by
      have hfac : (2 * α.re - t) * α.im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right him)
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, Complex.sub_re, Complex.intCast_re]
      linarith
    · simp
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (hα L.ω₁ L.ω₁_mem_lattice)
  have hb0 : b ≠ 0 := by
    intro hb
    subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    exact hαZ a (mul_right_cancel₀ L.ω₁_ne_zero hab.symm)
  have hconj_eq : star α * star L.ω₁ = (a : ℂ) * star L.ω₁ + (b : ℂ) * star L.ω₂ := by
    have := congrArg star hab
    simpa [mul_comm] using this.symm
  set γ : ℂ := (b : ℂ) * star L.ω₁ / L.ω₁
  have hγ0 : γ ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hb0) (star_ne_zero.mpr L.ω₁_ne_zero))
      L.ω₁_ne_zero
  refine ⟨γ, hγ0, mem_isogAddSubgroup_iff_generators.mpr ⟨?_, ?_⟩⟩
  · have h1 : γ * L.ω₁ = (b : ℂ) * L.conj.ω₁ + (0 : ℤ) * L.conj.ω₂ := by
      simp only [γ, conj_ω₁, Int.cast_zero, zero_mul, add_zero]
      exact div_mul_cancel₀ _ L.ω₁_ne_zero
    rw [h1]
    exact mem_lattice.mpr ⟨b, 0, rfl⟩
  · have h2 : γ * L.ω₂ = ((t - 2 * a : ℤ) : ℂ) * L.conj.ω₁ + (-b : ℤ) * L.conj.ω₂ := by
      apply mul_right_cancel₀ L.ω₁_ne_zero
      simp only [γ, conj_ω₁, conj_ω₂, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
      have hlhs : (b : ℂ) * star L.ω₁ / L.ω₁ * L.ω₂ * L.ω₁ = (b : ℂ) * L.ω₂ * star L.ω₁ := by
        field_simp [L.ω₁_ne_zero]
      have hb_star2 : (b : ℂ) * star L.ω₂ = ((t : ℂ) - (a : ℂ) - α) * star L.ω₁ := by
        linear_combination -hconj_eq + star L.ω₁ * hstar
      rw [hlhs]
      calc
        (b : ℂ) * L.ω₂ * star L.ω₁
            = (α * L.ω₁ - (a : ℂ) * L.ω₁) * star L.ω₁ := by
              linear_combination star L.ω₁ * hab
        _ = (((t : ℂ) - 2 * (a : ℂ)) * star L.ω₁ - ((t : ℂ) - (a : ℂ) - α) * star L.ω₁) * L.ω₁ := by
              ring
        _ = (((t : ℂ) - 2 * (a : ℂ)) * star L.ω₁ + (-(b : ℂ)) * star L.ω₂) * L.ω₁ := by
              rw [← hb_star2]
              ring
    rw [h2]
    exact mem_lattice.mpr ⟨t - 2 * a, -b, rfl⟩

/-- If `L₁` is non-CM and isogenous to `L₂`, then `isogAddSubgroup L₁ L₂` is infinite cyclic. -/
theorem exists_cyclic_generator_isogAddSubgroup_of_not_isCM {L₁ L₂ : PeriodPair}
    (hcm : ¬ L₁.IsCM) (hisog : L₁.IsIsogenous L₂) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ∀ α : ℂ, α ∈ isogAddSubgroup L₁ L₂ ↔ ∃ k : ℤ, α = (k : ℂ) * γ := by
  obtain ⟨β, hβ0, hβ⟩ := hisog
  obtain ⟨D, hD0, hD⟩ := exists_int_ne_zero_mul_inv_mem_isogAddSubgroup hβ0 hβ
  have hratio : ∀ α : isogAddSubgroup L₁ L₂, ∃ m : ℤ, (D : ℂ) * (α : ℂ) = (m : ℂ) * β := by
    intro α
    have hmem : (D : ℂ) * β⁻¹ * (α : ℂ) ∈ L₁.endSubring := by
      intro z hz
      rw [mul_assoc]
      exact hD _ (α.2 z hz)
    by_contra hm
    push Not at hm
    apply hcm
    refine ⟨(D : ℂ) * β⁻¹ * (α : ℂ), hmem, fun n hn ↦ hm n ?_⟩
    have hmul := congrArg (· * β) hn
    have hsimp : (D : ℂ) * β⁻¹ * (α : ℂ) * β = (D : ℂ) * (α : ℂ) := by
      field_simp [hβ0]
    rwa [hsimp] at hmul
  choose φ hφ using hratio
  have hφ_uniq : ∀ (α : isogAddSubgroup L₁ L₂) (m : ℤ),
      (D : ℂ) * (α : ℂ) = (m : ℂ) * β → φ α = m := by
    intro α m hm
    have heq : (φ α : ℂ) * β = (m : ℂ) * β := (hφ α).symm.trans hm
    exact_mod_cast mul_right_cancel₀ hβ0 heq
  let φHom : isogAddSubgroup L₁ L₂ →ₗ[ℤ] ℤ :=
    { toFun := φ
      map_add' := fun x y ↦ hφ_uniq (x + y) (φ x + φ y) (by
        simp only [AddSubgroup.coe_add, Int.cast_add]
        linear_combination hφ x + hφ y)
      map_smul' := fun k x ↦ hφ_uniq (k • x) (k * φ x) (by
        simp only [AddSubgroupClass.coe_zsmul, zsmul_eq_mul, Int.cast_mul]
        linear_combination (k : ℂ) * hφ x) }
  have hφ_inj : Function.Injective φHom := by
    intro x y hxy
    apply Subtype.ext
    have h1 : (D : ℂ) * (x : ℂ) = (D : ℂ) * (y : ℂ) := by
      rw [hφ x, hφ y]
      exact congrArg (fun m : ℤ ↦ (m : ℂ) * β) hxy
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hD0) h1
  let I : Ideal ℤ := LinearMap.range φHom
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hD_mem : D ∈ I := by
    refine ⟨⟨β, hβ⟩, ?_⟩
    exact hφ_uniq ⟨β, hβ⟩ D rfl
  have hg0 : g ≠ 0 := by
    intro h0
    have hbot : I = ⊥ := by
      rw [hg, h0, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot]
    rw [hbot] at hD_mem
    exact hD0 hD_mem
  have hg_mem : g ∈ I := by
    rw [hg]
    exact Submodule.subset_span rfl
  obtain ⟨γSub, hγSub⟩ := hg_mem
  have hγ0 : (γSub : ℂ) ≠ 0 := by
    intro h0
    have : φHom γSub = 0 := by
      have : γSub = 0 := Subtype.ext h0
      rw [this, map_zero]
    exact hg0 (hγSub.symm.trans this)
  refine ⟨γSub.1, hγ0, fun α ↦ ⟨fun hα ↦ ?_, ?_⟩⟩
  · have hmemI : φHom ⟨α, hα⟩ ∈ I := ⟨⟨α, hα⟩, rfl⟩
    rw [hg, Ideal.mem_span_singleton] at hmemI
    obtain ⟨k, hk⟩ := hmemI
    refine ⟨k, ?_⟩
    have hEq : φHom ⟨α, hα⟩ = φHom (k • γSub) := by
      rw [map_smul, smul_eq_mul, hγSub, mul_comm, hk]
    have hsub := hφ_inj hEq
    simpa [zsmul_eq_mul] using congrArg Subtype.val hsub
  · rintro ⟨k, rfl⟩
    simpa [zsmul_eq_mul] using zsmul_mem γSub.2 k

/-- If `L` is non-CM and isogenous to `L.conj`, then `isogAddSubgroup L L.conj` is infinite
cyclic. -/
theorem exists_cyclic_generator_isogAddSubgroup_conj_of_not_isCM {L : PeriodPair}
    (hcm : ¬ L.IsCM) (hisog : L.IsIsogenous L.conj) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ∀ α : ℂ, α ∈ isogAddSubgroup L L.conj ↔ ∃ k : ℤ, α = (k : ℂ) * γ :=
  exists_cyclic_generator_isogAddSubgroup_of_not_isCM hcm hisog

/-! ### Real Weierstrass coordinate map -/

/-- The real Weierstrass coordinate map `(x, y) ↦ (Re ℘[L](x + i y), Im ℘[L](x + i y))`. -/
@[expose]
def realWeierstrassP (L : PeriodPair) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x ↦ ![(℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).re,
            (℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).im]

/-- Unfolding lemma for `PeriodPair.realWeierstrassP`. -/
theorem realWeierstrassP_def (L : PeriodPair) :
    L.realWeierstrassP = fun x ↦
      ![(℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).re,
        (℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).im] := rfl

@[simp]
theorem realWeierstrassP_apply (L : PeriodPair) (x : Fin 2 → ℝ) :
    L.realWeierstrassP x =
      ![(℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).re,
        (℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).im] := rfl

/-- First coordinate of `PeriodPair.realWeierstrassP`. -/
theorem realWeierstrassP_apply_zero (L : PeriodPair) (x : Fin 2 → ℝ) :
    L.realWeierstrassP x 0 = (℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).re := rfl

/-- Second coordinate of `PeriodPair.realWeierstrassP`. -/
theorem realWeierstrassP_apply_one (L : PeriodPair) (x : Fin 2 → ℝ) :
    L.realWeierstrassP x 1 = (℘[L] ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)).im := rfl

/-- Base-change compatibility between `realWeierstrassP`, `℘[L]`, and `℘[L.conj]`: if
`(u, v) = L.realWeierstrassP ![x, y]`, then `(u + i v, u - i v) = (℘[L](x + i y),
℘[L.conj](x - i y))`. -/
theorem realWeierstrassP_baseChange (L : PeriodPair) (x y : ℝ) :
    ((L.realWeierstrassP ![x, y] 0 : ℂ) + Complex.I * (L.realWeierstrassP ![x, y] 1 : ℂ),
     (L.realWeierstrassP ![x, y] 0 : ℂ) - Complex.I * (L.realWeierstrassP ![x, y] 1 : ℂ)) =
    (℘[L] ((x : ℂ) + (y : ℂ) * Complex.I),
     ℘[L.conj] ((x : ℂ) - (y : ℂ) * Complex.I)) := by
  simp only [realWeierstrassP_apply_zero, realWeierstrassP_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hstarz : star z = (x : ℂ) - (y : ℂ) * Complex.I := by
    simp [z, sub_eq_add_neg]
  have h1 : ((℘[L] z).re : ℂ) + Complex.I * ((℘[L] z).im : ℂ) = ℘[L] z := by
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (℘[L] z)
  have h2 : ((℘[L] z).re : ℂ) - Complex.I * ((℘[L] z).im : ℂ) = ℘[L.conj] (star z) := by
    rw [weierstrassP_conj, mul_comm Complex.I]
    apply Complex.ext <;> simp
  rw [← hstarz]
  exact Prod.ext h1 h2

/-! ### Positive and negative witnesses -/

/-- `i` is an endomorphism of the Gaussian period pair `UpperHalfPlane.I.periodPair`. -/
theorem I_mem_endSubring_periodPair_I : Complex.I ∈ UpperHalfPlane.I.periodPair.endSubring := by
  rw [mem_endSubring_iff_mem_isogAddSubgroup, mem_isogAddSubgroup_iff_generators]
  simp only [periodPair_ω₁, periodPair_ω₂, UpperHalfPlane.coe_I, Complex.I_mul_I, mul_one]
  refine ⟨?_, ?_⟩
  · simpa using intCast_mul_add_intCast_mem_lattice_periodPair UpperHalfPlane.I 0 (-1)
  · simpa using intCast_mul_add_intCast_mem_lattice_periodPair UpperHalfPlane.I 1 0

/-- The Gaussian period pair `UpperHalfPlane.I.periodPair` has complex multiplication. -/
theorem isCM_periodPair_I : UpperHalfPlane.I.periodPair.IsCM := by
  refine ⟨Complex.I, I_mem_endSubring_periodPair_I, fun n hn ↦ ?_⟩
  have := congrArg Complex.im hn
  simp at this

/-- The Gaussian period pair is isogenous to its complex conjugate. -/
theorem isIsogenous_conj_periodPair_I :
    UpperHalfPlane.I.periodPair.IsIsogenous UpperHalfPlane.I.periodPair.conj :=
  isSelfConjugate_periodPair_I.isIsogenous_conj

/-- If `t > 0` is transcendental over `ℤ`, then the rectangular lattice spanned by `t i` and `1`
does not have complex multiplication. -/
theorem not_isCM_periodPair_of_transcendental_mul_I {t : ℝ} (ht : 0 < t)
    (htr : Transcendental ℤ t) :
    ¬ (⟨(t : ℂ) * Complex.I, by simpa using ht⟩ : ℍ).periodPair.IsCM := by
  set τ : ℍ := ⟨(t : ℂ) * Complex.I, by simpa using ht⟩
  rintro ⟨α, hα, hαZ⟩
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (hα τ.periodPair.ω₂ τ.periodPair.ω₂_mem_lattice)
  obtain ⟨c, d, hcd⟩ := mem_lattice.mp (hα τ.periodPair.ω₁ τ.periodPair.ω₁_mem_lattice)
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hab hcd
  have hτ : (τ : ℂ) = (t : ℂ) * Complex.I := rfl
  rw [hτ] at hab hcd
  have ha0 : a ≠ 0 := by
    intro ha
    subst ha
    simp only [Int.cast_zero, zero_mul, zero_add] at hab
    exact hαZ b hab.symm
  have hprod : ((a : ℂ) * ((t : ℂ) * Complex.I) + (b : ℂ)) * ((t : ℂ) * Complex.I) =
      (c : ℂ) * ((t : ℂ) * Complex.I) + (d : ℂ) := by
    rw [hab, hcd]
  have hre := congrArg Complex.re hprod
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_mul, zero_sub, zero_add] at hre
  have hre_real : -(a : ℝ) * (t * t) = (d : ℝ) := by
    simpa [Complex.add_im, Complex.mul_im, mul_assoc] using hre
  let p : Polynomial ℤ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C d
  have hp0 : Polynomial.aeval t p = 0 := by
    rw [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast]
    change (a : ℝ) * t ^ 2 + (d : ℝ) = 0
    nlinarith
  have hpne : p ≠ 0 := by
    intro h0
    have hc2 := congrArg (fun q : Polynomial ℤ ↦ q.coeff 2) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] at hc2
    simp only [↓reduceIte, OfNat.ofNat_ne_zero, add_zero, Polynomial.coeff_zero] at hc2
    exact ha0 hc2
  exact htr ⟨p, hpne, hp0⟩

/-- If `t : ℝ` is transcendental over `ℤ`, then the period pair spanned by `t + i` and `1` is not
isogenous to its complex conjugate (and in particular does not have CM). -/
theorem not_isIsogenous_conj_periodPair_of_transcendental_add_I {t : ℝ}
    (htr : Transcendental ℤ t) :
    ¬ (⟨(t : ℂ) + Complex.I, by simp⟩ : ℍ).periodPair.IsIsogenous
      (⟨(t : ℂ) + Complex.I, by simp⟩ : ℍ).periodPair.conj := by
  set τ : ℍ := ⟨(t : ℂ) + Complex.I, by simp⟩
  rintro ⟨α, hα0, hα⟩
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (hα τ.periodPair.ω₂ τ.periodPair.ω₂_mem_lattice)
  obtain ⟨c, d, hcd⟩ := mem_lattice.mp (hα τ.periodPair.ω₁ τ.periodPair.ω₁_mem_lattice)
  simp only [conj_ω₁, conj_ω₂, periodPair_ω₁, periodPair_ω₂, map_one, mul_one] at hab hcd
  have hτ : (τ : ℂ) = (t : ℂ) + Complex.I := rfl
  have hstarτ : starRingEnd ℂ (τ : ℂ) = (t : ℂ) - Complex.I := by
    simp [hτ, sub_eq_add_neg]
  rw [hstarτ] at hab hcd
  rw [hτ] at hcd
  have hprod : ((a : ℂ) * ((t : ℂ) - Complex.I) + (b : ℂ)) * ((t : ℂ) + Complex.I) =
      (c : ℂ) * ((t : ℂ) - Complex.I) + (d : ℂ) := by
    rw [hab, hcd]
  have hre := congrArg Complex.re hprod
  have him := congrArg Complex.im hprod
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, sub_zero, zero_mul, zero_sub, add_zero,
    zero_add] at hre him
  have hcb : (c : ℝ) = -(b : ℝ) := by linarith
  let p : Polynomial ℤ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (2 * b) * Polynomial.X + Polynomial.C (a - d)
  have hp0 : Polynomial.aeval t p = 0 := by
    rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast]
    have hre' : ((a : ℝ) * t + (b : ℝ)) * t + (a : ℝ) = (c : ℝ) * t + (d : ℝ) := by
      linarith
    have hgoal : (a : ℝ) * t ^ 2 + 2 * (b : ℝ) * t + ((a : ℝ) - (d : ℝ)) = 0 := by
      linear_combination hre' + t * hcb
    simpa using hgoal
  have hpeq : p = 0 := by
    by_contra hpne
    exact htr ⟨p, hpne, hp0⟩
  have ha0 : a = 0 := by
    have hc2 := congrArg (fun q : Polynomial ℤ ↦ q.coeff 2) hpeq
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc2
    have h2ne1 : (2 : ℕ) ≠ 1 := by decide
    have h2ne0 : (2 : ℕ) ≠ 0 := by decide
    simp only [↓reduceIte, h2ne1, h2ne0, add_zero, Polynomial.coeff_zero] at hc2
    exact hc2
  have hb0 : b = 0 := by
    have hc1 := congrArg (fun q : Polynomial ℤ ↦ q.coeff 1) hpeq
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc1
    have h1ne2 : (1 : ℕ) ≠ 2 := by decide
    have h1ne0 : (1 : ℕ) ≠ 0 := by decide
    simp only [h1ne2, ↓reduceIte, h1ne0, zero_add, add_zero, Polynomial.coeff_zero] at hc1
    omega
  rw [ha0, hb0] at hab
  simp only [Int.cast_zero, zero_mul, add_zero] at hab
  exact hα0 hab.symm

private lemma liouvilleNumber_two_pos : 0 < liouvilleNumber 2 :=
  (LiouvilleNumber.summable (by norm_num : (1 : ℝ) < 2)).tsum_pos
    (fun _ ↦ by positivity) 0 (by positivity)

/-- Concrete witness of a self-conjugate period pair without complex multiplication. -/
theorem exists_selfConjugate_not_isCM : ∃ L : PeriodPair, L.IsSelfConjugate ∧ ¬ L.IsCM := by
  refine ⟨(⟨(liouvilleNumber 2 : ℂ) * Complex.I,
      by simpa using liouvilleNumber_two_pos⟩ : ℍ).periodPair, ?_, ?_⟩
  · exact isSelfConjugate_periodPair_of_re_eq_zero (by simp)
  · exact not_isCM_periodPair_of_transcendental_mul_I liouvilleNumber_two_pos
      (transcendental_liouvilleNumber (m := 2) le_rfl)

/-- Concrete witness of a non-CM period pair that is not isogenous to its complex conjugate. -/
theorem exists_not_isCM_not_isIsogenous_conj :
    ∃ L : PeriodPair, ¬ L.IsCM ∧ ¬ L.IsIsogenous L.conj := by
  have hnot := not_isIsogenous_conj_periodPair_of_transcendental_add_I
    (transcendental_liouvilleNumber (m := 2) le_rfl)
  exact ⟨_, fun hcm ↦ hnot hcm.isIsogenous_conj, hnot⟩

end PeriodPair

end
