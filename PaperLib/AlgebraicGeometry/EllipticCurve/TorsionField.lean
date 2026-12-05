/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Torsion fields, mod-`l` Galois representations, and core uniformizations

This module develops foundational arithmetic and analytic notions for elliptic curves in
Weierstrass form:

1. **Torsion subgroups and torsion fields `K(E[n])`**: for a Weierstrass curve `W` over `K` and a
   field extension `Ω / K`, we define the `n`-torsion subgroup `W.torsionSubgroup Ω n`, the set of
   affine torsion coordinates `W.torsionCoords Ω n`, the `n`-torsion field `W.torsionField Ω n`, and
   the predicate `W.AllTorsionDefinedOver Ω n`. We establish divisibility monotonicity, coprime
   multiplicativity via Bezout's identity, and Galois invariance under `Ω ≃ₐ[K] Ω`.
2. **Mod-`l` Galois action and representation**: we bundle `l`-torsion points as
   `W.TorsionPoint Ω l` with canonical `ZMod l`-module structure for every `l : ℕ` (a vector space
   over `𝔽_l` when `l` is prime), construct the mod-`l` Galois representation `W.modLGaloisRep Ω l`,
   and define surjectivity and `SL₂`-containment both in general on `Aut_{ZMod l}(W(Ω)[l])` and in
   the non-degenerate full prime `l`-torsion setting (`HasFullTorsion`,
   `ModLGaloisRepSurjectiveFull`, `ModLGaloisRepContainsSL2Full`).
3. **Field of moduli and `K`-rational isogenies**: we define the `j`-field of moduli
   `W.jFieldOfModuli` and the existence of a `K`-rational isogeny of degree `l`,
   `W.HasRationalIsogenyOfDegree l`.
4. **Punctured elliptic curve uniformizations and cores**: we define commensurator discreteness
   `HasDiscreteCommensurator`, punctured elliptic uniformizations
   `IsPuncturedEllipticUniformization`, and the property `AdmitsCore` over a field `K`, and
   prove that `SL(2, ℤ)` does not have discrete commensurator in `SL(2, ℝ)`.
-/

public section

open scoped Pointwise

namespace WeierstrassCurve

section TorsionField

variable {K : Type*} [Field K]

/-- The `n`-torsion subgroup `E(Ω)[n]` of the base-changed Weierstrass curve `W` over `Ω`. -/
@[expose] def torsionSubgroup (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    AddSubgroup (W.baseChange Ω).toAffine.Point :=
  AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point (n : ℤ)

/-- Unfolding lemma for `WeierstrassCurve.torsionSubgroup`. -/
theorem torsionSubgroup_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    W.torsionSubgroup Ω n = AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point (n : ℤ) :=
  rfl

/-- A point of `W(Ω)` belongs to `W.torsionSubgroup Ω n` iff `n • P = 0`. -/
@[simp]
theorem mem_torsionSubgroup_iff {W : WeierstrassCurve K} {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {n : ℕ} {P : (W.baseChange Ω).toAffine.Point} :
    P ∈ W.torsionSubgroup Ω n ↔ n • P = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

/-- A point of `W(Ω)` belongs to `W.torsionSubgroup Ω n` iff `(n : ℤ) • P = 0`. -/
theorem mem_torsionSubgroup_iff_zsmul {W : WeierstrassCurve K} {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {n : ℕ} {P : (W.baseChange Ω).toAffine.Point} :
    P ∈ W.torsionSubgroup Ω n ↔ (n : ℤ) • P = 0 := by
  rw [mem_torsionSubgroup_iff, natCast_zsmul]

/-- The `0`-torsion subgroup is the entire group `W(Ω)`. -/
@[simp]
theorem torsionSubgroup_zero_eq_top (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] :
    W.torsionSubgroup Ω 0 = ⊤ := by
  ext P
  simp

/-- The `1`-torsion subgroup is trivial. -/
@[simp]
theorem torsionSubgroup_one_eq_bot (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] :
    W.torsionSubgroup Ω 1 = ⊥ := by
  ext P
  simp

/-- If `m ∣ n`, then `E(Ω)[m] ≤ E(Ω)[n]`. -/
theorem torsionSubgroup_mono_dvd (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {m n : ℕ} (hmn : m ∣ n) :
    W.torsionSubgroup Ω m ≤ W.torsionSubgroup Ω n := by
  intro P hP
  have hm : m • P = 0 := mem_torsionSubgroup_iff.mp hP
  obtain ⟨k, rfl⟩ := hmn
  rw [mem_torsionSubgroup_iff, mul_nsmul, hm, nsmul_zero]

/-- For coprime `m` and `n`, `E(Ω)[m * n] = E(Ω)[m] ⊔ E(Ω)[n]` by Bezout's identity. -/
theorem torsionSubgroup_mul_of_coprime (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] {m n : ℕ} (hmn : m.Coprime n) :
    W.torsionSubgroup Ω (m * n) = W.torsionSubgroup Ω m ⊔ W.torsionSubgroup Ω n := by
  refine le_antisymm ?_ (sup_le (W.torsionSubgroup_mono_dvd Ω (dvd_mul_right m n))
    (W.torsionSubgroup_mono_dvd Ω (dvd_mul_left n m)))
  intro P hP
  have hP' : ((m * n : ℕ) : ℤ) • P = 0 := mem_torsionSubgroup_iff_zsmul.mp hP
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
    simpa [hmn.gcd_eq_one] using Nat.gcd_eq_gcd_ab m n
  have hsplit :
      P = Nat.gcdB m n • ((n : ℤ) • P) + Nat.gcdA m n • ((m : ℤ) • P) := by
    calc
      P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) • P := by rw [← hbez]
      _ = ((m : ℤ) * Nat.gcdA m n) • P + ((n : ℤ) * Nat.gcdB m n) • P := add_zsmul P _ _
      _ = Nat.gcdA m n • ((m : ℤ) • P) + Nat.gcdB m n • ((n : ℤ) • P) := by
          rw [mul_comm (m : ℤ), mul_comm (n : ℤ), mul_zsmul, mul_zsmul]
      _ = Nat.gcdB m n • ((n : ℤ) • P) + Nat.gcdA m n • ((m : ℤ) • P) := add_comm _ _
  rw [hsplit]
  refine AddSubgroup.add_mem_sup ?_ ?_
  · rw [mem_torsionSubgroup_iff_zsmul, zsmul_comm, ← mul_zsmul P, ← Nat.cast_mul, hP', zsmul_zero]
  · rw [mem_torsionSubgroup_iff_zsmul, zsmul_comm, ← mul_zsmul P, mul_comm (n : ℤ),
      ← Nat.cast_mul, hP', zsmul_zero]

/-- The set of affine `x`- and `y`-coordinates of finite `n`-torsion points of `W` over `Ω`. -/
@[expose]
def torsionCoords (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra K Ω]
    (n : ℕ) : Set Ω :=
  {z : Ω | ∃ (x y : Ω) (h : (W.baseChange Ω).toAffine.Nonsingular x y),
    Affine.Point.some x y h ∈ W.torsionSubgroup Ω n ∧ (z = x ∨ z = y)}

/-- Unfolding lemma for `WeierstrassCurve.torsionCoords`. -/
theorem torsionCoords_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    W.torsionCoords Ω n =
      {z : Ω | ∃ (x y : Ω) (h : (W.baseChange Ω).toAffine.Nonsingular x y),
        Affine.Point.some x y h ∈ W.torsionSubgroup Ω n ∧ (z = x ∨ z = y)} :=
  rfl

/-- Characterization of membership in `W.torsionCoords Ω n`. -/
theorem mem_torsionCoords_iff {W : WeierstrassCurve K} {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {n : ℕ} {z : Ω} :
    z ∈ W.torsionCoords Ω n ↔
      ∃ (x y : Ω) (h : (W.baseChange Ω).toAffine.Nonsingular x y),
        Affine.Point.some x y h ∈ W.torsionSubgroup Ω n ∧ (z = x ∨ z = y) :=
  Iff.rfl

/-- There are no finite `1`-torsion points, so `W.torsionCoords Ω 1` is empty. -/
@[simp]
theorem torsionCoords_one (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] :
    W.torsionCoords Ω 1 = ∅ := by
  ext z
  simp only [mem_torsionCoords_iff, torsionSubgroup_one_eq_bot, AddSubgroup.mem_bot,
    Affine.Point.some_ne_zero, false_and, exists_false, Set.mem_empty_iff_false]

/-- If `m ∣ n`, then `W.torsionCoords Ω m ⊆ W.torsionCoords Ω n`. -/
theorem torsionCoords_mono_dvd (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {m n : ℕ} (hmn : m ∣ n) :
    W.torsionCoords Ω m ⊆ W.torsionCoords Ω n := by
  rintro z ⟨x, y, h, hP, hz⟩
  exact ⟨x, y, h, W.torsionSubgroup_mono_dvd Ω hmn hP, hz⟩

/-- Left multiplicativity inclusion for affine torsion coordinates. -/
theorem torsionCoords_subset_mul_left (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (m n : ℕ) :
    W.torsionCoords Ω m ⊆ W.torsionCoords Ω (m * n) :=
  W.torsionCoords_mono_dvd Ω (dvd_mul_right m n)

/-- Right multiplicativity inclusion for affine torsion coordinates. -/
theorem torsionCoords_subset_mul_right (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (m n : ℕ) :
    W.torsionCoords Ω n ⊆ W.torsionCoords Ω (m * n) :=
  W.torsionCoords_mono_dvd Ω (dvd_mul_left n m)

private lemma image_torsionCoords_subset (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    σ '' W.torsionCoords Ω n ⊆ W.torsionCoords Ω n := by
  rintro _ ⟨z, ⟨x, y, h, hP, hz⟩, rfl⟩
  have hns : (W.toAffine.baseChange Ω).Nonsingular (σ x) (σ y) := by
    rw [← WeierstrassCurve.Affine.map_baseChange W.toAffine σ.toAlgHom]
    exact (Affine.map_nonsingular (W.toAffine.baseChange Ω) σ.toAlgHom.injective x y).mpr h
  have hmap :
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom (.some x y h) =
        .some (σ x) (σ y) hns :=
    Affine.Point.map_some σ.toAlgHom h
  have hP' : Affine.Point.some (σ x) (σ y) hns ∈ W.torsionSubgroup Ω n := by
    rw [← hmap, mem_torsionSubgroup_iff, ← map_nsmul, mem_torsionSubgroup_iff.mp hP, map_zero]
  refine ⟨σ x, σ y, hns, hP', ?_⟩
  rcases hz with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The affine `n`-torsion coordinates are invariant under every `K`-automorphism of `Ω`. -/
theorem image_torsionCoords (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    σ '' W.torsionCoords Ω n = W.torsionCoords Ω n := by
  refine le_antisymm (image_torsionCoords_subset W Ω σ n) ?_
  intro z hz
  exact ⟨σ.symm z, image_torsionCoords_subset W Ω σ.symm n ⟨z, hz, rfl⟩, σ.apply_symm_apply z⟩

/-- The `n`-torsion point field `K(E[n])` inside `Ω`, generated over `K` by the affine
coordinates of `E(Ω)[n]`. -/
@[expose] def torsionField (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K (W.torsionCoords Ω n)

/-- Unfolding lemma for `WeierstrassCurve.torsionField`. -/
theorem torsionField_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    W.torsionField Ω n = IntermediateField.adjoin K (W.torsionCoords Ω n) :=
  rfl

/-- Every coordinate in `W.torsionCoords Ω n` lies in `W.torsionField Ω n`. -/
theorem mem_torsionField_of_mem_torsionCoords {W : WeierstrassCurve K} {Ω : Type*} [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] {n : ℕ} {z : Ω} (hz : z ∈ W.torsionCoords Ω n) :
    z ∈ W.torsionField Ω n :=
  IntermediateField.subset_adjoin K (W.torsionCoords Ω n) hz

/-- The `x`-coordinate of an affine `n`-torsion point lies in `W.torsionField Ω n`. -/
theorem x_mem_torsionField_of_mem_torsionSubgroup {W : WeierstrassCurve K} {Ω : Type*} [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] {n : ℕ} {x y : Ω} {h : (W.baseChange Ω).toAffine.Nonsingular x y}
    (hP : Affine.Point.some x y h ∈ W.torsionSubgroup Ω n) :
    x ∈ W.torsionField Ω n :=
  mem_torsionField_of_mem_torsionCoords ⟨x, y, h, hP, Or.inl rfl⟩

/-- The `y`-coordinate of an affine `n`-torsion point lies in `W.torsionField Ω n`. -/
theorem y_mem_torsionField_of_mem_torsionSubgroup {W : WeierstrassCurve K} {Ω : Type*} [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] {n : ℕ} {x y : Ω} {h : (W.baseChange Ω).toAffine.Nonsingular x y}
    (hP : Affine.Point.some x y h ∈ W.torsionSubgroup Ω n) :
    y ∈ W.torsionField Ω n :=
  mem_torsionField_of_mem_torsionCoords ⟨x, y, h, hP, Or.inr rfl⟩

/-- The `1`-torsion field is the bottom intermediate field `⊥`. -/
@[simp]
theorem torsionField_one (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] :
    W.torsionField Ω 1 = ⊥ := by
  rw [torsionField_def, torsionCoords_one, IntermediateField.adjoin_empty]

/-- If `m ∣ n`, then `K(E[m]) ≤ K(E[n])`. -/
theorem torsionField_mono_dvd (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {m n : ℕ} (hmn : m ∣ n) :
    W.torsionField Ω m ≤ W.torsionField Ω n :=
  IntermediateField.adjoin.mono K (W.torsionCoords Ω m) (W.torsionCoords Ω n)
    (W.torsionCoords_mono_dvd Ω hmn)

/-- The compositum `K(E[m]) ⊔ K(E[n])` is always contained in `K(E[m * n])`. -/
theorem sup_torsionField_le_torsionField_mul (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (m n : ℕ) :
    W.torsionField Ω m ⊔ W.torsionField Ω n ≤ W.torsionField Ω (m * n) :=
  sup_le (W.torsionField_mono_dvd Ω (dvd_mul_right m n))
    (W.torsionField_mono_dvd Ω (dvd_mul_left n m))

private lemma torsionSubgroup_le_range_map_of_torsionField_le (W : WeierstrassCurve K)
    {Ω : Type*} [Field Ω] [DecidableEq Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    [DecidableEq L] {k : ℕ} (hk : W.torsionField Ω k ≤ L) :
    W.torsionSubgroup Ω k ≤
      (Affine.Point.map (W' := W.toAffine) (IsScalarTower.toAlgHom K L Ω)).range := by
  intro P hP
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · have hx : x ∈ L := hk (x_mem_torsionField_of_mem_torsionSubgroup hP)
    have hy : y ∈ L := hk (y_mem_torsionField_of_mem_torsionSubgroup hP)
    have hcurve :
        (W.baseChange L).toAffine.map (algebraMap L Ω) = (W.baseChange Ω).toAffine :=
      congrArg WeierstrassCurve.toAffine (W.map_baseChange (IsScalarTower.toAlgHom K L Ω))
    have hns : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine (Affine.map_nonsingular (W.baseChange L).toAffine
        (algebraMap L Ω).injective ⟨x, hx⟩ ⟨y, hy⟩).mp ?_
      rw [hcurve]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ hns, ?_⟩
    exact Affine.Point.map_some (IsScalarTower.toAlgHom K L Ω) hns

/-- For coprime `m` and `n`, `K(E[m * n]) = K(E[m]) ⊔ K(E[n])`. -/
theorem torsionField_mul_of_coprime (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {m n : ℕ} (hmn : m.Coprime n) :
    W.torsionField Ω (m * n) = W.torsionField Ω m ⊔ W.torsionField Ω n := by
  classical
  refine le_antisymm ?_ (W.sup_torsionField_le_torsionField_mul Ω m n)
  set L : IntermediateField K Ω := W.torsionField Ω m ⊔ W.torsionField Ω n
  rw [torsionField_def, IntermediateField.adjoin_le_iff]
  rintro z ⟨x, y, h, hP, hz⟩
  have hsub :
      W.torsionSubgroup Ω (m * n) ≤
        (Affine.Point.map (W' := W.toAffine) (IsScalarTower.toAlgHom K L Ω)).range := by
    rw [W.torsionSubgroup_mul_of_coprime Ω hmn]
    exact sup_le (torsionSubgroup_le_range_map_of_torsionField_le W L le_sup_left)
      (torsionSubgroup_le_range_map_of_torsionField_le W L le_sup_right)
  obtain ⟨PL, hPL⟩ := hsub hP
  rcases PL with _ | ⟨xL, yL, hL⟩
  · rw [← Affine.Point.zero_def, map_zero] at hPL
    exact absurd hPL.symm (Affine.Point.some_ne_zero _)
  · rw [Affine.Point.map_some] at hPL
    obtain ⟨hx, hy⟩ := Affine.Point.some.inj hPL
    rcases hz with rfl | rfl
    · exact hx ▸ xL.2
    · exact hy ▸ yL.2

/-- Every `K`-automorphism of `Ω` maps `W.torsionField Ω n` onto itself. -/
theorem map_torsionField (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    (W.torsionField Ω n).map σ.toAlgHom = W.torsionField Ω n := by
  rw [torsionField_def, IntermediateField.adjoin_map]
  change IntermediateField.adjoin K (⇑σ '' W.torsionCoords Ω n) =
    IntermediateField.adjoin K (W.torsionCoords Ω n)
  rw [W.image_torsionCoords Ω σ n]

/-- Predicate asserting that all `n`-torsion points of `W` in `Ω` are rational over `K`. -/
@[expose] def AllTorsionDefinedOver (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) : Prop :=
  W.torsionField Ω n = ⊥

/-- Unfolding lemma for `WeierstrassCurve.AllTorsionDefinedOver`. -/
theorem allTorsionDefinedOver_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    W.AllTorsionDefinedOver Ω n ↔ W.torsionField Ω n = ⊥ :=
  Iff.rfl

/-- All `n`-torsion points in `Ω` are defined over `K` iff their affine coordinates lie in the
image of `algebraMap K Ω`. -/
theorem allTorsionDefinedOver_iff (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    W.AllTorsionDefinedOver Ω n ↔
      ∀ (x y : Ω) (h : (W.baseChange Ω).toAffine.Nonsingular x y),
        Affine.Point.some x y h ∈ W.torsionSubgroup Ω n →
          x ∈ Set.range (algebraMap K Ω) ∧ y ∈ Set.range (algebraMap K Ω) := by
  rw [allTorsionDefinedOver_def, torsionField_def, IntermediateField.adjoin_eq_bot_iff]
  constructor
  · intro h x y hns hP
    have hx : x ∈ (⊥ : IntermediateField K Ω) := h ⟨x, y, hns, hP, Or.inl rfl⟩
    have hy : y ∈ (⊥ : IntermediateField K Ω) := h ⟨x, y, hns, hP, Or.inr rfl⟩
    exact ⟨IntermediateField.mem_bot.mp hx, IntermediateField.mem_bot.mp hy⟩
  · rintro h z ⟨x, y, hns, hP, hz⟩
    obtain ⟨hx, hy⟩ := h x y hns hP
    rcases hz with rfl | rfl
    · exact IntermediateField.mem_bot.mpr hx
    · exact IntermediateField.mem_bot.mpr hy

/-- All `1`-torsion is trivially defined over `K`. -/
@[simp]
theorem allTorsionDefinedOver_one (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] :
    W.AllTorsionDefinedOver Ω 1 :=
  W.torsionField_one Ω

/-- `AllTorsionDefinedOver` passes to divisors `m ∣ n`. -/
theorem AllTorsionDefinedOver.of_dvd {W : WeierstrassCurve K} {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {m n : ℕ} (h : W.AllTorsionDefinedOver Ω n) (hmn : m ∣ n) :
    W.AllTorsionDefinedOver Ω m := by
  rw [allTorsionDefinedOver_def] at h ⊢
  exact le_bot_iff.mp ((W.torsionField_mono_dvd Ω hmn).trans (le_of_eq h))

/-- `AllTorsionDefinedOver` is closed under coprime products. -/
theorem AllTorsionDefinedOver.mul {W : WeierstrassCurve K} {Ω : Type*} [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {m n : ℕ} (hm : W.AllTorsionDefinedOver Ω m) (hn : W.AllTorsionDefinedOver Ω n)
    (hmn : m.Coprime n) :
    W.AllTorsionDefinedOver Ω (m * n) := by
  rw [allTorsionDefinedOver_def] at hm hn ⊢
  rw [W.torsionField_mul_of_coprime Ω hmn, hm, hn, sup_idem]

end TorsionField

section ModLGalois

variable {K : Type*} [Field K]

/-- The additive automorphism of `W.torsionSubgroup Ω n` induced by `σ : Ω ≃ₐ[K] Ω`. -/
@[expose] noncomputable def galoisTorsionAction (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (n : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    W.torsionSubgroup Ω n ≃+ W.torsionSubgroup Ω n where
  toFun P := ⟨Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.1, by
    rw [mem_torsionSubgroup_iff (Ω := Ω) (n := n), ← map_nsmul,
      mem_torsionSubgroup_iff.mp P.2, map_zero]⟩
  invFun P := ⟨Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom P.1, by
    rw [mem_torsionSubgroup_iff (Ω := Ω) (n := n), ← map_nsmul,
      mem_torsionSubgroup_iff.mp P.2, map_zero]⟩
  left_inv P := Subtype.ext <| by
    have hid : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id K Ω :=
      AlgHom.ext fun a ↦ σ.symm_apply_apply a
    calc
      Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom
          (Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.1)
        = Affine.Point.map (W' := W.toAffine) (σ.symm.toAlgHom.comp σ.toAlgHom) P.1 :=
          Affine.Point.map_map σ.toAlgHom σ.symm.toAlgHom P.1
      _ = Affine.Point.map (W' := W.toAffine) (AlgHom.id K Ω) P.1 := by rw [hid]
      _ = P.1 := Affine.Point.map_id P.1
  right_inv P := Subtype.ext <| by
    have hid : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id K Ω :=
      AlgHom.ext fun a ↦ σ.apply_symm_apply a
    calc
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom
          (Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom P.1)
        = Affine.Point.map (W' := W.toAffine) (σ.toAlgHom.comp σ.symm.toAlgHom) P.1 :=
          Affine.Point.map_map σ.symm.toAlgHom σ.toAlgHom P.1
      _ = Affine.Point.map (W' := W.toAffine) (AlgHom.id K Ω) P.1 := by rw [hid]
      _ = P.1 := Affine.Point.map_id P.1
  map_add' P Q := Subtype.ext <|
    map_add (Affine.Point.map (W' := W.toAffine) σ.toAlgHom) P.1 Q.1

/-- Underlying point of `W.galoisTorsionAction Ω n σ P`. -/
@[simp]
theorem coe_galoisTorsionAction_apply (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) (σ : Ω ≃ₐ[K] Ω) (P : W.torsionSubgroup Ω n) :
    (W.galoisTorsionAction Ω n σ P : (W.baseChange Ω).toAffine.Point) =
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom (P : (W.baseChange Ω).toAffine.Point) :=
  rfl

/-- Inverse of `W.galoisTorsionAction Ω n σ` acts via `σ.symm`. -/
@[simp]
theorem coe_galoisTorsionAction_symm_apply (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (n : ℕ) (σ : Ω ≃ₐ[K] Ω) (P : W.torsionSubgroup Ω n) :
    ((W.galoisTorsionAction Ω n σ).symm P : (W.baseChange Ω).toAffine.Point) =
      Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom (P : (W.baseChange Ω).toAffine.Point) :=
  rfl

/-- The identity automorphism acts trivially on `W.torsionSubgroup Ω n`. -/
@[simp]
theorem galoisTorsionAction_one (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) :
    W.galoisTorsionAction Ω n 1 = AddEquiv.refl _ := by
  ext P
  rw [coe_galoisTorsionAction_apply]
  exact Affine.Point.map_id P.1

/-- Composition law for `W.galoisTorsionAction`. -/
@[simp]
theorem galoisTorsionAction_mul (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (n : ℕ) (σ τ : Ω ≃ₐ[K] Ω) :
    W.galoisTorsionAction Ω n (σ * τ) =
      (W.galoisTorsionAction Ω n τ).trans (W.galoisTorsionAction Ω n σ) := by
  ext P
  simp only [AddEquiv.trans_apply, coe_galoisTorsionAction_apply]
  exact (Affine.Point.map_map τ.toAlgHom σ.toAlgHom P.1).symm

/-- Bundled `l`-torsion point of `W` over `Ω`, equipped with a canonical `ZMod l`-module
structure for every `l : ℕ` (in particular, a vector space over `𝔽_l` when `l` is prime). -/
@[ext]
structure TorsionPoint (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) where
  /-- The underlying affine point of `W` over `Ω`. -/
  val : (W.baseChange Ω).toAffine.Point
  /-- The point is killed by `l`. -/
  isTorsion : (l : ℤ) • val = 0

namespace TorsionPoint

variable {W : WeierstrassCurve K} {Ω : Type*} [Field Ω] [DecidableEq Ω] [Algebra K Ω] {l : ℕ}

theorem val_injective : Function.Injective (val : W.TorsionPoint Ω l → _) :=
  fun _ _ h ↦ TorsionPoint.ext h

instance : Zero (W.TorsionPoint Ω l) := ⟨⟨0, zsmul_zero _⟩⟩

instance : Add (W.TorsionPoint Ω l) :=
  ⟨fun P Q ↦ ⟨P.val + Q.val, by rw [zsmul_add, P.isTorsion, Q.isTorsion, add_zero]⟩⟩

instance : Neg (W.TorsionPoint Ω l) :=
  ⟨fun P ↦ ⟨-P.val, by rw [zsmul_neg, P.isTorsion, neg_zero]⟩⟩

instance : Sub (W.TorsionPoint Ω l) :=
  ⟨fun P Q ↦ ⟨P.val - Q.val, by rw [zsmul_sub, P.isTorsion, Q.isTorsion, sub_zero]⟩⟩

instance : SMul ℕ (W.TorsionPoint Ω l) :=
  ⟨fun n P ↦ ⟨n • P.val, by rw [← natCast_zsmul, zsmul_comm, P.isTorsion, zsmul_zero]⟩⟩

instance : SMul ℤ (W.TorsionPoint Ω l) :=
  ⟨fun n P ↦ ⟨n • P.val, by rw [zsmul_comm, P.isTorsion, zsmul_zero]⟩⟩

@[simp] theorem val_zero : (0 : W.TorsionPoint Ω l).val = 0 := rfl

@[simp] theorem val_add (P Q : W.TorsionPoint Ω l) : (P + Q).val = P.val + Q.val := rfl

@[simp] theorem val_neg (P : W.TorsionPoint Ω l) : (-P).val = -P.val := rfl

@[simp] theorem val_sub (P Q : W.TorsionPoint Ω l) : (P - Q).val = P.val - Q.val := rfl

@[simp] theorem val_nsmul (n : ℕ) (P : W.TorsionPoint Ω l) : (n • P).val = n • P.val := rfl

@[simp] theorem val_zsmul (n : ℤ) (P : W.TorsionPoint Ω l) : (n • P).val = n • P.val := rfl

instance : AddCommGroup (W.TorsionPoint Ω l) :=
  val_injective.addCommGroup val val_zero val_add val_neg val_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module (ZMod l) (W.TorsionPoint Ω l) :=
  AddCommGroup.zmodModule fun P ↦ by
    ext
    rw [val_nsmul, val_zero, ← natCast_zsmul]
    exact P.isTorsion

end TorsionPoint

/-- Additive equivalence between `W.TorsionPoint Ω n` and `W.torsionSubgroup Ω n`. -/
@[expose] def torsionPointEquivTorsionSubgroup (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (n : ℕ) :
    W.TorsionPoint Ω n ≃+ W.torsionSubgroup Ω n where
  toFun P := ⟨P.val, (W.mem_torsionSubgroup_iff_zsmul (Ω := Ω) (n := n)).mpr P.isTorsion⟩
  invFun P := ⟨P.1, (W.mem_torsionSubgroup_iff_zsmul (Ω := Ω) (n := n)).mp P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Underlying affine point of `W.torsionPointEquivTorsionSubgroup Ω n P`. -/
@[simp]
theorem coe_torsionPointEquivTorsionSubgroup_apply (W : WeierstrassCurve K) (Ω : Type*)
    [Field Ω] [DecidableEq Ω] [Algebra K Ω] (n : ℕ) (P : W.TorsionPoint Ω n) :
    ((W.torsionPointEquivTorsionSubgroup Ω n P : W.torsionSubgroup Ω n) :
      (W.baseChange Ω).toAffine.Point) = P.val :=
  rfl

/-- Underlying affine point of `(W.torsionPointEquivTorsionSubgroup Ω n).symm P`. -/
@[simp]
theorem torsionPointEquivTorsionSubgroup_symm_apply_val (W : WeierstrassCurve K) (Ω : Type*)
    [Field Ω] [DecidableEq Ω] [Algebra K Ω] (n : ℕ) (P : W.torsionSubgroup Ω n) :
    ((W.torsionPointEquivTorsionSubgroup Ω n).symm P).val =
      (P : (W.baseChange Ω).toAffine.Point) :=
  rfl

private noncomputable def galoisTorsionPointAddEquiv (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    W.TorsionPoint Ω l ≃+ W.TorsionPoint Ω l :=
  (W.torsionPointEquivTorsionSubgroup Ω l).trans
    ((W.galoisTorsionAction Ω l σ).trans (W.torsionPointEquivTorsionSubgroup Ω l).symm)

private noncomputable def galoisTorsionPointLinearEquiv (W : WeierstrassCurve K) (Ω : Type*)
    [Field Ω] [DecidableEq Ω] [Algebra K Ω] (l : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    W.TorsionPoint Ω l ≃ₗ[ZMod l] W.TorsionPoint Ω l :=
  { (galoisTorsionPointAddEquiv W Ω l σ).toAddMonoidHom.toZModLinearMap l with
    invFun := galoisTorsionPointAddEquiv W Ω l σ.symm
    left_inv := fun P ↦ by
      ext
      change (W.galoisTorsionAction Ω l σ.symm (W.galoisTorsionAction Ω l σ _)).1 = P.val
      rw [coe_galoisTorsionAction_apply, coe_galoisTorsionAction_apply, Affine.Point.map_map]
      have hid : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id K Ω :=
        AlgHom.ext fun a ↦ σ.symm_apply_apply a
      rw [hid]
      exact Affine.Point.map_id _
    right_inv := fun P ↦ by
      ext
      change (W.galoisTorsionAction Ω l σ (W.galoisTorsionAction Ω l σ.symm _)).1 = P.val
      rw [coe_galoisTorsionAction_apply, coe_galoisTorsionAction_apply, Affine.Point.map_map]
      have hid : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id K Ω :=
        AlgHom.ext fun a ↦ σ.apply_symm_apply a
      rw [hid]
      exact Affine.Point.map_id _ }

/-- The mod-`l` Galois representation `Aut_K(Ω) →* Aut_{ZMod l}(W(Ω)[l])`. -/
noncomputable def modLGaloisRep (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) :
    (Ω ≃ₐ[K] Ω) →* (W.TorsionPoint Ω l ≃ₗ[ZMod l] W.TorsionPoint Ω l) where
  toFun := galoisTorsionPointLinearEquiv W Ω l
  map_one' := by
    ext P : 2
    change (W.galoisTorsionAction Ω l 1 _).1 = P.val
    rw [W.galoisTorsionAction_one Ω l]
    rfl
  map_mul' σ τ := by
    ext P : 2
    change (W.galoisTorsionAction Ω l (σ * τ) _).1 =
      (W.galoisTorsionAction Ω l σ (W.galoisTorsionAction Ω l τ _)).1
    rw [W.galoisTorsionAction_mul Ω l σ τ]
    rfl

/-- Underlying affine point of `W.modLGaloisRep Ω l σ P`. -/
@[simp]
theorem modLGaloisRep_apply_val (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) (σ : Ω ≃ₐ[K] Ω) (P : W.TorsionPoint Ω l) :
    (W.modLGaloisRep Ω l σ P).val = Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val :=
  W.coe_galoisTorsionAction_apply Ω l σ _

/-- Underlying affine point of `(W.modLGaloisRep Ω l σ).symm P`. -/
@[simp]
theorem modLGaloisRep_symm_apply_val (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) (σ : Ω ≃ₐ[K] Ω) (P : W.TorsionPoint Ω l) :
    ((W.modLGaloisRep Ω l σ).symm P).val =
      Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom P.val :=
  W.coe_galoisTorsionAction_apply Ω l σ.symm _

/-- The mod-`l` Galois representation maps `1` to the identity linear equivalence. -/
theorem modLGaloisRep_one (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) :
    W.modLGaloisRep Ω l 1 = LinearEquiv.refl (ZMod l) _ :=
  map_one _

/-- The mod-`l` Galois representation preserves multiplication. -/
theorem modLGaloisRep_mul (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) (σ τ : Ω ≃ₐ[K] Ω) :
    W.modLGaloisRep Ω l (σ * τ) = W.modLGaloisRep Ω l σ * W.modLGaloisRep Ω l τ :=
  map_mul _ σ τ

/-- Surjectivity of the mod-`l` Galois representation onto `Aut_{ZMod l}(W(Ω)[l])`.
Note: this predicate does not bundle ellipticity of `W`, primality of `l`, or rank-`2` full
`l`-torsion; see `ModLGaloisRepSurjectiveFull` for the non-degenerate version. -/
@[expose] def ModLGaloisRepSurjective (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) : Prop :=
  Function.Surjective (W.modLGaloisRep Ω l)

/-- Unfolding lemma for `WeierstrassCurve.ModLGaloisRepSurjective`. -/
theorem modLGaloisRepSurjective_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) :
    W.ModLGaloisRepSurjective Ω l ↔ Function.Surjective (W.modLGaloisRep Ω l) :=
  Iff.rfl

/-- Containment of determinant-`1` automorphisms of `W.TorsionPoint Ω l` in the image of the
mod-`l` Galois representation. Note: this predicate does not bundle ellipticity of `W`, primality
of `l`, or rank-`2` full `l`-torsion; see `ModLGaloisRepContainsSL2Full` for the non-degenerate
version. -/
@[expose] def ModLGaloisRepContainsSL2 (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) : Prop :=
  ∀ g : W.TorsionPoint Ω l ≃ₗ[ZMod l] W.TorsionPoint Ω l,
    LinearMap.det g.toLinearMap = 1 → g ∈ Set.range (W.modLGaloisRep Ω l)

/-- Unfolding lemma for `WeierstrassCurve.ModLGaloisRepContainsSL2`. -/
theorem modLGaloisRepContainsSL2_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) :
    W.ModLGaloisRepContainsSL2 Ω l ↔
      ∀ g : W.TorsionPoint Ω l ≃ₗ[ZMod l] W.TorsionPoint Ω l,
        LinearMap.det g.toLinearMap = 1 → g ∈ Set.range (W.modLGaloisRep Ω l) :=
  Iff.rfl

/-- Surjectivity of the mod-`l` Galois representation onto `Aut_{ZMod l}(W(Ω)[l])` implies its
image contains all determinant-`1` automorphisms of `W(Ω)[l]`. -/
theorem ModLGaloisRepSurjective.containsSL2 {W : WeierstrassCurve K} {Ω : Type*} [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] {l : ℕ} (h : W.ModLGaloisRepSurjective Ω l) :
    W.ModLGaloisRepContainsSL2 Ω l :=
  fun g _ ↦ h g

/-- Non-degeneracy predicate asserting that `W` is elliptic, `l` is prime, and the `l`-torsion
module `W.TorsionPoint Ω l` is isomorphic over `ZMod l` to `(ZMod l)²`. -/
@[expose] def HasFullTorsion (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) : Prop :=
  W.IsElliptic ∧ l.Prime ∧ Nonempty (W.TorsionPoint Ω l ≃ₗ[ZMod l] (Fin 2 → ZMod l))

/-- Unfolding lemma for `WeierstrassCurve.HasFullTorsion`. -/
theorem hasFullTorsion_def (W : WeierstrassCurve K) (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] (l : ℕ) :
    W.HasFullTorsion Ω l ↔
      W.IsElliptic ∧ l.Prime ∧ Nonempty (W.TorsionPoint Ω l ≃ₗ[ZMod l] (Fin 2 → ZMod l)) :=
  Iff.rfl

/-- Non-degenerate surjectivity of the mod-`l` Galois representation: `W` is elliptic with full
prime `l`-torsion `(ZMod l)²` over `Ω`, and `W.modLGaloisRep Ω l` is surjective onto
`Aut_{ZMod l}(W(Ω)[l]) ≃ GL₂(𝔽_l)`. -/
@[expose] def ModLGaloisRepSurjectiveFull (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) : Prop :=
  W.HasFullTorsion Ω l ∧ W.ModLGaloisRepSurjective Ω l

/-- Non-degenerate `SL₂`-containment for the mod-`l` Galois representation: `W` is elliptic with
full prime `l`-torsion `(ZMod l)²` over `Ω`, and every determinant-`1` automorphism of
`W.TorsionPoint Ω l` lies in the image of `W.modLGaloisRep Ω l`. -/
@[expose] def ModLGaloisRepContainsSL2Full (W : WeierstrassCurve K) (Ω : Type*) [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] (l : ℕ) : Prop :=
  W.HasFullTorsion Ω l ∧ W.ModLGaloisRepContainsSL2 Ω l

/-- Non-degenerate surjectivity implies non-degenerate `SL₂`-containment. -/
theorem ModLGaloisRepSurjectiveFull.containsSL2Full {W : WeierstrassCurve K} {Ω : Type*} [Field Ω]
    [DecidableEq Ω] [Algebra K Ω] {l : ℕ} (h : W.ModLGaloisRepSurjectiveFull Ω l) :
    W.ModLGaloisRepContainsSL2Full Ω l :=
  ⟨h.1, h.2.containsSL2⟩

/-- Non-degenerate surjectivity implies `ModLGaloisRepSurjective`. -/
theorem ModLGaloisRepSurjectiveFull.toModLGaloisRepSurjective {W : WeierstrassCurve K} {Ω : Type*}
    [Field Ω] [DecidableEq Ω] [Algebra K Ω] {l : ℕ} (h : W.ModLGaloisRepSurjectiveFull Ω l) :
    W.ModLGaloisRepSurjective Ω l :=
  h.2

/-- Non-degenerate `SL₂`-containment implies `ModLGaloisRepContainsSL2`. -/
theorem ModLGaloisRepContainsSL2Full.toModLGaloisRepContainsSL2 {W : WeierstrassCurve K}
    {Ω : Type*} [Field Ω] [DecidableEq Ω] [Algebra K Ω] {l : ℕ}
    (h : W.ModLGaloisRepContainsSL2Full Ω l) :
    W.ModLGaloisRepContainsSL2 Ω l :=
  h.2

end ModLGalois

section ModuliAndIsogeny

variable {K : Type*} [Field K]

/-- The `j`-field of moduli `ℚ(j(W))` inside `K`. -/
@[expose] noncomputable def jFieldOfModuli (W : WeierstrassCurve K) [W.IsElliptic] [Algebra ℚ K] :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {W.j}

/-- Unfolding lemma for `WeierstrassCurve.jFieldOfModuli`. -/
theorem jFieldOfModuli_def (W : WeierstrassCurve K) [W.IsElliptic] [Algebra ℚ K] :
    W.jFieldOfModuli = IntermediateField.adjoin ℚ {W.j} :=
  rfl

/-- The `j`-invariant of `W` belongs to `W.jFieldOfModuli`. -/
theorem j_mem_jFieldOfModuli (W : WeierstrassCurve K) [W.IsElliptic] [Algebra ℚ K] :
    W.j ∈ W.jFieldOfModuli :=
  IntermediateField.subset_adjoin ℚ {W.j} (Set.mem_singleton W.j)

/-- `W.jFieldOfModuli = ⊥` iff `W.j` is rational over `ℚ`. -/
theorem jFieldOfModuli_eq_bot_iff (W : WeierstrassCurve K) [W.IsElliptic] [Algebra ℚ K] :
    W.jFieldOfModuli = ⊥ ↔ W.j ∈ Set.range (algebraMap ℚ K) := by
  rw [jFieldOfModuli_def, IntermediateField.adjoin_eq_bot_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, IntermediateField.mem_bot]

/-- Every elliptic curve over `ℚ` has `jFieldOfModuli = ⊥`. -/
@[simp]
theorem jFieldOfModuli_rat (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    W.jFieldOfModuli = ⊥ :=
  (jFieldOfModuli_eq_bot_iff W).mpr ⟨W.j, rfl⟩

/-- Existence of a `K`-rational isogeny of degree `l` from `W` to some elliptic curve `W'`
defined over `K`. -/
@[expose] def HasRationalIsogenyOfDegree (W : WeierstrassCurve K) (l : ℕ) : Prop :=
  W.IsElliptic ∧
    ∃ (W' : WeierstrassCurve K) (_ : W'.IsElliptic) (φ : TauCeti.Isogeny W.toAffine W'.toAffine),
      φ.degree = l

/-- Unfolding lemma for `WeierstrassCurve.HasRationalIsogenyOfDegree`. -/
theorem hasRationalIsogenyOfDegree_def (W : WeierstrassCurve K) (l : ℕ) :
    W.HasRationalIsogenyOfDegree l ↔
      W.IsElliptic ∧
        ∃ (W' : WeierstrassCurve K) (_ : W'.IsElliptic)
          (φ : TauCeti.Isogeny W.toAffine W'.toAffine), φ.degree = l :=
  Iff.rfl

/-- Every elliptic curve admits a `K`-rational isogeny of degree `1` (the identity). -/
@[simp]
theorem hasRationalIsogenyOfDegree_one (W : WeierstrassCurve K) [hW : W.IsElliptic] :
    W.HasRationalIsogenyOfDegree 1 :=
  ⟨hW, W, hW, TauCeti.Isogeny.id W.toAffine, TauCeti.Isogeny.degree_id W.toAffine⟩

/-- A `K`-rational isogeny has positive degree. -/
theorem HasRationalIsogenyOfDegree.pos {W : WeierstrassCurve K} {l : ℕ}
    (h : W.HasRationalIsogenyOfDegree l) :
    0 < l := by
  obtain ⟨_, _, _, φ, rfl⟩ := h
  exact φ.degree_pos

/-- No elliptic curve admits a `K`-rational isogeny of degree `0`. -/
@[simp]
theorem not_hasRationalIsogenyOfDegree_zero (W : WeierstrassCurve K) :
    ¬ W.HasRationalIsogenyOfDegree 0 :=
  fun h ↦ Nat.ne_of_gt h.pos rfl

/-- Composition of `K`-rational isogenies multiplies their degrees. -/
theorem HasRationalIsogenyOfDegree.mul {W₁ W₂ : WeierstrassCurve K} [hW₁ : W₁.IsElliptic]
    {l₁ l₂ : ℕ} (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) (hφ : φ.degree = l₁)
    (h₂ : W₂.HasRationalIsogenyOfDegree l₂) :
    W₁.HasRationalIsogenyOfDegree (l₁ * l₂) := by
  obtain ⟨_, W₃, hW₃, ψ, hψ⟩ := h₂
  exact ⟨hW₁, W₃, hW₃, ψ.comp φ, by rw [TauCeti.Isogeny.degree_comp, hψ, hφ, mul_comm]⟩

end ModuliAndIsogeny

section CoreUniformization

/-- Discreteness of the commensurator of a subgroup `Γ ≤ SL(2, ℝ)`. -/
@[expose]
def HasDiscreteCommensurator (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  DiscreteTopology
    (Subgroup.Commensurable.commensurator Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ))

/-- Unfolding lemma for `WeierstrassCurve.HasDiscreteCommensurator`. -/
theorem hasDiscreteCommensurator_def (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :
    HasDiscreteCommensurator Γ ↔
      DiscreteTopology
        (Subgroup.Commensurable.commensurator Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :=
  Iff.rfl

/-- Analytic uniformization of the punctured affine elliptic curve `E(ℂ) \ {O}` by `ℍ / Γ`:
`W` is elliptic, `Γ ≤ SL(2, ℝ)` is discrete, and there exists an unramified holomorphic
covering map `τ ↦ (f₁ τ, f₂ τ)` from `ℍ` onto `W.toAffine.Nonsingular` whose fibers coincide
with `Γ`-orbits. -/
@[expose] def IsPuncturedEllipticUniformization (W : WeierstrassCurve ℂ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  W.IsElliptic ∧
    DiscreteTopology (Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) ∧
      ∃ (f₁ f₂ : ℂ → ℂ),
        DifferentiableOn ℂ f₁ {z : ℂ | 0 < z.im} ∧
        DifferentiableOn ℂ f₂ {z : ℂ | 0 < z.im} ∧
        (∀ τ : UpperHalfPlane, deriv f₁ (τ : ℂ) ≠ 0 ∨ deriv f₂ (τ : ℂ) ≠ 0) ∧
        (∀ τ : UpperHalfPlane, W.toAffine.Nonsingular (f₁ (τ : ℂ)) (f₂ (τ : ℂ))) ∧
        (∀ x y : ℂ, W.toAffine.Nonsingular x y →
          ∃ τ : UpperHalfPlane, f₁ (τ : ℂ) = x ∧ f₂ (τ : ℂ) = y) ∧
        (∀ τ₁ τ₂ : UpperHalfPlane,
          (f₁ (τ₁ : ℂ), f₂ (τ₁ : ℂ)) = (f₁ (τ₂ : ℂ), f₂ (τ₂ : ℂ)) ↔
            ∃ γ ∈ Γ, γ • τ₁ = τ₂)

/-- Unfolding lemma for `WeierstrassCurve.IsPuncturedEllipticUniformization`. -/
theorem isPuncturedEllipticUniformization_def (W : WeierstrassCurve ℂ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :
    IsPuncturedEllipticUniformization W Γ ↔
      W.IsElliptic ∧
        DiscreteTopology (Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) ∧
          ∃ (f₁ f₂ : ℂ → ℂ),
            DifferentiableOn ℂ f₁ {z : ℂ | 0 < z.im} ∧
            DifferentiableOn ℂ f₂ {z : ℂ | 0 < z.im} ∧
            (∀ τ : UpperHalfPlane, deriv f₁ (τ : ℂ) ≠ 0 ∨ deriv f₂ (τ : ℂ) ≠ 0) ∧
            (∀ τ : UpperHalfPlane, W.toAffine.Nonsingular (f₁ (τ : ℂ)) (f₂ (τ : ℂ))) ∧
            (∀ x y : ℂ, W.toAffine.Nonsingular x y →
              ∃ τ : UpperHalfPlane, f₁ (τ : ℂ) = x ∧ f₂ (τ : ℂ) = y) ∧
            (∀ τ₁ τ₂ : UpperHalfPlane,
              (f₁ (τ₁ : ℂ), f₂ (τ₁ : ℂ)) = (f₁ (τ₂ : ℂ), f₂ (τ₂ : ℂ)) ↔
                ∃ γ ∈ Γ, γ • τ₁ = τ₂) :=
  Iff.rfl

/-- A Weierstrass curve `W` over a field `K` admits a core if `W` is elliptic and at every
complex embedding `ι : K →+* ℂ`, the punctured curve `(W.map ι)(ℂ) \ {O}` is holomorphically
uniformized by a Fuchsian group `Γ` with discrete commensurator. -/
@[expose] def AdmitsCore {K : Type*} [Field K] (W : WeierstrassCurve K) : Prop :=
  W.IsElliptic ∧
    ∀ (ι : K →+* ℂ),
      ∃ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ),
        IsPuncturedEllipticUniformization (W.map ι) Γ ∧ HasDiscreteCommensurator Γ

/-- Unfolding lemma for `WeierstrassCurve.AdmitsCore`. -/
theorem admitsCore_def {K : Type*} [Field K] (W : WeierstrassCurve K) :
    W.AdmitsCore ↔
      W.IsElliptic ∧
        ∀ (ι : K →+* ℂ),
          ∃ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ),
            IsPuncturedEllipticUniformization (W.map ι) Γ ∧ HasDiscreteCommensurator Γ :=
  Iff.rfl

private noncomputable def unipotentRatMat (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma unipotentRatMat_val (t : ℝ) :
    (unipotentRatMat t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] :=
  rfl

private lemma unipotentRatMat_inv (t : ℝ) :
    (unipotentRatMat t)⁻¹ = unipotentRatMat (-t) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentRatMat_val, Matrix.mul_apply, Fin.sum_univ_two]

private lemma unipotentRatMat_ne_one {t : ℝ} (ht : t ≠ 0) : unipotentRatMat t ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp only [unipotentRatMat_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne zero_ne_one]
    at h01
  exact ht h01

private lemma tendsto_unipotentRatMat :
    Filter.Tendsto (fun n : ℕ ↦ unipotentRatMat ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hcont : Continuous unipotentRatMat := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> continuity
  have h0 : unipotentRatMat 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotentRatMat_val]
  rw [← h0]
  refine (hcont.tendsto 0).comp ?_
  simpa [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0))

private lemma unipotent_conj_int_matrix_eq (m : ℕ) [NeZero m] (s : ℝ) (hs : s = 1 ∨ s = -1)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : A ∈ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m ^ 2)))).ker) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∀ i j,
        ((B.1 i j : ℤ) : ℝ) =
          (unipotentRatMat (s * ((1 : ℝ) / (m : ℝ))) *
            Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A *
            unipotentRatMat (-(s * ((1 : ℝ) / (m : ℝ))))).1 i j := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hA00 : ((A.1 0 0 : ℤ) : ZMod (m ^ 2)) = 1 :=
    congrFun (congrFun (congrArg Subtype.val hA) 0) 0
  have hA01 : ((A.1 0 1 : ℤ) : ZMod (m ^ 2)) = 0 :=
    congrFun (congrFun (congrArg Subtype.val hA) 0) 1
  have hA10 : ((A.1 1 0 : ℤ) : ZMod (m ^ 2)) = 0 :=
    congrFun (congrFun (congrArg Subtype.val hA) 1) 0
  have hA11 : ((A.1 1 1 : ℤ) : ZMod (m ^ 2)) = 1 :=
    congrFun (congrFun (congrArg Subtype.val hA) 1) 1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hA01 hA10
  have hA00' : ((A.1 0 0 - 1 : ℤ) : ZMod (m ^ 2)) = 0 := by push_cast; rw [hA00, sub_self]
  have hA11' : ((A.1 1 1 - 1 : ℤ) : ZMod (m ^ 2)) = 0 := by push_cast; rw [hA11, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hA00' hA11'
  obtain ⟨a, ha⟩ := hA00'
  obtain ⟨c, hc⟩ := hA10
  obtain ⟨d, hd⟩ := hA11'
  push_cast at ha hd
  have hA00_eq : A.1 0 0 = 1 + (m : ℤ) ^ 2 * a := by linarith
  have hA11_eq : A.1 1 1 = 1 + (m : ℤ) ^ 2 * d := by linarith
  set sZ : ℤ := if s = 1 then 1 else -1
  have hsZ_cast : (sZ : ℝ) = s := by rcases hs with rfl | rfl <;> norm_num [sZ]
  have hsZ_sq : sZ ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num [sZ]
  let Bmat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![A.1 0 0 + sZ * ((m : ℤ) * c), A.1 0 1 + sZ * ((m : ℤ) * (d - a)) - c;
       A.1 1 0, A.1 1 1 - sZ * ((m : ℤ) * c)]
  have hBmap :
      Bmat.map (Int.castRingHom ℝ) =
        ((unipotentRatMat (s * ((1 : ℝ) / (m : ℝ))) *
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A *
          unipotentRatMat (-(s * ((1 : ℝ) / (m : ℝ)))) :
            Matrix.SpecialLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Bmat, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.map_apply_coe,
        unipotentRatMat_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        hA00_eq, hA11_eq, hc] <;>
      push_cast <;>
      (try rw [hsZ_cast]) <;>
      field_simp [hm0] <;>
      rcases hs with rfl | rfl <;>
      ring
  have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two A.1]
    exact Matrix.SpecialLinearGroup.det_coe A
  have hc' : A.1 1 0 = (m : ℤ) ^ 2 * c := by
    push_cast at hc
    exact hc
  have hdetB : Bmat.det = 1 := by
    simp only [Bmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    rw [hc']
    have hdiff : A.1 1 1 - A.1 0 0 = (m : ℤ) ^ 2 * (d - a) := by linarith
    calc
      (A.1 0 0 + sZ * ((m : ℤ) * c)) * (A.1 1 1 - sZ * ((m : ℤ) * c)) -
          (A.1 0 1 + sZ * ((m : ℤ) * (d - a)) - c) * ((m : ℤ) ^ 2 * c)
        = (A.1 0 0 * A.1 1 1 - A.1 0 1 * ((m : ℤ) ^ 2 * c)) +
            sZ * (m : ℤ) * c * ((A.1 1 1 - A.1 0 0) - (m : ℤ) ^ 2 * (d - a)) +
            (1 - sZ ^ 2) * (m : ℤ) ^ 2 * c ^ 2 := by ring
      _ = 1 := by rw [← hc', hdetA, hdiff, hsZ_sq]; ring
  exact ⟨⟨Bmat, hdetB⟩, fun i j ↦ congrFun (congrFun hBmap i) j⟩

private lemma unipotent_inv_div_mem_commensurator_sl2z (m : ℕ) [NeZero m] :
    unipotentRatMat ((1 : ℝ) / (m : ℝ)) ∈
      Subgroup.Commensurable.commensurator
        (Subgroup.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ⊤) := by
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  let ι : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
  set Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) := Subgroup.map ι ⊤
  set g : Matrix.SpecialLinearGroup (Fin 2) ℝ := unipotentRatMat ((1 : ℝ) / (m : ℝ))
  set π : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod (m ^ 2)) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m ^ 2)))
  have hfin : π.ker.FiniteIndex := Subgroup.finiteIndex_ker π
  have hconj_mem :
      ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ),
        A ∈ π.ker →
          MulAut.conj (unipotentRatMat (s * ((1 : ℝ) / (m : ℝ)))) (ι A) ∈ Γ := by
    intro s hs A hA
    obtain ⟨B, hB⟩ := unipotent_conj_int_matrix_eq m s hs A hA
    refine ⟨B, Subgroup.mem_top B, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    rw [MulAut.conj_apply, unipotentRatMat_inv]
    simp only [ι, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, Int.coe_castRingHom]
    exact hB i j
  set Λ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) := Subgroup.map ι π.ker
  have hΛ_le_Γ : Λ ≤ Γ := Subgroup.map_mono le_top
  have hΛ_le_conj : Λ ≤ MulAut.conj g • Γ := by
    rintro _ ⟨A, hA, rfl⟩
    have hginv : unipotentRatMat ((-1 : ℝ) * ((1 : ℝ) / (m : ℝ))) = g⁻¹ := by
      rw [unipotentRatMat_inv]; congr 1; ring
    have hmem := hconj_mem (-1) (Or.inr rfl) A hA
    rw [hginv] at hmem
    refine ⟨MulAut.conj g⁻¹ (ι A), hmem, ?_⟩
    change (MulAut.conj g * MulAut.conj g⁻¹) (ι A) = ι A
    rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have hΛ_rel_Γ : Λ.IsFiniteRelIndex Γ := by
    have hker_rel : π.ker.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.mpr hfin
    exact hker_rel.map ι
  have hconjΛ_le : MulAut.conj g • Λ ≤ Γ := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    simpa [g] using hconj_mem 1 (Or.inl rfl) A hA
  have hconjΛ_rel : (MulAut.conj g • Λ).IsFiniteRelIndex (MulAut.conj g • Γ) :=
    hΛ_rel_Γ.map (MulAut.conj g).toMonoidHom
  exact ⟨Subgroup.isFiniteRelIndex_of_le_left Γ hΛ_le_conj,
    Subgroup.isFiniteRelIndex_of_le_left (MulAut.conj g • Γ) hconjΛ_le⟩

private lemma not_hasDiscreteCommensurator_of_unipotent_mem
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hmem : ∀ m : ℕ, [NeZero m] →
      unipotentRatMat ((1 : ℝ) / (m : ℝ)) ∈ Subgroup.Commensurable.commensurator Γ)
    (hdisc : HasDiscreteCommensurator Γ) :
    False := by
  let u : ℕ → (Subgroup.Commensurable.commensurator Γ :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :=
    fun n ↦ ⟨unipotentRatMat ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)), hmem (n + 1)⟩
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 1) :=
    tendsto_subtype_rng.mpr tendsto_unipotentRatMat
  have hopen1 : IsOpen ({(1 : (Subgroup.Commensurable.commensurator Γ :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)))} :
      Set (Subgroup.Commensurable.commensurator Γ :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℝ))) :=
    @isOpen_discrete _ _ hdisc _
  have hev := hu_tendsto.eventually (hopen1.mem_nhds rfl)
  obtain ⟨n, hn⟩ := hev.exists
  exact unipotentRatMat_ne_one (by positivity) (congrArg Subtype.val hn)

/-- The trivial subgroup `⊥ ≤ SL(2, ℝ)` has commensurator `⊤`, which is not discrete. -/
theorem not_hasDiscreteCommensurator_bot :
    ¬ HasDiscreteCommensurator (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :=
  not_hasDiscreteCommensurator_of_unipotent_mem fun m _ ↦ by
    have hbot :
        MulAut.conj (unipotentRatMat ((1 : ℝ) / (m : ℝ))) •
          (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) = ⊥ := by
      ext x
      simp
    rw [Subgroup.Commensurable.commensurator_mem_iff, hbot, Subgroup.Commensurable.bot_right_iff]
    infer_instance

/-- The commensurator of `SL(2, ℤ)` inside `SL(2, ℝ)` is not discrete, since every rational
unipotent matrix `[[1, 1/m], [0, 1]]` lies in it and converges to `1` as `m → ∞`. -/
theorem not_hasDiscreteCommensurator_sl2z :
    ¬ HasDiscreteCommensurator
      (Subgroup.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ⊤) :=
  not_hasDiscreteCommensurator_of_unipotent_mem fun m _ ↦
    unipotent_inv_div_mem_commensurator_sl2z m

end CoreUniformization

section Examples

private def congNumCurveRat : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

private instance : congNumCurveRat.IsElliptic := by
  rw [congNumCurveRat.isElliptic_iff]
  have hΔ : congNumCurveRat.Δ = 64 := by
    simp only [Δ, b₂, b₄, b₆, b₈, congNumCurveRat]
    ring
  rw [hΔ]
  norm_num

/-- Non-vacuity witness: on `y² = x³ - x` over `ℚ`, `(0, 0)` is a nonzero `2`-torsion point,
`0 ∈ torsionCoords`, and `jFieldOfModuli = ⊥`. -/
theorem exists_nontrivial_twoTorsion_and_rational_jField :
    ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic) (P : W.TorsionPoint ℚ 2),
      P ≠ 0 ∧ (0 : ℚ) ∈ W.torsionCoords ℚ 2 ∧ W.jFieldOfModuli = ⊥ := by
  have hns : (congNumCurveRat.baseChange ℚ).toAffine.Nonsingular 0 0 := by
    rw [Affine.nonsingular_zero]
    simp [congNumCurveRat]
  have h2 : (2 : ℤ) • (Affine.Point.some 0 0 hns :
      (congNumCurveRat.baseChange ℚ).toAffine.Point) = 0 := by
    have hneg : -(Affine.Point.some 0 0 hns :
        (congNumCurveRat.baseChange ℚ).toAffine.Point) = Affine.Point.some 0 0 hns := by
      rw [Affine.Point.neg_some]
      congr 1
      simp [Affine.negY, congNumCurveRat]
    calc
      (2 : ℤ) • (Affine.Point.some 0 0 hns :
          (congNumCurveRat.baseChange ℚ).toAffine.Point)
        = Affine.Point.some 0 0 hns + Affine.Point.some 0 0 hns := two_zsmul _
      _ = Affine.Point.some 0 0 hns + -Affine.Point.some 0 0 hns := by nth_rw 2 [← hneg]
      _ = 0 := add_neg_cancel _
  let P : congNumCurveRat.TorsionPoint ℚ 2 := ⟨Affine.Point.some 0 0 hns, h2⟩
  refine ⟨congNumCurveRat, inferInstance, P, ?_, ?_, jFieldOfModuli_rat congNumCurveRat⟩
  · intro hP0
    exact Affine.Point.some_ne_zero _ (congrArg TorsionPoint.val hP0)
  · exact ⟨0, 0, hns, (congNumCurveRat.mem_torsionSubgroup_iff_zsmul).mpr h2, Or.inl rfl⟩

/-- Negative witness for `jFieldOfModuli = ⊥`: an elliptic curve over `ℝ` with `j = √2` has
nontrivial `j`-field of moduli `ℚ(√2) ≠ ⊥`. -/
theorem exists_real_elliptic_jFieldOfModuli_ne_bot :
    ∃ (W : WeierstrassCurve ℝ) (_ : W.IsElliptic), W.jFieldOfModuli ≠ ⊥ := by
  set j₀ : ℝ := Real.sqrt 2
  have hj₀_sq : j₀ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hj₀_ne : j₀ ≠ 0 := by
    intro h
    rw [h] at hj₀_sq
    norm_num at hj₀_sq
  have hd_ne : j₀ - 1728 ≠ 0 := by
    intro h
    have : j₀ = 1728 := sub_eq_zero.mp h
    rw [this] at hj₀_sq
    norm_num at hj₀_sq
  let W : WeierstrassCurve ℝ := ⟨1, 0, 0, -36 / (j₀ - 1728), -1 / (j₀ - 1728)⟩
  have hc₄ : W.c₄ = j₀ / (j₀ - 1728) := by
    simp only [c₄, b₂, b₄, W]
    field_simp [hd_ne]
    ring
  have hΔ : W.Δ = j₀ ^ 2 / (j₀ - 1728) ^ 3 := by
    simp only [Δ, b₂, b₄, b₆, b₈, W]
    field_simp [hd_ne]
    ring
  have hΔ_ne : W.Δ ≠ 0 := by
    rw [hΔ, hj₀_sq]
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 hd_ne)
  have hEll : W.IsElliptic := W.isElliptic_iff.mpr (IsUnit.mk0 W.Δ hΔ_ne)
  have hj : W.j = j₀ := by
    rw [WeierstrassCurve.j, hc₄, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ]
    field_simp [hd_ne, hj₀_ne]
  refine ⟨W, hEll, ?_⟩
  intro hbot
  rw [WeierstrassCurve.jFieldOfModuli_eq_bot_iff, hj] at hbot
  exact irrational_sqrt_two hbot

end Examples

end WeierstrassCurve
