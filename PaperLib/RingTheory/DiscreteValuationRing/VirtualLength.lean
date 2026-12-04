/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import PaperLib.RingTheory.DiscreteValuationRing.TorsionLength
import Mathlib.Algebra.Module.PID
import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.Length

/-!
# Relative Quotients and Virtual Length of Lattices over PIDs and DVRs

This module introduces the relative quotient `PaperLib.Submodule.relativeQuotient Λ₁ Λ₂ =
Λ₁ ⧸ Λ₂.comap Λ₁.subtype` and the signed virtual Jordan–Hölder length
`PaperLib.Submodule.virtualLength Λ₁ Λ₂ ∈ ℤ` of submodules, and develops their cocycle,
monotonicity, invariance, and uniformizer-scaling theory for full `R`-lattices
(`Submodule.IsFullLattice`) over principal ideal domains and discrete valuation rings, proved
unconditionally under standard Lean axioms.

1. **Relative quotients and virtual length**: `PaperLib.Submodule.relativeQuotient`, canonical
   `R`-linear equivalences (`PaperLib.Submodule.relativeQuotientInfRightLinearEquiv`,
   `PaperLib.Submodule.relativeQuotientInfLeftLinearEquiv`,
   `PaperLib.Submodule.relativeQuotientMapLinearEquiv`), nested additivity via
   `TauCeti.length_quotient_eq_length_quotient_comap_subtype_add`, and
   `PaperLib.Submodule.virtualLength` with unit, linear, and `Kˣ`-homothety invariance.
2. **PID lattices and Chasles cocycle law**: characterizations of `Submodule.IsFullLattice`,
   common-denominator boundedness (via `Submodule.IsLattice.exists_ne_zero_forall_smul_mem`),
   finiteness of relative quotient lengths, reference-lattice independence, the Chasles cocycle
   identity `PaperLib.Submodule.IsFullLattice.virtualLength_add_virtualLength`, and monotonicity.
3. **DVR uniformizer scaling laws**: lattice stability under `(algebraMap R K π) ^ m`, the index
   formula `Module.length R (PaperLib.Submodule.relativeQuotient Λ ((π ^ n) • Λ)) =
   n * Module.finrank K V`, proportional `ℤ`-power shift identities, and scaled-lattice sandwich
   bounds.

## Main definitions

* `PaperLib.Submodule.relativeQuotient`,
  `PaperLib.Submodule.relativeQuotientInfRightLinearEquiv`,
  `PaperLib.Submodule.relativeQuotientInfLeftLinearEquiv`,
  `PaperLib.Submodule.relativeQuotientMapLinearEquiv`: relative quotient `Λ₁ ⧸ (Λ₁ ⊓ Λ₂)` and
  its canonical `R`-linear equivalences.
* `PaperLib.Submodule.virtualLength`: signed virtual Jordan–Hölder length of two `R`-submodules
  in `ℤ`.

## Main results

* `PaperLib.Submodule.isFullLattice_iff_fg_free_and_span_eq_top`,
  `PaperLib.Submodule.isFullLattice_iff_free_and_span_eq_top`,
  `PaperLib.Submodule.IsFullLattice.exists_ne_zero_smul_le`,
  `PaperLib.Submodule.IsFullLattice.length_relativeQuotient_ne_top`,
  `PaperLib.Submodule.IsFullLattice.virtualLength_eq_sub_of_le`,
  `PaperLib.Submodule.IsFullLattice.virtualLength_eq_sub_of_ge`,
  `PaperLib.Submodule.IsFullLattice.virtualLength_add_virtualLength`,
  `PaperLib.Submodule.IsFullLattice.virtualLength_mono`,
  `PaperLib.Submodule.virtualLength_smul_units`: PID lattice characterizations, finiteness,
  reference-lattice independence, Chasles cocycle law, monotonicity, and `Kˣ`-homothety
  invariance.
* `PaperLib.Submodule.IsFullLattice.zpow_smul`,
  `PaperLib.Submodule.IsFullLattice.units_smul_zpow_smul`,
  `PaperLib.IsDiscreteValuationRing.length_relativeQuotient_pow_smul`,
  `PaperLib.IsDiscreteValuationRing.virtualLength_pow_smul_self`,
  `PaperLib.IsDiscreteValuationRing.virtualLength_zpow_neg_smul_left`,
  `PaperLib.IsDiscreteValuationRing.virtualLength_zpow_smul_right`,
  `PaperLib.IsDiscreteValuationRing.virtualLength_units_smul_zpow_smul_left`,
  `PaperLib.IsDiscreteValuationRing.virtualLength_zpow_neg_smul_le`,
  `PaperLib.IsDiscreteValuationRing.le_virtualLength_zpow_neg_smul`: DVR uniformizer scaling laws
  and scaled-lattice sandwich bounds.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Hermann, Paris No. VIII, Ch. I, §§4--7 & Ch. III,
  MR354618.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. VII, §4, ISBN 3-540-19371-5.

## Tags

submodule, lattice, virtual length, discrete valuation ring, principal ideal domain
-/

public section

open Submodule (IsLattice IsFullLattice)

namespace PaperLib

/-! ### Relative quotients and virtual length of submodules -/

namespace Submodule

section RelativeQuotientRing

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- For two `R`-submodules `Λ₁, Λ₂ ≤ V`, the relative quotient `PaperLib.Submodule.relativeQuotient
Λ₁ Λ₂` is the `R`-module `Λ₁ ⧸ (Λ₁ ⊓ Λ₂)`, realized as `Λ₁ ⧸ Λ₂.comap Λ₁.subtype`. -/
abbrev relativeQuotient (Λ₁ Λ₂ : _root_.Submodule R V) : Type _ :=
  Λ₁ ⧸ Λ₂.comap Λ₁.subtype

/-- Linear equivalence `relativeQuotient Λ₁ (Λ₁ ⊓ Λ₂) ≃ₗ[R] relativeQuotient Λ₁ Λ₂`. -/
noncomputable def relativeQuotientInfRightLinearEquiv (Λ₁ Λ₂ : _root_.Submodule R V) :
    relativeQuotient Λ₁ (Λ₁ ⊓ Λ₂) ≃ₗ[R] relativeQuotient Λ₁ Λ₂ :=
  _root_.Submodule.quotEquivOfEq _ _ (by ext; simp)

/-- Evaluation of `PaperLib.Submodule.relativeQuotientInfRightLinearEquiv` on quotient
representatives. -/
@[grind =]
lemma relativeQuotientInfRightLinearEquiv_apply_mk (Λ₁ Λ₂ : _root_.Submodule R V) (x : ↥Λ₁) :
    relativeQuotientInfRightLinearEquiv Λ₁ Λ₂ (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk x := by
  rfl

/-- Evaluation of `(PaperLib.Submodule.relativeQuotientInfRightLinearEquiv Λ₁ Λ₂).symm` on
quotient representatives. -/
@[grind =]
lemma relativeQuotientInfRightLinearEquiv_symm_apply_mk (Λ₁ Λ₂ : _root_.Submodule R V) (x : ↥Λ₁) :
    (relativeQuotientInfRightLinearEquiv Λ₁ Λ₂).symm (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk x := by
  rfl

/-- Linear equivalence `relativeQuotient Λ₂ (Λ₁ ⊓ Λ₂) ≃ₗ[R] relativeQuotient Λ₂ Λ₁`. -/
noncomputable def relativeQuotientInfLeftLinearEquiv (Λ₁ Λ₂ : _root_.Submodule R V) :
    relativeQuotient Λ₂ (Λ₁ ⊓ Λ₂) ≃ₗ[R] relativeQuotient Λ₂ Λ₁ :=
  _root_.Submodule.quotEquivOfEq _ _ (by ext; simp)

/-- Evaluation of `PaperLib.Submodule.relativeQuotientInfLeftLinearEquiv` on quotient
representatives. -/
@[grind =]
lemma relativeQuotientInfLeftLinearEquiv_apply_mk (Λ₁ Λ₂ : _root_.Submodule R V) (x : ↥Λ₂) :
    relativeQuotientInfLeftLinearEquiv Λ₁ Λ₂ (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk x := by
  rfl

/-- Evaluation of `(PaperLib.Submodule.relativeQuotientInfLeftLinearEquiv Λ₁ Λ₂).symm` on
quotient representatives. -/
@[grind =]
lemma relativeQuotientInfLeftLinearEquiv_symm_apply_mk (Λ₁ Λ₂ : _root_.Submodule R V) (x : ↥Λ₂) :
    (relativeQuotientInfLeftLinearEquiv Λ₁ Λ₂).symm (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk x := by
  rfl

/-- `Module.length R (relativeQuotient Λ₁ (Λ₁ ⊓ Λ₂)) = Module.length R (relativeQuotient Λ₁ Λ₂)`.
-/
theorem length_relativeQuotient_inf_right (Λ₁ Λ₂ : _root_.Submodule R V) :
    Module.length R (relativeQuotient Λ₁ (Λ₁ ⊓ Λ₂)) =
      Module.length R (relativeQuotient Λ₁ Λ₂) :=
  (relativeQuotientInfRightLinearEquiv Λ₁ Λ₂).length_eq

/-- `Module.length R (relativeQuotient Λ₂ (Λ₁ ⊓ Λ₂)) = Module.length R (relativeQuotient Λ₂ Λ₁)`.
-/
theorem length_relativeQuotient_inf_left (Λ₁ Λ₂ : _root_.Submodule R V) :
    Module.length R (relativeQuotient Λ₂ (Λ₁ ⊓ Λ₂)) =
      Module.length R (relativeQuotient Λ₂ Λ₁) :=
  (relativeQuotientInfLeftLinearEquiv Λ₁ Λ₂).length_eq

/-- Compatibility of preimages under `(φ.submoduleMap Λ₁).symm` for `φ : V ≃ₗ[R] W`. -/
lemma map_submoduleMap_symm_comap {W : Type*} [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) (Λ₁ Λ₂ : _root_.Submodule R V) :
    _root_.Submodule.map (φ.submoduleMap Λ₁).symm.toLinearMap
      ((Λ₂.map φ.toLinearMap).comap (Λ₁.map φ.toLinearMap).subtype) =
      Λ₂.comap Λ₁.subtype := by
  ext x
  simp only [_root_.Submodule.mem_map, _root_.Submodule.mem_comap, _root_.Submodule.coe_subtype]
  refine ⟨?_, fun hx ↦ ⟨⟨φ x.1, x.1, x.2, rfl⟩, ⟨x.1, hx, rfl⟩, by ext; simp⟩⟩
  rintro ⟨⟨w, hw⟩, ⟨x'', hx'', rfl⟩, heq⟩
  have hx1 : x.1 = φ.symm (φ x'') := by simpa using (congrArg Subtype.val heq).symm
  rwa [hx1, φ.symm_apply_apply]

/-- Canonical `R`-linear equivalence between `relativeQuotient (Λ₁.map φ) (Λ₂.map φ)` and
`relativeQuotient Λ₁ Λ₂` sending `[w]` to `[φ.symm w]` along `φ : V ≃ₗ[R] W`. -/
noncomputable def relativeQuotientMapLinearEquiv {W : Type*} [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) (Λ₁ Λ₂ : _root_.Submodule R V) :
    relativeQuotient (Λ₁.map φ.toLinearMap) (Λ₂.map φ.toLinearMap) ≃ₗ[R]
      relativeQuotient Λ₁ Λ₂ :=
  _root_.Submodule.Quotient.equiv _ _ (φ.submoduleMap Λ₁).symm
    (map_submoduleMap_symm_comap φ Λ₁ Λ₂)

/-- Evaluation of `PaperLib.Submodule.relativeQuotientMapLinearEquiv` on quotient
representatives. -/
@[simp, grind =]
lemma relativeQuotientMapLinearEquiv_apply_mk {W : Type*} [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) (Λ₁ Λ₂ : _root_.Submodule R V) (w : ↥(Λ₁.map φ.toLinearMap)) :
    relativeQuotientMapLinearEquiv φ Λ₁ Λ₂ (_root_.Submodule.Quotient.mk w) =
      _root_.Submodule.Quotient.mk ((φ.submoduleMap Λ₁).symm w) := by
  rfl

/-- Evaluation of `(PaperLib.Submodule.relativeQuotientMapLinearEquiv φ Λ₁ Λ₂).symm` on quotient
representatives. -/
@[simp, grind =]
lemma relativeQuotientMapLinearEquiv_symm_apply_mk {W : Type*} [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) (Λ₁ Λ₂ : _root_.Submodule R V) (x : ↥Λ₁) :
    (relativeQuotientMapLinearEquiv φ Λ₁ Λ₂).symm (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk ((φ.submoduleMap Λ₁) x) := by
  rfl

/-- Signed virtual Jordan–Hölder length of `R`-submodules `Λ₁, Λ₂ ≤ V`:
`((Module.length R (relativeQuotient Λ₁ Λ₂)).toNat : ℤ) -
  ((Module.length R (relativeQuotient Λ₂ Λ₁)).toNat : ℤ)`. -/
noncomputable def virtualLength (Λ₁ Λ₂ : _root_.Submodule R V) : ℤ :=
  ((Module.length R (relativeQuotient Λ₁ Λ₂)).toNat : ℤ) -
    ((Module.length R (relativeQuotient Λ₂ Λ₁)).toNat : ℤ)

/-- Formula expressing `PaperLib.Submodule.virtualLength Λ₁ Λ₂` in terms of relative quotient
lengths. -/
theorem virtualLength_def (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength Λ₁ Λ₂ =
      ((Module.length R (relativeQuotient Λ₁ Λ₂)).toNat : ℤ) -
        ((Module.length R (relativeQuotient Λ₂ Λ₁)).toNat : ℤ) := by
  rfl

/-- The virtual length of any submodule relative to itself is zero. -/
@[simp, grind =]
theorem virtualLength_self (Λ : _root_.Submodule R V) : virtualLength Λ Λ = 0 := sub_self _

/-- Virtual length is antisymmetric in its two submodule arguments. -/
theorem virtualLength_swap (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength Λ₂ Λ₁ = -virtualLength Λ₁ Λ₂ := by
  rw [virtualLength_def, virtualLength_def, neg_sub]

private lemma subsingleton_relativeQuotient_of_le {Λ₁ Λ₂ : _root_.Submodule R V}
    (h : Λ₂ ≤ Λ₁) :
    Subsingleton (relativeQuotient Λ₂ Λ₁) :=
  _root_.Submodule.Quotient.subsingleton_iff.mpr (_root_.Submodule.comap_subtype_eq_top.mpr h)

/-- When `Λ₂ ≤ Λ₁`, `virtualLength Λ₁ Λ₂ = (Module.length R (relativeQuotient Λ₁ Λ₂)).toNat`. -/
theorem virtualLength_eq_toNat_length_of_le {Λ₁ Λ₂ : _root_.Submodule R V} (h : Λ₂ ≤ Λ₁) :
    virtualLength Λ₁ Λ₂ = (Module.length R (relativeQuotient Λ₁ Λ₂)).toNat := by
  have : Subsingleton (relativeQuotient Λ₂ Λ₁) := subsingleton_relativeQuotient_of_le h
  simp [virtualLength_def]

/-- When `Λ₂ ≤ Λ₁`, the virtual length `virtualLength Λ₁ Λ₂` is nonnegative. -/
theorem virtualLength_nonneg_of_le {Λ₁ Λ₂ : _root_.Submodule R V} (h : Λ₂ ≤ Λ₁) :
    0 ≤ virtualLength Λ₁ Λ₂ := by
  rw [virtualLength_eq_toNat_length_of_le h]
  exact Int.natCast_nonneg _

/-- Nested additivity of Jordan–Hölder length on relative quotients for `Λ₃ ≤ Λ₂ ≤ Λ₁`. -/
theorem length_relativeQuotient_eq_add_of_le {Λ₁ Λ₂ Λ₃ : _root_.Submodule R V}
    (h₃₂ : Λ₃ ≤ Λ₂) (h₂₁ : Λ₂ ≤ Λ₁) :
    Module.length R (relativeQuotient Λ₁ Λ₃) =
      Module.length R (relativeQuotient Λ₁ Λ₂) + Module.length R (relativeQuotient Λ₂ Λ₃) := by
  have hle : Λ₃.comap Λ₁.subtype ≤ Λ₂.comap Λ₁.subtype := _root_.Submodule.comap_mono h₃₂
  dsimp only [relativeQuotient]
  rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hle, add_comm]
  congr 1
  let e : ↥(Λ₂.comap Λ₁.subtype) ≃ₗ[R] ↥Λ₂ := _root_.Submodule.submoduleOfEquivOfLe h₂₁
  refine (_root_.Submodule.Quotient.equiv _ _ e ?_).length_eq
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨⟨⟨x, hx₁⟩, hx₂⟩, hx₃, hxy⟩
    have hxy' : x = y := congrArg Subtype.val hxy
    exact hxy' ▸ hx₃
  · intro hy₃
    exact ⟨⟨⟨y, h₂₁ hy⟩, hy⟩, hy₃, rfl⟩

/-- Virtual length of `R`-submodules is invariant under any `φ : V ≃ₗ[R] W`. -/
@[simp, grind =]
theorem virtualLength_map_linearEquiv {W : Type*} [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength (Λ₁.map φ.toLinearMap) (Λ₂.map φ.toLinearMap) = virtualLength Λ₁ Λ₂ := by
  rw [virtualLength_def, virtualLength_def,
    (relativeQuotientMapLinearEquiv φ Λ₁ Λ₂).length_eq,
    (relativeQuotientMapLinearEquiv φ Λ₂ Λ₁).length_eq]

end RelativeQuotientRing

section PointwiseCommRing

open scoped Pointwise

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Scaling the first submodule by a unit `u ∈ Rˣ` leaves virtual length unchanged. -/
@[simp, grind =]
theorem virtualLength_units_smul_left (u : Rˣ) (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength (u • Λ₁) Λ₂ = virtualLength Λ₁ Λ₂ := by
  rw [Units.smul_def, Λ₁.smul_eq_self_of_isUnit u.isUnit]

/-- Scaling the second submodule by a unit `u ∈ Rˣ` leaves virtual length unchanged. -/
@[simp, grind =]
theorem virtualLength_units_smul_right (u : Rˣ) (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength Λ₁ (u • Λ₂) = virtualLength Λ₁ Λ₂ := by
  rw [Units.smul_def, Λ₂.smul_eq_self_of_isUnit u.isUnit]

end PointwiseCommRing

/-! ### Scalar-tower invariance and full lattices over integral domains and PIDs -/

section AlgebraLatticeVirtualLengthInvariance

open scoped Pointwise

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- In a scalar tower `R → K → V`, `(algebraMap R K r) • Λ = r • Λ` for any
`Λ : Submodule R V`. -/
theorem algebraMap_smul_eq (r : R) (Λ : _root_.Submodule R V) :
    (algebraMap R K r) • Λ = r • Λ := by
  ext x
  simp only [_root_.Submodule.mem_smul_pointwise_iff_exists, algebraMap_smul]

/-- In a scalar tower `R → K → V`, `((algebraMap R K r) ^ n) • Λ = (r ^ n) • Λ`. -/
theorem algebraMap_pow_smul_eq (r : R) (n : ℕ) (Λ : _root_.Submodule R V) :
    ((algebraMap R K r) ^ n) • Λ = (r ^ n) • Λ := by
  rw [← map_pow, algebraMap_smul_eq]

/-- A `K`-linear equivalence `φ : V ≃ₗ[K] W` maps `R`-lattices of `V` to `R`-lattices of `W`. -/
theorem IsLattice.map_linearEquiv {W : Type*} [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] (φ : V ≃ₗ[K] W) (Λ : _root_.Submodule R V) [IsLattice K Λ] :
    IsLattice K (Λ.map (φ.restrictScalars R).toLinearMap) where
  fg := (IsLattice.fg K Λ).map _
  linearIndepOn s hs hli := by
    let e : s ≃ (φ.symm '' s) := Equiv.Set.image φ.symm s φ.symm.injective
    have hs' : φ.symm '' s ⊆ (Λ : Set V) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hs hw
      simpa using hv
    have hliR : LinearIndepOn R id (φ.symm '' s) := by
      have hmap := hli.map' (φ.symm.restrictScalars R).toLinearMap (LinearEquiv.ker _)
      exact (linearIndependent_equiv' e (by ext x; rfl)).mp hmap
    have hliK : LinearIndepOn K id (φ.symm '' s) :=
      IsLattice.linearIndepOn (A := K) (φ.symm '' s) hs' hliR
    have hmapK := hliK.map' φ.toLinearMap (LinearEquiv.ker _)
    refine (linearIndependent_equiv' e.symm ?_).mp hmapK
    ext x
    exact (φ.apply_symm_apply (e.symm x).1).symm.trans
      (congrArg φ (congrArg Subtype.val (e.apply_symm_apply x)))

/-- A `K`-linear equivalence `φ : V ≃ₗ[K] W` maps full `R`-lattices of `V` to full `R`-lattices of
`W`. -/
theorem IsFullLattice.map_linearEquiv {W : Type*} [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] (φ : V ≃ₗ[K] W) (Λ : _root_.Submodule R V) [IsFullLattice K Λ] :
    IsFullLattice K (Λ.map (φ.restrictScalars R).toLinearMap) where
  toIsLattice := IsLattice.map_linearEquiv φ Λ
  span_eq_top := by
    simp [_root_.Submodule.map_coe, IsFullLattice.span_eq_top (A := K) (M := Λ),
      LinearMap.range_eq_top.mpr φ.surjective]

/-- Virtual length of `R`-submodules is invariant under any `φ : V ≃ₗ[K] W`. -/
theorem virtualLength_map_linearEquiv_of_algebra {W : Type*} [AddCommGroup W] [Module K W]
    [Module R W] [IsScalarTower R K W] (φ : V ≃ₗ[K] W) (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength (Λ₁.map (φ.restrictScalars R).toLinearMap)
        (Λ₂.map (φ.restrictScalars R).toLinearMap) =
      virtualLength Λ₁ Λ₂ :=
  virtualLength_map_linearEquiv (φ.restrictScalars R) Λ₁ Λ₂

/-- Virtual length of `R`-submodules is invariant under simultaneous scaling by a unit
`u ∈ Kˣ`. -/
@[simp, grind =]
theorem virtualLength_smul_units (u : Kˣ) (Λ₁ Λ₂ : _root_.Submodule R V) :
    virtualLength (u • Λ₁) (u • Λ₂) = virtualLength Λ₁ Λ₂ := by
  let φ : V ≃ₗ[K] V := DistribMulAction.toLinearEquiv K V u
  have hmap (Λ : _root_.Submodule R V) : u • Λ = Λ.map (φ.restrictScalars R).toLinearMap := rfl
  rw [hmap Λ₁, hmap Λ₂, virtualLength_map_linearEquiv_of_algebra φ Λ₁ Λ₂]

end AlgebraLatticeVirtualLengthInvariance

section DomainLatticeBoundedness

open scoped Pointwise

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- Given a lattice `Λ₁ ≤ V` and a full `R`-lattice `Λ₂ ≤ V` in a `K`-vector space `V` over the
fraction field `K` of a commutative ring `R`, there exists a nonzero scalar `d ∈ R` such that
`d • Λ₁ ≤ Λ₂`. -/
theorem IsFullLattice.exists_ne_zero_smul_le (Λ₁ Λ₂ : _root_.Submodule R V)
    [IsLattice K Λ₁] [IsFullLattice K Λ₂] :
    ∃ d : R, d ≠ 0 ∧ d • Λ₁ ≤ Λ₂ := by
  obtain ⟨d, hd0, hd⟩ := _root_.Submodule.IsLattice.exists_ne_zero_forall_smul_mem K Λ₂
    (IsFullLattice.span_eq_top (A := K) (M := Λ₂)) (IsLattice.fg K Λ₁)
  exact ⟨d, hd0, by rintro _ ⟨x, hx, rfl⟩; exact hd x hx⟩

end DomainLatticeBoundedness

section PIDLatticeVirtualLength

open scoped Pointwise

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- Over a PID `R` with fraction field `K`, `Λ ≤ V` is a full `R`-lattice if and only if `Λ` is
finitely generated, free over `R`, and spans `V` over `K`. -/
theorem isFullLattice_iff_fg_free_and_span_eq_top (Λ : _root_.Submodule R V) :
    IsFullLattice K Λ ↔ Λ.FG ∧ Module.Free R Λ ∧ _root_.Submodule.span K (Λ : Set V) = ⊤ :=
  ⟨fun _ ↦ ⟨IsLattice.fg K Λ, IsLattice.free K Λ, IsFullLattice.span_eq_top⟩,
    fun ⟨hfg, _, hspan⟩ ↦ { toIsLattice := IsLattice.of_fg K hfg, span_eq_top := hspan }⟩

/-- Over a PID `R` with fraction field `K` and finite-dimensional `V`, `Λ ≤ V` is a full `R`-lattice
if and only if `Λ` is free over `R` and spans `V` over `K`. -/
theorem isFullLattice_iff_free_and_span_eq_top [Module.Finite K V] (Λ : _root_.Submodule R V) :
    IsFullLattice K Λ ↔ Module.Free R Λ ∧ _root_.Submodule.span K (Λ : Set V) = ⊤ := by
  refine ⟨fun _ ↦ ⟨IsLattice.free K Λ, IsFullLattice.span_eq_top⟩, fun ⟨hfree, hspan⟩ ↦ ?_⟩
  let ι := Module.Free.ChooseBasisIndex R Λ
  let b : Module.Basis ι R Λ := Module.Free.chooseBasis R Λ
  have hli : LinearIndependent K (fun i : ι ↦ (b i : V)) := by
    rw [← LinearIndependent.iff_fractionRing (R := R), linearIndependent_iff']
    intro s g hs
    simp_rw [← _root_.Submodule.coe_smul_of_tower, ← _root_.Submodule.coe_sum,
      _root_.Submodule.coe_eq_zero] at hs
    exact linearIndependent_iff'.mp b.linearIndependent s g hs
  have : Finite ι := hli.finite
  cases nonempty_fintype ι
  have : Module.Finite R Λ := Module.Finite.of_basis b
  have : IsLattice K Λ := IsLattice.of_fg K (Module.Finite.iff_fg.mp inferInstance)
  exact ⟨hspan⟩

/-- Over a PID `R` with fraction field `K`, `relativeQuotient Λ₁ Λ₂` has finite Jordan–Hölder
length over `R` for any full `R`-lattices `Λ₁, Λ₂ ≤ V`. -/
theorem IsFullLattice.length_relativeQuotient_ne_top
    (Λ₁ Λ₂ : _root_.Submodule R V) [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] :
    Module.length R (relativeQuotient Λ₁ Λ₂) ≠ ⊤ := by
  obtain ⟨d, hd0, hd_le⟩ := IsFullLattice.exists_ne_zero_smul_le (K := K) Λ₁ (Λ₁ ⊓ Λ₂)
  have : Module.Finite R Λ₁ := IsLattice.finite K Λ₁
  refine Module.length_ne_top_of_isTorsion_of_pid fun q ↦ ?_
  obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective (Λ₂.comap Λ₁.subtype) q
  refine ⟨⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩, ?_⟩
  change d • (_root_.Submodule.Quotient.mk x : relativeQuotient Λ₁ Λ₂) = 0
  rw [← _root_.Submodule.Quotient.mk_smul, _root_.Submodule.Quotient.mk_eq_zero,
    _root_.Submodule.mem_comap]
  exact (hd_le (_root_.Submodule.smul_mem_pointwise_smul x.1 d Λ₁ x.2)).2

/-- Reference-lattice independence (lower bound): for full `R`-lattices `Λ₃ ≤ Λ₁` and `Λ₃ ≤ Λ₂`,
`virtualLength Λ₁ Λ₂ = ((Module.length R (relativeQuotient Λ₁ Λ₃)).toNat : ℤ) -
  ((Module.length R (relativeQuotient Λ₂ Λ₃)).toNat : ℤ)`. -/
theorem IsFullLattice.virtualLength_eq_sub_of_le
    {Λ₁ Λ₂ Λ₃ : _root_.Submodule R V} [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] [IsFullLattice K Λ₃]
    (h₃₁ : Λ₃ ≤ Λ₁) (h₃₂ : Λ₃ ≤ Λ₂) :
    virtualLength Λ₁ Λ₂ =
      ((Module.length R (relativeQuotient Λ₁ Λ₃)).toNat : ℤ) -
        ((Module.length R (relativeQuotient Λ₂ Λ₃)).toNat : ℤ) := by
  have hinf : Λ₃ ≤ Λ₁ ⊓ Λ₂ := le_inf h₃₁ h₃₂
  have h1 := length_relativeQuotient_eq_add_of_le hinf (inf_le_left : Λ₁ ⊓ Λ₂ ≤ Λ₁)
  have h2 := length_relativeQuotient_eq_add_of_le hinf (inf_le_right : Λ₁ ⊓ Λ₂ ≤ Λ₂)
  rw [length_relativeQuotient_inf_right] at h1
  rw [length_relativeQuotient_inf_left] at h2
  have hn1 : (Module.length R (relativeQuotient Λ₁ Λ₃)).toNat =
      (Module.length R (relativeQuotient Λ₁ Λ₂)).toNat +
        (Module.length R (relativeQuotient (Λ₁ ⊓ Λ₂) Λ₃)).toNat := by
    rw [h1, ENat.toNat_add (IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₁ Λ₂)
      (IsFullLattice.length_relativeQuotient_ne_top (K := K) (Λ₁ ⊓ Λ₂) Λ₃)]
  have hn2 : (Module.length R (relativeQuotient Λ₂ Λ₃)).toNat =
      (Module.length R (relativeQuotient Λ₂ Λ₁)).toNat +
        (Module.length R (relativeQuotient (Λ₁ ⊓ Λ₂) Λ₃)).toNat := by
    rw [h2, ENat.toNat_add (IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₂ Λ₁)
      (IsFullLattice.length_relativeQuotient_ne_top (K := K) (Λ₁ ⊓ Λ₂) Λ₃)]
  rw [hn1, hn2, virtualLength_def]; omega

/-- Reference-lattice independence (upper bound): for full `R`-lattices `Λ₁ ≤ Λ₀` and `Λ₂ ≤ Λ₀`,
`virtualLength Λ₁ Λ₂ = ((Module.length R (relativeQuotient Λ₀ Λ₂)).toNat : ℤ) -
  ((Module.length R (relativeQuotient Λ₀ Λ₁)).toNat : ℤ)`. -/
theorem IsFullLattice.virtualLength_eq_sub_of_ge
    {Λ₁ Λ₂ Λ₀ : _root_.Submodule R V} [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] [IsFullLattice K Λ₀]
    (h₁₀ : Λ₁ ≤ Λ₀) (h₂₀ : Λ₂ ≤ Λ₀) :
    virtualLength Λ₁ Λ₂ =
      ((Module.length R (relativeQuotient Λ₀ Λ₂)).toNat : ℤ) -
        ((Module.length R (relativeQuotient Λ₀ Λ₁)).toNat : ℤ) := by
  have h1 := length_relativeQuotient_eq_add_of_le (inf_le_left : Λ₁ ⊓ Λ₂ ≤ Λ₁) h₁₀
  have h2 := length_relativeQuotient_eq_add_of_le (inf_le_right : Λ₁ ⊓ Λ₂ ≤ Λ₂) h₂₀
  rw [length_relativeQuotient_inf_right] at h1
  rw [length_relativeQuotient_inf_left] at h2
  have hn1 : (Module.length R (relativeQuotient Λ₀ (Λ₁ ⊓ Λ₂))).toNat =
      (Module.length R (relativeQuotient Λ₀ Λ₁)).toNat +
        (Module.length R (relativeQuotient Λ₁ Λ₂)).toNat := by
    rw [h1, ENat.toNat_add (IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₀ Λ₁)
      (IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₁ Λ₂)]
  have hn2 : (Module.length R (relativeQuotient Λ₀ (Λ₁ ⊓ Λ₂))).toNat =
      (Module.length R (relativeQuotient Λ₀ Λ₂)).toNat +
        (Module.length R (relativeQuotient Λ₂ Λ₁)).toNat := by
    rw [h2, ENat.toNat_add (IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₀ Λ₂)
      (IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₂ Λ₁)]
  rw [virtualLength_def]; omega

/-- For nested full `R`-lattices `Λ₂ ≤ Λ₁`, `virtualLength Λ₁ Λ₂ = 0` holds iff `Λ₁ = Λ₂`. -/
theorem IsFullLattice.virtualLength_eq_zero_iff_eq_of_le
    {Λ₁ Λ₂ : _root_.Submodule R V} [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] (h : Λ₂ ≤ Λ₁) :
    virtualLength Λ₁ Λ₂ = 0 ↔ Λ₁ = Λ₂ := by
  rw [virtualLength_eq_toNat_length_of_le h, Int.natCast_eq_zero]
  have hfin : Module.length R (relativeQuotient Λ₁ Λ₂) ≠ ⊤ :=
    IsFullLattice.length_relativeQuotient_ne_top (K := K) Λ₁ Λ₂
  rw [ENat.toNat_eq_zero, or_iff_left hfin, Module.length_eq_zero_iff,
    _root_.Submodule.Quotient.subsingleton_iff, _root_.Submodule.comap_subtype_eq_top]
  exact ⟨fun hle ↦ le_antisymm hle h, fun heq ↦ heq.le⟩

/-- **Chasles cocycle identity**: `virtualLength Λ₁ Λ₂ + virtualLength Λ₂ Λ₃ = virtualLength Λ₁ Λ₃`
for any three full `R`-lattices `Λ₁, Λ₂, Λ₃ ≤ V`. -/
theorem IsFullLattice.virtualLength_add_virtualLength
    (Λ₁ Λ₂ Λ₃ : _root_.Submodule R V)
    [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] [IsFullLattice K Λ₃] :
    virtualLength Λ₁ Λ₂ + virtualLength Λ₂ Λ₃ = virtualLength Λ₁ Λ₃ := by
  let Λ : _root_.Submodule R V := (Λ₁ ⊓ Λ₂) ⊓ Λ₃
  have h1 : Λ ≤ Λ₁ := le_trans inf_le_left inf_le_left
  have h2 : Λ ≤ Λ₂ := le_trans inf_le_left inf_le_right
  have h3 : Λ ≤ Λ₃ := inf_le_right
  rw [IsFullLattice.virtualLength_eq_sub_of_le (K := K) h1 h2,
    IsFullLattice.virtualLength_eq_sub_of_le (K := K) h2 h3,
    IsFullLattice.virtualLength_eq_sub_of_le (K := K) h1 h3]
  ring

/-- Virtual length of full `R`-lattices is monotone in its first argument. -/
theorem IsFullLattice.virtualLength_mono_left
    {Λ₁ Λ₁' : _root_.Submodule R V} (Λ₂ : _root_.Submodule R V)
    [IsFullLattice K Λ₁] [IsFullLattice K Λ₁'] [IsFullLattice K Λ₂] (h : Λ₁ ≤ Λ₁') :
    virtualLength Λ₁ Λ₂ ≤ virtualLength Λ₁' Λ₂ := by
  have hcoc := IsFullLattice.virtualLength_add_virtualLength (K := K) Λ₁' Λ₁ Λ₂
  have hnn := virtualLength_nonneg_of_le h
  linarith

/-- Virtual length of full `R`-lattices is antitone in its second argument. -/
theorem IsFullLattice.virtualLength_anti_right
    (Λ₁ : _root_.Submodule R V) {Λ₂ Λ₂' : _root_.Submodule R V}
    [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] [IsFullLattice K Λ₂'] (h : Λ₂' ≤ Λ₂) :
    virtualLength Λ₁ Λ₂ ≤ virtualLength Λ₁ Λ₂' := by
  have hcoc := IsFullLattice.virtualLength_add_virtualLength (K := K) Λ₁ Λ₂ Λ₂'
  have hnn := virtualLength_nonneg_of_le h
  linarith

/-- Combined sandwich monotonicity of lattice virtual length for `Λ₁ ≤ Λ₁'` and `Λ₂' ≤ Λ₂`. -/
theorem IsFullLattice.virtualLength_mono
    {Λ₁ Λ₁' Λ₂ Λ₂' : _root_.Submodule R V}
    [IsFullLattice K Λ₁] [IsFullLattice K Λ₁'] [IsFullLattice K Λ₂] [IsFullLattice K Λ₂']
    (h₁ : Λ₁ ≤ Λ₁') (h₂ : Λ₂' ≤ Λ₂) :
    virtualLength Λ₁ Λ₂ ≤ virtualLength Λ₁' Λ₂' :=
  le_trans (IsFullLattice.virtualLength_mono_left (K := K) Λ₂ h₁)
    (IsFullLattice.virtualLength_anti_right (K := K) Λ₁' h₂)

end PIDLatticeVirtualLength

/-! ### Uniformizer scaling laws for lattices over discrete valuation rings -/

section FractionRingZPowLattice

open scoped Pointwise

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

private lemma units_smul_smul_submodule (u : Rˣ) (c : K) (Λ : _root_.Submodule R V) :
    (u • c) • Λ = c • Λ := by
  have h : (u • c) • Λ = (u : R) • (c • Λ) := by
    ext x
    simp [Units.smul_def, _root_.Submodule.mem_smul_pointwise_iff_exists, smul_assoc]
  rw [h, _root_.Submodule.smul_eq_self_of_isUnit u.isUnit]

private lemma algebraMap_ne_zero_of_irreducible [IsFractionRing R K] {π : R}
    (hπ : Irreducible π) : algebraMap R K π ≠ 0 :=
  (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hπ.ne_zero

private noncomputable def uniformizerUnitK [IsFractionRing R K] {π : R} (hπ : Irreducible π)
    (m : ℤ) : Kˣ :=
  Units.mk0 ((algebraMap R K π) ^ m)
    (zpow_ne_zero m (algebraMap_ne_zero_of_irreducible (K := K) hπ))

private lemma uniformizerUnitK_smul [IsFractionRing R K] {π : R} (hπ : Irreducible π) (m : ℤ)
    (Λ : _root_.Submodule R V) :
    (uniformizerUnitK (K := K) hπ m) • Λ = ((algebraMap R K π) ^ m) • Λ := rfl

private lemma uniformizerUnitK_smul_zpow_smul [IsFractionRing R K] {π : R} (hπ : Irreducible π)
    (m : ℤ) (Λ : _root_.Submodule R V) :
    (uniformizerUnitK (K := K) hπ (-m)) • (((algebraMap R K π) ^ m) • Λ) = Λ := by
  rw [uniformizerUnitK_smul, smul_smul,
    ← zpow_add₀ (algebraMap_ne_zero_of_irreducible (K := K) hπ), neg_add_cancel, zpow_zero,
    one_smul]

/-- For an `R`-lattice `Λ ≤ V` over `R` with fraction field `K`, irreducible `π ∈ R`, and `m : ℤ`,
`((algebraMap R K π) ^ m) • Λ` is an `R`-lattice of `V`. -/
theorem IsFullLattice.zpow_smul [IsFractionRing R K] {π : R}
    (hπ : Irreducible π) (Λ : _root_.Submodule R V) [IsFullLattice K Λ] (m : ℤ) :
    IsFullLattice K (((algebraMap R K π) ^ m) • Λ) := by
  rw [← uniformizerUnitK_smul (K := K) hπ m Λ]
  infer_instance

/-- For an `R`-lattice `Λ ≤ V` over `R` with fraction field `K`, `u ∈ Rˣ`, irreducible `π ∈ R`, and
`m : ℤ`, `(u • ((algebraMap R K π) ^ m)) • Λ` is an `R`-lattice of `V`. -/
theorem IsFullLattice.units_smul_zpow_smul [IsFractionRing R K] {π : R}
    (hπ : Irreducible π) (u : Rˣ) (Λ : _root_.Submodule R V) [IsFullLattice K Λ] (m : ℤ) :
    IsFullLattice K ((u • ((algebraMap R K π) ^ m)) • Λ) := by
  rw [units_smul_smul_submodule]
  exact IsFullLattice.zpow_smul (K := K) hπ Λ m

end FractionRingZPowLattice

end Submodule

namespace IsDiscreteValuationRing

section DVRLatticeScaling

open scoped Pointwise

variable {R K V : Type*} [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

private noncomputable def quotPowSmulFreeEquiv {ι : Type*} (π : R) (n : ℕ) :
    ((ι → R) ⧸ ((π ^ n) • (⊤ : _root_.Submodule R (ι → R)))) ≃ₗ[R]
      (ι → (R ⧸ Ideal.span {π ^ n})) := by
  let φ : (ι → R) →ₗ[R] (ι → (R ⧸ Ideal.span {π ^ n})) :=
    LinearMap.pi fun i ↦ (Ideal.span {π ^ n}).mkQ.comp (LinearMap.proj i)
  have hker : (π ^ n) • (⊤ : _root_.Submodule R (ι → R)) = LinearMap.ker φ := by
    ext f
    change f ∈ (π ^ n) • (⊤ : _root_.Submodule R (ι → R)) ↔
      (fun i ↦ Ideal.Quotient.mk (Ideal.span {π ^ n}) (f i)) = 0
    rw [funext_iff]
    simp only [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      _root_.Submodule.mem_smul_pointwise_iff_exists, _root_.Submodule.mem_top, true_and]
    exact ⟨fun ⟨g, hg⟩ i ↦ ⟨g i, (congr_fun hg i).symm⟩,
      fun h ↦ ⟨fun i ↦ (h i).choose, funext fun i ↦ (h i).choose_spec.symm⟩⟩
  have hsurj : Function.Surjective φ := fun q ↦
    ⟨fun i ↦ (Ideal.Quotient.mk_surjective (q i)).choose,
      funext fun i ↦ (Ideal.Quotient.mk_surjective (q i)).choose_spec⟩
  exact (_root_.Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Over a DVR `R` with fraction field `K` and irreducible uniformizer `π ∈ R`, for any `R`-lattice
`Λ ≤ V` and `n : ℕ`, `Module.length R (PaperLib.Submodule.relativeQuotient Λ ((π ^ n) • Λ)) =
  (n * Module.finrank K V : ℕ)`. -/
theorem length_relativeQuotient_pow_smul {π : R} (hπ : Irreducible π) (Λ : _root_.Submodule R V)
    [IsFullLattice K Λ] (n : ℕ) :
    Module.length R (Submodule.relativeQuotient Λ ((π ^ n) • Λ)) =
      (n * Module.finrank K V : ℕ) := by
  have : Module.Free R Λ := IsLattice.free K Λ
  have : Module.Finite R Λ := IsLattice.finite K Λ
  let ι := Module.Free.ChooseBasisIndex R Λ
  let b : Module.Basis ι R Λ := Module.Free.chooseBasis R Λ
  let eFree : Λ ≃ₗ[R] (ι → R) := b.equivFun
  have hcomap : ((π ^ n) • Λ).comap Λ.subtype = (π ^ n) • (⊤ : _root_.Submodule R Λ) := by
    ext x
    simp only [_root_.Submodule.mem_comap, _root_.Submodule.coe_subtype,
      _root_.Submodule.mem_smul_pointwise_iff_exists, _root_.Submodule.mem_top, true_and]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext hvx⟩,
      fun ⟨y, hyx⟩ ↦ ⟨y.1, y.2, congrArg Subtype.val hyx⟩⟩
  have hmap : _root_.Submodule.map eFree.toLinearMap ((π ^ n) • (⊤ : _root_.Submodule R Λ)) =
      (π ^ n) • (⊤ : _root_.Submodule R (ι → R)) := by
    rw [_root_.Submodule.map_pointwise_smul, _root_.Submodule.map_top, LinearEquiv.range]
  let eqv : Submodule.relativeQuotient Λ ((π ^ n) • Λ) ≃ₗ[R]
      (ι → (R ⧸ Ideal.span {π ^ n})) :=
    (_root_.Submodule.quotEquivOfEq _ _ hcomap).trans
      ((_root_.Submodule.Quotient.equiv _ _ eFree hmap).trans (quotPowSmulFreeEquiv π n))
  have hcard : Fintype.card ι = Module.finrank K V := by
    rw [← Module.finrank_eq_card_basis b, IsFullLattice.finrank_eq (K := K) Λ]
  rw [eqv.length_eq, Module.length_pi_of_fintype]
  simp only [_root_.IsDiscreteValuationRing.length_quotient_span_pow hπ n, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, mul_comm]
  norm_cast

/-- For an `R`-lattice `Λ ≤ V` over a DVR `R` with irreducible uniformizer `π ∈ R` and `n : ℕ`,
`PaperLib.Submodule.virtualLength Λ ((π ^ n) • Λ) = (n : ℤ) * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_pow_smul_self {π : R} (hπ : Irreducible π) (Λ : _root_.Submodule R V)
    [IsFullLattice K Λ] (n : ℕ) :
    Submodule.virtualLength Λ ((π ^ n) • Λ) = (n : ℤ) * (Module.finrank K V : ℤ) := by
  rw [Submodule.virtualLength_eq_toNat_length_of_le
        (_root_.Submodule.smul_le_self_of_tower (π ^ n) Λ),
    length_relativeQuotient_pow_smul (K := K) hπ Λ n, ENat.toNat_natCast, Nat.cast_mul]

/-- For an `R`-lattice `Λ ≤ V` over a DVR `R` with irreducible uniformizer `π ∈ R` and `k : ℤ`,
`PaperLib.Submodule.virtualLength (((algebraMap R K π) ^ (-k)) • Λ) Λ =
  k * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_zpow_neg_smul_self {π : R} (hπ : Irreducible π) (Λ : _root_.Submodule R V)
    [IsFullLattice K Λ] (k : ℤ) :
    Submodule.virtualLength (((algebraMap R K π) ^ (-k)) • Λ) Λ =
      k * (Module.finrank K V : ℤ) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have hu := Submodule.virtualLength_smul_units (Submodule.uniformizerUnitK (K := K) hπ n)
      (((algebraMap R K π) ^ (-(n : ℤ))) • Λ) Λ
    have hinv := Submodule.uniformizerUnitK_smul_zpow_smul (K := K) hπ (-(n : ℤ)) Λ
    rw [neg_neg] at hinv
    rw [hinv, Submodule.uniformizerUnitK_smul, zpow_natCast,
      Submodule.algebraMap_pow_smul_eq π] at hu
    rw [← hu, virtualLength_pow_smul_self (K := K) hπ Λ n]
  · rw [neg_neg, zpow_natCast, Submodule.algebraMap_pow_smul_eq, Submodule.virtualLength_swap,
      virtualLength_pow_smul_self (K := K) hπ Λ n, neg_mul]

/-- For an `R`-lattice `Λ ≤ V` over a DVR `R` with irreducible uniformizer `π ∈ R` and `k : ℤ`,
`PaperLib.Submodule.virtualLength (((algebraMap R K π) ^ k) • Λ) Λ =
  -k * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_zpow_smul_self {π : R} (hπ : Irreducible π) (Λ : _root_.Submodule R V)
    [IsFullLattice K Λ] (k : ℤ) :
    Submodule.virtualLength (((algebraMap R K π) ^ k) • Λ) Λ =
      -k * (Module.finrank K V : ℤ) := by
  simpa using virtualLength_zpow_neg_smul_self (K := K) hπ Λ (-k)

/-- Scaling the first lattice by `(algebraMap R K π) ^ (-k)` shifts virtual length by
`k * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_zpow_neg_smul_left {π : R} (hπ : Irreducible π)
    (Λ₁ Λ₂ : _root_.Submodule R V) [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] (k : ℤ) :
    Submodule.virtualLength (((algebraMap R K π) ^ (-k)) • Λ₁) Λ₂ =
      k * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ := by
  have : IsFullLattice K (((algebraMap R K π) ^ (-k)) • Λ₁) :=
    Submodule.IsFullLattice.zpow_smul (K := K) hπ Λ₁ (-k)
  rw [← Submodule.IsFullLattice.virtualLength_add_virtualLength (K := K)
    (((algebraMap R K π) ^ (-k)) • Λ₁) Λ₁ Λ₂,
    virtualLength_zpow_neg_smul_self (K := K) hπ Λ₁ k]

/-- Scaling the first lattice by `(algebraMap R K π) ^ k` shifts virtual length by
`-k * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_zpow_smul_left {π : R} (hπ : Irreducible π)
    (Λ₁ Λ₂ : _root_.Submodule R V) [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] (k : ℤ) :
    Submodule.virtualLength (((algebraMap R K π) ^ k) • Λ₁) Λ₂ =
      -k * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ := by
  simpa using virtualLength_zpow_neg_smul_left (K := K) hπ Λ₁ Λ₂ (-k)

/-- Scaling the second lattice by `(algebraMap R K π) ^ k` shifts virtual length by
`k * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_zpow_smul_right {π : R} (hπ : Irreducible π)
    (Λ₁ Λ₂ : _root_.Submodule R V) [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] (k : ℤ) :
    Submodule.virtualLength Λ₁ (((algebraMap R K π) ^ k) • Λ₂) =
      k * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ := by
  have hu := Submodule.virtualLength_smul_units (Submodule.uniformizerUnitK (K := K) hπ (-k))
    Λ₁ (((algebraMap R K π) ^ k) • Λ₂)
  rw [Submodule.uniformizerUnitK_smul_zpow_smul (K := K) hπ k Λ₂,
    Submodule.uniformizerUnitK_smul] at hu
  rw [← hu, virtualLength_zpow_neg_smul_left (K := K) hπ Λ₁ Λ₂ k]

/-- Scaling the second lattice by `(algebraMap R K π) ^ (-k)` shifts virtual length by
`-k * (Module.finrank K V : ℤ)`. -/
theorem virtualLength_zpow_neg_smul_right {π : R} (hπ : Irreducible π)
    (Λ₁ Λ₂ : _root_.Submodule R V) [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] (k : ℤ) :
    Submodule.virtualLength Λ₁ (((algebraMap R K π) ^ (-k)) • Λ₂) =
      -k * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ := by
  simpa using virtualLength_zpow_smul_right (K := K) hπ Λ₁ Λ₂ (-k)

/-- Unit-and-uniformizer scaling for
`virtualLength ((u • ((algebraMap R K π) ^ k)) • Λ₁) Λ₂`. -/
theorem virtualLength_units_smul_zpow_smul_left {π : R} (hπ : Irreducible π) (u : Rˣ)
    (Λ₁ Λ₂ : _root_.Submodule R V) [IsFullLattice K Λ₁] [IsFullLattice K Λ₂] (k : ℤ) :
    Submodule.virtualLength ((u • ((algebraMap R K π) ^ k)) • Λ₁) Λ₂ =
      -k * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ := by
  rw [Submodule.units_smul_smul_submodule, virtualLength_zpow_smul_left (K := K) hπ Λ₁ Λ₂ k]

/-- Lower scaled-lattice bound when `((algebraMap R K π) ^ (-a)) • Λ₁ ≤ Λ'`. -/
theorem virtualLength_zpow_neg_smul_le {π : R} (hπ : Irreducible π)
    {Λ₁ Λ₂ Λ' : _root_.Submodule R V} [IsFullLattice K Λ₁] [IsFullLattice K Λ₂]
    [IsFullLattice K Λ'] {a : ℤ}
    (ha : ((algebraMap R K π) ^ (-a)) • Λ₁ ≤ Λ') :
    a * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ ≤
      Submodule.virtualLength Λ' Λ₂ := by
  have : IsFullLattice K (((algebraMap R K π) ^ (-a)) • Λ₁) :=
    Submodule.IsFullLattice.zpow_smul (K := K) hπ Λ₁ (-a)
  rw [← virtualLength_zpow_neg_smul_left (K := K) hπ Λ₁ Λ₂ a]
  exact Submodule.IsFullLattice.virtualLength_mono_left (K := K) Λ₂ ha

/-- Upper scaled-lattice bound when `Λ' ≤ ((algebraMap R K π) ^ (-b)) • Λ₁`. -/
theorem le_virtualLength_zpow_neg_smul {π : R} (hπ : Irreducible π)
    {Λ₁ Λ₂ Λ' : _root_.Submodule R V} [IsFullLattice K Λ₁] [IsFullLattice K Λ₂]
    [IsFullLattice K Λ'] {b : ℤ}
    (hb : Λ' ≤ ((algebraMap R K π) ^ (-b)) • Λ₁) :
    Submodule.virtualLength Λ' Λ₂ ≤
      b * (Module.finrank K V : ℤ) + Submodule.virtualLength Λ₁ Λ₂ := by
  have : IsFullLattice K (((algebraMap R K π) ^ (-b)) • Λ₁) :=
    Submodule.IsFullLattice.zpow_smul (K := K) hπ Λ₁ (-b)
  rw [← virtualLength_zpow_neg_smul_left (K := K) hπ Λ₁ Λ₂ b]
  exact Submodule.IsFullLattice.virtualLength_mono_left (K := K) Λ₂ hb

end DVRLatticeScaling

end IsDiscreteValuationRing

section Examples

open scoped Pointwise

-- Non-degenerate PID sanity check on full `ℤ`-lattices inside `ℚ`:
-- `(2 : ℤ) • Λ ≤ Λ` is nontrivial with nonnegative virtual length and cocycle additivity.
example : ∃ (Λ₁ Λ₂ Λ₃ : _root_.Submodule ℤ ℚ),
    Submodule.virtualLength Λ₁ Λ₂ + Submodule.virtualLength Λ₂ Λ₃ =
      Submodule.virtualLength Λ₁ Λ₃ ∧
      0 ≤ Submodule.virtualLength Λ₁ Λ₂ ∧ Λ₂ < Λ₁ := by
  let Λ₁ : _root_.Submodule ℤ ℚ := _root_.Submodule.span ℤ {(1 : ℚ)}
  let Λ₂ : _root_.Submodule ℤ ℚ := (2 : ℤ) • Λ₁
  let Λ₃ : _root_.Submodule ℤ ℚ := (6 : ℤ) • Λ₁
  have hspan : _root_.Submodule.span ℚ ({(1 : ℚ)} : Set ℚ) = ⊤ :=
    _root_.Submodule.eq_top_iff'.mpr fun q ↦
      _root_.Submodule.mem_span_singleton.mpr ⟨q, mul_one q⟩
  have h1 : IsFullLattice ℚ Λ₁ :=
    _root_.Submodule.isFullLattice_span (Set.finite_singleton (1 : ℚ)) hspan
  have h2eq : Λ₂ = (Units.mk0 (2 : ℚ) (by norm_num)) • Λ₁ :=
    (Submodule.algebraMap_smul_eq (2 : ℤ) Λ₁).symm
  have h3eq : Λ₃ = (Units.mk0 (6 : ℚ) (by norm_num)) • Λ₁ :=
    (Submodule.algebraMap_smul_eq (6 : ℤ) Λ₁).symm
  have h2 : IsFullLattice ℚ Λ₂ := h2eq ▸ inferInstance
  have h3 : IsFullLattice ℚ Λ₃ := h3eq ▸ inferInstance
  have hle : Λ₂ ≤ Λ₁ := _root_.Submodule.smul_le_self_of_tower (2 : ℤ) Λ₁
  have hne : Λ₂ ≠ Λ₁ := by
    intro heq
    have hmem : (1 : ℚ) ∈ Λ₂ := heq ▸ _root_.Submodule.subset_span rfl
    rcases (_root_.Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem with ⟨y, hy, hy2⟩
    rcases _root_.Submodule.mem_span_singleton.mp hy with ⟨z, rfl⟩
    have hz : (2 : ℚ) * (z : ℚ) = 1 := by simpa [zsmul_eq_mul] using hy2
    have h2z : (2 : ℤ) * z = 1 := by exact_mod_cast hz
    omega
  exact ⟨Λ₁, Λ₂, Λ₃,
    Submodule.IsFullLattice.virtualLength_add_virtualLength (K := ℚ) Λ₁ Λ₂ Λ₃,
    Submodule.virtualLength_nonneg_of_le hle, lt_of_le_of_ne hle hne⟩

end Examples

end PaperLib
