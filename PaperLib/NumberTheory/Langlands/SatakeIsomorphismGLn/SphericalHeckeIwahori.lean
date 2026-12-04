module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import Mathlib.Basic.Complex.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.HeckeRing.Basic
import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Basic
import TauCeti.NumberTheory.LocalField.NormalizedValuation

/-!
# Unramified Spherical Hecke Algebra of $\mathrm{GL}_n(F)$, Iwahori Subgroup, and Orbital Satake Map

Over a nonarchimedean local field `F`, we define the unramified spherical Hecke algebra
`SphericalHeckeGLn F n R`, construct the standard Iwahori subgroup `iwahoriSubgroup F n` and prove
its openness, compactness, finite index, and flag-stabilizer property inside `GL_n(𝒪[F])`,
establish commutativity of `SphericalHeckeGLn`, and construct the modular-character-twisted
unipotent orbital-integral Satake transform `satakeOrbitalMap` together with its unipotent orbital
count formula using standard Lean axioms.

## Main declarations

* `SphericalHeckeGLn`
* `residueReductionHom`, `residueReductionHom_apply`, `residueReductionHom_apply_entry`,
  `iwahoriSubgroup`, `iwahoriSubgroup_le_integralSubgroup`, `mem_iwahoriSubgroup_iff`,
  `mem_iwahoriSubgroup_iff_valuation`, `isOpen_iwahoriSubgroup`, `iwahoriOpenSubgroup`,
  `iwahoriOpenSubgroup_coe`, `mem_iwahoriOpenSubgroup_iff`, `isCompact_iwahoriSubgroup`,
  `instIsHeckeTripleIwahoriSubgroup`, `iwahoriSubgroup_eq_stabilizer_residueFlag`,
  `iwahoriSubgroup_finiteIndex_in_integralSubgroup`, `iwahoriSubgroup_strict_lt_integralSubgroup`
* `sphericalHeckeGLn_mul_comm`, `sphericalHeckeGLn_complex_mul_comm`,
  `sphericalHeckeGLn_doubleCoset_iwahoriBasis`
* `sqrtResCardUnit`, `coe_sqrtResCardUnit`, `re_coe_sqrtResCardUnit_pos`, `sqrtResCardUnit_sq`,
  `modularHalfCharOf`, `modularHalfCharOf_apply`, `modularHalfChar`, `modularHalfChar_apply`,
  `modularHalfChar_sq`
* `satakeOrbitalMap`, `satakeOrbitalMap_upperTriangular_dominant`
* `upperUnitriangularIntegral`, `mem_upperUnitriangularIntegral_iff`,
  `exists_cartanDiag_mul_upperUnitriangular_rep`, `cartanDiag_mul_upperUnitriangular_mk_eq_iff`,
  `unipotentCoset_finite`, `unipotentOrbitalCount`,
  `satakeOrbitalMap_coeff_eq_unipotentOrbitalSum`
* `exists_iwahoriSubgroup_strict_lt_witness`, `modularHalfChar_nontrivial_witness`: concrete
  non-vacuity witnesses over `ℚ_[2]`.

## Formalization notes

The sibling modules `GL2Satake`, `SatakeInvariance`, and `IwahoriSymmetricOrbit` do not build on
`main`, so this module and its downstream Satake hub leaves avoid importing them and instead build
directly on `CartanDecomposition` and `TauCeti`.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped HeckeCosetModule

namespace NumberTheory.HyperbolaSatakeProth

section SphericalHeckeAndIwahori

/-- The unramified spherical Hecke `R`-algebra `𝕋 (⊤ : Submonoid (GL (Fin n) F)) K₀ R`
for `K₀ = GL_n(𝒪[F])`. -/
abbrev SphericalHeckeGLn (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) (R : Type*)
    [CommRing R] : Type _ :=
  𝕋 (⊤ : Submonoid (GL (Fin n) F))
    (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) R

/-- Residue-field reduction homomorphism `GL_n(𝒪[F]) →* GL_n(𝓀[F])`. -/
noncomputable def residueReductionHom (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] →* GL (Fin n) 𝓀[F] :=
  (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[F])).comp
    (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).symm.toMonoidHom

/-- Evaluation of `residueReductionHom` on an element of `GL_n(𝒪[F])`. -/
theorem residueReductionHom_apply {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k : Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) :
    residueReductionHom F n k =
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[F])
        ((Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).symm k) := by
  rw [residueReductionHom]
  rfl

/-- Entrywise evaluation of `residueReductionHom F n k`. -/
@[simp]
theorem residueReductionHom_apply_entry {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k : Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) (i j : Fin n) :
    ((residueReductionHom F n k : GL (Fin n) 𝓀[F]) : Matrix (Fin n) (Fin n) 𝓀[F]) i j =
      IsLocalRing.residue 𝒪[F] ⟨(k.1 : Matrix (Fin n) (Fin n) F) i j, k.2.1 i j⟩ :=
  congrArg (IsLocalRing.residue 𝒪[F])
    (Subtype.ext (Matrix.GeneralLinearGroup.equivIntegralSubgroup_symm_apply_val
      (Fin n) 𝒪[F] k i j))

/-- The standard Iwahori subgroup `I ⊂ GL_n(𝒪[F])` of integral matrices whose reduction modulo
`𝓂[F]` is upper-triangular. -/
noncomputable def iwahoriSubgroup (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Subgroup (GL (Fin n) F) :=
  ((TauCeti.upperTriangularGroup (Fin n) 𝓀[F]).comap (residueReductionHom F n)).map
    (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).subtype

/-- The Iwahori subgroup is contained in `GL_n(𝒪[F])`. -/
theorem iwahoriSubgroup_le_integralSubgroup (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    iwahoriSubgroup F n ≤ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] :=
  Subgroup.map_subtype_le _

/-- Entrywise maximal-ideal characterization of `iwahoriSubgroup F n`. -/
theorem mem_iwahoriSubgroup_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g : GL (Fin n) F} :
    g ∈ iwahoriSubgroup F n ↔
      g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧
        ∀ i j : Fin n, j < i →
          ∃ m ∈ 𝓂[F], (m : F) = (g : Matrix (Fin n) (Fin n) F) i j := by
  rw [iwahoriSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨k, hk⟩, htri, rfl⟩
    refine ⟨hk, fun i j hij ↦ ?_⟩
    rw [Subgroup.mem_comap, TauCeti.UpperTriangularGroup.mem_iff] at htri
    have hres := htri hij
    rw [residueReductionHom_apply_entry ⟨k, hk⟩ i j, IsLocalRing.residue_eq_zero_iff] at hres
    exact ⟨⟨(k : Matrix (Fin n) (Fin n) F) i j, hk.1 i j⟩, hres, rfl⟩
  · rintro ⟨hg, hsub⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    rw [Subgroup.mem_comap, TauCeti.UpperTriangularGroup.mem_iff]
    intro i j hij
    rw [residueReductionHom_apply_entry ⟨g, hg⟩ i j, IsLocalRing.residue_eq_zero_iff]
    obtain ⟨m, hm, hmeq⟩ := hsub i j hij
    rwa [show (⟨(g : Matrix (Fin n) (Fin n) F) i j, hg.1 i j⟩ : 𝒪[F]) = m from
      Subtype.ext hmeq.symm]

/-- Valuation characterization of `iwahoriSubgroup F n`: integral matrices whose strictly
lower-triangular entries satisfy `valuation F (g i j) < 1`. -/
theorem mem_iwahoriSubgroup_iff_valuation {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g : GL (Fin n) F} :
    g ∈ iwahoriSubgroup F n ↔
      g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧
        ∀ i j : Fin n, j < i →
          valuation F ((g : Matrix (Fin n) (Fin n) F) i j) < 1 := by
  rw [mem_iwahoriSubgroup_iff]
  refine and_congr_right fun hg ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  have hint : (g : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := hg.1 i j
  constructor
  · rintro ⟨m, hm, hmeq⟩
    have hm_not_unit : ¬ IsUnit m := (IsLocalRing.mem_maximalIdeal m).mp hm
    have hne : valuation F (m : F) ≠ 1 :=
      mt (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (valuation F))).mpr hm_not_unit
    rw [← hmeq]
    exact lt_of_le_of_ne m.2 hne
  · intro hlt
    refine ⟨⟨_, hint⟩, ?_, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    have h1 := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).mp hunit
    exact hlt.ne h1

/-- `iwahoriSubgroup F n` is open in `GL (Fin n) F`. -/
theorem isOpen_iwahoriSubgroup (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    IsOpen (iwahoriSubgroup F n : Set (GL (Fin n) F)) := by
  have hset : (iwahoriSubgroup F n : Set (GL (Fin n) F)) =
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) ∩
        ⋂ (i : Fin n) (j : Fin n),
          if j < i then
            {g : GL (Fin n) F | valuation F ((g : Matrix (Fin n) (Fin n) F) i j) < 1}
          else Set.univ := by
    ext g
    simp only [SetLike.mem_coe, mem_iwahoriSubgroup_iff_valuation, Set.mem_inter_iff,
      Set.mem_iInter]
    refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
    split_ifs with hij
    · exact ⟨fun h ↦ h hij, fun h _ ↦ h⟩
    · exact ⟨fun _ ↦ trivial, fun _ h ↦ absurd h hij⟩
  rw [hset]
  refine (Matrix.GeneralLinearGroup.isOpen_integralSubgroup n).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
  split_ifs
  · have hball : IsOpen {x : F | valuation F x < 1} := by
      simpa using Valuation.isOpen_ball (v := valuation F) (1 : (valuation F).ValueGroup₀)
    exact hball.preimage ((continuous_id.matrix_elem i j).comp Units.continuous_val)
  · exact isOpen_univ

/-- The Iwahori subgroup packaged as an `OpenSubgroup (GL (Fin n) F)`. -/
noncomputable def iwahoriOpenSubgroup (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : OpenSubgroup (GL (Fin n) F) :=
  ⟨iwahoriSubgroup F n, isOpen_iwahoriSubgroup F n⟩

/-- The underlying subgroup of `iwahoriOpenSubgroup F n` is `iwahoriSubgroup F n`. -/
@[simp]
theorem iwahoriOpenSubgroup_coe (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    (iwahoriOpenSubgroup F n : Subgroup (GL (Fin n) F)) = iwahoriSubgroup F n := by
  rw [iwahoriOpenSubgroup]

/-- Membership in `iwahoriOpenSubgroup F n` coincides with membership in `iwahoriSubgroup F n`. -/
@[simp]
theorem mem_iwahoriOpenSubgroup_iff {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {g : GL (Fin n) F} :
    g ∈ iwahoriOpenSubgroup F n ↔ g ∈ iwahoriSubgroup F n := by
  rw [iwahoriOpenSubgroup]
  rfl

/-- `iwahoriSubgroup F n` is compact in `GL (Fin n) F`. -/
theorem isCompact_iwahoriSubgroup (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    IsCompact (iwahoriSubgroup F n : Set (GL (Fin n) F)) :=
  (Matrix.GeneralLinearGroup.isCompact_integralSubgroup n).of_isClosed_subset
    (iwahoriOpenSubgroup F n).isClosed (iwahoriSubgroup_le_integralSubgroup F n)

/-- `iwahoriSubgroup F n` forms a diagonal Hecke triple inside `GL (Fin n) F`. -/
instance instIsHeckeTripleIwahoriSubgroup (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F)) (iwahoriSubgroup F n) (iwahoriSubgroup F n) :=
  OpenSubgroup.isHeckeTriple_top (iwahoriOpenSubgroup F n) (isCompact_iwahoriSubgroup F n)

/-- `iwahoriSubgroup F n` is the stabilizer of the standard base flag
`1 ∈ GL_n(𝓀[F]) / B(𝓀[F])` under the residue-field action of `GL_n(𝒪[F])`. -/
theorem iwahoriSubgroup_eq_stabilizer_residueFlag (F : Type*) [Field F] [ValuativeRel F]
    (n : ℕ) :
    let act : MulAction (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
        (GL (Fin n) 𝓀[F] ⧸ TauCeti.upperTriangularGroup (Fin n) 𝓀[F]) :=
      MulAction.compHom _ (residueReductionHom F n)
    (iwahoriSubgroup F n).subgroupOf (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) =
      @MulAction.stabilizer _ _ _ act
        (QuotientGroup.mk (1 : GL (Fin n) 𝓀[F])) := by
  intro act
  ext k
  rw [Subgroup.mem_subgroupOf, iwahoriSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, hxk⟩
    have hkx : k = x := Subtype.ext hxk.symm
    subst hkx
    change (residueReductionHom F n k • QuotientGroup.mk (1 : GL (Fin n) 𝓀[F]) :
      GL (Fin n) 𝓀[F] ⧸ TauCeti.upperTriangularGroup (Fin n) 𝓀[F]) = QuotientGroup.mk 1
    change QuotientGroup.mk (residueReductionHom F n k * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
    exact Subgroup.mem_comap.mp hx
  · intro hstab
    refine ⟨k, ?_, rfl⟩
    rw [Subgroup.mem_comap]
    change (residueReductionHom F n k • QuotientGroup.mk (1 : GL (Fin n) 𝓀[F]) :
      GL (Fin n) 𝓀[F] ⧸ TauCeti.upperTriangularGroup (Fin n) 𝓀[F]) = QuotientGroup.mk 1 at hstab
    change QuotientGroup.mk (residueReductionHom F n k * 1) = QuotientGroup.mk 1 at hstab
    rwa [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hstab

/-- `iwahoriSubgroup F n` has finite index in `GL_n(𝒪[F])`. -/
theorem iwahoriSubgroup_finiteIndex_in_integralSubgroup (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    ((iwahoriSubgroup F n).subgroupOf
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])).FiniteIndex := by
  have hsub : (iwahoriSubgroup F n).subgroupOf
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) =
      (TauCeti.upperTriangularGroup (Fin n) 𝓀[F]).comap (residueReductionHom F n) := by
    ext k
    rw [Subgroup.mem_subgroupOf, iwahoriSubgroup, Subgroup.mem_map]
    exact ⟨fun ⟨x, hx, hxk⟩ ↦ Subtype.ext hxk.symm ▸ hx, fun hk ↦ ⟨k, hk, rfl⟩⟩
  rw [hsub]
  have : Finite (GL (Fin n) 𝓀[F]) := Finite.of_injective _ Units.val_injective
  have : Finite (GL (Fin n) 𝓀[F] ⧸ TauCeti.upperTriangularGroup (Fin n) 𝓀[F]) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  have : Finite ((Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) ⧸
      (TauCeti.upperTriangularGroup (Fin n) 𝓀[F]).comap (residueReductionHom F n)) :=
    Finite.of_injective
      (fun q ↦ Quotient.liftOn' q (fun k ↦ (QuotientGroup.mk (residueReductionHom F n k) :
          GL (Fin n) 𝓀[F] ⧸ TauCeti.upperTriangularGroup (Fin n) 𝓀[F]))
        (fun a b hab ↦ QuotientGroup.eq.mpr <| by
          rw [QuotientGroup.leftRel_apply] at hab
          simpa [map_mul, map_inv] using hab))
      fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂ (fun a b h ↦ by
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_comap, map_mul, map_inv]
        exact QuotientGroup.eq.mp h) hq
  exact Subgroup.finiteIndex_of_finite_quotient

/-- For `n ≥ 2`, the Iwahori subgroup is strictly smaller than `GL_n(𝒪[F])`. -/
theorem iwahoriSubgroup_strict_lt_integralSubgroup (F : Type*) [Field F] [ValuativeRel F]
    {n : ℕ} (hn : 2 ≤ n) :
    iwahoriSubgroup F n < Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] := by
  refine lt_of_le_of_ne (iwahoriSubgroup_le_integralSubgroup F n) fun hEq ↦ ?_
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let P : GL (Fin n) F :=
    ⟨σ.permMatrix F, σ⁻¹.permMatrix F,
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  have hP_int : P ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] := by
    have hmem (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
        (τ.permMatrix F : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      split_ifs <;> [exact one_mem _; exact zero_mem _]
    exact ⟨hmem σ, fun i j ↦ hmem σ⁻¹ i j⟩
  have hP_iw : P ∈ iwahoriSubgroup F n := hEq ▸ hP_int
  have hlt :=
    (mem_iwahoriSubgroup_iff_valuation.mp hP_iw).2 i1 i0 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hP10 : (P : Matrix (Fin n) (Fin n) F) i1 i0 = 1 := by
    change (σ.permMatrix F) i1 i0 = 1
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hswap : σ i1 = i0 := Equiv.swap_apply_right i0 i1
    simp [hswap]
  rw [hP10, map_one] at hlt
  exact lt_irrefl (1 : ValueGroupWithZero F) hlt

/-- Over any commutative ring `R` in which every positive natural number is a unit (such as `ℂ`),
the spherical Hecke algebra `SphericalHeckeGLn F n R` is commutative. -/
theorem sphericalHeckeGLn_mul_comm (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) {R : Type*} [CommRing R]
    (hdiv : ∀ m : ℕ, 0 < m → IsUnit (m : R)) (f₁ f₂ : SphericalHeckeGLn F n R) :
    f₁ * f₂ = f₂ * f₁ := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  exact @HeckeCosetModule.satake_mul_comm _ _ _ _ _ _ _ _ _
    (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n) _
    (Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom (F := F) n) 1 _
    (HeckeCosetModule.dominancePartialOrder n) (Matrix.GeneralLinearGroup.cartanBasis n R hπ)
    (Matrix.GeneralLinearGroup.isUnit_satakeTransform_coeff_self hdiv hπ 1)
    (Matrix.GeneralLinearGroup.satakeTransform_coeff_mem_le hπ 1) f₁ f₂

/-- Over `ℂ`, the spherical Hecke algebra `SphericalHeckeGLn F n ℂ` is commutative. -/
theorem sphericalHeckeGLn_complex_mul_comm (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    (f₁ f₂ : SphericalHeckeGLn F n ℂ) : f₁ * f₂ = f₂ * f₁ :=
  sphericalHeckeGLn_mul_comm F n (fun _ hm ↦ (Nat.cast_ne_zero.mpr hm.ne').isUnit) f₁ f₂

/-- Combined Cartan double-coset basis, commutativity, and Iwahori subgroup properties for
`SphericalHeckeGLn F n ℂ`. -/
theorem sphericalHeckeGLn_doubleCoset_iwahoriBasis (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    (∀ lam : HeckeCosetModule.dominantCoweightSet n,
      Matrix.GeneralLinearGroup.cartanBasis n ℂ hπ lam =
        HeckeCosetModule.single ℂ (Matrix.GeneralLinearGroup.cartanDoubleCoset π lam) 1) ∧
      (∀ f₁ f₂ : SphericalHeckeGLn F n ℂ, f₁ * f₂ = f₂ * f₁) ∧
      iwahoriSubgroup F n ≤ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧
      IsOpen (iwahoriSubgroup F n : Set (GL (Fin n) F)) ∧
      IsCompact (iwahoriSubgroup F n : Set (GL (Fin n) F)) ∧
      ((iwahoriSubgroup F n).subgroupOf
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])).FiniteIndex :=
  ⟨fun lam ↦ Matrix.GeneralLinearGroup.cartanBasis_apply ℂ hπ lam,
    sphericalHeckeGLn_complex_mul_comm F n,
    iwahoriSubgroup_le_integralSubgroup F n,
    isOpen_iwahoriSubgroup F n,
    isCompact_iwahoriSubgroup F n,
    iwahoriSubgroup_finiteIndex_in_integralSubgroup F n⟩

end SphericalHeckeAndIwahori

section ModularCharacterAndOrbitalIntegral

private lemma one_lt_natCard_residueField (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : 1 < Nat.card 𝓀[F] :=
  Finite.one_lt_card

/-- Positive square root of the residue field cardinality `q = #𝓀[F]` packaged as a unit in
`ℂˣ`. -/
noncomputable def sqrtResCardUnit (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : ℂˣ :=
  Units.mk0 ((Real.sqrt (Nat.card 𝓀[F]) : ℝ) : ℂ) <| by
    have hpos : (0 : ℝ) < Real.sqrt (Nat.card 𝓀[F]) :=
      Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (one_lt_natCard_residueField F)))
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Coercion of `sqrtResCardUnit F` to `ℂ` equals the nonnegative real square root `√q`. -/
@[simp]
theorem coe_sqrtResCardUnit (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ((sqrtResCardUnit F : ℂˣ) : ℂ) = (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) := by
  rw [sqrtResCardUnit]
  rfl

/-- The real part of `sqrtResCardUnit F` is strictly positive, uniquely pinning `+√q`. -/
theorem re_coe_sqrtResCardUnit_pos (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    0 < ((sqrtResCardUnit F : ℂˣ) : ℂ).re := by
  rw [coe_sqrtResCardUnit, Complex.ofReal_re]
  exact Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (one_lt_natCard_residueField F)))

/-- Squaring `sqrtResCardUnit F` recovers the residue field cardinality `q = Nat.card 𝓀[F]`. -/
theorem sqrtResCardUnit_sq (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    (sqrtResCardUnit F : ℂ) ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
  rw [coe_sqrtResCardUnit, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- The half-modular character `δ_B^{1/2}` over an arbitrary commutative ring `R` equipped with a
chosen unit `s : Rˣ` (playing the role of `√q`), mapping `ν ↦ s^{∑ i, (2i + 1 - n) ν_i}`. -/
@[expose]
def modularHalfCharOf (n : ℕ) {R : Type*} [CommRing R] (s : Rˣ) :
    Multiplicative (Fin n → ℤ) →* Rˣ where
  toFun ν := s ^ (∑ i : Fin n, (2 * (i : ℤ) + 1 - (n : ℤ)) * Multiplicative.toAdd ν i)
  map_one' := by simp
  map_mul' ν μ := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, _root_.zpow_add]

/-- Evaluation of `modularHalfCharOf`. -/
@[simp]
theorem modularHalfCharOf_apply (n : ℕ) {R : Type*} [CommRing R] (s : Rˣ)
    (ν : Multiplicative (Fin n → ℤ)) :
    modularHalfCharOf n s ν =
      s ^ (∑ i : Fin n, (2 * (i : ℤ) + 1 - (n : ℤ)) * Multiplicative.toAdd ν i) := rfl

/-- The canonical half-modular character `δ_B^{1/2}(ν) = q^{∑ i, (2i + 1 - n)/2 · ν_i}` for the
left-coset / `f(t n)` normalization of the Satake transform on `GL_n(F)` over `ℂ`. -/
@[expose]
noncomputable def modularHalfChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ :=
  modularHalfCharOf n (sqrtResCardUnit F)

/-- Evaluation of `modularHalfChar F n`. -/
@[simp]
theorem modularHalfChar_apply (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    modularHalfChar F n ν =
      (sqrtResCardUnit F) ^ (∑ i : Fin n, (2 * (i : ℤ) + 1 - (n : ℤ)) * Multiplicative.toAdd ν i) :=
  rfl

/-- Squaring `modularHalfChar F n ν` gives the full Borel modular character
`δ_B(π^ν) = q^{∑ i, (2i + 1 - n) ν_i}`. -/
theorem modularHalfChar_sq (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    (modularHalfChar F n ν : ℂ) ^ 2 =
      (Nat.card 𝓀[F] : ℂ) ^
        (∑ i : Fin n, (2 * (i : ℤ) + 1 - (n : ℤ)) * Multiplicative.toAdd ν i) := by
  rw [modularHalfChar_apply, Units.val_zpow_eq_zpow_val, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    mul_comm _ ((2 : ℕ) : ℤ), _root_.zpow_mul, _root_.zpow_natCast, sqrtResCardUnit_sq]

/-- The modular-character-twisted unipotent orbital-integral Satake transform on
`SphericalHeckeGLn F n ℂ`. -/
noncomputable def satakeOrbitalMap (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    SphericalHeckeGLn F n ℂ →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) :=
  HeckeCosetModule.satakeTransform (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
    (Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom (F := F) n)
    (modularHalfChar F n)

/-- Definitional unfolding of `satakeOrbitalMap`. -/
theorem satakeOrbitalMap_def (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    satakeOrbitalMap F n =
      HeckeCosetModule.satakeTransform (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
        (Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom (F := F) n)
        (modularHalfChar F n) := by
  rw [satakeOrbitalMap]

/-- Dominance upper-triangularity and non-vanishing leading coefficient of `satakeOrbitalMap` on
the Cartan double-coset basis. -/
theorem satakeOrbitalMap_upperTriangular_dominant (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.dominantCoweightSet n) :
    (∀ μ : HeckeCosetModule.dominantCoweightSet n,
      (satakeOrbitalMap F n (Matrix.GeneralLinearGroup.cartanBasis n ℂ hπ lam)).coeff
        (μ : Multiplicative (Fin n → ℤ)) ≠ 0 →
      (HeckeCosetModule.dominantCoweightEquivSet n).symm μ ≤
        (HeckeCosetModule.dominantCoweightEquivSet n).symm lam) ∧
      IsUnit ((satakeOrbitalMap F n (Matrix.GeneralLinearGroup.cartanBasis n ℂ hπ lam)).coeff
        (lam : Multiplicative (Fin n → ℤ))) :=
  ⟨fun μ hμ ↦
    HeckeCosetModule.dominancePartialOrder_le_iff.mp <|
      Matrix.GeneralLinearGroup.satakeTransform_coeff_mem_le hπ (modularHalfChar F n) lam μ
        (by simpa [satakeOrbitalMap] using hμ),
   by
     simpa [satakeOrbitalMap] using
       Matrix.GeneralLinearGroup.isUnit_satakeTransform_coeff_self
         (fun _ hm ↦ (Nat.cast_ne_zero.mpr hm.ne').isUnit) hπ (modularHalfChar F n) lam⟩

/-- The integral upper unitriangular subgroup `U_n(𝒪[F]) = U_n(F) ∩ GL_n(𝒪[F])`. -/
noncomputable def upperUnitriangularIntegral (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Subgroup (TauCeti.upperUnitriangularGroup (Fin n) F) :=
  (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).comap
    (TauCeti.upperUnitriangularGroup (Fin n) F).subtype

/-- Membership in `upperUnitriangularIntegral F n` is equivalent to the underlying matrix
lying in `GL_n(𝒪[F])`. -/
theorem mem_upperUnitriangularIntegral_iff_mem_integralSubgroup {F : Type*} [Field F]
    [ValuativeRel F] {n : ℕ} {u : TauCeti.upperUnitriangularGroup (Fin n) F} :
    u ∈ upperUnitriangularIntegral F n ↔
      (u : GL (Fin n) F) ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] :=
  Iff.rfl

/-- Membership in `upperUnitriangularIntegral F n` is characterized solely by integrality of
strictly upper-triangular entries. -/
theorem mem_upperUnitriangularIntegral_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {u : TauCeti.upperUnitriangularGroup (Fin n) F} :
    u ∈ upperUnitriangularIntegral F n ↔
      ∀ i j : Fin n, i < j → (u.1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  rw [upperUnitriangularIntegral, Subgroup.mem_comap]
  refine ⟨fun hu i j _ ↦ hu.1 i j, fun hstrict ↦ ?_⟩
  have hint : ∀ i j : Fin n, (u.1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hstrict i j hij
    · rw [TauCeti.UpperUnitriangularGroup.apply_diag u i]; exact one_mem _
    · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hij]; exact zero_mem _
  let uO : Matrix (Fin n) (Fin n) 𝒪[F] :=
    Matrix.of fun i j ↦ ⟨(u.1 : Matrix (Fin n) (Fin n) F) i j, hint i j⟩
  have huO_tri : uO.IsUpperTriangular := fun i j hij ↦
    Subtype.ext ((TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hij)
  have huO_det : uO.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular huO_tri]
    exact Finset.prod_eq_one fun i _ ↦ Subtype.ext (TauCeti.UpperUnitriangularGroup.apply_diag u i)
  have huO_unit : IsUnit uO.det := huO_det ▸ isUnit_one
  let gO := Matrix.nonsingInvUnit uO huO_unit
  have hgO_map : (gO : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F) =
      (u.1 : Matrix (Fin n) (Fin n) F) := rfl
  have hinv_map : (↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F) =
      (↑u.1⁻¹ : Matrix (Fin n) (Fin n) F) := by
    have hmul : ((↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F)) *
        (u.1 : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← hgO_map, ← Matrix.map_mul]
      have hg : (↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) *
          (gO : Matrix (Fin n) (Fin n) 𝒪[F]) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hg, Matrix.map_one (algebraMap 𝒪[F] F) (map_zero _) (map_one _)]
    calc (↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F)
        = ((↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F)) *
            ((u.1 : Matrix (Fin n) (Fin n) F) * (↑u.1⁻¹ : Matrix (Fin n) (Fin n) F)) := by
          rw [show (u.1 : Matrix (Fin n) (Fin n) F) * (↑u.1⁻¹ : Matrix (Fin n) (Fin n) F) = 1 by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one], Matrix.mul_one]
      _ = (↑u.1⁻¹ : Matrix (Fin n) (Fin n) F) := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  refine ⟨hint, fun i j ↦ ?_⟩
  have hij : ((u.1⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (((↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) i j : 𝒪[F]) : F) :=
    (congrFun (congrFun hinv_map i) j).symm
  change ((u.1⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]
  rw [hij]
  exact ((↑gO⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) i j).2

private lemma diagGL_conj_upperUnitriangular_mem {F : Type*} [Field F] {n : ℕ}
    (d : Fin n → Fˣ) {u : GL (Fin n) F} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) F) :
    TauCeti.diagGL d * u * (TauCeti.diagGL d)⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin n) F := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hu ⊢
  have hinv : ((TauCeti.diagGL d)⁻¹ : GL (Fin n) F) = TauCeti.diagGL fun i ↦ (d i)⁻¹ :=
    (map_inv (TauCeti.diagGL (k := F) (ι := Fin n)) d).symm
  have hmat (i j : Fin n) :
      ((TauCeti.diagGL d * u * (TauCeti.diagGL d)⁻¹ : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i j =
        (d i : F) * (u : Matrix (Fin n) (Fin n) F) i j * (↑(d j)⁻¹ : F) := by
    rw [Units.val_mul, Units.val_mul, hinv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [hmat i j, hu.1 hij, mul_zero, zero_mul]
  · rw [hmat i i, hu.2 i, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma upperTriangularGroup_mul_inv_diagGL_mem_unitriangular {F : Type*} [Field F] {n : ℕ}
    (d : Fin n → Fˣ) {b : TauCeti.upperTriangularGroup (Fin n) F}
    (hb : TauCeti.UpperTriangularGroup.diag b = d) :
    (TauCeti.diagGL d)⁻¹ * (b : GL (Fin n) F) ∈ TauCeti.upperUnitriangularGroup (Fin n) F := by
  have hright : (b : GL (Fin n) F) * (TauCeti.diagGL d)⁻¹ ∈
      TauCeti.upperUnitriangularGroup (Fin n) F :=
    (TauCeti.UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff b d).mpr hb
  have hconj := diagGL_conj_upperUnitriangular_mem (fun i ↦ (d i)⁻¹) hright
  have hinv : TauCeti.diagGL (fun i ↦ (d i)⁻¹) = (TauCeti.diagGL d)⁻¹ := by
    rw [show (fun i ↦ (d i)⁻¹) = d⁻¹ from rfl, ← map_inv]
  have heq : TauCeti.diagGL (fun i ↦ (d i)⁻¹) * ((b : GL (Fin n) F) * (TauCeti.diagGL d)⁻¹) *
      (TauCeti.diagGL (fun i ↦ (d i)⁻¹))⁻¹ = (TauCeti.diagGL d)⁻¹ * (b : GL (Fin n) F) := by
    rw [hinv, inv_inv]; group
  rwa [heq] at hconj

private lemma cartanDiag_eq_diagGL {F : Type*} [Field F] {n : ℕ} (π : Fˣ)
    (ν : Multiplicative (Fin n → ℤ)) :
    Matrix.GeneralLinearGroup.cartanDiag π ν =
      TauCeti.diagGL fun i ↦ π ^ (Multiplicative.toAdd ν i) :=
  Units.ext <| by
    rw [Matrix.GeneralLinearGroup.coe_cartanDiag, TauCeti.diagGL_coe]
    simp only [Units.val_zpow_eq_zpow_val]

/-- **Unipotent Iwasawa Representative**: a left coset `q : GL_n(F) / K₀` has Iwasawa coweight `ν`
if and only if `q = (π^ν u) K₀` for some `u : TauCeti.upperUnitriangularGroup (Fin n) F`. -/
theorem exists_cartanDiag_mul_upperUnitriangular_rep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (q : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]))
    (ν : Multiplicative (Fin n → ℤ)) :
    HeckeCosetModule.iwasawaWeight (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
        (Matrix.GeneralLinearGroup.coweightHom F n) q = ν ↔
      ∃ u : TauCeti.upperUnitriangularGroup (Fin n) F,
        q = HeckeCoset.mk ⊥ (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
          ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F),
            Submonoid.mem_top _⟩ := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
  let B := TauCeti.upperTriangularGroup (Fin n) F
  constructor
  · intro hw
    obtain ⟨b, hbB, k, hkK, hqrep⟩ :=
      Matrix.GeneralLinearGroup.exists_iwasawa_upper F n (q.rep : GL (Fin n) F)
    have hwc : Matrix.GeneralLinearGroup.coweightHom F n ⟨b, hbB⟩ = ν := by
      have h1 := HeckeCosetModule.iwasawaWeight_mk_of_eq_mul
        (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
        (Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom (F := F) n) hbB hkK hqrep
      exact h1.symm.trans (by rwa [HeckeCoset.mk_rep])
    let d := TauCeti.UpperTriangularGroup.diag ⟨b, hbB⟩
    let d₀ : Fin n → Fˣ := fun i ↦ π ^ (Multiplicative.toAdd ν i)
    let ε : Fin n → Fˣ := fun i ↦ d i * (d₀ i)⁻¹
    have hε_val (i : Fin n) : TauCeti.normalizedValuation F (ε i) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_one, map_mul, map_inv, toAdd_mul, toAdd_inv]
      have hd_val : (TauCeti.normalizedValuation F (d i)).toAdd = Multiplicative.toAdd ν i := by
        rw [← Matrix.GeneralLinearGroup.coweightHom_apply ⟨b, hbB⟩ i, hwc]
      have hd₀_val : (TauCeti.normalizedValuation F (d₀ i)).toAdd = Multiplicative.toAdd ν i := by
        simp [d₀, map_zpow, (TauCeti.isUniformizer_def π).mp hπ]
      rw [hd_val, hd₀_val, add_neg_cancel]
    have hε_int : TauCeti.diagGL ε ∈ K₀ := by
      have hmem (i : Fin n) : (ε i : F) ∈ 𝒪[F] ∧ (↑(ε i)⁻¹ : F) ∈ 𝒪[F] := by
        rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
          TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv, hε_val i,
          toAdd_one, neg_zero]
        exact ⟨le_rfl, le_rfl⟩
      have hinv : (TauCeti.diagGL ε)⁻¹ = TauCeti.diagGL fun i ↦ (ε i)⁻¹ :=
        (map_inv (TauCeti.diagGL (k := F) (ι := Fin n)) ε).symm
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
        [simp only [TauCeti.diagGL_coe, Matrix.diagonal_apply];
         rw [hinv, TauCeti.diagGL_coe, Matrix.diagonal_apply]] <;>
        split_ifs <;> [exact (hmem i).1; exact zero_mem _; exact (hmem i).2; exact zero_mem _]
    have hεB : TauCeti.diagGL ε ∈ B := by
      rw [← TauCeti.UpperTriangularGroup.coe_diagonalHom ε]
      exact (TauCeti.UpperTriangularGroup.diagonalHom ε).2
    let b₁ : GL (Fin n) F := b * (TauCeti.diagGL ε)⁻¹
    have hb₁B : b₁ ∈ B := B.mul_mem hbB (B.inv_mem hεB)
    have hb₁_diag : TauCeti.UpperTriangularGroup.diag ⟨b₁, hb₁B⟩ = d₀ := by
      have hEq : (⟨b₁, hb₁B⟩ : B) =
          ⟨b, hbB⟩ * (TauCeti.UpperTriangularGroup.diagonalHom ε)⁻¹ := by
        apply Subtype.ext
        change b₁ = b * ((TauCeti.UpperTriangularGroup.diagonalHom ε : B) : GL (Fin n) F)⁻¹
        rw [TauCeti.UpperTriangularGroup.coe_diagonalHom]
      rw [hEq, map_mul, map_inv, TauCeti.UpperTriangularGroup.diag_diagonalHom]
      ext i; simp [ε, d]
    have hu_mem := upperTriangularGroup_mul_inv_diagGL_mem_unitriangular d₀ hb₁_diag
    refine ⟨⟨(TauCeti.diagGL d₀)⁻¹ * b₁, hu_mem⟩, ?_⟩
    conv_lhs => rw [← HeckeCoset.mk_rep q]
    rw [HeckeCoset.mk_bot_eq_mk_bot]
    have hmul : (q.rep : GL (Fin n) F)⁻¹ *
        ((Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
          ((TauCeti.diagGL d₀)⁻¹ * b₁)) = (TauCeti.diagGL ε * k)⁻¹ := by
      rw [cartanDiag_eq_diagGL π ν]
      change (q.rep : GL (Fin n) F)⁻¹ * (TauCeti.diagGL d₀ * ((TauCeti.diagGL d₀)⁻¹ *
        (b * (TauCeti.diagGL ε)⁻¹))) = _
      rw [hqrep]; group
    rw [hmul]
    exact K₀.inv_mem (K₀.mul_mem hε_int hkK)
  · rintro ⟨u, rfl⟩
    have huB : (u : GL (Fin n) F) ∈ B :=
      TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.2
    have hπB : (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) ∈ B := by
      rw [cartanDiag_eq_diagGL π ν,
        ← TauCeti.UpperTriangularGroup.coe_diagonalHom (fun i ↦ π ^ (Multiplicative.toAdd ν i))]
      exact (TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd ν i)).2
    let bu : B := ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F),
      B.mul_mem hπB huB⟩
    refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul
      (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
      (Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom (F := F) n) bu.2
      (K₀.one_mem) (mul_one _).symm).trans ?_
    ext i
    rw [Matrix.GeneralLinearGroup.coweightHom_apply bu i]
    have hbu_eq : bu =
        TauCeti.UpperTriangularGroup.diagonalHom (fun j ↦ π ^ (Multiplicative.toAdd ν j)) *
          ⟨u.1, huB⟩ := by
      apply Subtype.ext
      change (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F) = _
      rw [cartanDiag_eq_diagGL π ν, ← TauCeti.UpperTriangularGroup.coe_diagonalHom]
      rfl
    have hu_diag : TauCeti.UpperTriangularGroup.diag ⟨u.1, huB⟩ = 1 := by
      ext j
      exact (TauCeti.UpperTriangularGroup.diag_apply_val ⟨u.1, huB⟩ j).trans
        (TauCeti.UpperUnitriangularGroup.apply_diag u j)
    rw [hbu_eq, map_mul, TauCeti.UpperTriangularGroup.diag_diagonalHom, hu_diag, mul_one,
      map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      mul_one]

/-- Uniqueness of the unipotent orbital representative modulo `upperUnitriangularIntegral F n`. -/
theorem cartanDiag_mul_upperUnitriangular_mk_eq_iff {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} (π : Fˣ) (ν : Multiplicative (Fin n → ℤ))
    (u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) F) :
    HeckeCoset.mk ⊥ (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
        ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u₁ : GL (Fin n) F),
          Submonoid.mem_top _⟩ =
      HeckeCoset.mk ⊥ (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
        ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u₂ : GL (Fin n) F),
          Submonoid.mem_top _⟩ ↔
      QuotientGroup.mk (s := upperUnitriangularIntegral F n) u₁ = QuotientGroup.mk u₂ := by
  rw [HeckeCoset.mk_bot_eq_mk_bot, QuotientGroup.eq]
  have hmul : ((Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u₁ : GL (Fin n) F))⁻¹ *
      ((Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u₂ : GL (Fin n) F)) =
      ((u₁⁻¹ * u₂ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by
    change _ = (u₁ : GL (Fin n) F)⁻¹ * (u₂ : GL (Fin n) F); group
  rw [hmul, upperUnitriangularIntegral, Subgroup.mem_comap]
  rfl

/-- Finiteness of the unipotent cosets `(π^ν u) ∈ K₀ g K₀` modulo `U_n(𝒪[F])`. -/
theorem unipotentCoset_finite {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (π : Fˣ)
    (g : GL (Fin n) F) (ν : Multiplicative (Fin n → ℤ)) :
    { ubar : TauCeti.upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n |
      (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
        (ubar.out : GL (Fin n) F) ∈
        DoubleCoset.doubleCoset g
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) }.Finite := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
  let φ : TauCeti.upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n →
      HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀ := fun ubar ↦
    HeckeCoset.mk ⊥ K₀ ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
      (ubar.out : GL (Fin n) F), Submonoid.mem_top _⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    dsimp [φ] at hab
    rw [cartanDiag_mul_upperUnitriangular_mk_eq_iff] at hab
    simpa [QuotientGroup.out_eq'] using hab
  refine Set.Finite.of_finite_image
    ((HeckeCoset.smulOrbit K₀ ⟨g, Submonoid.mem_top g⟩ 1).finite_toSet.subset
      fun _ ⟨ubar, hubar, hEq⟩ ↦ ?_) hφ_inj.injOn
  rw [← hEq, Finset.mem_coe, HeckeCoset.mk_bot_mem_smulOrbit_iff]
  change (1 : GL (Fin n) F)⁻¹ * ((Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
    (ubar.out : GL (Fin n) F)) ∈ DoubleCoset.doubleCoset g K₀ K₀
  rwa [inv_one, one_mul]

/-- The unipotent orbital count `#{u ∈ U_n(F)/U_n(𝒪[F]) | π^ν u ∈ K₀ g K₀}` appearing as the
`ν`-coefficient of the Satake transform of `[K₀ g K₀]`. -/
noncomputable def unipotentOrbitalCount (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (π : Fˣ) (g : GL (Fin n) F) (ν : Multiplicative (Fin n → ℤ)) : ℕ :=
  Nat.card { ubar : TauCeti.upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n //
    (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
      (ubar.out : GL (Fin n) F) ∈
      DoubleCoset.doubleCoset g
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) }

/-- Definitional unfolding of `unipotentOrbitalCount`. -/
theorem unipotentOrbitalCount_def (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) (π : Fˣ)
    (g : GL (Fin n) F) (ν : Multiplicative (Fin n → ℤ)) :
    unipotentOrbitalCount F n π g ν =
      Nat.card { ubar : TauCeti.upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n
        // (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
          (ubar.out : GL (Fin n) F) ∈
          DoubleCoset.doubleCoset g
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) } := by
  rw [unipotentOrbitalCount]

/-- **Unipotent Orbital Integral Formula**: the `ν`-coefficient of `satakeOrbitalMap [K₀ g K₀]`
equals `modularHalfChar F n ν * unipotentOrbitalCount F n π g ν`. -/
theorem satakeOrbitalMap_coeff_eq_unipotentOrbitalSum (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : GL (Fin n) F)
    (ν : Multiplicative (Fin n → ℤ)) :
    (satakeOrbitalMap F n (HeckeCosetModule.single ℂ
        (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)
        1)).coeff ν =
      (modularHalfChar F n ν : ℂ) * (unipotentOrbitalCount F n π g ν : ℂ) := by
  classical
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
  let S := { ubar : TauCeti.upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n //
    (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
      (ubar.out : GL (Fin n) F) ∈ DoubleCoset.doubleCoset g K₀ K₀ }
  let T := (HeckeCoset.smulOrbit K₀ (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid (GL (Fin n) F)))
      (1 : (⊤ : Submonoid (GL (Fin n) F)))).filter fun q ↦
    HeckeCosetModule.iwasawaWeight (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
      (Matrix.GeneralLinearGroup.coweightHom F n) q = ν
  let e : S ≃ T :=
    { toFun u :=
        ⟨HeckeCoset.mk ⊥ K₀ ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
          (u.1.out : GL (Fin n) F), Submonoid.mem_top _⟩,
         Finset.mem_filter.mpr ⟨HeckeCoset.mk_bot_mem_smulOrbit_iff.mpr (by
            change (1 : GL (Fin n) F)⁻¹ * _ ∈ _; rw [inv_one, one_mul]; exact u.2),
          (exists_cartanDiag_mul_upperUnitriangular_rep hπ _ ν).mpr ⟨u.1.out, rfl⟩⟩⟩
      invFun q :=
        let hq := Finset.mem_filter.mp q.2
        let hex := (exists_cartanDiag_mul_upperUnitriangular_rep hπ q.1 ν).mp hq.2
        let u := Classical.choose hex
        have hu : q.1 = HeckeCoset.mk ⊥ K₀
            ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F),
              Submonoid.mem_top _⟩ := Classical.choose_spec hex
        have hrep : HeckeCoset.mk ⊥ K₀ ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) *
            ((QuotientGroup.mk u :
              TauCeti.upperUnitriangularGroup (Fin n) F ⧸ upperUnitriangularIntegral F n).out :
                GL (Fin n) F), Submonoid.mem_top _⟩ = q.1 := by
          rw [hu, cartanDiag_mul_upperUnitriangular_mk_eq_iff, QuotientGroup.out_eq']
        ⟨QuotientGroup.mk u, by
          have hmem := HeckeCoset.mk_bot_mem_smulOrbit_iff.mp (hrep.symm ▸ hq.1)
          simpa using hmem⟩
      left_inv u := Subtype.ext <| by
        have hmem_T : HeckeCoset.mk ⊥ K₀
            ⟨(Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (u.1.out : GL (Fin n) F),
              Submonoid.mem_top _⟩ ∈ T :=
          Finset.mem_filter.mpr ⟨HeckeCoset.mk_bot_mem_smulOrbit_iff.mpr (by
              change (1 : GL (Fin n) F)⁻¹ * _ ∈ _; rw [inv_one, one_mul]; exact u.2),
            (exists_cartanDiag_mul_upperUnitriangular_rep hπ _ ν).mpr ⟨u.1.out, rfl⟩⟩
        have h0 := Classical.choose_spec
          ((exists_cartanDiag_mul_upperUnitriangular_rep hπ _ ν).mp (Finset.mem_filter.mp hmem_T).2)
        rw [cartanDiag_mul_upperUnitriangular_mk_eq_iff] at h0
        simpa [QuotientGroup.out_eq'] using h0.symm
      right_inv q := Subtype.ext <| by
        have hq := Finset.mem_filter.mp q.2
        have hspec := Classical.choose_spec
          ((exists_cartanDiag_mul_upperUnitriangular_rep hπ q.1 ν).mp hq.2)
        dsimp
        refine Eq.trans ?_ hspec.symm
        rw [cartanDiag_mul_upperUnitriangular_mk_eq_iff, QuotientGroup.out_eq'] }
  have hcard : unipotentOrbitalCount F n π g ν = T.card := by
    have : Fintype { ubar : TauCeti.upperUnitriangularGroup (Fin n) F ⧸
        upperUnitriangularIntegral F n //
      (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin n) F) * (ubar.out : GL (Fin n) F) ∈
        DoubleCoset.doubleCoset g K₀ K₀ } := (unipotentCoset_finite π g ν).fintype
    rw [unipotentOrbitalCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [satakeOrbitalMap, HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hsum : (∑ z ∈ HeckeCoset.smulOrbit K₀ (⟨g, Submonoid.mem_top g⟩ :
      (⊤ : Submonoid (GL (Fin n) F))) (1 : (⊤ : Submonoid (GL (Fin n) F))),
      (MonoidAlgebra.single (HeckeCosetModule.iwasawaWeight
        (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
        (Matrix.GeneralLinearGroup.coweightHom F n) z)
        (modularHalfChar F n (HeckeCosetModule.iwasawaWeight
          (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
          (Matrix.GeneralLinearGroup.coweightHom F n) z) : ℂ)).coeff ν) =
      ∑ z ∈ HeckeCoset.smulOrbit K₀ (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid (GL (Fin n) F)))
        (1 : (⊤ : Submonoid (GL (Fin n) F))),
        if HeckeCosetModule.iwasawaWeight (Matrix.GeneralLinearGroup.exists_iwasawa_upper F n)
            (Matrix.GeneralLinearGroup.coweightHom F n) z = ν
        then (modularHalfChar F n ν : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact congrArg (fun x ↦ (modularHalfChar F n x : ℂ)) h
    · rfl
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    hcard, mul_comm]

end ModularCharacterAndOrbitalIntegral

section NonVacuityWitnesses

/-- Concrete non-vacuity witness over `ℚ_[2]` for `n = 2`: the Iwahori subgroup is strictly
contained in `GL_2(ℤ_[2])`, `SphericalHeckeGLn ℚ_[2] 2 ℂ` is nontrivial, and
`satakeOrbitalMap ℚ_[2] 2` is nonzero on the unit element. -/
theorem exists_iwahoriSubgroup_strict_lt_witness :
    iwahoriSubgroup ℚ_[2] 2 <
        Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[ℚ_[2]] ∧
      Nontrivial (SphericalHeckeGLn ℚ_[2] 2 ℂ) ∧
      satakeOrbitalMap ℚ_[2] 2 1 ≠ 0 := by
  have hlt := iwahoriSubgroup_strict_lt_integralSubgroup ℚ_[2] (n := 2) le_rfl
  have hone : (1 : SphericalHeckeGLn ℚ_[2] 2 ℂ) ≠ 0 := by
    classical
    intro h
    have hcoeff := congrArg (fun f : SphericalHeckeGLn ℚ_[2] 2 ℂ ↦
      f (1 : HeckeCoset (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[ℚ_[2]])
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[ℚ_[2]]))) h
    rw [show (1 : SphericalHeckeGLn ℚ_[2] 2 ℂ) =
        algebraMap ℂ (SphericalHeckeGLn ℚ_[2] 2 ℂ) 1 from (map_one _).symm,
      HeckeCosetModule.algebraMap_heckeRing_apply, HeckeCosetModule.single_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), HeckeCosetModule.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  have hsat : satakeOrbitalMap ℚ_[2] 2 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  exact ⟨hlt, nontrivial_of_ne 1 0 hone, hsat⟩

/-- Concrete non-vacuity witness over `ℚ_[2]` for `n = 2`: `modularHalfChar ℚ_[2] 2` is
nontrivial, taking a value whose square equals `2`. -/
theorem modularHalfChar_nontrivial_witness :
    ∃ ν : Multiplicative (Fin 2 → ℤ),
      modularHalfChar ℚ_[2] 2 ν ≠ 1 ∧ (modularHalfChar ℚ_[2] 2 ν : ℂ) ^ 2 = 2 := by
  refine ⟨Multiplicative.ofAdd ![0, 1], ?_, ?_⟩
  · intro h
    have hsq := modularHalfChar_sq ℚ_[2] 2 (Multiplicative.ofAdd ![0, 1])
    rw [h, Units.val_one, one_pow, Padic.natCard_residueField, Fin.sum_univ_two] at hsq
    simp only [toAdd_ofAdd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_ofNat] at hsq
    norm_num at hsq
  · have hsq := modularHalfChar_sq ℚ_[2] 2 (Multiplicative.ofAdd ![0, 1])
    rw [Padic.natCard_residueField, Fin.sum_univ_two] at hsq
    simp only [toAdd_ofAdd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_ofNat] at hsq
    rw [hsq]
    norm_num

end NonVacuityWitnesses

end NumberTheory.HyperbolaSatakeProth
