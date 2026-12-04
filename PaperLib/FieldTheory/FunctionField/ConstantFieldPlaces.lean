/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Divisors
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Map

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.FieldTheory.Galois.Restriction

/-!
# Places under residue reduction and finite constant-field extensions

This module develops two general tools for places of algebraic function fields under standard Lean
axioms:

1. **Matrix kernel dimension and determinant valuation**: for a square matrix `A` over the valuation
   ring `P.integers` of a place `P` of `F / k`, the determinant has nonnegative order at `P`, and
   when `det A ≠ 0`, the dimension over the residue field `P.ResidueField` of the kernel of the
   reduced matrix `A mod P` is bounded above by `P.ord (det A)`.
2. **Splitting of places in a finite constant-field extension of finite fields**: for a finite
   extension `k' / k` of finite fields and a constant-field extension `F' = F · k'` where `k` is
   integrally closed in `F`, we prove the residue degree formula
   `deg P' = deg P / gcd (deg P) [k' : k]`, the fibre cardinality formula
   `|{P' ∣ P}| = gcd (deg P) [k' : k]`, the characterization `deg P' = 1 ↔ deg P ∣ [k' : k]`,
   the sum-over-divisors count of degree-one places of `F'`, and the cyclic Frobenius orbit and
   stabilizer period theory on `Place k' F'`.

## Main results

* `TauCeti.Place.ord_det_nonneg`, `TauCeti.Place.finrank_ker_map_residue_le_ord_det`,
  `TauCeti.Place.finrank_ker_map_residue_le_toNat_ord_det`: valuation bounds for the determinant
  of an integral matrix in terms of its residue kernel dimension.
* `TauCeti.Place.mapOverBase`: action of `F`-automorphisms of `F'` on `Place k' F'`, together
  with valuation, order, restriction, and degree API.
* In `FunctionField.ConstantExtension`:
  `finite_setOf_degree_eq`,
  `degree_eq_div_gcd_of_constantCompositum_eq_top`,
  `ncard_restrict_eq_gcd_of_constantCompositum_eq_top`,
  `degree_eq_one_iff_degree_restrict_dvd_of_constantCompositum_eq_top`,
  `ncard_degree_one_eq_sum_divisors_of_constantCompositum_eq_top` (splitting and rational-place
  counting in a finite constant-field extension of finite fields).
* Also in `FunctionField.ConstantExtension`:
  `exists_frobenius_pow_mapOverBase_eq_of_restrict_eq`,
  `frobenius_pow_mapOverBase_eq_self_iff_gcd_dvd`,
  `frobenius_pow_mapOverBase_eq_self_iff_degree_restrict_dvd`,
  `exists_frobenius_action_on_places_of_constantCompositum_eq_top`,
  `valuation_mapOverBase_pow_sub_pow_card_pow`,
  `valuation_mapOverBase_sub_pow_card_lt_one` (Frobenius orbits, periods, and residue values).
-/

public section

open Polynomial

universe u u' v v' w

namespace TauCeti.Place

section MatrixKernel

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- The determinant of a square matrix over the valuation ring `P.integers` has nonnegative
order at `P`. -/
theorem ord_det_nonneg {n : Type w} [Fintype n] [DecidableEq n] (A : Matrix n n P.integers) :
    0 ≤ P.ord (A.map (algebraMap P.integers F)).det := by
  have hdet : (A.map (algebraMap P.integers F)).det = (A.det : F) :=
    (RingHom.map_det (algebraMap P.integers F) A).symm
  rw [hdet]
  exact P.mem_integers_iff_ord_nonneg.mp A.det.2

/-- **Kernel dimension and determinant valuation at a place**: for a square matrix `A` over
`P.integers` with nonzero determinant in `F`, the `P.ResidueField`-dimension of the kernel of the
reduced matrix `A mod P` is at most `P.ord (det A)`. -/
theorem finrank_ker_map_residue_le_ord_det {n : Type w} [Fintype n] [DecidableEq n]
    (A : Matrix n n P.integers)
    (hdet : (A.map (algebraMap P.integers F)).det ≠ 0) :
    (Module.finrank P.ResidueField
      (LinearMap.ker (A.map (IsLocalRing.residue P.integers)).mulVecLin) : ℤ) ≤
      P.ord (A.map (algebraMap P.integers F)).det := by
  classical
  let K := P.ResidueField
  let π := IsLocalRing.residue P.integers
  let A_bar : Matrix n n K := A.map π
  let W : Submodule K (n → K) := LinearMap.ker A_bar.mulVecLin
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis K W
  let bW' := Module.finBasis K W'
  let eProd := W.prodEquivOfIsCompl W' hW
  have hcard : Fintype.card (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W')) =
      Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← Module.finrank_fintype_fun_eq_card K, ← eProd.finrank_eq, Module.finrank_prod]
  let e : Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') ≃ n := Fintype.equivOfCardEq hcard
  let b : Module.Basis n K (n → K) := ((bW.prod bW').map eProd).reindex e
  let C_bar : Matrix n n K := (Pi.basisFun K n).toMatrix b
  have hC_unit : IsUnit C_bar.det := by
    let : Invertible C_bar := (Pi.basisFun K n).invertibleToMatrix b
    exact Matrix.isUnit_det_of_invertible C_bar
  have hC_lift : ∀ i j, ∃ r : P.integers, π r = C_bar i j :=
    fun i j ↦ IsLocalRing.residue_surjective (R := P.integers) (C_bar i j)
  let C : Matrix n n P.integers := fun i j ↦ Classical.choose (hC_lift i j)
  have hC_map : C.map π = C_bar := by
    ext i j
    exact Classical.choose_spec (hC_lift i j)
  have hCdet_unit : IsUnit C.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    change π C.det ≠ 0
    have hmap : π.mapMatrix C = C_bar := hC_map
    rw [RingHom.map_det, hmap]
    exact hC_unit.ne_zero
  have hCdet_ne : ((C.det : P.integers) : F) ≠ 0 :=
    mt (fun h ↦ Subtype.ext h) hCdet_unit.ne_zero
  have hCdet_ord : P.ord ((C.det : P.integers) : F) = 0 :=
    (P.isUnit_iff_ord_eq_zero hCdet_ne).mp hCdet_unit
  let M : Matrix n n P.integers := A * C
  let M_F : Matrix n n F := M.map (algebraMap P.integers F)
  have hMdet_eq : M_F.det = (A.map (algebraMap P.integers F)).det * ((C.det : P.integers) : F) := by
    have hdetM : M_F.det = (M.det : F) := (RingHom.map_det (algebraMap P.integers F) M).symm
    have hdetA : (A.map (algebraMap P.integers F)).det = (A.det : F) :=
      (RingHom.map_det (algebraMap P.integers F) A).symm
    rw [hdetM, hdetA, Matrix.det_mul]
    rfl
  have hMdet_ne : M_F.det ≠ 0 := by
    rw [hMdet_eq]
    exact mul_ne_zero hdet hCdet_ne
  have hMord : P.ord M_F.det = P.ord (A.map (algebraMap P.integers F)).det := by
    rw [hMdet_eq, P.ord_mul hdet hCdet_ne, hCdet_ord, add_zero]
  let S : Finset n := Finset.univ.image fun i : Fin (Module.finrank K W) ↦ e (Sum.inl i)
  have hScard : S.card = Module.finrank K W := by
    have hinj : Function.Injective (fun i : Fin (Module.finrank K W) ↦ e (Sum.inl i)) :=
      fun _ _ h ↦ Sum.inl_injective (e.injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hM_all : ∀ i j, ((M i j : P.integers) : F) ∈ P.filtration 0 :=
    fun i j ↦ P.mem_filtration_zero_iff.mpr (M i j).2
  have hM_ker : ∀ i, ∀ j ∈ S, ((M i j : P.integers) : F) ∈ P.filtration 1 := by
    intro i j hj
    rw [Finset.mem_image] at hj
    obtain ⟨t, _, rfl⟩ := hj
    have hcol : (fun r ↦ C_bar r (e (Sum.inl t))) = (bW t : n → K) := by
      ext r
      simp [C_bar, b, eProd, Module.Basis.toMatrix_apply]
    have hmul : Matrix.mulVec A_bar (fun r ↦ C_bar r (e (Sum.inl t))) = 0 := by
      rw [hcol, ← Matrix.mulVecLin_apply]
      exact (bW t).2
    have hres : π (M i (e (Sum.inl t))) = 0 := by
      have hmap : M.map π = A_bar * C_bar := by
        rw [← hC_map]
        exact Matrix.map_mul
      have hentry := congrFun (congrFun hmap i) (e (Sum.inl t))
      simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        hentry.trans (congrFun hmul i)
    rw [P.mem_filtration_one_iff, ← P.residue_eq_zero_iff_valuation_lt_one]
    exact hres
  have hdet_mem : M_F.det ∈ P.filtration (Module.finrank K W : ℤ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    have hprod_mem : (∏ j : n, M_F (σ j) j) ∈ P.filtration (Module.finrank K W : ℤ) := by
      rw [← Finset.prod_mul_prod_compl S]
      have h1 : (∏ j ∈ S, M_F (σ j) j) ∈ P.filtration (S.card : ℤ) := by
        simpa using P.prod_mem_filtration S (a := fun _ ↦ (1 : ℤ))
          (z := fun j ↦ M_F (σ j) j) fun j hj ↦ hM_ker (σ j) j hj
      have h2 : (∏ j ∈ Sᶜ, M_F (σ j) j) ∈ P.filtration 0 := by
        simpa using P.prod_mem_filtration Sᶜ (a := fun _ ↦ (0 : ℤ))
          (z := fun j ↦ M_F (σ j) j) fun j _ ↦ hM_all (σ j) j
      simpa [hScard] using P.mul_mem_filtration h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simpa [hσ] using hprod_mem
    · simpa [hσ] using Submodule.neg_mem _ hprod_mem
  rw [← hMord]
  exact (P.mem_filtration_iff_le_ord hMdet_ne).mp hdet_mem

/-- The `ℕ`-valued form of `TauCeti.Place.finrank_ker_map_residue_le_ord_det`. -/
theorem finrank_ker_map_residue_le_toNat_ord_det {n : Type w} [Fintype n] [DecidableEq n]
    (A : Matrix n n P.integers)
    (hdet : (A.map (algebraMap P.integers F)).det ≠ 0) :
    Module.finrank P.ResidueField
      (LinearMap.ker (A.map (IsLocalRing.residue P.integers)).mulVecLin) ≤
      (P.ord (A.map (algebraMap P.integers F)).det).toNat := by
  have hle := P.finrank_ker_map_residue_le_ord_det A hdet
  omega

end MatrixKernel

section MapOverBase

/-- Transport of a place of `F' / k'` along an `F`-automorphism `σ` of `F'` when `k' / k` is
integral: `σ` fixes `k`, so it acts on `Place k F'`, which identifies canonically with
`Place k' F'`. -/
noncomputable def mapOverBase {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k'] [Field F] [Field F'] [Algebra k' F'] [Algebra F F']
    (P' : Place k' F') (k : Type u)
    [Field k] [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [Algebra.IsIntegral k k']
    [Algebra k F] [IsScalarTower k F F']
    (σ : F' ≃ₐ[F] F') : Place k' F' :=
  constantsEquiv k k' F' (((constantsEquiv k k' F').symm P').map (σ.restrictScalars k))

/-- Unfolding identity for `TauCeti.Place.mapOverBase`. -/
theorem mapOverBase_def {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k'] [Field F] [Field F'] [Algebra k' F'] [Algebra F F']
    (P' : Place k' F') (k : Type u)
    [Field k] [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [Algebra.IsIntegral k k']
    [Algebra k F] [IsScalarTower k F F']
    (σ : F' ≃ₐ[F] F') :
    P'.mapOverBase k σ =
      constantsEquiv k k' F' (((constantsEquiv k k' F').symm P').map (σ.restrictScalars k)) := by
  rw [mapOverBase]

section MapOverBaseAPI

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F'] [Algebra k' F'] [IsScalarTower k k' F']
variable [Algebra.IsIntegral k k'] [Algebra F F'] [Algebra k F] [IsScalarTower k F F']

/-- The valuation of `P'.mapOverBase k σ` is `P'.valuation` precomposed with `σ⁻¹`. -/
@[simp]
theorem valuation_mapOverBase (P' : Place k' F') (σ : F' ≃ₐ[F] F') (x : F') :
    (P'.mapOverBase k σ).valuation x = P'.valuation (σ.symm x) := by
  rw [mapOverBase_def, valuation_constantsEquiv, valuation_map, valuation_constantsEquiv_symm]
  rfl

/-- Evaluating the valuation of `P'.mapOverBase k σ` at `σ x` recovers `P'.valuation x`. -/
theorem valuation_mapOverBase_apply (P' : Place k' F') (σ : F' ≃ₐ[F] F') (x : F') :
    (P'.mapOverBase k σ).valuation (σ x) = P'.valuation x := by
  simp

/-- The order function of `P'.mapOverBase k σ` is `P'.ord` precomposed with `σ⁻¹`. -/
@[simp]
theorem ord_mapOverBase (P' : Place k' F') (σ : F' ≃ₐ[F] F') (x : F') :
    (P'.mapOverBase k σ).ord x = P'.ord (σ.symm x) := by
  rw [ord_def, ord_def, valuation_mapOverBase]

/-- Evaluating the order function of `P'.mapOverBase k σ` at `σ x` recovers `P'.ord x`. -/
theorem ord_mapOverBase_apply (P' : Place k' F') (σ : F' ≃ₐ[F] F') (x : F') :
    (P'.mapOverBase k σ).ord (σ x) = P'.ord x := by
  simp

/-- The identity automorphism acts trivially under `TauCeti.Place.mapOverBase`. -/
@[simp]
theorem mapOverBase_one (P' : Place k' F') :
    P'.mapOverBase k (1 : F' ≃ₐ[F] F') = P' := by
  rw [mapOverBase_def, show (1 : F' ≃ₐ[F] F').restrictScalars k = AlgEquiv.refl from rfl,
    map_refl, Equiv.apply_symm_apply]

/-- Composition law for `TauCeti.Place.mapOverBase`. -/
@[simp]
theorem mapOverBase_mul (P' : Place k' F') (σ τ : F' ≃ₐ[F] F') :
    P'.mapOverBase k (σ * τ) = (P'.mapOverBase k τ).mapOverBase k σ := by
  rw [mapOverBase_def, mapOverBase_def, mapOverBase_def, Equiv.symm_apply_apply, map_map]
  rfl

/-- `TauCeti.Place.mapOverBase` preserves restriction to `F`. -/
@[simp]
theorem restrict_mapOverBase [Algebra.IsIntegral F F'] (P' : Place k' F') (σ : F' ≃ₐ[F] F') :
    (P'.mapOverBase k σ).restrict k F = P'.restrict k F := by
  rw [restrict_eq_iff_integers_le]
  intro f hf
  rw [mem_integers_iff, valuation_mapOverBase, show σ.symm (algebraMap F F' f) = algebraMap F F' f
    from σ.symm.commutes f, ← mem_integers_iff, ← mem_integers_restrict_iff (k := k) (F := F)]
  exact hf

private theorem degree_constantsEquiv_symm [FiniteDimensional k k'] (P' : Place k' F') :
    ((constantsEquiv k k' F').symm P').degree = Module.finrank k k' * P'.degree := by
  let Q := (constantsEquiv k k' F').symm P'
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have hfin := Module.finrank_mul_finrank k k' P'.ResidueField
  rw [← P'.degree_eq_finrank] at hfin
  rw [Q.degree_eq_finrank, hfin]
  let rInt : Q.integers ≃+* P'.integers :=
    { toFun := fun x ↦ ⟨x.1, (integers_constantsEquiv_symm (k := k) P') ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, (integers_constantsEquiv_symm (k := k) P').symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have eRes : Q.ResidueField ≃ₐ[k] P'.ResidueField :=
    AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv rInt) fun c ↦ by
      rw [algebraMap_residueField (R := k) (P := Q), algebraMap_residueField (R := k) (P := P'),
        IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      refine congrArg (IsLocalRing.residue _) (Subtype.ext ?_)
      change ((algebraMap k Q.integers c : Q.integers) : F') =
        ((algebraMap k P'.integers c : P'.integers) : F')
      rw [coe_algebraMap_constants, IsScalarTower.algebraMap_apply k k' P'.integers,
        coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply k k' F']
  exact eRes.toLinearEquiv.finrank_eq

/-- `TauCeti.Place.mapOverBase` preserves the degree of a place over `k'`. -/
@[simp]
theorem degree_mapOverBase [FiniteDimensional k k'] (P' : Place k' F') (σ : F' ≃ₐ[F] F') :
    (P'.mapOverBase k σ).degree = P'.degree := by
  have h1 := degree_constantsEquiv_symm (k := k) (P'.mapOverBase k σ)
  have h2 := degree_constantsEquiv_symm (k := k) P'
  have hsymm : (constantsEquiv k k' F').symm (P'.mapOverBase k σ) =
      ((constantsEquiv k k' F').symm P').map (σ.restrictScalars k) :=
    (constantsEquiv k k' F').symm_apply_apply _
  rw [hsymm, degree_map, h2] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1.symm

end MapOverBaseAPI

end MapOverBase

end TauCeti.Place

namespace FunctionField.ConstantExtension

open TauCeti TauCeti.Place

section FinitePlaces

/-- Over a finite constant field, an algebraic function field has only finitely many places of
any given degree. -/
theorem finite_setOf_degree_eq {k : Type u} {F : Type v} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (r : ℕ) :
    {P : Place k F | P.degree = r}.Finite :=
  (finite_setOf_degree_le hF r).subset fun _ hP ↦ hP.le

end FinitePlaces

section ConstantSplitting

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Finite k] [Field k'] [Finite k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **Degree of a place in a finite constant-field extension of finite fields** (Stichtenoth,
Proposition 3.6.3 / Theorem 3.6.3): if `k' / k` is an extension of finite fields, `k` is exact
in `F`, and `F' = F · k'`, then every place `P'` of `F' / k'` lying over `P = P'|_{F}` has
degree `deg P' = deg P / gcd (deg P) [k' : k]`. -/
theorem degree_eq_div_gcd_of_constantCompositum_eq_top
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) [Algebra.IsIntegral F F'] (P' : Place k' F') :
    P'.degree =
      (P'.restrict k F).degree / Nat.gcd (P'.restrict k F).degree (Module.finrank k k') := by
  let P := P'.restrict k F
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : FiniteDimensional k P'.ResidueField := Module.Finite.trans (R := k) k' P'.ResidueField
  have : Finite P.ResidueField := Module.finite_of_finite k
  have : Finite P'.ResidueField := Module.finite_of_finite k'
  let d := P.degree
  let a := Module.finrank k k'
  let m := Module.finrank k P'.ResidueField
  have hm_a : m = a * P'.degree := by
    rw [P'.degree_eq_finrank]
    exact (Module.finrank_mul_finrank k k' P'.ResidueField).symm
  have hm_d : m = d * Module.finrank P.ResidueField P'.ResidueField := by
    change m = P.degree * Module.finrank P.ResidueField P'.ResidueField
    rw [P.degree_eq_finrank]
    exact (Module.finrank_mul_finrank k P.ResidueField P'.ResidueField).symm
  have hlcm_dvd : Nat.lcm d a ∣ m :=
    Nat.lcm_dvd ⟨_, hm_d⟩ ⟨_, hm_a⟩
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite P.ResidueField
  let _ := Fintype.ofFinite k'
  let _ := Fintype.ofFinite P'.ResidueField
  let q := Fintype.card k
  have hq_gt : 1 < q := by
    simpa [q, Nat.card_eq_fintype_card] using (Finite.one_lt_card (α := k))
  let L := Nat.lcm d a
  have hd_pos : 0 < d := P.one_le_degree_of_isFunctionField hF
  have ha_pos : 0 < a := Module.finrank_pos
  have hL_pos : 0 < L := Nat.lcm_pos hd_pos ha_pos
  let φ : P'.ResidueField →ₐ[k] P'.ResidueField :=
    (FiniteField.frobeniusAlgHom k P'.ResidueField) ^ L
  have hφ_apply (z : P'.ResidueField) : φ z = z ^ (q ^ L) := by
    change ((FiniteField.frobeniusAlgHom k P'.ResidueField) ^ L) z = z ^ (q ^ L)
    induction L with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, FiniteField.coe_frobeniusAlgHom, pow_succ, pow_mul]
  let eqL : IntermediateField P.ResidueField P'.ResidueField :=
    { carrier := {z : P'.ResidueField | φ z = z}
      mul_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, hx, hy]
      one_mem' := by simp
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_add, hx, hy]
      zero_mem' := by simp
      inv_mem' := fun _ hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, hx]
      algebraMap_mem' := fun x ↦ by
        simp only [Set.mem_ofPred_eq, hφ_apply, ← map_pow]
        obtain ⟨t, ht⟩ : d ∣ L := Nat.dvd_lcm_left d a
        have hcardP : Fintype.card P.ResidueField = q ^ d := by
          change Fintype.card P.ResidueField = Fintype.card k ^ P.degree
          rw [P.degree_eq_finrank]
          exact Module.card_eq_pow_finrank
        have hpow : x ^ (q ^ L) = x := by
          rw [ht, pow_mul, ← hcardP]
          exact FiniteField.pow_card_pow t x
        rw [hpow] }
  have hk'_le : ∀ c : k', algebraMap k' P'.ResidueField c ∈ eqL := fun c ↦ by
    change φ (algebraMap k' P'.ResidueField c) = algebraMap k' P'.ResidueField c
    rw [hφ_apply, ← map_pow]
    obtain ⟨t, ht⟩ : a ∣ L := Nat.dvd_lcm_right d a
    have hcardk' : Fintype.card k' = q ^ a := Module.card_eq_pow_finrank
    have hpow : c ^ (q ^ L) = c := by
      rw [ht, pow_mul, ← hcardk']
      exact FiniteField.pow_card_pow t c
    rw [hpow]
  have heqL_top : eqL = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top
      hF hex hcomp P', IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact hk'_le c
  have hfix : ∀ z : P'.ResidueField, z ^ (q ^ L) = z := fun z ↦ by
    have hz : z ∈ eqL := heqL_top ▸ IntermediateField.mem_top
    exact (hφ_apply z).symm.trans hz
  have hm_le : m ≤ L := by
    classical
    have hqL_gt : 1 < q ^ L := one_lt_pow₀ hq_gt hL_pos.ne'
    let f : P'.ResidueField[X] := X ^ (q ^ L) - X
    have hdeg_f : f.natDegree = q ^ L := natDegree_X_pow_sub_X hqL_gt
    have hf_ne : f ≠ 0 := by
      intro h0
      simp [h0] at hdeg_f
      omega
    have hroots : ∀ z : P'.ResidueField, z ∈ f.roots := fun z ↦ by
      rw [mem_roots hf_ne, IsRoot, eval_sub, eval_pow, eval_X, hfix z, sub_self]
    have hcard_le : Fintype.card P'.ResidueField ≤ q ^ L := by
      rw [← hdeg_f]
      calc Fintype.card P'.ResidueField = Finset.univ.card := rfl
        _ ≤ f.roots.toFinset.card :=
          Finset.card_le_card fun z _ ↦ Multiset.mem_toFinset.mpr (hroots z)
        _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := card_roots' f
    have hcardP' : Fintype.card P'.ResidueField = q ^ m := Module.card_eq_pow_finrank
    rw [hcardP'] at hcard_le
    exact (Nat.pow_le_pow_iff_right hq_gt).mp hcard_le
  have hm_pos : 0 < m := Module.finrank_pos
  have hm_eq : m = L := Nat.le_antisymm hm_le (Nat.le_of_dvd hm_pos hlcm_dvd)
  have hmul : a * P'.degree = a * (d / Nat.gcd d a) := by
    calc a * P'.degree = m := hm_a.symm
      _ = L := hm_eq
      _ = (d * a) / Nat.gcd d a := by rw [← Nat.gcd_mul_lcm d a, Nat.mul_div_cancel_left _
            (Nat.gcd_pos_of_pos_left a hd_pos)]
      _ = a * (d / Nat.gcd d a) := by
            rw [Nat.mul_comm d a, Nat.mul_div_assoc _ (Nat.gcd_dvd_left d a)]
  exact Nat.eq_of_mul_eq_mul_left ha_pos hmul

/-- **Number of places lying over a place in a finite constant-field extension of finite
fields** (Stichtenoth, Proposition 3.6.3 / Theorem 3.6.3): the fibre over `P` has cardinality
`gcd (deg P) [k' : k]`. -/
theorem ncard_restrict_eq_gcd_of_constantCompositum_eq_top
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) [Algebra.IsIntegral F F'] (P : Place k F) :
    {P' : Place k' F' | P'.restrict k F = P}.ncard =
      Nat.gcd P.degree (Module.finrank k k') := by
  have hfin : {P' : Place k' F' | P'.restrict k F = P}.Finite :=
    finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  have hsum := finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex hcomp P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hconst : ∀ P' ∈ hfin.toFinset,
      P'.degree = P.degree / Nat.gcd P.degree (Module.finrank k k') := by
    intro P' hP'
    have hrest : P'.restrict k F = P := hfin.mem_toFinset.mp hP'
    have hdeg := degree_eq_div_gcd_of_constantCompositum_eq_top hF hex hcomp P'
    rwa [hrest] at hdeg
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin] at hsum
  have hd_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hg_dvd : Nat.gcd P.degree (Module.finrank k k') ∣ P.degree := Nat.gcd_dvd_left _ _
  have hdiv_pos : 0 < P.degree / Nat.gcd P.degree (Module.finrank k k') :=
    Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd) (Nat.gcd_pos_of_pos_left _ hd_pos)
  have hmul :
      {P' : Place k' F' | P'.restrict k F = P}.ncard *
          (P.degree / Nat.gcd P.degree (Module.finrank k k')) =
        Nat.gcd P.degree (Module.finrank k k') *
          (P.degree / Nat.gcd P.degree (Module.finrank k k')) := by
    rw [hsum, Nat.mul_div_cancel' hg_dvd]
  exact Nat.eq_of_mul_eq_mul_right hdiv_pos hmul

/-- **Degree-one criterion in a finite constant-field extension of finite fields**: a place
`P'` of `F' / k'` has degree `1` if and only if the degree of `P'|_{F}` divides `[k' : k]`. -/
theorem degree_eq_one_iff_degree_restrict_dvd_of_constantCompositum_eq_top
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) [Algebra.IsIntegral F F'] (P' : Place k' F') :
    P'.degree = 1 ↔ (P'.restrict k F).degree ∣ Module.finrank k k' := by
  rw [degree_eq_div_gcd_of_constantCompositum_eq_top hF hex hcomp P']
  set d := (P'.restrict k F).degree
  set a := Module.finrank k k'
  have hd_pos : 0 < d := (P'.restrict k F).one_le_degree_of_isFunctionField hF
  constructor
  · intro hdiv
    have hgcd_eq : Nat.gcd d a = d := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
      rw [hdiv, mul_one] at h
      exact h
    rw [← hgcd_eq]
    exact Nat.gcd_dvd_right d a
  · intro hdvd
    rw [Nat.gcd_eq_left hdvd, Nat.div_self hd_pos]

/-- **Count of rational places in a finite constant-field extension of finite fields**
(Stichtenoth, Corollary 3.6.4):
`#{P' ∈ Places(F'/k') | deg P' = 1} = ∑ d ∣ [k':k], d * #{P ∈ Places(F/k) | deg P = d}`. -/
theorem ncard_degree_one_eq_sum_divisors_of_constantCompositum_eq_top
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) :
    {P' : Place k' F' | P'.degree = 1}.ncard =
      ∑ d ∈ (Module.finrank k k').divisors, d * {P : Place k F | P.degree = d}.ncard := by
  classical
  let := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hfin' : {P' : Place k' F' | P'.degree = 1}.Finite := finite_setOf_degree_eq hF' 1
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have ha_pos : 0 < Module.finrank k k' := Module.finrank_pos
  let T : Finset (Place k F) :=
    (Module.finrank k k').divisors.biUnion fun d ↦ (finite_setOf_degree_eq hF d).toFinset
  have hmaps : ∀ P' ∈ hfin'.toFinset, P'.restrict k F ∈ T := by
    intro P' hP'
    have hdeg1 : P'.degree = 1 := hfin'.mem_toFinset.mp hP'
    have hdvd : (P'.restrict k F).degree ∣ Module.finrank k k' :=
      (degree_eq_one_iff_degree_restrict_dvd_of_constantCompositum_eq_top
        hF hex hcomp P').mp hdeg1
    refine Finset.mem_biUnion.mpr ⟨(P'.restrict k F).degree,
      Nat.mem_divisors.mpr ⟨hdvd, ha_pos.ne'⟩, ?_⟩
    exact (finite_setOf_degree_eq hF _).mem_toFinset.mpr rfl
  rw [Set.ncard_eq_toFinset_card _ hfin',
    Finset.card_eq_sum_card_fiberwise (f := fun P' : Place k' F' ↦ P'.restrict k F) hmaps]
  have hfib : ∀ P ∈ T,
      (hfin'.toFinset.filter fun P' ↦ P'.restrict k F = P).card = P.degree := by
    intro P hP
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    have hdvd : P.degree ∣ Module.finrank k k' := by
      have hdegP : P.degree = d := (finite_setOf_degree_eq hF d).mem_toFinset.mp hPd
      rw [hdegP]
      exact (Nat.mem_divisors.mp hd).1
    have hfinP := finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
    have heq : (hfin'.toFinset.filter fun P' ↦ P'.restrict k F = P) = hfinP.toFinset := by
      ext P'
      simp only [Finset.mem_filter, hfin'.mem_toFinset, hfinP.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rw [degree_eq_one_iff_degree_restrict_dvd_of_constantCompositum_eq_top hF hex hcomp P', h]
      exact hdvd
    rw [heq, ← Set.ncard_eq_toFinset_card _ hfinP,
      ncard_restrict_eq_gcd_of_constantCompositum_eq_top hF hex hcomp P, Nat.gcd_eq_left hdvd]
  rw [Finset.sum_congr rfl hfib]
  have hdisj : Set.PairwiseDisjoint (Module.finrank k k').divisors
      (fun d ↦ (finite_setOf_degree_eq hF d).toFinset) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [(finite_setOf_degree_eq hF d₁).mem_toFinset] at hP₁
    rw [(finite_setOf_degree_eq hF d₂).mem_toFinset] at hP₂
    exact hne (hP₁.symm.trans hP₂)
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∀ P ∈ (finite_setOf_degree_eq hF d).toFinset, P.degree = d :=
    fun P hP ↦ (finite_setOf_degree_eq hF d).mem_toFinset.mp hP
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (finite_setOf_degree_eq hF d), mul_comm]

end ConstantSplitting

section FrobeniusOrbits

private theorem restrict_constantsEquiv {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Algebra.IsIntegral k k'] [Algebra.IsIntegral F F'] (Q : Place k F') :
    (constantsEquiv k k' F' Q).restrict k F = Q.restrict k F :=
  eq_of_integers_le fun _ hf ↦ by
    rw [mem_integers_restrict_iff, integers_constantsEquiv,
      ← mem_integers_restrict_iff (k := k) (F := F)] at hf
    exact hf

private theorem restrict_constantsEquiv_symm {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Algebra.IsIntegral k k'] [Algebra.IsIntegral F F'] (P' : Place k' F') :
    ((constantsEquiv k k' F').symm P').restrict k F = P'.restrict k F :=
  eq_of_integers_le fun _ hf ↦ by
    rw [mem_integers_restrict_iff, integers_constantsEquiv_symm,
      ← mem_integers_restrict_iff (k := k) (F := F)] at hf
    exact hf

private theorem isGalois_of_constantCompositum_eq_top
    {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F'] [Finite k']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hcomp : constantCompositum F k' F' = ⊤) :
    IsGalois F F' := by
  have : Algebra.IsSeparable k k' := inferInstance
  have : Algebra.IsSeparable F F' :=
    isSeparable_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : FiniteDimensional F F' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let _ := Fintype.ofFinite k'
  let q' := Fintype.card k'
  have hq'_gt : 1 < q' := by
    simpa [q', Nat.card_eq_fintype_card] using (Finite.one_lt_card (α := k'))
  let p : F[X] := X ^ q' - X
  have hp_split : (p.map (algebraMap F F')).Splits := by
    have hsplit_k' : (X ^ q' - X : k'[X]).Splits := by
      simpa [q', Nat.card_eq_fintype_card] using Polynomial.splits_X_pow_nat_card_sub_X (K := k')
    have hmap := hsplit_k'.map (algebraMap k' F')
    simpa [p] using hmap
  have hp_ne : p ≠ 0 := by
    have hdeg : p.natDegree = q' := by
      simpa [p] using Polynomial.natDegree_X_pow_sub_X hq'_gt
    intro h0
    simp [h0] at hdeg
    omega
  have hp_adjoin : Algebra.adjoin F (p.rootSet F') = ⊤ := by
    rw [eq_top_iff,
      ← adjoin_range_algebraMap_of_constantCompositum_eq_top (k := k) (k' := k') hcomp,
      Algebra.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    refine Algebra.subset_adjoin ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hp_ne, ?_⟩
    simp only [p, aeval_sub, aeval_X_pow, aeval_X]
    rw [← map_pow, FiniteField.pow_card c, sub_self]
  have : Polynomial.IsSplittingField F F' p := ⟨hp_split, hp_adjoin⟩
  have : Normal F F' := Normal.of_isSplittingField p
  exact IsGalois.mk

private noncomputable def constantRestrictionHom
    {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F'] [Finite k']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] :
    (F' ≃ₐ[F] F') →* (k' ≃ₐ[k] k') :=
  (AlgHom.restrictNormalHom (IsScalarTower.toAlgHom k k' F')).comp
    (AlgEquiv.restrictScalarsHom k)

private theorem constantRestrictionHom_bijective
    {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F'] [Finite k']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hex : IsIntegrallyClosedIn k F) (hcomp : constantCompositum F k' F' = ⊤) :
    Function.Bijective (constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F')) := by
  have : IsGalois F F' := isGalois_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : FiniteDimensional F F' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have hinj :
      Function.Injective (constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F')) := by
    intro σ₁ σ₂ hσ
    apply AlgEquiv.ext
    have hfix : ∀ x : F', σ₁.symm (σ₂ x) = x := by
      have hcomm : ∀ c : k', σ₂ (algebraMap k' F' c) = σ₁ (algebraMap k' F' c) := fun c ↦ by
        have h1 := AlgHom.restrictNormalHom_commutes (IsScalarTower.toAlgHom k k' F')
          (σ₁.restrictScalars k) c
        have h2 := AlgHom.restrictNormalHom_commutes (IsScalarTower.toAlgHom k k' F')
          (σ₂.restrictScalars k) c
        have hres : (AlgHom.restrictNormalHom (IsScalarTower.toAlgHom k k' F'))
            (σ₁.restrictScalars k) =
          (AlgHom.restrictNormalHom (IsScalarTower.toAlgHom k k' F'))
            (σ₂.restrictScalars k) := hσ
        change algebraMap k' F' _ = σ₁ (algebraMap k' F' c) at h1
        change algebraMap k' F' _ = σ₂ (algebraMap k' F' c) at h2
        rw [← h2, ← hres, h1]
      let E : Subalgebra F F' := AlgHom.equalizer (σ₁.symm * σ₂).toAlgHom (AlgHom.id F F')
      have hE : E = ⊤ := by
        rw [eq_top_iff, ← adjoin_range_algebraMap_of_constantCompositum_eq_top
          (k := k) (k' := k') hcomp, Algebra.adjoin_le_iff]
        rintro _ ⟨c, rfl⟩
        change σ₁.symm (σ₂ (algebraMap k' F' c)) = algebraMap k' F' c
        rw [hcomm c, AlgEquiv.symm_apply_apply]
      intro x
      have hx : x ∈ (⊤ : Subalgebra F F') := Algebra.mem_top
      rw [← hE] at hx
      exact hx
    intro x
    have := congrArg σ₁ (hfix x)
    simpa using this.symm
  have hcard : Nat.card (F' ≃ₐ[F] F') = Nat.card (k' ≃ₐ[k] k') := by
    rw [IsGalois.card_aut_eq_finrank F F', IsGalois.card_aut_eq_finrank k k']
    have hrank := finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex
    rwa [hcomp, IntermediateField.finrank_top'] at hrank
  have : Finite (F' ≃ₐ[F] F') := inferInstance
  have : Finite (k' ≃ₐ[k] k') := inferInstance
  let _ := Fintype.ofFinite (F' ≃ₐ[F] F')
  let _ := Fintype.ofFinite (k' ≃ₐ[k] k')
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem constantRestrictionHom_eq_frobenius_iff
    {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F'] [Fintype k] [Finite k']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (Φ : F' ≃ₐ[F] F') :
    constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F') Φ =
        FiniteField.frobeniusAlgEquivOfAlgebraic k k' ↔
      ∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k) := by
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hΦ c
    have hcomm := AlgHom.restrictNormalHom_commutes (IsScalarTower.toAlgHom k k' F')
      (Φ.restrictScalars k) c
    change algebraMap k' F'
        ((constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F') Φ) c) =
      Φ (algebraMap k' F' c) at hcomm
    rw [hΦ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hcomm
    exact hcomm.symm
  · intro hΦ
    apply AlgEquiv.ext
    intro c
    apply (algebraMap k' F').injective
    have hcomm := AlgHom.restrictNormalHom_commutes (IsScalarTower.toAlgHom k k' F')
      (Φ.restrictScalars k) c
    change algebraMap k' F'
        ((constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F') Φ) c) =
      Φ (algebraMap k' F' c) at hcomm
    rw [hcomm, hΦ c, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]

private theorem exists_frobenius_algEquiv
    {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F'] [Finite k] [Finite k']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hex : IsIntegrallyClosedIn k F) (hcomp : constantCompositum F k' F' = ⊤) :
    ∃ Φ : F' ≃ₐ[F] F',
      ∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k) := by
  let _ := Fintype.ofFinite k
  obtain ⟨Φ, hΦ⟩ := (constantRestrictionHom_bijective (k := k) (k' := k') (F := F) (F' := F')
    hex hcomp).2 (FiniteField.frobeniusAlgEquivOfAlgebraic k k')
  exact ⟨Φ, (constantRestrictionHom_eq_frobenius_iff Φ).mp hΦ⟩

private theorem exists_frobenius_pow_eq_of_algEquiv
    {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
    [Field k] [Field k'] [Field F] [Field F'] [Finite k] [Finite k']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hex : IsIntegrallyClosedIn k F) (hcomp : constantCompositum F k' F' = ⊤)
    (Φ : F' ≃ₐ[F] F')
    (hΦ : ∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k))
    (σ : F' ≃ₐ[F] F') :
    ∃ m : ℕ, Φ ^ m = σ := by
  let _ := Fintype.ofFinite k
  have hresΦ : constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F') Φ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k k' :=
    (constantRestrictionHom_eq_frobenius_iff Φ).mpr hΦ
  have hbij := constantRestrictionHom_bijective (k := k) (k' := k') (F := F) (F' := F') hex hcomp
  obtain ⟨m, hm⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k k').2
    (constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F') σ)
  dsimp only at hm
  refine ⟨m.1, hbij.1 ?_⟩
  rw [map_pow, hresΦ, hm]

section FrobeniusOrbitTheorems

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F'] [Finite k] [Finite k']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **Transitivity of the Frobenius group on a fibre**: in a finite constant-field extension
`F' = F · k'` of finite fields with `k` exact in `F`, any two places of `F' / k'` lying over the
same place of `F / k` lie in the same orbit under powers of the Frobenius automorphism `Φ`. -/
theorem exists_frobenius_pow_mapOverBase_eq_of_restrict_eq
    (hex : IsIntegrallyClosedIn k F) (hcomp : constantCompositum F k' F' = ⊤)
    (Φ : F' ≃ₐ[F] F')
    (hΦ : ∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k))
    [Algebra.IsIntegral F F']
    {P'₁ P'₂ : Place k' F'} (h : P'₁.restrict k F = P'₂.restrict k F) :
    ∃ m : ℕ, P'₁.mapOverBase k (Φ ^ m) = P'₂ := by
  have : IsGalois F F' := isGalois_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have : FiniteDimensional F F' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let Q₁ := (constantsEquiv k k' F').symm P'₁
  let Q₂ := (constantsEquiv k k' F').symm P'₂
  have hQ : Q₁.restrict k F = Q₂.restrict k F := by
    rw [restrict_constantsEquiv_symm, restrict_constantsEquiv_symm, h]
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_restrict_eq hQ
  obtain ⟨m, rfl⟩ := exists_frobenius_pow_eq_of_algEquiv hex hcomp Φ hΦ σ
  refine ⟨m, ?_⟩
  rw [mapOverBase_def]
  change constantsEquiv k k' F' ((Φ ^ m) • Q₁) = P'₂
  rw [hσ]
  exact (constantsEquiv k k' F').apply_symm_apply P'₂

/-- **Frobenius stabilizer period formula**: in a finite constant-field extension `F' = F · k'`
of finite fields with `k` exact in `F`, a power `Φ ^ m` of the Frobenius automorphism fixes `P'`
if and only if `gcd (deg (P'|_{F})) [k' : k] ∣ m`. -/
theorem frobenius_pow_mapOverBase_eq_self_iff_gcd_dvd
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤)
    (Φ : F' ≃ₐ[F] F')
    (hΦ : ∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k))
    [Algebra.IsIntegral F F']
    (P' : Place k' F') (m : ℕ) :
    P'.mapOverBase k (Φ ^ m) = P' ↔
      Nat.gcd (P'.restrict k F).degree (Module.finrank k k') ∣ m := by
  have : IsGalois F F' := isGalois_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : FiniteDimensional F F' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let _ := Fintype.ofFinite k
  let Q := (constantsEquiv k k' F').symm P'
  let P := P'.restrict k F
  let a := Module.finrank k k'
  let g := Nat.gcd P.degree a
  have ha_pos : 0 < a := Module.finrank_pos
  have hd_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hd_pos
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right P.degree a
  have hq_pos : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha_pos hg_dvd_a) hg_pos
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' hg_dvd_a
  have hresΦ : constantRestrictionHom (k := k) (k' := k') (F := F) (F' := F') Φ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k k' :=
    (constantRestrictionHom_eq_frobenius_iff Φ).mpr hΦ
  have hbij := constantRestrictionHom_bijective (k := k) (k' := k') (F := F) (F' := F') hex hcomp
  have hordΦ : orderOf Φ = a := by
    rw [← orderOf_injective _ hbij.1 Φ, hresΦ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  have hfib_card : {R : Place k F' | R.restrict k F = Q.restrict k F}.ncard = g := by
    have hQ_eq : Q.restrict k F = P := restrict_constantsEquiv_symm P'
    have heq_set : (constantsEquiv k k' F') '' {R : Place k F' | R.restrict k F = Q.restrict k F} =
        {R' : Place k' F' | R'.restrict k F = P} := by
      ext R'
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨R, hR, rfl⟩
        rw [restrict_constantsEquiv, hR, hQ_eq]
      · intro hR'
        refine ⟨(constantsEquiv k k' F').symm R', ?_, (constantsEquiv k k' F').apply_symm_apply R'⟩
        rw [restrict_constantsEquiv_symm, hQ_eq, hR']
    rw [← Set.ncard_image_of_injective _ (constantsEquiv k k' F').injective, heq_set]
    exact ncard_restrict_eq_gcd_of_constantCompositum_eq_top hF hex hcomp P
  let H := MulAction.stabilizer (F' ≃ₐ[F] F') Q
  have hH_card : Nat.card H = a / g := by
    have horb := ncard_mul_card_stabilizer_eq_finrank (F := F) Q
    have hrank : Module.finrank F F' = a := by
      have h := finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex
      rwa [hcomp, IntermediateField.finrank_top'] at h
    rw [hfib_card, hrank] at horb
    rw [mul_comm] at horb
    exact Nat.eq_div_of_mul_eq_left hg_pos.ne' horb
  have hH_le : H ≤ Subgroup.zpowers (Φ ^ g) := by
    intro σ hσ
    obtain ⟨t, rfl⟩ := exists_frobenius_pow_eq_of_algEquiv hex hcomp Φ hΦ σ
    have hpow : Φ ^ (t * (a / g)) = 1 := by
      have hsub := pow_card_eq_one' (x := (⟨Φ ^ t, hσ⟩ : H))
      rw [hH_card] at hsub
      rw [pow_mul]
      exact congrArg Subtype.val hsub
    have hdvd_a : a ∣ t * (a / g) := by
      have hord_dvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
      rwa [hordΦ] at hord_dvd
    conv_lhs at hdvd_a => rw [← ha_eq]
    have hdvd_t : g ∣ t := (mul_dvd_mul_iff_right hq_pos.ne').mp
      (by simpa [mul_comm, mul_assoc] using hdvd_a)
    obtain ⟨s, rfl⟩ := hdvd_t
    rw [pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (Φ ^ g)) s
  have hH_eq : H = Subgroup.zpowers (Φ ^ g) := by
    refine Subgroup.eq_of_le_of_card_ge hH_le ?_
    rw [hH_card, Nat.card_zpowers]
    have hpow : (Φ ^ g) ^ (a / g) = 1 := by
      rw [← pow_mul, ha_eq, ← hordΦ, pow_orderOf_eq_one]
    exact Nat.le_of_dvd hq_pos (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  have hiff_mem : P'.mapOverBase k (Φ ^ m) = P' ↔ Φ ^ m ∈ H := by
    rw [mapOverBase_def]
    change constantsEquiv k k' F' ((Φ ^ m) • Q) = P' ↔ (Φ ^ m) • Q = Q
    constructor
    · intro h
      have h' := congrArg (constantsEquiv k k' F').symm h
      simpa [Q] using h'
    · intro h
      rw [h]
      exact (constantsEquiv k k' F').apply_symm_apply P'
  rw [hiff_mem]
  constructor
  · intro hm
    have hpow : Φ ^ (m * (a / g)) = 1 := by
      have hsub := pow_card_eq_one' (x := (⟨Φ ^ m, hm⟩ : H))
      rw [hH_card] at hsub
      rw [pow_mul]
      exact congrArg Subtype.val hsub
    have hdvd : a ∣ m * (a / g) := by
      have hord_dvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
      rwa [hordΦ] at hord_dvd
    conv_lhs at hdvd => rw [← ha_eq]
    exact (mul_dvd_mul_iff_right hq_pos.ne').mp (by simpa [mul_comm, mul_assoc] using hdvd)
  · rintro ⟨s, rfl⟩
    rw [hH_eq, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (Φ ^ g)) s

/-- When `P'` has degree `1` over `k'`, the Frobenius period of `P'` equals
`(P'.restrict k F).degree`. -/
theorem frobenius_pow_mapOverBase_eq_self_iff_degree_restrict_dvd
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤)
    (Φ : F' ≃ₐ[F] F')
    (hΦ : ∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k))
    [Algebra.IsIntegral F F']
    (P' : Place k' F') (hP' : P'.degree = 1) (m : ℕ) :
    P'.mapOverBase k (Φ ^ m) = P' ↔ (P'.restrict k F).degree ∣ m := by
  rw [frobenius_pow_mapOverBase_eq_self_iff_gcd_dvd hF hex hcomp Φ hΦ P' m]
  have hdvd : (P'.restrict k F).degree ∣ Module.finrank k k' :=
    (degree_eq_one_iff_degree_restrict_dvd_of_constantCompositum_eq_top hF hex hcomp P').mp hP'
  rw [Nat.gcd_eq_left hdvd]

/-- **Existence of the cyclic Frobenius action on places of a finite constant-field extension**:
combines existence of the Frobenius lift `Φ : F' ≃ₐ[F] F'` with fibre transitivity and the exact
stabilizer period formula. -/
theorem exists_frobenius_action_on_places_of_constantCompositum_eq_top
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) [Algebra.IsIntegral F F'] :
    ∃ Φ : F' ≃ₐ[F] F',
      (∀ c : k', Φ (algebraMap k' F' c) = algebraMap k' F' (c ^ Nat.card k)) ∧
      (∀ P'₁ P'₂ : Place k' F', P'₁.restrict k F = P'₂.restrict k F →
        ∃ m : ℕ, P'₁.mapOverBase k (Φ ^ m) = P'₂) ∧
      (∀ (P' : Place k' F') (m : ℕ), P'.mapOverBase k (Φ ^ m) = P' ↔
        Nat.gcd (P'.restrict k F).degree (Module.finrank k k') ∣ m) := by
  obtain ⟨Φ, hΦ⟩ := exists_frobenius_algEquiv (k := k) (k' := k') (F := F) (F' := F') hex hcomp
  refine ⟨Φ, hΦ, fun P'₁ P'₂ h ↦
    exists_frobenius_pow_mapOverBase_eq_of_restrict_eq hex hcomp Φ hΦ h,
    fun P' m ↦ frobenius_pow_mapOverBase_eq_self_iff_gcd_dvd hF hex hcomp Φ hΦ P' m⟩

/-- Iterating the Frobenius lift raises the value of an element of `F` at `P'` to the
corresponding `|k|^m`-th power. -/
theorem valuation_mapOverBase_pow_sub_pow_card_pow
    (Φ : F' ≃ₐ[F] F')
    (hΦ : ∀ a : k', Φ (algebraMap k' F' a) = algebraMap k' F' (a ^ Nat.card k))
    (P' : Place k' F') (z : F) (c : k') (m : ℕ) :
    (P'.mapOverBase k (Φ ^ m)).valuation
        (algebraMap F F' z - algebraMap k' F' (c ^ Nat.card k ^ m)) =
      P'.valuation (algebraMap F F' z - algebraMap k' F' c) := by
  have hΦ_pow : ∀ a : k', (Φ ^ m) (algebraMap k' F' a) = algebraMap k' F' (a ^ Nat.card k ^ m) := by
    induction m with
    | zero => simp
    | succ n ih =>
      intro a
      rw [pow_succ', AlgEquiv.mul_apply, ih a, hΦ, pow_succ, pow_mul]
  rw [valuation_mapOverBase, map_sub]
  have hz_fix : (Φ ^ m).symm (algebraMap F F' z) = algebraMap F F' z :=
    (Φ ^ m).symm.commutes z
  have hc_fix : (Φ ^ m).symm (algebraMap k' F' (c ^ Nat.card k ^ m)) = algebraMap k' F' c :=
    (AlgEquiv.symm_apply_eq (Φ ^ m)).mpr (hΦ_pow c).symm
  rw [hz_fix, hc_fix]

/-- Evaluating an element `z ∈ F` with residue `c ∈ k'` at `P'` gives residue `c ^ |k|` at the
Frobenius translate `P'.mapOverBase k Φ`. -/
theorem valuation_mapOverBase_sub_pow_card_lt_one
    (Φ : F' ≃ₐ[F] F')
    (hΦ : ∀ a : k', Φ (algebraMap k' F' a) = algebraMap k' F' (a ^ Nat.card k))
    (P' : Place k' F') {z : F} {c : k'}
    (hc : P'.valuation (algebraMap F F' z - algebraMap k' F' c) < 1) :
    (P'.mapOverBase k Φ).valuation (algebraMap F F' z - algebraMap k' F' (c ^ Nat.card k)) < 1 := by
  have h := valuation_mapOverBase_pow_sub_pow_card_pow Φ hΦ P' z c 1
  simp only [pow_one] at h
  rw [h]
  exact hc

end FrobeniusOrbitTheorems

end FrobeniusOrbits

end FunctionField.ConstantExtension
