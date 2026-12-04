module

public import PaperLib.AlgebraicGeometry.DerivedCategory.ExceptionalCollection
public import PaperLib.AlgebraicGeometry.DerivedCategory.Semiorthogonal

import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Quasiphantom Subcategories, `K₀`-Rank Cancellation, and Exceptional Line-Bundle Collections

Quasiphantom and phantom subcategories in essentially small pretriangulated categories,
unconditional free-rank cancellation for abelian groups against torsion summands, Kuznetsov
additivity for Hochschild homology and triangulated `K₀` along semiorthogonal decompositions, and
(under standard Lean axioms) criteria for exceptional line bundles and exceptional collections of
invertible sheaves in
`DerivedCategory X.Modules` and `DerivedCategory.Bounded X.Modules`.

## Main declarations

* `AddCommGroup.isAddTorsion_of_prod_finInt_addEquiv`, `AddCommGroup.cancelFinIntAddEquiv`,
  `AddCommGroup.finite_of_prod_finInt_addEquiv`,
  `AddCommGroup.subsingleton_of_prod_finInt_addEquiv`, `AddCommGroup.cancelAddEquiv`,
  `AddCommGroup.cancelFinIntAddEquiv_zmod128_witness`.
* `CategoryTheory.Triangulated.IsFiniteGrothendieckGroup`, `IsQuasiphantomSubcategory`,
  `IsPhantomSubcategory`, `IsPhantomSubcategory.isQuasiphantomSubcategory`,
  `hochschild_eq_zero_of_additive`, `sodTorsionK0AddEquiv`, `isQuasiphantomSubcategory_of_sod`,
  `isPhantomSubcategory_iff_subsingleton_of_sod`,
  `isPhantomSubcategory_idKernel_boundedDerived_rat`,
  `not_isQuasiphantomSubcategory_top_boundedDerived_rat`.
* `AlgebraicGeometry.invertibleSheafHomShiftReduceLinearEquiv`,
  `invertibleSheafHomShiftNatLinearEquiv`, `invertibleSheafHomShiftLinearEquiv`,
  `invertibleSheafEndLinearEquiv`, `subsingleton_invertibleSheaf_hom_shift_iff_cohomology`,
  `subsingleton_cohomology_of_mk_eq`,
  `isExceptional_invertibleSheaf`, `isExceptional_bounded_invertibleSheaf`,
  `isExceptional_bounded_invertibleSheaf_of_pg_q_zero`,
  `isExceptionalCollection_invertibleSheaf_iff`,
  `isExceptionalCollection_bounded_invertibleSheaf_iff`,
  `isExceptionalCollection_bounded_invertibleSheaf_of_cohomDim`,
  `isExceptional_invertibleSheaf_projectiveLine`,
  `isExceptional_bounded_invertibleSheaf_projectiveLine`.
-/

@[expose] public section

namespace AddCommGroup
universe u₁ u₂ u₃ u₄

section FinIntCancellation

private lemma isAddTorsion_iff_moduleIsTorsion_int {A : Type u₁} [AddCommGroup A] :
    IsAddTorsion A ↔ Module.IsTorsion ℤ A := by
  constructor
  · intro hA x
    obtain ⟨n, hn, hnx⟩ := (hA x).exists_nsmul_eq_zero
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn.ne')⟩, ?_⟩
    simpa [natCast_zsmul] using hnx
  · intro hA x
    obtain ⟨⟨r, hr⟩, hrx⟩ := @hA x
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hrx' : r • x = 0 := hrx
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨r.natAbs, Int.natAbs_pos.mpr hr0, ?_⟩
    rcases Int.natAbs_eq r with hpos | hneg
    · simpa [← natCast_zsmul, ← hpos] using hrx'
    · have hneg' : (r.natAbs : ℤ) = -r := by omega
      rw [← natCast_zsmul, hneg', neg_zsmul, hrx', neg_zero]

private lemma cardinal_eq_zero_of_add_nat_le {c : Cardinal.{u₁}} {m : ℕ}
    (h : c + (m : Cardinal.{u₁}) ≤ (m : Cardinal.{u₁})) : c = 0 := by
  by_contra hc
  have h1 : (1 : Cardinal.{u₁}) ≤ c := Cardinal.one_le_iff_ne_zero.mpr hc
  have hle : ((m + 1 : ℕ) : Cardinal.{u₁}) ≤ (m : Cardinal.{u₁}) := by
    calc ((m + 1 : ℕ) : Cardinal.{u₁}) = (1 : Cardinal.{u₁}) + (m : Cardinal.{u₁}) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm]
      _ ≤ c + (m : Cardinal.{u₁}) := add_le_add h1 le_rfl
      _ ≤ (m : Cardinal.{u₁}) := h
  have hnat : m + 1 ≤ m := Nat.cast_le.mp hle
  omega

private lemma rank_finInt_prod_torsion {T : Type u₂} [AddCommGroup T] (hT : IsAddTorsion T)
    (m : ℕ) : Module.rank ℤ ((Fin m → ℤ) × T) = (m : Cardinal.{u₂}) := by
  let N : Submodule ℤ ((Fin m → ℤ) × T) := LinearMap.ker (LinearMap.fst ℤ (Fin m → ℤ) T)
  have hN : N ≤ Submodule.torsion ℤ ((Fin m → ℤ) × T) := by
    rintro ⟨v, t⟩ hvt
    have hv : v = 0 := LinearMap.mem_ker.mp hvt
    subst hv
    obtain ⟨n, hn, hnt⟩ := (hT t).exists_nsmul_eq_zero
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn.ne')⟩, ?_⟩
    ext
    · simp
    · simpa [natCast_zsmul] using hnt
  have hq : (((Fin m → ℤ) × T) ⧸ N) ≃ₗ[ℤ] (Fin m → ℤ) :=
    (Submodule.quotEquivOfEq _ _ rfl).trans
      ((LinearMap.fst ℤ (Fin m → ℤ) T).quotKerEquivOfSurjective (fun v ↦ ⟨(v, 0), rfl⟩))
  rw [← rank_quotient_eq_of_le_torsion hN]
  have hlift := hq.lift_rank_eq
  rw [rank_fun', Fintype.card_fin] at hlift
  simpa using hlift

private lemma finInt_eq_zero_of_isOfFinAddOrder {m : ℕ} {v : Fin m → ℤ}
    (hv : IsOfFinAddOrder v) : v = 0 := by
  obtain ⟨n, hn, hnv⟩ := hv.exists_nsmul_eq_zero
  funext i
  have hmul : (n : ℤ) * v i = 0 := by simpa [nsmul_eq_mul] using congrFun hnv i
  exact (mul_eq_zero.mp hmul).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

variable {B : Type u₁} {T : Type u₂} [AddCommGroup B] [AddCommGroup T] {m : ℕ}

/-- **Free-rank cancellation (torsion part)**: if `B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T` and `T` is
a torsion abelian group, then `B` is also a torsion abelian group. -/
theorem isAddTorsion_of_prod_finInt_addEquiv (hT : IsAddTorsion T)
    (e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T) : IsAddTorsion B := by
  rw [isAddTorsion_iff_moduleIsTorsion_int, ← Module.rank_eq_zero_iff_isTorsion]
  have hle : Cardinal.lift.{0} (Module.rank ℤ B) +
      Cardinal.lift.{u₁} (Module.rank ℤ (Fin m → ℤ)) ≤
      Module.rank ℤ (B × (Fin m → ℤ)) :=
    lift_rank_add_lift_rank_le_rank_prod ℤ B (Fin m → ℤ)
  have heq : Cardinal.lift.{u₂} (Module.rank ℤ (B × (Fin m → ℤ))) =
      Cardinal.lift.{u₁} (Module.rank ℤ ((Fin m → ℤ) × T)) :=
    e.toIntLinearEquiv.lift_rank_eq
  rw [rank_finInt_prod_torsion hT m] at heq
  rw [rank_fun', Fintype.card_fin] at hle
  have hle' : Cardinal.lift.{u₂} (Module.rank ℤ B) + (m : Cardinal.{max u₁ u₂}) ≤
      (m : Cardinal.{max u₁ u₂}) := by
    have h1 := Cardinal.lift_le.{u₂}.mpr hle
    simp only [Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_natCast] at h1
    simpa [heq] using h1
  exact Cardinal.lift_eq_zero.mp (cardinal_eq_zero_of_add_nat_le hle')

/-- **Free-rank cancellation equivalence**: any additive isomorphism
`e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T` with `T` torsion induces a canonical additive isomorphism
`B ≃+ T` given by `b ↦ (e (b, 0)).2` and `t ↦ (e.symm (0, t)).1`. -/
def cancelFinIntAddEquiv (hT : IsAddTorsion T)
    (e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T) : B ≃+ T where
  toFun b := (e (b, 0)).2
  invFun t := (e.symm (0, t)).1
  left_inv b := by
    dsimp only
    have hB : IsAddTorsion B := isAddTorsion_of_prod_finInt_addEquiv hT e
    have hfin : IsOfFinAddOrder (e (b, 0)) :=
      e.toAddMonoidHom.isOfFinAddOrder (IsOfFinAddOrder.prod_iff.mpr ⟨hB b, IsOfFinAddOrder.zero⟩)
    have hfst : (e (b, 0)).1 = 0 :=
      finInt_eq_zero_of_isOfFinAddOrder (IsOfFinAddOrder.prod_iff.mp hfin).1
    have hpair : ((0 : Fin m → ℤ), (e (b, 0)).2) = e (b, 0) := Prod.ext hfst.symm rfl
    rw [hpair, e.symm_apply_apply]
  right_inv t := by
    dsimp only
    have hfin : IsOfFinAddOrder (e.symm (0, t)) :=
      e.symm.toAddMonoidHom.isOfFinAddOrder
        (IsOfFinAddOrder.prod_iff.mpr ⟨IsOfFinAddOrder.zero, hT t⟩)
    have hsnd : (e.symm (0, t)).2 = 0 :=
      finInt_eq_zero_of_isOfFinAddOrder (IsOfFinAddOrder.prod_iff.mp hfin).2
    have hpair : ((e.symm (0, t)).1, (0 : Fin m → ℤ)) = e.symm (0, t) := Prod.ext rfl hsnd.symm
    rw [hpair, e.apply_symm_apply]
  map_add' b₁ b₂ := by
    have hsum : ((b₁ + b₂ : B), (0 : Fin m → ℤ)) = (b₁, 0) + (b₂, 0) := by simp
    rw [hsum, map_add, Prod.snd_add]

/-- Forward evaluation of `cancelFinIntAddEquiv`. -/
@[simp, grind =] theorem cancelFinIntAddEquiv_apply (hT : IsAddTorsion T)
    (e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T) (b : B) :
    cancelFinIntAddEquiv hT e b = (e (b, 0)).2 := rfl
/-- Inverse evaluation of `cancelFinIntAddEquiv`. -/
@[simp, grind =] theorem cancelFinIntAddEquiv_symm_apply (hT : IsAddTorsion T)
    (e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T) (t : T) :
    (cancelFinIntAddEquiv hT e).symm t = (e.symm (0, t)).1 := rfl

/-- If `B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T` and `T` is finite, then `B` is finite. -/
theorem finite_of_prod_finInt_addEquiv [Finite T]
    (e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T) : Finite B :=
  Finite.of_equiv T (cancelFinIntAddEquiv isAddTorsion_of_finite e).symm

/-- If `B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T` and `T` is subsingleton, then `B` is subsingleton. -/
theorem subsingleton_of_prod_finInt_addEquiv [Subsingleton T]
    (e : B × (Fin m → ℤ) ≃+ (Fin m → ℤ) × T) : Subsingleton B :=
  (cancelFinIntAddEquiv isAddTorsion_of_finite e).toEquiv.subsingleton

variable {A : Type u₃} {C : Type u₄} [AddCommGroup A] [AddCommGroup C]

/-- Composed cancellation: given `B × A ≃+ C`, `C ≃+ (Fin m → ℤ) × T` with `T` torsion, and
`A ≃+ (Fin m → ℤ)`, construct `B ≃+ T`. -/
def cancelAddEquiv (hT : IsAddTorsion T) (eProd : B × A ≃+ C) (eC : C ≃+ (Fin m → ℤ) × T)
    (eA : A ≃+ (Fin m → ℤ)) : B ≃+ T :=
  cancelFinIntAddEquiv hT (((AddEquiv.refl B).prodCongr eA.symm).trans (eProd.trans eC))

/-- Forward evaluation of `cancelAddEquiv`. -/
@[simp, grind =] theorem cancelAddEquiv_apply (hT : IsAddTorsion T) (eProd : B × A ≃+ C)
    (eC : C ≃+ (Fin m → ℤ) × T) (eA : A ≃+ (Fin m → ℤ)) (b : B) :
    cancelAddEquiv hT eProd eC eA b = (eC (eProd (b, 0))).2 := by
  change (eC (eProd (b, eA.symm 0))).2 = (eC (eProd (b, 0))).2; rw [map_zero]
/-- Inverse evaluation of `cancelAddEquiv`. -/
@[simp, grind =] theorem cancelAddEquiv_symm_apply (hT : IsAddTorsion T) (eProd : B × A ≃+ C)
    (eC : C ≃+ (Fin m → ℤ) × T) (eA : A ≃+ (Fin m → ℤ)) (t : T) :
    (cancelAddEquiv hT eProd eC eA).symm t = (eProd.symm (eC.symm (0, t))).1 := rfl
end FinIntCancellation

/-- Concrete nontrivial witness for `T = (ZMod 2 × ZMod 2) × ZMod 4 × ZMod 8` (order `128`):
`T` is finite, torsion, nontrivial, and any `B` with `B × (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) × T` is
canonically isomorphic to `T`, finite, and nontrivial. -/
theorem cancelFinIntAddEquiv_zmod128_witness :
    let T := (ZMod 2 × ZMod 2) × ZMod 4 × ZMod 8
    Finite T ∧ Fintype.card T = 128 ∧ Nontrivial T ∧ IsAddTorsion T ∧
      ∀ (B : Type) [AddCommGroup B], (B × (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) × T) →
        Nonempty (B ≃+ T) ∧ Finite B ∧ Nontrivial B := by
  refine ⟨inferInstance, ?_, ?_, isAddTorsion_of_finite, fun B _ e ↦ ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  · exact ⟨⟨((0, 0), 0, 0), ((1, 0), 0, 0), by decide⟩⟩
  · let eBT := cancelFinIntAddEquiv isAddTorsion_of_finite e
    have : Nontrivial ((ZMod 2 × ZMod 2) × ZMod 4 × ZMod 8) :=
      ⟨⟨((0, 0), 0, 0), ((1, 0), 0, 0), by decide⟩⟩
    exact ⟨⟨eBT⟩, finite_of_prod_finInt_addEquiv e, eBT.symm.injective.nontrivial⟩
end AddCommGroup

namespace CategoryTheory
open Limits Pretriangulated ZeroObject
universe w v u u'

namespace Triangulated

section QuasiphantomDefinitions
open TauCeti (TriangulatedK0)

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

/-- A triangulated subcategory `A : ObjectProperty C` has *finite Grothendieck group* if
`TauCeti.TriangulatedK0 A.FullSubcategory` is finite. -/
def IsFiniteGrothendieckGroup (A : ObjectProperty C) [A.IsTriangulated] : Prop :=
  Finite (TriangulatedK0 A.FullSubcategory)
/-- Definitional equality expanding `IsFiniteGrothendieckGroup A`. -/
theorem isFiniteGrothendieckGroup_def (A : ObjectProperty C) [A.IsTriangulated] :
    IsFiniteGrothendieckGroup A = Finite (TriangulatedK0 A.FullSubcategory) := rfl
/-- Characterization of `IsFiniteGrothendieckGroup A`. -/
@[simp, grind =] theorem isFiniteGrothendieckGroup_iff (A : ObjectProperty C) [A.IsTriangulated] :
    IsFiniteGrothendieckGroup A ↔ Finite (TriangulatedK0 A.FullSubcategory) := Iff.rfl

/-- A triangulated subcategory `A : ObjectProperty C` is a *quasiphantom subcategory* relative to
graded Hochschild homology dimensions `HH : ℤ → ℕ` if `A` is two-sided admissible, `HH n = 0` for
all `n : ℤ`, and `K₀(A)` is finite. -/
def IsQuasiphantomSubcategory (HH : ℤ → ℕ) (A : ObjectProperty C) [A.IsTriangulated] : Prop :=
  A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧ Finite (TriangulatedK0 A.FullSubcategory)
/-- Definitional equality expanding `IsQuasiphantomSubcategory HH A`. -/
theorem isQuasiphantomSubcategory_def (HH : ℤ → ℕ) (A : ObjectProperty C) [A.IsTriangulated] :
    IsQuasiphantomSubcategory HH A =
      (A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧ Finite (TriangulatedK0 A.FullSubcategory)) :=
  rfl
/-- Characterization of `IsQuasiphantomSubcategory HH A`. -/
@[grind =] theorem isQuasiphantomSubcategory_iff (HH : ℤ → ℕ) (A : ObjectProperty C)
    [A.IsTriangulated] : IsQuasiphantomSubcategory HH A ↔
      A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧ Finite (TriangulatedK0 A.FullSubcategory) :=
  Iff.rfl

/-- A triangulated subcategory `A : ObjectProperty C` is a *phantom subcategory* relative to graded
Hochschild homology dimensions `HH : ℤ → ℕ` if `A` is two-sided admissible, `HH n = 0` for all
`n : ℤ`, and `K₀(A) = 0` (i.e. `Subsingleton (TriangulatedK0 A.FullSubcategory)`). -/
def IsPhantomSubcategory (HH : ℤ → ℕ) (A : ObjectProperty C) [A.IsTriangulated] : Prop :=
  A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧ Subsingleton (TriangulatedK0 A.FullSubcategory)
/-- Definitional equality expanding `IsPhantomSubcategory HH A`. -/
theorem isPhantomSubcategory_def (HH : ℤ → ℕ) (A : ObjectProperty C) [A.IsTriangulated] :
    IsPhantomSubcategory HH A = (A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧
      Subsingleton (TriangulatedK0 A.FullSubcategory)) := rfl
/-- Characterization of `IsPhantomSubcategory HH A`. -/
@[grind =] theorem isPhantomSubcategory_iff (HH : ℤ → ℕ) (A : ObjectProperty C)
    [A.IsTriangulated] : IsPhantomSubcategory HH A ↔ A.IsTwoSidedAdmissible ∧
      (∀ n : ℤ, HH n = 0) ∧ Subsingleton (TriangulatedK0 A.FullSubcategory) := Iff.rfl

section BasicAPI
variable {HH : ℤ → ℕ} {A : ObjectProperty C} [A.IsTriangulated]

/-- If `A` has finite Grothendieck group, then `K₀(A)` is a torsion abelian group. -/
theorem IsFiniteGrothendieckGroup.isAddTorsion (hA : IsFiniteGrothendieckGroup A) :
    IsAddTorsion (TriangulatedK0 A.FullSubcategory) := @isAddTorsion_of_finite _ _ hA
/-- Every quasiphantom subcategory is two-sided admissible. -/
theorem IsQuasiphantomSubcategory.isTwoSidedAdmissible (hA : IsQuasiphantomSubcategory HH A) :
    A.IsTwoSidedAdmissible := hA.1
/-- Every quasiphantom subcategory has vanishing Hochschild homology in all degrees. -/
theorem IsQuasiphantomSubcategory.hochschild_eq_zero (hA : IsQuasiphantomSubcategory HH A)
    (n : ℤ) : HH n = 0 := hA.2.1 n
/-- Every quasiphantom subcategory has finite Grothendieck group `K₀(A)`. -/
theorem IsQuasiphantomSubcategory.finite_triangulatedK0 (hA : IsQuasiphantomSubcategory HH A) :
    Finite (TriangulatedK0 A.FullSubcategory) := hA.2.2
/-- Every quasiphantom subcategory has torsion Grothendieck group `K₀(A)`. -/
theorem IsQuasiphantomSubcategory.isAddTorsion_triangulatedK0
    (hA : IsQuasiphantomSubcategory HH A) : IsAddTorsion (TriangulatedK0 A.FullSubcategory) :=
  @isAddTorsion_of_finite _ _ hA.2.2
/-- Every phantom subcategory is in particular a quasiphantom subcategory. -/
theorem IsPhantomSubcategory.isQuasiphantomSubcategory (hA : IsPhantomSubcategory HH A) :
    IsQuasiphantomSubcategory HH A := ⟨hA.1, hA.2.1, @Finite.of_subsingleton _ hA.2.2⟩
/-- In a phantom subcategory, every element of `K₀(A)` vanishes. -/
theorem IsPhantomSubcategory.triangulatedK0_eq_zero (hA : IsPhantomSubcategory HH A)
    (x : TriangulatedK0 A.FullSubcategory) : x = 0 := hA.2.2.elim x 0
/-- A quasiphantom subcategory is a phantom iff its Grothendieck group is subsingleton. -/
theorem IsQuasiphantomSubcategory.isPhantomSubcategory_iff (hA : IsQuasiphantomSubcategory HH A) :
    IsPhantomSubcategory HH A ↔ Subsingleton (TriangulatedK0 A.FullSubcategory) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hA.1, hA.2.1, h⟩⟩
/-- A subcategory with nontrivial `K₀(A)` is never a phantom subcategory. -/
theorem not_isPhantomSubcategory_of_nontrivial [Nontrivial (TriangulatedK0 A.FullSubcategory)] :
    ¬ IsPhantomSubcategory HH A := fun h ↦ not_subsingleton (TriangulatedK0 A.FullSubcategory) h.2.2
/-- Transporting the quasiphantom condition along `K₀(A) ≃+ T`. -/
theorem isQuasiphantomSubcategory_iff_of_addEquiv {T : Type u'} [AddCommGroup T]
    (e : TriangulatedK0 A.FullSubcategory ≃+ T) :
    IsQuasiphantomSubcategory HH A ↔ A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧ Finite T :=
  ⟨fun h ↦ ⟨h.1, h.2.1, @Finite.of_equiv _ _ h.2.2 e.toEquiv⟩,
    fun h ↦ ⟨h.1, h.2.1, @Finite.of_equiv _ _ h.2.2 e.symm.toEquiv⟩⟩
/-- Transporting the phantom condition along `K₀(A) ≃+ T`. -/
theorem isPhantomSubcategory_iff_of_addEquiv {T : Type u'} [AddCommGroup T]
    (e : TriangulatedK0 A.FullSubcategory ≃+ T) :
    IsPhantomSubcategory HH A ↔ A.IsTwoSidedAdmissible ∧ (∀ n : ℤ, HH n = 0) ∧ Subsingleton T :=
  ⟨fun h ↦ ⟨h.1, h.2.1, @Equiv.subsingleton _ _ e.symm.toEquiv h.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, @Equiv.subsingleton _ _ e.toEquiv h.2.2⟩⟩
/-- If `K₀(A) ≃+ T` with `T` nontrivial, then `A` is not a phantom subcategory. -/
theorem not_isPhantomSubcategory_of_nontrivial_addEquiv {T : Type u'} [AddCommGroup T]
    [Nontrivial T] (e : TriangulatedK0 A.FullSubcategory ≃+ T) : ¬ IsPhantomSubcategory HH A :=
  fun h ↦ not_subsingleton T ((isPhantomSubcategory_iff_of_addEquiv e).mp h).2.2
end BasicAPI
end QuasiphantomDefinitions

section KuznetsovAdditivityAndRecognition
open TauCeti (TriangulatedK0)

/-- **Kuznetsov Hochschild homology additivity cancellation**: if `HH_C n = HH_B n + HH_A n` for
all `n : ℤ`, `HH_C 0 = HH_A 0`, and `HH_C n = 0` for all `n ≠ 0`, then `HH_B n = 0` for all
`n : ℤ`. -/
theorem hochschild_eq_zero_of_additive {HH_C HH_B HH_A : ℤ → ℕ}
    (hAdd : ∀ n : ℤ, HH_C n = HH_B n + HH_A n) (h0 : HH_C 0 = HH_A 0)
    (hNe : ∀ ⦃n : ℤ⦄, n ≠ 0 → HH_C n = 0) (n : ℤ) : HH_B n = 0 := by
  by_cases hn : n = 0
  · subst hn; have h := hAdd 0; omega
  · have h := hAdd n; have hc := hNe hn; omega

/-- Specialization of `hochschild_eq_zero_of_additive` when `HH_C 0 = m` and `HH_A 0 = m`. -/
theorem hochschild_eq_zero_of_additive_eq {HH_C HH_B HH_A : ℤ → ℕ} {m : ℕ}
    (hAdd : ∀ n : ℤ, HH_C n = HH_B n + HH_A n) (hC0 : HH_C 0 = m) (hA0 : HH_A 0 = m)
    (hNe : ∀ ⦃n : ℤ⦄, n ≠ 0 → HH_C n = 0) (n : ℤ) : HH_B n = 0 :=
  hochschild_eq_zero_of_additive hAdd (hC0.trans hA0.symm) hNe n

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a semiorthogonal decomposition `C = ⟨B, A⟩`, if `B` is right admissible then `B` is
two-sided admissible (since `B` is automatically left admissible). -/
theorem isTwoSidedAdmissible_left_of_sod (B A : ObjectProperty C) [B.IsTriangulated]
    [A.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition B A] [B.IsRightAdmissible] :
    B.IsTwoSidedAdmissible :=
  (ObjectProperty.isTwoSidedAdmissible_iff B).mpr
    ⟨inferInstance, ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition B A⟩

variable [EssentiallySmall.{w} C] (B A : ObjectProperty C) [B.IsTriangulated] [A.IsTriangulated]
  [ObjectProperty.IsSemiorthogonalDecomposition B A] {T : Type u'} [AddCommGroup T] {m : ℕ}

/-- **Torsion-`K₀` splitting along a semiorthogonal decomposition**: given `C = ⟨B, A⟩` with
`K₀(C) ≃+ (Fin m → ℤ) × T` (`T` torsion) and `K₀(A) ≃+ (Fin m → ℤ)`, there is a canonical additive
isomorphism `K₀(B) ≃+ T`. -/
noncomputable def sodTorsionK0AddEquiv (hT : IsAddTorsion T)
    (eC : TriangulatedK0 C ≃+ (Fin m → ℤ) × T)
    (eA : TriangulatedK0 A.FullSubcategory ≃+ (Fin m → ℤ)) :
    TriangulatedK0 B.FullSubcategory ≃+ T :=
  AddCommGroup.cancelAddEquiv hT (ObjectProperty.sodGrothendieckGroupAddEquiv B A) eC eA

/-- Under the hypotheses of `sodTorsionK0AddEquiv`, `K₀(B)` is a torsion abelian group. -/
theorem isAddTorsion_triangulatedK0_of_sod (hT : IsAddTorsion T)
    (eC : TriangulatedK0 C ≃+ (Fin m → ℤ) × T)
    (eA : TriangulatedK0 A.FullSubcategory ≃+ (Fin m → ℤ)) :
    IsAddTorsion (TriangulatedK0 B.FullSubcategory) :=
  IsAddTorsion.of_surjective (f := (sodTorsionK0AddEquiv B A hT eC eA).symm.toAddMonoidHom)
    (sodTorsionK0AddEquiv B A hT eC eA).symm.surjective hT

/-- Under the hypotheses of `sodTorsionK0AddEquiv` with `Finite T`, `K₀(B)` is finite. -/
theorem finite_triangulatedK0_of_sod [Finite T] (eC : TriangulatedK0 C ≃+ (Fin m → ℤ) × T)
    (eA : TriangulatedK0 A.FullSubcategory ≃+ (Fin m → ℤ)) :
    Finite (TriangulatedK0 B.FullSubcategory) :=
  Finite.of_equiv T (sodTorsionK0AddEquiv B A isAddTorsion_of_finite eC eA).symm

section Recognition
variable [B.IsRightAdmissible] {HH_C HH_B HH_A : ℤ → ℕ}
  (hAdd : ∀ n : ℤ, HH_C n = HH_B n + HH_A n) (hHH0 : HH_C 0 = HH_A 0)
  (hHHne : ∀ ⦃n : ℤ⦄, n ≠ 0 → HH_C n = 0) [Finite T]
  (eC : TriangulatedK0 C ≃+ (Fin m → ℤ) × T)
  (eA : TriangulatedK0 A.FullSubcategory ≃+ (Fin m → ℤ))
include hAdd hHH0 hHHne eC eA

/-- **Quasiphantom Recognition Theorem**: in a semiorthogonal decomposition `C = ⟨B, A⟩` where `B`
is right admissible, Hochschild homology is additive with `HH_C 0 = HH_A 0` and `HH_C n = 0` for
`n ≠ 0`, `K₀(C) ≃+ (Fin m → ℤ) × T` with `T` finite, and `K₀(A) ≃+ (Fin m → ℤ)`, the orthogonal
complement `B` is a quasiphantom subcategory (with `K₀(B) ≃+ T`). -/
theorem isQuasiphantomSubcategory_of_sod : IsQuasiphantomSubcategory HH_B B :=
  ⟨isTwoSidedAdmissible_left_of_sod B A, hochschild_eq_zero_of_additive hAdd hHH0 hHHne,
    finite_triangulatedK0_of_sod B A eC eA⟩

/-- Under the hypotheses of `isQuasiphantomSubcategory_of_sod`, `B` is a phantom subcategory if
and only if the torsion group `T` is subsingleton. -/
theorem isPhantomSubcategory_iff_subsingleton_of_sod :
    IsPhantomSubcategory HH_B B ↔ Subsingleton T := by
  have hQP := isQuasiphantomSubcategory_of_sod B A hAdd hHH0 hHHne eC eA
  rw [isPhantomSubcategory_iff_of_addEquiv
    (sodTorsionK0AddEquiv B A isAddTorsion_of_finite eC eA)]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hQP.1, hQP.2.1, h⟩⟩

/-- When `T` is nontrivial in `isQuasiphantomSubcategory_of_sod`, `B` is a genuine quasiphantom
subcategory and *not* a phantom subcategory. -/
theorem not_isPhantomSubcategory_of_sod_nontrivial [Nontrivial T] :
    ¬ IsPhantomSubcategory HH_B B :=
  fun h ↦ not_subsingleton T
    ((isPhantomSubcategory_iff_subsingleton_of_sod B A hAdd hHH0 hHHne eC eA).mp h)
end Recognition
end KuznetsovAdditivityAndRecognition

section ConcreteCategoricalWitnesses
open TauCeti (TriangulatedK0)

/-- Standard derived category instance on `FGModuleCat.{0} ℚ` for concrete witnesses. -/
noncomputable local instance instHasDerivedCategoryFGModuleCatRatQP :
    HasDerivedCategory (FGModuleCat.{0} ℚ) := HasDerivedCategory.standard (FGModuleCat.{0} ℚ)

/-- Essentially small instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatQP :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))

private lemma isSemiorthogonalDecomposition_idKernel_top {C : Type u} [Category.{v} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] :
    ObjectProperty.IsSemiorthogonalDecomposition (𝟭 C).kernel (⊤ : ObjectProperty C) where
  hom_eq_zero {_ _} _ hA f := hA.eq_of_tgt f 0
  exists_distTriang X := ⟨X, 0, 𝟙 X, 0, 0, trivial, isZero_zero C,
    (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance)⟩

private lemma isSemiorthogonalDecomposition_top_idKernel {C : Type u} [Category.{v} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] :
    ObjectProperty.IsSemiorthogonalDecomposition (⊤ : ObjectProperty C) (𝟭 C).kernel where
  hom_eq_zero {_ _} hB _ f := hB.eq_of_src f 0
  exists_distTriang X := ⟨0, X, 0, 𝟙 X, 0, isZero_zero C, trivial,
    (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero C)).2 (by dsimp; infer_instance)⟩

private lemma subsingleton_triangulatedK0_idKernel {C : Type u} [Category.{v} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [EssentiallySmall.{w} C] :
    Subsingleton (TriangulatedK0 (𝟭 C).kernel.FullSubcategory) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using TriangulatedK0.induction_on with
    | zero => rfl
    | of X =>
      have hZ : IsZero X :=
        (IsZero.iff_id_eq_zero X).mpr (ObjectProperty.hom_ext _ (X.property.eq_of_src _ 0))
      exact TriangulatedK0.of_eq_zero_of_isZero hZ
    | add _ _ ha hb => rw [ha, hb, add_zero]
    | neg _ ha => rw [ha, neg_zero]

/-- Positive nontrivial-ambient witness: in `D = D^b(FGModuleCat ℚ)`, the zero subcategory
`(𝟭 D).kernel` is a phantom (hence quasiphantom) subcategory relative to `HH = 0`. -/
theorem isPhantomSubcategory_idKernel_boundedDerived_rat :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    IsPhantomSubcategory (fun _ ↦ 0) (𝟭 D).kernel ∧
      IsQuasiphantomSubcategory (fun _ ↦ 0) (𝟭 D).kernel := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  have : ObjectProperty.IsSemiorthogonalDecomposition (𝟭 D).kernel (⊤ : ObjectProperty D) :=
    isSemiorthogonalDecomposition_idKernel_top
  have : ObjectProperty.IsSemiorthogonalDecomposition (⊤ : ObjectProperty D) (𝟭 D).kernel :=
    isSemiorthogonalDecomposition_top_idKernel
  have hAdm : (𝟭 D).kernel.IsTwoSidedAdmissible :=
    (ObjectProperty.isTwoSidedAdmissible_iff _).mpr
      ⟨ObjectProperty.isRightAdmissible_of_isSemiorthogonalDecomposition ⊤ (𝟭 D).kernel,
        ObjectProperty.isLeftAdmissible_of_isSemiorthogonalDecomposition (𝟭 D).kernel ⊤⟩
  have hP : IsPhantomSubcategory (fun _ ↦ 0) (𝟭 D).kernel :=
    ⟨hAdm, fun _ ↦ rfl, subsingleton_triangulatedK0_idKernel⟩
  exact ⟨hP, hP.isQuasiphantomSubcategory⟩

/-- Negative witness (`K₀` infinite): in `D = D^b(FGModuleCat ℚ)`, the whole category `⊤` has
`K₀(⊤) ≃+ ℤ`, hence fails `IsFiniteGrothendieckGroup`, `IsQuasiphantomSubcategory`, and
`IsPhantomSubcategory`. -/
theorem not_isQuasiphantomSubcategory_top_boundedDerived_rat :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    ¬ IsFiniteGrothendieckGroup (⊤ : ObjectProperty D) ∧
      ¬ IsQuasiphantomSubcategory (fun _ ↦ 0) (⊤ : ObjectProperty D) ∧
      ¬ IsPhantomSubcategory (fun _ ↦ 0) (⊤ : ObjectProperty D) := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  have hInf : Infinite (TriangulatedK0 (⊤ : ObjectProperty D).FullSubcategory) := by
    have hSurj : Function.Surjective (TriangulatedK0.map (⊤ : ObjectProperty D).ι) :=
      TriangulatedK0.surjective_of_forall_of_mem_range fun X ↦
        ⟨TriangulatedK0.of ⟨X, trivial⟩, by simp⟩
    have hInfD : Infinite (TriangulatedK0 D) :=
      Infinite.of_injective _ ((TauCeti.AbelianK0.finrankEquiv ℚ).symm.trans
        (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ))).injective
    exact Infinite.of_surjective _ hSurj
  have hNotFin : ¬ IsFiniteGrothendieckGroup (⊤ : ObjectProperty D) := fun hFin ↦
    @not_finite _ hInf hFin
  exact ⟨hNotFin, fun hQP ↦ hNotFin hQP.finite_triangulatedK0,
    fun hP ↦ hNotFin hP.isQuasiphantomSubcategory.finite_triangulatedK0⟩

/-- Negative witness (`HH ≠ 0`): even when `K₀ = 0`, nonzero Hochschild homology prevents a
subcategory from being quasiphantom. -/
theorem not_isQuasiphantomSubcategory_idKernel_nonzero_hh :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    ¬ IsQuasiphantomSubcategory (fun n ↦ if n = 0 then 1 else 0) (𝟭 D).kernel := by
  dsimp only; intro hQP; have h0 := hQP.hochschild_eq_zero 0; simp at h0
end ConcreteCategoricalWitnesses

end Triangulated
end CategoryTheory

namespace AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Triangulated Opposite
open TauCeti.AlgebraicGeometry (InvertibleSheaf projectiveLine)
open TauCeti.AlgebraicGeometry.Scheme.Modules
universe w u

/-- If two invertible sheaves on a scheme $X$ have the same Picard class and `A` has trivial
cohomology in degree `q`, then `B` also has trivial cohomology in degree `q`. -/
theorem subsingleton_cohomology_of_mk_eq {X : Scheme.{u}} {A B : InvertibleSheaf X}
    (hmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk A =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk B)
    (q : ℕ) (hA : Subsingleton (Cohomology A.obj q)) :
    Subsingleton (Cohomology B.obj q) := by
  obtain ⟨e⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hmk
  let eqv : Cohomology A.obj q ≃ Cohomology B.obj q :=
    (((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv).toEquiv
  exact ⟨fun x y ↦ eqv.symm.injective (hA.elim _ _)⟩

section ExceptionalLineBundles
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If `baseRingToGlobalSections k X : k →+* Γ(X, ⊤)` is bijective, then
`Module.finrank k (Cohomology (structureModule X) 0) = 1`. -/
theorem finrank_cohomology_zero_structureModule_eq_one_of_bijective
    (hbij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    Module.finrank k (Cohomology (structureModule X) 0) = 1 := by
  let _ : Algebra k Γ(X, ⊤) := ((X.baseRingToStructurePresheaf k).app (.op ⊤)).hom.toAlgebra
  have hEq : ((X.baseRingToStructurePresheaf k).app (.op ⊤)).hom =
      Scheme.Modules.baseRingToGlobalSections k X := by
    simpa using congrArg CommRingCat.Hom.hom (X.baseRingToStructurePresheaf_app_top k)
  have hAlg : Function.Bijective (Algebra.linearMap k Γ(X, ⊤)) := by
    change Function.Bijective ((X.baseRingToStructurePresheaf k).app (.op ⊤)).hom
    rwa [hEq]
  let e : Cohomology (structureModule X) 0 ≃ₗ[k] k :=
    ((Scheme.Modules.cohomologyZeroBaseLinearEquiv k X (structureModule X)).trans
      (Scheme.Modules.structureSheafSectionsBaseLinearEquiv k X)).trans
      (LinearEquiv.ofBijective (Algebra.linearMap k Γ(X, ⊤)) hAlg).symm
  exact e.finrank_eq.trans (Module.finrank_self k)

variable [HasDerivedCategory.{w} X.Modules]

/-- **Invertible-sheaf Hom-shift reduction**: tensoring with `L₁.dual` identifies
`Hom_{D(𝒪_X)}(L₁[0], L₂[0]⟦n⟧) ≃ₗ[k] Hom_{D(𝒪_X)}(𝒪_X[0], (L₁⁻¹ ⊗ L₂)[0]⟦n⟧)` for all `n : ℤ`. -/
noncomputable def invertibleSheafHomShiftReduceLinearEquiv (L₁ L₂ : InvertibleSheaf X) (n : ℤ) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj L₁.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L₂.obj)⟦n⟧) ≃ₗ[k]
    ((DerivedCategory.singleFunctor X.Modules 0).obj (structureModule X) ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj (L₁.dual.tensorProduct L₂).obj)⟦n⟧) :=
  let S0 := DerivedCategory.singleFunctor X.Modules 0
  let eL : L₁.obj ⊗ L₁.dual.obj ≅ structureModule X :=
    whiskerLeftIso L₁.obj (eqToIso (InvertibleSheaf.dual_obj L₁)) ≪≫ L₁.evaluationDualIsoSheaf
  let eR : L₂.obj ⊗ L₁.dual.obj ≅ (L₁.dual.tensorProduct L₂).obj :=
    β_ L₂.obj L₁.dual.obj ≪≫ (InvertibleSheaf.tensorProductObjIso L₁.dual L₂).symm
  (invertibleTensorHomShiftLinearEquiv k L₁.dual L₁.obj L₂.obj n).trans
    (Linear.homCongr k (S0.mapIso eL) ((shiftFunctor _ n).mapIso (S0.mapIso eR)))

/-- Negative-degree vanishing for shifted morphisms between line bundles in `D(𝒪_X)`. -/
theorem subsingleton_invertibleSheaf_hom_shift_of_neg (L₁ L₂ : InvertibleSheaf X) {n : ℤ}
    (hn : n < 0) :
    Subsingleton ((DerivedCategory.singleFunctor X.Modules 0).obj L₁.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L₂.obj)⟦n⟧) :=
  subsingleton_single_hom_shift_of_neg L₁.obj L₂.obj hn

/-- **Line-bundle Hom-shift to cohomology bridge (natural degree)**:
`Hom_{D(𝒪_X)}(L₁[0], L₂[0]⟦q⟧) ≃ₗ[k] H^q(X, L₁⁻¹ ⊗ L₂)`. -/
noncomputable def invertibleSheafHomShiftNatLinearEquiv (L₁ L₂ : InvertibleSheaf X) (q : ℕ) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj L₁.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L₂.obj)⟦(q : ℤ)⟧) ≃ₗ[k]
    Cohomology (L₁.dual.tensorProduct L₂).obj q :=
  (invertibleSheafHomShiftReduceLinearEquiv k L₁ L₂ q).trans
    (structureComplexHomShiftNatLinearEquiv k (L₁.dual.tensorProduct L₂).obj q)

/-- **Line-bundle Hom-shift to cohomology bridge (`n ≥ 0`)**:
`Hom_{D(𝒪_X)}(L₁[0], L₂[0]⟦n⟧) ≃ₗ[k] H^{n.toNat}(X, L₁⁻¹ ⊗ L₂)`. -/
noncomputable def invertibleSheafHomShiftLinearEquiv (L₁ L₂ : InvertibleSheaf X) {n : ℤ}
    (hn : 0 ≤ n) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj L₁.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L₂.obj)⟦n⟧) ≃ₗ[k]
    Cohomology (L₁.dual.tensorProduct L₂).obj n.toNat :=
  (invertibleSheafHomShiftReduceLinearEquiv k L₁ L₂ n).trans
    (structureComplexHomShiftLinearEquiv k (L₁.dual.tensorProduct L₂).obj hn)

/-- Self-Hom shift reduction for an invertible sheaf `L`:
`Hom_{D(𝒪_X)}(L[0], L[0]⟦n⟧) ≃ₗ[k] Hom_{D(𝒪_X)}(𝒪_X[0], 𝒪_X[0]⟦n⟧)` for all `n : ℤ`. -/
noncomputable def invertibleSheafSelfHomShiftReduceLinearEquiv (L : InvertibleSheaf X) (n : ℤ) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj)⟦n⟧) ≃ₗ[k]
    ((DerivedCategory.singleFunctor X.Modules 0).obj (structureModule X) ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj (structureModule X))⟦n⟧) :=
  let S0 := DerivedCategory.singleFunctor X.Modules 0
  let eL : L.obj ⊗ L.dual.obj ≅ structureModule X :=
    whiskerLeftIso L.obj (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫ L.evaluationDualIsoSheaf
  (invertibleTensorHomShiftLinearEquiv k L.dual L.obj L.obj n).trans
    (Linear.homCongr k (S0.mapIso eL) ((shiftFunctor _ n).mapIso (S0.mapIso eL)))

/-- For any invertible sheaf `L` on a `k`-scheme `X`, `End_{D(𝒪_X)}(L[0]) ≃ₗ[k] H⁰(X, 𝒪_X)`. -/
noncomputable def invertibleSheafEndLinearEquiv (L : InvertibleSheaf X) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj ⟶
      (DerivedCategory.singleFunctor X.Modules 0).obj L.obj) ≃ₗ[k]
    Cohomology (structureModule X) 0 :=
  (Linear.homCongr k (Iso.refl _)
    (((shiftFunctorZero (DerivedCategory X.Modules) ℤ).app _).symm)).trans
    ((invertibleSheafSelfHomShiftReduceLinearEquiv k L 0).trans
      (structureComplexHomShiftNatLinearEquiv k (structureModule X) 0))

/-- For any invertible sheaf `L` on a `k`-scheme `X` and `n ≥ 0`,
`Hom_{D(𝒪_X)}(L[0], L[0]⟦n⟧) ≃ₗ[k] H^{n.toNat}(X, 𝒪_X)`. -/
noncomputable def invertibleSheafSelfHomShiftLinearEquiv (L : InvertibleSheaf X) {n : ℤ}
    (hn : 0 ≤ n) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj)⟦n⟧) ≃ₗ[k]
    Cohomology (structureModule X) n.toNat :=
  (invertibleSheafSelfHomShiftReduceLinearEquiv k L n).trans
    (structureComplexHomShiftLinearEquiv k (structureModule X) hn)

include k in
/-- Shifted Hom vanishing between line bundles `L₁, L₂` is equivalent to full cohomology
vanishing of `L₁⁻¹ ⊗ L₂`. -/
theorem subsingleton_invertibleSheaf_hom_shift_iff_cohomology (L₁ L₂ : InvertibleSheaf X) :
    (∀ n : ℤ, Subsingleton ((DerivedCategory.singleFunctor X.Modules 0).obj L₁.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L₂.obj)⟦n⟧)) ↔
      ∀ q : ℕ, Subsingleton (Cohomology (L₁.dual.tensorProduct L₂).obj q) := by
  constructor
  · intro h q; have := h (q : ℤ)
    exact (invertibleSheafHomShiftNatLinearEquiv k L₁ L₂ q).symm.toEquiv.subsingleton
  · intro h n
    rcases lt_or_ge n 0 with hn | hn
    · exact subsingleton_invertibleSheaf_hom_shift_of_neg L₁ L₂ hn
    · have := h n.toNat
      exact (invertibleSheafHomShiftLinearEquiv k L₁ L₂ hn).toEquiv.subsingleton

include k in
/-- Bounded-cohomological-dimension criterion for shifted Hom vanishing between line bundles. -/
theorem subsingleton_invertibleSheaf_hom_shift_of_cohomDim (L₁ L₂ : InvertibleSheaf X) {d : ℕ}
    (hge : ∀ q : ℕ, d ≤ q → Subsingleton (Cohomology (L₁.dual.tensorProduct L₂).obj q))
    (hlt : ∀ q : ℕ, q < d → Subsingleton (Cohomology (L₁.dual.tensorProduct L₂).obj q))
    (n : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor X.Modules 0).obj L₁.obj ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj L₂.obj)⟦n⟧) :=
  (subsingleton_invertibleSheaf_hom_shift_iff_cohomology k L₁ L₂).mpr
    (fun q ↦ if hq : q < d then hlt q hq else hge q (not_lt.mp hq)) n

section ExceptionalCriteria
variable (h0 : Module.finrank k (Cohomology (structureModule X) 0) = 1)
  (hpos : ∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology (structureModule X) q))
include h0 hpos

/-- **Line-bundle exceptionality in `D(𝒪_X)`**: if `dim_k H⁰(X, 𝒪_X) = 1` and `H^q(X, 𝒪_X) = 0`
for all `q ≥ 1`, then every invertible sheaf `L` on `X` is exceptional in `D(𝒪_X)`. -/
theorem isExceptional_invertibleSheaf (L : InvertibleSheaf X) :
    IsExceptional k ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj) := by
  rw [isExceptional_iff_finrank_eq_one]
  refine ⟨(invertibleSheafEndLinearEquiv k L).finrank_eq.trans h0, fun n hn ↦ ?_⟩
  rcases lt_or_gt_of_ne hn with hneg | hposn
  · exact subsingleton_invertibleSheaf_hom_shift_of_neg L L hneg
  · have := hpos n.toNat (by omega)
    exact (invertibleSheafSelfHomShiftLinearEquiv k L (le_of_lt hposn)).toEquiv.subsingleton

/-- **Line-bundle exceptionality in `D^b(𝒪_X)`**: under `dim_k H⁰(X, 𝒪_X) = 1` and
`H^q(X, 𝒪_X) = 0` (`q ≥ 1`), every invertible sheaf `L` on `X` is exceptional in `D^b(𝒪_X)`. -/
theorem isExceptional_bounded_invertibleSheaf (L : InvertibleSheaf X) :
    IsExceptional k ((TauCeti.DerivedCategory.Bounded.singleFunctor X.Modules 0).obj L.obj) :=
  (CategoryTheory.Functor.isExceptional_obj_iff k DerivedCategory.Bounded.ι _).mp
    (isExceptional_invertibleSheaf k h0 hpos L)

/-- **Exceptional line-bundle collection characterization in `D(𝒪_X)`**: a sequence
`L : Fin m → InvertibleSheaf X` forms an exceptional collection in `D(𝒪_X)` iff
`H^q(X, (L j)⁻¹ ⊗ L i) = 0` for all `i < j`, `q : ℕ`. -/
theorem isExceptionalCollection_invertibleSheaf_iff {m : ℕ} (L : Fin m → InvertibleSheaf X) :
    IsExceptionalCollection k
      (fun r : Fin m ↦ (DerivedCategory.singleFunctor X.Modules 0).obj (L r).obj) ↔
      ∀ ⦃i j : Fin m⦄, i < j → ∀ q : ℕ, Subsingleton (Cohomology ((L j).dual.tensorProduct
        (L i)).obj q) := by
  rw [isExceptionalCollection_iff]
  exact ⟨fun h _ _ hij ↦ (subsingleton_invertibleSheaf_hom_shift_iff_cohomology k _ _).mp (h.2 hij),
    fun h ↦ ⟨fun r ↦ isExceptional_invertibleSheaf k h0 hpos (L r),
      fun _ _ hij ↦ (subsingleton_invertibleSheaf_hom_shift_iff_cohomology k _ _).mpr (h hij)⟩⟩

/-- **Exceptional line-bundle collection characterization in `D^b(𝒪_X)`**: a sequence
`L : Fin m → InvertibleSheaf X` forms an exceptional collection in `D^b(𝒪_X)` iff
`H^q(X, (L j)⁻¹ ⊗ L i) = 0` for all `i < j`, `q : ℕ`. -/
theorem isExceptionalCollection_bounded_invertibleSheaf_iff {m : ℕ}
    (L : Fin m → InvertibleSheaf X) :
    IsExceptionalCollection k
      (fun r : Fin m ↦ (TauCeti.DerivedCategory.Bounded.singleFunctor X.Modules 0).obj (L r).obj) ↔
      ∀ ⦃i j : Fin m⦄, i < j → ∀ q : ℕ, Subsingleton (Cohomology ((L j).dual.tensorProduct
        (L i)).obj q) := by
  rw [← CategoryTheory.Functor.isExceptionalCollection_comp_iff k DerivedCategory.Bounded.ι]
  exact isExceptionalCollection_invertibleSheaf_iff k h0 hpos L

/-- Sufficient cohomology-vanishing criterion for an exceptional line-bundle collection in
`D(𝒪_X)`. -/
theorem isExceptionalCollection_invertibleSheaf {m : ℕ} (L : Fin m → InvertibleSheaf X)
    (hvan : ∀ ⦃i j : Fin m⦄, i < j → ∀ q : ℕ,
      Subsingleton (Cohomology ((L j).dual.tensorProduct (L i)).obj q)) :
    IsExceptionalCollection k
      (fun r : Fin m ↦ (DerivedCategory.singleFunctor X.Modules 0).obj (L r).obj) :=
  (isExceptionalCollection_invertibleSheaf_iff k h0 hpos L).mpr hvan

/-- Sufficient cohomology-vanishing criterion for an exceptional line-bundle collection in
`D^b(𝒪_X)`. -/
theorem isExceptionalCollection_bounded_invertibleSheaf {m : ℕ} (L : Fin m → InvertibleSheaf X)
    (hvan : ∀ ⦃i j : Fin m⦄, i < j → ∀ q : ℕ,
      Subsingleton (Cohomology ((L j).dual.tensorProduct (L i)).obj q)) :
    IsExceptionalCollection k
      (fun r : Fin m ↦ (TauCeti.DerivedCategory.Bounded.singleFunctor X.Modules 0).obj (L r).obj) :=
  (isExceptionalCollection_bounded_invertibleSheaf_iff k h0 hpos L).mpr hvan

/-- Bounded-cohomological-dimension specialization in `D^b(𝒪_X)` (e.g. `d = 3` for a surface):
if `H^q(X, (L j)⁻¹ ⊗ L i) = 0` for all `q ≥ d`, checking `q < d` suffices for
`IsExceptionalCollection`. -/
theorem isExceptionalCollection_bounded_invertibleSheaf_of_cohomDim {m d : ℕ}
    (L : Fin m → InvertibleSheaf X)
    (hge : ∀ ⦃i j : Fin m⦄, i < j → ∀ q : ℕ, d ≤ q →
      Subsingleton (Cohomology ((L j).dual.tensorProduct (L i)).obj q))
    (hlt : ∀ ⦃i j : Fin m⦄, i < j → ∀ q : ℕ, q < d →
      Subsingleton (Cohomology ((L j).dual.tensorProduct (L i)).obj q)) :
    IsExceptionalCollection k
      (fun r : Fin m ↦ (TauCeti.DerivedCategory.Bounded.singleFunctor X.Modules 0).obj (L r).obj) :=
  isExceptionalCollection_bounded_invertibleSheaf k h0 hpos L fun _ _ hij q ↦
    if hq : q < d then hlt hij q hq else hge hij q (not_lt.mp hq)
end ExceptionalCriteria

/-- Corollary of `isExceptional_invertibleSheaf` from `Bijective (baseRingToGlobalSections k X)`. -/
theorem isExceptional_invertibleSheaf_of_bijective
    (hbij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    (hpos : ∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology (structureModule X) q))
    (L : InvertibleSheaf X) :
    IsExceptional k ((DerivedCategory.singleFunctor X.Modules 0).obj L.obj) :=
  isExceptional_invertibleSheaf k
    (finrank_cohomology_zero_structureModule_eq_one_of_bijective k hbij) hpos L

/-- Corollary of `isExceptional_bounded_invertibleSheaf` from
`Bijective (baseRingToGlobalSections k X)`. -/
theorem isExceptional_bounded_invertibleSheaf_of_bijective
    (hbij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    (hpos : ∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology (structureModule X) q))
    (L : InvertibleSheaf X) :
    IsExceptional k ((TauCeti.DerivedCategory.Bounded.singleFunctor X.Modules 0).obj L.obj) :=
  isExceptional_bounded_invertibleSheaf k
    (finrank_cohomology_zero_structureModule_eq_one_of_bijective k hbij) hpos L

/-- Every invertible sheaf on a $k$-scheme with $\dim_k H^0(X, \mathcal{O}_X) = 1$,
$\dim_k H^1(X, \mathcal{O}_X) = \dim_k H^2(X, \mathcal{O}_X) = 0$, and $H^r(X, \mathcal{O}_X) = 0$
for all $r \ge 3$ is exceptional in `DerivedCategory.Bounded X.Modules`. -/
theorem isExceptional_bounded_invertibleSheaf_of_pg_q_zero
    [Module.Finite k (Cohomology (structureModule X) 1)]
    [Module.Finite k (Cohomology (structureModule X) 2)]
    (hh0 : Module.finrank k (Cohomology (structureModule X) 0) = 1)
    (hq : Module.finrank k (Cohomology (structureModule X) 1) = 0)
    (hpg : Module.finrank k (Cohomology (structureModule X) 2) = 0)
    (hge3 : ∀ r : ℕ, 3 ≤ r → Subsingleton (Cohomology (structureModule X) r))
    (F : InvertibleSheaf X) :
    IsExceptional k ((TauCeti.DerivedCategory.Bounded.singleFunctor X.Modules 0).obj F.obj) := by
  refine isExceptional_bounded_invertibleSheaf k hh0 ?_ F
  intro r hr
  match r with
  | 0 => omega
  | 1 => exact Module.finrank_zero_iff.mp hq
  | 2 => exact Module.finrank_zero_iff.mp hpg
  | r + 3 => exact hge3 (r + 3) (by omega)

end ExceptionalLineBundles

section ProjectiveLineWitness
variable (k : Type u) [Field k]

private theorem subsingleton_cohomology_structureModule_projectiveLine_of_pos (q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (Cohomology (structureModule (projectiveLine k)) q) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hgt
  · have : Subsingleton (Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 1) :=
      projectiveLine.subsingleton_cohomology_one_trivial k
    exact (Scheme.Modules.trivialCohomologyBaseLinearEquiv k (projectiveLine k)
      1).symm.toEquiv.subsingleton
  · have : Subsingleton (Cohomology (projectiveLineTwistingSheaf k 0) q) :=
      (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le _ q
        (by rw [Fintype.card_fin]; omega)
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (Proj.unitIsoTwistingSheafZero _) q).toEquiv.subsingleton

/-- Concrete geometric witness: *every* invertible sheaf `L` on `ℙ¹_k` is exceptional in
`D(ℙ¹_k)` via the general criterion `isExceptional_invertibleSheaf_of_bijective`. -/
theorem isExceptional_invertibleSheaf_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (L : InvertibleSheaf (projectiveLine k)) :
    IsExceptional k ((DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj L.obj) :=
  isExceptional_invertibleSheaf_of_bijective k
    (projectiveLine.bijective_baseRingToGlobalSections k)
    (subsingleton_cohomology_structureModule_projectiveLine_of_pos k) L

/-- Concrete geometric witness: *every* invertible sheaf `L` on `ℙ¹_k` is exceptional in
`D^b(ℙ¹_k)`. -/
theorem isExceptional_bounded_invertibleSheaf_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (L : InvertibleSheaf (projectiveLine k)) :
    IsExceptional k
      ((TauCeti.DerivedCategory.Bounded.singleFunctor (projectiveLine k).Modules 0).obj L.obj) :=
  isExceptional_bounded_invertibleSheaf_of_bijective k
    (projectiveLine.bijective_baseRingToGlobalSections k)
    (subsingleton_cohomology_structureModule_projectiveLine_of_pos k) L
end ProjectiveLineWitness

end AlgebraicGeometry
