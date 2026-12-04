module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Ring.CentroidHom
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.Subalgebra.Center

import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-!
# Central Algebras: Scalar Towers, Centroid Algebras, Products, Colimits, and Triangular Matrices

This module develops the foundational structural permanence and obstruction theory of unital
associative central `R`-algebras (`Algebra.IsCentral R A`), extending `Mathlib.Algebra.Central`
and `TauCeti.Algebra.Subalgebra.Center` across five core themes:

1. **Scalar towers and intermediate base rigidity without field assumptions**: along any compatible
   scalar tower `R → S → A` over commutative semirings `R` and `S`, restricting scalars of
   `Subalgebra.center S A` recovers `Subalgebra.center R A`
   (`PaperLib.Subalgebra.restrictScalars_center`, `PaperLib.Subalgebra.coe_center_eq`). Centrality
   ascends unconditionally (`PaperLib.Algebra.IsCentral.of_isScalarTower_top`) and descends along
   central or surjective base extensions (`PaperLib.Algebra.IsCentral.of_isScalarTower_bot`,
   `PaperLib.Algebra.IsCentral.of_isScalarTower_of_surjective`,
   `PaperLib.Algebra.isCentral_iff_of_surjective_algebraMap`). Moreover, if `A` is central over `R`
   and `S` acts faithfully on `A`, then `algebraMap R S` is surjective
   (`PaperLib.Algebra.IsCentral.surjective_algebraMap_of_isScalarTower`); if in addition `R` acts
   faithfully on `S` (or on `A`), `algebraMap R S` is bijective and upgrades to a canonical
   `R`-algebra isomorphism `PaperLib.Algebra.IsCentral.baseAlgEquivOfIsScalarTower : R ≃ₐ[R] S`,
   generalizing `Algebra.IsCentral.baseField_essentially_unique` from fields to arbitrary
   commutative semirings.
2. **Commutative `R`-algebra structure on the centroid and the centroid criterion**: for any unital
   associative semiring `A`, `CentroidHom A` is commutative (`PaperLib.CentroidHom.mul_comm`,
   `PaperLib.CentroidHom.instCommSemiring`, `PaperLib.CentroidHom.instCommRing`) and, when `A` is
   an `R`-algebra, carries a canonical `R`-algebra structure (`PaperLib.CentroidHom.instAlgebra`)
   extending Mathlib's `Module R (CentroidHom A)` without `SMul` diamonds. Left multiplication gives
   an explicit `R`-algebra isomorphism
   `PaperLib.CentroidHom.centerAlgEquiv : Subalgebra.center R A ≃ₐ[R] CentroidHom A` with inverse
   `T ↦ T 1`, identifying `Algebra.IsCentral R A` with surjectivity (and, under
   `[FaithfulSMul R A]`, bijectivity) of `algebraMap R (CentroidHom A)` and yielding
   `PaperLib.CentroidHom.algEquivOfIsCentral : R ≃ₐ[R] CentroidHom A`.
3. **Direct-product idempotent splitting criterion and faithful obstruction**: centrality of
   `A × B` descends to both factors over any commutative semiring
   (`PaperLib.Algebra.IsCentral.prod_left`, `PaperLib.Algebra.IsCentral.prod_right`). Over a
   commutative ring `R`, `A × B` is central over `R` if and only if `A` and `B` are central over
   `R` and `R` contains an element `e` mapping to `1` in `A` and `0` in `B`
   (`PaperLib.Algebra.isCentral_prod_iff`). When `R` acts faithfully on both `A` and `B`, `A × B`
   is central over `R` if and only if `Subsingleton R`
   (`PaperLib.Algebra.isCentral_prod_iff_subsingleton`, `PaperLib.Algebra.not_isCentral_prod`).
4. **Directed subalgebra unions and injective filtered colimits**: centrality is preserved under
   nonempty directed suprema of `R`-subalgebras exhausting `A`
   (`PaperLib.Algebra.IsCentral.of_directed_iSup_eq_top`) and under filtered colimits
   `DirectLimit B f` of directed systems of central `R`-algebras with injective transition
   homomorphisms (`PaperLib.Algebra.IsCentral.directLimit_of_injective`).
5. **`2 × 2` upper-triangular central algebras and failure of quotient permanence**: the
   `R`-subalgebra `PaperLib.Matrix.upperTriangularTwoSubalgebra R` of `2 × 2` upper-triangular
   matrices is central over `R` (`PaperLib.Matrix.mem_center_upperTriangularTwoSubalgebra_iff`,
   `PaperLib.Matrix.instIsCentralUpperTriangularTwoSubalgebra`), contains the nonzero square-zero
   matrix unit `PaperLib.Matrix.upperTriangularTwoUnit01 R` when `Nontrivial R`, and surjects via
   the diagonal projection `PaperLib.Matrix.upperTriangularTwoDiagAlgHom R` onto `R × R`, which
   fails centrality over `R` whenever `Nontrivial R` (`PaperLib.Matrix.not_isCentral_prod_self`),
   whereas `R × S` is central over the split base ring `R × S` via `(1, 0)`
   (`PaperLib.Algebra.isCentral_prod_self_over_prod`).

## Main declarations

* `PaperLib.Subalgebra.restrictScalars_center`, `PaperLib.Subalgebra.coe_center_eq`,
  `PaperLib.Subalgebra.mem_center_iff_of_isScalarTower`: base-ring independence of
  `Subalgebra.center` along scalar towers.
* `PaperLib.Algebra.IsCentral.of_isScalarTower_top`,
  `PaperLib.Algebra.IsCentral.of_isScalarTower_bot`,
  `PaperLib.Algebra.IsCentral.of_isScalarTower_of_surjective`,
  `PaperLib.Algebra.isCentral_iff_of_surjective_algebraMap`: ascent and descent of
  `Algebra.IsCentral` along scalar towers.
* `PaperLib.Algebra.IsCentral.surjective_algebraMap_of_isScalarTower`,
  `PaperLib.Algebra.IsCentral.bijective_algebraMap_of_isScalarTower`,
  `PaperLib.Algebra.IsCentral.bijective_algebraMap_of_isScalarTower_of_faithfulSMul`,
  `PaperLib.Algebra.IsCentral.baseAlgEquivOfIsScalarTower`: intermediate base rigidity and canonical
  `R`-algebra isomorphism `R ≃ₐ[R] S`.
* `PaperLib.CentroidHom.mul_comm`, `PaperLib.CentroidHom.instCommSemiring`,
  `PaperLib.CentroidHom.instCommRing`, `PaperLib.CentroidHom.instAlgebra`,
  `PaperLib.CentroidHom.centerAlgEquiv`,
  `PaperLib.Algebra.isCentral_iff_surjective_algebraMap_centroidHom`,
  `PaperLib.Algebra.isCentral_iff_bijective_algebraMap_centroidHom`,
  `PaperLib.CentroidHom.algEquivOfIsCentral`: commutative `R`-algebra structure on `CentroidHom A`,
  explicit equivalence with `Subalgebra.center R A`, and centroid criteria for `Algebra.IsCentral`.
* `PaperLib.Algebra.IsCentral.prod_left`, `PaperLib.Algebra.IsCentral.prod_right`,
  `PaperLib.Algebra.isCentral_prod_iff`, `PaperLib.Algebra.isCentral_prod_iff_subsingleton`,
  `PaperLib.Algebra.not_isCentral_prod`: direct-product idempotent splitting criterion and faithful
  obstruction.
* `PaperLib.Algebra.IsCentral.of_directed_iSup_eq_top`,
  `PaperLib.Algebra.IsCentral.directLimit_of_injective`: permanence under directed subalgebra unions
  and injective filtered colimits.
* `PaperLib.Matrix.upperTriangularTwoSubalgebra`,
  `PaperLib.Matrix.mem_center_upperTriangularTwoSubalgebra_iff`,
  `PaperLib.Matrix.instIsCentralUpperTriangularTwoSubalgebra`,
  `PaperLib.Matrix.upperTriangularTwoDiagAlgHom`,
  `PaperLib.Matrix.upperTriangularTwoDiagAlgHom_surjective`,
  `PaperLib.Matrix.upperTriangularTwoUnit01`, `PaperLib.Matrix.not_isCentral_prod_self`,
  `PaperLib.Algebra.isCentral_prod_self_over_prod`: `2 × 2` upper-triangular central algebra,
  diagonal projection, failure of quotient permanence, and positive split-product centrality.
-/

public section

namespace PaperLib

/-! ### 1. Scalar towers and intermediate base rigidity -/

namespace Subalgebra

section CenterCarrier

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The underlying subset of `Subalgebra.center R A` is the multiplicative center `Set.center A`,
independent of the base semiring `R`. -/
@[simp, grind =]
theorem coe_center_eq : (Subalgebra.center R A : Set A) = Set.center A := rfl

end CenterCarrier

section CenterScalarTower

variable (R S A : Type*) [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

/-- Restricting scalars of `Subalgebra.center S A` along a compatible scalar tower `R → S → A`
recovers `Subalgebra.center R A`. -/
@[simp]
theorem restrictScalars_center :
    (Subalgebra.center S A).restrictScalars R = Subalgebra.center R A :=
  SetLike.coe_injective rfl

end CenterScalarTower

section MemCenterTower

variable (R S : Type*) {A : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra S A] [Algebra R A]

/-- Membership in `Subalgebra.center` is independent of the scalar semiring. -/
theorem mem_center_iff_of_isScalarTower {x : A} :
    x ∈ Subalgebra.center S A ↔ x ∈ Subalgebra.center R A := Iff.rfl

end MemCenterTower

end Subalgebra

namespace Algebra

open _root_.Algebra

section ScalarTower

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

variable (R) in
/-- Upward permanence of centrality along a scalar tower `R → S → A`: if `A` is central over `R`,
then `A` is central over the intermediate commutative semiring `S`. -/
theorem IsCentral.of_isScalarTower_top [IsCentral R A] : IsCentral S A where
  out x hx := by
    obtain ⟨r, rfl⟩ := (IsCentral.mem_center_iff R).mp hx
    rw [IsScalarTower.algebraMap_apply R S A]
    exact Algebra.mem_bot.mpr ⟨algebraMap R S r, rfl⟩

/-- Downward transfer of centrality along a scalar tower `R → S → A` with surjective base map
`algebraMap R S`: if `A` is central over `S`, then `A` is central over `R`. -/
theorem IsCentral.of_isScalarTower_of_surjective [IsCentral S A]
    (h : Function.Surjective (algebraMap R S)) : IsCentral R A where
  out x hx := by
    obtain ⟨s, rfl⟩ := (IsCentral.mem_center_iff S).mp hx
    obtain ⟨r, rfl⟩ := h s
    rw [← IsScalarTower.algebraMap_apply R S A]
    exact Algebra.mem_bot.mpr ⟨r, rfl⟩

variable (S) in
/-- Transitivity (downward permanence) of centrality along a scalar tower `R → S → A`: if `A` is
central over `S` and `S` is central over `R`, then `A` is central over `R`. -/
theorem IsCentral.of_isScalarTower_bot [IsCentral S A] [IsCentral R S] : IsCentral R A :=
  IsCentral.of_isScalarTower_of_surjective
    ((TauCeti.isCentral_iff_surjective_algebraMap R S).mp inferInstance)

/-- Along a scalar tower `R → S → A` whose base map `algebraMap R S` is surjective, `A` is central
over `S` if and only if `A` is central over `R`. -/
theorem isCentral_iff_of_surjective_algebraMap
    (h : Function.Surjective (algebraMap R S)) :
    IsCentral S A ↔ IsCentral R A :=
  ⟨fun _ ↦ IsCentral.of_isScalarTower_of_surjective h,
   fun _ ↦ IsCentral.of_isScalarTower_top R⟩

variable (R S A) in
/-- Intermediate base surjectivity along a scalar tower `R → S → A`: if `A` is central over `R` and
`S` acts faithfully on `A`, then `algebraMap R S` is surjective. -/
theorem IsCentral.surjective_algebraMap_of_isScalarTower
    [IsCentral R A] [FaithfulSMul S A] :
    Function.Surjective (algebraMap R S) := by
  intro s
  have hs : algebraMap S A s ∈ Subalgebra.center R A :=
    Subalgebra.algebraMap_mem (Subalgebra.center S A) s
  obtain ⟨r, hr⟩ := (IsCentral.mem_center_iff R).mp hs
  refine ⟨r, FaithfulSMul.algebraMap_injective S A ?_⟩
  rw [← IsScalarTower.algebraMap_apply R S A, hr]

variable (R S A) in
/-- Intermediate base rigidity along a scalar tower `R → S → A` without field hypotheses: if `A` is
central over `R`, `S` acts faithfully on `A`, and `R` acts faithfully on `S`, then `algebraMap R S`
is bijective. -/
theorem IsCentral.bijective_algebraMap_of_isScalarTower
    [IsCentral R A] [FaithfulSMul S A] [FaithfulSMul R S] :
    Function.Bijective (algebraMap R S) :=
  ⟨FaithfulSMul.algebraMap_injective R S,
   IsCentral.surjective_algebraMap_of_isScalarTower R S A⟩

variable (R S A) in
/-- Intermediate base rigidity along a scalar tower `R → S → A` when both `R` and `S` act
faithfully on `A` and `A` is central over `R`: `algebraMap R S` is bijective. -/
theorem IsCentral.bijective_algebraMap_of_isScalarTower_of_faithfulSMul
    [IsCentral R A] [FaithfulSMul R A] [FaithfulSMul S A] :
    Function.Bijective (algebraMap R S) := by
  have : FaithfulSMul R S := FaithfulSMul.tower_bot R S A
  exact IsCentral.bijective_algebraMap_of_isScalarTower R S A

variable (R S A) in
/-- Canonical `R`-algebra isomorphism `R ≃ₐ[R] S` for any faithful intermediate scalar semiring `S`
in a tower `R → S → A` with `A` central over `R` and `R` faithful on `S`. -/
noncomputable def IsCentral.baseAlgEquivOfIsScalarTower
    [IsCentral R A] [FaithfulSMul S A] [FaithfulSMul R S] :
    R ≃ₐ[R] S :=
  AlgEquiv.ofBijective (Algebra.ofId R S)
    (IsCentral.bijective_algebraMap_of_isScalarTower R S A)

variable (R S A) in
/-- Defining equation of `Algebra.IsCentral.baseAlgEquivOfIsScalarTower`. -/
theorem IsCentral.baseAlgEquivOfIsScalarTower_def
    [IsCentral R A] [FaithfulSMul S A] [FaithfulSMul R S] :
    IsCentral.baseAlgEquivOfIsScalarTower R S A =
      AlgEquiv.ofBijective (Algebra.ofId R S)
        (IsCentral.bijective_algebraMap_of_isScalarTower R S A) := by rfl

variable (R S A) in
/-- `baseAlgEquivOfIsScalarTower R S A` evaluates as `algebraMap R S`. -/
@[simp, grind =]
theorem IsCentral.baseAlgEquivOfIsScalarTower_apply
    [IsCentral R A] [FaithfulSMul S A] [FaithfulSMul R S] (r : R) :
    IsCentral.baseAlgEquivOfIsScalarTower R S A r = algebraMap R S r := by rfl

variable (R S A) in
/-- `algebraMap R S` is right-inverse to `(baseAlgEquivOfIsScalarTower R S A).symm`. -/
@[simp, grind =]
theorem IsCentral.algebraMap_baseAlgEquivOfIsScalarTower_symm
    [IsCentral R A] [FaithfulSMul S A] [FaithfulSMul R S] (s : S) :
    algebraMap R S ((IsCentral.baseAlgEquivOfIsScalarTower R S A).symm s) = s :=
  (IsCentral.baseAlgEquivOfIsScalarTower R S A).apply_symm_apply s

end ScalarTower

end Algebra

/-! ### 2. Commutative `R`-algebra structure on `CentroidHom` and equivalence with `center` -/

namespace CentroidHom

open _root_.CentroidHom

section CommSemiring

variable {A : Type*} [Semiring A]

/-- Two centroid homomorphisms of a unital associative semiring commute under composition:
`(f * g) x = f (g (1 * x)) = f (g 1 * x) = g 1 * f x = g (1 * f x) = (g * f) x`. -/
theorem mul_comm (f g : CentroidHom A) : f * g = g * f := by
  ext x
  calc
    (f * g) x = f (g (1 * x)) := by rw [CentroidHom.mul_apply, one_mul]
    _ = f (g 1 * x) := by rw [map_mul_right]
    _ = g 1 * f x := map_mul_left f (g 1) x
    _ = g (1 * f x) := (map_mul_right g 1 (f x)).symm
    _ = (g * f) x := by rw [one_mul, CentroidHom.mul_apply]

/-- The centroid `CentroidHom A` of a unital associative semiring `A` is a commutative semiring,
extending `CentroidHom`'s existing `Semiring` instance. -/
scoped instance instCommSemiring : CommSemiring (CentroidHom A) :=
  { (inferInstance : Semiring (CentroidHom A)) with
    mul_comm := CentroidHom.mul_comm }

end CommSemiring

section CommRing

variable {A : Type*} [Ring A]

/-- The centroid `CentroidHom A` of a unital associative ring `A` is a commutative ring, extending
`CentroidHom.instRing`. -/
scoped instance instCommRing : CommRing (CentroidHom A) :=
  { (inferInstance : Ring (CentroidHom A)) with
    mul_comm := CentroidHom.mul_comm }

end CommRing

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Canonical commutative `R`-algebra structure on `CentroidHom A` for a unital associative
`R`-algebra `A`, built via `Algebra.ofModule` so its underlying `SMul R (CentroidHom A)` and
`Module R (CentroidHom A)` instances are definitionally Mathlib's pointwise instances. -/
scoped instance instAlgebra : Algebra R (CentroidHom A) :=
  Algebra.ofModule
    (fun r f g ↦ ext fun x ↦ by simp)
    (fun r f g ↦ ext fun x ↦ by
      change f (r • g x) = r • f (g x)
      rw [Algebra.smul_def, map_mul_left, ← Algebra.smul_def])

/-- Evaluating `algebraMap R (CentroidHom A) r` at `x : A` acts by `r • x`. -/
@[simp, grind =]
theorem algebraMap_apply (r : R) (x : A) :
    algebraMap R (CentroidHom A) r x = r • x := rfl

variable (R A) in
/-- Left multiplication `z ↦ (x ↦ z * x)` defines an explicit `R`-algebra isomorphism between the
center `Subalgebra.center R A` and the centroid `CentroidHom A`, with inverse `T ↦ T 1`. -/
def centerAlgEquiv : Subalgebra.center R A ≃ₐ[R] CentroidHom A where
  toFun z :=
    { toFun := fun x ↦ (z : A) * x
      map_zero' := mul_zero (z : A)
      map_add' := mul_add (z : A)
      map_mul_left' := fun a b ↦ by
        rw [← mul_assoc, ← Subalgebra.mem_center_iff.mp z.2 a, mul_assoc]
      map_mul_right' := fun a b ↦ (mul_assoc (z : A) a b).symm }
  invFun T :=
    ⟨T 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
      rw [← map_mul_left T x 1, mul_one, ← map_mul_right T 1 x, one_mul]⟩
  left_inv z := Subtype.ext (mul_one (z : A))
  right_inv T := ext fun x ↦ by
    change T 1 * x = T x
    rw [← map_mul_right T 1 x, one_mul]
  map_mul' z₁ z₂ := ext fun x ↦ mul_assoc (z₁ : A) (z₂ : A) x
  map_add' z₁ z₂ := ext fun x ↦ add_mul (z₁ : A) (z₂ : A) x
  commutes' r := ext fun x ↦ (Algebra.smul_def r x).symm

/-- `CentroidHom.centerAlgEquiv R A z` acts on `x : A` by left multiplication `(z : A) * x`. -/
@[simp, grind =]
theorem centerAlgEquiv_apply_apply (z : Subalgebra.center R A) (x : A) :
    centerAlgEquiv R A z x = (z : A) * x := by rfl

/-- The inverse `(CentroidHom.centerAlgEquiv R A).symm` evaluates `T : CentroidHom A` at `1`. -/
@[simp, grind =]
theorem coe_centerAlgEquiv_symm_apply (T : CentroidHom A) :
    (↑((centerAlgEquiv R A).symm T) : A) = T 1 := by rfl

/-- `CentroidHom.centerAlgEquiv R A` intertwines the canonical `R`-algebra structure maps. -/
theorem centerAlgEquiv_algebraMap (r : R) :
    centerAlgEquiv R A (algebraMap R (Subalgebra.center R A) r) =
      algebraMap R (CentroidHom A) r :=
  (centerAlgEquiv R A).commutes r

/-- `(CentroidHom.centerAlgEquiv R A).symm` intertwines the canonical `R`-algebra structure maps. -/
theorem centerAlgEquiv_symm_algebraMap (r : R) :
    (centerAlgEquiv R A).symm (algebraMap R (CentroidHom A) r) =
      algebraMap R (Subalgebra.center R A) r :=
  (centerAlgEquiv R A).symm.commutes r

end Algebra

end CentroidHom

namespace Algebra

open _root_.Algebra
open scoped PaperLib.CentroidHom

section CentroidCriterion

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Centroid criterion for centrality: a unital associative `R`-algebra `A` is central over `R` if
and only if the canonical structure map `algebraMap R (CentroidHom A)` is surjective. -/
theorem isCentral_iff_surjective_algebraMap_centroidHom :
    IsCentral R A ↔ Function.Surjective (algebraMap R (CentroidHom A)) := by
  refine ⟨fun _ T ↦ ?_, fun hsurj ↦ ⟨fun x hx ↦ ?_⟩⟩
  · obtain ⟨r, hr⟩ := (IsCentral.mem_center_iff R).mp ((CentroidHom.centerAlgEquiv R A).symm T).2
    refine ⟨r, ?_⟩
    rw [← CentroidHom.centerAlgEquiv_algebraMap (R := R) (A := A) r]
    have hval : algebraMap R (Subalgebra.center R A) r =
        (CentroidHom.centerAlgEquiv R A).symm T := Subtype.ext hr.symm
    rw [hval, AlgEquiv.apply_symm_apply]
  · obtain ⟨r, hr⟩ := hsurj (CentroidHom.centerAlgEquiv R A ⟨x, hx⟩)
    refine Algebra.mem_bot.mpr ⟨r, ?_⟩
    have h1 : algebraMap R (CentroidHom A) r 1 =
        CentroidHom.centerAlgEquiv R A ⟨x, hx⟩ 1 := congr($hr 1)
    rw [CentroidHom.algebraMap_apply, ← Algebra.algebraMap_eq_smul_one,
      CentroidHom.centerAlgEquiv_apply_apply, mul_one] at h1
    exact h1

/-- Under `[FaithfulSMul R A]`, the canonical map `algebraMap R (CentroidHom A)` is injective. -/
theorem algebraMap_centroidHom_injective [FaithfulSMul R A] :
    Function.Injective (algebraMap R (CentroidHom A)) := by
  intro r₁ r₂ h
  exact eq_of_smul_eq_smul (α := A) fun x ↦ by
    simpa only [CentroidHom.algebraMap_apply] using congr($h x)

/-- Under `[FaithfulSMul R A]`, `A` is central over `R` if and only if
`algebraMap R (CentroidHom A)` is bijective. -/
theorem isCentral_iff_bijective_algebraMap_centroidHom [FaithfulSMul R A] :
    IsCentral R A ↔ Function.Bijective (algebraMap R (CentroidHom A)) := by
  rw [isCentral_iff_surjective_algebraMap_centroidHom]
  exact ⟨fun h ↦ ⟨algebraMap_centroidHom_injective R A, h⟩, Function.Bijective.surjective⟩

end CentroidCriterion

end Algebra

namespace CentroidHom

section IsCentralEquiv

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [FaithfulSMul R A] [Algebra.IsCentral R A]

/-- Canonical `R`-algebra isomorphism `R ≃ₐ[R] CentroidHom A` for a central `R`-algebra `A` with
faithful `R`-scalars. -/
noncomputable def algEquivOfIsCentral : R ≃ₐ[R] CentroidHom A :=
  (TauCeti.centerAlgEquivOfIsCentral R A).symm.trans (centerAlgEquiv R A)

/-- Defining decomposition of `CentroidHom.algEquivOfIsCentral` through
`TauCeti.centerAlgEquivOfIsCentral` and `CentroidHom.centerAlgEquiv`. -/
theorem algEquivOfIsCentral_def :
    algEquivOfIsCentral R A =
      (TauCeti.centerAlgEquivOfIsCentral R A).symm.trans (centerAlgEquiv R A) := by rfl

/-- `CentroidHom.algEquivOfIsCentral R A` sends `r : R` to `algebraMap R (CentroidHom A) r`. -/
@[simp, grind =]
theorem algEquivOfIsCentral_apply (r : R) :
    algEquivOfIsCentral R A r = algebraMap R (CentroidHom A) r :=
  (algEquivOfIsCentral R A).commutes r

/-- Evaluating `CentroidHom.algEquivOfIsCentral R A r` at `x : A` gives `r • x`. -/
theorem algEquivOfIsCentral_apply_apply (r : R) (x : A) :
    algEquivOfIsCentral R A r x = r • x := by
  rw [algEquivOfIsCentral_apply, algebraMap_apply]

/-- `algebraMap R (CentroidHom A)` is right-inverse to `(algEquivOfIsCentral R A).symm`. -/
@[simp, grind =]
theorem algebraMap_algEquivOfIsCentral_symm (T : CentroidHom A) :
    algebraMap R (CentroidHom A) ((algEquivOfIsCentral R A).symm T) = T := by
  rw [← algEquivOfIsCentral_apply, AlgEquiv.apply_symm_apply]

/-- Under `algebraMap R A`, `(algEquivOfIsCentral R A).symm T` maps to `T 1`. -/
@[simp, grind =]
theorem algEquivOfIsCentral_symm_apply_one (T : CentroidHom A) :
    algebraMap R A ((algEquivOfIsCentral R A).symm T) = T 1 := by
  have h : algebraMap R (CentroidHom A) ((algEquivOfIsCentral R A).symm T) 1 = T 1 :=
    congr($(algebraMap_algEquivOfIsCentral_symm R A T) 1)
  rw [algebraMap_apply, ← Algebra.algebraMap_eq_smul_one] at h
  exact h

end IsCentralEquiv

end CentroidHom

/-! ### 3. Direct-product idempotent splitting criterion and faithful obstruction -/

namespace Algebra

open _root_.Algebra

section ProdSemiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

variable (B) in
/-- Left factor descent of centrality: if `A × B` is central over `R`, then `A` is central over
`R`. -/
theorem IsCentral.prod_left [IsCentral R (A × B)] : IsCentral R A where
  out a ha := by
    have hmem : (a, (0 : B)) ∈ Subalgebra.center R (A × B) := by
      rw [Subalgebra.center_prod, Subalgebra.mem_prod]
      exact ⟨ha, Subalgebra.zero_mem _⟩
    obtain ⟨r, hr⟩ := (IsCentral.mem_center_iff R).mp hmem
    exact Algebra.mem_bot.mpr ⟨r, (congrArg Prod.fst hr).symm⟩

variable (A) in
/-- Right factor descent of centrality: if `A × B` is central over `R`, then `B` is central over
`R`. -/
theorem IsCentral.prod_right [IsCentral R (A × B)] : IsCentral R B where
  out b hb := by
    have hmem : ((0 : A), b) ∈ Subalgebra.center R (A × B) := by
      rw [Subalgebra.center_prod, Subalgebra.mem_prod]
      exact ⟨Subalgebra.zero_mem _, hb⟩
    obtain ⟨r, hr⟩ := (IsCentral.mem_center_iff R).mp hmem
    exact Algebra.mem_bot.mpr ⟨r, (congrArg Prod.snd hr).symm⟩

/-- If `A × B` is central over `R`, then `R` contains a scalar `e` mapping to `1` in `A` and `0` in
`B`. -/
theorem IsCentral.exists_idempotent_of_prod [IsCentral R (A × B)] :
    ∃ e : R, algebraMap R A e = 1 ∧ algebraMap R B e = 0 := by
  have hmem : ((1 : A), (0 : B)) ∈ Subalgebra.center R (A × B) := by
    rw [Subalgebra.center_prod, Subalgebra.mem_prod]
    exact ⟨Subalgebra.one_mem _, Subalgebra.zero_mem _⟩
  obtain ⟨e, he⟩ := (IsCentral.mem_center_iff R).mp hmem
  exact ⟨e, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

variable (R A B) in
/-- Faithful-scalar obstruction for binary products over a commutative semiring `R`: when `R` acts
faithfully on both `A` and `B`, `A × B` is central over `R` if and only if `Subsingleton R`
(`0 = 1` in `R`). -/
theorem isCentral_prod_iff_subsingleton [FaithfulSMul R A] [FaithfulSMul R B] :
    IsCentral R (A × B) ↔ Subsingleton R := by
  refine ⟨fun _ ↦ subsingleton_of_zero_eq_one ?_, fun _ ↦ ?_⟩
  · obtain ⟨e, he1, he0⟩ := IsCentral.exists_idempotent_of_prod (R := R) (A := A) (B := B)
    have h1 : e = 1 := (FaithfulSMul.algebraMap_eq_one_iff R A).mp he1
    have h0 : e = 0 := (FaithfulSMul.algebraMap_eq_zero_iff R B).mp he0
    exact h0.symm.trans h1
  · have : Subsingleton A := Module.subsingleton R A
    have : Subsingleton B := Module.subsingleton R B
    exact ⟨fun _ _ ↦ Algebra.mem_bot.mpr ⟨0, Subsingleton.elim _ _⟩⟩

variable (R A B) in
/-- Over a nontrivial commutative semiring `R`, a product `A × B` of two `R`-algebras with faithful
`R`-scalars is never central over `R`. -/
theorem not_isCentral_prod [FaithfulSMul R A] [FaithfulSMul R B] [Nontrivial R] :
    ¬ IsCentral R (A × B) := by
  rw [isCentral_prod_iff_subsingleton]
  exact not_subsingleton R

end ProdSemiring

section ProdRing

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- Idempotent splitting criterion for binary product centrality over a commutative ring `R`:
`A × B` is central over `R` if and only if `A` is central over `R`, `B` is central over `R`, and
there exists `e : R` such that `algebraMap R A e = 1` and `algebraMap R B e = 0`. -/
theorem isCentral_prod_iff :
    IsCentral R (A × B) ↔
      IsCentral R A ∧ IsCentral R B ∧ ∃ e : R, algebraMap R A e = 1 ∧ algebraMap R B e = 0 := by
  refine ⟨fun _ ↦ ⟨IsCentral.prod_left B, IsCentral.prod_right A,
    IsCentral.exists_idempotent_of_prod⟩, ?_⟩
  rintro ⟨_, _, e, heA, heB⟩
  refine ⟨fun x hx ↦ ?_⟩
  rw [Subalgebra.center_prod, Subalgebra.mem_prod] at hx
  obtain ⟨r₁, hr₁⟩ := (IsCentral.mem_center_iff R).mp hx.1
  obtain ⟨r₂, hr₂⟩ := (IsCentral.mem_center_iff R).mp hx.2
  refine Algebra.mem_bot.mpr ⟨e * r₁ + (1 - e) * r₂, ?_⟩
  ext
  · change algebraMap R A (e * r₁ + (1 - e) * r₂) = x.1
    rw [map_add, map_mul, map_mul, map_sub, map_one, heA, sub_self, zero_mul, add_zero, one_mul,
      hr₁]
  · change algebraMap R B (e * r₁ + (1 - e) * r₂) = x.2
    rw [map_add, map_mul, map_mul, map_sub, map_one, heB, zero_mul, sub_zero, one_mul, zero_add,
      hr₂]

end ProdRing

end Algebra

/-! ### 4. Directed subalgebra unions and injective filtered colimits -/

section DirectedUnionAndColimit

/-- Permanence of `Algebra.IsCentral` under directed unions of subalgebras: if `(S i)` is a
nonempty directed family of `R`-subalgebras of `A` with `⨆ i, S i = ⊤` and every `S i` is central
over `R`, then `A` is central over `R`. -/
theorem Algebra.IsCentral.of_directed_iSup_eq_top {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {ι : Type*} [Nonempty ι] (S : ι → Subalgebra R A)
    (hdir : Directed (· ≤ ·) S) (htop : ⨆ i, S i = ⊤) [∀ i, Algebra.IsCentral R (S i)] :
    Algebra.IsCentral R A where
  out z hz := by
    have hmem : z ∈ (⨆ i, S i : Subalgebra R A) := by
      rw [htop]
      exact Algebra.mem_top
    rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hdir, Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hzS : (⟨z, hi⟩ : S i) ∈ Subalgebra.center R (S i) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      exact Subtype.ext (Subalgebra.mem_center_iff.mp hz y.1)
    obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff R).mp hzS
    exact Algebra.mem_bot.mpr ⟨r, (congrArg Subtype.val hr).symm⟩

/-- Permanence of `Algebra.IsCentral` under injective filtered colimits: if `(B, f)` is a nonempty
directed system of central `R`-algebras with injective transition homomorphisms `f i j hij`, then
`DirectLimit B f` is central over `R`. -/
theorem Algebra.IsCentral.directLimit_of_injective {R ι : Type*} [CommSemiring R]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {B : ι → Type*} [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    {f : ∀ i j, i ≤ j → B i →ₐ[R] B j} [DirectedSystem B (f · · ·)]
    (hinj : ∀ i j hij, Function.Injective (f i j hij)) [∀ i, Algebra.IsCentral R (B i)] :
    Algebra.IsCentral R (DirectLimit B f) where
  out z hz := by
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f z
    have hx : x ∈ Subalgebra.center R (B i) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      refine DirectLimit.mk_injective f hinj i ?_
      change DirectLimit.Algebra.of B f i (y * x) = DirectLimit.Algebra.of B f i (x * y)
      rw [map_mul, map_mul]
      exact Subalgebra.mem_center_iff.mp hz (DirectLimit.Algebra.of B f i y)
    obtain ⟨r, rfl⟩ := (Algebra.IsCentral.mem_center_iff R).mp hx
    exact Algebra.mem_bot.mpr ⟨r, ((DirectLimit.Algebra.of B f i).commutes r).symm⟩

end DirectedUnionAndColimit

/-! ### 5. `2 × 2` upper-triangular central algebras and quotient / split-product witnesses -/

namespace Matrix

section UpperTriangularTwo

variable (R : Type*) [CommSemiring R]

/-- The `R`-subalgebra `T₂(R) = {M ∈ M₂(R) | M 1 0 = 0}` of `2 × 2` upper-triangular matrices over
a commutative semiring `R`. -/
def upperTriangularTwoSubalgebra : Subalgebra R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    change (M * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM, hN, zero_mul, mul_zero, add_zero]
  one_mem' := rfl
  add_mem' {M N} hM hN := by
    change M 1 0 + N 1 0 = 0
    rw [hM, hN, add_zero]
  zero_mem' := rfl
  algebraMap_mem' r := by
    change Matrix.scalar (Fin 2) r 1 0 = 0
    simp

/-- Defining carrier of `Matrix.upperTriangularTwoSubalgebra R`. -/
theorem upperTriangularTwoSubalgebra_def :
    (upperTriangularTwoSubalgebra R : Set (Matrix (Fin 2) (Fin 2) R)) = {M | M 1 0 = 0} := by rfl

variable {R} in
/-- A `2 × 2` matrix belongs to `upperTriangularTwoSubalgebra R` iff its `(1, 0)` entry is `0`. -/
@[simp, grind =]
theorem mem_upperTriangularTwoSubalgebra_iff {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ upperTriangularTwoSubalgebra R ↔ M 1 0 = 0 := Iff.rfl

private lemma eq_algebraMap_of_upperTriangularTwo_center
    {M : upperTriangularTwoSubalgebra R}
    (h01 : (M : Matrix (Fin 2) (Fin 2) R) 0 1 = 0)
    (hdiag : (M : Matrix (Fin 2) (Fin 2) R) 0 0 = (M : Matrix (Fin 2) (Fin 2) R) 1 1) :
    algebraMap R (upperTriangularTwoSubalgebra R) ((M : Matrix (Fin 2) (Fin 2) R) 0 0) = M := by
  have h10 : (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := M.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.algebraMap_matrix_apply]
  · simpa [Matrix.algebraMap_matrix_apply] using h01.symm
  · simpa [Matrix.algebraMap_matrix_apply] using h10.symm
  · simpa [Matrix.algebraMap_matrix_apply] using hdiag

variable {R} in
/-- An element `M` of `Matrix.upperTriangularTwoSubalgebra R` lies in its center if and only if
`M 0 1 = 0` and `M 0 0 = M 1 1` (so `M` is a scalar multiple of the identity matrix). -/
theorem mem_center_upperTriangularTwoSubalgebra_iff
    {M : upperTriangularTwoSubalgebra R} :
    M ∈ Subalgebra.center R (upperTriangularTwoSubalgebra R) ↔
      (M : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
        (M : Matrix (Fin 2) (Fin 2) R) 0 0 = (M : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  let E₀₀ : upperTriangularTwoSubalgebra R := ⟨Matrix.single 0 0 1, by simp⟩
  let E₀₁ : upperTriangularTwoSubalgebra R := ⟨Matrix.single 0 1 1, by simp⟩
  refine ⟨fun h ↦ ?_, fun ⟨h01, hdiag⟩ ↦ ?_⟩
  · have h1 :=
      congrArg (fun X : upperTriangularTwoSubalgebra R ↦ (X : Matrix (Fin 2) (Fin 2) R) 0 1)
        (Subalgebra.mem_center_iff.mp h E₀₀)
    have h01 : (M : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
      simpa [E₀₀, Matrix.mul_apply, Fin.sum_univ_two] using h1
    have h2 :=
      congrArg (fun X : upperTriangularTwoSubalgebra R ↦ (X : Matrix (Fin 2) (Fin 2) R) 0 1)
        (Subalgebra.mem_center_iff.mp h E₀₁)
    have h10 : (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := M.2
    have hdiag : (M : Matrix (Fin 2) (Fin 2) R) 0 0 = (M : Matrix (Fin 2) (Fin 2) R) 1 1 := by
      simpa [E₀₁, Matrix.mul_apply, Fin.sum_univ_two, h10] using h2.symm
    exact ⟨h01, hdiag⟩
  · rw [← eq_algebraMap_of_upperTriangularTwo_center R h01 hdiag]
    exact Subalgebra.algebraMap_mem _ _

/-- The `2 × 2` upper-triangular matrix algebra `Matrix.upperTriangularTwoSubalgebra R` is a
central `R`-algebra over every commutative semiring `R`. -/
instance instIsCentralUpperTriangularTwoSubalgebra :
    Algebra.IsCentral R (upperTriangularTwoSubalgebra R) where
  out M hM := by
    obtain ⟨h01, hdiag⟩ := mem_center_upperTriangularTwoSubalgebra_iff.mp hM
    exact Algebra.mem_bot.mpr
      ⟨(M : Matrix (Fin 2) (Fin 2) R) 0 0,
       eq_algebraMap_of_upperTriangularTwo_center R h01 hdiag⟩

/-- The `R`-action on `Matrix.upperTriangularTwoSubalgebra R` is always faithful. -/
instance instFaithfulSMulUpperTriangularTwoSubalgebra :
    FaithfulSMul R (upperTriangularTwoSubalgebra R) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro r₁ r₂ h
  have h00 :=
    congrArg (fun X : upperTriangularTwoSubalgebra R ↦ (X : Matrix (Fin 2) (Fin 2) R) 0 0) h
  simpa [Matrix.algebraMap_matrix_apply] using h00

/-- Diagonal projection `M ↦ (M 0 0, M 1 1)` from `Matrix.upperTriangularTwoSubalgebra R` onto the
direct-product `R`-algebra `R × R`. -/
def upperTriangularTwoDiagAlgHom : upperTriangularTwoSubalgebra R →ₐ[R] R × R where
  toFun M := ((M : Matrix (Fin 2) (Fin 2) R) 0 0, (M : Matrix (Fin 2) (Fin 2) R) 1 1)
  map_one' := rfl
  map_mul' M N := by
    ext
    · change (M.1 * N.1) 0 0 = M.1 0 0 * N.1 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, N.2, mul_zero, add_zero]
    · change (M.1 * N.1) 1 1 = M.1 1 1 * N.1 1 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, M.2, zero_mul, zero_add]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {R} in
/-- Evaluating `upperTriangularTwoDiagAlgHom R` extracts the diagonal pair `(M 0 0, M 1 1)`. -/
@[simp, grind =]
theorem upperTriangularTwoDiagAlgHom_apply (M : upperTriangularTwoSubalgebra R) :
    upperTriangularTwoDiagAlgHom R M =
      ((M : Matrix (Fin 2) (Fin 2) R) 0 0, (M : Matrix (Fin 2) (Fin 2) R) 1 1) := by rfl

/-- The diagonal projection `Matrix.upperTriangularTwoDiagAlgHom R` is surjective. -/
theorem upperTriangularTwoDiagAlgHom_surjective :
    Function.Surjective (upperTriangularTwoDiagAlgHom R) := by
  rintro ⟨a, d⟩
  refine ⟨⟨Matrix.diagonal ![a, d], by simp⟩, ?_⟩
  ext <;> simp

/-- The strictly upper-triangular matrix unit `E₁₂ = Matrix.single 0 1 1` inside
`Matrix.upperTriangularTwoSubalgebra R`. -/
def upperTriangularTwoUnit01 : upperTriangularTwoSubalgebra R :=
  ⟨Matrix.single 0 1 1, by simp⟩

/-- Defining underlying matrix of `Matrix.upperTriangularTwoUnit01 R`. -/
theorem coe_upperTriangularTwoUnit01 :
    (upperTriangularTwoUnit01 R : Matrix (Fin 2) (Fin 2) R) = Matrix.single 0 1 1 := by rfl

/-- The strictly upper-triangular unit `Matrix.upperTriangularTwoUnit01 R` is square-zero. -/
@[simp, grind =]
theorem upperTriangularTwoUnit01_sq : (upperTriangularTwoUnit01 R) ^ 2 = 0 := by
  apply Subtype.ext
  ext i j
  change ((Matrix.single (0 : Fin 2) 1 (1 : R)) ^ 2) i j = 0
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Over a nontrivial commutative semiring `R`, `Matrix.upperTriangularTwoUnit01 R` is nonzero. -/
theorem upperTriangularTwoUnit01_ne_zero [Nontrivial R] :
    upperTriangularTwoUnit01 R ≠ 0 := by
  intro h
  have h01 : (1 : R) = 0 := by
    simpa [upperTriangularTwoUnit01] using
      congrArg (fun X : upperTriangularTwoSubalgebra R ↦ (X : Matrix (Fin 2) (Fin 2) R) 0 1) h
  exact one_ne_zero h01

/-- Over a nontrivial commutative semiring `R`, `Matrix.upperTriangularTwoSubalgebra R` is
nontrivial. -/
instance instNontrivialUpperTriangularTwoSubalgebra [Nontrivial R] :
    Nontrivial (upperTriangularTwoSubalgebra R) :=
  ⟨⟨upperTriangularTwoUnit01 R, 0, upperTriangularTwoUnit01_ne_zero R⟩⟩

/-- Over a nontrivial commutative semiring `R`, the diagonal quotient `R × R` of
`Matrix.upperTriangularTwoSubalgebra R` is not central over `R`, demonstrating that centrality is
not preserved under surjective `R`-algebra homomorphisms. -/
theorem not_isCentral_prod_self [Nontrivial R] : ¬ Algebra.IsCentral R (R × R) :=
  Algebra.not_isCentral_prod R R R

/-- Concrete `[Nontrivial]` witness over `ℚ`: `Matrix.upperTriangularTwoSubalgebra ℚ` is a
nontrivial central `ℚ`-algebra containing a nonzero square-zero element `e₁₂`
(`e₁₂ ≠ 0 ∧ e₁₂ ^ 2 = 0`), while admitting a surjective `ℚ`-algebra homomorphism onto `ℚ × ℚ`,
which is not central over `ℚ`. -/
private theorem upperTriangularTwo_rat_witness :
    Nontrivial (upperTriangularTwoSubalgebra ℚ) ∧
      Algebra.IsCentral ℚ (upperTriangularTwoSubalgebra ℚ) ∧
      (∃ e₁₂ : upperTriangularTwoSubalgebra ℚ, e₁₂ ≠ 0 ∧ e₁₂ ^ 2 = 0) ∧
      Function.Surjective (upperTriangularTwoDiagAlgHom ℚ) ∧
      ¬ Algebra.IsCentral ℚ (ℚ × ℚ) :=
  ⟨inferInstance, inferInstance,
   ⟨upperTriangularTwoUnit01 ℚ, upperTriangularTwoUnit01_ne_zero ℚ, upperTriangularTwoUnit01_sq ℚ⟩,
   upperTriangularTwoDiagAlgHom_surjective ℚ,
   not_isCentral_prod_self ℚ⟩

end UpperTriangularTwo

end Matrix

namespace Algebra

open _root_.Algebra

section SplitProdWitness

/-- Over the split product base ring `R × S` (where `R × S` acts on `R` and `S` via `RingHom.fst`
and `RingHom.snd`), the product `R × S` is a central `(R × S)`-algebra witnessed by the separating
idempotent `(1, 0) : R × S` in `Algebra.isCentral_prod_iff`. -/
theorem isCentral_prod_self_over_prod (R S : Type*) [CommRing R] [CommRing S] :
    let alg₁ : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
    let alg₂ : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
    let algProd : Algebra (R × S) (R × S) := @Prod.algebra (R × S) R S _ _ alg₁ _ alg₂
    @IsCentral (R × S) _ (R × S) _ algProd := by
  let alg₁ : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
  let alg₂ : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
  let algProd : Algebra (R × S) (R × S) := @Prod.algebra (R × S) R S _ _ alg₁ _ alg₂
  refine (@isCentral_prod_iff (R × S) R S _ _ _ alg₁ alg₂).mpr ⟨?_, ?_, (1, 0), rfl, rfl⟩
  · exact (@TauCeti.isCentral_iff_surjective_algebraMap (R × S) R _ _ alg₁).mpr fun r ↦
      ⟨(r, 0), rfl⟩
  · exact (@TauCeti.isCentral_iff_surjective_algebraMap (R × S) S _ _ alg₂).mpr fun s ↦
      ⟨(0, s), rfl⟩

/-- Concrete `[Nontrivial]` witness for the positive direction of `Algebra.isCentral_prod_iff` over
`R₀ = ℚ × ℚ`: `ℚ × ℚ` is a nontrivial central `(ℚ × ℚ)`-algebra, both factor projections are
central over `ℚ × ℚ`, and `e = (1, 0) : ℚ × ℚ` separates the two factors. -/
private theorem splitProdRat_central_witness :
    Nontrivial (ℚ × ℚ) ∧
      IsCentral (ℚ × ℚ) (ℚ × ℚ) ∧
      (let alg₁ : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
       let alg₂ : Algebra (ℚ × ℚ) ℚ := (RingHom.snd ℚ ℚ).toAlgebra
       let algProd : Algebra (ℚ × ℚ) (ℚ × ℚ) := @Prod.algebra (ℚ × ℚ) ℚ ℚ _ _ alg₁ _ alg₂
       @IsCentral (ℚ × ℚ) _ (ℚ × ℚ) _ algProd ∧
         ∃ e : ℚ × ℚ,
           @algebraMap (ℚ × ℚ) ℚ _ _ alg₁ e = 1 ∧
           @algebraMap (ℚ × ℚ) ℚ _ _ alg₂ e = 0) :=
  ⟨inferInstance, Algebra.IsCentral.self (ℚ × ℚ),
   isCentral_prod_self_over_prod ℚ ℚ, (1, 0), rfl, rfl⟩

end SplitProdWitness

end Algebra

end PaperLib
