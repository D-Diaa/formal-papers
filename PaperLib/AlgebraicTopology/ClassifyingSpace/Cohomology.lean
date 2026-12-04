module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule

/-!
# Low-Degree, Torsion, and Free-Group Singular Cohomology of Classifying Spaces

Building on the universal-covering comparison `H^n(BG; M) ≅ H^n(G, M)`
(`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`) and its local-coefficient extension
`H^n(BG; A, N) ≅ H^n(G, \mathrm{Hom}_k(A, N))`
(`TauCeti.classifyingSpaceTwistedCohomologyIsoGroupCohomology`), this module establishes explicit
low-degree computations, functoriality formulas, finite-group annihilation bounds, and higher-degree
free-group vanishing theorems for Milnor's classifying space `classifyingSpace G`:

1. **Degrees zero and one (`H^0(BG; M)` and `H^1(BG; M)`)**:
   - In degree zero, `TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv` identifies
     `H^0(BG; M) ≃ₗ[k] M`, natural in group homomorphisms `φ : G →* H` (where `(Bφ)^*` acts as the
     identity on `M`) and in `k`-linear coefficient homomorphisms `f : M →ₗ[k] N`.
   - In degree one, `TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv` and
     `TauCeti.classifyingSpaceSingularCohomologyOneAddEquiv` identify `H^1(BG; M)` with the
     homomorphism module `Additive G →+ M`, while
     `TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv` and
     `TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv` factor this
     identification through the abelianization `Additive (Abelianization G) →+ M`, natural in both
     `φ : G →* H` (precomposition with `φ.toAdditive` / `(Abelianization.map φ).toAdditive`) and
     `f : M →ₗ[k] N` (postcomposition with `f.toAddMonoidHom`).
   - Consequently, `H^1(BG; M)` vanishes whenever `Abelianization G` is trivial (perfect groups) or
     whenever every element of `G` has finite order (in particular when `G` is finite) and `M` has
     no additive torsion (`[IsAddTorsionFree M]`).

2. **Finite-group annihilation, invertible-order vanishing, and free groups**:
   - For a finite group `G`, multiplication by `Nat.card G` annihilates every positive-degree class
     both in untwisted singular cohomology `H^{n+1}(BG; M)` and in local-coefficient cohomology
     `H^{n+1}(BG; A, N)`. When scalar multiplication by `Nat.card G` is bijective on the target
     module (in particular when `(Nat.card G : k)` is a unit in `k`), these positive-degree
     cohomology groups vanish.
   - For a free group `FreeGroup S` on any generating type `S : Type u`, evaluation on generators
     identifies `H^1(B(FreeGroup S); M) ≃ₗ[k] (S → M)`
     (`TauCeti.classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv`), while for every degree
     `n ≥ 2` and every representation `A : Rep.{u} k (FreeGroup S)`, `H^n(FreeGroup S, A)` vanishes
     (`TauCeti.isZero_groupCohomology_freeGroup`) via semidirect splitting of `Rep.splittingModule`
     in degree `2` and upward dimension shifting (`TauCeti.groupCohomology.dimensionShiftUpIso`).
     Consequently, both `H^n(B(FreeGroup S); A, N)`
     (`TauCeti.isZero_classifyingSpace_twistedCohomology_freeGroup`) and `H^n(B(FreeGroup S); M)`
     (`TauCeti.isZero_classifyingSpace_singularCohomology_freeGroup`) vanish for all `n ≥ 2` in
     full universe generality `u`.

Two-periodic singular cohomology of classifying spaces of finite cyclic groups lives in the sibling
module `PaperLib.AlgebraicTopology.ClassifyingSpace.FiniteCyclic`.

## Main declarations

* `TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv`: `H^0(BG; M) ≃ₗ[k] M`, with
  `MonoidHom.classifyingSpaceSingularCohomologyZeroLinearEquiv_map` and
  `TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv_naturality`.
* `TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv`,
  `TauCeti.classifyingSpaceSingularCohomologyOneAddEquiv`,
  `TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv`,
  `TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv`: degree-one identifications
  `H^1(BG; M) ≃ₗ[k] (Additive G →+ M) ≃ₗ[k] (Additive (Abelianization G) →+ M)` and their
  group/coefficient naturality laws.
* `TauCeti.isZero_classifyingSpace_singularCohomology_one_of_perfect`,
  `TauCeti.isZero_classifyingSpace_singularCohomology_one_of_isOfFinOrder`,
  `TauCeti.isZero_classifyingSpace_singularCohomology_one_of_finite`: degree-one vanishing for
  perfect, torsion, and finite groups.
* `TauCeti.natCard_nsmul_classifyingSpace_singularCohomology_eq_zero`,
  `TauCeti.natCard_nsmul_classifyingSpace_twistedCohomology_eq_zero`,
  `TauCeti.subsingleton_classifyingSpace_singularCohomology_of_bijective_nsmul`,
  `TauCeti.subsingleton_classifyingSpace_singularCohomology_of_isUnit_natCard`,
  `TauCeti.subsingleton_classifyingSpace_twistedCohomology_of_bijective_nsmul`,
  `TauCeti.subsingleton_classifyingSpace_twistedCohomology_of_isUnit_natCard`: finite-group
  annihilation and invertible-order vanishing in untwisted and local-coefficient cohomology.
* `TauCeti.classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv`,
  `TauCeti.isZero_groupCohomology_freeGroup`, `TauCeti.subsingleton_groupCohomology_freeGroup`,
  `TauCeti.isZero_classifyingSpace_twistedCohomology_freeGroup`,
  `TauCeti.subsingleton_classifyingSpace_twistedCohomology_freeGroup`,
  `TauCeti.isZero_classifyingSpace_singularCohomology_freeGroup`,
  `TauCeti.subsingleton_classifyingSpace_singularCohomology_freeGroup`,
  `TauCeti.isZero_groupCohomology_freeGroup_trivial`,
  `TauCeti.subsingleton_groupCohomology_freeGroup_trivial`: cohomology of `FreeGroup S` and
  `B(FreeGroup S)` in degree `1` and degrees `n ≥ 2`.
* `TauCeti.nontrivial_classifyingSpace_singularCohomology_one_freeGroup_fin_two`,
  `TauCeti.isZero_classifyingSpace_singularCohomology_two_freeGroup_fin_two`: concrete separation
  and non-vacuity witnesses on `FreeGroup (Fin 2)`.
-/

public section

noncomputable section

open CategoryTheory Limits

/-! ### Section 1: Degree-0 and Degree-1 Singular Cohomology of `BG` -/

namespace TauCeti

universe u

section DegreeZero

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (M : Type u) [AddCommGroup M]
  [Module k M]

/-- **Zeroth singular cohomology of a classifying space.** For every group `G`, commutative ring
`k`, and `k`-module `M`, the zeroth singular cohomology `H^0(BG; M)` is `k`-linearly isomorphic to
`M`, by composing `TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` with the
trivial-action invariants identification `groupCohomology.H0IsoOfIsTrivial`. -/
def classifyingSpaceSingularCohomologyZeroLinearEquiv :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) 0
      ≃ₗ[k] M :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).toLinearEquiv.trans
    (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G M)).toLinearEquiv

/-- Explicit definition of `TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv`. -/
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_def :
    classifyingSpaceSingularCohomologyZeroLinearEquiv k G M =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).toLinearEquiv.trans
        (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G M)).toLinearEquiv := by
  rw [classifyingSpaceSingularCohomologyZeroLinearEquiv]

/-- Evaluation of `TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv` through
`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` and
`groupCohomology.H0IsoOfIsTrivial`. -/
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_apply
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 0) :
    classifyingSpaceSingularCohomologyZeroLinearEquiv k G M x =
      (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G M)).hom
        ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).hom x) := by
  rfl

/-- Evaluation of `(TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv).symm` through
`groupCohomology.H0IsoOfIsTrivial` and
`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`. -/
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_symm_apply (m : M) :
    (classifyingSpaceSingularCohomologyZeroLinearEquiv k G M).symm m =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).inv
        ((groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G M)).inv m) := by
  rfl

variable {M} {N : Type u} [AddCommGroup N] [Module k N]

/-- **Coefficient naturality of `H^0(BG; M) ≃ₗ[k] M`.** Postcomposing singular cochains on `BG`
with a `k`-linear map `f : M →ₗ[k] N` acts on `H^0(BG; -)` as `f`. -/
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_naturality (f : M →ₗ[k] N)
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 0) :
    classifyingSpaceSingularCohomologyZeroLinearEquiv k G N
        (HomologicalComplex.homologyMap (((singularChains k).obj
          (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 0 x) =
      f (classifyingSpaceSingularCohomologyZeroLinearEquiv k G M x) := by
  let y := (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).hom x
  let ξ : Rep.res (MonoidHom.id G) (Rep.trivial k G M) ⟶ Rep.trivial k G N :=
    (Rep.trivialFunctor k G).map (ModuleCat.ofHom f)
  have hx : (classifyingSpaceSingularCohomologyIsoGroupCohomology k G N 0).hom
      (HomologicalComplex.homologyMap (((singularChains k).obj
        (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 0 x) =
      groupCohomology.map (MonoidHom.id G) ξ 0 y :=
    ConcreteCategory.congr_hom
      (classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k G f 0) x
  rw [classifyingSpaceSingularCohomologyZeroLinearEquiv_def,
    classifyingSpaceSingularCohomologyZeroLinearEquiv_def]
  change (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G N)).hom
      ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G N 0).hom
        (HomologicalComplex.homologyMap (((singularChains k).obj
          (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 0 x)) =
    f ((groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G M)).hom y)
  rw [hx]
  exact groupCohomology.map_H0Iso_hom_f_apply (MonoidHom.id G) ξ y

/-- **Inverse coefficient naturality of `H^0(BG; M) ≃ₗ[k] M`.** -/
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_symm_naturality (f : M →ₗ[k] N) (m : M) :
    HomologicalComplex.homologyMap (((singularChains k).obj
        (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 0
      ((classifyingSpaceSingularCohomologyZeroLinearEquiv k G M).symm m) =
      (classifyingSpaceSingularCohomologyZeroLinearEquiv k G N).symm (f m) := by
  apply (classifyingSpaceSingularCohomologyZeroLinearEquiv k G N).injective
  rw [classifyingSpaceSingularCohomologyZeroLinearEquiv_naturality,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end DegreeZero

end TauCeti

namespace MonoidHom

open TauCeti

universe u

variable {G H : Type u} [Group G] [Group H]

/-- **Group naturality of `H^0(BG; M) ≃ₗ[k] M`.** For every group homomorphism `φ : G →* H`, the
map `H^0(BH; M) ⟶ H^0(BG; M)` induced by `MonoidHom.classifyingSpaceMap φ` acts as the identity on
`M` under `TauCeti.classifyingSpaceSingularCohomologyZeroLinearEquiv`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_map (φ : G →* H)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]
    (x : (TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 0) :
    classifyingSpaceSingularCohomologyZeroLinearEquiv k G M
        (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 0 x) =
      classifyingSpaceSingularCohomologyZeroLinearEquiv k H M x := by
  let y := (classifyingSpaceSingularCohomologyIsoGroupCohomology k H M 0).hom x
  let ξ : Rep.res φ (Rep.trivial k H M) ⟶ Rep.trivial k G M := 𝟙 (Rep.trivial k G M)
  have hx : (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).hom
      (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 0 x) =
      groupCohomology.map φ ξ 0 y :=
    ConcreteCategory.congr_hom
      (φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M 0) x
  rw [classifyingSpaceSingularCohomologyZeroLinearEquiv_apply,
    classifyingSpaceSingularCohomologyZeroLinearEquiv_apply, hx]
  exact groupCohomology.map_H0Iso_hom_f_apply φ ξ y

/-- Pulling back the inverse degree-zero class of `m : M` along `MonoidHom.classifyingSpaceMap φ`
yields the inverse degree-zero class of `m` on `BG`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyZeroLinearEquiv_symm_map (φ : G →* H)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (m : M) :
    TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 0
        ((classifyingSpaceSingularCohomologyZeroLinearEquiv k H M).symm m) =
      (classifyingSpaceSingularCohomologyZeroLinearEquiv k G M).symm m := by
  apply (classifyingSpaceSingularCohomologyZeroLinearEquiv k G M).injective
  rw [φ.classifyingSpaceSingularCohomologyZeroLinearEquiv_map,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end MonoidHom

namespace TauCeti

universe u

section DegreeOne

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (M : Type u) [AddCommGroup M]
  [Module k M]

/-- The `k`-linear universal factorization equivalence
`(Additive G →+ M) ≃ₗ[k] (Additive (Abelianization G) →+ M)` induced by `Abelianization.lift`. -/
private def addMonoidHomAbelianizationLinearEquiv :
    (Additive G →+ M) ≃ₗ[k] (Additive (Group.Abelianization G) →+ M) where
  toFun f := (Group.Abelianization.lift (AddMonoidHom.toMultiplicativeRight f)).toAdditive
  invFun F := F.comp Group.Abelianization.of.toAdditive
  left_inv f := AddMonoidHom.ext fun _ ↦ rfl
  right_inv F := AddMonoidHom.ext fun x ↦ by
    obtain ⟨g, hg⟩ : ∃ g, Group.Abelianization.of g = x.toMul := QuotientGroup.mk_surjective x.toMul
    rw [← ofMul_toMul x, ← hg]
    rfl
  map_add' _ _ := AddMonoidHom.ext fun x ↦ by
    obtain ⟨g, hg⟩ : ∃ g, Group.Abelianization.of g = x.toMul := QuotientGroup.mk_surjective x.toMul
    rw [← ofMul_toMul x, ← hg]
    rfl
  map_smul' _ _ := AddMonoidHom.ext fun x ↦ by
    obtain ⟨g, hg⟩ : ∃ g, Group.Abelianization.of g = x.toMul := QuotientGroup.mk_surjective x.toMul
    rw [← ofMul_toMul x, ← hg]
    rfl

/-- **First singular cohomology of a classifying space as group homomorphisms.** For every group
`G`, commutative ring `k`, and `k`-module `M`, `H^1(BG; M)` is `k`-linearly isomorphic to the
module `Additive G →+ M` of homomorphisms from `G` into `M` (equipped with pointwise `k`-action),
via `TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` and
`groupCohomology.H1IsoOfIsTrivial`. -/
def classifyingSpaceSingularCohomologyOneLinearEquiv :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) 1
      ≃ₗ[k] (Additive G →+ M) :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 1).toLinearEquiv.trans
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G M)).toLinearEquiv

/-- Explicit definition of `TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv`. -/
theorem classifyingSpaceSingularCohomologyOneLinearEquiv_def :
    classifyingSpaceSingularCohomologyOneLinearEquiv k G M =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 1).toLinearEquiv.trans
        (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G M)).toLinearEquiv := by
  rw [classifyingSpaceSingularCohomologyOneLinearEquiv]

/-- **Additive isomorphism `H^1(BG; M) ≃+ (Additive G →+ M)`.** -/
def classifyingSpaceSingularCohomologyOneAddEquiv :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) 1
      ≃+ (Additive G →+ M) :=
  (classifyingSpaceSingularCohomologyOneLinearEquiv k G M).toAddEquiv

/-- Explicit definition of `TauCeti.classifyingSpaceSingularCohomologyOneAddEquiv`. -/
theorem classifyingSpaceSingularCohomologyOneAddEquiv_def :
    classifyingSpaceSingularCohomologyOneAddEquiv k G M =
      (classifyingSpaceSingularCohomologyOneLinearEquiv k G M).toAddEquiv := by
  rw [classifyingSpaceSingularCohomologyOneAddEquiv]

/-- Evaluation of `TauCeti.classifyingSpaceSingularCohomologyOneAddEquiv` agrees with
`TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyOneAddEquiv_apply
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :
    classifyingSpaceSingularCohomologyOneAddEquiv k G M x =
      classifyingSpaceSingularCohomologyOneLinearEquiv k G M x := by
  rfl

/-- Evaluation of `(TauCeti.classifyingSpaceSingularCohomologyOneAddEquiv).symm` agrees with
`(TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv).symm`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyOneAddEquiv_symm_apply (f : Additive G →+ M) :
    (classifyingSpaceSingularCohomologyOneAddEquiv k G M).symm f =
      (classifyingSpaceSingularCohomologyOneLinearEquiv k G M).symm f := by
  rfl

/-- **First singular cohomology of a classifying space via the abelianization.** Since `M` is
commutative, every homomorphism `Additive G →+ M` factors uniquely through `Abelianization G`,
identifying `H^1(BG; M) ≃ₗ[k] (Additive (Abelianization G) →+ M)`. -/
def classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) 1
      ≃ₗ[k] (Additive (Group.Abelianization G) →+ M) :=
  (classifyingSpaceSingularCohomologyOneLinearEquiv k G M).trans
    (addMonoidHomAbelianizationLinearEquiv k G M)

/-- **Additive isomorphism `H^1(BG; M) ≃+ (Additive (Abelianization G) →+ M)`.** -/
def classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) 1
      ≃+ (Additive (Group.Abelianization G) →+ M) :=
  (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M).toAddEquiv

/-- Explicit definition of
`TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv`. -/
theorem classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv_def :
    classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv k G M =
      (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M).toAddEquiv := by
  rw [classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv]

/-- Evaluating the abelianization isomorphism on `Abelianization.of g` recovers
`TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv` at `g`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_of
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) (g : G) :
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M x
        (Additive.ofMul (Group.Abelianization.of g)) =
      classifyingSpaceSingularCohomologyOneLinearEquiv k G M x (Additive.ofMul g) := by
  rfl

/-- The inverse of `TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv` pulls
a homomorphism `Additive (Abelianization G) →+ M` back along `Abelianization.of`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_symm_apply
    (F : Additive (Group.Abelianization G) →+ M) :
    (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M).symm F =
      (classifyingSpaceSingularCohomologyOneLinearEquiv k G M).symm
        (F.comp Group.Abelianization.of.toAdditive) := by
  rfl

/-- Evaluation of `TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv` agrees with
`TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv_apply
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :
    classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv k G M x =
      classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M x := by
  rfl

/-- Evaluation of `(TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv).symm`
agrees with `(TauCeti.classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv).symm`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv_symm_apply
    (F : Additive (Group.Abelianization G) →+ M) :
    (classifyingSpaceSingularCohomologyOneAbelianizationAddEquiv k G M).symm F =
      (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M).symm F := by
  rfl

variable {M} {N : Type u} [AddCommGroup N] [Module k N]

/-- **Coefficient naturality of `H^1(BG; M) ≃ₗ[k] (Additive G →+ M)`.** Postcomposing singular
cochains with `f : M →ₗ[k] N` corresponds to postcomposition of homomorphisms with
`f.toAddMonoidHom`. -/
theorem classifyingSpaceSingularCohomologyOneLinearEquiv_naturality (f : M →ₗ[k] N)
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :
    classifyingSpaceSingularCohomologyOneLinearEquiv k G N
        (HomologicalComplex.homologyMap (((singularChains k).obj
          (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 1 x) =
      f.toAddMonoidHom.comp (classifyingSpaceSingularCohomologyOneLinearEquiv k G M x) := by
  rw [classifyingSpaceSingularCohomologyOneLinearEquiv_def,
    classifyingSpaceSingularCohomologyOneLinearEquiv_def]
  let y := (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 1).hom x
  let ξ : Rep.res (MonoidHom.id G) (Rep.trivial k G M) ⟶ Rep.trivial k G N :=
    (Rep.trivialFunctor k G).map (ModuleCat.ofHom f)
  have hx : (classifyingSpaceSingularCohomologyIsoGroupCohomology k G N 1).hom
      (HomologicalComplex.homologyMap (((singularChains k).obj
        (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 1 x) =
      groupCohomology.map (MonoidHom.id G) ξ 1 y :=
    ConcreteCategory.congr_hom
      (classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k G f 1) x
  change (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G N)).hom
      ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G N 1).hom
        (HomologicalComplex.homologyMap (((singularChains k).obj
          (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 1 x)) =
    f.toAddMonoidHom.comp ((groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G M)).hom y)
  rw [hx]
  induction y using groupCohomology.H1_induction_on with
  | h c =>
    refine AddMonoidHom.ext fun g ↦ ?_
    rw [groupCohomology.H1π_comp_map_apply,
      groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply,
      AddMonoidHom.comp_apply, groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
    rfl

/-- **Coefficient naturality of `H^1(BG; M) ≃ₗ[k] (Additive (Abelianization G) →+ M)`.** -/
theorem classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_naturality (f : M →ₗ[k] N)
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G N
        (HomologicalComplex.homologyMap (((singularChains k).obj
          (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 1 x) =
      f.toAddMonoidHom.comp
        (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M x) := by
  let x' : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k N) 1 :=
    HomologicalComplex.homologyMap (((singularChains k).obj
      (TopCat.of (classifyingSpace G))).linearYonedaObjMap k (ModuleCat.ofHom f)) 1 x
  change classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G N x' =
    f.toAddMonoidHom.comp
      (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M x)
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨g, hg⟩ : ∃ g, Group.Abelianization.of g = z.toMul := QuotientGroup.mk_surjective z.toMul
  rw [← ofMul_toMul z, ← hg, AddMonoidHom.comp_apply,
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_of,
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_of]
  exact DFunLike.congr_fun
    (classifyingSpaceSingularCohomologyOneLinearEquiv_naturality k G f x) (Additive.ofMul g)

end DegreeOne

end TauCeti

namespace MonoidHom

open TauCeti

universe u

variable {G H : Type u} [Group G] [Group H]

/-- **Group naturality of `H^1(BG; M) ≃ₗ[k] (Additive G →+ M)`.** Pulling back along
`MonoidHom.classifyingSpaceMap φ` corresponds to precomposing homomorphisms with `φ.toAdditive`. -/
theorem classifyingSpaceSingularCohomologyOneLinearEquiv_map (φ : G →* H)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]
    (x : (TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :
    classifyingSpaceSingularCohomologyOneLinearEquiv k G M
        (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 1 x) =
      (classifyingSpaceSingularCohomologyOneLinearEquiv k H M x).comp φ.toAdditive := by
  rw [classifyingSpaceSingularCohomologyOneLinearEquiv_def,
    classifyingSpaceSingularCohomologyOneLinearEquiv_def]
  let y := (classifyingSpaceSingularCohomologyIsoGroupCohomology k H M 1).hom x
  let ξ : Rep.res φ (Rep.trivial k H M) ⟶ Rep.trivial k G M := 𝟙 (Rep.trivial k G M)
  have hx : (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 1).hom
      (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 1 x) =
      groupCohomology.map φ ξ 1 y :=
    ConcreteCategory.congr_hom
      (φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M 1) x
  change (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G M)).hom
      ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 1).hom
        (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 1 x)) =
    ((groupCohomology.H1IsoOfIsTrivial (Rep.trivial k H M)).hom y).comp φ.toAdditive
  rw [hx]
  induction y using groupCohomology.H1_induction_on with
  | h c =>
    refine AddMonoidHom.ext fun g ↦ ?_
    rw [groupCohomology.H1π_comp_map_apply,
      groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply,
      AddMonoidHom.comp_apply, groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
    rfl

/-- **Group naturality of `H^1(BG; M) ≃ₗ[k] (Additive (Abelianization G) →+ M)`.** Pulling back
along `MonoidHom.classifyingSpaceMap φ` corresponds to precomposing with
`(Abelianization.map φ).toAdditive`. -/
theorem classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_map (φ : G →* H)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]
    (x : (TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M
        (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) 1 x) =
      (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k H M x).comp
        (Group.Abelianization.map φ).toAdditive := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨g, hg⟩ : ∃ g, Group.Abelianization.of g = z.toMul := QuotientGroup.mk_surjective z.toMul
  rw [← ofMul_toMul z, ← hg, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul, Group.Abelianization.map_of,
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_of,
    classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv_of,
    φ.classifyingSpaceSingularCohomologyOneLinearEquiv_map, AddMonoidHom.comp_apply]
  rfl

end MonoidHom

namespace TauCeti

universe u

section DegreeOneVanishing

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (M : Type u) [AddCommGroup M]
  [Module k M]

/-- **Vanishing of `H^1(BG; M)` for perfect groups** (`[Subsingleton (Abelianization G)]`). -/
theorem subsingleton_classifyingSpace_singularCohomology_one_of_perfect
    [Subsingleton (Group.Abelianization G)] :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) := by
  have : Subsingleton (Additive (Group.Abelianization G)) :=
    Additive.toMul.injective.subsingleton
  have : Subsingleton (Additive (Group.Abelianization G) →+ M) :=
    subsingleton_of_forall_eq 0 fun f ↦ AddMonoidHom.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, AddMonoidHom.zero_apply]
  exact (classifyingSpaceSingularCohomologyOneAbelianizationLinearEquiv k G M).toEquiv.subsingleton

/-- **Categorical vanishing `IsZero H^1(BG; M)` for perfect groups.** -/
theorem isZero_classifyingSpace_singularCohomology_one_of_perfect
    [Subsingleton (Group.Abelianization G)] :
    IsZero ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :=
  have := subsingleton_classifyingSpace_singularCohomology_one_of_perfect k G M
  ModuleCat.isZero_of_subsingleton _

variable {G} in
/-- **Vanishing of `H^1(BG; M)` for torsion groups with torsion-free coefficients.** If every
element of `G` has finite order and `M` has no additive torsion, every homomorphism `G → M` is
trivial, so `H^1(BG; M)` is a subsingleton. -/
theorem subsingleton_classifyingSpace_singularCohomology_one_of_isOfFinOrder
    (hG : ∀ g : G, IsOfFinOrder g) [IsAddTorsionFree M] :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) := by
  have : Subsingleton (Additive G →+ M) :=
    subsingleton_of_forall_eq 0 fun f ↦ AddMonoidHom.ext fun g ↦
      (f.isOfFinAddOrder (isOfFinAddOrder_ofMul_iff.2 (hG g.toMul))).eq_zero'
  exact (classifyingSpaceSingularCohomologyOneLinearEquiv k G M).toEquiv.subsingleton

variable {G} in
/-- **Categorical vanishing `IsZero H^1(BG; M)` for torsion groups with torsion-free
coefficients.** -/
theorem isZero_classifyingSpace_singularCohomology_one_of_isOfFinOrder
    (hG : ∀ g : G, IsOfFinOrder g) [IsAddTorsionFree M] :
    IsZero ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :=
  have := subsingleton_classifyingSpace_singularCohomology_one_of_isOfFinOrder k M hG
  ModuleCat.isZero_of_subsingleton _

/-- **Vanishing of `H^1(BG; M)` for finite groups with torsion-free coefficients.** -/
theorem subsingleton_classifyingSpace_singularCohomology_one_of_finite
    [Finite G] [IsAddTorsionFree M] :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :=
  subsingleton_classifyingSpace_singularCohomology_one_of_isOfFinOrder k M
    fun _ ↦ isOfFinOrder_of_finite _

/-- **Categorical vanishing `IsZero H^1(BG; M)` for finite groups with torsion-free
coefficients.** -/
theorem isZero_classifyingSpace_singularCohomology_one_of_finite
    [Finite G] [IsAddTorsionFree M] :
    IsZero ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) :=
  have := subsingleton_classifyingSpace_singularCohomology_one_of_finite k G M
  ModuleCat.isZero_of_subsingleton _

end DegreeOneVanishing

/-! ### Section 2: Finite-Group Annihilation, Invertible-Order Vanishing, and Free Groups -/

section FiniteGroupAnnihilation

variable (k : Type u) [CommRing k] {G : Type u} [Group G]

/-- **The order of a finite group annihilates positive-degree singular cohomology of `BG`.** For
every `k`-module `M`, every `n : ℕ`, and every `x ∈ H^{n+1}(BG; M)`, `Nat.card G • x = 0`. -/
theorem natCard_nsmul_classifyingSpace_singularCohomology_eq_zero
    {M : Type u} [AddCommGroup M] [Module k M] {n : ℕ}
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) (n + 1)) :
    Nat.card G • x = 0 := by
  apply (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M (n + 1)).toLinearEquiv.injective
  rw [map_nsmul, groupCohomology.natCard_nsmul_eq_zero, map_zero]

/-- **The order of a finite group annihilates positive-degree local-coefficient cohomology of
`BG`.** For every representation `A : Rep k G`, every `k`-module `N`, and every `n : ℕ`,
`Nat.card G • x = 0` for all `x ∈ H^{n+1}(BG; A, N)`. -/
theorem natCard_nsmul_classifyingSpace_twistedCohomology_eq_zero (A : Rep.{u} k G)
    {N : Type u} [AddCommGroup N] [Module k N] {n : ℕ}
    (x : (classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) (n + 1)) :
    Nat.card G • x = 0 := by
  apply (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N (n + 1)).toLinearEquiv.injective
  rw [map_nsmul, groupCohomology.natCard_nsmul_eq_zero, map_zero]

/-- **Positive-degree singular cohomology of `BG` vanishes when multiplication by `|G|` is
bijective on the coefficients.** -/
theorem subsingleton_classifyingSpace_singularCohomology_of_bijective_nsmul
    (M : Type u) [AddCommGroup M] [Module k M]
    (h : Function.Bijective fun m : M ↦ Nat.card G • m) (n : ℕ) :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) (n + 1)) :=
  have := groupCohomology.subsingleton_of_bijective_nsmul (Rep.trivial k G M) h n
  (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M
    (n + 1)).toLinearEquiv.toEquiv.subsingleton

/-- **Categorical vanishing `IsZero H^{n+1}(BG; M)` when multiplication by `|G|` is bijective on
`M`.** -/
theorem isZero_classifyingSpace_singularCohomology_of_bijective_nsmul
    (M : Type u) [AddCommGroup M] [Module k M]
    (h : Function.Bijective fun m : M ↦ Nat.card G • m) (n : ℕ) :
    IsZero ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) (n + 1)) :=
  have := subsingleton_classifyingSpace_singularCohomology_of_bijective_nsmul k M h n
  ModuleCat.isZero_of_subsingleton _

/-- **Positive-degree singular cohomology of `BG` vanishes when `(Nat.card G : k)` is a unit in
`k`.** -/
theorem subsingleton_classifyingSpace_singularCohomology_of_isUnit_natCard
    (M : Type u) [AddCommGroup M] [Module k M] (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) (n + 1)) :=
  have := groupCohomology.subsingleton_of_isUnit_natCard (Rep.trivial k G M) h n
  (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M
    (n + 1)).toLinearEquiv.toEquiv.subsingleton

/-- **Categorical vanishing `IsZero H^{n+1}(BG; M)` when `(Nat.card G : k)` is a unit in `k`.** -/
theorem isZero_classifyingSpace_singularCohomology_of_isUnit_natCard
    (M : Type u) [AddCommGroup M] [Module k M] (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    IsZero ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) (n + 1)) :=
  have := subsingleton_classifyingSpace_singularCohomology_of_isUnit_natCard k M h n
  ModuleCat.isZero_of_subsingleton _

/-- **Positive-degree local-coefficient cohomology of `BG` vanishes when multiplication by `|G|`
is bijective on the value module `N`.** -/
theorem subsingleton_classifyingSpace_twistedCohomology_of_bijective_nsmul (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N]
    (h : Function.Bijective fun m : N ↦ Nat.card G • m) (n : ℕ) :
    Subsingleton
      ((classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) (n + 1)) := by
  let eN : N ≃ₗ[k] N := LinearEquiv.ofBijective (Nat.card G • (LinearMap.id : N →ₗ[k] N))
    (by
      have heq : ⇑(Nat.card G • (LinearMap.id : N →ₗ[k] N)) = fun m : N ↦ Nat.card G • m :=
        funext fun _ ↦ rfl
      exact heq ▸ h)
  have hhom : Function.Bijective
      fun (f : ((Rep.ihom A).obj (Rep.trivial k G N))) ↦ Nat.card G • f := by
    let eHom : (A →ₗ[k] N) ≃ₗ[k] (A →ₗ[k] N) := LinearEquiv.congrRight eN
    have heq : (fun f : (A →ₗ[k] N) ↦ Nat.card G • f) = eHom := by
      funext f
      ext a
      rfl
    exact heq ▸ eHom.bijective
  have := groupCohomology.subsingleton_of_bijective_nsmul ((Rep.ihom A).obj (Rep.trivial k G N))
    hhom n
  exact (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N
    (n + 1)).toLinearEquiv.toEquiv.subsingleton

/-- **Categorical vanishing `IsZero H^{n+1}(BG; A, N)` when multiplication by `|G|` is bijective
on `N`.** -/
theorem isZero_classifyingSpace_twistedCohomology_of_bijective_nsmul (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N]
    (h : Function.Bijective fun m : N ↦ Nat.card G • m) (n : ℕ) :
    IsZero ((classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) (n + 1)) :=
  have := subsingleton_classifyingSpace_twistedCohomology_of_bijective_nsmul k A N h n
  ModuleCat.isZero_of_subsingleton _

/-- **Positive-degree local-coefficient cohomology of `BG` vanishes when `(Nat.card G : k)` is a
unit in `k`.** -/
theorem subsingleton_classifyingSpace_twistedCohomology_of_isUnit_natCard (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N] (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton
      ((classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) (n + 1)) :=
  have := groupCohomology.subsingleton_of_isUnit_natCard ((Rep.ihom A).obj (Rep.trivial k G N)) h n
  (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N
    (n + 1)).toLinearEquiv.toEquiv.subsingleton

/-- **Categorical vanishing `IsZero H^{n+1}(BG; A, N)` when `(Nat.card G : k)` is a unit in
`k`.** -/
theorem isZero_classifyingSpace_twistedCohomology_of_isUnit_natCard (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N] (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    IsZero ((classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) (n + 1)) :=
  have := subsingleton_classifyingSpace_twistedCohomology_of_isUnit_natCard k A N h n
  ModuleCat.isZero_of_subsingleton _

end FiniteGroupAnnihilation

section FreeGroupDegreeOne

variable (k : Type u) [CommRing k] (S : Type u) (M : Type u) [AddCommGroup M] [Module k M]

/-- Evaluation on free generators identifies `(Additive (FreeGroup S) →+ M) ≃ₗ[k] (S → M)`. -/
private def addMonoidHomFreeGroupLinearEquiv :
    (Additive (FreeGroup S) →+ M) ≃ₗ[k] (S → M) where
  toFun f s := f (Additive.ofMul (FreeGroup.of s))
  invFun φ := AddMonoidHom.toMultiplicativeRight.symm
    (FreeGroup.lift fun s ↦ Multiplicative.ofAdd (φ s))
  left_inv f := AddMonoidHom.ext fun x ↦ by
    suffices h :
        FreeGroup.lift (fun s ↦ Multiplicative.ofAdd (f (Additive.ofMul (FreeGroup.of s)))) =
          AddMonoidHom.toMultiplicativeRight f by
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x.toMul)
    refine FreeGroup.ext_hom _ _ fun s ↦ ?_
    rw [FreeGroup.lift_apply_of]
    rfl
  right_inv φ := funext fun s ↦ by
    change Multiplicative.toAdd
      (FreeGroup.lift (fun s ↦ Multiplicative.ofAdd (φ s)) (FreeGroup.of s)) = φ s
    rw [FreeGroup.lift_apply_of]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **First singular cohomology of the classifying space of a free group.** For any generating
type `S`, commutative ring `k`, and `k`-module `M`, evaluation of homomorphisms on the generators
`FreeGroup.of s` identifies `H^1(B(FreeGroup S); M) ≃ₗ[k] (S → M)`. -/
def classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv :
    (TopCat.of (classifyingSpace (FreeGroup S))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1 ≃ₗ[k] (S → M) :=
  (classifyingSpaceSingularCohomologyOneLinearEquiv k (FreeGroup S) M).trans
    (addMonoidHomFreeGroupLinearEquiv k S M)

/-- Evaluating `TauCeti.classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv` at a generator
`s : S` recovers `TauCeti.classifyingSpaceSingularCohomologyOneLinearEquiv` on `FreeGroup.of s`. -/
@[simp, grind =]
theorem classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv_apply
    (x : (TopCat.of (classifyingSpace (FreeGroup S))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) 1) (s : S) :
    classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv k S M x s =
      classifyingSpaceSingularCohomologyOneLinearEquiv k (FreeGroup S) M x
        (Additive.ofMul (FreeGroup.of s)) := by
  rfl

/-- The inverse of `TauCeti.classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv` sends a
generator assignment `φ : S → M` to the cohomology class of its `FreeGroup.lift` homomorphism. -/
@[simp, grind =]
theorem classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv_symm_apply (φ : S → M) :
    (classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv k S M).symm φ =
      (classifyingSpaceSingularCohomologyOneLinearEquiv k (FreeGroup S) M).symm
        (AddMonoidHom.toMultiplicativeRight.symm
          (FreeGroup.lift fun s ↦ Multiplicative.ofAdd (φ s))) := by
  rfl

end FreeGroupDegreeOne

section FreeGroupHigherVanishing

section RepSemidirect

variable {k S : Type u} [CommRing k]

@[ext]
private structure repSemidirect (B : Rep.{u} k (FreeGroup S)) where
  val : B.V
  word : FreeGroup S

/-- Semidirect-product group structure on `repSemidirect B` with multiplication
`(v₁, w₁) * (v₂, w₂) = (v₁ + B.ρ w₁ v₂, w₁ * w₂)`. -/
private local instance instGroupRepSemidirect (B : Rep.{u} k (FreeGroup S)) :
    Group (repSemidirect B) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.val + B.ρ x.word y.val, x.word * y.word⟩
  inv x := ⟨-(B.ρ x.word⁻¹ x.val), x.word⁻¹⟩
  one_mul x := by
    ext
    · change 0 + B.ρ 1 x.val = x.val; simp
    · exact one_mul x.word
  mul_one x := by
    ext
    · change x.val + B.ρ x.word 0 = x.val; simp
    · exact mul_one x.word
  inv_mul_cancel x := by
    ext
    · change -(B.ρ x.word⁻¹ x.val) + B.ρ x.word⁻¹ x.val = 0; abel
    · exact inv_mul_cancel x.word
  mul_assoc x y z := by
    ext
    · change (x.val + B.ρ x.word y.val) + B.ρ (x.word * y.word) z.val =
        x.val + B.ρ x.word (y.val + B.ρ y.word z.val)
      rw [map_add, map_mul, mul_apply_eq_comp, add_assoc]
    · exact mul_assoc x.word y.word z.word

private def repSemidirectHom {B C : Rep.{u} k (FreeGroup S)} (π : B ⟶ C) :
    repSemidirect B →* repSemidirect C where
  toFun x := ⟨π.hom x.val, x.word⟩
  map_one' := by
    ext
    · change π.hom 0 = 0; exact map_zero _
    · rfl
  map_mul' x y := by
    ext
    · change π.hom (x.val + B.ρ x.word y.val) = π.hom x.val + C.ρ x.word (π.hom y.val)
      rw [map_add, Rep.hom_comm_apply]
    · rfl

private theorem isZero_groupCohomology_freeGroup_two (A : Rep.{u} k (FreeGroup S)) :
    IsZero (groupCohomology A 2) := by
  have : Subsingleton (groupCohomology A 2) := subsingleton_of_forall_eq 0 fun u ↦ by
    have hproj_cob (g h : FreeGroup S) :
        (Rep.augmentationIdeal k (FreeGroup S)).ρ g
            ((Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u h)) -
          (Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u (g * h)) +
          (Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u g) = 0 := by
      have hsc := congrArg (Rep.splittingModuleProj A u).hom
        (Rep.splittingModuleCochain_coboundary A u g h)
      rw [map_add, map_sub, Rep.hom_comm_apply] at hsc
      have hrhs : (Rep.splittingModuleProj A u).hom
          ((Rep.splittingModuleIncl A u).hom (Rep.h2Representative A u (g, h))) = 0 := by
        rw [← ConcreteCategory.comp_apply, Rep.splittingModuleIncl_comp_splittingModuleProj]
        rfl
      exact hsc.trans hrhs
    let φ : FreeGroup S →* repSemidirect (Rep.augmentationIdeal k (FreeGroup S)) :=
      { toFun g := ⟨(Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u g), g⟩
        map_one' := by
          ext
          · change (Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u 1) = 0
            simpa using hproj_cob 1 1
          · rfl
        map_mul' g h := by
          ext
          · have hm := hproj_cob g h
            change _ = (Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u g) +
              (Rep.augmentationIdeal k (FreeGroup S)).ρ g
                ((Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u h))
            exact eq_of_sub_eq_zero (by linear_combination (norm := abel) -hm)
          · rfl }
    let ψ : FreeGroup S →* repSemidirect (Rep.splittingModule A u) :=
      FreeGroup.lift fun s ↦ ⟨Rep.splittingModuleCochain A u (FreeGroup.of s), FreeGroup.of s⟩
    have hproj : (repSemidirectHom (Rep.splittingModuleProj A u)).comp ψ = φ := by
      refine FreeGroup.ext_hom _ _ fun s ↦ ?_
      ext <;> simp [ψ, φ, repSemidirectHom]
    have hword (g : FreeGroup S) : (ψ g).word = g :=
      congrArg repSemidirect.word (DFunLike.congr_fun hproj g)
    have hproj_ψ (g : FreeGroup S) :
        (Rep.splittingModuleProj A u).hom (ψ g).val =
          (Rep.splittingModuleProj A u).hom (Rep.splittingModuleCochain A u g) :=
      congrArg repSemidirect.val (DFunLike.congr_fun hproj g)
    let c : FreeGroup S → Rep.splittingModule A u :=
      fun g ↦ Rep.splittingModuleCochain A u g - (ψ g).val
    have hex (g : FreeGroup S) : ∃ a : A, (Rep.splittingModuleIncl A u).hom a = c g := by
      have hmem : c g ∈ LinearMap.ker (Rep.splittingModuleProj A u).hom.toLinearMap := by
        rw [LinearMap.mem_ker]
        change (Rep.splittingModuleProj A u).hom (c g) = 0
        rw [map_sub, hproj_ψ, sub_self]
      rwa [Rep.ker_splittingModuleProj_eq_range] at hmem
    let b : FreeGroup S → A := fun g ↦ Classical.choose (hex g)
    have hb_incl (g : FreeGroup S) : (Rep.splittingModuleIncl A u).hom (b g) = c g :=
      Classical.choose_spec (hex g)
    have hψ_mul (g h : FreeGroup S) :
        (ψ (g * h)).val = (ψ g).val + (Rep.splittingModule A u).ρ g (ψ h).val := by
      have hm := congrArg repSemidirect.val (ψ.map_mul g h)
      simpa [HMul.hMul, Mul.mul, hword g] using hm
    have hcob (g h : FreeGroup S) :
        A.ρ g (b h) - b (g * h) + b g = Rep.h2Representative A u (g, h) := by
      apply Rep.splittingModuleIncl_injective A u
      rw [map_add, map_sub, Rep.hom_comm_apply, hb_incl, hb_incl, hb_incl]
      have hsc := Rep.splittingModuleCochain_coboundary A u g h
      simp only [c, hψ_mul, map_sub]
      abel_nf at hsc ⊢
      exact hsc
    rw [← Rep.H2π_h2Representative A u, groupCohomology.H2π_eq_zero_iff]
    refine ⟨b, ?_⟩
    ext ⟨g, h⟩
    rw [groupCohomology.d₁₂_hom_apply]
    exact hcob g h
  exact ModuleCat.isZero_of_subsingleton _

/-- **Group cohomology of a free group vanishes in all degrees `n ≥ 2` for every representation.**
Proved in degree `2` by lifting the splitting-module cochain along `FreeGroup.lift` into the
semidirect product `repSemidirect (Rep.splittingModule A u)`, and in higher degrees by upward
dimension shifting (`TauCeti.groupCohomology.isZero_dimensionShiftUp_iff`). -/
theorem isZero_groupCohomology_freeGroup (A : Rep.{u} k (FreeGroup S)) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupCohomology A n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d generalizing A with
  | zero => exact isZero_groupCohomology_freeGroup_two A
  | succ d ih =>
    have hshift : 2 + (d + 1) = (d + 1) + 2 := by omega
    rw [hshift, ← TauCeti.groupCohomology.isZero_dimensionShiftUp_iff]
    simpa [Nat.add_comm 2 d] using ih (Rep.dimensionShiftUp A)

/-- **Subsingleton form of `H^n(FreeGroup S, A) = 0` for `n ≥ 2` and any representation `A`.** -/
theorem subsingleton_groupCohomology_freeGroup (A : Rep.{u} k (FreeGroup S)) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (groupCohomology A n) :=
  ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_freeGroup A hn)

/-- **Local-coefficient cohomology of `B(FreeGroup S)` vanishes in all degrees `n ≥ 2`.** For every
representation `A : Rep.{u} k (FreeGroup S)` and every `k`-module `N`, `H^n(B(FreeGroup S); A, N)`
is zero for `n ≥ 2`. -/
theorem isZero_classifyingSpace_twistedCohomology_freeGroup (A : Rep.{u} k (FreeGroup S))
    (N : Type u) [AddCommGroup N] [Module k N] {n : ℕ} (hn : 2 ≤ n) :
    IsZero ((classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) n) :=
  (isZero_groupCohomology_freeGroup ((Rep.ihom A).obj (Rep.trivial k (FreeGroup S) N)) hn).of_iso
    (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n)

/-- **Subsingleton form of `H^n(B(FreeGroup S); A, N) = 0` for `n ≥ 2`.** -/
theorem subsingleton_classifyingSpace_twistedCohomology_freeGroup (A : Rep.{u} k (FreeGroup S))
    (N : Type u) [AddCommGroup N] [Module k N] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton ((classifyingSpaceLocalSystem k A).twistedCohomology k (ModuleCat.of k N) n) :=
  ModuleCat.subsingleton_of_isZero (isZero_classifyingSpace_twistedCohomology_freeGroup A N hn)

end RepSemidirect

section TrivialCoefficients

variable (S : Type u) (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

/-- **Group cohomology of a free group with trivial coefficients vanishes in all degrees `n ≥ 2`,
over any commutative ring `k` and for any `k`-module `M`.** -/
theorem isZero_groupCohomology_freeGroup_trivial {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupCohomology (Rep.trivial k (FreeGroup S) M) n) :=
  isZero_groupCohomology_freeGroup (Rep.trivial k (FreeGroup S) M) hn

/-- **Subsingleton form of `H^n(FreeGroup S, M) = 0` for `n ≥ 2`.** -/
theorem subsingleton_groupCohomology_freeGroup_trivial {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (groupCohomology (Rep.trivial k (FreeGroup S) M) n) :=
  subsingleton_groupCohomology_freeGroup (Rep.trivial k (FreeGroup S) M) hn

/-- **Singular cohomology of `B(FreeGroup S)` vanishes in all degrees `n ≥ 2`, over any
commutative ring `k` and for any `k`-module `M`.** -/
theorem isZero_classifyingSpace_singularCohomology_freeGroup {n : ℕ} (hn : 2 ≤ n) :
    IsZero ((TopCat.of (classifyingSpace (FreeGroup S))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) n) :=
  (isZero_groupCohomology_freeGroup_trivial S k M hn).of_iso
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k (FreeGroup S) M n)

/-- **Subsingleton form of `H^n(B(FreeGroup S); M) = 0` for `n ≥ 2`.** -/
theorem subsingleton_classifyingSpace_singularCohomology_freeGroup {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton ((TopCat.of (classifyingSpace (FreeGroup S))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) n) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_classifyingSpace_singularCohomology_freeGroup S k M hn)

end TrivialCoefficients

end FreeGroupHigherVanishing

/-! ### Section 3: Concrete `[Nontrivial]` Non-Vacuity and Degree-Separation Witnesses -/

section Witnesses

/-- **Non-vacuity witness on `B(FreeGroup (Fin 2))` in degree `1`.** For the non-abelian free group
on two generators, `H^1(B(FreeGroup (Fin 2)); ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)` is nontrivial. -/
theorem nontrivial_classifyingSpace_singularCohomology_one_freeGroup_fin_two :
    Nontrivial ((TopCat.of (classifyingSpace (FreeGroup (Fin 2)))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :=
  (classifyingSpaceFreeGroupSingularCohomologyOneLinearEquiv ℤ (Fin 2) ℤ).toEquiv.nontrivial

/-- **Higher-degree vanishing witness on `B(FreeGroup (Fin 2))` in degree `2`.** While
`H^1(B(FreeGroup (Fin 2)); ℤ)` is nontrivial, `H^2(B(FreeGroup (Fin 2)); ℤ)` vanishes. -/
theorem isZero_classifyingSpace_singularCohomology_two_freeGroup_fin_two :
    IsZero ((TopCat.of (classifyingSpace (FreeGroup (Fin 2)))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) :=
  isZero_classifyingSpace_singularCohomology_freeGroup (Fin 2) ℤ ℤ (le_refl 2)

end Witnesses

end TauCeti
