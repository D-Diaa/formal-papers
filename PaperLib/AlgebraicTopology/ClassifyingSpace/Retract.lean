/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.HomotopyFunctor

/-!
# Group Retracts, Semidirect Products, and Split (Co)Homological Summands of Classifying Spaces

For any group homomorphisms `ι : Q →* G` and `ρ : G →* Q` satisfying `ρ.comp ι = MonoidHom.id Q`
(in particular, the canonical section `SemidirectProduct.inr` and projection
`SemidirectProduct.rightHom` of a semidirect product `N ⋊[φ] Q`), strict functoriality of Milnor's
countable join `universalGSpace` and classifying space `classifyingSpace` yields, unconditionally
under standard Lean axioms:

1. **Strict retracts and closed topological embeddings**: `ρ.universalGSpaceMap` retracts
   `ι.universalGSpaceMap` strictly on `universalGSpace Q`, `ρ.classifyingSpaceMap` retracts
   `ι.classifyingSpaceMap` strictly as pointed maps on `classifyingSpace Q` (giving categorical
   retracts in `GrpCat`, `TopCat`, `BasedTopologicalSpace`, and `PointedHomotopyCat`), and
   `ι.classifyingSpaceMap` is a closed topological embedding into the Hausdorff space
   `classifyingSpace G`.
2. **Split exactness on fundamental groups and direct-sum decompositions in homology and
   cohomology**: on `π₁`, `(Bρ)_* ∘ (Bι)_* = id`, so `(Bι)_*` is injective and `(Bρ)_*` is
   surjective; in every degree `n ≥ 0`, singular homology and singular cohomology split as
   `k`-linear direct sums
   `H_n(BG; k) ≃ₗ[k] H_n(BQ; k) × ker((Bρ)_*)` and
   `H^n(BG; M) ≃ₗ[k] H^n(BQ; M) × ker((Bι)^*)`.

## Main definitions

* `PaperLib.LinearMap.prodKerEquivOfCompEqId`: direct-sum splitting `B ≃ₗ[k] A × ker r` for a
  linear section-retraction pair `r.comp i = LinearMap.id`.
* `PaperLib.MonoidHom.grpCatRetract`, `PaperLib.MonoidHom.classifyingSpaceTopCatRetract`,
  `PaperLib.MonoidHom.classifyingSpaceBasedRetract`,
  `PaperLib.MonoidHom.classifyingSpacePointedHomotopyRetract`,
  `PaperLib.MonoidHom.classifyingSpaceSingularHomologyRetract`,
  `PaperLib.MonoidHom.classifyingSpaceSingularCohomologyRetract`: categorical retracts induced by
  a group retract.
* `PaperLib.MonoidHom.classifyingSpaceSingularHomologyLinearEquivOfRetract`,
  `PaperLib.MonoidHom.classifyingSpaceSingularCohomologyLinearEquivOfRetract`: direct-sum linear
  equivalences on singular homology and singular cohomology of classifying spaces.
* `PaperLib.SemidirectProduct.classifyingSpaceTopCatRetract`,
  `PaperLib.SemidirectProduct.classifyingSpaceBasedRetract`,
  `PaperLib.SemidirectProduct.classifyingSpacePointedHomotopyRetract`,
  `PaperLib.SemidirectProduct.classifyingSpaceSingularHomologyLinearEquiv`,
  `PaperLib.SemidirectProduct.classifyingSpaceSingularCohomologyLinearEquiv`: specializations to
  semidirect products `N ⋊[φ] Q`.

## Main results

* `PaperLib.MonoidHom.universalGSpaceMap_comp_eq_id`,
  `PaperLib.MonoidHom.classifyingSpaceMap_comp_eq_id`,
  `PaperLib.MonoidHom.isClosedEmbedding_classifyingSpaceMap_of_retract`
* `PaperLib.MonoidHom.fundamentalGroup_mapOfEq_comp_eq_id_of_retract`,
  `PaperLib.MonoidHom.injective_fundamentalGroup_mapOfEq_of_retract`,
  `PaperLib.MonoidHom.surjective_fundamentalGroup_mapOfEq_of_retract`
* `PaperLib.MonoidHom.isSplitMono_singularHomologyMap_of_retract`,
  `PaperLib.MonoidHom.isSplitEpi_singularHomologyMap_of_retract`,
  `PaperLib.MonoidHom.injective_singularHomologyMap_of_retract`,
  `PaperLib.MonoidHom.surjective_singularHomologyMap_of_retract`
* `PaperLib.MonoidHom.isSplitEpi_singularCohomologyMap_of_retract`,
  `PaperLib.MonoidHom.isSplitMono_singularCohomologyMap_of_retract`,
  `PaperLib.MonoidHom.surjective_singularCohomologyMap_of_retract`,
  `PaperLib.MonoidHom.injective_singularCohomologyMap_of_retract`
* `PaperLib.SemidirectProduct.rightHom_universalGSpaceMap_comp_inr_universalGSpaceMap`,
  `PaperLib.SemidirectProduct.rightHom_classifyingSpaceMap_comp_inr_classifyingSpaceMap`,
  `PaperLib.SemidirectProduct.isClosedEmbedding_inr_classifyingSpaceMap`,
  `PaperLib.SemidirectProduct.rightHom_fundamentalGroup_mapOfEq_comp_inr_fundamentalGroup_mapOfEq`,
  `PaperLib.SemidirectProduct.injective_fundamentalGroup_mapOfEq_inr`,
  `PaperLib.SemidirectProduct.surjective_fundamentalGroup_mapOfEq_rightHom`,
  `PaperLib.SemidirectProduct.isSplitMono_singularHomologyMap_inr`,
  `PaperLib.SemidirectProduct.isSplitEpi_singularHomologyMap_rightHom`,
  `PaperLib.SemidirectProduct.isSplitEpi_singularCohomologyMap_inr`,
  `PaperLib.SemidirectProduct.isSplitMono_singularCohomologyMap_rightHom`

## References

* K. S. Brown, *Cohomology of Groups*, Springer, 1982, DOI `10.1007/978-1-4684-9327-6`.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press,
  ISBN `0-521-79540-0`.
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. **63** (1956), 430–436,
  DOI `10.2307/1970012`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI `10.1017/cbo9781139644136`.

## Tags

classifying space, group retract, semidirect product, singular homology, singular cohomology
-/

public section

noncomputable section

open CategoryTheory Topology
open scoped ContinuousMap

universe u

namespace PaperLib.LinearMap

section SplitModule

variable {k : Type*} [Semiring k] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  [Module k A] [Module k B]

/-- Direct-sum `k`-linear equivalence `B ≃ₗ[k] A × ker r` associated to a `k`-linear section
`i : A →ₗ[k] B` and retraction `r : B →ₗ[k] A` satisfying `r.comp i = LinearMap.id`. -/
@[expose]
def prodKerEquivOfCompEqId (i : A →ₗ[k] B) (r : B →ₗ[k] A)
    (h : r.comp i = LinearMap.id) : B ≃ₗ[k] A × _root_.LinearMap.ker r where
  toFun x := (r x, ⟨x - i (r x), by
    rw [_root_.LinearMap.mem_ker, map_sub, ← _root_.LinearMap.comp_apply, h,
      _root_.LinearMap.id_apply, sub_self]⟩)
  map_add' x y := Prod.ext (map_add r x y) <| Subtype.ext <| by
    change x + y - i (r (x + y)) = x - i (r x) + (y - i (r y))
    rw [map_add, map_add]
    abel
  map_smul' c x := Prod.ext (map_smul r c x) <| Subtype.ext <| by
    change c • x - i (r (c • x)) = c • (x - i (r x))
    rw [map_smul, map_smul, smul_sub]
  invFun p := i p.1 + p.2.1
  left_inv x := by simp only [add_sub_cancel]
  right_inv := fun ⟨a, z, hz⟩ ↦ Prod.ext
    (by
      change r (i a + z) = a
      rw [map_add, ← _root_.LinearMap.comp_apply, h, _root_.LinearMap.id_apply,
        _root_.LinearMap.mem_ker.mp hz, add_zero])
    (Subtype.ext <| by
      change i a + z - i (r (i a + z)) = z
      rw [map_add, ← _root_.LinearMap.comp_apply, h, _root_.LinearMap.id_apply,
        _root_.LinearMap.mem_ker.mp hz, add_zero, add_sub_cancel_left])

/-- Forward evaluation of `PaperLib.LinearMap.prodKerEquivOfCompEqId`, splitting `x : B` into
`(r x, x - i (r x))`. -/
@[simp, grind =]
theorem prodKerEquivOfCompEqId_apply (i : A →ₗ[k] B) (r : B →ₗ[k] A)
    (h : r.comp i = LinearMap.id) (x : B) :
    prodKerEquivOfCompEqId i r h x =
      (r x, ⟨x - i (r x), by
        rw [_root_.LinearMap.mem_ker, map_sub, ← _root_.LinearMap.comp_apply, h,
          _root_.LinearMap.id_apply, sub_self]⟩) :=
  rfl

/-- Inverse evaluation of `PaperLib.LinearMap.prodKerEquivOfCompEqId`, reassembling
`(a, z) ↦ i a + z`. -/
@[simp, grind =]
theorem prodKerEquivOfCompEqId_symm_apply (i : A →ₗ[k] B) (r : B →ₗ[k] A)
    (h : r.comp i = LinearMap.id) (p : A × _root_.LinearMap.ker r) :
    (prodKerEquivOfCompEqId i r h).symm p = i p.1 + p.2.1 :=
  rfl

end SplitModule

end PaperLib.LinearMap

/-! ### Part 1: Group Retracts, Closed Embeddings, and Split (Co)Homological Summands -/

namespace PaperLib.MonoidHom

open TauCeti

variable {Q G : Type u} [Group Q] [Group G] {ι : Q →* G} {ρ : G →* Q}

/-- **Strict retract of universal `G`-spaces.** A group retract `ρ.comp ι = MonoidHom.id Q` induces
`ρ.universalGSpaceMap.comp ι.universalGSpaceMap = ContinuousMap.id (universalGSpace Q)`. -/
theorem universalGSpaceMap_comp_eq_id (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    ρ.universalGSpaceMap.comp ι.universalGSpaceMap = ContinuousMap.id (universalGSpace Q) := by
  rw [← _root_.MonoidHom.universalGSpaceMap_comp, h, _root_.MonoidHom.universalGSpaceMap_id]

/-- **Strict retract of classifying spaces.** A group retract `ρ.comp ι = MonoidHom.id Q` induces
`ρ.classifyingSpaceMap.comp ι.classifyingSpaceMap = ContinuousMap.id (classifyingSpace Q)`. -/
theorem classifyingSpaceMap_comp_eq_id (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    ρ.classifyingSpaceMap.comp ι.classifyingSpaceMap = ContinuousMap.id (classifyingSpace Q) := by
  rw [← _root_.MonoidHom.classifyingSpaceMap_comp, h, _root_.MonoidHom.classifyingSpaceMap_id]

/-- **Closed topological embedding of a classifying-space retract.** When
`ρ.comp ι = MonoidHom.id Q`, `ι.classifyingSpaceMap` is a closed embedding into the Hausdorff space
`classifyingSpace G`. -/
theorem isClosedEmbedding_classifyingSpaceMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    IsClosedEmbedding ι.classifyingSpaceMap :=
  Function.LeftInverse.isClosedEmbedding
    (fun x ↦ DFunLike.congr_fun (classifyingSpaceMap_comp_eq_id h) x)
    ρ.classifyingSpaceMap.continuous ι.classifyingSpaceMap.continuous

/-- Categorical `Retract` in `GrpCat` associated to a group retract `ρ.comp ι = MonoidHom.id Q`. -/
@[expose, simps]
def grpCatRetract (h : ρ.comp ι = _root_.MonoidHom.id Q) : Retract (GrpCat.of Q) (GrpCat.of G) where
  i := GrpCat.ofHom ι
  r := GrpCat.ofHom ρ
  retract := by rw [← GrpCat.ofHom_comp, h, GrpCat.ofHom_id]

/-- Categorical `Retract` in `TopCat` of `classifyingSpace Q` inside `classifyingSpace G` induced
by `ρ.comp ι = MonoidHom.id Q`. -/
@[expose, simps]
def classifyingSpaceTopCatRetract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    Retract (TopCat.of (classifyingSpace Q)) (TopCat.of (classifyingSpace G)) where
  i := TopCat.ofHom ι.classifyingSpaceMap
  r := TopCat.ofHom ρ.classifyingSpaceMap
  retract := by rw [← TopCat.ofHom_comp, classifyingSpaceMap_comp_eq_id h, TopCat.ofHom_id]

/-- Categorical `Retract` in `BasedTopologicalSpace` of `classifyingSpace Q` inside
`classifyingSpace G` induced by `ρ.comp ι = MonoidHom.id Q`. -/
@[expose]
def classifyingSpaceBasedRetract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    Retract (classifyingSpaceFunctor.obj (GrpCat.of Q))
      (classifyingSpaceFunctor.obj (GrpCat.of G)) :=
  (grpCatRetract h).map classifyingSpaceFunctor

/-- The underlying continuous map of the section of
`PaperLib.MonoidHom.classifyingSpaceBasedRetract` is `ι.classifyingSpaceMap`. -/
@[simp, grind =]
theorem classifyingSpaceBasedRetract_i_toContinuousMap (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    (classifyingSpaceBasedRetract h).i.toContinuousMap = ι.classifyingSpaceMap := rfl

/-- The underlying continuous map of the retraction of
`PaperLib.MonoidHom.classifyingSpaceBasedRetract` is `ρ.classifyingSpaceMap`. -/
@[simp, grind =]
theorem classifyingSpaceBasedRetract_r_toContinuousMap (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    (classifyingSpaceBasedRetract h).r.toContinuousMap = ρ.classifyingSpaceMap := rfl

/-- Categorical `Retract` in `PointedHomotopyCat` of `classifyingSpace Q` inside
`classifyingSpace G` induced by `ρ.comp ι = MonoidHom.id Q`. -/
def classifyingSpacePointedHomotopyRetract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    Retract (classifyingSpaceHomotopyFunctor.obj (GrpCat.of Q))
      (classifyingSpaceHomotopyFunctor.obj (GrpCat.of G)) :=
  (grpCatRetract h).map classifyingSpaceHomotopyFunctor

/-- **Fundamental-group retraction law:** for `ρ.comp ι = MonoidHom.id Q`, the induced maps on
`FundamentalGroup` at the canonical base points compose to the identity homomorphism. -/
theorem fundamentalGroup_mapOfEq_comp_eq_id_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    (FundamentalGroup.mapOfEq ρ.classifyingSpaceMap ρ.classifyingSpaceMap_basepoint).comp
        (FundamentalGroup.mapOfEq ι.classifyingSpaceMap ι.classifyingSpaceMap_basepoint) =
      _root_.MonoidHom.id
        (FundamentalGroup (classifyingSpace Q) (classifyingSpaceBasepoint Q)) :=
  _root_.MonoidHom.ext fun γ ↦ FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id
    ρ.classifyingSpaceMap ι.classifyingSpaceMap
    ι.classifyingSpaceMap_basepoint ρ.classifyingSpaceMap_basepoint
    (classifyingSpaceMap_comp_eq_id h) γ

/-- For a group retract `ρ.comp ι = MonoidHom.id Q`, `(Bι)_*` is injective on fundamental groups. -/
theorem injective_fundamentalGroup_mapOfEq_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    Function.Injective
      (FundamentalGroup.mapOfEq ι.classifyingSpaceMap ι.classifyingSpaceMap_basepoint) :=
  Function.LeftInverse.injective fun γ ↦ by
    simpa using DFunLike.congr_fun (fundamentalGroup_mapOfEq_comp_eq_id_of_retract h) γ

/-- For a group retract `ρ.comp ι = MonoidHom.id Q`, `(Bρ)_*` is surjective on fundamental
groups. -/
theorem surjective_fundamentalGroup_mapOfEq_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q) :
    Function.Surjective
      (FundamentalGroup.mapOfEq ρ.classifyingSpaceMap ρ.classifyingSpaceMap_basepoint) := fun γ ↦
  ⟨FundamentalGroup.mapOfEq ι.classifyingSpaceMap ι.classifyingSpaceMap_basepoint γ,
    DFunLike.congr_fun (fundamentalGroup_mapOfEq_comp_eq_id_of_retract h) γ⟩

/-- Categorical `Retract` of degree-`n` singular homology modules induced by a group retract. -/
def classifyingSpaceSingularHomologyRetract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [Ring k] (n : ℕ) :
    Retract (((singularChains k).obj (TopCat.of (classifyingSpace Q))).homology n)
      (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n) :=
  (classifyingSpaceTopCatRetract h).map
    (singularChains k ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} k) _ n)

/-- For a group retract `ρ.comp ι = MonoidHom.id Q`, `ι.classifyingSpaceMap` induces a split
monomorphism on singular homology in every degree `n`. -/
theorem isSplitMono_singularHomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [Ring k] (n : ℕ) :
    IsSplitMono (HomologicalComplex.homologyMap
      ((singularChains k).map (TopCat.ofHom ι.classifyingSpaceMap)) n) :=
  (classifyingSpaceSingularHomologyRetract h k n).instIsSplitMonoI

/-- For a group retract `ρ.comp ι = MonoidHom.id Q`, `ρ.classifyingSpaceMap` induces a split
epimorphism on singular homology in every degree `n`. -/
theorem isSplitEpi_singularHomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [Ring k] (n : ℕ) :
    IsSplitEpi (HomologicalComplex.homologyMap
      ((singularChains k).map (TopCat.ofHom ρ.classifyingSpaceMap)) n) :=
  (classifyingSpaceSingularHomologyRetract h k n).instIsSplitEpiR

/-- For a group retract `ρ.comp ι = MonoidHom.id Q`, `ι.classifyingSpaceMap` is injective on
singular homology in every degree `n`. -/
theorem injective_singularHomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [Ring k] (n : ℕ) :
    Function.Injective (ContinuousMap.singularHomologyMap k n ι.classifyingSpaceMap) := by
  have := isSplitMono_singularHomologyMap_of_retract h k n
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- For a group retract `ρ.comp ι = MonoidHom.id Q`, `ρ.classifyingSpaceMap` is surjective on
singular homology in every degree `n`. -/
theorem surjective_singularHomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [Ring k] (n : ℕ) :
    Function.Surjective (ContinuousMap.singularHomologyMap k n ρ.classifyingSpaceMap) := by
  have := isSplitEpi_singularHomologyMap_of_retract h k n
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- **Direct-sum splitting of singular homology for a group retract:**
`H_n(BG; k) ≃ₗ[k] H_n(BQ; k) × ker((Bρ)_*)`. -/
@[expose]
def classifyingSpaceSingularHomologyLinearEquivOfRetract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [Ring k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n ≃ₗ[k]
      ((singularChains k).obj (TopCat.of (classifyingSpace Q))).homology n ×
        LinearMap.ker (ContinuousMap.singularHomologyMap k n ρ.classifyingSpaceMap) :=
  PaperLib.LinearMap.prodKerEquivOfCompEqId
    (ContinuousMap.singularHomologyMap k n ι.classifyingSpaceMap)
    (ContinuousMap.singularHomologyMap k n ρ.classifyingSpaceMap) <|
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, ← ContinuousMap.singularHomologyMap_comp,
        classifyingSpaceMap_comp_eq_id h, ContinuousMap.singularHomologyMap_id, LinearMap.id_apply]

/-- Forward evaluation of
`PaperLib.MonoidHom.classifyingSpaceSingularHomologyLinearEquivOfRetract`, splitting a degree-`n`
homology class `x` into its `(Bρ)_*`-image and kernel component. -/
@[simp, grind =]
theorem classifyingSpaceSingularHomologyLinearEquivOfRetract_apply
    (h : ρ.comp ι = _root_.MonoidHom.id Q) (k : Type u) [Ring k] (n : ℕ)
    (x : ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n) :
    classifyingSpaceSingularHomologyLinearEquivOfRetract h k n x =
      (ContinuousMap.singularHomologyMap k n ρ.classifyingSpaceMap x,
        ⟨x - ContinuousMap.singularHomologyMap k n ι.classifyingSpaceMap
            (ContinuousMap.singularHomologyMap k n ρ.classifyingSpaceMap x), by
          rw [LinearMap.mem_ker, map_sub, ← ContinuousMap.singularHomologyMap_comp,
            classifyingSpaceMap_comp_eq_id h, ContinuousMap.singularHomologyMap_id, sub_self]⟩) :=
  rfl

/-- Inverse evaluation of
`PaperLib.MonoidHom.classifyingSpaceSingularHomologyLinearEquivOfRetract`, reassembling a
direct-sum pair `(a, z)` as `(Bι)_* a + z`. -/
@[simp, grind =]
theorem classifyingSpaceSingularHomologyLinearEquivOfRetract_symm_apply
    (h : ρ.comp ι = _root_.MonoidHom.id Q) (k : Type u) [Ring k] (n : ℕ)
    (p : ((singularChains k).obj (TopCat.of (classifyingSpace Q))).homology n ×
      LinearMap.ker (ContinuousMap.singularHomologyMap k n ρ.classifyingSpaceMap)) :
    (classifyingSpaceSingularHomologyLinearEquivOfRetract h k n).symm p =
      ContinuousMap.singularHomologyMap k n ι.classifyingSpaceMap p.1 + p.2.1 :=
  rfl

/-- Contravariant categorical `Retract` of degree-`n` singular cohomology modules induced by a
group retract. -/
def classifyingSpaceSingularCohomologyRetract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    Retract ((TopCat.of (classifyingSpace Q)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n)
      ((TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n) :=
  ((classifyingSpaceTopCatRetract h).op).map
    (singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k M) n)

/-- Contravariantly, pullback along `ι.classifyingSpaceMap` is a split epimorphism on singular
cohomology in every degree `n`. -/
theorem isSplitEpi_singularCohomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    IsSplitEpi (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n) :=
  (classifyingSpaceSingularCohomologyRetract h k M n).instIsSplitEpiR

/-- Contravariantly, pullback along `ρ.classifyingSpaceMap` is a split monomorphism on singular
cohomology in every degree `n`. -/
theorem isSplitMono_singularCohomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    IsSplitMono (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n) :=
  (classifyingSpaceSingularCohomologyRetract h k M n).instIsSplitMonoI

/-- Pullback along `ι.classifyingSpaceMap` is surjective on singular cohomology in every degree. -/
theorem surjective_singularCohomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n) := by
  have := isSplitEpi_singularCohomologyMap_of_retract h k M n
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- Pullback along `ρ.classifyingSpaceMap` is injective on singular cohomology in every degree. -/
theorem injective_singularCohomologyMap_of_retract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n) := by
  have := isSplitMono_singularCohomologyMap_of_retract h k M n
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- **Direct-sum splitting of singular cohomology for a group retract:**
`H^n(BG; M) ≃ₗ[k] H^n(BQ; M) × ker((Bι)^*)`. -/
@[expose]
def classifyingSpaceSingularCohomologyLinearEquivOfRetract (h : ρ.comp ι = _root_.MonoidHom.id Q)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    (TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n ≃ₗ[k]
      (TopCat.of (classifyingSpace Q)).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k M) n ×
        LinearMap.ker (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n).hom :=
  PaperLib.LinearMap.prodKerEquivOfCompEqId
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n).hom
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n).hom <|
    LinearMap.ext fun x ↦ by
      have hr : (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n) = 𝟙 _ :=
        (classifyingSpaceSingularCohomologyRetract h k M n).retract
      exact ConcreteCategory.congr_hom hr x

/-- Forward evaluation of
`PaperLib.MonoidHom.classifyingSpaceSingularCohomologyLinearEquivOfRetract`, splitting a
degree-`n` cohomology class `x` into its `(Bι)^*`-image and kernel component. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyLinearEquivOfRetract_apply
    (h : ρ.comp ι = _root_.MonoidHom.id Q) (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ)
    (x : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) n) :
    classifyingSpaceSingularCohomologyLinearEquivOfRetract h k M n x =
      ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n).hom x,
        ⟨x - (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n).hom x), by
          have hr : (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
              (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n ≫
              TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
                (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n) = 𝟙 _ :=
            (classifyingSpaceSingularCohomologyRetract h k M n).retract
          rw [LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr (ConcreteCategory.congr_hom hr _).symm⟩) :=
  rfl

/-- Inverse evaluation of
`PaperLib.MonoidHom.classifyingSpaceSingularCohomologyLinearEquivOfRetract`, reassembling a
direct-sum pair `(a, z)` as `(Bρ)^* a + z`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyLinearEquivOfRetract_symm_apply
    (h : ρ.comp ι = _root_.MonoidHom.id Q) (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ)
    (p : (TopCat.of (classifyingSpace Q)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n ×
      LinearMap.ker (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k M) (TopCat.ofHom ι.classifyingSpaceMap) n).hom) :
    (classifyingSpaceSingularCohomologyLinearEquivOfRetract h k M n).symm p =
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k M) (TopCat.ofHom ρ.classifyingSpaceMap) n).hom p.1 + p.2.1 :=
  rfl

end PaperLib.MonoidHom

/-! ### Part 2: Semidirect Product Specializations -/

namespace PaperLib.SemidirectProduct

open TauCeti

variable {N Q : Type u} [Group N] [Group Q] (φ : Q →* MulAut N)

/-- For a semidirect product `N ⋊[φ] Q`, the universal `G`-space maps of `inr` and `rightHom`
compose strictly to `ContinuousMap.id (universalGSpace Q)`. -/
@[scoped simp, scoped grind =]
theorem rightHom_universalGSpaceMap_comp_inr_universalGSpaceMap :
    (_root_.SemidirectProduct.rightHom (φ := φ)).universalGSpaceMap.comp
        (_root_.SemidirectProduct.inr (φ := φ)).universalGSpaceMap =
      ContinuousMap.id (universalGSpace Q) :=
  PaperLib.MonoidHom.universalGSpaceMap_comp_eq_id _root_.SemidirectProduct.rightHom_comp_inr

/-- For a semidirect product `N ⋊[φ] Q`, the classifying-space maps of `inr` and `rightHom` compose
strictly to `ContinuousMap.id (classifyingSpace Q)`. -/
@[scoped simp, scoped grind =]
theorem rightHom_classifyingSpaceMap_comp_inr_classifyingSpaceMap :
    (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap.comp
        (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap =
      ContinuousMap.id (classifyingSpace Q) :=
  PaperLib.MonoidHom.classifyingSpaceMap_comp_eq_id _root_.SemidirectProduct.rightHom_comp_inr

/-- For a semidirect product `N ⋊[φ] Q`, `(inr (φ := φ)).classifyingSpaceMap` is a closed
topological embedding into `classifyingSpace (N ⋊[φ] Q)`. -/
theorem isClosedEmbedding_inr_classifyingSpaceMap :
    IsClosedEmbedding (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap :=
  PaperLib.MonoidHom.isClosedEmbedding_classifyingSpaceMap_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr

/-- `classifyingSpace Q` is a strict `TopCat` retract of `classifyingSpace (N ⋊[φ] Q)`. -/
def classifyingSpaceTopCatRetract :
    Retract (TopCat.of (classifyingSpace Q)) (TopCat.of (classifyingSpace (N ⋊[φ] Q))) :=
  PaperLib.MonoidHom.classifyingSpaceTopCatRetract
    (_root_.SemidirectProduct.rightHom_comp_inr (φ := φ))

/-- `classifyingSpace Q` is a strict `BasedTopologicalSpace` retract of
`classifyingSpace (N ⋊[φ] Q)`. -/
def classifyingSpaceBasedRetract :
    Retract (classifyingSpaceFunctor.obj (GrpCat.of Q))
      (classifyingSpaceFunctor.obj (GrpCat.of (N ⋊[φ] Q))) :=
  PaperLib.MonoidHom.classifyingSpaceBasedRetract
    (_root_.SemidirectProduct.rightHom_comp_inr (φ := φ))

/-- `classifyingSpace Q` is a `PointedHomotopyCat` retract of `classifyingSpace (N ⋊[φ] Q)`. -/
def classifyingSpacePointedHomotopyRetract :
    Retract (classifyingSpaceHomotopyFunctor.obj (GrpCat.of Q))
      (classifyingSpaceHomotopyFunctor.obj (GrpCat.of (N ⋊[φ] Q))) :=
  PaperLib.MonoidHom.classifyingSpacePointedHomotopyRetract
    (_root_.SemidirectProduct.rightHom_comp_inr (φ := φ))

/-- On fundamental groups, `(B rightHom)_* ∘ (B inr)_* = id` for `N ⋊[φ] Q`. -/
@[scoped simp, scoped grind =]
theorem rightHom_fundamentalGroup_mapOfEq_comp_inr_fundamentalGroup_mapOfEq :
    (FundamentalGroup.mapOfEq (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap
        (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap_basepoint).comp
      (FundamentalGroup.mapOfEq (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap
        (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap_basepoint) =
      MonoidHom.id (FundamentalGroup (classifyingSpace Q) (classifyingSpaceBasepoint Q)) :=
  PaperLib.MonoidHom.fundamentalGroup_mapOfEq_comp_eq_id_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr

/-- `(B inr)_*` is injective on `FundamentalGroup` for `N ⋊[φ] Q`. -/
theorem injective_fundamentalGroup_mapOfEq_inr :
    Function.Injective
      (FundamentalGroup.mapOfEq (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap
        (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap_basepoint) :=
  PaperLib.MonoidHom.injective_fundamentalGroup_mapOfEq_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr

/-- `(B rightHom)_*` is surjective on `FundamentalGroup` for `N ⋊[φ] Q`. -/
theorem surjective_fundamentalGroup_mapOfEq_rightHom :
    Function.Surjective
      (FundamentalGroup.mapOfEq (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap
        (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap_basepoint) :=
  PaperLib.MonoidHom.surjective_fundamentalGroup_mapOfEq_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr

/-- `inr.classifyingSpaceMap` induces a split monomorphism on singular homology in every degree. -/
theorem isSplitMono_singularHomologyMap_inr (k : Type u) [Ring k] (n : ℕ) :
    IsSplitMono (HomologicalComplex.homologyMap
      ((singularChains k).map
        (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap)) n) :=
  PaperLib.MonoidHom.isSplitMono_singularHomologyMap_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr k n

/-- `rightHom.classifyingSpaceMap` induces a split epimorphism on singular homology in every
degree. -/
theorem isSplitEpi_singularHomologyMap_rightHom (k : Type u) [Ring k] (n : ℕ) :
    IsSplitEpi (HomologicalComplex.homologyMap
      ((singularChains k).map
        (TopCat.ofHom (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap)) n) :=
  PaperLib.MonoidHom.isSplitEpi_singularHomologyMap_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr k n

/-- **Direct-sum splitting of singular homology for `N ⋊[φ] Q`:**
`H_n(B(N ⋊[φ] Q); k) ≃ₗ[k] H_n(BQ; k) × ker((B rightHom)_*)`. -/
@[expose]
def classifyingSpaceSingularHomologyLinearEquiv (k : Type u) [Ring k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace (N ⋊[φ] Q)))).homology n ≃ₗ[k]
      ((singularChains k).obj (TopCat.of (classifyingSpace Q))).homology n ×
        LinearMap.ker (ContinuousMap.singularHomologyMap k n
          (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap) :=
  PaperLib.MonoidHom.classifyingSpaceSingularHomologyLinearEquivOfRetract
    _root_.SemidirectProduct.rightHom_comp_inr k n

/-- Forward evaluation of `PaperLib.SemidirectProduct.classifyingSpaceSingularHomologyLinearEquiv`,
splitting a degree-`n` homology class `x` into its `(B rightHom)_*`-image and kernel component. -/
@[simp, grind =]
theorem classifyingSpaceSingularHomologyLinearEquiv_apply (k : Type u) [Ring k] (n : ℕ)
    (x : ((singularChains k).obj (TopCat.of (classifyingSpace (N ⋊[φ] Q)))).homology n) :
    classifyingSpaceSingularHomologyLinearEquiv φ k n x =
      (ContinuousMap.singularHomologyMap k n
          (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap x,
        ⟨x - ContinuousMap.singularHomologyMap k n
            (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap
            (ContinuousMap.singularHomologyMap k n
              (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap x), by
          rw [LinearMap.mem_ker, map_sub, ← ContinuousMap.singularHomologyMap_comp,
            rightHom_classifyingSpaceMap_comp_inr_classifyingSpaceMap,
            ContinuousMap.singularHomologyMap_id, sub_self]⟩) :=
  rfl

/-- Inverse evaluation of `PaperLib.SemidirectProduct.classifyingSpaceSingularHomologyLinearEquiv`,
reassembling a direct-sum pair `(a, z)` as `(B inr)_* a + z`. -/
@[simp, grind =]
theorem classifyingSpaceSingularHomologyLinearEquiv_symm_apply (k : Type u) [Ring k] (n : ℕ)
    (p : ((singularChains k).obj (TopCat.of (classifyingSpace Q))).homology n ×
      LinearMap.ker (ContinuousMap.singularHomologyMap k n
        (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap)) :
    (classifyingSpaceSingularHomologyLinearEquiv φ k n).symm p =
      ContinuousMap.singularHomologyMap k n
        (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap p.1 + p.2.1 :=
  rfl

/-- Pullback along `inr.classifyingSpaceMap` is a split epimorphism on singular cohomology in every
degree. -/
theorem isSplitEpi_singularCohomologyMap_inr (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    IsSplitEpi (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M)
      (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap) n) :=
  PaperLib.MonoidHom.isSplitEpi_singularCohomologyMap_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr k M n

/-- Pullback along `rightHom.classifyingSpaceMap` is a split monomorphism on singular cohomology in
every degree. -/
theorem isSplitMono_singularCohomologyMap_rightHom (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    IsSplitMono (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M)
      (TopCat.ofHom (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap) n) :=
  PaperLib.MonoidHom.isSplitMono_singularCohomologyMap_of_retract
    _root_.SemidirectProduct.rightHom_comp_inr k M n

/-- **Direct-sum splitting of singular cohomology for `N ⋊[φ] Q`:**
`H^n(B(N ⋊[φ] Q); M) ≃ₗ[k] H^n(BQ; M) × ker((B inr)^*)`. -/
@[expose]
def classifyingSpaceSingularCohomologyLinearEquiv (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    (TopCat.of (classifyingSpace (N ⋊[φ] Q))).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n ≃ₗ[k]
      (TopCat.of (classifyingSpace Q)).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k M) n ×
        LinearMap.ker (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k M)
          (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap) n).hom :=
  PaperLib.MonoidHom.classifyingSpaceSingularCohomologyLinearEquivOfRetract
    _root_.SemidirectProduct.rightHom_comp_inr k M n

/-- Forward evaluation of
`PaperLib.SemidirectProduct.classifyingSpaceSingularCohomologyLinearEquiv`, splitting a degree-`n`
cohomology class `x` into its `(B inr)^*`-image and kernel component. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyLinearEquiv_apply (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ)
    (x : (TopCat.of (classifyingSpace (N ⋊[φ] Q))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) n) :
    classifyingSpaceSingularCohomologyLinearEquiv φ k M n x =
      ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k M)
          (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap) n).hom x,
        ⟨x - (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k M)
            (TopCat.ofHom (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap) n).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k M)
            (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap) n).hom x),
          by
          have hr : (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
              (M := ModuleCat.of k M)
              (TopCat.ofHom (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap) n ≫
              TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
                (M := ModuleCat.of k M)
                (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap) n) =
              𝟙 _ :=
            (PaperLib.MonoidHom.classifyingSpaceSingularCohomologyRetract
              (_root_.SemidirectProduct.rightHom_comp_inr (φ := φ)) k M n).retract
          rw [LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr (ConcreteCategory.congr_hom hr _).symm⟩) :=
  rfl

/-- Inverse evaluation of
`PaperLib.SemidirectProduct.classifyingSpaceSingularCohomologyLinearEquiv`, reassembling a
direct-sum pair `(a, z)` as `(B rightHom)^* a + z`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyLinearEquiv_symm_apply (k : Type u) [CommRing k]
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ)
    (p : (TopCat.of (classifyingSpace Q)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n ×
      LinearMap.ker (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k M)
        (TopCat.ofHom (_root_.SemidirectProduct.inr (φ := φ)).classifyingSpaceMap) n).hom) :
    (classifyingSpaceSingularCohomologyLinearEquiv φ k M n).symm p =
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k M)
        (TopCat.ofHom (_root_.SemidirectProduct.rightHom (φ := φ)).classifyingSpaceMap) n).hom p.1 +
        p.2.1 :=
  rfl

end PaperLib.SemidirectProduct

/-! ### Part 3: Private Non-Vacuity Semidirect Product Witness -/

namespace PaperLib.ClassifyingSpace.Retract

open TauCeti

/-- Inversion action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod 3)`, presenting the
non-abelian dihedral group of order `6` as a semidirect product. -/
private def zmodTwoInversionActionZModThree :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)) where
  toFun q := if q = 1 then 1 else MulEquiv.inv (Multiplicative (ZMod 3))
  map_one' := rfl
  map_mul' a b := by ext x; revert a b x; decide

/-- Non-vacuity witness on `Multiplicative (ZMod 3) ⋊[...] Multiplicative (ZMod 2)` realizing a
closed classifying-space retract embedding and split monomorphisms/epimorphisms on singular
homology. -/
private theorem semidirect_zmodThree_zmodTwo_retract_witness (n : ℕ) :
    Nontrivial
        (Multiplicative (ZMod 3) ⋊[zmodTwoInversionActionZModThree] Multiplicative (ZMod 2)) ∧
      IsClosedEmbedding
        (SemidirectProduct.inr (φ := zmodTwoInversionActionZModThree)).classifyingSpaceMap ∧
      Function.Injective (ContinuousMap.singularHomologyMap ℤ n
        (SemidirectProduct.inr (φ := zmodTwoInversionActionZModThree)).classifyingSpaceMap) ∧
      Function.Surjective (ContinuousMap.singularHomologyMap ℤ n
        (SemidirectProduct.rightHom (φ := zmodTwoInversionActionZModThree)).classifyingSpaceMap) :=
  ⟨SemidirectProduct.inr_injective.nontrivial,
    PaperLib.SemidirectProduct.isClosedEmbedding_inr_classifyingSpaceMap
      zmodTwoInversionActionZModThree,
    PaperLib.MonoidHom.injective_singularHomologyMap_of_retract
      SemidirectProduct.rightHom_comp_inr ℤ n,
    PaperLib.MonoidHom.surjective_singularHomologyMap_of_retract
      SemidirectProduct.rightHom_comp_inr ℤ n⟩

end PaperLib.ClassifyingSpace.Retract

end

end
