module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Normalizer
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import all TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
import all TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology

/-!
# Intermediate Subgroup Classifying Covers and Geometric Singular Transfer

For a group `G` and subgroup `S ≤ G`, the orbit space `TauCeti.subgroupClassifyingSpace S` of
`universalGSpace G` under `S` factors `universalGSpace G → subgroupClassifyingSpace S →
classifyingSpace G`, developing the CW, `K(S, 1)`, covering, coset-fiber, normalizer-quotient deck,
normal quotient-covering, Whitehead homotopy-equivalence, and finite-index homology transfer API.

## Main declarations

- `subgroupClassifyingSpace`, `subgroupClassifyingSpaceProj`, `subgroupClassifyingSpaceBasepoint`,
  `subgroupClassifyingSpaceLift`, `subgroupClassifyingSpaceToClassifyingSpace`,
  `classifyingSpaceToSubgroupClassifyingSpace`
- `isQuotientCoveringMap_subgroupClassifyingSpaceProj`, `instCWComplexSubgroupClassifyingSpace`,
  `instT2SpaceSubgroupClassifyingSpace`, `subgroupClassifyingSpaceCellEquiv`,
  `subgroupClassifyingSpaceFundamentalGroupMulEquiv`, `subgroupClassifyingSpaceBaseFiberEquiv`,
  `isEilenbergMacLaneSpaceOne_subgroupClassifyingSpace`, `subgroupClassifyingSpaceDeckMulEquiv`,
  `isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace`,
  `classifyingSpaceFundamentalGroupMulEquiv_subgroupToClassifyingSpace`,
  `natCard_fiber_subgroupClassifyingSpaceToClassifyingSpace`,
  `subgroupClassifyingSpaceDeckMulEquivOfNormal`, `instMulActionQuotientSubgroupClassifyingSpace`,
  `isQuotientCoveringMap_subgroupClassifyingSpaceToClassifyingSpace`
- `classifyingSpaceHomotopyEquivSubgroupClassifyingSpace`, `classifyingSpaceTransfer`,
  `classifyingSpaceTransfer_comp_homologyMap`,
  `classifyingSpaceTransfer_comp_singularHomologyIsoGroupHomology_hom`
-/

@[expose] public section
noncomputable section
open AbstractSimplicialComplex CategoryTheory Limits AlgebraicTopology Simplicial Set Topology
  TauCeti.TopCat
open scoped ContinuousMap Topology.Homotopy Pointwise
universe u
namespace TauCeti

/-! ### Part 1: Intermediate Subgroup Classifying Cover and Comparison Maps -/

section SubgroupCoverDefs
variable {G : Type u} [Group G] (S : Subgroup G)

/-- The intermediate classifying space `(universalGSpace G) / S` of a subgroup `S ≤ G`. -/
def subgroupClassifyingSpace : Type u := MulAction.orbitRel.Quotient S (universalGSpace G)

/-- Defining expression for `TauCeti.subgroupClassifyingSpace`. -/
theorem subgroupClassifyingSpace_def :
    subgroupClassifyingSpace S = MulAction.orbitRel.Quotient S (universalGSpace G) := rfl

/-- Quotient topology on `TauCeti.subgroupClassifyingSpace S` inherited from `universalGSpace G`. -/
instance instTopologicalSpaceSubgroupClassifyingSpace :
    TopologicalSpace (subgroupClassifyingSpace S) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient S (universalGSpace G)))

/-- The orbit projection from `universalGSpace G` onto `subgroupClassifyingSpace S`. -/
def subgroupClassifyingSpaceProj : universalGSpace G → subgroupClassifyingSpace S :=
  Quotient.mk (MulAction.orbitRel S (universalGSpace G))

/-- Defining expression for `TauCeti.subgroupClassifyingSpaceProj`. -/
theorem subgroupClassifyingSpaceProj_def :
    subgroupClassifyingSpaceProj S = Quotient.mk (MulAction.orbitRel S (universalGSpace G)) := rfl

/-- The canonical base point of `subgroupClassifyingSpace S`: the `S`-orbit of `e₀`. -/
def subgroupClassifyingSpaceBasepoint : subgroupClassifyingSpace S :=
  subgroupClassifyingSpaceProj S (universalGSpaceBasepoint G)

/-- Defining expression for `TauCeti.subgroupClassifyingSpaceBasepoint`. -/
theorem subgroupClassifyingSpaceBasepoint_def : subgroupClassifyingSpaceBasepoint S =
    subgroupClassifyingSpaceProj S (universalGSpaceBasepoint G) := rfl

/-- `subgroupClassifyingSpace S` is inhabited by its canonical base point. -/
instance instInhabitedSubgroupClassifyingSpace : Inhabited (subgroupClassifyingSpace S) :=
  ⟨subgroupClassifyingSpaceBasepoint S⟩

/-- `TauCeti.subgroupClassifyingSpaceProj S` sends `universalGSpaceBasepoint G` to
`subgroupClassifyingSpaceBasepoint S`. -/
@[simp, grind =] theorem subgroupClassifyingSpaceProj_universalGSpaceBasepoint :
    subgroupClassifyingSpaceProj S (universalGSpaceBasepoint G) =
      subgroupClassifyingSpaceBasepoint S := rfl

/-- The orbit map `subgroupClassifyingSpaceProj S` is a quotient map. -/
theorem isQuotientMap_subgroupClassifyingSpaceProj :
    IsQuotientMap (subgroupClassifyingSpaceProj S) := isQuotientMap_quotient_mk'

/-- The orbit map `subgroupClassifyingSpaceProj S` is continuous. -/
@[fun_prop, continuity] theorem continuous_subgroupClassifyingSpaceProj :
    Continuous (subgroupClassifyingSpaceProj S) :=
  (isQuotientMap_subgroupClassifyingSpaceProj S).continuous

/-- Every point of `subgroupClassifyingSpace S` is the `S`-orbit of a point in `EG`. -/
theorem subgroupClassifyingSpaceProj_surjective :
    Function.Surjective (subgroupClassifyingSpaceProj S) :=
  (isQuotientMap_subgroupClassifyingSpaceProj S).surjective

variable {S}
/-- Two points of `universalGSpace G` project equally iff they lie in the same `S`-orbit. -/
theorem subgroupClassifyingSpaceProj_eq_iff {x y : universalGSpace G} :
    subgroupClassifyingSpaceProj S x = subgroupClassifyingSpaceProj S y ↔
      x ∈ MulAction.orbit S y := Quotient.eq''.trans MulAction.orbitRel_apply

/-- `TauCeti.subgroupClassifyingSpaceProj S` is invariant under the left action of `S`. -/
@[simp, grind =] theorem subgroupClassifyingSpaceProj_smul (s : S) (x : universalGSpace G) :
    subgroupClassifyingSpaceProj S (s • x) = subgroupClassifyingSpaceProj S x :=
  subgroupClassifyingSpaceProj_eq_iff.mpr (MulAction.mem_orbit x s)

/-- `TauCeti.subgroupClassifyingSpaceProj S` is invariant under left translation by `(s : G)` for
`s : S`. -/
@[simp, grind =] theorem subgroupClassifyingSpaceProj_coe_smul (s : S) (x : universalGSpace G) :
    subgroupClassifyingSpaceProj S ((s : G) • x) = subgroupClassifyingSpaceProj S x :=
  subgroupClassifyingSpaceProj_smul s x

/-- Two points project equally iff a unique element of `S` carries the second to the first. -/
theorem subgroupClassifyingSpaceProj_eq_iff_existsUnique {x y : universalGSpace G} :
    subgroupClassifyingSpaceProj S x = subgroupClassifyingSpaceProj S y ↔ ∃! s : S, s • y = x := by
  rw [subgroupClassifyingSpaceProj_eq_iff, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs, fun s' hs' ↦ Subtype.ext <|
    IsCancelSMul.right_cancel (s' : G) (s : G) y (hs'.trans hs.symm)⟩, ExistsUnique.exists⟩

/-- A continuous `S`-invariant map out of `universalGSpace G` descends to `EG / S`. -/
def subgroupClassifyingSpaceLift {X : Type*} [TopologicalSpace X]
    (f : C(universalGSpace G, X)) (hf : ∀ (s : S) (x : universalGSpace G), f (s • x) = f x) :
    C(subgroupClassifyingSpace S, X) where
  toFun := Quotient.lift f fun _ _ h ↦ by
    obtain ⟨s, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h); exact hf s _
  continuous_toFun := continuous_quot_lift _ f.continuous

/-- Evaluating `TauCeti.subgroupClassifyingSpaceLift` on an `S`-orbit class recovers `f`. -/
@[simp, grind =] theorem subgroupClassifyingSpaceLift_apply {X : Type*} [TopologicalSpace X]
    (f : C(universalGSpace G, X)) (hf : ∀ (s : S) (x : universalGSpace G), f (s • x) = f x)
    (x) : subgroupClassifyingSpaceLift f hf (subgroupClassifyingSpaceProj S x) = f x := rfl

/-- Continuous maps out of `subgroupClassifyingSpace S` agree if equal on `S`-orbit projections. -/
theorem subgroupClassifyingSpace_continuousMap_ext {X : Type*} [TopologicalSpace X]
    {φ ψ : C(subgroupClassifyingSpace S, X)}
    (h : ∀ x, φ (subgroupClassifyingSpaceProj S x) = ψ (subgroupClassifyingSpaceProj S x)) :
    φ = ψ := ContinuousMap.ext ((subgroupClassifyingSpaceProj_surjective S).forall.mpr h)

variable (S)
/-- The canonical covering map `subgroupClassifyingSpace S → classifyingSpace G`. -/
def subgroupClassifyingSpaceToClassifyingSpace :
    C(subgroupClassifyingSpace S, classifyingSpace G) :=
  subgroupClassifyingSpaceLift ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
    fun s x ↦ classifyingSpaceProj_smul (s : G) x

/-- Defining expression for `TauCeti.subgroupClassifyingSpaceToClassifyingSpace`. -/
theorem subgroupClassifyingSpaceToClassifyingSpace_def :
    subgroupClassifyingSpaceToClassifyingSpace S = subgroupClassifyingSpaceLift
      ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
      fun s x ↦ classifyingSpaceProj_smul (s : G) x := rfl

/-- `TauCeti.subgroupClassifyingSpaceToClassifyingSpace S` sends the `S`-orbit of `x` to its
`G`-orbit `classifyingSpaceProj G x`. -/
@[simp, grind =] theorem subgroupClassifyingSpaceToClassifyingSpace_proj (x : universalGSpace G) :
    subgroupClassifyingSpaceToClassifyingSpace S (subgroupClassifyingSpaceProj S x) =
      classifyingSpaceProj G x := rfl

/-- `TauCeti.subgroupClassifyingSpaceToClassifyingSpace S` preserves the canonical base point. -/
@[simp, grind =] theorem subgroupClassifyingSpaceToClassifyingSpace_basepoint :
    subgroupClassifyingSpaceToClassifyingSpace S (subgroupClassifyingSpaceBasepoint S) =
      classifyingSpaceBasepoint G := classifyingSpaceProj_universalGSpaceBasepoint G

/-- The covering projection `subgroupClassifyingSpaceToClassifyingSpace S` is surjective. -/
theorem subgroupClassifyingSpaceToClassifyingSpace_surjective :
    Function.Surjective (subgroupClassifyingSpaceToClassifyingSpace S) := fun b ↦ by
  obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G b
  exact ⟨subgroupClassifyingSpaceProj S e, subgroupClassifyingSpaceToClassifyingSpace_proj S e⟩

/-- The canonical pointed comparison map `classifyingSpace S → subgroupClassifyingSpace S`. -/
def classifyingSpaceToSubgroupClassifyingSpace :
    C(classifyingSpace S, subgroupClassifyingSpace S) :=
  classifyingSpaceLift ((⟨subgroupClassifyingSpaceProj S,
    continuous_subgroupClassifyingSpaceProj S⟩ :
    C(universalGSpace G, subgroupClassifyingSpace S)).comp S.subtype.universalGSpaceMap)
    fun s x ↦ by simp

/-- Defining expression for `TauCeti.classifyingSpaceToSubgroupClassifyingSpace`. -/
theorem classifyingSpaceToSubgroupClassifyingSpace_def :
    classifyingSpaceToSubgroupClassifyingSpace S = classifyingSpaceLift
      ((⟨subgroupClassifyingSpaceProj S, continuous_subgroupClassifyingSpaceProj S⟩ :
        C(universalGSpace G, subgroupClassifyingSpace S)).comp S.subtype.universalGSpaceMap)
      fun s x ↦ by simp := rfl

/-- `TauCeti.classifyingSpaceToSubgroupClassifyingSpace S` sends the `S`-orbit of `x : ES` to the
`S`-orbit of `S.subtype.universalGSpaceMap x` in `EG / S`. -/
@[simp, grind =] theorem classifyingSpaceToSubgroupClassifyingSpace_proj (x : universalGSpace S) :
    classifyingSpaceToSubgroupClassifyingSpace S (classifyingSpaceProj S x) =
      subgroupClassifyingSpaceProj S (S.subtype.universalGSpaceMap x) :=
  classifyingSpaceLift_apply _ _ x

/-- `TauCeti.classifyingSpaceToSubgroupClassifyingSpace S` preserves the canonical base point. -/
@[simp, grind =] theorem classifyingSpaceToSubgroupClassifyingSpace_basepoint :
    classifyingSpaceToSubgroupClassifyingSpace S (classifyingSpaceBasepoint S) =
      subgroupClassifyingSpaceBasepoint S := by
  simpa using classifyingSpaceToSubgroupClassifyingSpace_proj S (universalGSpaceBasepoint S)

/-- **Strict factorization:** `r_S ∘ c_S = S.subtype.classifyingSpaceMap`. -/
@[simp, grind =] theorem subgroupClassifyingSpaceToClassifyingSpace_comp :
    (subgroupClassifyingSpaceToClassifyingSpace S).comp
        (classifyingSpaceToSubgroupClassifyingSpace S) = S.subtype.classifyingSpaceMap :=
  classifyingSpace_continuousMap_ext fun x ↦ by simp
end SubgroupCoverDefs

/-! ### Part 2: Covering Structure, `K(S, 1)` CW Structure, Deck Groups, and Homotopy Equivalence -/

section CoveringAndHomotopy
open Topology.RelCWComplex
attribute [local instance] universalGSpaceVertexOrder
variable {G : Type u} [Group G] (S : Subgroup G)

/-- **The orbit projection onto `subgroupClassifyingSpace S` is a quotient covering map.** -/
theorem isQuotientCoveringMap_subgroupClassifyingSpaceProj :
    IsQuotientCoveringMap (subgroupClassifyingSpaceProj S) S where
  toIsQuotientMap := isQuotientMap_subgroupClassifyingSpaceProj S
  continuous_const_smul s := continuous_const_smul (s : G)
  apply_eq_iff_mem_orbit := subgroupClassifyingSpaceProj_eq_iff
  disjoint x := by
    obtain ⟨U, hU, hdisj⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).disjoint x
    exact ⟨U, hU, fun s hs ↦ Subtype.ext (hdisj s.1 hs)⟩

/-- `subgroupClassifyingSpace S` is path-connected as a continuous image of `universalGSpace G`. -/
instance instPathConnectedSpaceSubgroupClassifyingSpace :
    PathConnectedSpace (subgroupClassifyingSpace S) :=
  (subgroupClassifyingSpaceProj_surjective S).pathConnectedSpace
    (continuous_subgroupClassifyingSpaceProj S)

/-- `subgroupClassifyingSpace S` is locally path-connected, as a quotient of `universalGSpace G`. -/
instance instLocallyPathConnectedSpaceSubgroupClassifyingSpace :
    LocallyPathConnectedSpace (subgroupClassifyingSpace S) :=
  (isQuotientMap_subgroupClassifyingSpaceProj S).locallyPathConnectedSpace

/-- `subgroupClassifyingSpace S` is semilocally simply connected via `universalGSpace G`. -/
instance instSemilocallySimplyConnectedSpaceSubgroupClassifyingSpace :
    SemilocallySimplyConnectedSpace (subgroupClassifyingSpace S) :=
  .of_isCoveringMap (isQuotientCoveringMap_subgroupClassifyingSpaceProj S).isCoveringMap
    (subgroupClassifyingSpaceProj_surjective S)

/-- **CW structure on `subgroupClassifyingSpace S`** descended from `universalGSpace G`. -/
instance instCWComplexSubgroupClassifyingSpace :
    CWComplex (univ : Set (subgroupClassifyingSpace S)) :=
  (isQuotientCoveringMap_subgroupClassifyingSpaceProj S).cwComplexQuotient
    (fun s _ i ↦ ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩)
    fun _ _ _ h ↦ Subtype.ext (eq_one_of_smul_openCell_universalGSpace_eq h)

/-- `subgroupClassifyingSpace S` is Hausdorff, as the orbit space of a free cellular action. -/
instance instT2SpaceSubgroupClassifyingSpace : T2Space (subgroupClassifyingSpace S) :=
  (isQuotientCoveringMap_subgroupClassifyingSpaceProj S).t2Space_of_cwComplex
    (fun s _ i ↦ ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩)
    fun _ _ _ h ↦ Subtype.ext (eq_one_of_smul_openCell_universalGSpace_eq h)

/-- `subgroupClassifyingSpace S` has `CWType`, synthesized from its Hausdorff CW structure. -/
theorem cwType_subgroupClassifyingSpace : CWType (subgroupClassifyingSpace S) := inferInstance

private theorem subgroupCellMulAction_smul_eq {n : ℕ} (s : S)
    (i : cell (univ : Set (universalGSpace G)) n) :
    (let := cellMulAction (G := S) (fun (s : S) _ i ↦
      ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩) n; s • i) = (s : G) • i :=
  openCell_congr n <| (smul_openCell (G := S) (fun (s : S) _ i ↦
    ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩) s i).symm.trans
    (smul_openCell_universalGSpace (s : G) i)

/-- **The `n`-cells of `EG / S` correspond to `S`-orbits of `n`-simplices of `J(G)`.** -/
def subgroupClassifyingSpaceCellEquiv (n : ℕ) :
    cell (univ : Set (subgroupClassifyingSpace S)) n ≃
      MulAction.orbitRel.Quotient S ((indexedJoin fun _ : ℕ ↦ G).RealizationCell n) :=
  let := cellMulAction (G := S) (fun (s : S) _ i ↦
    ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩) n
  ((isQuotientCoveringMap_subgroupClassifyingSpaceProj S).cellQuotientEquiv
      (fun s _ i ↦ ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩)
      (fun _ _ _ h ↦ Subtype.ext (eq_one_of_smul_openCell_universalGSpace_eq h)) n).trans <|
    MulAction.orbitRelQuotientCongr (MulEquiv.refl S) (realizationCellEquiv _ n) fun s i ↦ by
      rw [subgroupCellMulAction_smul_eq, realizationCellEquiv_smul]; rfl

/-- Characteristic map of the `S`-orbit of a simplex `c` of the countable join. -/
@[simp, grind =] theorem map_subgroupClassifyingSpaceCellEquiv_symm_mk {n : ℕ}
    (c : (indexedJoin fun _ : ℕ ↦ G).RealizationCell n) (x : Fin n → ℝ) :
    map n ((subgroupClassifyingSpaceCellEquiv S n).symm (Quotient.mk'' c)) x =
      subgroupClassifyingSpaceProj S (c.characteristicMap x) := by
  let := cellMulAction (G := S) (fun (s : S) _ i ↦
    ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩) n
  set i := (realizationCellEquiv _ n).symm c
  have hp := isQuotientCoveringMap_subgroupClassifyingSpaceProj S
  obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact'
    (Quotient.out_eq' (Quotient.mk'' i : MulAction.orbitRel.Quotient S _)))
  rw [show (subgroupClassifyingSpaceCellEquiv S n).symm (Quotient.mk'' c) =
      (hp.cellQuotientEquiv (fun s _ i ↦ ⟨(s : G) • i, smul_openCell_universalGSpace (s : G) i⟩)
        (fun _ _ _ h ↦ Subtype.ext (eq_one_of_smul_openCell_universalGSpace_eq h)) n).symm
        (Quotient.mk'' i) by
      rw [Equiv.symm_apply_eq, subgroupClassifyingSpaceCellEquiv, Equiv.trans_apply,
        Equiv.apply_symm_apply, MulAction.orbitRelQuotientCongr_mk,
        (realizationCellEquiv _ n).apply_symm_apply],
    hp.map_cellQuotientEquiv_symm, ← hs, subgroupCellMulAction_smul_eq,
    ← smul_map_universalGSpace, subgroupClassifyingSpaceProj_coe_smul,
    map_realizationCellEquiv_symm]

/-- **The fundamental group of `subgroupClassifyingSpace S` is canonically isomorphic to `S`.** -/
def subgroupClassifyingSpaceFundamentalGroupMulEquiv :
    FundamentalGroup (subgroupClassifyingSpace S) (subgroupClassifyingSpaceBasepoint S) ≃* S :=
  ((isQuotientCoveringMap_subgroupClassifyingSpaceProj S).fundamentalGroupEquiv
    ⟨universalGSpaceBasepoint G, subgroupClassifyingSpaceProj_universalGSpaceBasepoint S⟩).trans
    (MulEquiv.inv' S).symm

/-- Defining expression for `TauCeti.subgroupClassifyingSpaceFundamentalGroupMulEquiv`. -/
theorem subgroupClassifyingSpaceFundamentalGroupMulEquiv_def :
    subgroupClassifyingSpaceFundamentalGroupMulEquiv S =
      ((isQuotientCoveringMap_subgroupClassifyingSpaceProj S).fundamentalGroupEquiv
        ⟨universalGSpaceBasepoint G,
          subgroupClassifyingSpaceProj_universalGSpaceBasepoint S⟩).trans
        (MulEquiv.inv' S).symm := rfl

/-- Monodromy characterization of `TauCeti.subgroupClassifyingSpaceFundamentalGroupMulEquiv`. -/
theorem subgroupClassifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff
    {γ : FundamentalGroup (subgroupClassifyingSpace S) (subgroupClassifyingSpaceBasepoint S)}
    {s : S} :
    subgroupClassifyingSpaceFundamentalGroupMulEquiv S γ = s ↔
      ((isQuotientCoveringMap_subgroupClassifyingSpaceProj S).isCoveringMap.monodromy γ.asHom
          ⟨universalGSpaceBasepoint G, subgroupClassifyingSpaceProj_universalGSpaceBasepoint S⟩ :
          universalGSpace G) = (indexedJoin fun _ : ℕ ↦ G).vertex ⟨0, (s⁻¹ : S)⟩ := by
  rw [subgroupClassifyingSpaceFundamentalGroupMulEquiv, MulEquiv.trans_apply,
    MulEquiv.symm_apply_eq, MulEquiv.inv'_apply, Subgroup.coe_inv, ← smul_universalGSpaceBasepoint]
  exact (IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_iff _).trans eq_comm

/-- **`subgroupClassifyingSpace S` is an Eilenberg--Mac Lane space `K(S, 1)`.** -/
theorem isEilenbergMacLaneSpaceOne_subgroupClassifyingSpace :
    IsEilenbergMacLaneSpaceOne S (subgroupClassifyingSpace S)
      (subgroupClassifyingSpaceBasepoint S) :=
  (isQuotientCoveringMap_subgroupClassifyingSpaceProj S).isEilenbergMacLaneSpaceOne rfl
    fun n ↦ subsingleton_homotopyGroup_universalGSpace G (n + 1) _

/-- **The comparison map `classifyingSpace S → subgroupClassifyingSpace S` intertwines `π₁`.** -/
@[simp, grind =] theorem subgroupClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq
    (γ : FundamentalGroup (classifyingSpace S) (classifyingSpaceBasepoint S)) :
    subgroupClassifyingSpaceFundamentalGroupMulEquiv S
        (FundamentalGroup.mapOfEq (classifyingSpaceToSubgroupClassifyingSpace S)
          (classifyingSpaceToSubgroupClassifyingSpace_basepoint S) γ) =
      classifyingSpaceFundamentalGroupMulEquiv S γ := by
  rw [subgroupClassifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff,
    IsCoveringMap.coe_monodromy_mapOfEq (isQuotientCoveringMap_classifyingSpaceProj S).isCoveringMap
      (isQuotientCoveringMap_subgroupClassifyingSpaceProj S).isCoveringMap
      (g := S.subtype.universalGSpaceMap)
      (funext fun x ↦ (classifyingSpaceToSubgroupClassifyingSpace_proj S x).symm) _ γ
      ⟨universalGSpaceBasepoint S, classifyingSpaceProj_universalGSpaceBasepoint S⟩ _
      (MonoidHom.universalGSpaceMap_basepoint S.subtype),
    classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff.mp rfl]
  simp [← smul_universalGSpaceBasepoint]

/-- **Fundamental-group compatibility of `subgroupClassifyingSpaceToClassifyingSpace S`.** -/
@[simp, grind =] theorem
    classifyingSpaceFundamentalGroupMulEquiv_subgroupToClassifyingSpace
    (γ : FundamentalGroup (subgroupClassifyingSpace S) (subgroupClassifyingSpaceBasepoint S)) :
    classifyingSpaceFundamentalGroupMulEquiv G
        (FundamentalGroup.mapOfEq (subgroupClassifyingSpaceToClassifyingSpace S)
          (subgroupClassifyingSpaceToClassifyingSpace_basepoint S) γ) =
      S.subtype (subgroupClassifyingSpaceFundamentalGroupMulEquiv S γ) := by
  let γS := (classifyingSpaceFundamentalGroupMulEquiv S).symm
    (subgroupClassifyingSpaceFundamentalGroupMulEquiv S γ)
  have hγ : FundamentalGroup.mapOfEq (classifyingSpaceToSubgroupClassifyingSpace S)
      (classifyingSpaceToSubgroupClassifyingSpace_basepoint S) γS = γ :=
    (subgroupClassifyingSpaceFundamentalGroupMulEquiv S).injective <| by
      rw [subgroupClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq, MulEquiv.apply_symm_apply]
  rw [← hγ, FundamentalGroup.mapOfEq_comp,
    FundamentalGroup.mapOfEq_congr (subgroupClassifyingSpaceToClassifyingSpace_comp S) _
      S.subtype.classifyingSpaceMap_basepoint,
    S.subtype.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq,
    subgroupClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq]

/-- **`classifyingSpaceToSubgroupClassifyingSpace S` is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_classifyingSpaceToSubgroupClassifyingSpace :
    (classifyingSpaceToSubgroupClassifyingSpace S).IsWeakHomotopyEquivalence := by
  refine (IsAspherical.isWeakHomotopyEquivalence_iff
    (isEilenbergMacLaneSpaceOne_classifyingSpace S).isAspherical
    (isEilenbergMacLaneSpaceOne_subgroupClassifyingSpace S).isAspherical
    (classifyingSpaceToSubgroupClassifyingSpace_basepoint S)).mpr ?_
  have h : ⇑(FundamentalGroup.mapOfEq (classifyingSpaceToSubgroupClassifyingSpace S)
      (classifyingSpaceToSubgroupClassifyingSpace_basepoint S)) =
      (subgroupClassifyingSpaceFundamentalGroupMulEquiv S).symm ∘
        classifyingSpaceFundamentalGroupMulEquiv S := funext fun γ ↦ by
    rw [Function.comp_apply, MulEquiv.eq_symm_apply,
      subgroupClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq]
  rw [h]; exact (MulEquiv.bijective _).comp (MulEquiv.bijective _)

/-- **Whitehead homotopy equivalence `classifyingSpace S ≃ₕ subgroupClassifyingSpace S`.** -/
def classifyingSpaceHomotopyEquivSubgroupClassifyingSpace :
    classifyingSpace S ≃ₕ subgroupClassifyingSpace S :=
  (isWeakHomotopyEquivalence_classifyingSpaceToSubgroupClassifyingSpace S).homotopyEquiv

/-- The forward map of `TauCeti.classifyingSpaceHomotopyEquivSubgroupClassifyingSpace` is
`TauCeti.classifyingSpaceToSubgroupClassifyingSpace S`. -/
@[simp] theorem classifyingSpaceHomotopyEquivSubgroupClassifyingSpace_toFun :
    (classifyingSpaceHomotopyEquivSubgroupClassifyingSpace S).toFun =
      classifyingSpaceToSubgroupClassifyingSpace S :=
  (isWeakHomotopyEquivalence_classifyingSpaceToSubgroupClassifyingSpace S).homotopyEquiv_toFun

/-- Homology isomorphism induced by `classifyingSpaceHomotopyEquivSubgroupClassifyingSpace`. -/
def classifyingSpaceSubgroupSingularHomologyIso (k : Type u) [CommRing k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace S))).homology n ≅
      ((singularChains k).obj (TopCat.of (subgroupClassifyingSpace S))).homology n :=
  (classifyingSpaceHomotopyEquivSubgroupClassifyingSpace S).singularHomologyIso (ModuleCat.of k k) n

/-- The forward morphism of `TauCeti.classifyingSpaceSubgroupSingularHomologyIso` is the map
induced on singular homology by `TauCeti.classifyingSpaceToSubgroupClassifyingSpace S`. -/
theorem classifyingSpaceSubgroupSingularHomologyIso_hom (k : Type u) [CommRing k] (n : ℕ) :
    (classifyingSpaceSubgroupSingularHomologyIso S k n).hom = HomologicalComplex.homologyMap
      ((singularChains k).map (TopCat.ofHom (classifyingSpaceToSubgroupClassifyingSpace S))) n := by
  refine ((classifyingSpaceHomotopyEquivSubgroupClassifyingSpace S).singularHomologyIso_hom
    (ModuleCat.of k k) n).trans ?_
  rw [classifyingSpaceHomotopyEquivSubgroupClassifyingSpace_toFun]; rfl

/-- `classifyingSpaceToSubgroupClassifyingSpace S` induces an isomorphism on singular homology. -/
theorem isIso_singularHomologyMap_classifyingSpaceToSubgroupClassifyingSpace
    (k : Type u) [CommRing k] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((singularChains k).map
      (TopCat.ofHom (classifyingSpaceToSubgroupClassifyingSpace S))) n) := by
  rw [← classifyingSpaceSubgroupSingularHomologyIso_hom]; infer_instance

/-- **The projection `subgroupClassifyingSpace S → classifyingSpace G` is a covering map.** -/
theorem isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace :
    IsCoveringMap (subgroupClassifyingSpaceToClassifyingSpace S) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap_of_comp
    (isQuotientCoveringMap_subgroupClassifyingSpaceProj S)
    (funext (subgroupClassifyingSpaceToClassifyingSpace_proj S))

/-- **Canonical bijection between a fiber of `r_S` and `G ⧸ S`:** `q_S(g⁻¹ • e) ↔ gS`. -/
def subgroupClassifyingSpaceFiberEquiv {b : classifyingSpace G} (e : universalGSpace G)
    (he : classifyingSpaceProj G e = b) :
    subgroupClassifyingSpaceToClassifyingSpace S ⁻¹' {b} ≃ G ⧸ S where
  toFun y := QuotientGroup.mk
    ((isQuotientCoveringMap_classifyingSpaceProj G).fiberEquivGroup ⟨e, he⟩
      ⟨(subgroupClassifyingSpaceProj_surjective S y.1).choose, by
        rw [mem_preimage, mem_singleton_iff, ← subgroupClassifyingSpaceToClassifyingSpace_proj S,
          (subgroupClassifyingSpaceProj_surjective S y.1).choose_spec]
        exact y.2⟩)⁻¹
  invFun := Quotient.lift
    (fun g : G ↦ ⟨subgroupClassifyingSpaceProj S (g⁻¹ • e),
      (subgroupClassifyingSpaceToClassifyingSpace_proj S (g⁻¹ • e)).trans
        ((classifyingSpaceProj_smul g⁻¹ e).trans he)⟩)
    fun g₁ g₂ h ↦ Subtype.ext <| by
      change subgroupClassifyingSpaceProj S (g₁⁻¹ • e) = subgroupClassifyingSpaceProj S (g₂⁻¹ • e)
      have hs : g₂⁻¹ * g₁ ∈ S := by simpa using S.inv_mem (QuotientGroup.leftRel_apply.mp h)
      rw [show g₂⁻¹ = (⟨g₂⁻¹ * g₁, hs⟩ : S) * g₁⁻¹ by simp, mul_smul,
        subgroupClassifyingSpaceProj_coe_smul]
  left_inv y := Subtype.ext <| by
    change subgroupClassifyingSpaceProj S _ = y.1
    rw [inv_inv, IsQuotientCoveringMap.fiberEquivGroup_smul_self]
    exact (subgroupClassifyingSpaceProj_surjective S y.1).choose_spec
  right_inv q := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    dsimp only [Quotient.lift_mk]
    let y₀ : subgroupClassifyingSpaceToClassifyingSpace S ⁻¹' {b} :=
      ⟨subgroupClassifyingSpaceProj S (g⁻¹ • e), (subgroupClassifyingSpaceToClassifyingSpace_proj
        S (g⁻¹ • e)).trans ((classifyingSpaceProj_smul g⁻¹ e).trans he)⟩
    let z₀ : classifyingSpaceProj G ⁻¹' {b} :=
      ⟨(subgroupClassifyingSpaceProj_surjective S y₀.1).choose, by
        rw [mem_preimage, mem_singleton_iff, ← subgroupClassifyingSpaceToClassifyingSpace_proj S,
          (subgroupClassifyingSpaceProj_surjective S y₀.1).choose_spec]; exact y₀.2⟩
    obtain ⟨s, hs⟩ := subgroupClassifyingSpaceProj_eq_iff.mp
      ((subgroupClassifyingSpaceProj_surjective S y₀.1).choose_spec)
    change QuotientGroup.mk ((isQuotientCoveringMap_classifyingSpaceProj G).fiberEquivGroup
      ⟨e, he⟩ z₀)⁻¹ = QuotientGroup.mk g
    rw [show (isQuotientCoveringMap_classifyingSpaceProj G).fiberEquivGroup ⟨e, he⟩ z₀ =
        (s : G) * g⁻¹ by rw [IsQuotientCoveringMap.fiberEquivGroup_eq_iff, mul_smul]; exact hs.symm,
      mul_inv_rev, inv_inv, QuotientGroup.eq]; simp [s.2]

/-- The inverse of `TauCeti.subgroupClassifyingSpaceFiberEquiv` sends the coset `gS` to the
`S`-orbit of `g⁻¹ • e`. -/
@[simp] theorem subgroupClassifyingSpaceFiberEquiv_symm_mk {b : classifyingSpace G}
    (e : universalGSpace G) (he : classifyingSpaceProj G e = b) (g : G) :
    ((subgroupClassifyingSpaceFiberEquiv S e he).symm (QuotientGroup.mk g) :
        subgroupClassifyingSpace S) = subgroupClassifyingSpaceProj S (g⁻¹ • e) := rfl

/-- `TauCeti.subgroupClassifyingSpaceFiberEquiv` sends the fiber point `q_S(g⁻¹ • e)` to the
coset `gS`. -/
@[simp] theorem subgroupClassifyingSpaceFiberEquiv_apply_proj_inv_smul {b : classifyingSpace G}
    (e : universalGSpace G) (he : classifyingSpaceProj G e = b) (g : G) :
    subgroupClassifyingSpaceFiberEquiv S e he
        ⟨subgroupClassifyingSpaceProj S (g⁻¹ • e),
          (subgroupClassifyingSpaceToClassifyingSpace_proj S (g⁻¹ • e)).trans
            ((classifyingSpaceProj_smul g⁻¹ e).trans he)⟩ = QuotientGroup.mk g :=
  (subgroupClassifyingSpaceFiberEquiv S e he).symm.injective (by rw [Equiv.symm_apply_apply]; rfl)

/-- **Canonical bijection between the fiber over `classifyingSpaceBasepoint G` and `G ⧸ S`.** -/
def subgroupClassifyingSpaceBaseFiberEquiv :
    subgroupClassifyingSpaceToClassifyingSpace S ⁻¹' {classifyingSpaceBasepoint G} ≃ G ⧸ S :=
  subgroupClassifyingSpaceFiberEquiv S (universalGSpaceBasepoint G)
    (classifyingSpaceProj_universalGSpaceBasepoint G)

/-- The inverse of `TauCeti.subgroupClassifyingSpaceBaseFiberEquiv` sends the coset `gS` to the
`S`-orbit of `g⁻¹ • universalGSpaceBasepoint G`. -/
@[simp] theorem subgroupClassifyingSpaceBaseFiberEquiv_symm_mk (g : G) :
    ((subgroupClassifyingSpaceBaseFiberEquiv S).symm (QuotientGroup.mk g) :
      subgroupClassifyingSpace S) =
      subgroupClassifyingSpaceProj S (g⁻¹ • universalGSpaceBasepoint G) := rfl

/-- `TauCeti.subgroupClassifyingSpaceBaseFiberEquiv` sends the base point of `EG / S` to the
trivial coset `1S`. -/
@[simp] theorem subgroupClassifyingSpaceBaseFiberEquiv_basepoint :
    subgroupClassifyingSpaceBaseFiberEquiv S ⟨subgroupClassifyingSpaceBasepoint S,
      subgroupClassifyingSpaceToClassifyingSpace_basepoint S⟩ = QuotientGroup.mk (1 : G) :=
  (subgroupClassifyingSpaceBaseFiberEquiv S).symm.injective <| by
    rw [Equiv.symm_apply_apply]; apply Subtype.ext
    rw [subgroupClassifyingSpaceBaseFiberEquiv_symm_mk, inv_one, one_smul,
      subgroupClassifyingSpaceProj_universalGSpaceBasepoint]

/-- **Every fiber of `subgroupClassifyingSpaceToClassifyingSpace S` has `Nat.card = S.index`.** -/
theorem natCard_fiber_subgroupClassifyingSpaceToClassifyingSpace (b : classifyingSpace G) :
    Nat.card ↥(subgroupClassifyingSpaceToClassifyingSpace S ⁻¹' {b}) = S.index := by
  obtain ⟨e, he⟩ := classifyingSpaceProj_surjective G b
  rw [Nat.card_congr (subgroupClassifyingSpaceFiberEquiv S e he), Subgroup.index_eq_card]

/-- Every fiber of `TauCeti.subgroupClassifyingSpaceToClassifyingSpace S` has `Set.ncard` equal
to `S.index`. -/
@[simp] theorem ncard_fiber_subgroupClassifyingSpaceToClassifyingSpace (b : classifyingSpace G) :
    (subgroupClassifyingSpaceToClassifyingSpace S ⁻¹' {b}).ncard = S.index := by
  rw [← Nat.card_coe_set_eq, natCard_fiber_subgroupClassifyingSpaceToClassifyingSpace]

/-- **Deck group of `subgroupClassifyingSpaceToClassifyingSpace S`:** isomorphic to `N_G(S) ⧸ S`. -/
def subgroupClassifyingSpaceDeckMulEquiv :
    deck (subgroupClassifyingSpaceToClassifyingSpace S) ≃*
      Subgroup.normalizer (S : Set G) ⧸ S.subgroupOf (Subgroup.normalizer (S : Set G)) :=
  (IsQuotientCoveringMap.normalizerQuotientDeckMulEquiv
    (isQuotientCoveringMap_classifyingSpaceProj G)
    (isQuotientCoveringMap_subgroupClassifyingSpaceProj S)
    (funext (subgroupClassifyingSpaceToClassifyingSpace_proj S))
    (isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace S)).symm

/-- The inverse of `TauCeti.subgroupClassifyingSpaceDeckMulEquiv` sends the coset of `γ ∈ N_G(S)`
to the deck transformation induced by left translation by `γ`. -/
@[simp] theorem subgroupClassifyingSpaceDeckMulEquiv_symm_mk_apply
    (γ : Subgroup.normalizer (S : Set G)) (x : universalGSpace G) :
    ((subgroupClassifyingSpaceDeckMulEquiv S).symm (QuotientGroup.mk γ)).1
        (subgroupClassifyingSpaceProj S x) = subgroupClassifyingSpaceProj S ((γ : G) • x) := by
  rw [subgroupClassifyingSpaceDeckMulEquiv, MulEquiv.symm_symm,
    IsQuotientCoveringMap.normalizerQuotientDeckMulEquiv_mk,
    IsQuotientCoveringMap.normalizerDeckHom_apply]

/-- **For normal `S ◁ G`, the deck group of `r_S` is canonically isomorphic to `G ⧸ S`.** -/
def subgroupClassifyingSpaceDeckMulEquivOfNormal [S.Normal] :
    deck (subgroupClassifyingSpaceToClassifyingSpace S) ≃* G ⧸ S :=
  (IsQuotientCoveringMap.quotientDeckMulEquivOfNormal
    (isQuotientCoveringMap_classifyingSpaceProj G)
    (isQuotientCoveringMap_subgroupClassifyingSpaceProj S)
    (funext (subgroupClassifyingSpaceToClassifyingSpace_proj S))
    (isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace S)).symm

/-- The inverse of `TauCeti.subgroupClassifyingSpaceDeckMulEquivOfNormal` sends the coset `gS` to
the deck transformation induced by left translation by `g`. -/
@[simp] theorem subgroupClassifyingSpaceDeckMulEquivOfNormal_symm_mk_apply [S.Normal]
    (g : G) (x : universalGSpace G) :
    ((subgroupClassifyingSpaceDeckMulEquivOfNormal S).symm (QuotientGroup.mk g)).1
        (subgroupClassifyingSpaceProj S x) = subgroupClassifyingSpaceProj S (g • x) := by
  rw [subgroupClassifyingSpaceDeckMulEquivOfNormal, MulEquiv.symm_symm,
    IsQuotientCoveringMap.quotientDeckMulEquivOfNormal_mk,
    IsQuotientCoveringMap.deckHomOfNormal_apply]

/-- **Canonical `G ⧸ S`-action on `subgroupClassifyingSpace S` when `S` is normal in `G`.** -/
instance instMulActionQuotientSubgroupClassifyingSpace [S.Normal] :
    MulAction (G ⧸ S) (subgroupClassifyingSpace S) :=
  inferInstanceAs (MulAction (G ⧸ S) (MulAction.orbitRel.Quotient S (universalGSpace G)))

/-- For normal `S ◁ G`, the coset `gS` acts on `subgroupClassifyingSpaceProj S x` by left
translation by `g`. -/
@[simp, grind =] theorem quotientMk_smul_subgroupClassifyingSpaceProj [S.Normal] (g : G) (x) :
    (QuotientGroup.mk g : G ⧸ S) • subgroupClassifyingSpaceProj S x =
      subgroupClassifyingSpaceProj S (g • x) := rfl

/-- **For normal `S ◁ G`, `r_S` is a quotient covering map for `G ⧸ S`.** -/
theorem isQuotientCoveringMap_subgroupClassifyingSpaceToClassifyingSpace [S.Normal] :
    IsQuotientCoveringMap (subgroupClassifyingSpaceToClassifyingSpace S) (G ⧸ S) := by
  have hreg : Deck.IsRegular (subgroupClassifyingSpaceToClassifyingSpace S) :=
    Deck.isRegular_iff_exists_apply_eq.mpr
      ⟨subgroupClassifyingSpaceToClassifyingSpace_surjective S, fun {y₁ y₂} hy ↦ by
        obtain ⟨e₁, rfl⟩ := subgroupClassifyingSpaceProj_surjective S y₁
        obtain ⟨e₂, rfl⟩ := subgroupClassifyingSpaceProj_surjective S y₂
        obtain ⟨g, rfl⟩ := classifyingSpaceProj_eq_iff.mp hy.symm
        exact ⟨(subgroupClassifyingSpaceDeckMulEquivOfNormal S).symm (QuotientGroup.mk g),
          subgroupClassifyingSpaceDeckMulEquivOfNormal_symm_mk_apply S g e₁⟩⟩
  refine (hreg.isQuotientCoveringMap (isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace S
    )).of_smul_eq (subgroupClassifyingSpaceDeckMulEquivOfNormal S) fun {d} {y} ↦ ?_
  obtain ⟨e, rfl⟩ := subgroupClassifyingSpaceProj_surjective S y
  obtain ⟨q, rfl⟩ := (subgroupClassifyingSpaceDeckMulEquivOfNormal S).symm.surjective d
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [MulEquiv.apply_symm_apply, quotientMk_smul_subgroupClassifyingSpaceProj]
  exact (subgroupClassifyingSpaceDeckMulEquivOfNormal_symm_mk_apply S g e).symm
end CoveringAndHomotopy

/-! ### Part 3: Finite-Index Geometric Singular Transfer vs. Algebraic Group Homology Transfer -/

section TransferHelpers
variable {G : Type u} [Group G] (S : Subgroup G) (k : Type u) [CommRing k]
private lemma indVMk_coinvariantsTensor_smul (B : Rep.{u} k G) (g : G) (a : k) (c : B) :
    Rep.coinvariantsTensorMk (Rep.ind.{u, u, u, u} S.subtype
      (Rep.res S.subtype (Rep.trivial k G k))) B
      (Representation.IndV.mk S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ g a) c =
    Rep.coinvariantsTensorMk (Rep.ind.{u, u, u, u} S.subtype
      (Rep.res S.subtype (Rep.trivial k G k))) B
      (Representation.IndV.mk S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ 1 a)
      (B.ρ g c) := by
  have hmk : Representation.IndV.mk S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ g a =
      (Representation.ind S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ g⁻¹)
        (Representation.IndV.mk S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ 1 a) := by
    rw [Representation.ind_mk, one_mul, inv_inv]
  have hc : c = B.ρ g⁻¹ (B.ρ g c) := by
    change c = (B.ρ g⁻¹ * B.ρ g) c; rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [Rep.coinvariantsTensorMk_apply, Rep.coinvariantsTensorMk_apply, hmk]
  conv_lhs => rw [hc]
  exact Representation.Coinvariants.mk_self_apply
    ((Representation.ind S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ).tprod B.ρ) g⁻¹
    (Representation.IndV.mk S.subtype (Rep.res S.subtype (Rep.trivial k G k)).ρ 1 a ⊗ₜ[k] B.ρ g c)

private lemma quotient_alg_naturality (n : ℕ)
    {E BG : TopCat.{u}} {pG : E ⟶ BG} [MulAction G E] [ContractibleSpace E]
    (hG : IsQuotientCoveringMap pG G) {N : Rep.{u} k G} (η : Rep.trivial k G k ⟶ N) :
    let _ := Classical.decEq G; have := hG.toContinuousConstSMul; have := hG.isCancelSMul
    (hG.singularHomologyIsoGroupHomology k n).hom ≫ (groupHomology.map (MonoidHom.id G) η n ≫
      (groupHomologyIso N n (singularChainsResolution k E G)).hom) =
      HomologicalComplex.homologyMap ((hG.singularChainsRepCoinvariantsTensorIso k).inv ≫
        (MonoidHom.id G).coinvariantsTensorChainMap (B := N) η (singularChainsRepResMap k
          (E := E) (F := E) (φ := MonoidHom.id G) (𝟙 E) (fun _ _ ↦ rfl))) n := by
  have := hG.toContinuousConstSMul; have := hG.isCancelSMul; let _ := Classical.decEq G
  let P_G := singularChainsResolution k E G
  let α := singularChainsRepResMap k (E := E) (F := E) (φ := MonoidHom.id G) (𝟙 E) (fun _ _ ↦ rfl)
  have hnat := (MonoidHom.id G).groupHomologyIso_hom_naturality (B := N) η P_G P_G α
    (singularChainsRepResMap_f_zero_comp_augmentation k (E := E) (F := E) (φ := MonoidHom.id G)
      (𝟙 E) (fun _ _ ↦ rfl)) n
  exact (congrArg ((hG.singularHomologyIsoGroupHomology k n).hom ≫ ·) hnat).trans <|
    (congrArg (· ≫ _) (IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_eq hG k n)).trans
    <| (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
      (HomologicalComplex.homologyMap_comp _ _ n).symm

private lemma quotient_shapiro_naturality (n : ℕ)
    {E B : TopCat.{u}} {q : E ⟶ B} [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E]
    [ContractibleSpace E] (hS : IsQuotientCoveringMap q S)
    {N : Rep.{u} k G} (u : Rep.trivial k S k ⟶ Rep.res S.subtype N) :
    let _ := Classical.decEq G; have := hS.toContinuousConstSMul
    (hS.singularHomologyIsoGroupHomology k n).hom ≫ (groupHomology.map S.subtype u n ≫
      (groupHomologyIso N n (singularChainsResolution k E G)).hom) =
      HomologicalComplex.homologyMap ((hS.singularChainsRepCoinvariantsTensorIso k).inv ≫
        S.subtype.coinvariantsTensorChainMap u (singularChainsRepResMap k
          (E := E) (F := E) (φ := S.subtype) (𝟙 E) (fun _ _ ↦ rfl))) n := by
  have := hS.toContinuousConstSMul; have := hS.isCancelSMul
  let _ := Classical.decEq G; let _ := Classical.decEq S
  let α := singularChainsRepResMap k (E := E) (F := E) (φ := S.subtype) (𝟙 E) (fun _ _ ↦ rfl)
  have hnat := S.subtype.groupHomologyIso_hom_naturality u
    (singularChainsResolution k E S) (singularChainsResolution k E G) α
    (singularChainsRepResMap_f_zero_comp_augmentation k (E := E) (F := E) (φ := S.subtype)
      (𝟙 E) (fun _ _ ↦ rfl)) n
  exact (congrArg ((hS.singularHomologyIsoGroupHomology k n).hom ≫ ·) hnat).trans <|
    (congrArg (· ≫ _) (IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_eq hS k n)).trans
    <| (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
      (HomologicalComplex.homologyMap_comp _ _ n).symm
end TransferHelpers

section FiniteFiber
variable {G : Type u} [Group G] (S : Subgroup G) [S.FiniteIndex]
/-- When `S` has finite index in `G`, every fiber of `r_S` is finite. -/
theorem finite_fiber_subgroupClassifyingSpaceToClassifyingSpace (b : classifyingSpace G) :
    Finite ↥(subgroupClassifyingSpaceToClassifyingSpace S ⁻¹' {b}) := by
  obtain ⟨e, he⟩ := classifyingSpaceProj_surjective G b
  have := Subgroup.fintypeQuotientOfFiniteIndex (H := S)
  exact Finite.of_equiv (G ⧸ S) (subgroupClassifyingSpaceFiberEquiv S e he).symm
end FiniteFiber

section GeometricTransfer
variable (k : Type u) [CommRing k] {G : Type u} [Group G] (S : Subgroup G) [S.FiniteIndex]
/-- Chain-level singular covering transfer on `subgroupClassifyingSpace S`. -/
def subgroupClassifyingSpaceChainTransfer :
    (singularChains k).obj (TopCat.of (classifyingSpace G)) ⟶
      (singularChains k).obj (TopCat.of (subgroupClassifyingSpace S)) :=
  (isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace S).singularTransfer
    (p := TopCat.ofHom (subgroupClassifyingSpaceToClassifyingSpace S))
    (finite_fiber_subgroupClassifyingSpaceToClassifyingSpace S) (ModuleCat.of k k)

/-- **Geometric singular homology transfer `Hₙ(BG; k) ⟶ Hₙ(BS; k)`** for finite-index `S ≤ G`. -/
def classifyingSpaceTransfer (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n ⟶
      ((singularChains k).obj (TopCat.of (classifyingSpace S))).homology n :=
  HomologicalComplex.homologyMap (subgroupClassifyingSpaceChainTransfer k S) n ≫
    (classifyingSpaceSubgroupSingularHomologyIso S k n).inv

/-- Defining expression for `TauCeti.classifyingSpaceTransfer`. -/
theorem classifyingSpaceTransfer_def (n : ℕ) :
    classifyingSpaceTransfer k S n =
      HomologicalComplex.homologyMap (subgroupClassifyingSpaceChainTransfer k S) n ≫
        (classifyingSpaceSubgroupSingularHomologyIso S k n).inv := rfl

/-- Pushing `classifyingSpaceTransfer k S n` forward along `c_S` recovers the covering transfer. -/
@[reassoc] theorem classifyingSpaceTransfer_comp_subgroupHomologyMap (n : ℕ) :
    classifyingSpaceTransfer k S n ≫ HomologicalComplex.homologyMap
      ((singularChains k).map (TopCat.ofHom (classifyingSpaceToSubgroupClassifyingSpace S))) n =
      HomologicalComplex.homologyMap (subgroupClassifyingSpaceChainTransfer k S) n := by
  let iso := classifyingSpaceSubgroupSingularHomologyIso S k n
  rw [← classifyingSpaceSubgroupSingularHomologyIso_hom]
  exact (Category.assoc _ iso.inv iso.hom).trans <|
    (congrArg (_ ≫ ·) iso.inv_hom_id).trans (Category.comp_id _)

/-- **Corestriction after geometric transfer is multiplication by `[G : S]`.** -/
@[reassoc] theorem classifyingSpaceTransfer_comp_homologyMap (n : ℕ) :
    classifyingSpaceTransfer k S n ≫ HomologicalComplex.homologyMap
      ((singularChains k).map (TopCat.ofHom S.subtype.classifyingSpaceMap)) n = S.index • 𝟙 _ := by
  rw [← subgroupClassifyingSpaceToClassifyingSpace_comp S, TopCat.ofHom_comp, Functor.map_comp,
    HomologicalComplex.homologyMap_comp, classifyingSpaceTransfer_comp_subgroupHomologyMap_assoc]
  exact (isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace S
    ).homologyMap_singularTransfer_comp_homologyMap
    (p := TopCat.ofHom (subgroupClassifyingSpaceToClassifyingSpace S))
    (finite_fiber_subgroupClassifyingSpaceToClassifyingSpace S) (ModuleCat.of k k)
    (natCard_fiber_subgroupClassifyingSpaceToClassifyingSpace S) n

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private lemma subgroupCover_indUnit_coinvariants_eval
    [DecidableRel (QuotientGroup.rightRel S)] (n : ℕ) (a : k)
    (τ : (TopCat.toSSet.obj (TopCat.of (universalGSpace G))) _⦋n⦌) :
    let E : TopCat.{u} := TopCat.of (universalGSpace G)
    let M := Rep.trivial k G k; let indM := Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype M)
    let η : M ⟶ indM := (Rep.resIndAdjunction.{u, u, u} k S).unit.app M
    let αG := singularChainsRepResMap k (E := E) (F := E) (φ := MonoidHom.id G) (𝟙 E)
      (fun _ _ ↦ rfl)
    let repEG := Rep.of (singularChainsRepresentation k E G n)
    (((MonoidHom.id G).coinvariantsTensorChainMap (B := indM) η αG).f n).hom
        (Rep.coinvariantsTensorMk M repEG a (simplexChain τ 1)) =
      ∑ q : Quotient (QuotientGroup.rightRel S), Rep.coinvariantsTensorMk indM repEG
        (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1 a)
        (simplexChain (q.out • τ) 1) := by
  let E : TopCat.{u} := TopCat.of (universalGSpace G)
  let M := Rep.trivial k G k; let indM := Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype M)
  let η : M ⟶ indM := (Rep.resIndAdjunction.{u, u, u} k S).unit.app M
  let αG := singularChainsRepResMap k (E := E) (F := E) (φ := MonoidHom.id G) (𝟙 E) (fun _ _ ↦ rfl)
  let repEG := Rep.of (singularChainsRepresentation k E G n)
  have hαG : (αG.f n).hom (simplexChain τ 1) = simplexChain τ 1 :=
    (singularChainsRepResMap_f_hom_apply k (E := E) (F := E) (φ := MonoidHom.id G)
      (𝟙 E) (fun _ _ ↦ rfl) n (simplexChain τ 1)).trans <| by
      rw [(singularChains k).map_id, HomologicalComplex.id_f, ModuleCat.id_apply]
  have hcmk : (((MonoidHom.id G).coinvariantsTensorChainMap (B := indM) η αG).f n).hom
      (Rep.coinvariantsTensorMk M repEG a (simplexChain τ 1)) =
      Rep.coinvariantsTensorMk indM repEG (η.hom a) (simplexChain τ 1) :=
    ((MonoidHom.id G).coinvariantsTensorChainMap_f_mk (B := indM) η αG n a
      (simplexChain τ 1)).trans (congrArg _ hαG)
  have hη : η.hom a = ∑ q : Quotient (QuotientGroup.rightRel S),
      Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ q.out a := by
    have hη_def : η = (Rep.resCoindAdjunction k S.subtype).unit.app M ≫
        (Rep.indCoindIso.{u} (Rep.res S.subtype M)).inv :=
      Rep.resIndAdjunction_unit_app.{u, u, u} M
    have hci : ((Rep.indCoindIso.{u} (Rep.res S.subtype M)).inv).hom
        (((Rep.resCoindAdjunction k S.subtype).unit.app M).hom a) = Rep.coindToInd
        (Rep.res S.subtype M) (((Rep.resCoindAdjunction k S.subtype).unit.app M).hom a) :=
      LinearMap.congr_fun (Rep.indCoindIso_inv_hom_toLinearMap.{u} _) _
    rw [hη_def, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hci,
      Rep.coindToInd_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  dsimp only; rw [hcmk, hη, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun q _ ↦
    (indVMk_coinvariantsTensor_smul S k repEG q.out a (simplexChain τ 1)).trans
      (congrArg _ (singularChainsRepresentation_simplexChain q.out τ 1))

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private lemma subgroupCoverChainTransfer_coinvariants_bridge
    [DecidableRel (QuotientGroup.rightRel S)] :
    let E : TopCat.{u} := TopCat.of (universalGSpace G)
    let pG : E ⟶ TopCat.of (classifyingSpace G) := TopCat.ofHom
      ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
    let qS : E ⟶ TopCat.of (subgroupClassifyingSpace S) := TopCat.ofHom
      ⟨subgroupClassifyingSpaceProj S, continuous_subgroupClassifyingSpaceProj S⟩
    let hG := isQuotientCoveringMap_classifyingSpaceProj G
    let hS := isQuotientCoveringMap_subgroupClassifyingSpaceProj S; have := hS.toContinuousConstSMul
    let M := Rep.trivial k G k; let indM := Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype M)
    let η : M ⟶ indM := (Rep.resIndAdjunction.{u, u, u} k S).unit.app M
    let u := (Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype M)
    let αS := singularChainsRepResMap k (E := E) (F := E) (φ := S.subtype) (𝟙 E) (fun _ _ ↦ rfl)
    let αG := singularChainsRepResMap k (E := E) (F := E) (φ := MonoidHom.id G) (𝟙 E)
      (fun _ _ ↦ rfl)
    subgroupClassifyingSpaceChainTransfer k S ≫
      (hS.singularChainsRepCoinvariantsTensorIso (p := qS) k).inv ≫
        S.subtype.coinvariantsTensorChainMap u αS =
    (hG.singularChainsRepCoinvariantsTensorIso (p := pG) k).inv ≫
      (MonoidHom.id G).coinvariantsTensorChainMap (B := indM) η αG := by
  classical
  let E : TopCat.{u} := TopCat.of (universalGSpace G)
  let BG : TopCat.{u} := TopCat.of (classifyingSpace G)
  let ES : TopCat.{u} := TopCat.of (subgroupClassifyingSpace S)
  let pG : E ⟶ BG := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let qS : E ⟶ ES := TopCat.ofHom ⟨subgroupClassifyingSpaceProj S,
    continuous_subgroupClassifyingSpaceProj S⟩
  let r : ES ⟶ BG := TopCat.ofHom (subgroupClassifyingSpaceToClassifyingSpace S)
  let hG := isQuotientCoveringMap_classifyingSpaceProj G
  let hS := isQuotientCoveringMap_subgroupClassifyingSpaceProj S; have := hS.toContinuousConstSMul
  let M := Rep.trivial k G k; let indM := Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype M)
  let u : Rep.trivial k S k ⟶ Rep.res S.subtype indM :=
    (Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype M)
  let αS := singularChainsRepResMap k (E := E) (F := E) (φ := S.subtype) (𝟙 E) (fun _ _ ↦ rfl)
  let hr := isCoveringMap_subgroupClassifyingSpaceToClassifyingSpace S
  let hfin := finite_fiber_subgroupClassifyingSpaceToClassifyingSpace S
  let t := subgroupClassifyingSpaceChainTransfer k S
  apply (cancel_epi (hG.singularChainsRepCoinvariantsTensorIso (p := pG) k).hom).1
  rw [← Category.assoc (hG.singularChainsRepCoinvariantsTensorIso (p := pG) k).hom
    (hG.singularChainsRepCoinvariantsTensorIso (p := pG) k).inv, Iso.hom_inv_id, Category.id_comp]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ Rep.coinvariantsTensor_hom_ext
    (LinearMap.ext fun (a : k) ↦
      singularChains_linearMap_ext fun (τ : (TopCat.toSSet.obj E) _⦋n⦌) ↦ ?_)
  let repEG := Rep.of (singularChainsRepresentation k E G n)
  have hr_eq : qS ≫ r = pG :=
    ConcreteCategory.hom_ext _ _ (subgroupClassifyingSpaceToClassifyingSpace_proj S)
  let σ : (TopCat.toSSet.obj BG) _⦋n⦌ := (TopCat.toSSet.map pG).app _ τ
  have hG_eval : ((hG.singularChainsRepCoinvariantsTensorIso (p := pG) k).hom.f n).hom
      (Rep.coinvariantsTensorMk M repEG a (simplexChain τ 1)) = a • simplexChain σ 1 := by
    rw [IsQuotientCoveringMap.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk,
      singularChains_map_f_simplexChain]
  have htr_eval : (t.f n).hom (simplexChain σ 1) =
      ∑ σ' ∈ (hr.finite_preimage_singleton_toSSet_map_app (p := r) hfin σ).toFinset,
        simplexChain σ' 1 := by
    have h := congrArg (fun f ↦ f.hom (1 : k))
      (hr.ιChainComplex_singularTransfer_f (p := r) hfin (ModuleCat.of k k) σ)
    rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at h
  have hS_inv_eval (τ' : (TopCat.toSSet.obj E) _⦋n⦌) :
      ((S.subtype.coinvariantsTensorChainMap u αS).f n).hom
        (((hS.singularChainsRepCoinvariantsTensorIso (p := qS) k).inv.f n).hom
          (simplexChain ((TopCat.toSSet.map qS).app _ τ') 1)) =
      Rep.coinvariantsTensorMk indM repEG
        (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1 (1 : k))
        (simplexChain τ' 1) := by
    let xS := Rep.coinvariantsTensorMk (Rep.trivial k S k)
      (Rep.of (singularChainsRepresentation k E S n)) 1 (simplexChain τ' 1)
    have hqS_hom : ((hS.singularChainsRepCoinvariantsTensorIso (p := qS) k).hom.f n).hom xS =
        simplexChain ((TopCat.toSSet.map qS).app _ τ') 1 := by
      rw [IsQuotientCoveringMap.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk,
        one_smul, singularChains_map_f_simplexChain]
    have hqS_inv : (((hS.singularChainsRepCoinvariantsTensorIso (p := qS) k).inv.f n).hom)
        (simplexChain ((TopCat.toSSet.map qS).app _ τ') 1) = xS := by
      rw [← hqS_hom]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((HomologicalComplex.Hom.isoApp (hS.singularChainsRepCoinvariantsTensorIso (p := qS) k)
          n).hom_inv_id)) xS
    have hα : (αS.f n).hom (simplexChain τ' 1) = simplexChain τ' 1 :=
      (singularChainsRepResMap_f_hom_apply k (E := E) (F := E) (φ := S.subtype) (𝟙 E)
        (fun _ _ ↦ rfl) n (simplexChain τ' 1)).trans <| by
        rw [(singularChains k).map_id, HomologicalComplex.id_f, ModuleCat.id_apply]
    rw [hqS_inv]
    exact (S.subtype.coinvariantsTensorChainMap_f_mk u αS n (1 : k) (simplexChain τ' 1)).trans
      (by rw [show u.hom (1 : k) = Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1
        (1 : k) from rfl, hα]; rfl)
  let x₀ : SimplexCategory.toTop.{u}.obj ⦋n⦌ := SimplexCategory.toTopInitialVertex _
  have hbij := hr.bijOn_simplexMap_apply (p := r) σ x₀
  let φ_lift (q : Quotient (QuotientGroup.rightRel S)) : (TopCat.toSSet.obj ES) _⦋n⦌ :=
    (TopCat.toSSet.map qS).app _ (q.out • τ)
  have hφ_pre (q : Quotient (QuotientGroup.rightRel S)) :
      φ_lift q ∈ (TopCat.toSSet.map r).app _ ⁻¹' {σ} := by
    rw [mem_preimage, mem_singleton_iff]
    change ((TopCat.toSSet.map qS ≫ TopCat.toSSet.map r).app _) (q.out • τ) = σ
    rw [← Functor.map_comp, hr_eq]; exact (hG.toSSet_map_app_eq_iff (q.out • τ) τ).2 ⟨q.out, rfl⟩
  have hφ_eval (g : G) : simplexMap ((TopCat.toSSet.map qS).app _ (g • τ)) x₀ =
      subgroupClassifyingSpaceProj S (g • simplexMap τ x₀) := by
    rw [simplexMap_app, ContinuousMap.comp_apply, toSSetObj_smul_def, simplexMap_app]; rfl
  have hsum_eq :
      (∑ σ' ∈ (hr.finite_preimage_singleton_toSSet_map_app (p := r) hfin σ).toFinset,
        (((S.subtype.coinvariantsTensorChainMap u αS).f n).hom
          (((hS.singularChainsRepCoinvariantsTensorIso (p := qS) k).inv.f n).hom
            (simplexChain σ' 1)) : (((Rep.coinvariantsTensor k G).obj indM).obj repEG))) =
      ∑ q : Quotient (QuotientGroup.rightRel S), Rep.coinvariantsTensorMk indM repEG
        (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1 (1 : k))
        (simplexChain (q.out • τ) 1) := by
    symm
    refine Finset.sum_nbij φ_lift (fun q _ ↦ (Set.Finite.mem_toFinset _).mpr (hφ_pre q))
      (fun q₁ _ q₂ _ hq ↦ ?_) (fun σ' hσ' ↦ ?_) (fun q _ ↦ (hS_inv_eval (q.out • τ)).symm)
    · have heval := congrArg (fun ω ↦ simplexMap ω x₀) hq; rw [hφ_eval, hφ_eval] at heval
      obtain ⟨s, hs⟩ := subgroupClassifyingSpaceProj_eq_iff.mp heval
      have hg : (s : G) * q₂.out = q₁.out := IsCancelSMul.right_cancel _ _
        (simplexMap τ x₀ : universalGSpace G) (by rw [mul_smul]; exact hs)
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
        rw [← hg, mul_inv_rev, mul_inv_cancel_left]; exact S.inv_mem s.2
    · have hσ'_pre : σ' ∈ (TopCat.toSSet.map r).app _ ⁻¹' {σ} := (Set.Finite.mem_toFinset _).mp hσ'
      have hy : subgroupClassifyingSpaceToClassifyingSpace S (simplexMap σ' x₀) =
          simplexMap σ x₀ := hbij.mapsTo hσ'_pre
      obtain ⟨e', he'⟩ := subgroupClassifyingSpaceProj_surjective S (simplexMap σ' x₀)
      rw [← he', subgroupClassifyingSpaceToClassifyingSpace_proj S] at hy
      obtain ⟨g, hg⟩ := classifyingSpaceProj_eq_iff.mp (hy.trans (by rw [simplexMap_app]; rfl))
      let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk _ g
      let s : S := ⟨(g * q.out⁻¹)⁻¹, S.inv_mem
        (QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q)))⟩
      refine ⟨q, Finset.mem_univ q, hbij.injOn (hφ_pre q) hσ'_pre ?_⟩; dsimp only [φ_lift]
      rw [hφ_eval, show q.out = (s : G) * g by simp [s], mul_smul,
        show g • (simplexMap τ x₀ : universalGSpace G) = e' from hg,
        subgroupClassifyingSpaceProj_coe_smul, he']
  have hsmul_sum :
      (a • ∑ q : Quotient (QuotientGroup.rightRel S), Rep.coinvariantsTensorMk indM repEG
        (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1 (1 : k))
        (simplexChain (q.out • τ) 1) : (((Rep.coinvariantsTensor k G).obj indM).obj repEG)) =
      ∑ q : Quotient (QuotientGroup.rightRel S), Rep.coinvariantsTensorMk indM repEG
        (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1 a)
        (simplexChain (q.out • τ) 1) := by
    rw [@Finset.smul_sum _ (((Rep.coinvariantsTensor k G).obj indM).obj repEG)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← LinearMap.map_smul₂ (Rep.coinvariantsTensorMk indM repEG),
      ← LinearMap.map_smul (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ 1),
      smul_eq_mul, mul_one]
  refine (show (((S.subtype.coinvariantsTensorChainMap u αS).f n).hom
      (((hS.singularChainsRepCoinvariantsTensorIso (p := qS) k).inv.f n).hom
        ((t.f n).hom (((hG.singularChainsRepCoinvariantsTensorIso (p := pG) k).hom.f n).hom
          (Rep.coinvariantsTensorMk M repEG a (simplexChain τ 1))))) :
      (((Rep.coinvariantsTensor k G).obj indM).obj repEG)) = _ by
    rw [hG_eval, map_smul, htr_eval, map_smul, map_sum, map_smul, map_sum]
    exact (congrArg (fun z : (((Rep.coinvariantsTensor k G).obj indM).obj repEG) ↦ a • z)
      hsum_eq).trans hsmul_sum).trans (subgroupCover_indUnit_coinvariants_eval k S n a τ).symm

/-- **Geometric singular transfer coincides with algebraic group-homology transfer.** -/
@[reassoc] theorem classifyingSpaceTransfer_comp_singularHomologyIsoGroupHomology_hom (n : ℕ) :
    classifyingSpaceTransfer k S n ≫
      (classifyingSpaceSingularHomologyIsoGroupHomology k S n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom ≫
        TauCeti.groupHomology.transfer (Rep.trivial k G k) S n := by
  classical
  let E : TopCat.{u} := TopCat.of (universalGSpace G)
  let BG : TopCat.{u} := TopCat.of (classifyingSpace G)
  let ES : TopCat.{u} := TopCat.of (subgroupClassifyingSpace S)
  let pG : E ⟶ BG := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let qS : E ⟶ ES := TopCat.ofHom ⟨subgroupClassifyingSpaceProj S,
    continuous_subgroupClassifyingSpaceProj S⟩
  let hG := isQuotientCoveringMap_classifyingSpaceProj G
  let hS := isQuotientCoveringMap_subgroupClassifyingSpaceProj S; have := hS.toContinuousConstSMul
  let t := subgroupClassifyingSpaceChainTransfer k S
  have hcS : HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom (classifyingSpaceToSubgroupClassifyingSpace S))) n ≫
      (hS.singularHomologyIsoGroupHomology (p := qS) k n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomology k S n).hom := by
    have h := IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_naturality
      (E := TopCat.of (universalGSpace S))
      (p := TopCat.ofHom ⟨classifyingSpaceProj S, continuous_classifyingSpaceProj S⟩)
      (isQuotientCoveringMap_classifyingSpaceProj S) k (F := E) (q := qS) hS (φ := MonoidHom.id S)
      (TopCat.ofHom S.subtype.universalGSpaceMap) (fun s x ↦ S.subtype.universalGSpaceMap_smul s x)
      (TopCat.ofHom (classifyingSpaceToSubgroupClassifyingSpace S))
      (ConcreteCategory.hom_ext _ _ fun x ↦ classifyingSpaceToSubgroupClassifyingSpace_proj S x) n
    rwa [groupHomology.map_id, Category.comp_id] at h
  have h_step1 : classifyingSpaceTransfer k S n ≫
      (classifyingSpaceSingularHomologyIsoGroupHomology k S n).hom =
      HomologicalComplex.homologyMap t n ≫
        (hS.singularHomologyIsoGroupHomology (p := qS) k n).hom :=
    (congrArg (classifyingSpaceTransfer k S n ≫ ·) hcS.symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        congrArg (· ≫ (hS.singularHomologyIsoGroupHomology (p := qS) k n).hom)
          (classifyingSpaceTransfer_comp_subgroupHomologyMap k S n)
  let M : Rep k G := Rep.trivial k G k; let P_G := singularChainsResolution k E G
  let indM := Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype M)
  let η : M ⟶ indM := (Rep.resIndAdjunction.{u, u, u} k S).unit.app M
  let u : Rep.trivial k S k ⟶ Rep.res S.subtype indM :=
    (Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype M)
  let lhs : ((singularChains k).obj BG).homology n ⟶ groupHomology (Rep.res S.subtype M) n :=
    HomologicalComplex.homologyMap t n ≫ (hS.singularHomologyIsoGroupHomology (p := qS) k n).hom
  let rhs : ((singularChains k).obj BG).homology n ⟶ groupHomology M n :=
    (hG.singularHomologyIsoGroupHomology (p := pG) k n).hom
  have h1 : lhs ≫ (groupHomology.map S.subtype u n ≫ (groupHomologyIso indM n P_G).hom) =
      rhs ≫ (groupHomology.map (MonoidHom.id G) η n ≫ (groupHomologyIso indM n P_G).hom) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (HomologicalComplex.homologyMap t n ≫ ·)
        (quotient_shapiro_naturality S k n (q := qS) hS u)).trans <|
      (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
      (congrArg (HomologicalComplex.homologyMap · n)
        (subgroupCoverChainTransfer_coinvariants_bridge k S)).trans
        (quotient_alg_naturality k n (pG := pG) hG η).symm
  have h2 : lhs ≫ groupHomology.map S.subtype u n =
      rhs ≫ (_root_.groupHomology.functor k G n).map η :=
    (cancel_mono (groupHomologyIso indM n P_G).hom).1 <|
      (Category.assoc lhs _ _).trans (h1.trans (Category.assoc rhs _ _).symm)
  exact h_step1.trans <| (@cancel_mono _ _ _ _ _
    (_root_.groupHomology.indIso S (Rep.res S.subtype M) n).inv _ lhs
    (rhs ≫ TauCeti.groupHomology.transfer M S n)).mp <|
    (congrArg (lhs ≫ ·) (TauCeti.groupHomology.indIso_inv S (Rep.res S.subtype M) n)).trans <|
      h2.trans <| (congrArg (rhs ≫ ·) (TauCeti.groupHomology.transfer_comp_indIso_inv M S n).symm
        ).trans (Category.assoc rhs (TauCeti.groupHomology.transfer M S n) _).symm

/-- Inverse form of `classifyingSpaceTransfer_comp_singularHomologyIsoGroupHomology_hom`. -/
@[reassoc] theorem transfer_comp_classifyingSpaceSingularHomologyIsoGroupHomology_inv (n : ℕ) :
    TauCeti.groupHomology.transfer (Rep.trivial k G k) S n ≫
      (classifyingSpaceSingularHomologyIsoGroupHomology k S n).inv =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).inv ≫
        classifyingSpaceTransfer k S n := by
  let isoG := classifyingSpaceSingularHomologyIsoGroupHomology k G n
  let isoS : ((singularChains k).obj (TopCat.of (classifyingSpace S))).homology n ≅
      groupHomology (Rep.res S.subtype (Rep.trivial k G k)) n :=
    classifyingSpaceSingularHomologyIsoGroupHomology k S n
  refine (cancel_epi isoG.hom).1 <| (cancel_mono isoS.hom).1 <|
    (congrArg (isoG.hom ≫ ·) <| (Category.assoc _ isoS.inv isoS.hom).trans <|
      (congrArg (_ ≫ ·) isoS.inv_hom_id).trans (Category.comp_id _)).trans <|
    (classifyingSpaceTransfer_comp_singularHomologyIsoGroupHomology_hom k S n).symm.trans <|
    ((Category.assoc isoG.hom _ isoS.hom).symm.trans <|
      congrArg (· ≫ isoS.hom) (isoG.hom_inv_id_assoc (classifyingSpaceTransfer k S n))).symm
end GeometricTransfer

/-! ### Part 4: Domain-Authentic `[Nontrivial]` Separating Witnesses -/

/-- **Normal index-`2` alternating cover witness on `Equiv.Perm (Fin 3)`.** -/
theorem nontrivial_deck_subgroupClassifyingSpace_alternating_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsQuotientCoveringMap (subgroupClassifyingSpaceToClassifyingSpace (alternatingGroup (Fin 3)))
        (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ∧
      Nat.card ↥(subgroupClassifyingSpaceToClassifyingSpace (alternatingGroup (Fin 3)) ⁻¹'
        {classifyingSpaceBasepoint (Equiv.Perm (Fin 3))}) = 2 ∧
      Nat.card (deck (subgroupClassifyingSpaceToClassifyingSpace (alternatingGroup (Fin 3)))) = 2 ∧
      Nontrivial
        (deck (subgroupClassifyingSpaceToClassifyingSpace (alternatingGroup (Fin 3)))) := by
  have hidx : (alternatingGroup (Fin 3)).index = 2 := by
    have hmul := Subgroup.index_mul_card (alternatingGroup (Fin 3))
    rw [Nat.card_eq_fintype_card, show Fintype.card (alternatingGroup (Fin 3)) = 3 by decide,
      Nat.card_eq_fintype_card, show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide] at hmul; omega
  have heq := (subgroupClassifyingSpaceDeckMulEquivOfNormal (alternatingGroup (Fin 3))).toEquiv
  have : Nontrivial (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    ⟨QuotientGroup.mk 1, QuotientGroup.mk (Equiv.swap 0 1), fun h ↦ by
      have hm := QuotientGroup.eq.mp h; rw [Equiv.Perm.mem_alternatingGroup] at hm; revert hm
      decide⟩
  exact ⟨inferInstance, isQuotientCoveringMap_subgroupClassifyingSpaceToClassifyingSpace _,
    (natCard_fiber_subgroupClassifyingSpaceToClassifyingSpace _ _).trans hidx,
    (Nat.card_congr heq).trans ((Subgroup.index_eq_card _).symm.trans hidx),
    heq.symm.injective.nontrivial⟩

/-- The non-normal transposition subgroup `{1, swap 0 1}` of `Equiv.Perm (Fin 3)`. -/
def swapZeroOnePermFinThreeSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.closure {Equiv.swap 0 1}

private lemma mem_swapZeroOnePermFinThreeSubgroup_iff (g : Equiv.Perm (Fin 3)) :
    g ∈ swapZeroOnePermFinThreeSubgroup ↔ g = 1 ∨ g = Equiv.swap 0 1 := by
  refine ⟨Subgroup.closure_induction (fun x hx ↦ Or.inr (Set.mem_singleton_iff.mp hx))
    (Or.inl rfl) (fun x y _ _ hx hy ↦ by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide)
    (fun x _ hx ↦ by rcases hx with rfl | rfl <;> decide), ?_⟩
  rintro (rfl | rfl); · exact OneMemClass.one_mem _
  exact Subgroup.subset_closure (Set.mem_singleton _)

private lemma normalizer_swapZeroOnePermFinThreeSubgroup_eq_self :
    Subgroup.normalizer (swapZeroOnePermFinThreeSubgroup : Set (Equiv.Perm (Fin 3))) =
      swapZeroOnePermFinThreeSubgroup := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  have hconj := (Subgroup.mem_normalizer_iff.mp hg (Equiv.swap 0 1)).mp
    (Subgroup.subset_closure (Set.mem_singleton _))
  rw [mem_swapZeroOnePermFinThreeSubgroup_iff] at hconj ⊢; clear hg; revert g hconj; decide

/-- **Non-normal index-`3` transposition cover witness on `Equiv.Perm (Fin 3)`.** -/
theorem subsingleton_deck_subgroupClassifyingSpace_swapZeroOne_fin_three :
    ¬ swapZeroOnePermFinThreeSubgroup.Normal ∧
      Nat.card ↥(subgroupClassifyingSpaceToClassifyingSpace swapZeroOnePermFinThreeSubgroup ⁻¹'
        {classifyingSpaceBasepoint (Equiv.Perm (Fin 3))}) = 3 ∧
      Subsingleton
        (deck (subgroupClassifyingSpaceToClassifyingSpace swapZeroOnePermFinThreeSubgroup)) := by
  have hnot_norm : ¬ swapZeroOnePermFinThreeSubgroup.Normal := fun hN ↦ by
    have htop := normalizer_swapZeroOnePermFinThreeSubgroup_eq_self.symm.trans
      (Subgroup.normalizer_eq_top_iff.mpr hN)
    have hmem : Equiv.swap (0 : Fin 3) 2 ∈ swapZeroOnePermFinThreeSubgroup := htop ▸ trivial
    rw [mem_swapZeroOnePermFinThreeSubgroup_iff] at hmem; revert hmem; decide
  have hidx : swapZeroOnePermFinThreeSubgroup.index = 3 := by
    have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hcardS : Nat.card swapZeroOnePermFinThreeSubgroup = 2 := by
      classical
      rw [Nat.card_eq_fintype_card]
      have hc := congrArg Finset.card (show (Finset.univ : Finset swapZeroOnePermFinThreeSubgroup
          ).map (Function.Embedding.subtype _) = {1, Equiv.swap 0 1} by
        ext g; simp [mem_swapZeroOnePermFinThreeSubgroup_iff])
      rw [Finset.card_map, Finset.card_univ] at hc; exact hc.trans (by decide)
    have hmul := swapZeroOnePermFinThreeSubgroup.index_mul_card
    rw [hcardS, hcardG] at hmul; omega
  refine ⟨hnot_norm, (natCard_fiber_subgroupClassifyingSpaceToClassifyingSpace _ _).trans hidx,
    (subgroupClassifyingSpaceDeckMulEquiv _).toEquiv.subsingleton_congr.mpr
      ⟨Quotient.ind₂ fun a b ↦ QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <|
        normalizer_swapZeroOnePermFinThreeSubgroup_eq_self.le (a⁻¹ * b).2⟩⟩

end TauCeti
end
end
