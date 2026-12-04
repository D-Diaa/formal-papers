module

public import PaperLib.Analysis.SequenceSpace.JamesTree.SeqExtreme

import Mathlib.Data.List.OfFn

/-!
# Branch Isometries and Extreme Points on Branch Submodules of `JamesTree`

This module constructs bitwise XOR branch automorphisms on `DyadicTree` and linear isometric
equivalences between `SegmentJamesSpace` and the closed branch submodules
`JamesTree.branchSubmodule f` for arbitrary branches `f : ℕ → Bool`:

1. **Branch swap automorphisms (`DyadicTree.branchSwap`, `JamesTree.branchFlip`,
   `JamesTree.branchFlipEquiv`)**: order-preserving involutive automorphisms of `DyadicTree`
   mapping `DyadicTree.leftBranch` to `DyadicTree.branchOfSeq f`, and the induced continuous
   linear isometric involutions of `JamesTree`.
2. **Branch submodule isometries (`JamesTree.branchSubmoduleEquiv`,
   `JamesTree.l2Norm_eq_norm_of_mem_extremePoints_branchSubmodule`)**: linear isometric
   equivalences `SegmentJamesSpace ≃ₗᵢ[ℝ] JamesTree.branchSubmodule f` preserving coordinates
   and $\ell^2$ norm, yielding `y.1.l2Norm = ‖y.1‖` for every extreme point of the closed unit
   ball of `branchSubmodule f`.

## Main declarations

* `DyadicTree.branchSwap`, `DyadicTree.branchSwap_involutive`, `DyadicTree.branchSwap_le_iff`.
* `JamesTree.preBranchFlip`, `JamesTree.branchFlip`, `JamesTree.branchFlipEquiv`.
* `JamesTree.branchSubmoduleEquiv`, `JamesTree.l2Norm_branchSubmoduleEquiv`,
  `JamesTree.l2Norm_eq_norm_of_mem_extremePoints_branchSubmodule`.

## Source correspondence

* Self-contained isometric identification between `SegmentJamesSpace` and arbitrary branch
  subspaces of `JamesTree`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib

namespace DyadicTree

/-- Bitwise XOR automorphism of `DyadicTree` mapping the leftmost branch `leftBranch` onto the
branch `branchOfSeq f`. -/
def branchSwap (f : ℕ → Bool) (u : DyadicTree) : DyadicTree :=
  ⟨u.toList.mapIdx (fun i b ↦ Bool.xor b (f i))⟩

@[simp]
theorem depth_branchSwap (f : ℕ → Bool) (u : DyadicTree) :
    (branchSwap f u).depth = u.depth := by
  simp [depth_def, branchSwap]

theorem branchSwap_involutive (f : ℕ → Bool) : Function.Involutive (branchSwap f) := by
  intro u
  apply DyadicTree.ext
  apply List.ext_getElem
  · simp [branchSwap]
  · intro i hi₁ hi₂
    simp [branchSwap]

theorem branchSwap_injective (f : ℕ → Bool) : Function.Injective (branchSwap f) :=
  (branchSwap_involutive f).injective

@[simp]
theorem branchSwap_leftNode (f : ℕ → Bool) (n : ℕ) :
    branchSwap f (leftNode n) = branchNode f n := by
  apply DyadicTree.ext
  apply List.ext_getElem
  · simp [branchSwap, toList_leftNode, toList_branchNode]
  · intro i hi₁ hi₂
    simp [branchSwap, toList_leftNode, toList_branchNode]

@[simp]
theorem branchSwap_branchNode (f : ℕ → Bool) (n : ℕ) :
    branchSwap f (branchNode f n) = leftNode n := by
  rw [← branchSwap_leftNode f n, branchSwap_involutive f]

theorem branchSwap_le_iff (f : ℕ → Bool) {u v : DyadicTree} :
    branchSwap f u ≤ branchSwap f v ↔ u ≤ v := by
  rw [le_def, le_def, List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.ext_getElem?_iff]
  conv_rhs => rw [List.ext_getElem?_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [List.getElem?_take, branchSwap, List.length_mapIdx]
  by_cases hi : i < u.toList.length
  · simp only [hi, ↓reduceIte, List.getElem?_mapIdx]
    cases u.toList[i]? with
    | none => cases v.toList[i]? <;> simp
    | some a =>
      cases v.toList[i]? with
      | none => simp
      | some b =>
        simp only [Option.map_some, Option.some.injEq]
        cases a <;> cases b <;> cases f i <;> decide
  · simp [hi]

end DyadicTree

namespace JamesTree

private lemma mapDomain_branchSwap_apply (f : ℕ → Bool) (p : DyadicTree →₀ ℝ) (u : DyadicTree) :
    (p.mapDomain (DyadicTree.branchSwap f)) (DyadicTree.branchSwap f u) = p u :=
  Finsupp.mapDomain_apply' Set.univ p (Set.subset_univ _)
    (DyadicTree.branchSwap_injective f).injOn (Set.mem_univ u)

private lemma finsuppNormSq_mapDomain_branchSwap (f : ℕ → Bool) (g : DyadicTree →₀ ℝ) :
    finsuppNormSq (g.mapDomain (DyadicTree.branchSwap f)) = finsuppNormSq g := by
  classical
  have hle : ∀ p : DyadicTree →₀ ℝ,
      finsuppNormSq (p.mapDomain (DyadicTree.branchSwap f)) ≤ finsuppNormSq p := by
    intro p
    rw [finsuppNormSq_def]
    refine ciSup_le fun P ↦ ?_
    let Q : TreePartition :=
      { segments := (fun S : Set DyadicTree ↦ DyadicTree.branchSwap f '' S) '' P.segments
        isSegment_mem := by
          rintro T ⟨S, hS, rfl⟩
          refine ⟨?_, ?_⟩
          · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
            simpa only [DyadicTree.branchSwap_le_iff] using (P.isSegment_mem S hS).le_or_le hu hv
          · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w huw hwv
            refine ⟨DyadicTree.branchSwap f w, (P.isSegment_mem S hS).mem_of_le hu hv ?_ ?_,
              DyadicTree.branchSwap_involutive f w⟩
            · rwa [← DyadicTree.branchSwap_le_iff f, DyadicTree.branchSwap_involutive f]
            · rwa [← DyadicTree.branchSwap_le_iff f, DyadicTree.branchSwap_involutive f]
        nonempty_mem := by
          rintro T ⟨S, hS, rfl⟩
          exact (P.nonempty_mem S hS).image _
        pairwiseDisjoint := by
          rintro T₁ ⟨S₁, hS₁, rfl⟩ T₂ ⟨S₂, hS₂, rfl⟩ hne
          have hSne : S₁ ≠ S₂ := fun heq ↦ hne (congrArg (fun S ↦ DyadicTree.branchSwap f '' S) heq)
          rw [Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
          exact Set.disjoint_left.mp (P.pairwiseDisjoint hS₁ hS₂ hSne) ha
            (DyadicTree.branchSwap_injective f hab ▸ hb) }
    have hid : DyadicTree.branchSwap f ∘ DyadicTree.branchSwap f = id :=
      funext (DyadicTree.branchSwap_involutive f)
    let e : P.segments ≃ Q.segments :=
      { toFun := fun S ↦ ⟨DyadicTree.branchSwap f '' S.1, ⟨S.1, S.2, rfl⟩⟩
        invFun := fun T ↦ ⟨DyadicTree.branchSwap f '' T.1, by
          rcases T.2 with ⟨S, hS, hST⟩
          dsimp only at hST
          rw [← hST, ← Set.image_comp, hid, Set.image_id]
          exact hS⟩
        left_inv := fun S ↦ Subtype.ext (by
          change DyadicTree.branchSwap f '' (DyadicTree.branchSwap f '' S.1) = S.1
          rw [← Set.image_comp, hid, Set.image_id])
        right_inv := fun T ↦ Subtype.ext (by
          change DyadicTree.branchSwap f '' (DyadicTree.branchSwap f '' T.1) = T.1
          rw [← Set.image_comp, hid, Set.image_id]) }
    have hsum_eq : finsuppPartitionNormSq (p.mapDomain (DyadicTree.branchSwap f)) P =
        finsuppPartitionNormSq p Q := by
      rw [finsuppPartitionNormSq_def, finsuppPartitionNormSq_def, ← e.tsum_eq]
      refine tsum_congr fun S ↦ ?_
      congr 1
      let q := p.mapDomain (DyadicTree.branchSwap f)
      rw [finsuppSegmentSum_def q S.1, finsuppSegmentSum_def p (e S).1,
        Finset.sum_filter, Finset.sum_filter]
      have hsub : ∑ v ∈ q.support, (if v ∈ S.1 then q v else 0) =
          ∑ v ∈ p.support.image (DyadicTree.branchSwap f), (if v ∈ S.1 then q v else 0) :=
        Finset.sum_subset Finsupp.mapDomain_support fun v _ hv ↦ by
          simp [Finsupp.notMem_support_iff.mp hv]
      rw [hsub, Finset.sum_image (fun a _ b _ h ↦ DyadicTree.branchSwap_injective f h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmap : q (DyadicTree.branchSwap f u) = p u :=
        mapDomain_branchSwap_apply f p u
      rw [hmap]
      have hmem_iff : DyadicTree.branchSwap f u ∈ S.1 ↔ u ∈ (e S).1 := by
        change DyadicTree.branchSwap f u ∈ S.1 ↔ u ∈ DyadicTree.branchSwap f '' S.1
        rw [Set.mem_image]
        constructor
        · intro hu
          exact ⟨DyadicTree.branchSwap f u, hu, DyadicTree.branchSwap_involutive f u⟩
        · rintro ⟨v, hv, hvu⟩
          rw [← hvu, DyadicTree.branchSwap_involutive f]
          exact hv
      simp only [hmem_iff]
    rw [hsum_eq]
    exact finsuppPartitionNormSq_le_finsuppNormSq p Q
  refine le_antisymm (hle g) ?_
  have hcomp : (g.mapDomain (DyadicTree.branchSwap f)).mapDomain (DyadicTree.branchSwap f) = g := by
    rw [← Finsupp.mapDomain_comp]
    have hid : DyadicTree.branchSwap f ∘ DyadicTree.branchSwap f = id :=
      funext (DyadicTree.branchSwap_involutive f)
    rw [hid, Finsupp.mapDomain_id]
  conv_lhs => rw [← hcomp]
  exact hle (g.mapDomain (DyadicTree.branchSwap f))

/-- Continuous linear involution of `PreJamesTree` flipping coordinates along
`DyadicTree.branchSwap f`. -/
def preBranchFlip (f : ℕ → Bool) : PreJamesTree →L[ℝ] PreJamesTree :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x.toFinsupp.mapDomain (DyadicTree.branchSwap f)⟩
      map_add' := fun x y ↦ by
        ext u
        simp [Finsupp.mapDomain_add]
      map_smul' := fun c x ↦ by
        ext u
        simp [Finsupp.mapDomain_smul] }
    1
    fun x ↦ by
      rw [one_mul, PreJamesTree.norm_def, PreJamesTree.norm_def]
      change √(finsuppNormSq (x.toFinsupp.mapDomain (DyadicTree.branchSwap f))) ≤
        √(finsuppNormSq x.toFinsupp)
      rw [finsuppNormSq_mapDomain_branchSwap]

/-- Continuous linear involution of `JamesTree` flipping coordinates along
`DyadicTree.branchSwap f`. -/
def branchFlip (f : ℕ → Bool) : JamesTree →L[ℝ] JamesTree :=
  toComplEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((preBranchFlip f).completion.comp
      toComplEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma branchFlip_ofFinsupp (f : ℕ → Bool) (g : DyadicTree →₀ ℝ) :
    branchFlip f (ofFinsupp g) = ofFinsupp (g.mapDomain (DyadicTree.branchSwap f)) := by
  apply toCompl_injective
  rw [ofFinsupp_def, ofFinsupp_def]
  have h1 : (preBranchFlip f).completion
      ((⟨g⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree) =
      ((preBranchFlip f ⟨g⟩ : PreJamesTree) : UniformSpace.Completion PreJamesTree) :=
    ContinuousLinearMap.completion_apply_coe (preBranchFlip f) ⟨g⟩
  have h2 : preBranchFlip f ⟨g⟩ = ⟨g.mapDomain (DyadicTree.branchSwap f)⟩ := rfl
  exact h1.trans (congrArg _ h2)

theorem branchFlip_involutive (f : ℕ → Bool) (x : JamesTree) :
    branchFlip f (branchFlip f x) = x := by
  refine induction_on (p := fun y ↦ branchFlip f (branchFlip f y) = y) x
    (isClosed_eq ((branchFlip f).continuous.comp (branchFlip f).continuous) continuous_id)
    fun g ↦ ?_
  rw [branchFlip_ofFinsupp, branchFlip_ofFinsupp, ← Finsupp.mapDomain_comp,
    show DyadicTree.branchSwap f ∘ DyadicTree.branchSwap f = id from
      funext (DyadicTree.branchSwap_involutive f),
    Finsupp.mapDomain_id]

theorem norm_branchFlip (f : ℕ → Bool) (x : JamesTree) : ‖branchFlip f x‖ = ‖x‖ := by
  have hle : ∀ y : JamesTree, ‖branchFlip f y‖ ≤ ‖y‖ := fun y ↦ by
    refine induction_on (p := fun z ↦ ‖branchFlip f z‖ ≤ ‖z‖) y
      (isClosed_le (branchFlip f).continuous.norm continuous_norm) fun g ↦ ?_
    rw [branchFlip_ofFinsupp, norm_ofFinsupp, norm_ofFinsupp, finsuppNormSq_mapDomain_branchSwap]
  refine le_antisymm (hle x) ?_
  conv_lhs => rw [← branchFlip_involutive f x]
  exact hle (branchFlip f x)

@[simp]
theorem branchFlip_apply (f : ℕ → Bool) (x : JamesTree) (u : DyadicTree) :
    branchFlip f x u = x (DyadicTree.branchSwap f u) := by
  refine induction_on (p := fun y ↦ branchFlip f y u = y (DyadicTree.branchSwap f u)) x
    (isClosed_eq ((coordCLM u).comp (branchFlip f)).continuous
      (coordCLM (DyadicTree.branchSwap f u)).continuous) fun g ↦ ?_
  rw [branchFlip_ofFinsupp, ofFinsupp_apply, ofFinsupp_apply]
  have hu : (g.mapDomain (DyadicTree.branchSwap f)) u =
      (g.mapDomain (DyadicTree.branchSwap f))
        (DyadicTree.branchSwap f (DyadicTree.branchSwap f u)) :=
    congrArg (fun v ↦ (g.mapDomain (DyadicTree.branchSwap f)) v)
      (DyadicTree.branchSwap_involutive f u).symm
  exact hu.trans (mapDomain_branchSwap_apply f g (DyadicTree.branchSwap f u))

/-- Linear isometric automorphism of `JamesTree` induced by bitwise XOR with `f : ℕ → Bool`. -/
def branchFlipEquiv (f : ℕ → Bool) : JamesTree ≃ₗᵢ[ℝ] JamesTree where
  toLinearMap := (branchFlip f).toLinearMap
  invFun := branchFlip f
  left_inv := branchFlip_involutive f
  right_inv := branchFlip_involutive f
  norm_map' := norm_branchFlip f

@[simp]
theorem branchFlipEquiv_apply (f : ℕ → Bool) (x : JamesTree) (u : DyadicTree) :
    branchFlipEquiv f x u = x (DyadicTree.branchSwap f u) :=
  branchFlip_apply f x u

/-- Linear isometric equivalence between `SegmentJamesSpace` and the closed branch submodule
`JamesTree.branchSubmodule f` along any infinite branch `f : ℕ → Bool`. -/
def branchSubmoduleEquiv (f : ℕ → Bool) :
    SegmentJamesSpace ≃ₗᵢ[ℝ] branchSubmodule f where
  toFun x := ⟨branchFlip f x.toJamesTree, by
    rw [mem_branchSubmodule_iff]
    intro u hu
    rw [Function.mem_support, branchFlip_apply] at hu
    rcases DyadicTree.mem_leftBranch_iff.mp (x.support_subset hu) with ⟨n, hn⟩
    have hn' : DyadicTree.branchSwap f u = DyadicTree.branchNode (fun _ ↦ false) n := by
      simpa [DyadicTree.leftNode_eq_branchNode] using hn
    refine ⟨n, ?_⟩
    have hu_eq : u = DyadicTree.branchNode f n := by
      rw [← DyadicTree.branchSwap_involutive f u, hn', ← DyadicTree.leftNode_eq_branchNode,
        DyadicTree.branchSwap_leftNode]
    rw [hu_eq]
    rfl⟩
  invFun y := ⟨branchFlip f y.1, by
    intro u hu
    rw [Function.mem_support, branchFlip_apply] at hu
    rcases DyadicTree.mem_branchOfSeq_iff.mp (mem_branchSubmodule_iff.mp y.2 hu) with ⟨n, hn⟩
    refine DyadicTree.mem_leftBranch_iff.mpr ⟨n, ?_⟩
    rw [← DyadicTree.branchSwap_involutive f u, hn, DyadicTree.branchSwap_branchNode]⟩
  left_inv x := SegmentJamesSpace.ext_toJamesTree (branchFlip_involutive f x.toJamesTree)
  right_inv y := Subtype.ext (branchFlip_involutive f y.1)
  map_add' x y := Subtype.ext ((branchFlip f).map_add x.toJamesTree y.toJamesTree)
  map_smul' c x := Subtype.ext ((branchFlip f).map_smul c x.toJamesTree)
  norm_map' x := by
    change ‖branchFlip f x.toJamesTree‖ = ‖x‖
    rw [norm_branchFlip, SegmentJamesSpace.norm_toJamesTree]

@[simp]
theorem branchSubmoduleEquiv_apply_branchNode (f : ℕ → Bool) (x : SegmentJamesSpace) (n : ℕ) :
    (branchSubmoduleEquiv f x).1 (DyadicTree.branchNode f n) = x n := by
  change branchFlip f x.toJamesTree (DyadicTree.branchNode f n) = x n
  rw [branchFlip_apply, DyadicTree.branchSwap_branchNode, SegmentJamesSpace.apply_leftNode]

theorem l2Norm_branchSubmoduleEquiv (f : ℕ → Bool) (x : SegmentJamesSpace) :
    (branchSubmoduleEquiv f x).1.l2Norm = x.l2Norm := by
  rw [SegmentJamesSpace.l2Norm_eq_toJamesTree, l2Norm_def, l2Norm_def]
  let e := Equiv.ofBijective (DyadicTree.branchSwap f)
    ⟨DyadicTree.branchSwap_injective f, (DyadicTree.branchSwap_involutive f).surjective⟩
  have hbij : (∑' u : DyadicTree, (x.toJamesTree (e u)) ^ 2) =
      ∑' u : DyadicTree, (x.toJamesTree u) ^ 2 :=
    e.tsum_eq (fun u : DyadicTree ↦ (x.toJamesTree u) ^ 2)
  have htsum : (∑' u : DyadicTree, ((branchSubmoduleEquiv f x).1 u) ^ 2) =
      ∑' u : DyadicTree, (x.toJamesTree u) ^ 2 := by
    have h1 : (∑' u : DyadicTree, ((branchSubmoduleEquiv f x).1 u) ^ 2) =
        ∑' u : DyadicTree, (x.toJamesTree (e u)) ^ 2 := by
      refine tsum_congr fun u ↦ ?_
      change (branchFlip f x.toJamesTree u) ^ 2 = (x.toJamesTree (DyadicTree.branchSwap f u)) ^ 2
      rw [branchFlip_apply]
    exact h1.trans hbij
  exact congrArg Real.sqrt htsum

/-- Every extreme point of the closed unit ball of a branch submodule `branchSubmodule f` has
$\ell^2$ norm equal to `1` (its James norm). -/
theorem l2Norm_eq_norm_of_mem_extremePoints_branchSubmodule (f : ℕ → Bool)
    {y : branchSubmodule f}
    (hy : y ∈ extremePoints ℝ (Metric.closedBall (0 : branchSubmodule f) 1)) :
    y.1.l2Norm = ‖y.1‖ := by
  let e := branchSubmoduleEquiv f
  set x := e.symm y
  have hy_eq : y = e x := (e.apply_symm_apply y).symm
  have hx_ext : x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) 1) := by
    refine ⟨by simpa [x, e.norm_map] using hy.1, fun a ha b hb hab ↦ ?_⟩
    have ha' : e a ∈ Metric.closedBall (0 : branchSubmodule f) 1 := by
      simpa [e.norm_map] using ha
    have hb' : e b ∈ Metric.closedBall (0 : branchSubmodule f) 1 := by
      simpa [e.norm_map] using hb
    have hab' : e x ∈ openSegment ℝ (e a) (e b) := by
      rcases hab with ⟨s, t, hs, ht, hst, hcomb⟩
      exact ⟨s, t, hs, ht, hst, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩
    exact e.injective (hy_eq ▸ hy.2 ha' hb' (hy_eq ▸ hab'))
  have hpair : ‖x‖ = 1 ∧ x.l2Norm = 1 :=
    ((SegmentJamesSpace.extremePoints_unitBall_tfae x).out 1 2).mp hx_ext
  rw [hy_eq, l2Norm_branchSubmoduleEquiv f x, hpair.2]
  exact ((e.norm_map x).trans hpair.1).symm

end JamesTree

end PaperLib

end
