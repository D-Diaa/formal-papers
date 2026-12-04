module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Geometry.Horofunction.Visual
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy

/-!
# Pointed Čech Covers, Čech Homotopy Groups, and the Fundamental Group at Infinity

This module develops pointed open covers, simplicial nerve bonding maps and contiguity homotopies,
the Čech homotopy groups `PaperLib.TopologicalSpace.CechCoverHomotopyGroup` and
`PaperLib.TopologicalSpace.CechCoverFundamentalGroup`, and the fundamental group at infinity
`PaperLib.Metric.RayFundamentalGroupAtInfinity` along a unit-speed geodesic ray, together with
escape times on closed balls and functoriality of ray-tail basepoint transport under standard Lean
axioms.

## Main definitions

- `PaperLib.TopologicalSpace.CechOpenCover`,
  `PaperLib.TopologicalSpace.CechOpenCover.trivial`,
  `PaperLib.TopologicalSpace.CechOpenCover.instInhabited`,
  `PaperLib.TopologicalSpace.CechOpenCover.nerve`,
  `PaperLib.TopologicalSpace.CechOpenCover.baseVertex`,
  `PaperLib.TopologicalSpace.CechOpenCover.Refines`,
  `PaperLib.TopologicalSpace.CechOpenCover.inter`,
  `PaperLib.TopologicalSpace.CechOpenCover.nerveSimplicialMap`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne`.
- `PaperLib.TopologicalSpace.cechCoverHomotopySubgroup`,
  `PaperLib.TopologicalSpace.CechCoverHomotopyGroup`,
  `PaperLib.TopologicalSpace.cechCoverFundamentalSubgroup`,
  `PaperLib.TopologicalSpace.CechCoverFundamentalGroup`.
- `PaperLib.Metric.rayTailEscapeTime`, `PaperLib.Metric.rayTailBasepoint`,
  `PaperLib.Metric.rayTailPath`, `PaperLib.Metric.rayTailBonding`,
  `PaperLib.Metric.rayTailPiOneSubgroup`,
  `PaperLib.Metric.RayFundamentalGroupAtInfinity`.

## Main results

- `PaperLib.TopologicalSpace.CechOpenCover.refines_iff`,
  `PaperLib.TopologicalSpace.CechOpenCover.Refines.refl`,
  `PaperLib.TopologicalSpace.CechOpenCover.Refines.trans`,
  `PaperLib.TopologicalSpace.CechOpenCover.inter_sets`,
  `PaperLib.TopologicalSpace.CechOpenCover.inter_base`,
  `PaperLib.TopologicalSpace.CechOpenCover.inter_refines_left`,
  `PaperLib.TopologicalSpace.CechOpenCover.inter_refines_right`,
  `PaperLib.TopologicalSpace.CechOpenCover.nerveSimplicialMap_apply`,
  `PaperLib.TopologicalSpace.CechOpenCover.areContiguous_nerveSimplicialMap`,
  `PaperLib.TopologicalSpace.CechOpenCover.homotopyGroup_mapHom_nerve_eq`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup_eq_of_map`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup_refl`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup_trans`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne_eq_of_map`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne_refl`,
  `PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne_trans`.
- `PaperLib.TopologicalSpace.mem_cechCoverHomotopySubgroup_iff`,
  `PaperLib.TopologicalSpace.mem_cechCoverFundamentalSubgroup_iff`,
  `PaperLib.TopologicalSpace.subsingleton_cechCoverHomotopyGroup_of_subsingleton`,
  `PaperLib.TopologicalSpace.subsingleton_cechCoverFundamentalGroup_of_subsingleton`.
- `PaperLib.Metric.rayTailEscapeTime_nonneg`, `PaperLib.Metric.not_mem_of_rayTailEscapeTime_le`,
  `PaperLib.Metric.rayTailEscapeTime_mono`, `PaperLib.Metric.rayTailEscapeTime_closedBall`,
  `PaperLib.Metric.exists_closedBall_ge_le`, `PaperLib.Metric.rayTailPath_apply`,
  `PaperLib.Metric.rayTailPath_refl_homotopic`, `PaperLib.Metric.rayTailPath_trans_homotopic`,
  `PaperLib.Metric.fundamentalGroupMulEquivOfPath_congr`, `PaperLib.Metric.rayTailBonding_refl`,
  `PaperLib.Metric.rayTailBonding_trans`, `PaperLib.Metric.rayTailBonding_comp_rayTailPath`,
  `PaperLib.Metric.mem_rayTailPiOneSubgroup_iff`.

## References

* G. R. Conner and H. Fischer, *The fundamental group of a visual boundary versus the fundamental
  group at infinity*, Topology Appl. **129** (2003), no. 1, 73–78,
  doi:10.1016/S0166-8641(02)00140-2.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton Mathematical Series
  **15**, Princeton University Press, Princeton, NJ (1952), Chapter IX.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin (1999), Chapter II.8,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
-/

public section

open Set Topology ContinuousMap

namespace PaperLib

namespace TopologicalSpace

open _root_.TopologicalSpace

universe u

/-- A **pointed open cover** of `(X, x₀)` consists of an index type `Idx : Type u`, a distinguished
base index `base : Idx`, and nonempty open sets `sets i ⊆ X` covering `X` with `x₀ ∈ sets base`. -/
structure CechOpenCover (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) where
  /-- Cover index type. -/
  Idx : Type u
  /-- Distinguished index whose open set contains `x₀`. -/
  base : Idx
  /-- Underlying family of open sets. -/
  sets : Idx → Set X
  /-- Openness of each cover member. -/
  isOpen_sets : ∀ i, IsOpen (sets i)
  /-- Nonemptiness of each cover member. -/
  nonempty_sets : ∀ i, (sets i).Nonempty
  /-- Basepoint membership `x₀ ∈ sets base`. -/
  mem_base : x₀ ∈ sets base
  /-- Global covering condition. -/
  iUnion_eq_univ : (⋃ i, sets i) = Set.univ

namespace CechOpenCover

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

variable (X x₀) in
/-- Single-element pointed open cover `(PUnit, unit, Set.univ)` of `(X, x₀)`. -/
abbrev trivial : CechOpenCover X x₀ where
  Idx := PUnit.{u + 1}
  base := PUnit.unit
  sets _ := Set.univ
  isOpen_sets _ := isOpen_univ
  nonempty_sets _ := ⟨x₀, mem_univ x₀⟩
  mem_base := mem_univ x₀
  iUnion_eq_univ := iUnion_const Set.univ

variable (X x₀) in
instance instInhabited : Inhabited (CechOpenCover X x₀) :=
  ⟨trivial X x₀⟩

/-- Nerve `N(U)` of a pointed open cover as an `AbstractSimplicialComplex` on `U.Idx`. -/
abbrev nerve (U : CechOpenCover X x₀) : AbstractSimplicialComplex U.Idx :=
  AbstractSimplicialComplex.nerve U.sets U.nonempty_sets

/-- Distinguished base vertex `vertex U.nerve U.base` in the geometric realization `|N(U)|`. -/
noncomputable abbrev baseVertex (U : CechOpenCover X x₀) : U.nerve.Realization :=
  AbstractSimplicialComplex.vertex U.nerve U.base

/-- A pointed open cover `V` **refines** `U` if there exists a pointed map `φ : V.Idx → U.Idx`
with `φ V.base = U.base` and `V.sets j ⊆ U.sets (φ j)` for every `j : V.Idx`. -/
def Refines (V U : CechOpenCover X x₀) : Prop :=
  ∃ φ : V.Idx → U.Idx, φ V.base = U.base ∧ ∀ j : V.Idx, V.sets j ⊆ U.sets (φ j)

/-- Characterization of `CechOpenCover.Refines`. -/
theorem refines_iff (V U : CechOpenCover X x₀) :
    V.Refines U ↔
      ∃ φ : V.Idx → U.Idx, φ V.base = U.base ∧ ∀ j : V.Idx, V.sets j ⊆ U.sets (φ j) :=
  Iff.rfl

/-- Pointed refinement is reflexive. -/
theorem Refines.refl (U : CechOpenCover X x₀) : U.Refines U :=
  ⟨id, rfl, fun _ ↦ Subset.rfl⟩

/-- Pointed refinement is transitive. -/
theorem Refines.trans {W V U : CechOpenCover X x₀}
    (hWV : W.Refines V) (hVU : V.Refines U) : W.Refines U := by
  obtain ⟨φ, hφ0, hφ⟩ := hWV
  obtain ⟨ψ, hψ0, hψ⟩ := hVU
  exact ⟨ψ ∘ φ, by simp [hφ0, hψ0], fun k ↦ (hφ k).trans (hψ (φ k))⟩

/-- Common pointed refinement `U ∧ V` indexed by pairs `(i, j)` with nonempty intersection
`U.sets i ∩ V.sets j`. -/
@[expose] def inter (U V : CechOpenCover X x₀) : CechOpenCover X x₀ where
  Idx := { p : U.Idx × V.Idx // (U.sets p.1 ∩ V.sets p.2).Nonempty }
  base := ⟨(U.base, V.base), ⟨x₀, U.mem_base, V.mem_base⟩⟩
  sets p := U.sets p.1.1 ∩ V.sets p.1.2
  isOpen_sets p := (U.isOpen_sets p.1.1).inter (V.isOpen_sets p.1.2)
  nonempty_sets p := p.2
  mem_base := ⟨U.mem_base, V.mem_base⟩
  iUnion_eq_univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxU : x ∈ ⋃ i, U.sets i := U.iUnion_eq_univ.symm ▸ mem_univ x
    have hxV : x ∈ ⋃ j, V.sets j := V.iUnion_eq_univ.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
    exact ⟨⟨(i, j), ⟨x, hi, hj⟩⟩, hi, hj⟩

/-- Open sets of the common pointed refinement `U.inter V`. -/
@[simp] theorem inter_sets (U V : CechOpenCover X x₀) (p : (U.inter V).Idx) :
    (U.inter V).sets p = U.sets p.1.1 ∩ V.sets p.1.2 := rfl

/-- Base index of the common pointed refinement `U.inter V`. -/
@[simp] theorem inter_base (U V : CechOpenCover X x₀) :
    (U.inter V).base = ⟨(U.base, V.base), ⟨x₀, U.mem_base, V.mem_base⟩⟩ := rfl

/-- `U.inter V` refines `U`. -/
theorem inter_refines_left (U V : CechOpenCover X x₀) : (U.inter V).Refines U :=
  ⟨fun p ↦ p.1.1, rfl, fun _ ↦ inter_subset_left⟩

/-- `U.inter V` refines `V`. -/
theorem inter_refines_right (U V : CechOpenCover X x₀) : (U.inter V).Refines V :=
  ⟨fun p ↦ p.1.2, rfl, fun _ ↦ inter_subset_right⟩

section NerveBonding

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-- Simplicial map `N(V) → N(U)` induced by an index refinement projection `φ : V.Idx → U.Idx`
satisfying `V.sets j ⊆ U.sets (φ j)` for every `j`. -/
noncomputable def nerveSimplicialMap {V U : CechOpenCover X x₀} [DecidableEq U.Idx]
    (φ : V.Idx → U.Idx) (hφ : ∀ j, V.sets j ⊆ U.sets (φ j)) :
    SimplicialMap V.nerve.toPreAbstractSimplicialComplex
      U.nerve.toPreAbstractSimplicialComplex where
  toFun := φ
  map_face' σ hσ := by
    obtain ⟨hne, x, hx⟩ := hσ
    refine ⟨hne.image φ, x, mem_iInter₂.mpr fun i hi ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hφ j (mem_iInter₂.mp hx j hj)

/-- Evaluation of `nerveSimplicialMap φ hφ` on a vertex `j : V.Idx`. -/
@[simp]
theorem nerveSimplicialMap_apply {V U : CechOpenCover X x₀} [DecidableEq U.Idx]
    (φ : V.Idx → U.Idx) (hφ : ∀ j, V.sets j ⊆ U.sets (φ j)) (j : V.Idx) :
    nerveSimplicialMap φ hφ j = φ j := by
  rfl

/-- Any two cover refinement projections `φ, ψ : V.Idx → U.Idx` induce contiguous simplicial maps
`N(V) → N(U)`. -/
theorem areContiguous_nerveSimplicialMap {V U : CechOpenCover X x₀} [DecidableEq U.Idx]
    (φ ψ : V.Idx → U.Idx) (hφ : ∀ j, V.sets j ⊆ U.sets (φ j))
    (hψ : ∀ j, V.sets j ⊆ U.sets (ψ j)) :
    AreContiguous (nerveSimplicialMap φ hφ) (nerveSimplicialMap ψ hψ) := by
  intro σ hσ
  obtain ⟨hne, x, hx⟩ := hσ
  refine ⟨Finset.Nonempty.mono Finset.subset_union_left (hne.image _), x,
    mem_iInter₂.mpr fun i hi ↦ ?_⟩
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hφ j (mem_iInter₂.mp hx j hj)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hψ j (mem_iInter₂.mp hx j hj)

private theorem lineMap_mapDomain_mem_union {α β : Type u} [DecidableEq β] {σ : Finset α}
    (f g : α → β) (x : StandardSimplex σ) (t : unitInterval) :
    AffineMap.lineMap (Finsupp.mapDomain f x.1) (Finsupp.mapDomain g x.1) (t : ℝ) ∈
      convexHull ℝ
        ((σ.image f ∪ σ.image g).image (fun b ↦ Finsupp.single b (1 : ℝ)) : Set _) := by
  have hmem (h : α → β) (hsub : σ.image h ⊆ σ.image f ∪ σ.image g) :
      Finsupp.mapDomain h x.1 ∈
        convexHull ℝ
          ((σ.image f ∪ σ.image g).image (fun b ↦ Finsupp.single b (1 : ℝ)) : Set _) := by
    rw [← StandardSimplex.map_val x h]
    simpa only [Finset.coe_image] using
      convexHull_mono (Finset.coe_subset.mpr (Finset.image_mono _ hsub))
        (by simpa only [Finset.coe_image] using (StandardSimplex.map x h).2)
  exact (convex_convexHull ℝ _).lineMap_mem (hmem f Finset.subset_union_left)
    (hmem g Finset.subset_union_right) t.2

private theorem continuous_standardSimplex_map_apply {α β : Type u} [DecidableEq β]
    {σ : Finset α} (f : α → β) (b : β) :
    Continuous
      (fun p : unitInterval × StandardSimplex σ ↦ (StandardSimplex.map p.2 f).1 b) :=
  ((continuous_apply b).comp
    ((continuous_induced_dom
        (f := fun z : StandardSimplex (σ.image f) ↦ (z.1 : β → ℝ))).comp
      (StandardSimplex.continuous_map f))).comp continuous_snd

private noncomputable def pointedContiguityHomotopy {α β : Type u} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) : f.realizationMap.Homotopy g.realizationMap :=
  homotopyOfFaces K (fun σ ↦
    { toFun := fun p ↦ faceInclusion L ⟨σ.1.image f ∪ σ.1.image g, hfg σ.2⟩
        ⟨AffineMap.lineMap (Finsupp.mapDomain f p.2.1) (Finsupp.mapDomain g p.2.1) (p.1 : ℝ),
          by simpa only [Finset.coe_image] using lineMap_mapDomain_mem_union f g p.2 p.1⟩
      continuous_toFun :=
        (continuous_faceInclusion L ⟨σ.1.image f ∪ σ.1.image g, hfg σ.2⟩).comp <|
          continuous_induced_rng.mpr (continuous_pi fun b ↦ by
            have ht : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (p.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            exact (((continuous_const (y := (1 : ℝ))).sub ht).mul
              (continuous_standardSimplex_map_apply f b)).add
              (ht.mul (continuous_standardSimplex_map_apply g b)) |>.congr fun p ↦ by
                simp [Function.comp_apply, AffineMap.lineMap_apply_module, Finsupp.add_apply,
                  Finsupp.smul_apply, smul_eq_mul])
      map_zero_left := fun x ↦ Subtype.ext <| by simp [SimplicialMap.realizationMap_val]
      map_one_left := fun x ↦ Subtype.ext <| by simp [SimplicialMap.realizationMap_val] })
    (fun _ _ x y hxy t ↦ Subtype.ext <| by
      have hval : x.1 = y.1 := by simpa only [faceInclusion_val] using congrArg Subtype.val hxy
      change (faceInclusion L _ _ : β →₀ ℝ) = (faceInclusion L _ _ : β →₀ ℝ)
      simp only [faceInclusion_val]
      exact congrArg
        (fun z ↦ AffineMap.lineMap (Finsupp.mapDomain f z) (Finsupp.mapDomain g z) (t : ℝ)) hval)

private theorem pointedContiguityHomotopy_vertex {α β : Type u} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) {v₀ : α} {u₀ : β} (hf : f v₀ = u₀) (hg : g v₀ = u₀)
    (t : unitInterval) :
    pointedContiguityHomotopy hfg (t, vertex K v₀) = vertex L u₀ := by
  classical
  let x₀ : StandardSimplex ({v₀} : Finset α) :=
    ⟨Finsupp.single v₀ 1, by
      rw [Finset.image_singleton, Finset.coe_singleton]
      exact subset_convexHull ℝ _ (mem_singleton _)⟩
  have hv : vertex K v₀ = faceInclusion K ⟨{v₀}, K.singleton_mem v₀⟩ x₀ := by
    symm
    rw [Realization.eq_vertex_iff, faceInclusion_val]
    exact Finsupp.single_eq_same
  rw [hv, pointedContiguityHomotopy, homotopyOfFaces_apply_faceInclusion]
  refine Eq.trans (b := faceInclusion L
    ⟨({v₀} : Finset α).image f ∪ ({v₀} : Finset α).image g, hfg (K.singleton_mem v₀)⟩
    ⟨AffineMap.lineMap (Finsupp.mapDomain f x₀.1) (Finsupp.mapDomain g x₀.1) (t : ℝ),
      by simpa only [Finset.coe_image] using lineMap_mapDomain_mem_union f g x₀ t⟩) rfl ?_
  rw [Realization.eq_vertex_iff, faceInclusion_val]
  change (AffineMap.lineMap (Finsupp.mapDomain f x₀.1) (Finsupp.mapDomain g x₀.1) (t : ℝ)) u₀ = 1
  have h1 : Finsupp.mapDomain f x₀.1 = Finsupp.single u₀ 1 := by
    dsimp only [x₀]; rw [Finsupp.mapDomain_single, hf]
  have h2 : Finsupp.mapDomain g x₀.1 = Finsupp.single u₀ 1 := by
    dsimp only [x₀]; rw [Finsupp.mapDomain_single, hg]
  rw [h1, h2, AffineMap.lineMap_same_apply, Finsupp.single_eq_same]

/-- Any two pointed refinement projections `φ, ψ : V.Idx → U.Idx` induce the same homomorphism on
`π_{n+1}` of geometric realizations of nerves. -/
theorem homotopyGroup_mapHom_nerve_eq (n : ℕ) {V U : CechOpenCover X x₀}
    [DecidableEq U.Idx] (φ ψ : V.Idx → U.Idx) (hφ0 : φ V.base = U.base) (hψ0 : ψ V.base = U.base)
    (hφ : ∀ j, V.sets j ⊆ U.sets (φ j)) (hψ : ∀ j, V.sets j ⊆ U.sets (ψ j)) :
    HomotopyGroup.mapHom (N := Fin (n + 1)) (x := V.baseVertex) (y := U.baseVertex)
      (nerveSimplicialMap φ hφ).realizationMap
      (by rw [SimplicialMap.realizationMap_vertex, nerveSimplicialMap_apply, hφ0]) =
    HomotopyGroup.mapHom (N := Fin (n + 1)) (x := V.baseVertex) (y := U.baseVertex)
      (nerveSimplicialMap ψ hψ).realizationMap
      (by rw [SimplicialMap.realizationMap_vertex, nerveSimplicialMap_apply, hψ0]) := by
  ext a
  refine Quotient.inductionOn a fun p ↦ ?_
  refine (HomotopyGroup.mapHom_apply _ _ _).trans
    ((HomotopyGroup.map_mk _ _ p).trans (Eq.trans ?_
      ((HomotopyGroup.mapHom_apply _ _ _).trans (HomotopyGroup.map_mk _ _ p)).symm))
  refine Quotient.sound ⟨?_⟩
  let H := pointedContiguityHomotopy (areContiguous_nerveSimplicialMap φ ψ hφ hψ)
  refine
    { toHomotopy :=
        { toFun := fun q ↦ H (q.1, p q.2)
          continuous_toFun :=
            H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
          map_zero_left := fun y ↦
            (H.apply_zero (p y)).trans (by rw [GenLoop.coe_coe, GenLoop.map_apply])
          map_one_left := fun y ↦
            (H.apply_one (p y)).trans (by rw [GenLoop.coe_coe, GenLoop.map_apply]) }
      prop' := fun t y hy ↦ ?_ }
  change H (t, p y) = _
  exact (congrArg (fun z ↦ H (t, z)) (GenLoop.boundary p y hy)).trans
    ((pointedContiguityHomotopy_vertex
      (areContiguous_nerveSimplicialMap φ ψ hφ hψ) hφ0 hψ0 t).trans
      ((congrFun (GenLoop.coe_coe _) y).trans (GenLoop.boundary _ y hy)).symm)

/-- Canonical bonding homomorphism `π_{n+1}(|N(V)|, *_V) →* π_{n+1}(|N(U)|, *_U)` induced by a
pointed cover refinement `V.Refines U`. -/
noncomputable def bondingHomotopyGroup (n : ℕ) {V U : CechOpenCover X x₀}
    (h : V.Refines U) :
    HomotopyGroup (Fin (n + 1)) V.nerve.Realization V.baseVertex →*
      HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex := by
  classical
  exact HomotopyGroup.mapHom (x := V.baseVertex) (y := U.baseVertex)
    (nerveSimplicialMap h.choose h.choose_spec.2).realizationMap
    (by rw [SimplicialMap.realizationMap_vertex, nerveSimplicialMap_apply, h.choose_spec.1])

/-- Computation of `bondingHomotopyGroup n h` using any explicit pointed refinement map `φ`. -/
theorem bondingHomotopyGroup_eq_of_map (n : ℕ) {V U : CechOpenCover X x₀}
    [inst : DecidableEq U.Idx] (h : V.Refines U) (φ : V.Idx → U.Idx) (hφ0 : φ V.base = U.base)
    (hφ : ∀ j, V.sets j ⊆ U.sets (φ j)) :
    bondingHomotopyGroup n h =
      HomotopyGroup.mapHom (x := V.baseVertex) (y := U.baseVertex)
        (nerveSimplicialMap φ hφ).realizationMap
        (by rw [SimplicialMap.realizationMap_vertex, nerveSimplicialMap_apply, hφ0]) := by
  have hinst : inst = Classical.typeDecidableEq U.Idx :=
    funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst hinst
  classical
  exact homotopyGroup_mapHom_nerve_eq n h.choose φ h.choose_spec.1 hφ0 h.choose_spec.2 hφ

/-- `bondingHomotopyGroup` sends the reflexive refinement to the identity homomorphism. -/
theorem bondingHomotopyGroup_refl (n : ℕ) (U : CechOpenCover X x₀) :
    bondingHomotopyGroup n (Refines.refl U) =
      MonoidHom.id (HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex) := by
  classical
  rw [bondingHomotopyGroup_eq_of_map n (Refines.refl U) id rfl (fun _ ↦ Subset.rfl)]
  have hid : nerveSimplicialMap (U := U) id (fun _ ↦ Subset.rfl) =
      SimplicialMap.id U.nerve.toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun _ ↦ by simp
  ext a
  rw [MonoidHom.id_apply, HomotopyGroup.mapHom_apply]
  exact (HomotopyGroup.map_congr (congrArg SimplicialMap.realizationMap hid) _
    (by rw [SimplicialMap.realizationMap_id]; rfl) a).trans
    ((HomotopyGroup.map_congr SimplicialMap.realizationMap_id _ rfl a).trans
      (HomotopyGroup.map_id_apply a))

/-- `bondingHomotopyGroup` is functorial under composition of pointed refinements. -/
theorem bondingHomotopyGroup_trans (n : ℕ) {W V U : CechOpenCover X x₀}
    (hWV : W.Refines V) (hVU : V.Refines U) :
    bondingHomotopyGroup n (hWV.trans hVU) =
      (bondingHomotopyGroup n hVU).comp (bondingHomotopyGroup n hWV) := by
  classical
  obtain ⟨φ, hφ0, hφ⟩ := hWV
  obtain ⟨ψ, hψ0, hψ⟩ := hVU
  rw [bondingHomotopyGroup_eq_of_map n ⟨φ, hφ0, hφ⟩ φ hφ0 hφ,
    bondingHomotopyGroup_eq_of_map n ⟨ψ, hψ0, hψ⟩ ψ hψ0 hψ,
    bondingHomotopyGroup_eq_of_map n (Refines.trans ⟨φ, hφ0, hφ⟩ ⟨ψ, hψ0, hψ⟩)
      (ψ ∘ φ) (by simp [hφ0, hψ0]) (fun k ↦ (hφ k).trans (hψ (φ k)))]
  have hcomp : nerveSimplicialMap (ψ ∘ φ) (fun k ↦ (hφ k).trans (hψ (φ k))) =
      (nerveSimplicialMap ψ hψ).comp (nerveSimplicialMap φ hφ) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  ext a
  simp only [MonoidHom.comp_apply, HomotopyGroup.mapHom_apply]
  exact congrFun (HomotopyGroup.map_comp_map_of_comp_eq
    (Eq.trans
      (SimplicialMap.realizationMap_comp (nerveSimplicialMap ψ hψ) (nerveSimplicialMap φ hφ)).symm
      (congrArg SimplicialMap.realizationMap hcomp.symm)) _ _ _).symm a

/-- Canonical bonding homomorphism `π₁(|N(V)|, *_V) →* π₁(|N(U)|, *_U)` induced by a pointed cover
refinement `V.Refines U`. -/
noncomputable def bondingPiOne {V U : CechOpenCover X x₀} (h : V.Refines U) :
    FundamentalGroup V.nerve.Realization V.baseVertex →*
      FundamentalGroup U.nerve.Realization U.baseVertex :=
  (HomotopyGroup.pi1MulEquivFundamentalGroup.toMonoidHom.comp (bondingHomotopyGroup 0 h)).comp
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toMonoidHom

/-- Computation of `bondingPiOne h` using any explicit pointed refinement map `φ`. -/
theorem bondingPiOne_eq_of_map {V U : CechOpenCover X x₀} [DecidableEq U.Idx]
    (h : V.Refines U) (φ : V.Idx → U.Idx) (hφ0 : φ V.base = U.base)
    (hφ : ∀ j, V.sets j ⊆ U.sets (φ j)) :
    bondingPiOne h = FundamentalGroup.mapOfEq (nerveSimplicialMap φ hφ).realizationMap
      (by rw [SimplicialMap.realizationMap_vertex, nerveSimplicialMap_apply, hφ0]) := by
  refine MonoidHom.ext fun g ↦ ?_
  dsimp only [bondingPiOne, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [bondingHomotopyGroup_eq_of_map 0 h φ hφ0 hφ, HomotopyGroup.mapHom_apply]
  have hmap := HomotopyGroup.pi1EquivFundamentalGroup_map
    (nerveSimplicialMap φ hφ).realizationMap
    (by rw [SimplicialMap.realizationMap_vertex, nerveSimplicialMap_apply, hφ0])
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)
  change HomotopyGroup.pi1EquivFundamentalGroup _ = _
  rw [hmap]
  exact congrArg _ (HomotopyGroup.pi1MulEquivFundamentalGroup.apply_symm_apply g)

/-- `bondingPiOne` sends the reflexive refinement to the identity homomorphism. -/
theorem bondingPiOne_refl (U : CechOpenCover X x₀) :
    bondingPiOne (Refines.refl U) =
      MonoidHom.id (FundamentalGroup U.nerve.Realization U.baseVertex) := by
  rw [bondingPiOne, bondingHomotopyGroup_refl]
  exact MonoidHom.ext fun _ ↦ by simp

/-- `bondingPiOne` is functorial under composition of pointed refinements. -/
theorem bondingPiOne_trans {W V U : CechOpenCover X x₀}
    (hWV : W.Refines V) (hVU : V.Refines U) :
    bondingPiOne (hWV.trans hVU) = (bondingPiOne hVU).comp (bondingPiOne hWV) := by
  refine MonoidHom.ext fun g ↦ ?_
  dsimp only [bondingPiOne, MonoidHom.comp_apply]
  rw [bondingHomotopyGroup_trans 0 hWV hVU]; simp

end NerveBonding
end CechOpenCover

/-- Inverse-limit subgroup of coherent threads in `∏_U π_{n+1}(|N(U)|, *_U)`. -/
noncomputable def cechCoverHomotopySubgroup (n : ℕ) (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (∀ U : CechOpenCover X x₀,
      HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex) where
  carrier := { s | ∀ ⦃V U : CechOpenCover X x₀⦄ (h : V.Refines U),
    CechOpenCover.bondingHomotopyGroup n h (s V) = s U }
  one_mem' _ _ _ := map_one _
  mul_mem' ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  inv_mem' ha _ _ h := by simp only [Pi.inv_apply, map_inv, ha h]

/-- The `(n + 1)`-st **Čech homotopy group** `π̌_{n+1}(X, x₀)`. -/
abbrev CechCoverHomotopyGroup (n : ℕ) (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) :=
  cechCoverHomotopySubgroup n X x₀

/-- Membership criterion for `PaperLib.TopologicalSpace.cechCoverHomotopySubgroup`. -/
theorem mem_cechCoverHomotopySubgroup_iff {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
    (s : ∀ U : CechOpenCover X x₀,
      HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex) :
    s ∈ cechCoverHomotopySubgroup n X x₀ ↔
      ∀ ⦃V U : CechOpenCover X x₀⦄ (h : V.Refines U),
        CechOpenCover.bondingHomotopyGroup n h (s V) = s U :=
  Iff.rfl

/-- Inverse-limit subgroup of coherent threads in `∏_U π₁(|N(U)|, *_U)`. -/
noncomputable def cechCoverFundamentalSubgroup (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (∀ U : CechOpenCover X x₀,
      FundamentalGroup U.nerve.Realization U.baseVertex) where
  carrier := { s | ∀ ⦃V U : CechOpenCover X x₀⦄ (h : V.Refines U),
    CechOpenCover.bondingPiOne h (s V) = s U }
  one_mem' _ _ _ := map_one _
  mul_mem' ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  inv_mem' ha _ _ h := by simp only [Pi.inv_apply, map_inv, ha h]

/-- The **Čech fundamental group** `π̌₁(X, x₀)`. -/
abbrev CechCoverFundamentalGroup (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) :=
  cechCoverFundamentalSubgroup X x₀

/-- Membership criterion for `PaperLib.TopologicalSpace.cechCoverFundamentalSubgroup`. -/
theorem mem_cechCoverFundamentalSubgroup_iff {X : Type u} [TopologicalSpace X] {x₀ : X}
    (s : ∀ U : CechOpenCover X x₀, FundamentalGroup U.nerve.Realization U.baseVertex) :
    s ∈ cechCoverFundamentalSubgroup X x₀ ↔
      ∀ ⦃V U : CechOpenCover X x₀⦄ (h : V.Refines U),
        CechOpenCover.bondingPiOne h (s V) = s U :=
  Iff.rfl

private theorem subsingleton_realization_nerve_trivial (X : Type u) [TopologicalSpace X]
    (x₀ : X) : Subsingleton (CechOpenCover.trivial X x₀).nerve.Realization := by
  have hnerve : (CechOpenCover.trivial X x₀).nerve =
      (⊥ : AbstractSimplicialComplex PUnit.{u + 1}) := by
    refine SetLike.ext fun s ↦ ?_
    rw [CechOpenCover.nerve, AbstractSimplicialComplex.mem_nerve_iff]
    constructor
    · rintro ⟨⟨v, hv⟩, _⟩
      have hs : s = {PUnit.unit} := by
        ext w; simp [Subsingleton.elim w v, hv]
      rw [hs]; exact AbstractSimplicialComplex.singleton_mem _ PUnit.unit
    · intro hs
      refine ⟨((⊥ : AbstractSimplicialComplex PUnit.{u + 1}).isRelLowerSet_faces hs).1,
        x₀, mem_iInter₂.mpr fun _ _ ↦ mem_univ x₀⟩
  rw [hnerve]
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨va, rfl⟩ := AbstractSimplicialComplex.vertex_bot_surjective a
  obtain ⟨vb, rfl⟩ := AbstractSimplicialComplex.vertex_bot_surjective b
  rw [Subsingleton.elim va vb]

/-- On a subsingleton space `X`, every Čech homotopy group `CechCoverHomotopyGroup n X x₀` is
trivial. -/
theorem subsingleton_cechCoverHomotopyGroup_of_subsingleton (n : ℕ) (X : Type u)
    [TopologicalSpace X] [Subsingleton X] (x₀ : X) :
    Subsingleton (CechCoverHomotopyGroup n X x₀) := by
  have : Subsingleton (CechOpenCover.trivial X x₀).nerve.Realization :=
    subsingleton_realization_nerve_trivial X x₀
  have htriv : ∀ U : CechOpenCover X x₀,
      (CechOpenCover.trivial X x₀).Refines U := fun U ↦
    ⟨fun _ ↦ U.base, rfl, fun _ y _ ↦ by
      obtain ⟨z, hz⟩ := U.nonempty_sets U.base
      rwa [Subsingleton.elim y z]⟩
  refine ⟨fun x y ↦ Subtype.ext (funext fun U ↦ ?_)⟩
  rw [← x.2 (htriv U), ← y.2 (htriv U)]
  have : Subsingleton (HomotopyGroup (Fin (n + 1))
      (CechOpenCover.trivial X x₀).nerve.Realization
      (CechOpenCover.trivial X x₀).baseVertex) := by
    refine ⟨fun p q ↦ ?_⟩
    refine Quotient.inductionOn₂ p q fun α β ↦ ?_
    have heq : α = β := GenLoop.ext α β fun t ↦ Subsingleton.elim (α t) (β t)
    rw [heq]
  rw [Subsingleton.elim (x.1 _) (y.1 _)]

/-- On a subsingleton space `X`, the Čech fundamental group `CechCoverFundamentalGroup X x₀` is
trivial. -/
theorem subsingleton_cechCoverFundamentalGroup_of_subsingleton (X : Type u)
    [TopologicalSpace X] [Subsingleton X] (x₀ : X) :
    Subsingleton (CechCoverFundamentalGroup X x₀) := by
  have : Subsingleton (CechOpenCover.trivial X x₀).nerve.Realization :=
    subsingleton_realization_nerve_trivial X x₀
  have htriv : ∀ U : CechOpenCover X x₀,
      (CechOpenCover.trivial X x₀).Refines U := fun U ↦
    ⟨fun _ ↦ U.base, rfl, fun _ y _ ↦ by
      obtain ⟨z, hz⟩ := U.nonempty_sets U.base
      rwa [Subsingleton.elim y z]⟩
  refine ⟨fun x y ↦ Subtype.ext (funext fun U ↦ ?_)⟩
  rw [← x.2 (htriv U), ← y.2 (htriv U)]
  have : Subsingleton (FundamentalGroup
      (CechOpenCover.trivial X x₀).nerve.Realization
      (CechOpenCover.trivial X x₀).baseVertex) := by
    refine ⟨fun p q ↦ ?_⟩
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.symm.injective
    refine Quotient.inductionOn₂ (HomotopyGroup.pi1MulEquivFundamentalGroup.symm p)
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm q) fun α β ↦ ?_
    rw [GenLoop.ext α β fun t ↦ Subsingleton.elim (α t) (β t)]
  rw [Subsingleton.elim (x.1 _) (y.1 _)]

end TopologicalSpace

namespace Metric
universe u
open _root_.Metric _root_.TopologicalSpace PaperLib.TopologicalSpace

section PiOneAtInfinity

variable {X : Type u} [MetricSpace X] {x₀ : X}

private def rayEscapeSet (w : GeodesicRay x₀) (K : Compacts X) : Set ℝ :=
  { t : ℝ | 0 ≤ t ∧ ∀ s : Ici (0 : ℝ), t ≤ (s : ℝ) → w s ∉ (K : Set X) }

private theorem bddBelow_rayEscapeSet (w : GeodesicRay x₀) (K : Compacts X) :
    BddBelow (rayEscapeSet w K) := ⟨0, fun _ ht ↦ ht.1⟩

private theorem nonempty_rayEscapeSet (w : GeodesicRay x₀) (K : Compacts X) :
    (rayEscapeSet w K).Nonempty := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall x₀
  refine ⟨max 0 R + 1, by positivity, fun s hs hmem ↦ ?_⟩
  have hd : dist (w s) x₀ ≤ R := mem_closedBall.mp (hR hmem)
  rw [w.dist_apply_base] at hd
  linarith [le_max_right (0 : ℝ) R]

/-- Canonical escape time `t_K(w) ≥ 1` beyond which the geodesic ray `w` stays outside `K ⊆ X`. -/
noncomputable def rayTailEscapeTime (w : GeodesicRay x₀) (K : Compacts X) : ℝ :=
  sInf (rayEscapeSet w K) + 1

/-- Escape time is always nonnegative (`0 ≤ rayTailEscapeTime w K`). -/
theorem rayTailEscapeTime_nonneg (w : GeodesicRay x₀) (K : Compacts X) :
    0 ≤ rayTailEscapeTime w K := by
  have h0 : 0 ≤ sInf (rayEscapeSet w K) := le_csInf (nonempty_rayEscapeSet w K) (fun _ ht ↦ ht.1)
  dsimp only [rayTailEscapeTime]; linarith

/-- For every compact `K ⊆ X` and `s ≥ rayTailEscapeTime w K`, `w s ∉ K`. -/
theorem not_mem_of_rayTailEscapeTime_le (w : GeodesicRay x₀) (K : Compacts X)
    {s : Ici (0 : ℝ)} (hs : rayTailEscapeTime w K ≤ (s : ℝ)) :
    w s ∉ (K : Set X) := by
  have hlt : sInf (rayEscapeSet w K) < rayTailEscapeTime w K := by
    dsimp only [rayTailEscapeTime]; linarith
  obtain ⟨t₀, ht₀, ht₀_lt⟩ :=
    (csInf_lt_iff (bddBelow_rayEscapeSet w K) (nonempty_rayEscapeSet w K)).mp hlt
  exact ht₀.2 s (ht₀_lt.le.trans hs)

/-- Escape times are monotone under inclusion of compact sets `K₁ ≤ K₂`. -/
theorem rayTailEscapeTime_mono (w : GeodesicRay x₀) {K₁ K₂ : Compacts X} (h : K₁ ≤ K₂) :
    rayTailEscapeTime w K₁ ≤ rayTailEscapeTime w K₂ := by
  dsimp only [rayTailEscapeTime]
  have hsub : rayEscapeSet w K₂ ⊆ rayEscapeSet w K₁ := fun t ⟨ht0, ht⟩ ↦
    ⟨ht0, fun s hs hmem ↦ ht s hs (h hmem)⟩
  linarith [csInf_le_csInf (bddBelow_rayEscapeSet w K₁) (nonempty_rayEscapeSet w K₂) hsub]

/-- For a closed ball of radius `r ≥ 0` centered at `x₀` in a proper metric space, the canonical
escape time along any unit-speed geodesic ray `w` from `x₀` equals `r + 1`. -/
theorem rayTailEscapeTime_closedBall [ProperSpace X] (w : GeodesicRay x₀) {r : ℝ} (hr : 0 ≤ r) :
    rayTailEscapeTime w ⟨_root_.Metric.closedBall x₀ r, isCompact_closedBall x₀ r⟩ = r + 1 := by
  let K : Compacts X := ⟨_root_.Metric.closedBall x₀ r, isCompact_closedBall x₀ r⟩
  have hle : r ≤ sInf (rayEscapeSet w K) := by
    refine le_csInf (nonempty_rayEscapeSet w K) fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    have hmem : w ⟨r, mem_Ici.mpr hr⟩ ∈ (K : Set X) := by
      change dist (w ⟨r, mem_Ici.mpr hr⟩) x₀ ≤ r
      rw [w.dist_apply_base]
    exact ht.2 ⟨r, mem_Ici.mpr hr⟩ hlt.le hmem
  have hge : sInf (rayEscapeSet w K) ≤ r := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine csInf_le (bddBelow_rayEscapeSet w K) ⟨by linarith, fun s hs hmem ↦ ?_⟩
    have hd : dist (w s) x₀ ≤ r := hmem
    rw [w.dist_apply_base] at hd
    linarith
  have hsInf : sInf (rayEscapeSet w K) = r := le_antisymm hge hle
  change sInf (rayEscapeSet w K) + 1 = r + 1
  rw [hsInf]

/-- Every compact subset `K ⊆ X` in a proper metric space is contained in a closed ball centered at
`x₀` of radius `R ≥ max 1 r₀`. -/
theorem exists_closedBall_ge_le [ProperSpace X] (x₀ : X) (K : Compacts X) (r₀ : ℝ) :
    ∃ R : ℝ, max 1 r₀ ≤ R ∧ K ≤ ⟨_root_.Metric.closedBall x₀ R, isCompact_closedBall x₀ R⟩ := by
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall x₀
  refine ⟨max (max 1 r₀) R₀, le_max_left _ _, ?_⟩
  exact hR₀.trans (_root_.Metric.closedBall_subset_closedBall (le_max_right _ _))

/-- Canonical basepoint `w (rayTailEscapeTime w K)` in the complement `(K : Set X)ᶜ`. -/
noncomputable abbrev rayTailBasepoint (w : GeodesicRay x₀) (K : Compacts X) :
    ↥((K : Set X)ᶜ) :=
  ⟨w ⟨rayTailEscapeTime w K, mem_Ici.mpr (rayTailEscapeTime_nonneg w K)⟩,
    not_mem_of_rayTailEscapeTime_le w K le_rfl⟩

/-- Linear reparametrization of the geodesic ray segment `w([a, b])` inside `(K : Set X)ᶜ` for
`rayTailEscapeTime w K ≤ a ≤ b`. -/
noncomputable def rayTailPath (w : GeodesicRay x₀) {K : Compacts X} {a b : ℝ}
    (ha : rayTailEscapeTime w K ≤ a) (hab : a ≤ b) :
    Path (⟨w ⟨a, mem_Ici.mpr ((rayTailEscapeTime_nonneg w K).trans ha)⟩,
          not_mem_of_rayTailEscapeTime_le w K ha⟩ :
        ↥((K : Set X)ᶜ))
      ⟨w ⟨b, mem_Ici.mpr (((rayTailEscapeTime_nonneg w K).trans ha).trans hab)⟩,
        not_mem_of_rayTailEscapeTime_le w K (ha.trans hab)⟩ :=
  { toFun := fun u ↦
      ⟨w ⟨(1 - (u : ℝ)) * a + (u : ℝ) * b, mem_Ici.mpr (by
          have h1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
          have h2 : 0 ≤ a := (rayTailEscapeTime_nonneg w K).trans ha
          have h3 : 0 ≤ b := h2.trans hab
          exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg u.2.1 h3))⟩,
        not_mem_of_rayTailEscapeTime_le w K (by
          have hnn : 0 ≤ (u : ℝ) * (b - a) := mul_nonneg u.2.1 (sub_nonneg.mpr hab)
          linarith)⟩
    continuous_toFun := Continuous.subtype_mk
      (w.1.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _)) _
    source' := Subtype.ext (congrArg w (Subtype.ext (by simp)))
    target' := Subtype.ext (congrArg w (Subtype.ext (by simp))) }

/-- Underlying point in `X` of `rayTailPath w ha hab u`. -/
@[simp]
theorem rayTailPath_apply (w : GeodesicRay x₀) {K : Compacts X} {a b : ℝ}
    (ha : rayTailEscapeTime w K ≤ a) (hab : a ≤ b) (u : unitInterval) :
    (rayTailPath w ha hab u : X) =
      w ⟨(1 - (u : ℝ)) * a + (u : ℝ) * b,
        mem_Ici.mpr (add_nonneg
          (mul_nonneg (sub_nonneg.mpr (mem_Icc.mp u.2).2) ((rayTailEscapeTime_nonneg w K).trans ha))
          (mul_nonneg (mem_Icc.mp u.2).1
            (((rayTailEscapeTime_nonneg w K).trans ha).trans hab)))⟩ := by
  rfl

/-- `rayTailPath` over a degenerate interval `[a, a]` is homotopic to `Path.refl`. -/
theorem rayTailPath_refl_homotopic (w : GeodesicRay x₀) {K : Compacts X} {a : ℝ}
    (ha : rayTailEscapeTime w K ≤ a) :
    (rayTailPath w ha le_rfl).Homotopic (Path.refl _) := by
  have heq : rayTailPath w ha le_rfl = Path.refl _ := by
    ext u
    change w ⟨(1 - (u : ℝ)) * a + (u : ℝ) * a, _⟩ = w ⟨a, _⟩
    exact congrArg w (Subtype.ext (by ring))
  rw [heq]

/-- Concatenation of `rayTailPath` over `[a, b]` and `[b, c]` is endpoint-rel-homotopic to
`rayTailPath` over `[a, c]` in `(K : Set X)ᶜ`. -/
theorem rayTailPath_trans_homotopic (w : GeodesicRay x₀) {K : Compacts X} {a b c : ℝ}
    (ha : rayTailEscapeTime w K ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ((rayTailPath w ha hab).trans (rayTailPath w (ha.trans hab) hbc)).Homotopic
      (rayTailPath w ha (hab.trans hbc)) := by
  let p₁ := (rayTailPath w ha hab).trans (rayTailPath w (ha.trans hab) hbc)
  let p₂ := rayTailPath w ha (hab.trans hbc)
  let τ : unitInterval × unitInterval → ℝ := fun q ↦
    (1 - (q.1 : ℝ)) * (if (q.2 : ℝ) ≤ 1 / 2 then
        (1 - 2 * (q.2 : ℝ)) * a + (2 * (q.2 : ℝ)) * b
      else
        (2 - 2 * (q.2 : ℝ)) * b + (2 * (q.2 : ℝ) - 1) * c) +
      (q.1 : ℝ) * ((1 - (q.2 : ℝ)) * a + (q.2 : ℝ) * c)
  have hτ_cont : Continuous τ := by
    refine (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ?_).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          continuous_const).add ((continuous_subtype_val.comp continuous_snd).mul
          continuous_const))))
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun q hq ↦ by rw [hq]; ring)
    · exact ((continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).mul continuous_const).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
    · exact ((continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).mul continuous_const).add
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
          continuous_const).mul continuous_const)
  have hτ_ge : ∀ q : unitInterval × unitInterval, a ≤ τ q := fun q ↦ by
    dsimp only [τ]
    have hq1_0 : 0 ≤ (q.1 : ℝ) := q.1.2.1
    have hq1_1 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
    have hq2_0 : 0 ≤ (q.2 : ℝ) := q.2.2.1
    split_ifs with hle
    · have hmid : a ≤ (1 - 2 * (q.2 : ℝ)) * a + 2 * (q.2 : ℝ) * b := by nlinarith
      have hlin : a ≤ (1 - (q.2 : ℝ)) * a + (q.2 : ℝ) * c := by nlinarith
      nlinarith
    · push Not at hle
      have hmid : a ≤ (2 - 2 * (q.2 : ℝ)) * b + (2 * (q.2 : ℝ) - 1) * c := by nlinarith [q.2.2.2]
      have hlin : a ≤ (1 - (q.2 : ℝ)) * a + (q.2 : ℝ) * c := by nlinarith [q.2.2.2]
      nlinarith
  refine ⟨{
    toFun := fun q ↦
      ⟨w ⟨τ q, mem_Ici.mpr (((rayTailEscapeTime_nonneg w K).trans ha).trans (hτ_ge q))⟩,
        not_mem_of_rayTailEscapeTime_le w K (ha.trans (hτ_ge q))⟩
    continuous_toFun := Continuous.subtype_mk
      (w.1.continuous.comp (Continuous.subtype_mk hτ_cont _)) _
    map_zero_left := fun s ↦ Subtype.ext <| by
      change w ⟨τ (0, s), _⟩ = (p₁ s).1
      dsimp only [p₁]
      rw [Path.trans_apply]
      split_ifs with hs
      · exact congrArg w (Subtype.ext (by
          dsimp only [τ, rayTailPath]
          split_ifs
          simp))
      · exact congrArg w (Subtype.ext (by
          dsimp only [τ, rayTailPath]
          split_ifs
          change (1 - 0) * ((2 - 2 * (s : ℝ)) * b + (2 * (s : ℝ) - 1) * c) +
              0 * ((1 - (s : ℝ)) * a + (s : ℝ) * c) =
            (1 - (2 * (s : ℝ) - 1)) * b + (2 * (s : ℝ) - 1) * c
          ring))
    map_one_left := fun s ↦ Subtype.ext <|
      congrArg w (Subtype.ext (by dsimp only [τ, p₂, rayTailPath]; simp))
    prop' := fun t s hs ↦ by
      rcases hs with rfl | rfl
      · change _ = p₁ 0; rw [p₁.source]
        refine Subtype.ext (congrArg w (Subtype.ext ?_))
        dsimp only [τ]
        split_ifs with h0
        · change (1 - (t : ℝ)) * ((1 - 2 * 0) * a + 2 * 0 * b) +
              (t : ℝ) * ((1 - 0) * a + 0 * c) = a
          ring
        · exfalso; exact h0 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      · change _ = p₁ 1; rw [p₁.target]
        refine Subtype.ext (congrArg w (Subtype.ext ?_))
        dsimp only [τ]
        split_ifs with h1
        · exfalso; exact (show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num) h1
        · change (1 - (t : ℝ)) * ((2 - 2 * 1) * b + (2 * 1 - 1) * c) +
              (t : ℝ) * ((1 - 1) * a + 1 * c) = c
          ring }⟩

/-- Homotopic paths induce the same basepoint-change isomorphism on `FundamentalGroup`. -/
theorem fundamentalGroupMulEquivOfPath_congr {Y : Type*} [TopologicalSpace Y]
    {a b : Y} {p₁ p₂ : Path a b} (h : p₁.Homotopic p₂) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p₁ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p₂ := by
  refine MulEquiv.ext fun z ↦ ?_
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  have hq : Path.Homotopic.Quotient.mk p₁ = Path.Homotopic.Quotient.mk p₂ := Quotient.sound h
  rw [hq]

/-- Bonding homomorphism `π₁(X \ K₂, p_{K₂}(w)) →* π₁(X \ K₁, p_{K₁}(w))` induced by `K₁ ≤ K₂`. -/
noncomputable def rayTailBonding (w : GeodesicRay x₀) {K₁ K₂ : Compacts X} (h : K₁ ≤ K₂) :
    FundamentalGroup (↥((K₂ : Set X)ᶜ)) (rayTailBasepoint w K₂) →*
      FundamentalGroup (↥((K₁ : Set X)ᶜ)) (rayTailBasepoint w K₁) :=
  let incl : C(↥((K₂ : Set X)ᶜ), ↥((K₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h hm)⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (rayTailPath w le_rfl (rayTailEscapeTime_mono w h))).symm.toMonoidHom.comp
    (FundamentalGroup.mapOfEq incl rfl)

/-- `rayTailBonding` is the identity on `K ≤ K`. -/
theorem rayTailBonding_refl (w : GeodesicRay x₀) (K : Compacts X) :
    rayTailBonding w (le_rfl : K ≤ K) =
      MonoidHom.id (FundamentalGroup (↥((K : Set X)ᶜ)) (rayTailBasepoint w K)) := by
  refine MonoidHom.ext fun g ↦ ?_
  dsimp only [rayTailBonding, MonoidHom.comp_apply, MonoidHom.id_apply,
    MulEquiv.coe_toMonoidHom]
  have hid : FundamentalGroup.mapOfEq
      (⟨fun z : ↥((K : Set X)ᶜ) ↦ ⟨z.1, z.2⟩,
        Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥((K : Set X)ᶜ), ↥((K : Set X)ᶜ)))
      rfl g = g := by
    rw [FundamentalGroup.mapOfEq_apply]
    obtain ⟨q⟩ := g
    refine congrArg FundamentalGroup.fromPath ?_
    induction q using Quotient.inductionOn with
    | h γ => rfl
  rw [hid]
  have hp : rayTailPath w (K := K) le_rfl (rayTailEscapeTime_mono w le_rfl) = Path.refl _ := by
    ext u
    change w ⟨(1 - (u : ℝ)) * _ + (u : ℝ) * _, _⟩ = w ⟨_, _⟩
    exact congrArg w (Subtype.ext (by ring))
  rw [hp, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  rfl

/-- `rayTailBonding` is contravariantly functorial under `K₁ ≤ K₂ ≤ K₃`. -/
theorem rayTailBonding_trans (w : GeodesicRay x₀) {K₁ K₂ K₃ : Compacts X}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃) :
    rayTailBonding w (h₁₂.trans h₂₃) =
      (rayTailBonding w h₁₂).comp (rayTailBonding w h₂₃) := by
  let incl₁₂ : C(↥((K₂ : Set X)ᶜ), ↥((K₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h₁₂ hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let incl₂₃ : C(↥((K₃ : Set X)ᶜ), ↥((K₂ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h₂₃ hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let incl₁₃ : C(↥((K₃ : Set X)ᶜ), ↥((K₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 ((h₁₂.trans h₂₃) hm)⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  let γ₁₂ := rayTailPath w le_rfl (rayTailEscapeTime_mono w h₁₂)
  let γ₂₃ := rayTailPath w le_rfl (rayTailEscapeTime_mono w h₂₃)
  let γ₁₃ := rayTailPath w le_rfl (rayTailEscapeTime_mono w (h₁₂.trans h₂₃))
  refine MonoidHom.ext fun g ↦ ?_
  dsimp only [rayTailBonding, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hincl : FundamentalGroup.mapOfEq incl₁₃ rfl g =
      FundamentalGroup.mapOfEq incl₁₂ rfl (FundamentalGroup.mapOfEq incl₂₃ rfl g) := by
    simp only [FundamentalGroup.mapOfEq_apply]
    refine congrArg FundamentalGroup.fromPath ?_
    change (g.asHom.map incl₁₃).cast rfl rfl =
      ((g.asHom.map incl₂₃).cast rfl rfl |>.map incl₁₂).cast rfl rfl
    rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast,
      ← Path.Homotopic.Quotient.map_comp]
    rfl
  rw [hincl]
  have hmap_path : γ₂₃.map incl₁₂.continuous =
      rayTailPath w (rayTailEscapeTime_mono w h₁₂) (rayTailEscapeTime_mono w h₂₃) := by
    ext u; rfl
  have hrfl : ∀ (x : ↥((K₂ : Set X)ᶜ)) (h : FundamentalGroup (↥((K₂ : Set X)ᶜ)) x),
      FundamentalGroup.mapOfEq incl₁₂ (rfl : incl₁₂ x = ⟨x.1, fun hm ↦ x.2 (h₁₂ hm)⟩) h =
        FundamentalGroup.map incl₁₂ x h := by
    intro x h
    simp [FundamentalGroup.mapOfEq]
  have hnat : FundamentalGroup.mapOfEq incl₁₂ rfl
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂₃).symm
        (FundamentalGroup.mapOfEq incl₂₃ rfl g)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ₂₃.map incl₁₂.continuous)).symm
        (FundamentalGroup.mapOfEq incl₁₂ rfl (FundamentalGroup.mapOfEq incl₂₃ rfl g)) := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ₂₃.map incl₁₂.continuous)).injective
    rw [MulEquiv.apply_symm_apply]
    have hm := FundamentalGroup.map_fundamentalGroupMulEquivOfPath incl₁₂ γ₂₃
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂₃).symm
        (FundamentalGroup.mapOfEq incl₂₃ rfl g))
    rw [MulEquiv.apply_symm_apply] at hm
    rw [hrfl, hrfl]
    exact hm.symm
  rw [hnat, hmap_path]
  have hhom := rayTailPath_trans_homotopic w le_rfl
    (rayTailEscapeTime_mono w h₁₂) (rayTailEscapeTime_mono w h₂₃)
  have heq_equiv : FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁₃ =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁₂).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (rayTailPath w (rayTailEscapeTime_mono w h₁₂) (rayTailEscapeTime_mono w h₂₃))) := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact fundamentalGroupMulEquivOfPath_congr hhom.symm
  rw [heq_equiv]
  rfl

/-- Transporting from `w R` along `rayTailPath` (for `R ≥ rayTailEscapeTime w K₂`) commutes with
inclusion `(X \ K₂) ↪ (X \ K₁)` and `rayTailBonding w h`. -/
theorem rayTailBonding_comp_rayTailPath (w : GeodesicRay x₀) {K₁ K₂ : Compacts X}
    (h : K₁ ≤ K₂) {R : ℝ} (ht₂R : rayTailEscapeTime w K₂ ≤ R) :
    (rayTailBonding w h).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (rayTailPath w le_rfl ht₂R)).symm.toMonoidHom =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (rayTailPath w le_rfl ((rayTailEscapeTime_mono w h).trans ht₂R))).symm.toMonoidHom.comp
        (FundamentalGroup.mapOfEq
          (⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h hm)⟩,
            Continuous.subtype_mk continuous_subtype_val _⟩ :
            C(↥((K₂ : Set X)ᶜ), ↥((K₁ : Set X)ᶜ))) rfl) := by
  let incl : C(↥((K₂ : Set X)ᶜ), ↥((K₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let γ₂ := rayTailPath w le_rfl ht₂R
  let γ₁₂ := rayTailPath w le_rfl (rayTailEscapeTime_mono w h)
  let γ₁R := rayTailPath w le_rfl ((rayTailEscapeTime_mono w h).trans ht₂R)
  refine MonoidHom.ext fun g ↦ ?_
  dsimp only [rayTailBonding, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hmap_path : γ₂.map incl.continuous =
      rayTailPath w (rayTailEscapeTime_mono w h) ht₂R := by
    ext u; rfl
  have hrfl : ∀ (x : ↥((K₂ : Set X)ᶜ)) (z : FundamentalGroup (↥((K₂ : Set X)ᶜ)) x),
      FundamentalGroup.mapOfEq incl (rfl : incl x = ⟨x.1, fun hm ↦ x.2 (h hm)⟩) z =
        FundamentalGroup.map incl x z := by
    intro x z
    simp [FundamentalGroup.mapOfEq]
  have hnat : FundamentalGroup.mapOfEq incl rfl
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂).symm g) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ₂.map incl.continuous)).symm
        (FundamentalGroup.mapOfEq incl rfl g) := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ₂.map incl.continuous)).injective
    rw [MulEquiv.apply_symm_apply]
    have hm := FundamentalGroup.map_fundamentalGroupMulEquivOfPath incl γ₂
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂).symm g)
    rw [MulEquiv.apply_symm_apply] at hm
    rw [hrfl, hrfl]
    exact hm.symm
  rw [hnat, hmap_path]
  have hhom := rayTailPath_trans_homotopic w le_rfl (rayTailEscapeTime_mono w h) ht₂R
  have heq_equiv : FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁R =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁₂).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (rayTailPath w (rayTailEscapeTime_mono w h) ht₂R)) := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact fundamentalGroupMulEquivOfPath_congr hhom.symm
  rw [heq_equiv]
  rfl

variable (X) in
/-- Inverse-limit subgroup of coherent threads in `∏_{K : Compacts X} π₁(X \ K, p_K(w))`. -/
noncomputable def rayTailPiOneSubgroup (w : GeodesicRay x₀) :
    Subgroup (∀ K : Compacts X,
      FundamentalGroup (↥((K : Set X)ᶜ)) (rayTailBasepoint w K)) where
  carrier := { s | ∀ ⦃K₁ K₂ : Compacts X⦄ (h : K₁ ≤ K₂),
    rayTailBonding w h (s K₂) = s K₁ }
  one_mem' _ _ _ := map_one _
  mul_mem' {a b} ha hb K₁ K₂ h := by
    simp only [Pi.mul_apply, map_mul, ha h, hb h]
  inv_mem' {a} ha K₁ K₂ h := by
    simp only [Pi.inv_apply, map_inv, ha h]

variable (X) in
/-- The **fundamental group at infinity** `π₁^∞(X, w)` along a geodesic ray `w`. -/
abbrev RayFundamentalGroupAtInfinity (w : GeodesicRay x₀) : Type u :=
  rayTailPiOneSubgroup X w

/-- Membership criterion for `PaperLib.Metric.rayTailPiOneSubgroup`. -/
theorem mem_rayTailPiOneSubgroup_iff {w : GeodesicRay x₀}
    (s : ∀ K : Compacts X,
      FundamentalGroup (↥((K : Set X)ᶜ)) (rayTailBasepoint w K)) :
    s ∈ rayTailPiOneSubgroup X w ↔
      ∀ ⦃K₁ K₂ : Compacts X⦄ (h : K₁ ≤ K₂), rayTailBonding w h (s K₂) = s K₁ :=
  Iff.rfl

end PiOneAtInfinity

end Metric

end PaperLib
