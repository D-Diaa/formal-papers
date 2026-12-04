/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.AlgebraicTopology.Homotopy.Relative.BasepointChange

import PaperLib.Topology.Covering.DoubleCover
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering

/-!
# Relative Homotopy Lifting and Isomorphisms under Covering Maps

This module connects cubical relative homotopy groups (`TauCeti.RelGenLoop`,
`TauCeti.RelGenLoop.const`, `TauCeti.RelGenLoop.HomotopyAlong`, `TauCeti.RelHomotopyGroup`,
`TauCeti.RelHomotopyGroup.transport`) with Mathlib's covering-space homotopy lifting
(`IsCoveringMap`, `IsCoveringMap.liftHomotopy`, `IsCoveringMap.liftPath`,
`IsCoveringMap.eq_of_comp_eq`).

## Main definitions

* `PaperLib.AlgebraicTopology.Homotopy.relOpenBox`:
  the open-box face `J^N = ({1} × I^N) ∪ (I × ∂I^N) ⊆ I × I^N`.
* `PaperLib.AlgebraicTopology.Homotopy.coveringPreimageBasedPair`,
  `PaperLib.AlgebraicTopology.Homotopy.coveringTargetBasedPair`,
  `PaperLib.AlgebraicTopology.Homotopy.coveringPairHom`:
  the based topological pairs `(E, p⁻¹(A), e₀)` and `(X, A, p e₀)` and the canonical morphism
  induced by a covering map `p : E → X` with `e₀ ∈ p ⁻¹' A`.
* `PaperLib.AlgebraicTopology.Homotopy.relGenLoopLiftOfCovering`,
  `PaperLib.AlgebraicTopology.Homotopy.relGenLoopCoveringEquiv`:
  unique lifting of relative cubes along `p` and the resulting equivalence of cube spaces.
* `PaperLib.AlgebraicTopology.Homotopy.liftPathInPreimage`,
  `PaperLib.AlgebraicTopology.Homotopy.liftHomotopyAlongOfCovering`:
  unique lifting of basepoint paths in `A` and moving-basepoint relative homotopies
  `RelGenLoop.HomotopyAlong γ`.
* `PaperLib.AlgebraicTopology.Homotopy.coveringMapRelativeHomotopyEquiv`,
  `PaperLib.AlgebraicTopology.Homotopy.coveringMapRelativeHomotopyIso`,
  `PaperLib.AlgebraicTopology.Homotopy.coveringMapRelativeHomotopyPiSuccIso`:
  the pointed bijection `RelHomotopyGroup N (E, p⁻¹(A), e₀) ≃ RelHomotopyGroup N (X, A, p e₀)`
  for every `N` (including empty `N`) and group isomorphism `≃*` for `[Nonempty N] [DecidableEq N]`.

## Main results

* `PaperLib.AlgebraicTopology.Homotopy.isPathConnected_relOpenBox`:
  `relOpenBox N` is path-connected for every index type `N`.
* `PaperLib.AlgebraicTopology.Homotopy.relGenLoop_lift_unique_of_covering`:
  unique relative cube lifting along any covering map `p : E → X`.
* `PaperLib.AlgebraicTopology.Homotopy.liftPathInPreimage_unique`:
  uniqueness of lifted basepoint paths in `p ⁻¹' A`.
* `PaperLib.AlgebraicTopology.Homotopy.homotopyAlong_equivRel_transport`,
  `PaperLib.AlgebraicTopology.Homotopy.relGenLoop_homotopic_iff_of_covering`:
  equivariance of basepoint-change transport and equivalence of relative homotopies under covering
  maps.
* `PaperLib.AlgebraicTopology.Homotopy.boundary_coveringMapRelativeHomotopyEquiv`,
  `PaperLib.AlgebraicTopology.Homotopy.boundaryHom_comp_coveringMapRelativeHomotopyIso`:
  compatibility with the long exact sequence connecting maps.
* `PaperLib.AlgebraicTopology.Homotopy.addCircleUniversalCoverRelativeHomotopyIso`,
  `PaperLib.AlgebraicTopology.Homotopy.addCircleDoubleCoverRelativeHomotopyIso`,
  `PaperLib.AlgebraicTopology.Homotopy.nontrivial_addCircleUniversalCover_piOneRel`:
  concrete circle-covering applications on `ℝ → AddCircle (1 : ℝ)` and `z ↦ (2 : ℕ) • z`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.1 (Proposition 4.1 and
  relative homotopy lifting for covering projections).
* E. H. Spanier, *Algebraic Topology*, Springer-Verlag, New York, 1981 (originally 1966).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer-Verlag,
  New York, 1993.
-/

public section

noncomputable section

open CategoryTheory Set Topology TauCeti
open scoped unitInterval Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy

universe u v w

/-! ### 1. Reverse Unit-Interval Helpers and Path-Connectedness of the Open Box `J^n` -/

section OpenBoxJ

/-- Reversal symmetry on the unit interval as a continuous map `s ↦ σ s = 1 - s`. -/
private def symmMap : C(I, I) := ⟨σ, unitInterval.continuous_symm⟩

private theorem symmMap_apply (s : I) : symmMap s = σ s := rfl

/-- The open-box face `J^N = { (s, t) : I × I^N | s = 1 ∨ t ∈ Cube.boundary N }` on which a
relative cube `RelGenLoop N X` takes the constant basepoint value. -/
@[expose]
def relOpenBox (N : Type v) : Set (I × (I^N)) :=
  {y | y.1 = 1 ∨ y.2 ∈ Cube.boundary N}

/-- Membership characterization for the open-box face `relOpenBox N`. -/
@[simp, grind =]
theorem mem_relOpenBox_iff (N : Type v) {y : I × (I^N)} :
    y ∈ relOpenBox N ↔ y.1 = 1 ∨ y.2 ∈ Cube.boundary N :=
  Iff.rfl

/-- The top corner `(1, 0)` always lies in `relOpenBox N`. -/
theorem topZero_mem_relOpenBox (N : Type v) : ((1, 0) : I × (I^N)) ∈ relOpenBox N :=
  Or.inl rfl

/-- The open box `relOpenBox N` is path-connected for *every* index type `N`, including `N = ∅`
(where `relOpenBox Empty = {(1, 0)}`) and any `[Nontrivial N]` or `[Subsingleton N]`. -/
theorem isPathConnected_relOpenBox (N : Type v) : IsPathConnected (relOpenBox N) := by
  refine ⟨(1, 0), topZero_mem_relOpenBox N, ?_⟩
  rintro ⟨s, t⟩ (rfl | ⟨i, hi⟩)
  · obtain ⟨γ, _⟩ := TauCeti.isPathConnected_cube.joinedIn (0 : I^N) (mem_univ _) t (mem_univ _)
    exact ⟨(Path.refl (1 : I)).prod γ, fun _ ↦ Or.inl rfl⟩
  · let seg₁ : Path (1 : I) s :=
      { toFun := fun r ↦ Set.Icc.convexComb 1 s r
        continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        source' := Set.Icc.convexComb_zero _ _
        target' := Set.Icc.convexComb_one _ _ }
    have h1 : JoinedIn (relOpenBox N) (1, t) (s, t) :=
      ⟨seg₁.prod (Path.refl t), fun _ ↦ Or.inr ⟨i, hi⟩⟩
    obtain ⟨γ, _⟩ := TauCeti.isPathConnected_cube.joinedIn (0 : I^N) (mem_univ _) t (mem_univ _)
    have h0 : JoinedIn (relOpenBox N) (1, 0) (1, t) :=
      ⟨(Path.refl (1 : I)).prod γ, fun _ ↦ Or.inl rfl⟩
    exact h0.trans h1

/-- In particular, `relOpenBox N` is a preconnected subtype for every `N`. -/
instance instPreconnectedSpaceRelOpenBox (N : Type v) : PreconnectedSpace (relOpenBox N) :=
  isPreconnected_iff_preconnectedSpace.mp (isPathConnected_relOpenBox N).isConnected.isPreconnected

end OpenBoxJ

/-! ### 2. Based Pairs of Subsets and Preimages under Covering Maps -/

section CoveringPair

/-- The based topological pair `(E, p⁻¹(A), e₀)` associated to a map `p : E → X`, a subset
`A ⊆ X`, and a point `e₀ ∈ p ⁻¹' A`. -/
@[expose]
def coveringPreimageBasedPair {E : Type u} {X : Type*} [TopologicalSpace E] (p : E → X)
    (A : Set X) (e₀ : p ⁻¹' A) : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of E) (p ⁻¹' A), e₀⟩

/-- The based topological pair `(X, A, a₀)` with `a₀ = ⟨p e₀, e₀.2⟩`. -/
@[expose]
def coveringTargetBasedPair {E : Type*} {X : Type u} [TopologicalSpace X] (p : E → X)
    (A : Set X) (e₀ : p ⁻¹' A) : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of X) A, ⟨p e₀.1, e₀.2⟩⟩

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- The canonical morphism of based pairs `(E, p⁻¹(A), e₀) ⟶ (X, A, p e₀)` induced by a
continuous map `p : E → X`. -/
@[expose]
def coveringPairHom {p : E → X} (hp : Continuous p) (A : Set X) (e₀ : p ⁻¹' A) :
    coveringPreimageBasedPair p A e₀ ⟶ coveringTargetBasedPair p A e₀ where
  toTopPairHom :=
    TopPair.ofSubsetMap (X := TopCat.of E) (Y := TopCat.of X) (TopCat.ofHom ⟨p, hp⟩)
      fun _ hx ↦ hx
  map_basepoint := by
    apply Subtype.ext
    exact TopPair.ofSubsetMap_snd_apply (X := TopCat.of E) (Y := TopCat.of X)
      (TopCat.ofHom ⟨p, hp⟩) (fun _ hx ↦ hx) e₀

/-- Ambient evaluation of `coveringPairHom` equals `p`. -/
@[simp, grind =]
theorem coveringPairHom_fst_apply {p : E → X} (hp : Continuous p) (A : Set X) (e₀ : p ⁻¹' A)
    (e : E) :
    TopPair.Hom.fst (coveringPairHom hp A e₀).toTopPairHom e = p e :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of E) (Y := TopCat.of X)
    (TopCat.ofHom ⟨p, hp⟩) (fun _ hx ↦ hx) e

/-- Subspace evaluation of `coveringPairHom` coerces to `p`. -/
theorem coveringPairHom_snd_coe {p : E → X} (hp : Continuous p) (A : Set X) (e₀ : p ⁻¹' A)
    (e : p ⁻¹' A) :
    (TopPair.Hom.snd (coveringPairHom hp A e₀).toTopPairHom e).1 = p e.1 :=
  TopPair.ofSubsetMap_snd_apply (X := TopCat.of E) (Y := TopCat.of X)
    (TopCat.ofHom ⟨p, hp⟩) (fun _ hx ↦ hx) e

/-- Pointwise evaluation of `RelGenLoop.map` along `coveringPairHom`. -/
@[grind =]
theorem relGenLoop_map_coveringPairHom_apply {N : Type v} {p : E → X} (hp : Continuous p)
    (A : Set X) (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringPreimageBasedPair p A e₀))
    (y : I × (I^N)) :
    RelGenLoop.map (coveringPairHom hp A e₀) q y = p (q y) := by
  rw [RelGenLoop.map_apply]
  exact coveringPairHom_fst_apply hp A e₀ (q y)

/-- Basepoint-change isomorphism between `(X, A, ⟨p e₁, e₁.2⟩)` and `(X, A, a₁)` when
`(⟨p e₁, e₁.2⟩ : A) = a₁`. -/
@[expose]
def targetBasedPairEqIso (A : Set X) {a a' : A} (h : a = a') :
    (⟨TopPair.ofSubset (X := TopCat.of X) A, a⟩ : BasedTopPair.{u}) ≅
      ⟨TopPair.ofSubset (X := TopCat.of X) A, a'⟩ where
  hom := ⟨𝟙 _, h⟩
  inv := ⟨𝟙 _, h.symm⟩
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

/-- Ambient action of `targetBasedPairEqIso` is the identity. -/
@[simp, grind =]
theorem targetBasedPairEqIso_hom_fst_apply (A : Set X) {a a' : A} (h : a = a') (x : X) :
    TopPair.Hom.fst (targetBasedPairEqIso A h).hom.toTopPairHom x = x :=
  rfl

end CoveringPair

/-! ### 3. Unique Lifting of Relative Cubes along a Covering Map -/

section RelCubeLift

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Lift a continuous map `q : C(I × I^N, X)` backwards along the `I`-coordinate starting at `e₀`
on `{1} × I^N`, i.e., lift `(s, t) ↦ q (σ s, t)` forward from `s = 0` and precompose with
`(s, t) ↦ (σ s, t)`. -/
private def liftBackwardCube (hp : IsCoveringMap p) {N : Type v} (q : C(I × (I^N), X))
    (e₀ : E) (hq1 : ∀ t : I^N, q (1, t) = p e₀) : C(I × (I^N), E) :=
  let qRev : C(I × (I^N), X) := q.comp (symmMap.prodMap (ContinuousMap.id (I^N)))
  let liftRev : C(I × (I^N), E) :=
    hp.liftHomotopy qRev (ContinuousMap.const (I^N) e₀) fun t ↦ by
      simpa [qRev, symmMap_apply] using hq1 t
  liftRev.comp (symmMap.prodMap (ContinuousMap.id (I^N)))

private theorem apply_liftBackwardCube (hp : IsCoveringMap p) {N : Type v} (q : C(I × (I^N), X))
    (e₀ : E) (hq1 : ∀ t : I^N, q (1, t) = p e₀) (y : I × (I^N)) :
    p (liftBackwardCube hp q e₀ hq1 y) = q y := by
  dsimp only [liftBackwardCube, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
    ContinuousMap.id_apply]
  have h1 := congrFun (hp.liftHomotopy_lifts
    (q.comp (symmMap.prodMap (ContinuousMap.id (I^N)))) (ContinuousMap.const (I^N) e₀)
    (fun t ↦ by simpa [symmMap_apply] using hq1 t)) (symmMap y.1, y.2)
  simpa [symmMap_apply, unitInterval.symm_symm] using h1

private theorem liftBackwardCube_one (hp : IsCoveringMap p) {N : Type v} (q : C(I × (I^N), X))
    (e₀ : E) (hq1 : ∀ t : I^N, q (1, t) = p e₀) (t : I^N) :
    liftBackwardCube hp q e₀ hq1 (1, t) = e₀ := by
  dsimp only [liftBackwardCube, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
    ContinuousMap.id_apply]
  change (hp.liftHomotopy (q.comp (symmMap.prodMap (ContinuousMap.id (I^N))))
    (ContinuousMap.const (I^N) e₀) _) (σ 1, t) = e₀
  rw [unitInterval.symm_one]
  exact hp.liftHomotopy_zero _ _ _ t

private theorem liftBackwardCube_of_mem_relOpenBox (hp : IsCoveringMap p) {N : Type v}
    (q : C(I × (I^N), X)) (e₀ : E)
    (hqJ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → q (s, t) = p e₀)
    {s : I} {t : I^N} (hst : s = 1 ∨ t ∈ Cube.boundary N) :
    liftBackwardCube hp q e₀ (fun t' ↦ hqJ 1 t' (Or.inl rfl)) (s, t) = e₀ := by
  let hq1 : ∀ t' : I^N, q (1, t') = p e₀ := fun t' ↦ hqJ 1 t' (Or.inl rfl)
  let g : C(relOpenBox N, E) :=
    (liftBackwardCube hp q e₀ hq1).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hconst : g ⟨(s, t), hst⟩ = g ⟨(1, 0), topZero_mem_relOpenBox N⟩ :=
    hp.const_of_comp g.continuous (fun u v ↦ by
      change p (liftBackwardCube hp q e₀ hq1 u.1) = p (liftBackwardCube hp q e₀ hq1 v.1)
      rw [apply_liftBackwardCube hp q e₀ hq1 u.1, apply_liftBackwardCube hp q e₀ hq1 v.1,
        hqJ u.1.1 u.1.2 u.2, hqJ v.1.1 v.1.2 v.2])
      ⟨(s, t), hst⟩ ⟨(1, 0), topZero_mem_relOpenBox N⟩
  exact hconst.trans (liftBackwardCube_one hp q e₀ hq1 0)

private def relGenLoopTargetMap {N : Type v} {A : Set X} (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) : C(I × (I^N), X) :=
  ⟨fun y ↦ q y, (q : C(I × (I^N), (coveringTargetBasedPair p A e₀).pair.fst)).continuous⟩

omit [TopologicalSpace E] in
private theorem relGenLoopTargetMap_apply {N : Type v} {A : Set X} (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) (y : I × (I^N)) :
    relGenLoopTargetMap e₀ q y = q y :=
  rfl

omit [TopologicalSpace E] in
private theorem relGenLoopTarget_apply_one {N : Type v} {A : Set X} (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) (t : I^N) :
    relGenLoopTargetMap e₀ q (1, t) = p e₀.1 :=
  RelGenLoop.apply_one q t

omit [TopologicalSpace E] in
private theorem relGenLoopTarget_apply_openBox {N : Type v} {A : Set X} (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) (s : I) (t : I^N)
    (h : s = 1 ∨ t ∈ Cube.boundary N) :
    relGenLoopTargetMap e₀ q (s, t) = p e₀.1 :=
  (RelGenLoop.mem_iff.1 q.2).2 s t h

/-- Construct the lift of a relative cube `q ∈ RelGenLoop N (X, A, p e₀)` to a relative cube of
`(E, p⁻¹(A), e₀)`. -/
def relGenLoopLiftOfCovering (hp : IsCoveringMap p) {N : Type v} {A : Set X} (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) :
    RelGenLoop N (coveringPreimageBasedPair p A e₀) :=
  RelGenLoop.mk
    (liftBackwardCube hp (relGenLoopTargetMap e₀ q) e₀.1 (relGenLoopTarget_apply_one e₀ q))
    (fun t ↦ by
      have h0 : liftBackwardCube hp (relGenLoopTargetMap e₀ q) e₀.1
          (relGenLoopTarget_apply_one e₀ q) (0, t) ∈ p ⁻¹' A := by
        rw [mem_preimage,
          apply_liftBackwardCube hp (relGenLoopTargetMap e₀ q) e₀.1
            (relGenLoopTarget_apply_one e₀ q) (0, t),
          relGenLoopTargetMap_apply]
        obtain ⟨a, ha⟩ := RelGenLoop.apply_zero_mem_range q t
        have ha' : Subtype.val a = q (0, t) := ha
        rw [← ha']
        exact a.2
      exact mem_range.2 ⟨⟨_, h0⟩, rfl⟩)
    (fun s t hst ↦
      liftBackwardCube_of_mem_relOpenBox hp (relGenLoopTargetMap e₀ q) e₀.1
        (relGenLoopTarget_apply_openBox e₀ q) hst)

/-- The lifted relative cube projects pointwise to `q`. -/
theorem relGenLoopLiftOfCovering_apply_proj (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) (y : I × (I^N)) :
    p (relGenLoopLiftOfCovering hp e₀ q y) = q y := by
  let g : C(I × (I^N), (coveringPreimageBasedPair p A e₀).pair.fst) :=
    liftBackwardCube hp (relGenLoopTargetMap e₀ q) e₀.1 (relGenLoopTarget_apply_one e₀ q)
  have hmk : relGenLoopLiftOfCovering hp e₀ q y = g y :=
    RelGenLoop.mk_apply g _ _ y
  exact (congrArg p hmk).trans
    ((apply_liftBackwardCube hp (relGenLoopTargetMap e₀ q) e₀.1
      (relGenLoopTarget_apply_one e₀ q) y).trans (relGenLoopTargetMap_apply e₀ q y))

/-- Pushing forward the lifted relative cube recovers `q`. -/
@[simp, grind =]
theorem map_relGenLoopLiftOfCovering (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) :
    RelGenLoop.map (coveringPairHom hp.continuous A e₀) (relGenLoopLiftOfCovering hp e₀ q) = q := by
  ext y
  exact (relGenLoop_map_coveringPairHom_apply hp.continuous A e₀ _ y).trans
    (relGenLoopLiftOfCovering_apply_proj hp e₀ q y)

/-- Lifting the pushforward of a relative cube in `E` recovers the original relative cube in `E`,
since `I × I^N` is connected and both agree at `(1, 0)`. -/
@[simp, grind =]
theorem relGenLoopLiftOfCovering_map (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringPreimageBasedPair p A e₀)) :
    relGenLoopLiftOfCovering hp e₀ (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q) = q := by
  ext y
  have hcont1 : Continuous
      (relGenLoopLiftOfCovering hp e₀ (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q) :
        I × (I^N) → E) :=
    ContinuousMap.continuous _
  have hcont2 : Continuous (q : I × (I^N) → E) := ContinuousMap.continuous _
  refine congrFun (hp.eq_of_comp_eq hcont1 hcont2 ?_ (1, 0) ?_) y
  · ext z
    exact (relGenLoopLiftOfCovering_apply_proj hp e₀ _ z).trans
      (relGenLoop_map_coveringPairHom_apply hp.continuous A e₀ q z)
  · exact (RelGenLoop.apply_one (relGenLoopLiftOfCovering hp e₀ _) 0).trans
      (RelGenLoop.apply_one q 0).symm

/-- **Unique Relative Cube Lifting**: for a covering map `p : E → X`, subset `A ⊆ X`, and basepoint
lift `e₀ ∈ p ⁻¹' A`, every relative cube `q ∈ RelGenLoop N (X, A, p e₀)` admits a unique lift
`q' ∈ RelGenLoop N (E, p⁻¹(A), e₀)` with `p ∘ q' = q`. Works for every index type `N`. -/
theorem relGenLoop_lift_unique_of_covering (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) :
    ∃! q' : RelGenLoop N (coveringPreimageBasedPair p A e₀),
      RelGenLoop.map (coveringPairHom hp.continuous A e₀) q' = q := by
  refine ⟨relGenLoopLiftOfCovering hp e₀ q, map_relGenLoopLiftOfCovering hp e₀ q, ?_⟩
  intro q' hq'
  rw [← hq', relGenLoopLiftOfCovering_map]

/-- Two relative cubes in `(E, p⁻¹(A), e₀)` that project to the same relative cube in `(X, A, p e₀)`
are equal. -/
theorem relGenLoop_eq_of_map_coveringPairHom_eq (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {q₁ q₂ : RelGenLoop N (coveringPreimageBasedPair p A e₀)}
    (h : RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₁ =
      RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₂) : q₁ = q₂ := by
  rw [← relGenLoopLiftOfCovering_map hp e₀ q₁, ← relGenLoopLiftOfCovering_map hp e₀ q₂, h]

/-- Lifting the constant relative cube yields the constant relative cube. -/
@[simp, grind =]
theorem relGenLoopLiftOfCovering_const (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) :
    relGenLoopLiftOfCovering hp e₀ (RelGenLoop.const :
        RelGenLoop N (coveringTargetBasedPair p A e₀)) = RelGenLoop.const := by
  apply relGenLoop_eq_of_map_coveringPairHom_eq hp e₀
  rw [map_relGenLoopLiftOfCovering, RelGenLoop.map_const]

/-- Equivalence between spaces of relative cubes `RelGenLoop N (E, p⁻¹(A), e₀)` and
`RelGenLoop N (X, A, p e₀)` induced by `coveringPairHom hp.continuous A e₀`. -/
@[expose]
def relGenLoopCoveringEquiv (hp : IsCoveringMap p) (N : Type v) (A : Set X) (e₀ : p ⁻¹' A) :
    RelGenLoop N (coveringPreimageBasedPair p A e₀) ≃
      RelGenLoop N (coveringTargetBasedPair p A e₀) where
  toFun := RelGenLoop.map (coveringPairHom hp.continuous A e₀)
  invFun := relGenLoopLiftOfCovering hp e₀
  left_inv := relGenLoopLiftOfCovering_map hp e₀
  right_inv := map_relGenLoopLiftOfCovering hp e₀

/-- Forward evaluation of `relGenLoopCoveringEquiv`. -/
@[simp, grind =]
theorem relGenLoopCoveringEquiv_apply (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringPreimageBasedPair p A e₀)) :
    relGenLoopCoveringEquiv hp N A e₀ q = RelGenLoop.map (coveringPairHom hp.continuous A e₀) q :=
  rfl

/-- Inverse evaluation of `relGenLoopCoveringEquiv`. -/
@[simp, grind =]
theorem relGenLoopCoveringEquiv_symm_apply (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) :
    (relGenLoopCoveringEquiv hp N A e₀).symm q = relGenLoopLiftOfCovering hp e₀ q :=
  rfl

end RelCubeLift

/-! ### 4. Lifting Homotopies, `HomotopyAlong`, and Basepoint-Change Transport -/

section HomotopyAlongLift

section PathLift

private def liftPathBaseMap {E : Type u} {X : Type w} [TopologicalSpace X] {p : E → X}
    {A : Set X} (e₀ : p ⁻¹' A) {b : A}
    (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) : C(I, X) :=
  ⟨fun t ↦ (γ t).1, continuous_subtype_val.comp γ.continuous⟩

private theorem liftPathBaseMap_zero {E : Type u} {X : Type w} [TopologicalSpace X] {p : E → X}
    {A : Set X} (e₀ : p ⁻¹' A) {b : A}
    (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) : liftPathBaseMap e₀ γ 0 = p e₀.1 :=
  congrArg Subtype.val γ.source

private theorem liftPathBaseMap_mem {E : Type u} {X : Type w} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A) {b : A}
    (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) (t : I) :
    hp.liftPath (liftPathBaseMap e₀ γ) e₀.1 (liftPathBaseMap_zero e₀ γ) t ∈ p ⁻¹' A := by
  rw [mem_preimage]
  have hl := congrFun (hp.liftPath_lifts (liftPathBaseMap e₀ γ) e₀.1
    (liftPathBaseMap_zero e₀ γ)) t
  change p (hp.liftPath (liftPathBaseMap e₀ γ) e₀.1 (liftPathBaseMap_zero e₀ γ) t) =
    (γ t).1 at hl
  rw [hl]
  exact (γ t).2

variable {E : Type u} {X : Type w} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Lift a continuous path `γ : Path (⟨p e₀, e₀.2⟩ : A) b` in `A` to a path in `p ⁻¹' A` starting at
`e₀ : p ⁻¹' A`. -/
private def liftPathPreimage (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) :
    { Γ : C(I, p ⁻¹' A) // Γ 0 = e₀ ∧ ∀ t : I, p (Γ t).1 = (γ t).1 } :=
  ⟨⟨fun t ↦ ⟨hp.liftPath (liftPathBaseMap e₀ γ) e₀.1 (liftPathBaseMap_zero e₀ γ) t,
      liftPathBaseMap_mem hp e₀ γ t⟩,
    (hp.liftPath (liftPathBaseMap e₀ γ) e₀.1 (liftPathBaseMap_zero e₀ γ)).continuous.subtype_mk
      _⟩,
    Subtype.ext (hp.liftPath_zero (liftPathBaseMap e₀ γ) e₀.1 (liftPathBaseMap_zero e₀ γ)),
    fun t ↦
      congrFun (hp.liftPath_lifts (liftPathBaseMap e₀ γ) e₀.1 (liftPathBaseMap_zero e₀ γ)) t⟩

/-- Endpoint of the lifted path in `p ⁻¹' A`. -/
def liftPathPreimageTarget (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) : p ⁻¹' A :=
  (liftPathPreimage hp e₀ γ).1 1

/-- Projecting the lifted path endpoint `liftPathPreimageTarget hp e₀ γ` along `p` recovers
`b.1`. -/
theorem liftPathPreimageTarget_proj (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) :
    p (liftPathPreimageTarget hp e₀ γ).1 = b.1 :=
  ((liftPathPreimage hp e₀ γ).2.2 1).trans (congrArg Subtype.val γ.target)

/-- Coercing the image of `liftPathPreimageTarget hp e₀ γ` under `p` to `A` equals `b`. -/
theorem liftPathPreimageTarget_coe (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) :
    (⟨p (liftPathPreimageTarget hp e₀ γ).1, (liftPathPreimageTarget hp e₀ γ).2⟩ : A) = b :=
  Subtype.ext (liftPathPreimageTarget_proj hp e₀ γ)

/-- The lifted path `Path e₀ (liftPathPreimageTarget hp e₀ γ)` in `p ⁻¹' A`. -/
def liftPathInPreimage (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) :
    Path e₀ (liftPathPreimageTarget hp e₀ γ) where
  toContinuousMap := (liftPathPreimage hp e₀ γ).1
  source' := (liftPathPreimage hp e₀ γ).2.1
  target' := rfl

/-- Projecting `liftPathInPreimage hp e₀ γ` along `p` agrees pointwise with `γ`. -/
theorem liftPathInPreimage_apply_proj (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) (t : I) :
    p (liftPathInPreimage hp e₀ γ t).1 = (γ t).1 :=
  (liftPathPreimage hp e₀ γ).2.2 t

/-- Projection of `liftPathInPreimage hp e₀ γ` to `A` agrees with `γ`. -/
theorem liftPathInPreimage_apply_snd (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) (t : I) :
    (⟨p (liftPathInPreimage hp e₀ γ t).1, (liftPathInPreimage hp e₀ γ t).2⟩ : A) = γ t :=
  Subtype.ext (liftPathInPreimage_apply_proj hp e₀ γ t)

/-- Uniqueness of path lifting in `p ⁻¹' A`: any path `Γ : Path e₀ e₁` in `p ⁻¹' A` whose
projection along `p` agrees with `γ` coincides pointwise with `liftPathInPreimage hp e₀ γ`. -/
theorem liftPathInPreimage_unique (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A)
    {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) {e₁ : p ⁻¹' A} (Γ : Path e₀ e₁)
    (hΓ : ∀ t : I, p (Γ t).1 = (γ t).1) (t : I) :
    Γ t = liftPathInPreimage hp e₀ γ t := by
  apply Subtype.ext
  refine congrFun (hp.eq_of_comp_eq
    (continuous_subtype_val.comp Γ.continuous)
    (continuous_subtype_val.comp (liftPathInPreimage hp e₀ γ).continuous)
    (funext fun s ↦ (hΓ s).trans (liftPathInPreimage_apply_proj hp e₀ γ s).symm)
    0 ?_) t
  exact (congrArg Subtype.val Γ.source).trans
    (congrArg Subtype.val (liftPathInPreimage hp e₀ γ).source).symm

/-- Lifting a constant path in `A` keeps the entire lifted path constant at `e₀`. -/
theorem liftPathInPreimage_refl (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A) (t : I) :
    liftPathInPreimage hp e₀ (Path.refl (⟨p e₀.1, e₀.2⟩ : A)) t = e₀ := by
  apply Subtype.ext
  let γ0 : Path (⟨p e₀.1, e₀.2⟩ : A) (⟨p e₀.1, e₀.2⟩ : A) := Path.refl (⟨p e₀.1, e₀.2⟩ : A)
  have hconst : (liftPathInPreimage hp e₀ γ0 t).1 =
      (liftPathInPreimage hp e₀ γ0 0).1 :=
    hp.const_of_comp (continuous_subtype_val.comp (liftPathInPreimage hp e₀ γ0).continuous)
      (fun a b ↦
        (liftPathInPreimage_apply_proj hp e₀ γ0 a).trans
          (liftPathInPreimage_apply_proj hp e₀ γ0 b).symm) t 0
  exact hconst.trans (congrArg Subtype.val (liftPathInPreimage hp e₀ γ0).source)

/-- Lifting a constant path in `A` yields the constant endpoint in `p ⁻¹' A`. -/
theorem liftPathPreimageTarget_refl (hp : IsCoveringMap p) {A : Set X} (e₀ : p ⁻¹' A) :
    liftPathPreimageTarget hp e₀ (Path.refl (⟨p e₀.1, e₀.2⟩ : A)) = e₀ :=
  liftPathInPreimage_refl hp e₀ 1

end PathLift

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

private def liftHomotopyAlongRevMap {N : Type v} {A : Set X} (e₀ : p ⁻¹' A) {b : A}
    {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b} {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) : C(I × (I × (I^N)), X) :=
  ⟨fun q ↦ H.toHomotopy (q.2.1, (σ q.1, q.2.2)),
    H.toHomotopy.continuous.comp
      (continuous_snd.fst.prodMk
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd.snd))⟩

private def liftHomotopyAlongBaseSlice (hp : IsCoveringMap p) (N : Type v) {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} (γ : Path (⟨p e₀.1, e₀.2⟩ : A) b) : C(I × (I^N), E) :=
  ⟨fun a ↦ (liftPathInPreimage hp e₀ γ a.1).1, by fun_prop⟩

private theorem liftHomotopyAlongRevMap_zero (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) (a : I × (I^N)) :
    liftHomotopyAlongRevMap e₀ H (0, a) = p (liftHomotopyAlongBaseSlice hp N e₀ γ a) := by
  change H.toHomotopy (a.1, (σ 0, a.2)) = p (liftPathInPreimage hp e₀ γ a.1).1
  rw [unitInterval.symm_zero, H.apply_eq_path a.1 1 a.2 (Or.inl rfl)]
  exact (liftPathInPreimage_apply_proj hp e₀ γ a.1).symm

private def liftHomotopyAlongFun (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) : C(I × (I × (I^N)), E) :=
  let Lrev : C(I × (I × (I^N)), E) :=
    hp.liftHomotopy (liftHomotopyAlongRevMap e₀ H) (liftHomotopyAlongBaseSlice hp N e₀ γ)
      (liftHomotopyAlongRevMap_zero hp e₀ H)
  ⟨fun ty ↦ Lrev (σ ty.2.1, (ty.1, ty.2.2)), by fun_prop⟩

private theorem apply_liftHomotopyAlongFun (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) (ty : I × (I × (I^N))) :
    p (liftHomotopyAlongFun hp e₀ H ty) = H.toHomotopy ty := by
  have hl := congrFun (hp.liftHomotopy_lifts (liftHomotopyAlongRevMap e₀ H)
    (liftHomotopyAlongBaseSlice hp N e₀ γ) (liftHomotopyAlongRevMap_zero hp e₀ H))
    (σ ty.2.1, (ty.1, ty.2.2))
  have hR : liftHomotopyAlongRevMap e₀ H (σ ty.2.1, (ty.1, ty.2.2)) = H.toHomotopy ty := by
    change H.toHomotopy (ty.1, (σ (σ ty.2.1), ty.2.2)) = H.toHomotopy (ty.1, (ty.2.1, ty.2.2))
    rw [unitInterval.symm_symm]
  exact hl.trans hR

private theorem liftHomotopyAlongFun_eq_path (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) (t s : I) (z : I^N)
    (hsz : s = 1 ∨ z ∈ Cube.boundary N) :
    liftHomotopyAlongFun hp e₀ H (t, (s, z)) = (liftPathInPreimage hp e₀ γ t).1 := by
  have hL1 : liftHomotopyAlongFun hp e₀ H (t, (1, 0)) = (liftPathInPreimage hp e₀ γ t).1 := by
    change hp.liftHomotopy (liftHomotopyAlongRevMap e₀ H) (liftHomotopyAlongBaseSlice hp N e₀ γ)
      (liftHomotopyAlongRevMap_zero hp e₀ H) (σ 1, (t, (0 : I^N))) =
      liftHomotopyAlongBaseSlice hp N e₀ γ (t, (0 : I^N))
    rw [unitInterval.symm_one]
    exact hp.liftHomotopy_zero _ _ _ (t, (0 : I^N))
  let g : C(relOpenBox N, E) := ⟨fun u ↦ liftHomotopyAlongFun hp e₀ H (t, u.1), by fun_prop⟩
  have hconst : g ⟨(s, z), hsz⟩ = g ⟨(1, 0), topZero_mem_relOpenBox N⟩ :=
    hp.const_of_comp g.continuous (fun u v ↦ by
      change p (liftHomotopyAlongFun hp e₀ H (t, u.1)) = p (liftHomotopyAlongFun hp e₀ H (t, v.1))
      rw [apply_liftHomotopyAlongFun hp e₀ H, apply_liftHomotopyAlongFun hp e₀ H,
        H.apply_eq_path t u.1.1 u.1.2 u.2, H.apply_eq_path t v.1.1 v.1.2 v.2])
      ⟨(s, z), hsz⟩ ⟨(1, 0), topZero_mem_relOpenBox N⟩
  exact hconst.trans hL1

private theorem liftHomotopyAlongFun_zero (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) (y : I × (I^N)) :
    liftHomotopyAlongFun hp e₀ H (0, y) = relGenLoopLiftOfCovering hp e₀ q₀ y := by
  refine congrFun (hp.eq_of_comp_eq
    ((liftHomotopyAlongFun hp e₀ H).continuous.comp (Continuous.prodMk_right 0))
    (ContinuousMap.continuous _)
    (funext fun z ↦ (apply_liftHomotopyAlongFun hp e₀ H (0, z)).trans
      ((H.toHomotopy.apply_zero z).trans
        (relGenLoopLiftOfCovering_apply_proj hp e₀ q₀ z).symm))
    (1, 0) ?_) y
  have hstart : (liftPathInPreimage hp e₀ γ 0).1 = e₀.1 :=
    congrArg Subtype.val (liftPathInPreimage hp e₀ γ).source
  have hend : ((relGenLoopLiftOfCovering hp e₀ q₀ (1, 0) :
      (coveringPreimageBasedPair p A e₀).pair.fst) : E) = e₀.1 :=
    RelGenLoop.apply_one (relGenLoopLiftOfCovering hp e₀ q₀) 0
  exact (liftHomotopyAlongFun_eq_path hp e₀ H 0 1 0 (Or.inl rfl)).trans (hstart.trans hend.symm)

private theorem liftHomotopyAlongFun_one (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) (y : I × (I^N)) :
    liftHomotopyAlongFun hp e₀ H (1, y) =
      relGenLoopLiftOfCovering hp (liftPathPreimageTarget hp e₀ γ)
        (RelGenLoop.map
          (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom q₁) y := by
  let e₁ := liftPathPreimageTarget hp e₀ γ
  let q₁' : RelGenLoop N (coveringTargetBasedPair p A e₁) :=
    RelGenLoop.map (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom q₁
  have hproj : p ∘ (fun y ↦ liftHomotopyAlongFun hp e₀ H (1, y)) =
      p ∘ (fun y ↦ (relGenLoopLiftOfCovering hp e₁ q₁' y : E)) := by
    ext z
    refine (apply_liftHomotopyAlongFun hp e₀ H (1, z)).trans ?_
    refine (H.toHomotopy.apply_one z).trans ?_
    have hmap : ((q₁ : C(I × (I^N), (TopPair.ofSubset (X := TopCat.of X) A).fst)) z : X) =
        (q₁' z : X) :=
      (RelGenLoop.map_apply (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom
        q₁ z).symm
    exact hmap.trans (relGenLoopLiftOfCovering_apply_proj hp e₁ q₁' z).symm
  refine congrFun (hp.eq_of_comp_eq
    ((liftHomotopyAlongFun hp e₀ H).continuous.comp (Continuous.prodMk_right 1))
    (ContinuousMap.continuous _) hproj (1, 0) ?_) y
  have hstart : (liftPathInPreimage hp e₀ γ 1).1 = e₁.1 :=
    congrArg Subtype.val (liftPathInPreimage hp e₀ γ).target
  have hend : ((relGenLoopLiftOfCovering hp e₁ q₁' (1, 0) :
      (coveringPreimageBasedPair p A e₁).pair.fst) : E) = e₁.1 :=
    RelGenLoop.apply_one (relGenLoopLiftOfCovering hp e₁ q₁') 0
  exact (liftHomotopyAlongFun_eq_path hp e₀ H 1 1 0 (Or.inl rfl)).trans (hstart.trans hend.symm)

/-- Lift a `RelGenLoop.HomotopyAlong γ q₀ q₁` backwards from `s = 1` (keeping `(t, s, z) ↦ γ' t`
for `(s, z) ∈ relOpenBox N`) to a `RelGenLoop.HomotopyAlong` in `E`. -/
def liftHomotopyAlongOfCovering (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) :
    RelGenLoop.HomotopyAlong (liftPathInPreimage hp e₀ γ)
      (relGenLoopLiftOfCovering hp e₀ q₀)
      (relGenLoopLiftOfCovering hp (liftPathPreimageTarget hp e₀ γ)
        (RelGenLoop.map
          (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom q₁)) where
  toContinuousMap := liftHomotopyAlongFun hp e₀ H
  map_zero_left := liftHomotopyAlongFun_zero hp e₀ H
  map_one_left := liftHomotopyAlongFun_one hp e₀ H
  apply_zero_mem_range t z := by
    obtain ⟨a, ha⟩ := H.apply_zero_mem_range t z
    refine mem_range.2 ⟨⟨liftHomotopyAlongFun hp e₀ H (t, (0, z)), ?_⟩, rfl⟩
    rw [mem_preimage, apply_liftHomotopyAlongFun hp e₀ H, ← ha]
    exact a.2
  apply_eq_path t s z hsz := liftHomotopyAlongFun_eq_path hp e₀ H t s z hsz

/-- The lifted homotopy `liftHomotopyAlongOfCovering hp e₀ H` projects pointwise along `p` back to
`H.toHomotopy`. -/
theorem liftHomotopyAlongOfCovering_apply_proj (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) (ty : I × (I × (I^N))) :
    p ((liftHomotopyAlongOfCovering hp e₀ H).toHomotopy ty) = H.toHomotopy ty :=
  apply_liftHomotopyAlongFun hp e₀ H ty

/-- Transport formula on `RelHomotopyGroup` induced by lifting a `RelGenLoop.HomotopyAlong`
along a covering map `p : E → X`. -/
theorem homotopyAlong_lift_transport_mk (hp : IsCoveringMap p) {N : Type v} [Fintype N]
    {A : Set X} (e₀ : p ⁻¹' A) {b : A} {γ : Path (⟨p e₀.1, e₀.2⟩ : A) b}
    {q₀ : RelGenLoop N (coveringTargetBasedPair p A e₀)}
    {q₁ : RelGenLoop N ⟨TopPair.ofSubset (X := TopCat.of X) A, b⟩}
    (H : RelGenLoop.HomotopyAlong γ q₀ q₁) :
    RelHomotopyGroup.transport (liftPathInPreimage hp e₀ γ)
        (RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp e₀ q₀)) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp (liftPathPreimageTarget hp e₀ γ)
        (RelGenLoop.map
          (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom q₁)) :=
  (liftHomotopyAlongOfCovering hp e₀ H).transport_mk

/-- **Equivariance of Relative Basepoint-Change Transport under Covering Maps**:
for any path `γ' : Path e₀ e₁` in `p ⁻¹' A`, pushing forward along `p` intertwines
`RelHomotopyGroup.transport γ'` on `(E, p⁻¹(A))` with `RelHomotopyGroup.transport γ` on `(X, A)`. -/
theorem homotopyAlong_equivRel_transport (hp : IsCoveringMap p) {N : Type v} [Fintype N]
    {A : Set X} {e₀ e₁ : p ⁻¹' A} (γ' : Path e₀ e₁)
    (x : RelHomotopyGroup N (coveringPreimageBasedPair p A e₀)) :
    RelHomotopyGroup.map
        (⟨(coveringPairHom hp.continuous A e₀).toTopPairHom, rfl⟩ :
          coveringPreimageBasedPair p A e₁ ⟶
            ⟨(coveringTargetBasedPair p A e₀).pair,
              TopPair.Hom.snd (coveringPairHom hp.continuous A e₀).toTopPairHom e₁⟩)
        (RelHomotopyGroup.transport (X := coveringPreimageBasedPair p A e₀) γ' x) =
      RelHomotopyGroup.transport (X := coveringTargetBasedPair p A e₀)
        ((γ'.map (TopPair.Hom.snd
          (coveringPairHom hp.continuous A e₀).toTopPairHom).hom.continuous).cast
            (coveringPairHom hp.continuous A e₀).map_basepoint.symm rfl)
        (RelHomotopyGroup.map (coveringPairHom hp.continuous A e₀) x) :=
  RelHomotopyGroup.map_transport (coveringPairHom hp.continuous A e₀) γ' x

/-- Lifting a relative homotopy: two relative cubes `q₀, q₁` in `(E, p⁻¹(A), e₀)` are homotopic
through relative cubes if and only if their projections in `(X, A, p e₀)` are homotopic through
relative cubes. -/
theorem relGenLoop_homotopic_iff_of_covering (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {q₀ q₁ : RelGenLoop N (coveringPreimageBasedPair p A e₀)} :
    RelGenLoop.Homotopic
        (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₀)
        (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₁) ↔
      RelGenLoop.Homotopic q₀ q₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (coveringPairHom hp.continuous A e₀)⟩
  obtain ⟨F⟩ := RelGenLoop.homotopic_iff.1 h
  let γ : Path (⟨p e₀.1, e₀.2⟩ : A) (⟨p e₀.1, e₀.2⟩ : A) := Path.refl (⟨p e₀.1, e₀.2⟩ : A)
  let H : RelGenLoop.HomotopyAlong γ
      (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₀)
      (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₁) :=
    { toHomotopy := F.toHomotopy
      apply_zero_mem_range := fun t z ↦ (RelGenLoop.mem_iff.1 (F.prop t)).1 z
      apply_eq_path := fun t s z hsz ↦ (RelGenLoop.mem_iff.1 (F.prop t)).2 s z hsz }
  let L := liftHomotopyAlongOfCovering hp e₀ H
  have he₁ : liftPathPreimageTarget hp e₀ γ = e₀ := liftPathPreimageTarget_refl hp e₀
  have hγ' : ∀ t : I, (liftPathInPreimage hp e₀ γ t : E) = e₀.1 := fun t ↦
    congrArg Subtype.val (liftPathInPreimage_refl hp e₀ t)
  have hL0 : relGenLoopLiftOfCovering hp e₀
      (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₀) = q₀ :=
    relGenLoopLiftOfCovering_map hp e₀ q₀
  have hL1 : ∀ y, L.toHomotopy (1, y) = q₁ y := fun y ↦ by
    have h1 := L.map_one_left y
    let q₁Lift := relGenLoopLiftOfCovering hp (liftPathPreimageTarget hp e₀ γ)
      (RelGenLoop.map
        (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom
        (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₁))
    have hq1''' : (fun z ↦ (q₁Lift z : E)) y = (fun z ↦ (q₁ z : E)) y := by
      refine congrFun (hp.eq_of_comp_eq
        (ContinuousMap.continuous (q₁Lift :
          C(I × (I^N), (coveringPreimageBasedPair p A (liftPathPreimageTarget hp e₀ γ)).pair.fst)))
        (ContinuousMap.continuous (q₁ :
          C(I × (I^N), (coveringPreimageBasedPair p A e₀).pair.fst)))
        ?_ (1, 0) ?_) y
      · ext z
        have hl := relGenLoopLiftOfCovering_apply_proj hp (liftPathPreimageTarget hp e₀ γ)
          (RelGenLoop.map
            (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom
            (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₁)) z
        have hm := RelGenLoop.map_apply
          (targetBasedPairEqIso A (liftPathPreimageTarget_coe hp e₀ γ).symm).hom
          (RelGenLoop.map (coveringPairHom hp.continuous A e₀) q₁) z
        have hq1z := relGenLoop_map_coveringPairHom_apply hp.continuous A e₀ q₁ z
        exact hl.trans (hm.trans hq1z)
      · have ha1 : (q₁Lift (1, 0) : E) = (liftPathPreimageTarget hp e₀ γ).1 :=
          RelGenLoop.apply_one q₁Lift 0
        have hq10 : (q₁ (1, 0) : E) = e₀.1 := RelGenLoop.apply_one q₁ 0
        exact ha1.trans ((congrArg Subtype.val he₁).trans hq10.symm)
    exact h1.trans hq1'''
  refine RelGenLoop.homotopic_iff.2 ⟨{
    toFun := fun ty ↦ L.toHomotopy ty
    continuous_toFun := L.toHomotopy.continuous
    map_zero_left := fun y ↦
      (L.map_zero_left y).trans (congrArg (fun f : RelGenLoop N _ ↦ f y) hL0)
    map_one_left := hL1
    prop' := fun t ↦ by
      refine RelGenLoop.mem_iff.2 ⟨fun z ↦ ?_, fun s z hsz ↦ ?_⟩
      · exact L.apply_zero_mem_range t z
      · exact (L.apply_eq_path t s z hsz).trans (by
          change ((liftPathInPreimage hp e₀ γ t : p ⁻¹' A) : E) = e₀.1
          exact hγ' t) }⟩

/-- Lifting a relative homotopy between target relative cubes: `q₀` and `q₁` are homotopic in
`(X, A, p e₀)` if and only if their lifts are homotopic in `(E, p⁻¹(A), e₀)`. -/
theorem relGenLoopLiftOfCovering_homotopic_iff (hp : IsCoveringMap p) {N : Type v} {A : Set X}
    (e₀ : p ⁻¹' A) {q₀ q₁ : RelGenLoop N (coveringTargetBasedPair p A e₀)} :
    RelGenLoop.Homotopic (relGenLoopLiftOfCovering hp e₀ q₀)
        (relGenLoopLiftOfCovering hp e₀ q₁) ↔
      RelGenLoop.Homotopic q₀ q₁ := by
  rw [← relGenLoop_homotopic_iff_of_covering hp e₀,
    map_relGenLoopLiftOfCovering, map_relGenLoopLiftOfCovering]

end HomotopyAlongLift

/-! ### 5. Pointed Bijections and Group Isomorphisms on `RelHomotopyGroup` -/

section RelHomotopyIso

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Relative Homotopy Bijection under a Covering Map**: for any covering map `p : E → X`, subset
`A ⊆ X`, basepoint lift `e₀ : p ⁻¹' A`, and arbitrary index type `N` (including empty `N`, i.e.,
relative `π₁`), postcomposition with `p` induces a bijection
`RelHomotopyGroup N (E, p⁻¹(A), e₀) ≃ RelHomotopyGroup N (X, A, p e₀)`. -/
@[expose]
def coveringMapRelativeHomotopyEquiv (hp : IsCoveringMap p) (N : Type v) (A : Set X)
    (e₀ : p ⁻¹' A) :
    RelHomotopyGroup N (coveringPreimageBasedPair p A e₀) ≃
      RelHomotopyGroup N (coveringTargetBasedPair p A e₀) where
  toFun := RelHomotopyGroup.map (coveringPairHom hp.continuous A e₀)
  invFun := RelHomotopyGroup.lift
    (fun q ↦ RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp e₀ q))
    (fun _ _ h ↦ RelHomotopyGroup.mk_eq_mk.2
      ((relGenLoopLiftOfCovering_homotopic_iff hp e₀).2 h))
  left_inv x := by
    obtain ⟨q, rfl⟩ := RelHomotopyGroup.mk_surjective x
    rw [RelHomotopyGroup.map_mk, RelHomotopyGroup.lift_mk, relGenLoopLiftOfCovering_map]
  right_inv y := by
    obtain ⟨q, rfl⟩ := RelHomotopyGroup.mk_surjective y
    rw [RelHomotopyGroup.lift_mk, RelHomotopyGroup.map_mk, map_relGenLoopLiftOfCovering]

/-- Forward evaluation of `coveringMapRelativeHomotopyEquiv`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyEquiv_apply (hp : IsCoveringMap p) (N : Type v)
    (A : Set X) (e₀ : p ⁻¹' A)
    (x : RelHomotopyGroup N (coveringPreimageBasedPair p A e₀)) :
    coveringMapRelativeHomotopyEquiv hp N A e₀ x =
      RelHomotopyGroup.map (coveringPairHom hp.continuous A e₀) x :=
  rfl

/-- Inverse evaluation of `coveringMapRelativeHomotopyEquiv` on `RelHomotopyGroup.mk`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyEquiv_symm_mk (hp : IsCoveringMap p) {N : Type v}
    (A : Set X) (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) :
    (coveringMapRelativeHomotopyEquiv hp N A e₀).symm (RelHomotopyGroup.mk q) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp e₀ q) := by
  rw [coveringMapRelativeHomotopyEquiv, Equiv.coe_fn_symm_mk, RelHomotopyGroup.lift_mk]

/-- `coveringMapRelativeHomotopyEquiv` preserves the basepoint `default`. -/
@[grind =]
theorem coveringMapRelativeHomotopyEquiv_default (hp : IsCoveringMap p) (N : Type v)
    (A : Set X) (e₀ : p ⁻¹' A) :
    coveringMapRelativeHomotopyEquiv hp N A e₀ default = default :=
  RelHomotopyGroup.map_default (coveringPairHom hp.continuous A e₀)

/-- The inverse of `coveringMapRelativeHomotopyEquiv` preserves the basepoint `default`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyEquiv_symm_default (hp : IsCoveringMap p) (N : Type v)
    (A : Set X) (e₀ : p ⁻¹' A) :
    (coveringMapRelativeHomotopyEquiv hp N A e₀).symm default = default := by
  rw [← coveringMapRelativeHomotopyEquiv_default hp N A e₀, Equiv.symm_apply_apply]

/-- **Relative Homotopy Group Isomorphism under a Covering Map**: for any covering map `p : E → X`,
subset `A ⊆ X`, basepoint lift `e₀ : p ⁻¹' A`, and `[Nonempty N] [DecidableEq N]`, postcomposition
with `p` induces a group isomorphism
`RelHomotopyGroup N (E, p⁻¹(A), e₀) ≃* RelHomotopyGroup N (X, A, p e₀)` (hence `π_{n+2}` for all
`n : ℕ` and `π₂` for `N = Fin 1`). -/
@[expose]
def coveringMapRelativeHomotopyIso (hp : IsCoveringMap p) (N : Type v)
    [Nonempty N] [DecidableEq N] (A : Set X) (e₀ : p ⁻¹' A) :
    RelHomotopyGroup N (coveringPreimageBasedPair p A e₀) ≃*
      RelHomotopyGroup N (coveringTargetBasedPair p A e₀) where
  toEquiv := coveringMapRelativeHomotopyEquiv hp N A e₀
  map_mul' x y :=
    RelHomotopyGroup.map_mul (coveringPairHom hp.continuous A e₀) x y

/-- Forward evaluation of `coveringMapRelativeHomotopyIso`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyIso_apply (hp : IsCoveringMap p) (N : Type v)
    [Nonempty N] [DecidableEq N] (A : Set X) (e₀ : p ⁻¹' A)
    (x : RelHomotopyGroup N (coveringPreimageBasedPair p A e₀)) :
    coveringMapRelativeHomotopyIso hp N A e₀ x =
      RelHomotopyGroup.map (coveringPairHom hp.continuous A e₀) x :=
  rfl

/-- Inverse evaluation of `coveringMapRelativeHomotopyIso` on `RelHomotopyGroup.mk`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyIso_symm_mk (hp : IsCoveringMap p) (N : Type v)
    [Nonempty N] [DecidableEq N] (A : Set X) (e₀ : p ⁻¹' A)
    (q : RelGenLoop N (coveringTargetBasedPair p A e₀)) :
    (coveringMapRelativeHomotopyIso hp N A e₀).symm (RelHomotopyGroup.mk q) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp e₀ q) :=
  coveringMapRelativeHomotopyEquiv_symm_mk hp A e₀ q

/-- Concrete degree `π_{n+2}(E, p⁻¹(A), e₀) ≃* π_{n+2}(X, A, p e₀)` specialization for `n : ℕ`
(including `n = 0`, giving `π₂(E, p⁻¹(A), e₀) ≃* π₂(X, A, p e₀)`). -/
@[expose]
def coveringMapRelativeHomotopyPiSuccIso (hp : IsCoveringMap p) (n : ℕ) (A : Set X)
    (e₀ : p ⁻¹' A) :
    RelHomotopyGroup (Fin (n + 1)) (coveringPreimageBasedPair p A e₀) ≃*
      RelHomotopyGroup (Fin (n + 1)) (coveringTargetBasedPair p A e₀) :=
  coveringMapRelativeHomotopyIso hp (Fin (n + 1)) A e₀

/-- Forward evaluation of `coveringMapRelativeHomotopyPiSuccIso`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyPiSuccIso_apply (hp : IsCoveringMap p) (n : ℕ)
    (A : Set X) (e₀ : p ⁻¹' A)
    (x : RelHomotopyGroup (Fin (n + 1)) (coveringPreimageBasedPair p A e₀)) :
    coveringMapRelativeHomotopyPiSuccIso hp n A e₀ x =
      RelHomotopyGroup.map (coveringPairHom hp.continuous A e₀) x :=
  rfl

/-- Inverse evaluation of `coveringMapRelativeHomotopyPiSuccIso` on `RelHomotopyGroup.mk`. -/
@[simp, grind =]
theorem coveringMapRelativeHomotopyPiSuccIso_symm_mk (hp : IsCoveringMap p) (n : ℕ)
    (A : Set X) (e₀ : p ⁻¹' A)
    (q : RelGenLoop (Fin (n + 1)) (coveringTargetBasedPair p A e₀)) :
    (coveringMapRelativeHomotopyPiSuccIso hp n A e₀).symm (RelHomotopyGroup.mk q) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp e₀ q) :=
  coveringMapRelativeHomotopyIso_symm_mk hp (Fin (n + 1)) A e₀ q

/-- Compatibility of `coveringMapRelativeHomotopyEquiv` with the boundary map
`RelHomotopyGroup.boundary : π_{n+1}(E, p⁻¹(A), e₀) → π_n(p⁻¹(A), e₀)`. -/
@[grind =]
theorem boundary_coveringMapRelativeHomotopyEquiv (hp : IsCoveringMap p) (N : Type v)
    (A : Set X) (e₀ : p ⁻¹' A)
    (x : RelHomotopyGroup N (coveringPreimageBasedPair p A e₀)) :
    RelHomotopyGroup.boundary (coveringMapRelativeHomotopyEquiv hp N A e₀ x) =
      HomotopyGroup.map
        (TopPair.Hom.snd (coveringPairHom hp.continuous A e₀).toTopPairHom).hom
        (coveringPairHom hp.continuous A e₀).map_basepoint
        (RelHomotopyGroup.boundary x) :=
  RelHomotopyGroup.boundary_map (coveringPairHom hp.continuous A e₀) x

/-- Compatibility of `coveringMapRelativeHomotopyIso` with the boundary homomorphism
`RelHomotopyGroup.boundaryHom` in positive degrees `n ≥ 2`. -/
@[grind =]
theorem boundaryHom_comp_coveringMapRelativeHomotopyIso (hp : IsCoveringMap p)
    (N : Type v) [Nonempty N] [DecidableEq N] (A : Set X) (e₀ : p ⁻¹' A) :
    RelHomotopyGroup.boundaryHom.comp
        (coveringMapRelativeHomotopyIso hp N A e₀).toMonoidHom =
      (HomotopyGroup.mapHom
        (TopPair.Hom.snd (coveringPairHom hp.continuous A e₀).toTopPairHom).hom
        (coveringPairHom hp.continuous A e₀).map_basepoint).comp
        RelHomotopyGroup.boundaryHom := by
  ext x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, RelHomotopyGroup.boundaryHom_apply,
    RelHomotopyGroup.boundaryHom_apply, HomotopyGroup.mapHom_apply,
    MulEquiv.coe_toMonoidHom, coveringMapRelativeHomotopyIso_apply]
  exact RelHomotopyGroup.boundary_map (coveringPairHom hp.continuous A e₀) x

/-- Triviality (`Subsingleton`) of `RelHomotopyGroup N (X, A, p e₀)` transfers across a
covering map `p : E → X` to `RelHomotopyGroup N (E, p⁻¹(A), e₀)` for every `N`. -/
theorem subsingleton_relativeHomotopy_preimage_iff (hp : IsCoveringMap p) (N : Type v)
    (A : Set X) (e₀ : p ⁻¹' A) :
    Subsingleton (RelHomotopyGroup N (coveringPreimageBasedPair p A e₀)) ↔
      Subsingleton (RelHomotopyGroup N (coveringTargetBasedPair p A e₀)) :=
  (coveringMapRelativeHomotopyEquiv hp N A e₀).subsingleton_congr

end RelHomotopyIso

/-! ### 6. Circle-Covering Applications -/

section Witnesses

/-- Relative homotopy group isomorphism for the universal cover `(↑) : ℝ → AddCircle (1 : ℝ)`
with subset `A = {0} ⊆ AddCircle (1 : ℝ)` and basepoint lift `e₀ = ⟨0, rfl⟩`, giving
`π_{n+2}(ℝ, ℤ, 0) ≃* π_{n+2}(S¹, {0}, 0)`. -/
noncomputable def addCircleUniversalCoverRelativeHomotopyIso (n : ℕ) :
    RelHomotopyGroup (Fin (n + 1))
        (coveringPreimageBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
          ⟨0, by simp⟩) ≃*
      RelHomotopyGroup (Fin (n + 1))
        (coveringTargetBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
          ⟨0, by simp⟩) :=
  coveringMapRelativeHomotopyIso (AddCircle.isCoveringMap_coe (1 : ℝ)) (Fin (n + 1))
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩

/-- Forward evaluation of `addCircleUniversalCoverRelativeHomotopyIso`. -/
@[simp, grind =]
theorem addCircleUniversalCoverRelativeHomotopyIso_apply (n : ℕ)
    (x : RelHomotopyGroup (Fin (n + 1))
      (coveringPreimageBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
        ⟨0, by simp⟩)) :
    addCircleUniversalCoverRelativeHomotopyIso n x =
      RelHomotopyGroup.map
        (coveringPairHom (by fun_prop : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)))
          ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩) x :=
  coveringMapRelativeHomotopyIso_apply (AddCircle.isCoveringMap_coe (1 : ℝ)) (Fin (n + 1))
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩ x

/-- Inverse evaluation of `addCircleUniversalCoverRelativeHomotopyIso` on `RelHomotopyGroup.mk`. -/
@[simp, grind =]
theorem addCircleUniversalCoverRelativeHomotopyIso_symm_mk (n : ℕ)
    (hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)))
    (q : RelGenLoop (Fin (n + 1))
      (coveringTargetBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
        ⟨0, by simp⟩)) :
    (addCircleUniversalCoverRelativeHomotopyIso n).symm (RelHomotopyGroup.mk q) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp ⟨0, by simp⟩ q) :=
  coveringMapRelativeHomotopyIso_symm_mk hp (Fin (n + 1))
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩ q

/-- Degree-1 (empty index type) pointed bijection for `(↑) : ℝ → AddCircle (1 : ℝ)`,
identifying `π₁(ℝ, ℤ, 0)` with `π₁(S¹, {0}, 0)`. -/
noncomputable def addCircleUniversalCoverPiOneRelEquiv :
    RelHomotopyGroup Empty
        (coveringPreimageBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
          ⟨0, by simp⟩) ≃
      RelHomotopyGroup Empty
        (coveringTargetBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
          ⟨0, by simp⟩) :=
  coveringMapRelativeHomotopyEquiv (AddCircle.isCoveringMap_coe (1 : ℝ)) Empty
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩

/-- Forward evaluation of `addCircleUniversalCoverPiOneRelEquiv`. -/
@[simp, grind =]
theorem addCircleUniversalCoverPiOneRelEquiv_apply
    (x : RelHomotopyGroup Empty
      (coveringPreimageBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
        ⟨0, by simp⟩)) :
    addCircleUniversalCoverPiOneRelEquiv x =
      RelHomotopyGroup.map
        (coveringPairHom (by fun_prop : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)))
          ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩) x :=
  coveringMapRelativeHomotopyEquiv_apply (AddCircle.isCoveringMap_coe (1 : ℝ)) Empty
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩ x

/-- Inverse evaluation of `addCircleUniversalCoverPiOneRelEquiv` on `RelHomotopyGroup.mk`. -/
@[simp, grind =]
theorem addCircleUniversalCoverPiOneRelEquiv_symm_mk
    (hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)))
    (q : RelGenLoop Empty
      (coveringTargetBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
        ⟨0, by simp⟩)) :
    addCircleUniversalCoverPiOneRelEquiv.symm (RelHomotopyGroup.mk q) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp ⟨0, by simp⟩ q) :=
  coveringMapRelativeHomotopyEquiv_symm_mk hp ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩ q

/-- `addCircleUniversalCoverPiOneRelEquiv` preserves `default`. -/
@[grind =]
theorem addCircleUniversalCoverPiOneRelEquiv_default :
    addCircleUniversalCoverPiOneRelEquiv default = default :=
  coveringMapRelativeHomotopyEquiv_default (AddCircle.isCoveringMap_coe (1 : ℝ)) Empty
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩

/-- The inverse of `addCircleUniversalCoverPiOneRelEquiv` preserves `default`. -/
@[simp, grind =]
theorem addCircleUniversalCoverPiOneRelEquiv_symm_default :
    addCircleUniversalCoverPiOneRelEquiv.symm default = default :=
  coveringMapRelativeHomotopyEquiv_symm_default (AddCircle.isCoveringMap_coe (1 : ℝ)) Empty
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩

/-- Concrete double-cover relative homotopy isomorphism witness: for the two-sheeted cover
`z ↦ (2 : ℕ) • z` on `AddCircle (1 : ℝ)`, `coveringMapRelativeHomotopyIso` identifies
`π_{n+2}(S¹, {0, 1/2}, 0)` with `π_{n+2}(S¹, {0}, 0)`. -/
noncomputable def addCircleDoubleCoverRelativeHomotopyIso (n : ℕ) :
    RelHomotopyGroup (Fin (n + 1))
        (coveringPreimageBasedPair (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)
          ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩) ≃*
      RelHomotopyGroup (Fin (n + 1))
        (coveringTargetBasedPair (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)
          ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩) :=
  coveringMapRelativeHomotopyIso AddCircle.isDoubleCover_two_nsmul.isCoveringMap (Fin (n + 1))
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩

/-- Forward evaluation of `addCircleDoubleCoverRelativeHomotopyIso`. -/
@[simp, grind =]
theorem addCircleDoubleCoverRelativeHomotopyIso_apply (n : ℕ)
    (x : RelHomotopyGroup (Fin (n + 1))
      (coveringPreimageBasedPair (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)
        ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩)) :
    addCircleDoubleCoverRelativeHomotopyIso n x =
      RelHomotopyGroup.map
        (coveringPairHom (by fun_prop : Continuous (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z))
          ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩) x :=
  coveringMapRelativeHomotopyIso_apply AddCircle.isDoubleCover_two_nsmul.isCoveringMap
    (Fin (n + 1)) ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩ x

/-- Inverse evaluation of `addCircleDoubleCoverRelativeHomotopyIso` on `RelHomotopyGroup.mk`. -/
@[simp, grind =]
theorem addCircleDoubleCoverRelativeHomotopyIso_symm_mk (n : ℕ)
    (hp : IsCoveringMap (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z))
    (q : RelGenLoop (Fin (n + 1))
      (coveringTargetBasedPair (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)
        ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩)) :
    (addCircleDoubleCoverRelativeHomotopyIso n).symm (RelHomotopyGroup.mk q) =
      RelHomotopyGroup.mk (relGenLoopLiftOfCovering hp ⟨0, by simp⟩ q) :=
  coveringMapRelativeHomotopyIso_symm_mk hp (Fin (n + 1))
    ({0} : Set (AddCircle (1 : ℝ))) ⟨0, by simp⟩ q

/-- Non-triviality witness: `π₁(ℝ, ℤ, 0)` (hence `π₁(S¹, {0}, 0)`) is nontrivial, witnessed by
the constant cube and the unit interval path `s ↦ (1 - s : ℝ)` connecting `1 ∈ ℤ` to `0 ∈ ℤ`. -/
theorem nontrivial_addCircleUniversalCover_piOneRel :
    Nontrivial (RelHomotopyGroup Empty
      (coveringPreimageBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
        ⟨0, by simp⟩)) := by
  let X := coveringPreimageBasedPair ((↑) : ℝ → AddCircle (1 : ℝ)) ({0} : Set (AddCircle (1 : ℝ)))
    ⟨0, by simp⟩
  let q : RelGenLoop Empty X :=
    RelGenLoop.mk ⟨fun y : I × (Empty → I) ↦ (1 - (y.1 : ℝ) : ℝ), by fun_prop⟩
      (fun _ ↦ by
        refine mem_range.2 ⟨⟨1 - (0 : ℝ), ?_⟩, rfl⟩
        rw [sub_zero, mem_preimage, mem_singleton_iff]
        exact AddCircle.coe_period (1 : ℝ))
      (fun s t h ↦ by
        rcases h with rfl | ht
        · change (1 - (1 : ℝ) : ℝ) = (0 : ℝ)
          ring
        · exact absurd ht (by simp))
  refine ⟨⟨RelHomotopyGroup.mk q, RelHomotopyGroup.mk RelGenLoop.const, fun heq ↦ ?_⟩⟩
  obtain ⟨H⟩ := RelGenLoop.homotopic_iff.1 (RelHomotopyGroup.mk_eq_mk.1 heq)
  let t₀ : Empty → I := Empty.elim
  let fn : I → ℝ := fun r ↦ H (r, (0, t₀))
  have hcont : Continuous fn :=
    ContinuousMap.continuous (H.toContinuousMap.comp
      ((ContinuousMap.id I).prodMk (ContinuousMap.const I (0, t₀))))
  have hmem : ∀ r : I, ((fn r : ℝ) : AddCircle (1 : ℝ)) = 0 := fun r ↦ by
    obtain ⟨a, ha⟩ := (RelGenLoop.mem_iff.1 (H.prop r)).1 t₀
    have ha' : Subtype.val a = fn r := ha
    have ha2 : ((a.1 : ℝ) : AddCircle (1 : ℝ)) = 0 := a.2
    change ((fn r : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← ha']
    exact ha2
  have h01 : fn 0 = fn 1 :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hcont
      (fun r s ↦ (hmem r).trans (hmem s).symm) 0 1
  have hval0 : fn 0 = (1 : ℝ) := by
    have hHz := H.apply_zero (0, t₀)
    have hq0 : (q (0, t₀) : ℝ) = (1 : ℝ) := by
      dsimp [q]
      rw [RelGenLoop.mk_apply]
      change (1 - ((0 : I) : ℝ) : ℝ) = 1
      simp
    exact hHz.trans hq0
  have hval1 : fn 1 = (0 : ℝ) := by
    have hHo := H.apply_one (0, t₀)
    have hc0 : ((RelGenLoop.const : RelGenLoop Empty X) (0, t₀) : ℝ) = (0 : ℝ) :=
      RelGenLoop.const_apply (0, t₀)
    exact hHo.trans hc0
  linarith

end Witnesses

end PaperLib.AlgebraicTopology.Homotopy
