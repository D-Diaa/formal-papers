/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Neighborhood Functors and Monotone Neighborhood Relation Lifting

This module develops the contravariant-preimage neighborhood endofunctor
`PaperLib.CategoryTheory.Neighborhood.neighborhoodFunctor` (`X ↦ Set (Set X)`) and its upward-closed
subfunctor `PaperLib.CategoryTheory.Neighborhood.monotoneNeighborhoodFunctor`
(`X ↦ UpperSet (Set X)`) on `Type u` under standard Lean axioms, proves that the canonical natural
inclusion `PaperLib.CategoryTheory.Neighborhood.monotoneNeighborhoodInclusion` is a monomorphism
while `PaperLib.CategoryTheory.Neighborhood.neighborhoodFunctor` fails to preserve weak pullbacks,
introduces the Santocanale--Venema / Hansen--Kupke back-and-forth relation lifting
`PaperLib.CategoryTheory.Neighborhood.monotoneNeighborhoodRelLifting` together with coalgebraic
`PaperLib.CategoryTheory.Neighborhood.Coalgebra.IsMonotoneNeighborhoodBisimulation`, establishes
its full relational calculus (monotonicity, converse, graph, cograph, identity, lax composition,
and bisimulation closure), proves that it dominates the Barr lifting
`PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor` on all binary relations
and coincides with it on total surjective relations, and exhibits an explicit three-element witness
where the inclusion is strict without totality.

## Main definitions

- `PaperLib.CategoryTheory.Neighborhood.neighborhoodFunctor`: covariant neighborhood endofunctor
  `Type u ⥤ Type u` sending `X` to `Set (Set X)` and `f : X ⟶ Y` to
  `U ↦ {v : Set Y | f ⁻¹' v ∈ U}`.
- `PaperLib.CategoryTheory.Neighborhood.monotoneNeighborhoodFunctor`: monotone neighborhood
  endofunctor `Type u ⥤ Type u` sending `X` to `UpperSet (Set X)` and `f : X ⟶ Y` to
  contravariant-preimage action.
- `PaperLib.CategoryTheory.Neighborhood.monotoneNeighborhoodInclusion`: canonical natural inclusion
  `monotoneNeighborhoodFunctor ⟶ neighborhoodFunctor`.
- `PaperLib.CategoryTheory.Neighborhood.monotoneNeighborhoodRelLifting`: Santocanale--Venema /
  Hansen--Kupke back-and-forth relation lifting
  `SetRel X Y → SetRel (UpperSet (Set X)) (UpperSet (Set Y))`.
- `PaperLib.CategoryTheory.Neighborhood.Coalgebra.IsMonotoneNeighborhoodBisimulation`: coalgebra
  bisimulations for `monotoneNeighborhoodRelLifting`.

## Main results

Inside `namespace PaperLib.CategoryTheory.Neighborhood`:

- `instMonoMonotoneNeighborhoodInclusion`: `monotoneNeighborhoodInclusion` is a monomorphism in
  `Type u ⥤ Type u`.
- `not_preservesWeakPullbacks_neighborhoodFunctor`: failure of weak pullback preservation for
  `neighborhoodFunctor`.
- `monotoneNeighborhoodRelLifting_mono`, `monotoneNeighborhoodRelLifting_inv`,
  `monotoneNeighborhoodRelLifting_graph`, `monotoneNeighborhoodRelLifting_cograph`,
  `monotoneNeighborhoodRelLifting_id`, `monotoneNeighborhoodRelLifting_comp_le`: monotonicity,
  converse, graph, cograph, identity, and lax composition laws for
  `monotoneNeighborhoodRelLifting`.
- `barrLifting_monotoneNeighborhoodFunctor_le`,
  `monotoneNeighborhoodRelLifting_eq_barrLifting_of_isTotal_of_isSurjective`,
  `mem_monotoneNeighborhoodRelLifting_sdiff_barrLifting`,
  `exists_barrLifting_monotoneNeighborhoodFunctor_lt`: comparison between
  `PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor` and
  `monotoneNeighborhoodRelLifting`, equality on total surjective relations, and strictness without
  totality.
- `Coalgebra.isMonotoneNeighborhoodBisimulation_id`,
  `Coalgebra.IsMonotoneNeighborhoodBisimulation.inv`,
  `Coalgebra.IsMonotoneNeighborhoodBisimulation.comp`,
  `Coalgebra.isMonotoneNeighborhoodBisimulation_graph_iff`,
  `Coalgebra.IsBarrBisimulation.isMonotoneNeighborhoodBisimulation`,
  `Coalgebra.isMonotoneNeighborhoodBisimulation_iff_isBarrBisimulation`: closure of monotone
  neighborhood bisimulations under identity, converse, and composition, graph characterization of
  coalgebra morphisms, and comparison with `IsBarrBisimulation`.

## References

- M. Barr and C. Wells, *Toposes, Triples and Theories*, Grundlehren der mathematischen
  Wissenschaften 278, Springer-Verlag, 1985, doi:10.1007/978-1-4899-0021-0.
- H. H. Hansen and C. Kupke, *A coalgebraic perspective on monotone modal logic*,
  Electron. Notes Theor. Comput. Sci. 106 (2004), 121–143, doi:10.1016/j.entcs.2004.02.028.
- S. Staton, *Relating coalgebraic notions of bisimulation*, Logical Methods in Computer Science
  7(1:13) (2011), doi:10.2168/lmcs-7(1:13)2011.
- J. Marti and Y. Venema, *Lax extensions of coalgebra functors and their logic*, J. Comput.
  System Sci. 81(5) (2015), 880–900, doi:10.1016/j.jcss.2014.12.006.
- D. Hofmann and G. J. Seal, *A cottage industry of lax extensions*, arXiv:1507.08172 (2015),
  doi:10.48550/arxiv.1507.08172.
- B. Jacobs, *Introduction to Coalgebra: Towards Mathematics of States and Observation*, Cambridge
  Tracts in Theoretical Computer Science 59, Cambridge University Press, 2017,
  doi:10.1017/CBO9781316823187.
- E. Pacuit, *Neighborhood Semantics for Modal Logic*, Springer, 2017,
  doi:10.1007/978-3-319-67149-9.
-/

public section

namespace PaperLib.CategoryTheory.Neighborhood

open _root_.CategoryTheory

section NeighborhoodFunctors

universe u

/-- The covariant neighborhood endofunctor `Type u ⥤ Type u` sending `X` to `Set (Set X)` and
`f : X ⟶ Y` to the contravariant-preimage action `U ↦ {v : Set Y | f ⁻¹' v ∈ U}`. -/
@[expose, implicit_reducible]
def neighborhoodFunctor : Type u ⥤ Type u where
  obj X := Set (Set X)
  map f := ↾fun U ↦ {v : Set _ | f ⁻¹' v ∈ U}
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `neighborhoodFunctor` on `Type u`. -/
@[simp, grind =]
lemma neighborhoodFunctor_obj (X : Type u) : neighborhoodFunctor.obj X = Set (Set X) :=
  rfl

/-- Membership in `neighborhoodFunctor.map f U` holds if and only if `f ⁻¹' v` belongs to `U`. -/
@[grind =]
lemma mem_neighborhoodFunctor_map_iff {X Y : Type u} {f : X ⟶ Y} {U : Set (Set X)} {v : Set Y} :
    v ∈ (dsimp% neighborhoodFunctor.map f U : Set (Set Y)) ↔ f ⁻¹' v ∈ U :=
  Iff.rfl

/-- Morphism action of `neighborhoodFunctor` on a family `U : Set (Set X)`. -/
@[simp, grind =]
lemma neighborhoodFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (U : Set (Set X)) :
    (dsimp% neighborhoodFunctor.map f U) = {v : Set Y | f ⁻¹' v ∈ U} :=
  rfl

/-- The monotone neighborhood endofunctor `Type u ⥤ Type u` sending `X` to `UpperSet (Set X)` and
`f : X ⟶ Y` to the contravariant-preimage action `{v : Set Y | f ⁻¹' v ∈ U}` on upward-closed
families. -/
@[expose, implicit_reducible]
def monotoneNeighborhoodFunctor : Type u ⥤ Type u where
  obj X := UpperSet (Set X)
  map f := ↾fun U ↦
    ⟨{v : Set _ | f ⁻¹' v ∈ U}, U.upper.preimage fun _ _ h ↦ Set.preimage_mono h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `monotoneNeighborhoodFunctor` on `Type u`. -/
@[simp, grind =]
lemma monotoneNeighborhoodFunctor_obj (X : Type u) :
    monotoneNeighborhoodFunctor.obj X = UpperSet (Set X) :=
  rfl

/-- Membership in `monotoneNeighborhoodFunctor.map f U` holds if and only if `f ⁻¹' v ∈ U`. -/
@[simp, grind =]
lemma mem_monotoneNeighborhoodFunctor_map_iff {X Y : Type u} {f : X ⟶ Y}
    {U : UpperSet (Set X)} {v : Set Y} :
    v ∈ (dsimp% monotoneNeighborhoodFunctor.map f U : UpperSet (Set Y)) ↔ f ⁻¹' v ∈ U :=
  Iff.rfl

/-- Canonical natural inclusion `monotoneNeighborhoodFunctor ⟶ neighborhoodFunctor` whose
component at `X` is subset coercion `SetLike.coe : UpperSet (Set X) → Set (Set X)`. -/
@[expose]
def monotoneNeighborhoodInclusion :
    monotoneNeighborhoodFunctor.{u} ⟶ neighborhoodFunctor.{u} where
  app X := ↾(SetLike.coe : UpperSet (Set X) → Set (Set X))
  naturality _ _ _ := rfl

/-- Component evaluation of `monotoneNeighborhoodInclusion` at `X` and `U : UpperSet (Set X)`. -/
@[simp, grind =]
lemma monotoneNeighborhoodInclusion_app_apply (X : Type u) (U : UpperSet (Set X)) :
    (dsimp% monotoneNeighborhoodInclusion.app X U) = (U : Set (Set X)) :=
  rfl

/-- The canonical natural inclusion `monotoneNeighborhoodInclusion` is a monomorphism in the functor
category `Type u ⥤ Type u`. -/
instance instMonoMonotoneNeighborhoodInclusion : Mono monotoneNeighborhoodInclusion.{u} :=
  ⟨fun _ _ e ↦ NatTrans.ext <| funext fun X ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
    funext fun z ↦ UpperSet.ext (types_congr_hom (NatTrans.congr_app e X) z)⟩

/-- The neighborhood endofunctor `neighborhoodFunctor : Type u ⥤ Type u` does not preserve weak
pullbacks. -/
theorem not_preservesWeakPullbacks_neighborhoodFunctor :
    ¬ PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks neighborhoodFunctor.{u} := by
  intro hN
  have hElem :=
    (PaperLib.CategoryTheory.Functor.preservesWeakPullbacks_types_iff neighborhoodFunctor).mp hN
  let f : ULift.{u} Bool → ULift.{u} Bool := fun _ ↦ ULift.up true
  let g : ULift.{u} Bool → ULift.{u} Bool := fun _ ↦ ULift.up false
  let U : Set (Set (ULift.{u} Bool)) := {u | ULift.up true ∈ u ∧ ULift.up false ∉ u}
  let V : Set (Set (ULift.{u} Bool)) := ∅
  have hfg : neighborhoodFunctor.map (↾f) U = neighborhoodFunctor.map (↾g) V :=
    Set.ext fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ (h₂ h₁).elim, False.elim⟩
  obtain ⟨W, hW₁, hW₂⟩ := hElem f g U V hfg
  have hproj : (Limits.Types.pullbackCone (↾f) (↾g)).fst =
      (Limits.Types.pullbackCone (↾f) (↾g)).snd :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ Bool.noConfusion (ULift.up.inj p.2)
  have hUV : U = V :=
    hW₁.symm.trans ((congrArg (fun k ↦ neighborhoodFunctor.map k W) hproj).trans hW₂)
  have hmem : ({ULift.up true} : Set (ULift.{u} Bool)) ∈ U :=
    ⟨rfl, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩
  rw [hUV] at hmem
  exact hmem

end NeighborhoodFunctors

section MonotoneNeighborhoodRelLifting

/-- The Santocanale--Venema / Hansen--Kupke back-and-forth relation lifting of a binary relation
`R : SetRel X Y` to upward-closed set families `SetRel (UpperSet (Set X)) (UpperSet (Set Y))`. -/
@[expose]
def monotoneNeighborhoodRelLifting {X : Type*} {Y : Type*} (R : SetRel X Y) :
    SetRel (UpperSet (Set X)) (UpperSet (Set Y)) :=
  {p | (∀ u ∈ p.1, ∃ v ∈ p.2, ∀ y ∈ v, ∃ x ∈ u, (x, y) ∈ R) ∧
    (∀ v ∈ p.2, ∃ u ∈ p.1, ∀ x ∈ u, ∃ y ∈ v, (x, y) ∈ R)}

/-- Explicit set-builder characterization of `monotoneNeighborhoodRelLifting`. -/
lemma monotoneNeighborhoodRelLifting_def {X : Type*} {Y : Type*} (R : SetRel X Y) :
    monotoneNeighborhoodRelLifting R =
      {p | (∀ u ∈ p.1, ∃ v ∈ p.2, ∀ y ∈ v, ∃ x ∈ u, (x, y) ∈ R) ∧
        (∀ v ∈ p.2, ∃ u ∈ p.1, ∀ x ∈ u, ∃ y ∈ v, (x, y) ∈ R)} :=
  rfl

/-- Membership characterization for `monotoneNeighborhoodRelLifting`. -/
@[grind =]
lemma mem_monotoneNeighborhoodRelLifting {X : Type*} {Y : Type*} {R : SetRel X Y}
    {U : UpperSet (Set X)} {V : UpperSet (Set Y)} :
    (U, V) ∈ monotoneNeighborhoodRelLifting R ↔
      (∀ u ∈ U, ∃ v ∈ V, ∀ y ∈ v, ∃ x ∈ u, (x, y) ∈ R) ∧
        (∀ v ∈ V, ∃ u ∈ U, ∀ x ∈ u, ∃ y ∈ v, (x, y) ∈ R) :=
  Iff.rfl

/-- Monotonicity of `monotoneNeighborhoodRelLifting` with respect to inclusion of binary
relations. -/
theorem monotoneNeighborhoodRelLifting_mono {X : Type*} {Y : Type*} {R S : SetRel X Y}
    (h : R ≤ S) :
    monotoneNeighborhoodRelLifting R ≤ monotoneNeighborhoodRelLifting S := by
  rintro ⟨U, V⟩ ⟨hUV, hVU⟩
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨v, hv, hy⟩ := hUV u hu
    exact ⟨v, hv, fun y hy' ↦ let ⟨x, hx, hxy⟩ := hy y hy'; ⟨x, hx, h hxy⟩⟩
  · obtain ⟨u, hu, hx⟩ := hVU v hv
    exact ⟨u, hu, fun x hx' ↦ let ⟨y, hy, hxy⟩ := hx x hx'; ⟨y, hy, h hxy⟩⟩

/-- `monotoneNeighborhoodRelLifting` commutes with relational converse `SetRel.inv`. -/
@[simp]
theorem monotoneNeighborhoodRelLifting_inv {X : Type*} {Y : Type*} (R : SetRel X Y) :
    monotoneNeighborhoodRelLifting R.inv = (monotoneNeighborhoodRelLifting R).inv := by
  ext ⟨V, U⟩
  simp only [mem_monotoneNeighborhoodRelLifting, SetRel.mem_inv, and_comm]

/-- Lax functoriality of `monotoneNeighborhoodRelLifting` under relational composition
`SetRel.comp`. -/
theorem monotoneNeighborhoodRelLifting_comp_le {X : Type*} {Y : Type*} {Z : Type*}
    (R : SetRel X Y) (S : SetRel Y Z) :
    (monotoneNeighborhoodRelLifting R).comp (monotoneNeighborhoodRelLifting S) ≤
      monotoneNeighborhoodRelLifting (R.comp S) := by
  rintro ⟨U, W⟩ ⟨V, ⟨hUV, hVU⟩, ⟨hVW, hWV⟩⟩
  refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨v, hv, hy⟩ := hUV u hu
    obtain ⟨w, hw, hz⟩ := hVW v hv
    refine ⟨w, hw, fun z hz' ↦ ?_⟩
    obtain ⟨y, hyv, hyz⟩ := hz z hz'
    obtain ⟨x, hxu, hxy⟩ := hy y hyv
    exact ⟨x, hxu, y, hxy, hyz⟩
  · obtain ⟨v, hv, hy⟩ := hWV w hw
    obtain ⟨u, hu, hx⟩ := hVU v hv
    refine ⟨u, hu, fun x hx' ↦ ?_⟩
    obtain ⟨y, hyv, hxy⟩ := hx x hx'
    obtain ⟨z, hzw, hyz⟩ := hy y hyv
    exact ⟨z, hzw, y, hxy, hyz⟩

end MonotoneNeighborhoodRelLifting

section MonotoneNeighborhoodBarrComparison

universe u

/-- `monotoneNeighborhoodRelLifting` extends function graphs along `monotoneNeighborhoodFunctor`. -/
@[simp]
theorem monotoneNeighborhoodRelLifting_graph {X Y : Type u} (f : X → Y) :
    monotoneNeighborhoodRelLifting (Function.graph f) =
      Function.graph (monotoneNeighborhoodFunctor.map (↾f)) := by
  ext ⟨U, V⟩
  simp only [mem_monotoneNeighborhoodRelLifting, Function.mem_graph]
  constructor
  · rintro ⟨hUV, hVU⟩
    refine SetLike.ext (A := UpperSet (Set Y)) fun v₀ ↦ ?_
    rw [mem_monotoneNeighborhoodFunctor_map_iff]
    constructor
    · intro hu₀
      obtain ⟨v, hv, hy⟩ := hUV (f ⁻¹' v₀) hu₀
      refine V.upper (fun y hyv ↦ ?_) hv
      obtain ⟨x, hx, rfl⟩ := hy y hyv
      exact hx
    · intro hv₀
      obtain ⟨u, hu, hx⟩ := hVU v₀ hv₀
      refine U.upper (fun x hxu ↦ ?_) hu
      obtain ⟨y, hyv, hfx⟩ := hx x hxu
      change f x ∈ v₀
      rwa [hfx]
  · rintro rfl
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · refine ⟨f '' u, ?_, fun y ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩⟩
      rw [mem_monotoneNeighborhoodFunctor_map_iff]
      exact U.upper (Set.subset_preimage_image f u) hu
    · rw [mem_monotoneNeighborhoodFunctor_map_iff] at hv
      exact ⟨f ⁻¹' v, hv, fun x hx ↦ ⟨f x, hx, rfl⟩⟩

/-- `monotoneNeighborhoodRelLifting` extends converse graphs `PaperLib.Function.cograph` along
`monotoneNeighborhoodFunctor`. -/
@[simp]
theorem monotoneNeighborhoodRelLifting_cograph {X Y : Type u} (f : X → Y) :
    monotoneNeighborhoodRelLifting (PaperLib.Function.cograph f) =
      PaperLib.Function.cograph (monotoneNeighborhoodFunctor.map (↾f)) := by
  rw [PaperLib.Function.cograph_def, monotoneNeighborhoodRelLifting_inv,
    monotoneNeighborhoodRelLifting_graph, PaperLib.Function.inv_graph]

/-- `monotoneNeighborhoodRelLifting` preserves the identity relation `SetRel.id`. -/
@[simp]
theorem monotoneNeighborhoodRelLifting_id (X : Type u) :
    monotoneNeighborhoodRelLifting (SetRel.id : SetRel X X) = SetRel.id := by
  rw [← Function.graph_id, monotoneNeighborhoodRelLifting_graph,
    show (↾(id : X → X)) = 𝟙 X from rfl, _root_.CategoryTheory.Functor.map_id]
  exact Function.graph_id

/-- For every binary relation `R : SetRel X Y`, the Barr lifting
`PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R` is contained in
`monotoneNeighborhoodRelLifting R`. -/
theorem barrLifting_monotoneNeighborhoodFunctor_le {X Y : Type u} (R : SetRel X Y) :
    PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R ≤
      monotoneNeighborhoodRelLifting R := by
  rw [PaperLib.CategoryTheory.Functor.barrLifting_def, ← monotoneNeighborhoodRelLifting_cograph,
    ← monotoneNeighborhoodRelLifting_graph]
  exact (monotoneNeighborhoodRelLifting_comp_le _ _).trans_eq
    (congrArg monotoneNeighborhoodRelLifting (PaperLib.SetRel.cograph_proj₁_comp_graph_proj₂ R))

/-- Whenever a binary relation `R : SetRel X Y` is both left-total and surjective,
`monotoneNeighborhoodRelLifting R` coincides with the Barr lifting
`PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R`. -/
theorem monotoneNeighborhoodRelLifting_eq_barrLifting_of_isTotal_of_isSurjective
    {X Y : Type u} {R : SetRel X Y} (htot : PaperLib.SetRel.IsTotal R)
    (hsurj : PaperLib.SetRel.IsSurjective R) :
    monotoneNeighborhoodRelLifting R =
      PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R := by
  refine le_antisymm ?_ (barrLifting_monotoneNeighborhoodFunctor_le R)
  rintro ⟨U, V⟩ ⟨h₁, h₂⟩
  rw [PaperLib.CategoryTheory.Functor.mem_barrLifting]
  let W : UpperSet (Set R) :=
    ⟨{w : Set R |
        (∃ u ∈ U, PaperLib.SetRel.proj₁ R ⁻¹' u ⊆ w) ∨
          (∃ v ∈ V, PaperLib.SetRel.proj₂ R ⁻¹' v ⊆ w)},
      fun _ _ hw hmem ↦ hmem.imp
        (fun ⟨u, hu, hsub⟩ ↦ ⟨u, hu, hsub.trans hw⟩)
        (fun ⟨v, hv, hsub⟩ ↦ ⟨v, hv, hsub.trans hw⟩)⟩
  refine ⟨W, SetLike.ext (A := UpperSet (Set X)) fun u₀ ↦ ?_,
    SetLike.ext (A := UpperSet (Set Y)) fun v₀ ↦ ?_⟩
  · rw [mem_monotoneNeighborhoodFunctor_map_iff]
    refine ⟨fun hw ↦ ?_, fun hu₀ ↦ Or.inl ⟨u₀, hu₀, Set.Subset.rfl⟩⟩
    rcases hw with ⟨u, hu, hsub⟩ | ⟨v, hv, hsub⟩
    · refine U.upper (fun x hxu ↦ ?_) hu
      obtain ⟨y, hxy⟩ := PaperLib.SetRel.isTotal_iff.mp htot x
      exact hsub (a := ⟨(x, y), hxy⟩) hxu
    · obtain ⟨u, hu, hxu⟩ := h₂ v hv
      refine U.upper (fun x hx ↦ ?_) hu
      obtain ⟨y, hyv, hxy⟩ := hxu x hx
      exact hsub (a := ⟨(x, y), hxy⟩) hyv
  · rw [mem_monotoneNeighborhoodFunctor_map_iff]
    refine ⟨fun hw ↦ ?_, fun hv₀ ↦ Or.inr ⟨v₀, hv₀, Set.Subset.rfl⟩⟩
    rcases hw with ⟨u, hu, hsub⟩ | ⟨v, hv, hsub⟩
    · obtain ⟨v, hv, hyv⟩ := h₁ u hu
      refine V.upper (fun y hy ↦ ?_) hv
      obtain ⟨x, hxu, hxy⟩ := hyv y hy
      exact hsub (a := ⟨(x, y), hxy⟩) hxu
    · refine V.upper (fun y hyv ↦ ?_) hv
      obtain ⟨x, hxy⟩ := PaperLib.SetRel.isSurjective_iff.mp hsurj y
      exact hsub (a := ⟨(x, y), hxy⟩) hyv

/-- Explicit three-element strictness witness on `ULift.{u} (Fin 3)`: for the non-total
relation `R = {(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨0⟩)}`, the upward-closed families `U` generated by
`{⟨0⟩, ⟨1⟩}` and `{⟨0⟩, ⟨2⟩}` and `V` generated by `{⟨0⟩}` belong to
`monotoneNeighborhoodRelLifting R` but not
`PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R`. -/
theorem mem_monotoneNeighborhoodRelLifting_sdiff_barrLifting :
    (⟨{u : Set (ULift.{u} (Fin 3)) | {⟨0⟩, ⟨1⟩} ⊆ u ∨ {⟨0⟩, ⟨2⟩} ⊆ u},
        fun _ _ h hmem ↦ hmem.imp (fun h₁ ↦ h₁.trans h) (fun h₂ ↦ h₂.trans h)⟩,
      ⟨{v : Set (ULift.{u} (Fin 3)) | ⟨0⟩ ∈ v}, fun _ _ h hv ↦ h hv⟩) ∈
      monotoneNeighborhoodRelLifting ({(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨0⟩)} :
          SetRel (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3))) \
        PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor
          ({(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨0⟩)} :
            SetRel (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3))) := by
  let R : SetRel (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) := {(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨0⟩)}
  let U : UpperSet (Set (ULift.{u} (Fin 3))) :=
    ⟨{u | {⟨0⟩, ⟨1⟩} ⊆ u ∨ {⟨0⟩, ⟨2⟩} ⊆ u},
      fun _ _ h hmem ↦ hmem.imp (fun h₁ ↦ h₁.trans h) (fun h₂ ↦ h₂.trans h)⟩
  let V : UpperSet (Set (ULift.{u} (Fin 3))) := ⟨{v | ⟨0⟩ ∈ v}, fun _ _ h hv ↦ h hv⟩
  change (U, V) ∈ monotoneNeighborhoodRelLifting R \
    PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R
  refine ⟨?_, ?_⟩
  · rw [mem_monotoneNeighborhoodRelLifting]
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have h0 : (⟨0⟩ : ULift.{u} (Fin 3)) ∈ u := by
        rcases hu with h₁ | h₂
        · exact h₁ (Or.inl rfl)
        · exact h₂ (Or.inl rfl)
      refine ⟨{⟨0⟩}, rfl, fun y hy ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨⟨0⟩, h0, Or.inl rfl⟩
    · refine ⟨{⟨0⟩, ⟨1⟩}, Or.inl Set.Subset.rfl, fun x hx ↦ ?_⟩
      rcases hx with rfl | h1
      · exact ⟨⟨0⟩, hv, Or.inl rfl⟩
      · rw [Set.mem_singleton_iff] at h1
        subst h1
        exact ⟨⟨0⟩, hv, Or.inr rfl⟩
  · intro hBarr
    rw [PaperLib.CategoryTheory.Functor.mem_barrLifting] at hBarr
    obtain ⟨W : UpperSet (Set R), hW₁, _⟩ := hBarr
    have h02_mem : ({⟨0⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))) ∈ U := Or.inr Set.Subset.rfl
    have hpre_eq : PaperLib.SetRel.proj₁ R ⁻¹' ({⟨0⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))) =
        PaperLib.SetRel.proj₁ R ⁻¹' {⟨0⟩} := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [Set.mem_preimage, PaperLib.SetRel.proj₁_apply, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases hxy with h00 | h10
      · cases h00
        simp
      · rw [Set.mem_singleton_iff] at h10
        cases h10
        have h10' : (⟨1⟩ : ULift.{u} (Fin 3)) ≠ ⟨0⟩ :=
          fun h ↦ absurd (ULift.up.inj h) (by decide)
        have h12' : (⟨1⟩ : ULift.{u} (Fin 3)) ≠ ⟨2⟩ :=
          fun h ↦ absurd (ULift.up.inj h) (by decide)
        simp [h10', h12']
    have h0_mem : ({⟨0⟩} : Set (ULift.{u} (Fin 3))) ∈ U := by
      rw [← hW₁] at h02_mem ⊢
      rw [mem_monotoneNeighborhoodFunctor_map_iff] at h02_mem ⊢
      change PaperLib.SetRel.proj₁ R ⁻¹' ({⟨0⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))) ∈ W at h02_mem
      change PaperLib.SetRel.proj₁ R ⁻¹' {⟨0⟩} ∈ W
      rwa [← hpre_eq]
    rcases h0_mem with h₁ | h₂
    · have h10 : (⟨1⟩ : ULift.{u} (Fin 3)) = ⟨0⟩ :=
        Set.mem_singleton_iff.mp (h₁ (Or.inr (Set.mem_singleton _)))
      exact absurd (ULift.up.inj h10) (by decide)
    · have h20 : (⟨2⟩ : ULift.{u} (Fin 3)) = ⟨0⟩ :=
        Set.mem_singleton_iff.mp (h₂ (Or.inr (Set.mem_singleton _)))
      exact absurd (ULift.up.inj h20) (by decide)

/-- Without left-totality,
`PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R` can be strictly
contained in `monotoneNeighborhoodRelLifting R`: there exists a binary relation `R` on
`ULift.{u} (Fin 3)` with
`PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R <
monotoneNeighborhoodRelLifting R`. -/
theorem exists_barrLifting_monotoneNeighborhoodFunctor_lt :
    ∃ R : SetRel (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)),
      PaperLib.CategoryTheory.Functor.barrLifting monotoneNeighborhoodFunctor R <
        monotoneNeighborhoodRelLifting R := by
  refine ⟨{(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨0⟩)},
    (barrLifting_monotoneNeighborhoodFunctor_le _).lt_of_not_ge fun hle ↦ ?_⟩
  have h := mem_monotoneNeighborhoodRelLifting_sdiff_barrLifting.{u}
  exact h.2 (hle h.1)

end MonotoneNeighborhoodBarrComparison

namespace Coalgebra

open _root_.CategoryTheory.Endofunctor (Coalgebra)
open PaperLib.CategoryTheory.Endofunctor.Coalgebra (IsBarrBisimulation isBarrBisimulation_iff)

section MonotoneNeighborhoodBisimulation

universe u

/-- A relation `R : SetRel α.V β.V` between `monotoneNeighborhoodFunctor`-coalgebras `α` and `β`
on `Type u` is a monotone neighborhood bisimulation if `(x, y) ∈ R` implies
`(α.str x, β.str y) ∈ monotoneNeighborhoodRelLifting R`. -/
@[expose]
def IsMonotoneNeighborhoodBisimulation
    (α β : Coalgebra monotoneNeighborhoodFunctor.{u}) (R : SetRel α.V β.V) : Prop :=
  ∀ ⦃x : α.V⦄ ⦃y : β.V⦄, (x, y) ∈ R →
    (α.str x, β.str y) ∈ monotoneNeighborhoodRelLifting R

/-- Unfolding equivalence for `IsMonotoneNeighborhoodBisimulation`. -/
@[grind =]
lemma isMonotoneNeighborhoodBisimulation_iff
    {α β : Coalgebra monotoneNeighborhoodFunctor.{u}} {R : SetRel α.V β.V} :
    IsMonotoneNeighborhoodBisimulation α β R ↔
      ∀ ⦃x : α.V⦄ ⦃y : β.V⦄, (x, y) ∈ R →
        (α.str x, β.str y) ∈ monotoneNeighborhoodRelLifting R :=
  Iff.rfl

/-- The diagonal relation `SetRel.id` on any `monotoneNeighborhoodFunctor`-coalgebra `α` is a
monotone neighborhood bisimulation. -/
theorem isMonotoneNeighborhoodBisimulation_id
    (α : Coalgebra monotoneNeighborhoodFunctor.{u}) :
    IsMonotoneNeighborhoodBisimulation α α SetRel.id := by
  rintro x y (rfl : x = y)
  rw [monotoneNeighborhoodRelLifting_id]
  rfl

/-- Monotone neighborhood bisimulations are closed under relational converse `SetRel.inv`. -/
theorem IsMonotoneNeighborhoodBisimulation.inv
    {α β : Coalgebra monotoneNeighborhoodFunctor.{u}} {R : SetRel α.V β.V}
    (hR : IsMonotoneNeighborhoodBisimulation α β R) :
    IsMonotoneNeighborhoodBisimulation β α R.inv := by
  intro y x hyx
  rw [monotoneNeighborhoodRelLifting_inv, SetRel.mem_inv]
  exact hR hyx

/-- Monotone neighborhood bisimulations are closed under relational composition `SetRel.comp`. -/
theorem IsMonotoneNeighborhoodBisimulation.comp
    {α β γ : Coalgebra monotoneNeighborhoodFunctor.{u}}
    {R : SetRel α.V β.V} {S : SetRel β.V γ.V}
    (hR : IsMonotoneNeighborhoodBisimulation α β R)
    (hS : IsMonotoneNeighborhoodBisimulation β γ S) :
    IsMonotoneNeighborhoodBisimulation α γ (R.comp S) := by
  rintro x z ⟨y, hxy, hyz⟩
  exact monotoneNeighborhoodRelLifting_comp_le R S ⟨β.str y, hR hxy, hS hyz⟩

/-- The graph `Function.graph f` of `f : α.V → β.V` is a monotone neighborhood bisimulation
between `α` and `β` if and only if `↾f` commutes with the coalgebra structure maps. -/
theorem isMonotoneNeighborhoodBisimulation_graph_iff
    (α β : Coalgebra monotoneNeighborhoodFunctor.{u}) (f : α.V → β.V) :
    IsMonotoneNeighborhoodBisimulation α β (Function.graph f) ↔
      α.str ≫ monotoneNeighborhoodFunctor.map (↾f) = ↾f ≫ β.str := by
  simp only [isMonotoneNeighborhoodBisimulation_iff, monotoneNeighborhoodRelLifting_graph,
    Function.mem_graph]
  constructor
  · intro h
    exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ h rfl
  · rintro h x _ rfl
    exact types_congr_hom h x

/-- Every Barr bisimulation between `monotoneNeighborhoodFunctor`-coalgebras is a monotone
neighborhood bisimulation. -/
theorem IsBarrBisimulation.isMonotoneNeighborhoodBisimulation
    {α β : Coalgebra monotoneNeighborhoodFunctor.{u}} {R : SetRel α.V β.V}
    (hR : IsBarrBisimulation α β R) :
    IsMonotoneNeighborhoodBisimulation α β R :=
  fun _ _ hxy ↦ barrLifting_monotoneNeighborhoodFunctor_le R (hR hxy)

/-- For a left-total and surjective binary relation `R`, monotone neighborhood bisimulations
coincide with Barr bisimulations. -/
theorem isMonotoneNeighborhoodBisimulation_iff_isBarrBisimulation
    {α β : Coalgebra monotoneNeighborhoodFunctor.{u}} {R : SetRel α.V β.V}
    (htot : PaperLib.SetRel.IsTotal R) (hsurj : PaperLib.SetRel.IsSurjective R) :
    IsMonotoneNeighborhoodBisimulation α β R ↔ IsBarrBisimulation α β R := by
  simp only [isMonotoneNeighborhoodBisimulation_iff, isBarrBisimulation_iff,
    monotoneNeighborhoodRelLifting_eq_barrLifting_of_isTotal_of_isSurjective htot hsurj]

/-- Positive non-vacuity witness for `IsMonotoneNeighborhoodBisimulation` on the `[Nontrivial]`
carrier `Bool`. -/
theorem exists_isMonotoneNeighborhoodBisimulation :
    ∃ R : SetRel Bool Bool,
      R.Nonempty ∧
        IsMonotoneNeighborhoodBisimulation
          ⟨Bool, ↾fun b ↦ ⟨{u : Set Bool | b ∈ u}, fun _ _ h hb ↦ h hb⟩⟩
          ⟨Bool, ↾fun b ↦ ⟨{u : Set Bool | b ∈ u}, fun _ _ h hb ↦ h hb⟩⟩
          R :=
  ⟨SetRel.id, ⟨(true, true), rfl⟩, isMonotoneNeighborhoodBisimulation_id _⟩

private lemma not_isMonotoneNeighborhoodBisimulation_bool_singleton :
    ¬ IsMonotoneNeighborhoodBisimulation
      ⟨Bool, ↾fun b ↦
        if b then ⟨Set.univ, isUpperSet_univ⟩ else ⟨∅, isUpperSet_empty⟩⟩
      ⟨Bool, ↾fun b ↦
        if b then ⟨Set.univ, isUpperSet_univ⟩ else ⟨∅, isUpperSet_empty⟩⟩
      {(true, false)} := by
  intro h
  have hmem := h (Set.mem_singleton (true, false))
  rw [mem_monotoneNeighborhoodRelLifting] at hmem
  obtain ⟨v, hv, _⟩ := hmem.1 Set.univ (Set.mem_univ _)
  exact hv

/-- Negative non-tautology witness for `IsMonotoneNeighborhoodBisimulation` on the `[Nontrivial]`
carrier `Bool`. -/
theorem exists_not_isMonotoneNeighborhoodBisimulation :
    ∃ R : SetRel Bool Bool,
      ¬ IsMonotoneNeighborhoodBisimulation
        ⟨Bool, ↾fun b ↦
          if b then ⟨Set.univ, isUpperSet_univ⟩ else ⟨∅, isUpperSet_empty⟩⟩
        ⟨Bool, ↾fun b ↦
          if b then ⟨Set.univ, isUpperSet_univ⟩ else ⟨∅, isUpperSet_empty⟩⟩
        R :=
  ⟨{(true, false)}, not_isMonotoneNeighborhoodBisimulation_bool_singleton⟩

/-- Joint `[Nontrivial]` positive and negative witness for `IsMonotoneNeighborhoodBisimulation`. -/
theorem exists_nontrivial_isMonotoneNeighborhoodBisimulation_and_not :
    ∃ (X : Type) (_ : Nontrivial X) (α : Coalgebra monotoneNeighborhoodFunctor.{0})
      (_ : α.V = X) (R₁ R₂ : SetRel α.V α.V),
      R₁.Nonempty ∧ IsMonotoneNeighborhoodBisimulation α α R₁ ∧
        ¬ IsMonotoneNeighborhoodBisimulation α α R₂ := by
  let α : Coalgebra monotoneNeighborhoodFunctor.{0} :=
    ⟨Bool, ↾fun b ↦ if b then ⟨Set.univ, isUpperSet_univ⟩ else ⟨∅, isUpperSet_empty⟩⟩
  exact ⟨Bool, inferInstance, α, rfl, SetRel.id, {(true, false)},
    ⟨(true, true), rfl⟩, isMonotoneNeighborhoodBisimulation_id α,
    not_isMonotoneNeighborhoodBisimulation_bool_singleton⟩

end MonotoneNeighborhoodBisimulation

end Coalgebra

end PaperLib.CategoryTheory.Neighborhood
