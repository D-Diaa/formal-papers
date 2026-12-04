module

public import PaperLib.CategoryTheory.Limits.WeakPullback
public import PaperLib.CategoryTheory.Monad.Strong

import Mathlib.Order.FixedPoints

/-!
# Relational Lax Extensions, Barr's Theorem, and Coalgebraic Full Abstraction

This module develops relational lax extensions `PaperLib.CategoryTheory.Functor.LaxExtension` of
endofunctors on `Type u`, Barr's theorem characterizing weak-pullback-preserving endofunctors via
strictness of `PaperLib.CategoryTheory.Functor.barrLifting`, upper, lower, and Egli--Milner/Barr
powerset lax extensions on `PaperLib.CategoryTheory.powersetFunctor`, relational lax extensions
`PaperLib.CategoryTheory.Monad.LaxExtension` of strong monads on `Type u`, and the coalgebraic
equivalence theory of Rutten and Marti--Venema relating Aczel--Mendler bisimilarity
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.amBisim`, behavioral equivalence
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv`, and greatest lax bisimilarity
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim`.

## Main declarations

- `PaperLib.SetRel.prod`: componentwise Cartesian product `SetRel (A × X) (B × Y)` of two binary
  relations.
- `PaperLib.CategoryTheory.Functor.LaxExtension`: relational lax extension of
  `F : Type u ⥤ Type v`, with `PaperLib.CategoryTheory.Functor.LaxExtension.IsNormal`,
  `PaperLib.CategoryTheory.Functor.LaxExtension.IsSymmetric`,
  `PaperLib.CategoryTheory.Functor.LaxExtension.IsStrict`, and the double-functoriality identity
  `PaperLib.CategoryTheory.Functor.LaxExtension.app_graph_comp_comp_cograph`.
- `PaperLib.CategoryTheory.Functor.barrLaxExtension`,
  `PaperLib.CategoryTheory.Functor.barrLifting_isStrictExtension_iff_preservesWeakPullbacks`,
  `PaperLib.CategoryTheory.Functor.barrLifting_eq_of_isStrict`: Barr's theorem characterizing weak
  pullback preservation via strict relational extensions and uniqueness of strict extensions.
- `PaperLib.CategoryTheory.powersetUpperLaxExtension`,
  `PaperLib.CategoryTheory.powersetLowerLaxExtension`,
  `PaperLib.CategoryTheory.powersetBarrLaxExtension`: the upper, lower, and Barr powerset lax
  extensions.
- `PaperLib.CategoryTheory.Monad.LaxExtension`: relational lax extension of a strong monad
  `(T : Monad (Type u), σ : T.LeftStrength)` compatible with `η`, `μ`, and `σ`.
- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsBehavEquivRel`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv_iff_terminal`: behavioral equivalence of
  coalgebra states and its characterization via terminal coalgebras.
- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.amBisim`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsLaxBisimulation`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.rutten_amBisim_eq_behavEquiv`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.martiVenema_laxBisim_eq_behavEquiv`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.exists_not_normal_laxBisim_ne_behavEquiv`:
  Rutten's theorem, full abstraction for normal lax extensions, and a separating counterexample
  showing normality cannot be omitted.
-/

public section

namespace PaperLib.SetRel

section Prod

variable {A : Type*} {B : Type*} {X : Type*} {Y : Type*}

/-- Componentwise product relation `SetRel (A × X) (B × Y)` formed from `R : SetRel A B` and
`S : SetRel X Y`. -/
def prod (R : SetRel A B) (S : SetRel X Y) : SetRel (A × X) (B × Y) :=
  {pq : (A × X) × (B × Y) | (pq.1.1, pq.2.1) ∈ R ∧ (pq.1.2, pq.2.2) ∈ S}

/-- Definitional characterization of `PaperLib.SetRel.prod`. -/
lemma prod_def (R : SetRel A B) (S : SetRel X Y) :
    prod R S = {pq : (A × X) × (B × Y) | (pq.1.1, pq.2.1) ∈ R ∧ (pq.1.2, pq.2.2) ∈ S} := by
  rfl

/-- Elementwise membership characterization of `PaperLib.SetRel.prod`. -/
@[simp, grind =]
lemma mem_prod {R : SetRel A B} {S : SetRel X Y} {p : A × X} {q : B × Y} :
    (p, q) ∈ prod R S ↔ (p.1, q.1) ∈ R ∧ (p.2, q.2) ∈ S := by
  rfl

/-- Monotonicity of `PaperLib.SetRel.prod` in both arguments. -/
theorem prod_mono {R₁ R₂ : SetRel A B} {S₁ S₂ : SetRel X Y} (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) :
    prod R₁ S₁ ≤ prod R₂ S₂ :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨hR h₁, hS h₂⟩

/-- `PaperLib.SetRel.prod` preserves identity relations. -/
@[simp]
theorem prod_id (A : Type*) (X : Type*) :
    prod (_root_.SetRel.id : SetRel A A) (_root_.SetRel.id : SetRel X X) = _root_.SetRel.id := by
  ext ⟨⟨a₁, x₁⟩, ⟨a₂, x₂⟩⟩
  simp [Prod.ext_iff]

/-- `PaperLib.SetRel.prod` commutes with relational converse `SetRel.inv`. -/
@[simp]
theorem prod_inv (R : SetRel A B) (S : SetRel X Y) :
    (prod R S).inv = prod R.inv S.inv := by
  rfl

end Prod

end PaperLib.SetRel

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

namespace Functor

section LaxExtension

universe u v

/-- A relational lax extension of a functor `F : Type u ⥤ Type v` lifts binary relations
`R : SetRel X Y` to `SetRel (F.obj X) (F.obj Y)` monotonically, laxly with respect to relational
composition, and extending function graphs and converse graphs. -/
@[ext]
structure LaxExtension (F : Type u ⥤ Type v) where
  /-- Action on binary relations `SetRel X Y → SetRel (F.obj X) (F.obj Y)`. -/
  app {X Y : Type u} : SetRel X Y → SetRel (F.obj X) (F.obj Y)
  /-- Monotonicity with respect to relation inclusion. -/
  mono {X Y : Type u} {R S : SetRel X Y} : R ≤ S → app R ≤ app S
  /-- Lax preservation of relational composition. -/
  comp_le {X Y Z : Type u} (R : SetRel X Y) (S : SetRel Y Z) :
    (app R).comp (app S) ≤ app (R.comp S)
  /-- Extension of function graphs. -/
  graph_le {X Y : Type u} (f : X → Y) :
    _root_.Function.graph (F.map (↾f)) ≤ app (_root_.Function.graph f)
  /-- Extension of converse function graphs. -/
  cograph_le {X Y : Type u} (f : X → Y) :
    PaperLib.Function.cograph (F.map (↾f)) ≤ app (PaperLib.Function.cograph f)

namespace LaxExtension

variable {F : Type u ⥤ Type v} (L : LaxExtension F) {W X Y Z : Type u}

/-- Monotonicity of `L.app` in dot notation. -/
lemma app_mono {R S : SetRel X Y} (h : R ≤ S) : L.app R ≤ L.app S := L.mono h

/-- Lax composition inequality for `L.app` in dot notation. -/
lemma app_comp_le (R : SetRel X Y) (S : SetRel Y Z) :
    (L.app R).comp (L.app S) ≤ L.app (R.comp S) :=
  L.comp_le R S

/-- Every lax extension contains the diagonal relation at `SetRel.id`. -/
lemma id_le_app_id (X : Type u) : _root_.SetRel.id ≤ L.app (_root_.SetRel.id : SetRel X X) := by
  rw [← _root_.Function.graph_id]
  exact (le_of_eq (by
    ext ⟨a, b⟩
    simp [show (↾(id : X → X)) = 𝟙 X from rfl])).trans (L.graph_le id)

/-- Double-functoriality identity for any lax extension: precomposing with `Function.graph f` and
postcomposing with `PaperLib.Function.cograph g` commutes strictly with `L.app`. -/
theorem app_graph_comp_comp_cograph (R : SetRel X Y) (f : W → X) (g : Z → Y) :
    L.app ((_root_.Function.graph f).comp (R.comp (PaperLib.Function.cograph g))) =
      (_root_.Function.graph (F.map (↾f))).comp
        ((L.app R).comp (PaperLib.Function.cograph (F.map (↾g)))) := by
  refine le_antisymm ?_ ?_
  · let T := (_root_.Function.graph f).comp (R.comp (PaperLib.Function.cograph g))
    have hT : (PaperLib.Function.cograph f).comp (T.comp (_root_.Function.graph g)) ≤ R := by
      rw [← _root_.SetRel.comp_assoc, ← _root_.SetRel.comp_assoc]
      refine (_root_.SetRel.comp_subset_comp_left
        (_root_.SetRel.comp_subset_comp_left
          (_root_.CategoryTheory.cograph_comp_graph_le_id f))).trans ?_
      rw [_root_.SetRel.id_comp, _root_.SetRel.comp_assoc]
      exact (_root_.SetRel.comp_subset_comp_right
        (_root_.CategoryTheory.cograph_comp_graph_le_id g)).trans
        (by rw [_root_.SetRel.comp_id])
    have h1 : L.app T ≤
        (_root_.Function.graph (F.map (↾f))).comp
          (((PaperLib.Function.cograph (F.map (↾f))).comp ((L.app T).comp
            (_root_.Function.graph (F.map (↾g))))).comp
            (PaperLib.Function.cograph (F.map (↾g)))) := by
      refine (le_of_eq (_root_.SetRel.id_comp _).symm).trans ?_
      refine (_root_.SetRel.comp_subset_comp_left
        (_root_.CategoryTheory.id_le_graph_comp_cograph (F.map (↾f)))).trans ?_
      rw [_root_.SetRel.comp_assoc]
      refine _root_.SetRel.comp_subset_comp_right ?_
      refine (le_of_eq (_root_.SetRel.comp_id _).symm).trans ?_
      refine (_root_.SetRel.comp_subset_comp_right
        (_root_.CategoryTheory.id_le_graph_comp_cograph (F.map (↾g)))).trans ?_
      rw [← _root_.SetRel.comp_assoc, ← _root_.SetRel.comp_assoc]
    refine h1.trans
      (_root_.SetRel.comp_subset_comp_right (_root_.SetRel.comp_subset_comp_left ?_))
    refine (_root_.SetRel.comp_subset_comp (L.cograph_le f)
      (_root_.SetRel.comp_subset_comp_right (L.graph_le g))).trans ?_
    exact (_root_.SetRel.comp_subset_comp_right (L.comp_le T (_root_.Function.graph g))).trans
      ((L.comp_le (PaperLib.Function.cograph f) (T.comp (_root_.Function.graph g))).trans
        (L.mono hT))
  · refine (_root_.SetRel.comp_subset_comp (L.graph_le f)
      (_root_.SetRel.comp_subset_comp_right (L.cograph_le g))).trans ?_
    exact (_root_.SetRel.comp_subset_comp_right (L.comp_le R (PaperLib.Function.cograph g))).trans
      (L.comp_le (_root_.Function.graph f) (R.comp (PaperLib.Function.cograph g)))

/-- Special case of
`PaperLib.CategoryTheory.Functor.LaxExtension.app_graph_comp_comp_cograph` for precomposition with
`Function.graph f`. -/
theorem app_graph_comp (f : W → X) (R : SetRel X Y) :
    L.app ((_root_.Function.graph f).comp R) =
      (_root_.Function.graph (F.map (↾f))).comp (L.app R) := by
  have h := L.app_graph_comp_comp_cograph R f id
  rw [PaperLib.Function.cograph_id, _root_.SetRel.comp_id,
    show (↾(id : Y → Y)) = 𝟙 Y from rfl, _root_.CategoryTheory.Functor.map_id] at h
  have hid : PaperLib.Function.cograph (𝟙 (F.obj Y)) = _root_.SetRel.id := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rwa [hid, _root_.SetRel.comp_id] at h

/-- Special case of
`PaperLib.CategoryTheory.Functor.LaxExtension.app_graph_comp_comp_cograph` for postcomposition
with `PaperLib.Function.cograph g`. -/
theorem app_comp_cograph (R : SetRel X Y) (g : Z → Y) :
    L.app (R.comp (PaperLib.Function.cograph g)) =
      (L.app R).comp (PaperLib.Function.cograph (F.map (↾g))) := by
  have h := L.app_graph_comp_comp_cograph R id g
  rw [_root_.Function.graph_id, _root_.SetRel.id_comp,
    show (↾(id : X → X)) = 𝟙 X from rfl, _root_.CategoryTheory.Functor.map_id] at h
  have hid : _root_.Function.graph (𝟙 (F.obj X)) = _root_.SetRel.id := rfl
  rwa [hid, _root_.SetRel.id_comp] at h

/-- Every lax extension dominates the Barr relation lifting
`PaperLib.CategoryTheory.Functor.barrLifting F`. -/
theorem barrLifting_le_app (R : SetRel X Y) : barrLifting F R ≤ L.app R := by
  rw [barrLifting_def]
  refine (_root_.SetRel.comp_subset_comp (L.cograph_le (PaperLib.SetRel.proj₁ R))
    (L.graph_le (PaperLib.SetRel.proj₂ R))).trans ?_
  exact (L.comp_le _ _).trans_eq
    (congrArg L.app (PaperLib.SetRel.cograph_proj₁_comp_graph_proj₂ R))

/-- A lax extension `L` is *normal* if it preserves identity relations strictly. -/
def IsNormal : Prop := ∀ X : Type u, L.app (_root_.SetRel.id : SetRel X X) = _root_.SetRel.id

/-- Elementwise characterization of `PaperLib.CategoryTheory.Functor.LaxExtension.IsNormal`. -/
@[grind =]
lemma isNormal_iff :
    L.IsNormal ↔ ∀ X : Type u, L.app (_root_.SetRel.id : SetRel X X) = _root_.SetRel.id :=
  Iff.rfl

/-- A lax extension `L` is *symmetric* if `L.app` commutes with relational converse `SetRel.inv`. -/
def IsSymmetric : Prop := ∀ {X Y : Type u} (R : SetRel X Y), L.app R.inv = (L.app R).inv

/-- Elementwise characterization of `PaperLib.CategoryTheory.Functor.LaxExtension.IsSymmetric`. -/
@[grind =]
lemma isSymmetric_iff :
    L.IsSymmetric ↔ ∀ {X Y : Type u} (R : SetRel X Y), L.app R.inv = (L.app R).inv :=
  Iff.rfl

/-- A lax extension `L` is *strict* if it preserves relational composition, function graphs, and
converse graphs strictly. -/
def IsStrict : Prop :=
  (∀ {X Y Z : Type u} (R : SetRel X Y) (S : SetRel Y Z),
    L.app (R.comp S) = (L.app R).comp (L.app S)) ∧
  (∀ {X Y : Type u} (f : X → Y),
    L.app (_root_.Function.graph f) = _root_.Function.graph (F.map (↾f))) ∧
  (∀ {X Y : Type u} (f : X → Y),
    L.app (PaperLib.Function.cograph f) = PaperLib.Function.cograph (F.map (↾f)))

/-- Explicit characterization of `PaperLib.CategoryTheory.Functor.LaxExtension.IsStrict`. -/
@[grind =]
lemma isStrict_iff :
    L.IsStrict ↔
      (∀ {X Y Z : Type u} (R : SetRel X Y) (S : SetRel Y Z),
        L.app (R.comp S) = (L.app R).comp (L.app S)) ∧
      (∀ {X Y : Type u} (f : X → Y),
        L.app (_root_.Function.graph f) = _root_.Function.graph (F.map (↾f))) ∧
      (∀ {X Y : Type u} (f : X → Y),
        L.app (PaperLib.Function.cograph f) = PaperLib.Function.cograph (F.map (↾f))) :=
  Iff.rfl

/-- Every strict lax extension is normal. -/
theorem IsStrict.isNormal {L : LaxExtension F} (h : L.IsStrict) : L.IsNormal := by
  intro X
  rw [← _root_.Function.graph_id, h.2.1]
  ext ⟨a, b⟩
  simp [show (↾(id : X → X)) = 𝟙 X from rfl]

/-- Every strict lax extension equals `PaperLib.CategoryTheory.Functor.barrLifting F` on all
relations. -/
theorem eq_barrLifting_of_isStrict {L : LaxExtension F} (h : L.IsStrict) (R : SetRel X Y) :
    L.app R = barrLifting F R := by
  calc L.app R =
        L.app ((PaperLib.Function.cograph (PaperLib.SetRel.proj₁ R)).comp
          (_root_.Function.graph (PaperLib.SetRel.proj₂ R))) := by
        rw [PaperLib.SetRel.cograph_proj₁_comp_graph_proj₂]
    _ = (L.app (PaperLib.Function.cograph (PaperLib.SetRel.proj₁ R))).comp
          (L.app (_root_.Function.graph (PaperLib.SetRel.proj₂ R))) := h.1 _ _
    _ = (PaperLib.Function.cograph (F.map (↾PaperLib.SetRel.proj₁ R))).comp
          (_root_.Function.graph (F.map (↾PaperLib.SetRel.proj₂ R))) := by
        rw [h.2.2, h.2.1]
    _ = barrLifting F R := (barrLifting_def F R).symm

/-- Every strict lax extension is symmetric. -/
theorem IsStrict.isSymmetric {L : LaxExtension F} (h : L.IsStrict) : L.IsSymmetric := by
  intro X Y R
  rw [eq_barrLifting_of_isStrict h, eq_barrLifting_of_isStrict h, barrLifting_inv]

end LaxExtension

section BarrTheorem

/-- When `F : Type u ⥤ Type u` preserves weak pullbacks,
`PaperLib.CategoryTheory.Functor.barrLifting F` forms a relational lax extension
`PaperLib.CategoryTheory.Functor.barrLaxExtension F`. -/
@[expose] def barrLaxExtension (F : Type u ⥤ Type u) [PreservesWeakPullbacks F] :
    LaxExtension F where
  app := barrLifting F
  mono := barrLifting_mono F
  comp_le R S := (barrLifting_comp F R S).ge
  graph_le f := (barrLifting_graph F f).ge
  cograph_le f := (barrLifting_cograph F f).ge

@[simp, grind =]
lemma barrLaxExtension_app (F : Type u ⥤ Type u) [PreservesWeakPullbacks F]
    {X Y : Type u} (R : SetRel X Y) :
    (barrLaxExtension F).app R = barrLifting F R :=
  rfl

/-- `PaperLib.CategoryTheory.Functor.barrLaxExtension F` is normal. -/
theorem barrLaxExtension_isNormal (F : Type u ⥤ Type u) [PreservesWeakPullbacks F] :
    (barrLaxExtension F).IsNormal :=
  barrLifting_id F

/-- `PaperLib.CategoryTheory.Functor.barrLaxExtension F` is symmetric. -/
theorem barrLaxExtension_isSymmetric (F : Type u ⥤ Type u) [PreservesWeakPullbacks F] :
    (barrLaxExtension F).IsSymmetric :=
  barrLifting_inv F

/-- `PaperLib.CategoryTheory.Functor.barrLaxExtension F` is strict. -/
theorem barrLaxExtension_isStrict (F : Type u ⥤ Type u) [PreservesWeakPullbacks F] :
    (barrLaxExtension F).IsStrict :=
  ⟨fun R S ↦ barrLifting_comp F R S, barrLifting_graph F, barrLifting_cograph F⟩

/-- **Barr's Theorem (Existence / Characterization)**: an endofunctor `F : Type u ⥤ Type u`
preserves weak pullbacks if and only if `PaperLib.CategoryTheory.Functor.barrLifting F` satisfies
monotonicity, strict compositionality, and strict graph/cograph extension (equivalently, `F` admits
a strict relational lax extension). -/
theorem barrLifting_isStrictExtension_iff_preservesWeakPullbacks (F : Type u ⥤ Type u) :
    ((∀ {X Y : Type u} {R S : SetRel X Y}, R ≤ S → barrLifting F R ≤ barrLifting F S) ∧
      (∀ {X Y Z : Type u} (R : SetRel X Y) (S : SetRel Y Z),
        barrLifting F (R.comp S) = (barrLifting F R).comp (barrLifting F S)) ∧
      (∀ {X Y : Type u} (f : X → Y),
        barrLifting F (_root_.Function.graph f) = _root_.Function.graph (F.map (↾f))) ∧
      (∀ {X Y : Type u} (f : X → Y),
        barrLifting F (PaperLib.Function.cograph f) = PaperLib.Function.cograph (F.map (↾f)))) ↔
      PreservesWeakPullbacks F := by
  refine ⟨fun ⟨_, hcomp, _, _⟩ ↦ ?_, fun _ ↦
    ⟨barrLifting_mono F, fun R S ↦ barrLifting_comp F R S,
      barrLifting_graph F, barrLifting_cograph F⟩⟩
  rw [preservesWeakPullbacks_types_iff]
  intro X Y Z f g a b hab
  have hmem : (a, b) ∈
      (barrLifting F (_root_.Function.graph f)).comp
        (barrLifting F (PaperLib.Function.cograph g)) := by
    rw [barrLifting_graph, barrLifting_cograph]
    exact ⟨F.map (↾f) a, rfl, hab.symm⟩
  rw [← hcomp (_root_.Function.graph f) (PaperLib.Function.cograph g), mem_barrLifting] at hmem
  obtain ⟨w₀, hw₁, hw₂⟩ := hmem
  let toPb : ↥((_root_.Function.graph f).comp (PaperLib.Function.cograph g)) →
      Limits.Types.PullbackObj (↾f) (↾g) := fun p ↦
    ⟨p.1, by
      obtain ⟨z, hfz, hgz⟩ := p.2
      exact hfz.trans hgz.symm⟩
  refine ⟨F.map (↾toPb) w₀, ?_, ?_⟩
  · have hcomp1 : (Limits.Types.pullbackCone (↾f) (↾g)).fst ∘ toPb =
        PaperLib.SetRel.proj₁ ((_root_.Function.graph f).comp (PaperLib.Function.cograph g)) :=
      rfl
    change (F.map (↾toPb) ≫ F.map (Limits.Types.pullbackCone (↾f) (↾g)).fst) w₀ = a
    rw [← F.map_comp, show (↾toPb ≫ (Limits.Types.pullbackCone (↾f) (↾g)).fst) =
      ↾((Limits.Types.pullbackCone (↾f) (↾g)).fst ∘ toPb) from rfl, hcomp1]
    exact hw₁
  · have hcomp2 : (Limits.Types.pullbackCone (↾f) (↾g)).snd ∘ toPb =
        PaperLib.SetRel.proj₂ ((_root_.Function.graph f).comp (PaperLib.Function.cograph g)) :=
      rfl
    change (F.map (↾toPb) ≫ F.map (Limits.Types.pullbackCone (↾f) (↾g)).snd) w₀ = b
    rw [← F.map_comp, show (↾toPb ≫ (Limits.Types.pullbackCone (↾f) (↾g)).snd) =
      ↾((Limits.Types.pullbackCone (↾f) (↾g)).snd ∘ toPb) from rfl, hcomp2]
    exact hw₂

/-- **Barr's Theorem (Uniqueness)**: every monotone relational extension `L` of
`F : Type u ⥤ Type v` that preserves composition, graphs, and cographs strictly coincides with
`PaperLib.CategoryTheory.Functor.barrLifting F`. -/
theorem barrLifting_eq_of_isStrict {F : Type u ⥤ Type v} (L : LaxExtension F)
    (hstrict : L.IsStrict) {X Y : Type u} (R : SetRel X Y) :
    L.app R = barrLifting F R :=
  LaxExtension.eq_barrLifting_of_isStrict hstrict R

end BarrTheorem

end LaxExtension

end Functor

section PowersetLaxExtensions

universe u

private abbrev pSet {X : Type u} (A : powersetFunctor.obj X) : Set X := A

private abbrev pOfSet {X : Type u} (A : Set X) : powersetFunctor.obj X := A

/-- Upper Egli--Milner relational lax extension on `PaperLib.CategoryTheory.powersetFunctor.{u}`:
`(A, B)` is related iff `∀ x ∈ A, ∃ y ∈ B, (x, y) ∈ R`. -/
def powersetUpperLaxExtension : Functor.LaxExtension powersetFunctor.{u} where
  app R := {p | ∀ x ∈ pSet p.1, ∃ y ∈ pSet p.2, (x, y) ∈ R}
  mono := fun h _ hA x hx ↦ let ⟨y, hy, hxy⟩ := hA x hx; ⟨y, hy, h hxy⟩
  comp_le := fun _ _ _ ⟨_, hAB, hBC⟩ x hx ↦
    let ⟨y, hy, hxy⟩ := hAB x hx
    let ⟨z, hz, hyz⟩ := hBC y hy
    ⟨z, hz, y, hxy, hyz⟩
  graph_le := fun f ⟨A, B⟩ hfx x hx ↦ by
    change f '' pSet A = pSet B at hfx
    exact ⟨f x, hfx ▸ ⟨x, hx, rfl⟩, rfl⟩
  cograph_le := fun f ⟨A, B⟩ hfy y hy ↦ by
    change f '' pSet B = pSet A at hfy
    rw [← hfy] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩

@[simp, grind =]
lemma mem_powersetUpperLaxExtension_app {X Y : Type u} {R : SetRel X Y}
    {A : Set X} {B : Set Y} :
    (dsimp% (A, B) ∈ powersetUpperLaxExtension.app R) ↔
      ∀ x ∈ A, ∃ y ∈ B, (x, y) ∈ R :=
  Iff.rfl

/-- Lower Egli--Milner relational lax extension on `PaperLib.CategoryTheory.powersetFunctor.{u}`:
`(A, B)` is related iff `∀ y ∈ B, ∃ x ∈ A, (x, y) ∈ R`. -/
def powersetLowerLaxExtension : Functor.LaxExtension powersetFunctor.{u} where
  app R := {p | ∀ y ∈ pSet p.2, ∃ x ∈ pSet p.1, (x, y) ∈ R}
  mono := fun h _ hB y hy ↦ let ⟨x, hx, hxy⟩ := hB y hy; ⟨x, hx, h hxy⟩
  comp_le := fun _ _ _ ⟨_, hAB, hBC⟩ z hz ↦
    let ⟨y, hy, hyz⟩ := hBC z hz
    let ⟨x, hx, hxy⟩ := hAB y hy
    ⟨x, hx, y, hxy, hyz⟩
  graph_le := fun f ⟨A, B⟩ hfx y hy ↦ by
    change f '' pSet A = pSet B at hfx
    rw [← hfx] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  cograph_le := fun f ⟨A, B⟩ hfy x hx ↦ by
    change f '' pSet B = pSet A at hfy
    exact ⟨f x, hfy ▸ ⟨x, hx, rfl⟩, rfl⟩

@[simp, grind =]
lemma mem_powersetLowerLaxExtension_app {X Y : Type u} {R : SetRel X Y}
    {A : Set X} {B : Set Y} :
    (dsimp% (A, B) ∈ powersetLowerLaxExtension.app R) ↔
      ∀ y ∈ B, ∃ x ∈ A, (x, y) ∈ R :=
  Iff.rfl

/-- Egli--Milner / Barr relational lax extension on
`PaperLib.CategoryTheory.powersetFunctor.{u}`, defined as the intersection of the upper and lower
powerset lax extensions. -/
def powersetBarrLaxExtension : Functor.LaxExtension powersetFunctor.{u} where
  app R := powersetUpperLaxExtension.app R ⊓ powersetLowerLaxExtension.app R
  mono := fun h ↦ inf_le_inf (powersetUpperLaxExtension.mono h) (powersetLowerLaxExtension.mono h)
  comp_le := fun R S _ ⟨B, hAB, hBC⟩ ↦
    ⟨powersetUpperLaxExtension.comp_le R S ⟨B, hAB.1, hBC.1⟩,
     powersetLowerLaxExtension.comp_le R S ⟨B, hAB.2, hBC.2⟩⟩
  graph_le := fun f ↦
    le_inf (powersetUpperLaxExtension.graph_le f) (powersetLowerLaxExtension.graph_le f)
  cograph_le := fun f ↦
    le_inf (powersetUpperLaxExtension.cograph_le f) (powersetLowerLaxExtension.cograph_le f)

@[simp, grind =]
lemma mem_powersetBarrLaxExtension_app {X Y : Type u} {R : SetRel X Y}
    {A : Set X} {B : Set Y} :
    (dsimp% (A, B) ∈ powersetBarrLaxExtension.app R) ↔
      (∀ x ∈ A, ∃ y ∈ B, (x, y) ∈ R) ∧ (∀ y ∈ B, ∃ x ∈ A, (x, y) ∈ R) :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.powersetUpperLaxExtension` is not normal: at `PUnit.{u + 1}`,
`(∅, Set.univ)` belongs to `powersetUpperLaxExtension.app SetRel.id` while `∅ ≠ Set.univ`. -/
theorem not_isNormal_powersetUpperLaxExtension :
    ¬ powersetUpperLaxExtension.{u}.IsNormal := by
  intro h
  have hmem : (pOfSet (∅ : Set PUnit.{u + 1}), pOfSet (Set.univ : Set PUnit.{u + 1})) ∈
      powersetUpperLaxExtension.app (_root_.SetRel.id : SetRel PUnit.{u + 1} PUnit.{u + 1}) :=
    fun _ hx ↦ False.elim hx
  rw [h PUnit.{u + 1}, _root_.SetRel.mem_id] at hmem
  exact Set.empty_ne_univ hmem

/-- `PaperLib.CategoryTheory.powersetUpperLaxExtension` is not symmetric. -/
theorem not_isSymmetric_powersetUpperLaxExtension :
    ¬ powersetUpperLaxExtension.{u}.IsSymmetric := by
  intro h
  have hsym := h (_root_.SetRel.id : SetRel PUnit.{u + 1} PUnit.{u + 1})
  have hmem : (pOfSet (Set.univ : Set PUnit.{u + 1}), pOfSet (∅ : Set PUnit.{u + 1})) ∈
      (powersetUpperLaxExtension.app
        (_root_.SetRel.id : SetRel PUnit.{u + 1} PUnit.{u + 1})).inv :=
    fun _ hx ↦ False.elim hx
  rw [← hsym, _root_.SetRel.inv_id] at hmem
  obtain ⟨_, hy, _⟩ := hmem PUnit.unit (Set.mem_univ _)
  exact hy

/-- `PaperLib.CategoryTheory.powersetUpperLaxExtension` is not strict. -/
theorem not_isStrict_powersetUpperLaxExtension :
    ¬ powersetUpperLaxExtension.{u}.IsStrict :=
  fun h ↦ not_isNormal_powersetUpperLaxExtension h.isNormal

/-- `PaperLib.CategoryTheory.powersetLowerLaxExtension` is not normal. -/
theorem not_isNormal_powersetLowerLaxExtension :
    ¬ powersetLowerLaxExtension.{u}.IsNormal := by
  intro h
  have hmem : (pOfSet (Set.univ : Set PUnit.{u + 1}), pOfSet (∅ : Set PUnit.{u + 1})) ∈
      powersetLowerLaxExtension.app (_root_.SetRel.id : SetRel PUnit.{u + 1} PUnit.{u + 1}) :=
    fun _ hy ↦ False.elim hy
  rw [h PUnit.{u + 1}, _root_.SetRel.mem_id] at hmem
  exact Set.empty_ne_univ hmem.symm

/-- `PaperLib.CategoryTheory.powersetLowerLaxExtension` is not symmetric. -/
theorem not_isSymmetric_powersetLowerLaxExtension :
    ¬ powersetLowerLaxExtension.{u}.IsSymmetric := by
  intro h
  have hsym := h (_root_.SetRel.id : SetRel PUnit.{u + 1} PUnit.{u + 1})
  have hmem : (pOfSet (∅ : Set PUnit.{u + 1}), pOfSet (Set.univ : Set PUnit.{u + 1})) ∈
      (powersetLowerLaxExtension.app
        (_root_.SetRel.id : SetRel PUnit.{u + 1} PUnit.{u + 1})).inv :=
    fun _ hy ↦ False.elim hy
  rw [← hsym, _root_.SetRel.inv_id] at hmem
  obtain ⟨_, hx, _⟩ := hmem PUnit.unit (Set.mem_univ _)
  exact hx

/-- `PaperLib.CategoryTheory.powersetLowerLaxExtension` is not strict. -/
theorem not_isStrict_powersetLowerLaxExtension :
    ¬ powersetLowerLaxExtension.{u}.IsStrict :=
  fun h ↦ not_isNormal_powersetLowerLaxExtension h.isNormal

/-- `PaperLib.CategoryTheory.powersetBarrLaxExtension` coincides with the Barr relation lifting
`PaperLib.CategoryTheory.Functor.barrLifting powersetFunctor` on every binary relation. -/
theorem powersetBarrLaxExtension_app_eq_barrLifting {X Y : Type u} (R : SetRel X Y) :
    powersetBarrLaxExtension.app R = Functor.barrLifting powersetFunctor R := by
  ext ⟨A, B⟩
  rw [Functor.mem_barrLifting]
  change ((∀ x ∈ pSet A, ∃ y ∈ pSet B, (x, y) ∈ R) ∧
      (∀ y ∈ pSet B, ∃ x ∈ pSet A, (x, y) ∈ R)) ↔ _
  constructor
  · rintro ⟨hAB, hBA⟩
    refine ⟨pOfSet {p : R | p.1.1 ∈ pSet A ∧ p.1.2 ∈ pSet B},
      Set.ext fun x ↦ ?_, Set.ext fun y ↦ ?_⟩
    · constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp.1
      · intro hxA
        obtain ⟨y, hyB, hxy⟩ := hAB x hxA
        exact ⟨⟨(x, y), hxy⟩, ⟨hxA, hyB⟩, rfl⟩
    · constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp.2
      · intro hyB
        obtain ⟨x, hxA, hxy⟩ := hBA y hyB
        exact ⟨⟨(x, y), hxy⟩, ⟨hxA, hyB⟩, rfl⟩
  · rintro ⟨W, hWA, hWB⟩
    change PaperLib.SetRel.proj₁ R '' pSet W = pSet A at hWA
    change PaperLib.SetRel.proj₂ R '' pSet W = pSet B at hWB
    rw [← hWA, ← hWB]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hpW, rfl⟩
      exact ⟨p.1.2, ⟨p, hpW, rfl⟩, p.2⟩
    · rintro _ ⟨p, hpW, rfl⟩
      exact ⟨p.1.1, ⟨p, hpW, rfl⟩, p.2⟩

/-- `PaperLib.CategoryTheory.powersetBarrLaxExtension` is normal. -/
theorem powersetBarrLaxExtension_isNormal : powersetBarrLaxExtension.{u}.IsNormal := by
  intro X
  rw [powersetBarrLaxExtension_app_eq_barrLifting, Functor.barrLifting_id]

/-- `PaperLib.CategoryTheory.powersetBarrLaxExtension` is symmetric. -/
theorem powersetBarrLaxExtension_isSymmetric : powersetBarrLaxExtension.{u}.IsSymmetric := by
  intro X Y R
  rw [powersetBarrLaxExtension_app_eq_barrLifting, powersetBarrLaxExtension_app_eq_barrLifting,
    Functor.barrLifting_inv]

/-- The covariant powerset functor `PaperLib.CategoryTheory.powersetFunctor.{u}` preserves weak
pullbacks. -/
theorem preservesWeakPullbacks_powersetFunctor :
    Functor.PreservesWeakPullbacks powersetFunctor.{u} := by
  rw [← Functor.barrLifting_isStrictExtension_iff_preservesWeakPullbacks]
  refine ⟨Functor.barrLifting_mono powersetFunctor,
    fun R S ↦ le_antisymm (Functor.barrLifting_comp_le powersetFunctor R S) ?_,
    Functor.barrLifting_graph powersetFunctor, Functor.barrLifting_cograph powersetFunctor⟩
  rw [← powersetBarrLaxExtension_app_eq_barrLifting,
    ← powersetBarrLaxExtension_app_eq_barrLifting,
    ← powersetBarrLaxExtension_app_eq_barrLifting]
  exact powersetBarrLaxExtension.comp_le R S

/-- `PaperLib.CategoryTheory.powersetBarrLaxExtension` is strict. -/
theorem powersetBarrLaxExtension_isStrict : powersetBarrLaxExtension.{u}.IsStrict := by
  have : Functor.PreservesWeakPullbacks powersetFunctor.{u} :=
    preservesWeakPullbacks_powersetFunctor
  refine ⟨fun R S ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [powersetBarrLaxExtension_app_eq_barrLifting, powersetBarrLaxExtension_app_eq_barrLifting,
      powersetBarrLaxExtension_app_eq_barrLifting, Functor.barrLifting_comp]
  · rw [powersetBarrLaxExtension_app_eq_barrLifting, Functor.barrLifting_graph]
  · rw [powersetBarrLaxExtension_app_eq_barrLifting, Functor.barrLifting_cograph]

end PowersetLaxExtensions

namespace Monad

section LaxExtension

universe u

open _root_.CategoryTheory.MonoidalCategory

/-- A relational lax extension of a strong monad `(T : Monad (Type u), σ : T.LeftStrength)` is a
relational lax extension of the underlying endofunctor `T` compatible with the unit `T.η`, the
multiplication `T.μ`, and the left tensorial strength `σ`. -/
@[ext]
structure LaxExtension {T : _root_.CategoryTheory.Monad (Type u)} (σ : T.LeftStrength) extends
    Functor.LaxExtension (T : Type u ⥤ Type u) where
  /-- Compatibility with the monad unit `T.η`. -/
  η_lax {X Y : Type u} (R : SetRel X Y) :
    R.comp (_root_.Function.graph (T.η.app Y)) ≤ (_root_.Function.graph (T.η.app X)).comp (app R)
  /-- Compatibility with the monad multiplication `T.μ`. -/
  μ_lax {X Y : Type u} (R : SetRel X Y) :
    (app (app R)).comp (_root_.Function.graph (T.μ.app Y)) ≤
      (_root_.Function.graph (T.μ.app X)).comp (app R)
  /-- Compatibility with the left tensorial strength `σ`. -/
  str_lax {A B X Y : Type u} (R : SetRel A B) (S : SetRel X Y) :
    (PaperLib.SetRel.prod R (app S)).comp (_root_.Function.graph (σ.app B Y)) ≤
      (_root_.Function.graph (σ.app A X)).comp (app (PaperLib.SetRel.prod R S))

private def powersetStrFun {A B : Type u} (p : A ⊗ powersetMonad.{u}.obj B) :
    powersetMonad.{u}.obj (A ⊗ B) :=
  pOfSet {q : A × B | q.1 = (p : A × powersetFunctor.obj B).1 ∧
    q.2 ∈ pSet (p : A × powersetFunctor.obj B).2}

/-- Canonical left tensorial strength on `PaperLib.CategoryTheory.powersetMonad.{u}` sending
`(a, U)` to `{(a, x) | x ∈ U}`. -/
def powersetLeftStrength : powersetMonad.{u}.LeftStrength where
  app _ _ := ↾powersetStrFun
  naturality {A A' B B'} f g :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, s⟩ ↦ Set.ext fun ⟨a', y'⟩ ↦ by
      change (a' = f a ∧ ∃ y ∈ pSet s, g y = y') ↔
        ∃ r : A × B, (r.1 = a ∧ r.2 ∈ pSet s) ∧ (f r.1, g r.2) = (a', y')
      constructor
      · rintro ⟨rfl, y₀, hy₀, rfl⟩
        exact ⟨(a, y₀), ⟨rfl, hy₀⟩, rfl⟩
      · rintro ⟨⟨a₀, y₀⟩, ⟨rfl, hy₀⟩, hprod⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
        exact ⟨rfl, y₀, hy₀, rfl⟩
  leftUnitor B :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨u, s⟩ ↦ Set.ext fun (y : B) ↦ by
      change (∃ q : PUnit.{u + 1} × B, (q.1 = u ∧ q.2 ∈ pSet s) ∧ q.2 = y) ↔ y ∈ pSet s
      exact ⟨fun ⟨_, ⟨_, hy⟩, hqy⟩ ↦ hqy ▸ hy, fun hy ↦ ⟨(u, y), ⟨rfl, hy⟩, rfl⟩⟩
  associator A B D :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, b, s⟩ ↦
      Set.ext fun ⟨⟨a', b'⟩, d⟩ ↦ by
        change (∃ r : A × (B × D), (r.1 = a ∧ r.2.1 = b ∧ r.2.2 ∈ pSet s) ∧
          ((r.1, r.2.1), r.2.2) = ((a', b'), d)) ↔ ((a', b') = (a, b) ∧ d ∈ pSet s)
        constructor
        · rintro ⟨⟨a₀, b₀, d₀⟩, ⟨rfl, rfl, hd⟩, hprod⟩
          obtain ⟨h1, rfl⟩ := Prod.mk.inj hprod
          exact ⟨h1.symm, hd⟩
        · rintro ⟨hab, hd⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          exact ⟨(a', (b', d)), ⟨rfl, rfl, hd⟩, rfl⟩
  unit A B :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, b⟩ ↦ Set.ext fun ⟨a', b'⟩ ↦ by
      change (a' = a ∧ b' = b) ↔ (a', b') = (a, b)
      exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2,
        fun h ↦ ⟨congrArg _root_.Prod.fst h, congrArg _root_.Prod.snd h⟩⟩
  mul A B :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, 𝒮⟩ ↦ Set.ext fun ⟨a', b⟩ ↦ by
      change (a' = a ∧ ∃ s ∈ (show Set (Set B) from 𝒮), b ∈ s) ↔
        ∃ u ∈ ((fun r : A × powersetFunctor.obj B ↦
          ({t : A × B | t.1 = r.1 ∧ t.2 ∈ pSet r.2} : Set (A × B))) ''
          ({r : A × powersetFunctor.obj B | r.1 = a ∧ r.2 ∈ pSet 𝒮} :
            Set (A × powersetFunctor.obj B))), (a', b) ∈ u
      constructor
      · rintro ⟨rfl, s, hs𝒮, hbs⟩
        exact ⟨{t : A × B | t.1 = a' ∧ t.2 ∈ s}, ⟨(a', pOfSet s), ⟨rfl, hs𝒮⟩, rfl⟩, rfl, hbs⟩
      · rintro ⟨_, ⟨⟨a₀, s⟩, ⟨rfl, hs𝒮⟩, rfl⟩, rfl, hbs⟩
        exact ⟨rfl, pSet s, hs𝒮, hbs⟩

/-- The Barr powerset lax extension `PaperLib.CategoryTheory.powersetBarrLaxExtension.{u}` upgrades
to a monad lax extension of
`(PaperLib.CategoryTheory.powersetMonad.{u},
  PaperLib.CategoryTheory.Monad.powersetLeftStrength.{u})`. -/
def powersetMonadLaxExtension : LaxExtension powersetLeftStrength.{u} where
  app := powersetBarrLaxExtension.{u}.app
  mono := powersetBarrLaxExtension.{u}.mono
  comp_le := powersetBarrLaxExtension.{u}.comp_le
  graph_le f := powersetBarrLaxExtension.{u}.graph_le f
  cograph_le f := powersetBarrLaxExtension.{u}.cograph_le f
  η_lax R := by
    rintro ⟨x, B⟩ ⟨y, hxy, hB⟩
    change pOfSet {y} = B at hB
    subst hB
    refine ⟨powersetMonad.η.app _ x, rfl, ?_⟩
    change (∀ a ∈ ({x} : Set _), ∃ b ∈ ({y} : Set _), (a, b) ∈ R) ∧
      (∀ b ∈ ({y} : Set _), ∃ a ∈ ({x} : Set _), (a, b) ∈ R)
    exact ⟨fun _ hx ↦ ⟨y, rfl, Set.mem_singleton_iff.mp hx ▸ hxy⟩,
      fun _ hy ↦ ⟨x, rfl, Set.mem_singleton_iff.mp hy ▸ hxy⟩⟩
  μ_lax R := by
    rintro ⟨𝒜, B⟩ ⟨ℬ, h𝒜ℬ, hB⟩
    have hB' : ⋃₀ (show Set (Set _) from ℬ) = pSet B := hB
    refine ⟨powersetMonad.μ.app _ 𝒜, rfl, ?_⟩
    change (∀ x ∈ ⋃₀ (show Set (Set _) from 𝒜), ∃ y ∈ pSet B, (x, y) ∈ R) ∧
      (∀ y ∈ pSet B, ∃ x ∈ ⋃₀ (show Set (Set _) from 𝒜), (x, y) ∈ R)
    rw [← hB']
    refine ⟨?_, ?_⟩
    · rintro x ⟨A, hA𝒜, hxA⟩
      obtain ⟨B₀, hB₀ℬ, hAB₀⟩ := h𝒜ℬ.1 (pOfSet A) hA𝒜
      obtain ⟨y, hyB₀, hxy⟩ := hAB₀.1 x hxA
      exact ⟨y, ⟨pSet B₀, hB₀ℬ, hyB₀⟩, hxy⟩
    · rintro y ⟨B₀, hB₀ℬ, hyB₀⟩
      obtain ⟨A, hA𝒜, hAB₀⟩ := h𝒜ℬ.2 (pOfSet B₀) hB₀ℬ
      obtain ⟨x, hxA, hxy⟩ := hAB₀.2 y hyB₀
      exact ⟨x, ⟨pSet A, hA𝒜, hxA⟩, hxy⟩
  str_lax R S := by
    rintro ⟨⟨a, U⟩, W⟩ ⟨⟨b, V⟩, ⟨hab, hUV⟩, hW⟩
    have hW' : ({t : _ × _ | t.1 = b ∧ t.2 ∈ pSet V} : Set _) = pSet W := hW
    refine ⟨powersetLeftStrength.{u}.app _ _ (a, U), rfl, ?_⟩
    change (∀ t : _ × _, (t.1 = a ∧ t.2 ∈ pSet U) →
        ∃ s ∈ pSet W, (t, s) ∈ PaperLib.SetRel.prod R S) ∧
      (∀ s ∈ pSet W, ∃ t : _ × _,
        (t.1 = a ∧ t.2 ∈ pSet U) ∧ (t, s) ∈ PaperLib.SetRel.prod R S)
    rw [← hW']
    refine ⟨?_, ?_⟩
    · rintro ⟨a', x⟩ ⟨rfl, hxU⟩
      obtain ⟨y, hyV, hxy⟩ := hUV.1 x hxU
      exact ⟨(b, y), ⟨rfl, hyV⟩, hab, hxy⟩
    · rintro ⟨b', y⟩ ⟨rfl, hyV⟩
      obtain ⟨x, hxU, hxy⟩ := hUV.2 y hyV
      exact ⟨(a, x), ⟨rfl, hxU⟩, hab, hxy⟩

end LaxExtension

end Monad

namespace Endofunctor.Coalgebra

section FullAbstraction

universe u

variable {F : Type u ⥤ Type u}

/-- A relation `R : SetRel α.V β.V` between `F`-coalgebras on `Type u` is a *behavioral
equivalence relation* if there exist a coalgebra `Z` and coalgebra morphisms `f : α ⟶ Z`,
`g : β ⟶ Z` forming a weak pullback square over
`(↾PaperLib.SetRel.proj₁ R, ↾PaperLib.SetRel.proj₂ R)`. -/
def IsBehavEquivRel (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F)
    (R : SetRel α.V β.V) : Prop :=
  ∃ (Z : _root_.CategoryTheory.Endofunctor.Coalgebra F) (f : α ⟶ Z) (g : β ⟶ Z),
    _root_.CategoryTheory.IsWeakPullback (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R)
      f.f g.f

/-- Explicit characterization of
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsBehavEquivRel`. -/
@[grind =]
lemma isBehavEquivRel_iff {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F}
    {R : SetRel α.V β.V} :
    IsBehavEquivRel α β R ↔
      ∃ (Z : _root_.CategoryTheory.Endofunctor.Coalgebra F) (f : α ⟶ Z) (g : β ⟶ Z),
        _root_.CategoryTheory.IsWeakPullback (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R)
          f.f g.f :=
  Iff.rfl

/-- Behavioral equivalence `PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv α β` between
states of `F`-coalgebras `α` and `β` on `Type u`: `(x, y)` is behaviorally equivalent if some
coalgebra cospan `α ⟶ Z ⟵ β` identifies `x` and `y`. -/
def behavEquiv (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) : SetRel α.V β.V :=
  {p : α.V × β.V |
    ∃ (Z : _root_.CategoryTheory.Endofunctor.Coalgebra F) (f : α ⟶ Z) (g : β ⟶ Z),
      f.f p.1 = g.f p.2}

/-- Elementwise characterization of `PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv`. -/
@[simp, grind =]
lemma mem_behavEquiv {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F} {x : α.V} {y : β.V} :
    (x, y) ∈ behavEquiv α β ↔
      ∃ (Z : _root_.CategoryTheory.Endofunctor.Coalgebra F) (f : α ⟶ Z) (g : β ⟶ Z),
        f.f x = g.f y :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv` commutes with relational converse
`SetRel.inv`. -/
@[simp]
theorem behavEquiv_inv (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    (behavEquiv α β).inv = behavEquiv β α := by
  ext ⟨y, x⟩
  simp only [_root_.SetRel.mem_inv, mem_behavEquiv]
  exact ⟨fun ⟨Z, f, g, h⟩ ↦ ⟨Z, g, f, h.symm⟩, fun ⟨Z, g, f, h⟩ ↦ ⟨Z, f, g, h.symm⟩⟩

/-- Reflexivity of `PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv` on a single
coalgebra `α`. -/
theorem id_le_behavEquiv (α : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    _root_.SetRel.id ≤ behavEquiv α α := by
  rintro ⟨x, x'⟩ (rfl : x = x')
  exact ⟨α, 𝟙 α, 𝟙 α, rfl⟩

/-- Transitivity (relational composition closure) of
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.behavEquiv` via pushout of coalgebras in `Type u`.
-/
theorem behavEquiv_comp_le (α β γ : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    (behavEquiv α β).comp (behavEquiv β γ) ≤ behavEquiv α γ := by
  rintro ⟨x, z⟩ ⟨y, ⟨Z₁, f₁, g₁, h₁⟩, ⟨Z₂, f₂, g₂, h₂⟩⟩
  let P := Limits.pushout g₁.f f₂.f
  let inl : Z₁.V ⟶ P := Limits.pushout.inl g₁.f f₂.f
  let inr : Z₂.V ⟶ P := Limits.pushout.inr g₁.f f₂.f
  have hcond : g₁.f ≫ inl = f₂.f ≫ inr := Limits.pushout.condition
  have hdesc : g₁.f ≫ (Z₁.str ≫ F.map inl) = f₂.f ≫ (Z₂.str ≫ F.map inr) := by
    rw [← g₁.h_assoc, ← F.map_comp, hcond, F.map_comp, f₂.h_assoc]
  let Z : _root_.CategoryTheory.Endofunctor.Coalgebra F :=
    { V := P
      str := Limits.pushout.desc (Z₁.str ≫ F.map inl) (Z₂.str ≫ F.map inr) hdesc }
  let i₁ : Z₁ ⟶ Z :=
    { f := inl
      h := (Limits.pushout.inl_desc (Z₁.str ≫ F.map inl) (Z₂.str ≫ F.map inr) hdesc).symm }
  let i₂ : Z₂ ⟶ Z :=
    { f := inr
      h := (Limits.pushout.inr_desc (Z₁.str ≫ F.map inl) (Z₂.str ≫ F.map inr) hdesc).symm }
  refine ⟨Z, f₁ ≫ i₁, g₂ ≫ i₂, ?_⟩
  change inl (f₁.f x) = inr (g₂.f z)
  rw [h₁, ← h₂]
  exact ConcreteCategory.congr_hom hcond y

/-- Behavioral equivalence `(x, y) ∈ behavEquiv α β` holds if and only if `(x, y)` lies in some
behavioral equivalence relation `R`. -/
theorem behavEquiv_iff_exists_isBehavEquivRel
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) (x : α.V) (y : β.V) :
    (x, y) ∈ behavEquiv α β ↔ ∃ R : SetRel α.V β.V, IsBehavEquivRel α β R ∧ (x, y) ∈ R := by
  constructor
  · rintro ⟨Z, f, g, hfg⟩
    let R : SetRel α.V β.V := (_root_.Function.graph f.f).comp (PaperLib.Function.cograph g.f)
    refine ⟨R, ⟨Z, f, g, ?_⟩, f.f x, rfl, hfg.symm⟩
    rw [show f.f = ↾(f.f : α.V → Z.V) from rfl, show g.f = ↾(g.f : β.V → Z.V) from rfl,
      _root_.CategoryTheory.isWeakPullback_types_iff_cograph_comp_graph,
      PaperLib.SetRel.cograph_proj₁_comp_graph_proj₂]
  · rintro ⟨R, ⟨Z, f, g, hwp⟩, hxy⟩
    have hcomm :=
      (_root_.CategoryTheory.isWeakPullback_types_iff (PaperLib.SetRel.proj₁ R)
        (PaperLib.SetRel.proj₂ R) f.f g.f).mp hwp
    exact ⟨Z, f, g, congrFun hcomm.1 ⟨(x, y), hxy⟩⟩

/-- If `T : _root_.CategoryTheory.Endofunctor.Coalgebra F` is a terminal `F`-coalgebra, two states
are behaviorally equivalent if and only if they have the same image under the unique morphisms into
`T`. -/
theorem behavEquiv_iff_terminal {T : _root_.CategoryTheory.Endofunctor.Coalgebra F}
    (hT : Limits.IsTerminal T) (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F)
    (x : α.V) (y : β.V) :
    (x, y) ∈ behavEquiv α β ↔ (hT.from α).f x = (hT.from β).f y := by
  constructor
  · rintro ⟨Z, f, g, hfg⟩
    have hf : f ≫ hT.from Z = hT.from α := hT.hom_ext _ _
    have hg : g ≫ hT.from Z = hT.from β := hT.hom_ext _ _
    rw [← hf, ← hg, _root_.CategoryTheory.Endofunctor.Coalgebra.comp_f,
      _root_.CategoryTheory.Endofunctor.Coalgebra.comp_f, types_comp_apply, types_comp_apply, hfg]
  · intro h
    exact ⟨T, hT.from α, hT.from β, h⟩

/-- Aczel--Mendler bisimilarity `PaperLib.CategoryTheory.Endofunctor.Coalgebra.amBisim α β`, the
union of all Aczel--Mendler span bisimulations between `α` and `β`. -/
def amBisim (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) : SetRel α.V β.V :=
  {p : α.V × β.V | ∃ R : SetRel α.V β.V, IsSpanBisimulation α β R ∧ p ∈ R}

/-- Elementwise membership characterization of
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.amBisim`. -/
@[simp, grind =]
lemma mem_amBisim {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F} {x : α.V} {y : β.V} :
    (x, y) ∈ amBisim α β ↔ ∃ R : SetRel α.V β.V, IsSpanBisimulation α β R ∧ (x, y) ∈ R :=
  Iff.rfl

/-- Every Aczel--Mendler span bisimulation is contained in
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.amBisim α β`. -/
theorem le_amBisim {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F} {R : SetRel α.V β.V}
    (hR : IsSpanBisimulation α β R) :
    R ≤ amBisim α β :=
  fun _ hp ↦ ⟨R, hR, hp⟩

/-- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.amBisim α β` is itself an Aczel--Mendler span
bisimulation. -/
theorem isSpanBisimulation_amBisim (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    IsSpanBisimulation α β (amBisim α β) := by
  rw [isSpanBisimulation_iff_isBarrBisimulation]
  rintro x y ⟨R, hR, hxy⟩
  have hR' := (isSpanBisimulation_iff_isBarrBisimulation α β R).mp hR
  exact Functor.barrLifting_mono F (le_amBisim hR) (hR' hxy)

/-- A relation `R : SetRel α.V β.V` is an `L`-lax bisimulation if
`R ≤ (_root_.Function.graph α.str).comp ((L.app R).comp (PaperLib.Function.cograph β.str))`. -/
def IsLaxBisimulation (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) (R : SetRel α.V β.V) : Prop :=
  R ≤ (_root_.Function.graph α.str).comp ((L.app R).comp (PaperLib.Function.cograph β.str))

/-- Elementwise characterization of
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsLaxBisimulation`: `(x, y) ∈ R` implies
`(α.str x, β.str y) ∈ L.app R`. -/
@[grind =]
theorem isLaxBisimulation_iff (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) (R : SetRel α.V β.V) :
    IsLaxBisimulation L α β R ↔
      ∀ ⦃x : α.V⦄ ⦃y : β.V⦄, (x, y) ∈ R → (α.str x, β.str y) ∈ L.app R := by
  constructor
  · intro h x y hxy
    obtain ⟨_, h1, _, h2, h3⟩ := h hxy
    change α.str x = _ at h1
    change β.str y = _ at h3
    rwa [h1, h3]
  · intro h ⟨x, y⟩ hxy
    exact ⟨α.str x, rfl, β.str y, h hxy, rfl⟩

/-- Monotone endomap on `SetRel α.V β.V` whose greatest fixed point defines
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β`. -/
def laxBisimOp (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    SetRel α.V β.V →o SetRel α.V β.V where
  toFun R := (_root_.Function.graph α.str).comp ((L.app R).comp (PaperLib.Function.cograph β.str))
  monotone' _ _ h :=
    _root_.SetRel.comp_subset_comp_right (_root_.SetRel.comp_subset_comp_left (L.mono h))

/-- Greatest `L`-lax bisimulation `PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β`,
defined via `OrderHom.gfp`. -/
def laxBisim (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) : SetRel α.V β.V :=
  (laxBisimOp L α β).gfp

/-- Coinduction principle for `PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim`: every
`L`-lax bisimulation is contained in `laxBisim L α β`. -/
theorem le_laxBisim {L : Functor.LaxExtension F}
    {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F} {R : SetRel α.V β.V}
    (hR : IsLaxBisimulation L α β R) : R ≤ laxBisim L α β :=
  OrderHom.le_gfp _ hR

/-- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β` is itself an `L`-lax
bisimulation. -/
theorem isLaxBisimulation_laxBisim (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    IsLaxBisimulation L α β (laxBisim L α β) :=
  (OrderHom.map_gfp (laxBisimOp L α β)).ge

/-- Supremum characterization of `PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β`
as the union of all `L`-lax bisimulations. -/
theorem laxBisim_eq_sSup (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    laxBisim L α β = sSup {R : SetRel α.V β.V | IsLaxBisimulation L α β R} :=
  le_antisymm (OrderHom.gfp_le _ fun _ hR ↦ le_sSup hR)
    (sSup_le fun _ hR ↦ le_laxBisim hR)

/-- Elementwise membership characterization of
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β`. -/
@[grind =]
theorem mem_laxBisim_iff (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) (x : α.V) (y : β.V) :
    (x, y) ∈ laxBisim L α β ↔ ∃ R : SetRel α.V β.V, IsLaxBisimulation L α β R ∧ (x, y) ∈ R :=
  ⟨fun hx ↦ ⟨laxBisim L α β, isLaxBisimulation_laxBisim L α β, hx⟩,
    fun ⟨_, hR, hx⟩ ↦ le_laxBisim hR hx⟩

/-- Soundness of Aczel--Mendler bisimulations for arbitrary lax extensions:
every Aczel--Mendler span bisimulation is an `L`-lax bisimulation. -/
theorem isLaxBisimulation_of_isSpanBisimulation (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F)
    {R : SetRel α.V β.V} (hR : IsSpanBisimulation α β R) :
    IsLaxBisimulation L α β R := by
  rw [isSpanBisimulation_iff_isBarrBisimulation] at hR
  rw [isLaxBisimulation_iff]
  exact fun _ _ hxy ↦ L.barrLifting_le_app R (hR hxy)

/-- Aczel--Mendler bisimilarity is contained in
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β` for every lax extension `L`. -/
theorem amBisim_le_laxBisim (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    amBisim α β ≤ laxBisim L α β :=
  le_laxBisim (isLaxBisimulation_of_isSpanBisimulation L α β (isSpanBisimulation_amBisim α β))

/-- **Rutten's Theorem (Soundness)**: Aczel--Mendler bisimilarity implies behavioral equivalence
for every endofunctor `F : Type u ⥤ Type u`. -/
theorem amBisim_le_behavEquiv (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    amBisim α β ≤ behavEquiv α β := by
  rintro ⟨x, y⟩ ⟨R, ⟨γ, hγ₁, hγ₂⟩, hxy⟩
  have hcond : R ≤ (_root_.Function.graph (F.map (↾R.collageInl) ∘ α.str)).comp
      (PaperLib.Function.cograph (F.map (↾R.collageInr) ∘ β.str)) := by
    rintro ⟨a, b⟩ hab
    let p : R := ⟨(a, b), hab⟩
    have h1 : F.map (↾R.collageInl) (α.str a) =
        F.map (↾(R.collageInl ∘ PaperLib.SetRel.proj₁ R)) (γ p) := by
      change ((↾PaperLib.SetRel.proj₁ R ≫ α.str) ≫ F.map (↾R.collageInl)) p =
        (γ ≫ F.map (↾(R.collageInl ∘ PaperLib.SetRel.proj₁ R))) p
      rw [show (↾(R.collageInl ∘ PaperLib.SetRel.proj₁ R)) =
          (↾PaperLib.SetRel.proj₁ R) ≫ (↾R.collageInl) from rfl,
        _root_.CategoryTheory.Functor.map_comp, ← Category.assoc γ, hγ₁]
    have h2 : F.map (↾R.collageInr) (β.str b) =
        F.map (↾(R.collageInr ∘ PaperLib.SetRel.proj₂ R)) (γ p) := by
      change ((↾PaperLib.SetRel.proj₂ R ≫ β.str) ≫ F.map (↾R.collageInr)) p =
        (γ ≫ F.map (↾(R.collageInr ∘ PaperLib.SetRel.proj₂ R))) p
      rw [show (↾(R.collageInr ∘ PaperLib.SetRel.proj₂ R)) =
          (↾PaperLib.SetRel.proj₂ R) ≫ (↾R.collageInr) from rfl,
        _root_.CategoryTheory.Functor.map_comp, ← Category.assoc γ, hγ₂]
    have hcol : R.collageInl ∘ PaperLib.SetRel.proj₁ R =
        R.collageInr ∘ PaperLib.SetRel.proj₂ R :=
      funext fun q ↦ R.collage_cond q.2
    refine ⟨F.map (↾R.collageInl) (α.str a), rfl, ?_⟩
    change F.map (↾R.collageInr) (β.str b) = F.map (↾R.collageInl) (α.str a)
    rw [h1, h2, hcol]
  let Z : _root_.CategoryTheory.Endofunctor.Coalgebra F :=
    { V := R.collage
      str := ↾R.collageLift (F.map (↾R.collageInl) ∘ α.str)
        (F.map (↾R.collageInr) ∘ β.str) hcond }
  let f : α ⟶ Z :=
    { f := ↾R.collageInl
      h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun a ↦
        (R.collageLift_inl _ _ hcond a).symm }
  let g : β ⟶ Z :=
    { f := ↾R.collageInr
      h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun b ↦
        (R.collageLift_inr _ _ hcond b).symm }
  exact ⟨Z, f, g, R.collage_cond hxy⟩

/-- **Rutten's Theorem (Full Abstraction)**: when `F : Type u ⥤ Type u` preserves weak pullbacks,
Aczel--Mendler bisimilarity coincides with behavioral equivalence. -/
theorem rutten_amBisim_eq_behavEquiv [Functor.PreservesWeakPullbacks F]
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    amBisim α β = behavEquiv α β := by
  refine le_antisymm (amBisim_le_behavEquiv α β) ?_
  rintro ⟨x, y⟩ ⟨Z, f, g, hfg⟩
  let R : SetRel α.V β.V := (_root_.Function.graph f.f).comp (PaperLib.Function.cograph g.f)
  refine ⟨R, ?_, f.f x, rfl, hfg.symm⟩
  rw [isSpanBisimulation_iff_isBarrBisimulation]
  rintro a b ⟨z, hfa, hgb⟩
  change f.f a = z at hfa
  change g.f b = z at hgb
  have hcomm : F.map f.f (α.str a) = F.map g.f (β.str b) := by
    have h1 := types_congr_hom f.h a
    have h2 := types_congr_hom g.h b
    change F.map f.f (α.str a) = Z.str (f.f a) at h1
    change F.map g.f (β.str b) = Z.str (g.f b) at h2
    rw [h1, h2, hfa, hgb]
  obtain ⟨w, hw₁, hw₂⟩ :=
    (Functor.preservesWeakPullbacks_types_iff F).mp ‹_› f.f g.f (α.str a) (β.str b) hcomm
  let toR : Limits.Types.PullbackObj f.f g.f → R := fun p ↦ ⟨p.1, f.f p.1.1, rfl, p.2.symm⟩
  rw [Functor.mem_barrLifting]
  refine ⟨F.map (↾toR) w, ?_, ?_⟩
  · change (F.map (↾toR) ≫ F.map (↾PaperLib.SetRel.proj₁ R)) w = α.str a
    rw [← F.map_comp,
      show (↾toR ≫ (↾PaperLib.SetRel.proj₁ R)) = (Limits.Types.pullbackCone f.f g.f).fst from rfl,
      hw₁]
  · change (F.map (↾toR) ≫ F.map (↾PaperLib.SetRel.proj₂ R)) w = β.str b
    rw [← F.map_comp,
      show (↾toR ≫ (↾PaperLib.SetRel.proj₂ R)) = (Limits.Types.pullbackCone f.f g.f).snd from rfl,
      hw₂]

/-- **Marti--Venema Completeness**: behavioral equivalence is contained in
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β` for every relational lax extension
`L` of `F : Type u ⥤ Type u`. -/
theorem behavEquiv_le_laxBisim (L : Functor.LaxExtension F)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    behavEquiv α β ≤ laxBisim L α β := by
  rintro ⟨x, y⟩ ⟨Z, f, g, hfg⟩
  let R : SetRel α.V β.V := (_root_.Function.graph f.f).comp (PaperLib.Function.cograph g.f)
  refine le_laxBisim (R := R) ?_ (show (x, y) ∈ R from ⟨f.f x, rfl, hfg.symm⟩)
  rw [isLaxBisimulation_iff]
  rintro a b ⟨z, hfa, hgb⟩
  change f.f a = z at hfa
  change g.f b = z at hgb
  have hcomm : F.map f.f (α.str a) = F.map g.f (β.str b) := by
    have h1 := types_congr_hom f.h a
    have h2 := types_congr_hom g.h b
    change F.map f.f (α.str a) = Z.str (f.f a) at h1
    change F.map g.f (β.str b) = Z.str (g.f b) at h2
    rw [h1, h2, hfa, hgb]
  have hmem : (α.str a, β.str b) ∈
      (_root_.Function.graph (F.map f.f)).comp (PaperLib.Function.cograph (F.map g.f)) :=
    ⟨F.map f.f (α.str a), rfl, hcomm.symm⟩
  exact L.comp_le _ _ (_root_.SetRel.comp_subset_comp (L.graph_le f.f) (L.cograph_le g.f) hmem)

/-- Relational converse preserves `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsLaxBisimulation`
when `L.IsSymmetric`. -/
theorem IsLaxBisimulation.inv {L : Functor.LaxExtension F} (hsym : L.IsSymmetric)
    {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F} {R : SetRel α.V β.V}
    (hR : IsLaxBisimulation L α β R) :
    IsLaxBisimulation L β α R.inv := by
  rw [isLaxBisimulation_iff] at hR ⊢
  intro y x hyx
  rw [hsym, _root_.SetRel.mem_inv]
  exact hR hyx

/-- Relational composition preserves
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsLaxBisimulation` for every lax extension `L`. -/
theorem IsLaxBisimulation.comp {L : Functor.LaxExtension F}
    {α β γ : _root_.CategoryTheory.Endofunctor.Coalgebra F}
    {R : SetRel α.V β.V} {S : SetRel β.V γ.V}
    (hR : IsLaxBisimulation L α β R) (hS : IsLaxBisimulation L β γ S) :
    IsLaxBisimulation L α γ (R.comp S) := by
  rw [isLaxBisimulation_iff] at hR hS ⊢
  rintro x z ⟨y, hxy, hyz⟩
  exact L.comp_le R S ⟨β.str y, hR hxy, hS hyz⟩

/-- When `L` is symmetric, `(laxBisim L α β).inv = laxBisim L β α`. -/
theorem laxBisim_inv_of_isSymmetric {L : Functor.LaxExtension F} (hsym : L.IsSymmetric)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    (laxBisim L α β).inv = laxBisim L β α := by
  refine le_antisymm ?_ ?_
  · exact le_laxBisim ((isLaxBisimulation_laxBisim L α β).inv hsym)
  · intro ⟨y, x⟩ hyx
    exact le_laxBisim ((isLaxBisimulation_laxBisim L β α).inv hsym) hyx

/-- When `L` is symmetric, `PaperLib.CategoryTheory.Endofunctor.Coalgebra.laxBisim L α β` is a
difunctional relation. -/
theorem isDifunctional_laxBisim_of_isSymmetric {L : Functor.LaxExtension F} (hsym : L.IsSymmetric)
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    (laxBisim L α β).IsDifunctional := by
  rw [_root_.SetRel.isDifunctional_def, laxBisim_inv_of_isSymmetric hsym]
  exact le_laxBisim ((isLaxBisimulation_laxBisim L α β).comp
    ((isLaxBisimulation_laxBisim L β α).comp (isLaxBisimulation_laxBisim L α β)))

/-- **Marti--Venema / Goncharov et al. Full Abstraction Theorem**: for
every normal relational lax extension `L` of an endofunctor `F : Type u ⥤ Type u`, greatest `L`-lax
bisimilarity coincides with behavioral equivalence (without requiring symmetry of `L`). -/
theorem martiVenema_laxBisim_eq_behavEquiv {L : Functor.LaxExtension F}
    (hnorm : L.IsNormal) (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) :
    laxBisim L α β = behavEquiv α β := by
  refine le_antisymm ?_ (behavEquiv_le_laxBisim L α β)
  let B := laxBisim L α β
  have hB : IsLaxBisimulation L α β B := isLaxBisimulation_laxBisim L α β
  have hBle : B ≤ (_root_.Function.graph B.collageInl).comp
      ((_root_.SetRel.id : SetRel B.collage B.collage).comp
        (PaperLib.Function.cograph B.collageInr)) := by
    rw [_root_.SetRel.id_comp]
    exact B.le_graph_collageInl_comp_cograph_collageInr
  have hcond : B ≤ (_root_.Function.graph (F.map (↾B.collageInl) ∘ α.str)).comp
      (PaperLib.Function.cograph (F.map (↾B.collageInr) ∘ β.str)) := by
    rintro ⟨x, y⟩ hxy
    have hstep : (α.str x, β.str y) ∈ L.app B := (isLaxBisimulation_iff L α β B).mp hB hxy
    have hstep' := L.mono hBle hstep
    rw [L.app_graph_comp_comp_cograph, hnorm B.collage] at hstep'
    obtain ⟨u, h1, v, rfl, h2⟩ := hstep'
    exact ⟨u, h1, h2⟩
  let Z : _root_.CategoryTheory.Endofunctor.Coalgebra F :=
    { V := B.collage
      str := ↾B.collageLift (F.map (↾B.collageInl) ∘ α.str)
        (F.map (↾B.collageInr) ∘ β.str) hcond }
  let f : α ⟶ Z :=
    { f := ↾B.collageInl
      h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun a ↦
        (B.collageLift_inl _ _ hcond a).symm }
  let g : β ⟶ Z :=
    { f := ↾B.collageInr
      h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun b ↦
        (B.collageLift_inr _ _ hcond b).symm }
  rintro ⟨x, y⟩ hxy
  exact ⟨Z, f, g, B.collage_cond hxy⟩

/-- **Sharpness of normality**: there exist an endofunctor `F : Type u ⥤ Type u`, a non-normal
relational lax extension `L : PaperLib.CategoryTheory.Functor.LaxExtension F`, and an `F`-coalgebra
`α` on `ULift.{u} Bool` such that `laxBisim L α α ≠ behavEquiv α α`. -/
theorem exists_not_normal_laxBisim_ne_behavEquiv :
    ∃ (F : Type u ⥤ Type u) (L : Functor.LaxExtension F)
      (α : _root_.CategoryTheory.Endofunctor.Coalgebra F),
      α.V = ULift.{u} Bool ∧ ¬ L.IsNormal ∧ laxBisim L α α ≠ behavEquiv α α := by
  let x₀ : ULift.{u} Bool := ULift.up false
  let x₁ : ULift.{u} Bool := ULift.up true
  let α : _root_.CategoryTheory.Endofunctor.Coalgebra powersetFunctor.{u} :=
    { V := ULift.{u} Bool
      str := ↾fun x : ULift.{u} Bool ↦
        pOfSet (if x.down then ({x₁} : Set (ULift.{u} Bool)) else ∅) }
  let R₀ : SetRel α.V α.V := {(x₀, x₁)}
  have hbisim : IsLaxBisimulation powersetUpperLaxExtension.{u} α α R₀ := by
    rw [isLaxBisimulation_iff]
    rintro a b hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hab)
    exact fun _ hx ↦ False.elim hx
  refine ⟨powersetFunctor.{u}, powersetUpperLaxExtension.{u}, α, rfl,
    not_isNormal_powersetUpperLaxExtension, fun heq ↦ ?_⟩
  have h01 : (x₀, x₁) ∈ laxBisim powersetUpperLaxExtension.{u} α α :=
    le_laxBisim hbisim (Set.mem_singleton _)
  rw [heq, mem_behavEquiv] at h01
  obtain ⟨Z, f, g, hfg⟩ := h01
  have hf0 : powersetFunctor.{u}.map f.f (α.str x₀) = Z.str (f.f x₀) :=
    types_congr_hom f.h x₀
  have hg1 : powersetFunctor.{u}.map g.f (α.str x₁) = Z.str (g.f x₁) :=
    types_congr_hom g.h x₁
  have hemp : (f.f '' (∅ : Set (ULift.{u} Bool))) = g.f '' {x₁} :=
    congrArg pSet ((hf0.trans (congrArg Z.str hfg)).trans hg1.symm)
  rw [Set.image_empty, Set.image_singleton] at hemp
  exact Set.notMem_empty (g.f x₁) (hemp ▸ Set.mem_singleton (g.f x₁))

end FullAbstraction

end Endofunctor.Coalgebra

end PaperLib.CategoryTheory
