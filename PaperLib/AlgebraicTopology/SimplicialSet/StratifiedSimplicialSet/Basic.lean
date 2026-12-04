module

public import PaperLib.AlgebraicTopology.SimplicialSet.StratifiedSimplicialSet.Defs

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Order.Shrink

/-!
# Limits, Colimits, and Monomorphisms of Stratified Simplicial Sets

This module establishes small completeness and cocompleteness of `StratSSet`, preservation of small
limits and colimits by `PaperLib.StratSSet.forget`, reflective and coreflective embeddings of
`SSet` into `StratSSet`, stability properties of monomorphisms in `StratSSet`, and cellular
generation of all monomorphisms by minimally stratified boundary inclusions and top-simplex marking
extensions:

- Small limits and colimits in `StratSSet` lifted from `SSet` via infimum pullback and supremum
  pushforward stratifications, preservation of all limits and colimits of any size by
  `PaperLib.StratSSet.forget` (via `flatAdj : flat ⊣ forget` and `sharpAdj : forget ⊣ sharp`), and
  the coreflective (`flat`) and reflective (`sharp`) full embeddings of `SSet` into `StratSSet`;
- Characterization of monomorphisms in `StratSSet` as underlying monomorphisms in `SSet`, stability
  of `MorphismProperty.monomorphisms StratSSet` under pushouts, colimits of shape `J`, coproducts,
  filtered colimits, retracts, and transfinite compositions, and cellular generation
  `saturatedClosure generatingMonos = MorphismProperty.monomorphisms StratSSet` from
  `boundaryFlatInclusion n` and `flatToTopMarkedInclusion (n + 1)`.

## Main declarations

- `PaperLib.StratSSet.limitStratification`, `PaperLib.StratSSet.liftCone`,
  `PaperLib.StratSSet.isLimitLiftCone`, `PaperLib.StratSSet.hasLimits`,
  `PaperLib.StratSSet.preservesLimitsOfSize_forget`: infimum pullback stratification on limit
  cones, small completeness of `StratSSet`, and limit preservation by `PaperLib.StratSSet.forget`.
- `PaperLib.StratSSet.colimitStratification`, `PaperLib.StratSSet.liftCocone`,
  `PaperLib.StratSSet.isColimitLiftCocone`, `PaperLib.StratSSet.hasColimits`,
  `PaperLib.StratSSet.preservesColimitsOfSize_forget`: supremum pushforward stratification on
  colimit cocones, small cocompleteness of `StratSSet`, and colimit preservation by
  `PaperLib.StratSSet.forget`.
- `PaperLib.StratSSet.coreflectiveFlat`, `PaperLib.StratSSet.reflectiveSharp`: coreflective and
  reflective full embeddings of `SSet` into `StratSSet`.
- `PaperLib.StratSSet.mono_iff_mono_map`, `PaperLib.StratSSet.mono_iff_injective`,
  `PaperLib.StratSSet.IsGeneratingMono`, `PaperLib.StratSSet.generatingMonos`,
  `PaperLib.StratSSet.saturatedClosure_generatingMonos_eq_monomorphisms`: monomorphisms of
  stratified simplicial sets, stability properties, and cellular generation by boundary and
  top-marking inclusions.

## References

* [D. R. B. Verity, *Weak complicial sets I. Basic homotopy theory*][verity_2008_weak] (2008),
  Adv. Math. 219(4), 1081--1149, doi:10.1016/j.aim.2008.06.003.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, doi:10.1007/978-3-0346-0189-4.
* [V. Ozornova and M. Rovelli, *Model structures for (∞,n)–categories on (pre)stratified
  simplicial sets and prestratified simplicial spaces*][ozornova_rovelli_2020] (2020),
  Algebr. Geom. Topol. 20(3), 1543--1600, doi:10.2140/agt.2020.20.1543, arXiv:1809.10621.
-/

public section

universe v w u

section LimitsAndColimits

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

/-- Stratification on the cone point `c.pt` of a cone `c` in `SSet` over `F ⋙ forget`: a simplex
`x : c.pt _⦋n⦌` is marked iff `1 ≤ n` and for every `j : J`, `(c.π.app j).app (op ⦋n⦌) x` is marked
in `F.obj j`. -/
@[expose]
def limitStratification {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cone (F ⋙ forget.{u})) : SSet.Stratification c.pt :=
  ⨅ j : J, (F.obj j).strat.comap (c.π.app j)

/-- Definitional unfolding of `limitStratification F c`. -/
lemma limitStratification_def {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cone (F ⋙ forget.{u})) :
    limitStratification F c = ⨅ j : J, (F.obj j).strat.comap (c.π.app j) := rfl

/-- An `n`-simplex of `c.pt` belongs to `limitStratification F c` iff `1 ≤ n` and every cone
projection sends it to a marked simplex. -/
@[grind =]
lemma mem_limitStratification_iff {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cone (F ⋙ forget.{u})) {n : ℕ} (x : c.pt _⦋n⦌) :
    (limitStratification F c).Mem x ↔
      1 ≤ n ∧ ∀ j : J, (F.obj j).IsMarked ((c.π.app j).app (op ⦋n⦌) x) := by
  rw [limitStratification_def, SSet.Stratification.mem_iInf_iff]
  rfl

/-- Lift of a cone `c` in `SSet` over `F ⋙ forget` to a cone in `StratSSet` over `F` equipped with
the infimum pullback stratification `limitStratification F c`. -/
@[expose, simps]
def liftCone {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cone (F ⋙ forget.{u})) : Cone F where
  pt := ⟨c.pt, limitStratification F c⟩
  π :=
    { app := fun j ↦ ⟨c.π.app j, iInf_le (fun i ↦ (F.obj i).strat.comap (c.π.app i)) j⟩
      naturality := fun _ _ u ↦ hom_ext (c.π.naturality u) }

/-- Marking criterion on the cone point of `liftCone F c`: a simplex `x` is marked iff `1 ≤ n` and
every projection `c.π.app j` sends `x` to a marked simplex of `F.obj j`. -/
@[grind =]
lemma isMarked_liftCone_pt_iff {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cone (F ⋙ forget.{u})) {n : ℕ} (x : c.pt _⦋n⦌) :
    (liftCone F c).pt.IsMarked x ↔
      1 ≤ n ∧ ∀ j : J, (F.obj j).IsMarked ((c.π.app j).app (op ⦋n⦌) x) :=
  mem_limitStratification_iff F c x

/-- When `c` is a limit cone for `F ⋙ forget` in `SSet`, `liftCone F c` is a limit cone for `F` in
`StratSSet`. -/
@[expose]
def isLimitLiftCone {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    {c : Cone (F ⋙ forget.{u})} (hc : IsLimit c) : IsLimit (liftCone F c) where
  lift s := Hom.mk (X := s.pt) (Y := (liftCone F c).pt) (hc.lift (forget.mapCone s))
    fun n x hx ↦ by
      change (limitStratification F c).Mem ((hc.lift (forget.mapCone s)).app (op ⦋n⦌) x)
      rw [mem_limitStratification_iff]
      refine ⟨s.pt.strat.pos_of_mem hx, fun j ↦ ?_⟩
      have hfac : hc.lift (forget.mapCone s) ≫ c.π.app j = (s.π.app j).map :=
        hc.fac (forget.mapCone s) j
      have happ : (c.π.app j).app (op ⦋n⦌) ((hc.lift (forget.mapCone s)).app (op ⦋n⦌) x) =
          (s.π.app j).map.app (op ⦋n⦌) x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋n⦌)) x
      rw [happ]
      exact (s.π.app j).map_marked hx
  fac s j := hom_ext (hc.fac (forget.mapCone s) j)
  uniq s m hm := hom_ext <| hc.uniq (forget.mapCone s) m.map fun j ↦ congr_arg Hom.map (hm j)

/-- The underlying simplicial map of the universal lift into `liftCone F c` is `hc.lift`. -/
@[simp, grind =]
lemma isLimitLiftCone_lift_map {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    {c : Cone (F ⋙ forget.{u})} (hc : IsLimit c) (s : Cone F) :
    ((isLimitLiftCone F hc).lift s).map = hc.lift (forget.mapCone s) := rfl

/-- `StratSSet` has a limit for a diagram `F` whenever `F ⋙ forget` has a limit in `SSet`. -/
instance hasLimit_of_hasLimit_forget {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    [HasLimit (F ⋙ forget.{u})] : HasLimit F :=
  HasLimit.mk
    { cone := liftCone F (limit.cone (F ⋙ forget.{u}))
      isLimit := isLimitLiftCone F (limit.isLimit (F ⋙ forget.{u})) }

/-- `StratSSet` has limits of shape `J` whenever `SSet` has limits of shape `J`. -/
instance hasLimitsOfShape_of_sset {J : Type w} [Category.{v} J]
    [HasLimitsOfShape J SSet.{u}] : HasLimitsOfShape J StratSSet.{u} where
  has_limit _ := inferInstance

/-- `StratSSet` has all small limits. -/
instance hasLimits : HasLimits StratSSet.{u} := ⟨fun _ _ ↦ inferInstance⟩

/-- `StratSSet` has all finite limits. -/
instance hasFiniteLimits : HasFiniteLimits StratSSet.{u} :=
  hasFiniteLimits_of_hasLimitsOfSize StratSSet.{u}

/-- Stratification on the cocone point `c.pt` of a cocone `c` in `SSet` under `F ⋙ forget`: the
supremum of the pushforward stratifications `(F.obj j).strat.map (c.ι.app j)`. -/
@[expose]
def colimitStratification {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cocone (F ⋙ forget.{u})) : SSet.Stratification c.pt :=
  ⨆ j : J, (F.obj j).strat.map (c.ι.app j)

/-- Definitional unfolding of `colimitStratification F c`. -/
lemma colimitStratification_def {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cocone (F ⋙ forget.{u})) :
    colimitStratification F c = ⨆ j : J, (F.obj j).strat.map (c.ι.app j) := rfl

/-- An `n`-simplex of `c.pt` belongs to `colimitStratification F c` iff it is degenerate or is the
image along some `c.ι.app j` of a marked simplex of `F.obj j`. -/
@[grind =]
lemma mem_colimitStratification_iff {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cocone (F ⋙ forget.{u})) {n : ℕ} (y : c.pt _⦋n⦌) :
    (colimitStratification F c).Mem y ↔
      y ∈ c.pt.degenerate n ∨
        ∃ (j : J) (x : (F.obj j).obj _⦋n⦌), (F.obj j).IsMarked x ∧
          (c.ι.app j).app (op ⦋n⦌) x = y := by
  rw [colimitStratification_def, SSet.Stratification.mem_iSup_iff]
  constructor
  · rintro (hdeg | ⟨j, hj⟩)
    · exact Or.inl hdeg
    · rcases (SSet.Stratification.mem_map_iff (X := (F.obj j).obj) (Y := c.pt)
        (c.ι.app j) (F.obj j).strat y).mp hj with ⟨_, hdeg | ⟨x, hx, rfl⟩⟩
      · exact Or.inl hdeg
      · exact Or.inr ⟨j, x, hx, rfl⟩
  · rintro (hdeg | ⟨j, x, hx, rfl⟩)
    · exact Or.inl hdeg
    · exact Or.inr ⟨j, (SSet.Stratification.mem_map_iff (X := (F.obj j).obj) (Y := c.pt)
        (c.ι.app j) (F.obj j).strat _).mpr ⟨(F.obj j).strat.pos_of_mem hx, Or.inr ⟨x, hx, rfl⟩⟩⟩

/-- Lift of a cocone `c` in `SSet` under `F ⋙ forget` to a cocone in `StratSSet` under `F` equipped
with `colimitStratification F c`. -/
@[expose, simps]
def liftCocone {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cocone (F ⋙ forget.{u})) : Cocone F where
  pt := ⟨c.pt, colimitStratification F c⟩
  ι :=
    { app := fun j ↦
        ⟨c.ι.app j, (SSet.Stratification.map_le_iff_le_comap _ _ _).mp
          (le_iSup (fun i ↦ (F.obj i).strat.map (c.ι.app i)) j)⟩
      naturality := fun _ _ u ↦ hom_ext (c.ι.naturality u) }

/-- Marking criterion on the cocone point of `liftCocone F c`: a simplex `y` is marked iff it is
degenerate or comes from a marked simplex of some `F.obj j` along `c.ι.app j`. -/
@[grind =]
lemma isMarked_liftCocone_pt_iff {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    (c : Cocone (F ⋙ forget.{u})) {n : ℕ} (y : c.pt _⦋n⦌) :
    (liftCocone F c).pt.IsMarked y ↔
      y ∈ c.pt.degenerate n ∨
        ∃ (j : J) (x : (F.obj j).obj _⦋n⦌), (F.obj j).IsMarked x ∧
          (c.ι.app j).app (op ⦋n⦌) x = y :=
  mem_colimitStratification_iff F c y

/-- When `c` is a colimit cocone for `F ⋙ forget` in `SSet`, `liftCocone F c` is a colimit cocone
for `F` in `StratSSet`. -/
@[expose]
def isColimitLiftCocone {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    {c : Cocone (F ⋙ forget.{u})} (hc : IsColimit c) : IsColimit (liftCocone F c) where
  desc s := Hom.mk (X := (liftCocone F c).pt) (Y := s.pt) (hc.desc (forget.mapCocone s))
    fun n (y : c.pt _⦋n⦌) hy ↦ by
      have hy' : (colimitStratification F c).Mem y := hy
      rw [mem_colimitStratification_iff] at hy'
      rcases hy' with hdeg | ⟨j, x, hx, rfl⟩
      · exact s.pt.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg _)
      · have hfac : c.ι.app j ≫ hc.desc (forget.mapCocone s) = (s.ι.app j).map :=
          hc.fac (forget.mapCocone s) j
        change s.pt.IsMarked
          ((hc.desc (forget.mapCocone s)).app (op ⦋n⦌) ((c.ι.app j).app (op ⦋n⦌) x))
        have happ : (hc.desc (forget.mapCocone s)).app (op ⦋n⦌) ((c.ι.app j).app (op ⦋n⦌) x) =
            (s.ι.app j).map.app (op ⦋n⦌) x :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋n⦌)) x
        rw [happ]
        exact (s.ι.app j).map_marked hx
  fac s j := hom_ext (hc.fac (forget.mapCocone s) j)
  uniq s m hm := hom_ext <| hc.uniq (forget.mapCocone s) m.map fun j ↦ congr_arg Hom.map (hm j)

/-- The underlying simplicial map of the universal desc out of `liftCocone F c` is `hc.desc`. -/
@[simp, grind =]
lemma isColimitLiftCocone_desc_map {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    {c : Cocone (F ⋙ forget.{u})} (hc : IsColimit c) (s : Cocone F) :
    ((isColimitLiftCocone F hc).desc s).map = hc.desc (forget.mapCocone s) := rfl

/-- `StratSSet` has a colimit for a diagram `F` whenever `F ⋙ forget` has a colimit in `SSet`. -/
instance hasColimit_of_hasColimit_forget {J : Type w} [Category.{v} J] (F : J ⥤ StratSSet.{u})
    [HasColimit (F ⋙ forget.{u})] : HasColimit F :=
  HasColimit.mk
    { cocone := liftCocone F (colimit.cocone (F ⋙ forget.{u}))
      isColimit := isColimitLiftCocone F (colimit.isColimit (F ⋙ forget.{u})) }

/-- `StratSSet` has colimits of shape `J` whenever `SSet` has colimits of shape `J`. -/
instance hasColimitsOfShape_of_sset {J : Type w} [Category.{v} J]
    [HasColimitsOfShape J SSet.{u}] : HasColimitsOfShape J StratSSet.{u} where
  has_colimit _ := inferInstance

/-- `StratSSet` has all small colimits. -/
instance hasColimits : HasColimits StratSSet.{u} := ⟨fun _ _ ↦ inferInstance⟩

/-- `StratSSet` has all finite colimits. -/
instance hasFiniteColimits : HasFiniteColimits StratSSet.{u} :=
  hasFiniteColimits_of_hasColimitsOfSize StratSSet.{u}

/-- The forgetful functor `StratSSet.forget` is a left adjoint (via `sharpAdj`). -/
instance isLeftAdjoint_forget : (forget.{u}).IsLeftAdjoint := sharpAdj.isLeftAdjoint

/-- The forgetful functor `StratSSet.forget` is a right adjoint (via `flatAdj`). -/
instance isRightAdjoint_forget : (forget.{u}).IsRightAdjoint := flatAdj.isRightAdjoint

/-- The forgetful functor `StratSSet.forget` preserves all limits of any size `(v, w)` (as a right
adjoint via `flatAdj`). -/
instance preservesLimitsOfSize_forget : PreservesLimitsOfSize.{v, w} forget.{u} :=
  flatAdj.rightAdjoint_preservesLimits

/-- The forgetful functor `StratSSet.forget` preserves all colimits of any size `(v, w)` (as a left
adjoint via `sharpAdj`). -/
instance preservesColimitsOfSize_forget : PreservesColimitsOfSize.{v, w} forget.{u} :=
  sharpAdj.leftAdjoint_preservesColimits

/-- The minimal stratification functor `StratSSet.flat` is a left adjoint (via `flatAdj`). -/
instance isLeftAdjoint_flat : (flat.{u}).IsLeftAdjoint := flatAdj.isLeftAdjoint

/-- The maximal stratification functor `StratSSet.sharp` is a right adjoint (via `sharpAdj`). -/
instance isRightAdjoint_sharp : (sharp.{u}).IsRightAdjoint := sharpAdj.isRightAdjoint

/-- `flat : SSet ⥤ StratSSet` is coreflective (fully faithful left adjoint to `forget`). -/
instance coreflectiveFlat : Coreflective flat.{u} where
  R := forget.{u}
  adj := flatAdj.{u}

/-- `sharp : SSet ⥤ StratSSet` is reflective (fully faithful right adjoint to `forget`). -/
instance reflectiveSharp : Reflective sharp.{u} where
  L := forget.{u}
  adj := sharpAdj.{u}

end PaperLib.StratSSet

end LimitsAndColimits

section Monomorphisms

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

/-- The forgetful functor `StratSSet.forget` preserves monomorphisms (as a right adjoint via
`flatAdj`). -/
instance preservesMonomorphisms_forget : (forget.{u}).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_adjunction flatAdj.{u}

/-- A morphism `f : X ⟶ Y` in `StratSSet` is a monomorphism if and only if its underlying
simplicial map `f.map : X.obj ⟶ Y.obj` is a monomorphism in `SSet`. -/
lemma mono_iff_mono_map {X Y : StratSSet.{u}} (f : X ⟶ Y) : Mono f ↔ Mono f.map :=
  ⟨fun _ ↦ forget.map_mono f, fun _ ↦ forget.mono_of_mono_map ‹_›⟩

/-- A morphism `f : X ⟶ Y` in `StratSSet` is a monomorphism if and only if it is degreewise
injective on simplices (`∀ n : ℕ, Function.Injective (f.map.app (op ⦋n⦌))`). -/
lemma mono_iff_injective {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    Mono f ↔ ∀ n : ℕ, Function.Injective (f.map.app (op ⦋n⦌)) := by
  rw [mono_iff_mono_map, NatTrans.mono_iff_mono_app]
  refine ⟨fun h n ↦ (CategoryTheory.mono_iff_injective _).mp (h (op ⦋n⦌)), ?_⟩
  rintro h ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n => exact (CategoryTheory.mono_iff_injective _).mpr (h n)

/-- Monomorphisms in `StratSSet` are stable under cobase change (pushouts). -/
instance isStableUnderCobaseChange_monomorphisms :
    (MorphismProperty.monomorphisms StratSSet.{u}).IsStableUnderCobaseChange where
  of_isPushout {_ _ _ _ f g f' g'} sq hf := by
    have hsq : IsPushout (forget.map g) (forget.map f) (forget.map f') (forget.map g') :=
      sq.map forget
    have hf_map : (MorphismProperty.monomorphisms SSet.{u}) (forget.map f) :=
      @Functor.map_mono _ _ _ _ forget _ _ _ f hf
    have hf'_map : (MorphismProperty.monomorphisms SSet.{u}) (forget.map f') :=
      MorphismProperty.IsStableUnderCobaseChange.of_isPushout hsq hf_map
    exact forget.mono_of_mono_map hf'_map

/-- Monomorphisms in `StratSSet` are stable under colimits of shape `J` whenever monomorphisms in
`SSet` are. -/
instance isStableUnderColimitsOfShape_monomorphisms (J : Type w) [Category.{v} J]
    [(MorphismProperty.monomorphisms SSet.{u}).IsStableUnderColimitsOfShape J] :
    (MorphismProperty.monomorphisms StratSSet.{u}).IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ hc₁ hc₂ f hf φ hφ := by
    have hc₁' : IsColimit (forget.mapCocone c₁) := isColimitOfPreserves forget hc₁
    have hc₂' : IsColimit (forget.mapCocone c₂) := isColimitOfPreserves forget hc₂
    have hf' : (MorphismProperty.monomorphisms SSet.{u}).functorCategory J
        (Functor.whiskerRight f forget) :=
      fun j ↦ @Functor.map_mono _ _ _ _ forget _ _ _ (f.app j) (hf j)
    have hφ' : ∀ j, (forget.mapCocone c₁).ι.app j ≫ forget.map φ =
        (Functor.whiskerRight f forget).app j ≫ (forget.mapCocone c₂).ι.app j :=
      fun j ↦ by
        change (c₁.ι.app j).map ≫ φ.map = (f.app j).map ≫ (c₂.ι.app j).map
        exact congr_arg Hom.map (hφ j)
    have hmono : (MorphismProperty.monomorphisms SSet.{u}) (forget.map φ) :=
      MorphismProperty.IsStableUnderColimitsOfShape.condition
        (W := MorphismProperty.monomorphisms SSet.{u})
        (X₁ ⋙ forget) (X₂ ⋙ forget) _ _ hc₁' hc₂' _ hf' _ hφ'
    exact forget.mono_of_mono_map hmono

/-- Monomorphisms in `StratSSet` are stable under coproducts indexed by any type in `Type w` when
`Type u` has coproducts of size `w`. -/
instance isStableUnderCoproducts_monomorphisms [HasCoproducts.{w} (Type u)] :
    MorphismProperty.IsStableUnderCoproducts.{w}
      (MorphismProperty.monomorphisms StratSSet.{u}) where
  isStableUnderCoproductsOfShape _ := inferInstance

/-- Monomorphisms in `StratSSet` are stable under small filtered colimits. -/
instance isStableUnderFilteredColimits_monomorphisms :
    MorphismProperty.IsStableUnderFilteredColimits.{u, u}
      (MorphismProperty.monomorphisms StratSSet.{u}) where
  isStableUnderColimitsOfShape _ _ _ := inferInstance

/-- Monomorphisms in `StratSSet` are stable under retracts. -/
instance isStableUnderRetracts_monomorphisms :
    (MorphismProperty.monomorphisms StratSSet.{u}).IsStableUnderRetracts :=
  MorphismProperty.IsStableUnderRetracts.monomorphisms

/-- Monomorphisms in `StratSSet` are stable under transfinite composition. -/
instance isStableUnderTransfiniteComposition_monomorphisms :
    MorphismProperty.IsStableUnderTransfiniteComposition.{u}
      (MorphismProperty.monomorphisms StratSSet.{u}) where

/-- Generating monomorphisms of `StratSSet`:
1. Regular boundary inclusions `(∂Δ[n])^♭ ⟶ Δ[n]^♭` for all `n : ℕ`;
2. Entire top-simplex marking inclusions `Δ[n + 1]^♭ ⟶ Δ[n + 1]_t` for all `n : ℕ`. -/
inductive IsGeneratingMono : MorphismProperty StratSSet.{u}
  /-- Regular boundary inclusion `(∂Δ[n])^♭ ⟶ Δ[n]^♭` for `n : ℕ`. -/
  | boundary (n : ℕ) : IsGeneratingMono (boundaryFlatInclusion.{u} n)
  /-- Entire top-simplex marking inclusion `Δ[n + 1]^♭ ⟶ Δ[n + 1]_t` for `n : ℕ`. -/
  | topMarked (n : ℕ) : IsGeneratingMono (flatToTopMarkedInclusion.{u} (n + 1))

/-- The identity morphism on `Δ[1]^♯` is a monomorphism in `StratSSet` that is not a generating
monomorphism, since every generating monomorphism has minimally stratified domain. -/
lemma not_isGeneratingMono_id_sharp_one :
    ¬ IsGeneratingMono (𝟙 (sharp.{u}.obj Δ[1])) := by
  intro h
  have hbot : ∀ ⦃A B : StratSSet.{u}⦄ (g : A ⟶ B), IsGeneratingMono g → A.strat = ⊥ := by
    rintro _ _ _ (⟨n⟩ | ⟨n⟩) <;> rfl
  have hsharp : (⊤ : SSet.Stratification (Δ[1] : SSet.{u})) = ⊥ := hbot _ h
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hid : (⊤ : SSet.Stratification (Δ[1] : SSet.{u})).Mem id1 :=
    (SSet.Stratification.mem_maximal_iff id1).mpr le_rfl
  rw [hsharp, SSet.Stratification.bot_eq_minimal, SSet.Stratification.mem_minimal_iff] at hid
  exact stdSimplex_one_id_notMem_degenerate hid

/-- The `MorphismProperty` of generating monomorphisms in `StratSSet`. -/
@[expose]
def generatingMonos : MorphismProperty StratSSet.{u} := IsGeneratingMono

/-- Definitional unfolding of `generatingMonos`. -/
lemma generatingMonos_def : generatingMonos.{u} = IsGeneratingMono := rfl

/-- Membership in `generatingMonos` is equivalent to `IsGeneratingMono`. -/
@[simp, grind =]
lemma generatingMonos_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    generatingMonos f ↔ IsGeneratingMono f := Iff.rfl

/-- Every generating monomorphism in `StratSSet` is a monomorphism. -/
lemma generatingMonos_le_monomorphisms :
    generatingMonos.{u} ≤ MorphismProperty.monomorphisms StratSSet.{u} := by
  rintro _ _ _ (⟨n⟩ | ⟨n⟩)
  · rw [MorphismProperty.monomorphisms.iff, mono_iff_mono_map, boundaryFlatInclusion_map]
    exact inferInstanceAs (Mono (SSet.Subcomplex.ι ∂Δ[n]))
  · rw [MorphismProperty.monomorphisms.iff, mono_iff_mono_map, flatToTopMarkedInclusion_map]
    exact inferInstanceAs (Mono (𝟙 (Δ[n + 1] : SSet.{u})))

private def oddIdx : ℕ → ℕ
  | 0 => 1
  | n + 1 => oddIdx n + 2

private def interleaveObj {C : Type*} (E O : ℕ → C) : ℕ → C
  | 0 => E 0
  | 1 => O 0
  | k + 2 => interleaveObj (fun n ↦ E (n + 1)) (fun n ↦ O (n + 1)) k

private def interleaveStep {C : Type*} [Category* C] {E O : ℕ → C}
    (f : ∀ n, E n ⟶ O n) (g : ∀ n, O n ⟶ E (n + 1)) :
    ∀ k, interleaveObj E O k ⟶ interleaveObj E O (k + 1)
  | 0 => f 0
  | 1 => g 0
  | k + 2 => interleaveStep (fun n ↦ f (n + 1)) (fun n ↦ g (n + 1)) k

private def interleaveApp {C : Type*} [Category* C] {E O : ℕ → C} {Z : C}
    (ιE : ∀ n, E n ⟶ Z) (ιO : ∀ n, O n ⟶ Z) :
    ∀ k, interleaveObj E O k ⟶ Z
  | 0 => ιE 0
  | 1 => ιO 0
  | k + 2 => interleaveApp (fun n ↦ ιE (n + 1)) (fun n ↦ ιO (n + 1)) k

private def oddIso {C : Type*} [Category* C] (E O : ℕ → C) :
    ∀ n : ℕ, O n ≅ interleaveObj E O (oddIdx n)
  | 0 => Iso.refl (O 0)
  | n + 1 => oddIso (fun m ↦ E (m + 1)) (fun m ↦ O (m + 1)) n

private lemma interleaveStep_mem {C : Type*} [Category* C] (W : MorphismProperty C)
    {E O : ℕ → C} {f : ∀ n, E n ⟶ O n} {g : ∀ n, O n ⟶ E (n + 1)}
    (hf : ∀ n, W (f n)) (hg : ∀ n, W (g n)) :
    ∀ k : ℕ, W (interleaveStep f g k)
  | 0 => hf 0
  | 1 => hg 0
  | k + 2 => interleaveStep_mem W (fun n ↦ hf (n + 1)) (fun n ↦ hg (n + 1)) k

private lemma interleaveStep_comp_app {C : Type*} [Category* C] {E O : ℕ → C} {Z : C}
    {f : ∀ n, E n ⟶ O n} {g : ∀ n, O n ⟶ E (n + 1)}
    {ιE : ∀ n, E n ⟶ Z} {ιO : ∀ n, O n ⟶ Z}
    (hf : ∀ n, f n ≫ ιO n = ιE n) (hg : ∀ n, g n ≫ ιE (n + 1) = ιO n) :
    ∀ k : ℕ, interleaveStep f g k ≫ interleaveApp ιE ιO (k + 1) = interleaveApp ιE ιO k
  | 0 => hf 0
  | 1 => hg 0
  | k + 2 => interleaveStep_comp_app (fun n ↦ hf (n + 1)) (fun n ↦ hg (n + 1)) k

private lemma oddIso_hom_interleaveApp {C : Type*} [Category* C] {E O : ℕ → C} {Z : C}
    (ιE : ∀ n, E n ⟶ Z) (ιO : ∀ n, O n ⟶ Z) :
    ∀ n : ℕ, (oddIso E O n).hom ≫ interleaveApp ιE ιO (oddIdx n) = ιO n
  | 0 => Category.id_comp (ιO 0)
  | n + 1 => oddIso_hom_interleaveApp (fun m ↦ ιE (m + 1)) (fun m ↦ ιO (m + 1)) n

private lemma oddIso_step_comp {C : Type*} [Category* C] {E O : ℕ → C} {Q : C}
    {f : ∀ n, E n ⟶ O n} {g : ∀ n, O n ⟶ E (n + 1)}
    (app : ∀ k, interleaveObj E O k ⟶ Q)
    (happ : ∀ k, interleaveStep f g k ≫ app (k + 1) = app k) :
    ∀ n : ℕ, (g n ≫ f (n + 1)) ≫ (oddIso E O (n + 1)).hom ≫ app (oddIdx (n + 1)) =
      (oddIso E O n).hom ≫ app (oddIdx n)
  | 0 =>
      let a3 : O 1 ⟶ Q := app 3
      let a2 : E 1 ⟶ Q := app 2
      let a1 : O 0 ⟶ Q := app 1
      have h2 : f 1 ≫ a3 = a2 := happ 2
      have h1 : g 0 ≫ a2 = a1 := happ 1
      (congr_arg ((g 0 ≫ f 1) ≫ ·) (Category.id_comp a3)).trans <|
        (Category.assoc (g 0) (f 1) a3).trans <|
          (congr_arg (g 0 ≫ ·) h2).trans <| h1.trans (Category.id_comp a1).symm
  | n + 1 =>
      oddIso_step_comp (fun j ↦ app (j + 2)) (fun j ↦ happ (j + 2)) n

private lemma interleaveApp_ext {C : Type*} [Category* C] {E O : ℕ → C} {Z Q : C}
    {f : ∀ n, E n ⟶ O n} {g : ∀ n, O n ⟶ E (n + 1)}
    (app : ∀ k, interleaveObj E O k ⟶ Q)
    (happ : ∀ k, interleaveStep f g k ≫ app (k + 1) = app k)
    (m : Z ⟶ Q) (ιE : ∀ n, E n ⟶ Z) (ιO : ∀ n, O n ⟶ Z)
    (hf : ∀ n, f n ≫ ιO n = ιE n)
    (hO : ∀ n, ιO n ≫ m = (oddIso E O n).hom ≫ app (oddIdx n)) :
    ∀ k : ℕ, interleaveApp ιE ιO k ≫ m = app k
  | 0 =>
      let a1 : O 0 ⟶ Q := app 1
      have h0 : ιO 0 ≫ m = a1 := (hO 0).trans (Category.id_comp a1)
      (congr_arg (· ≫ m) (hf 0).symm).trans <|
        (Category.assoc (f 0) (ιO 0) m).trans <|
          (congr_arg (f 0 ≫ ·) h0).trans (happ 0)
  | 1 =>
      let a1 : O 0 ⟶ Q := app 1
      (hO 0).trans (Category.id_comp a1)
  | k + 2 =>
      interleaveApp_ext (fun j ↦ app (j + 2)) (fun j ↦ happ (j + 2)) m
        (fun n ↦ ιE (n + 1)) (fun n ↦ ιO (n + 1)) (fun n ↦ hf (n + 1)) (fun n ↦ hO (n + 1)) k

private noncomputable def interleaveIsColimit {C : Type*} [Category* C] {E O : ℕ → C} {Z : C}
    (f : ∀ n, E n ⟶ O n) (g : ∀ n, O n ⟶ E (n + 1))
    (ιE : ∀ n, E n ⟶ Z) (ιO : ∀ n, O n ⟶ Z)
    (hf : ∀ n, f n ≫ ιO n = ιE n) (hg : ∀ n, g n ≫ ιE (n + 1) = ιO n)
    (hcO : IsColimit (Cocone.mk Z (NatTrans.ofSequence
      (F := Functor.ofSequence fun n ↦ g n ≫ f (n + 1))
      (G := (Functor.const ℕ).obj Z) ιO fun n ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (Category.assoc _ _ _).trans
          ((congr_arg (g n ≫ ·) (hf (n + 1))).trans ((hg n).trans (Category.comp_id _).symm))))) :
    IsColimit (Cocone.mk Z (NatTrans.ofSequence
      (F := Functor.ofSequence (interleaveStep f g))
      (G := (Functor.const ℕ).obj Z) (interleaveApp ιE ιO) fun k ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (interleaveStep_comp_app hf hg k).trans (Category.comp_id _).symm)) :=
  let subCocone (s : Cocone (Functor.ofSequence (interleaveStep f g))) :
      Cocone (Functor.ofSequence fun n ↦ g n ≫ f (n + 1)) :=
    Cocone.mk s.pt (NatTrans.ofSequence
      (F := Functor.ofSequence fun n ↦ g n ≫ f (n + 1))
      (G := (Functor.const ℕ).obj s.pt)
      (fun n ↦ (oddIso E O n).hom ≫ s.ι.app (oddIdx n)) fun n ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ]
        refine (oddIso_step_comp (f := f) (g := g) (fun k ↦ s.ι.app k) (fun k ↦ ?_) n).trans
          (Category.comp_id _).symm
        have hw := s.w (homOfLE (Nat.le_add_right k 1))
        rwa [Functor.ofSequence_map_homOfLE_succ] at hw)
  { desc := fun s ↦ hcO.desc (subCocone s)
    fac := fun s k ↦
      interleaveApp_ext (f := f) (g := g) (fun j ↦ s.ι.app j) (fun j ↦ by
          have hw := s.w (homOfLE (Nat.le_add_right j 1))
          rwa [Functor.ofSequence_map_homOfLE_succ] at hw)
        (hcO.desc (subCocone s)) ιE ιO hf (fun n ↦ hcO.fac (subCocone s) n) k
    uniq := fun s m hm ↦ hcO.uniq (subCocone s) m fun n ↦
      let sApp : interleaveObj E O (oddIdx n) ⟶ s.pt := s.ι.app (oddIdx n)
      have hm' : interleaveApp ιE ιO (oddIdx n) ≫ m = sApp := hm (oddIdx n)
      (congr_arg (· ≫ m) (oddIso_hom_interleaveApp ιE ιO n).symm).trans <|
        (Category.assoc _ _ _).trans (congr_arg ((oddIso E O n).hom ≫ ·) hm') }

private lemma entire_id_mem_pushouts_coproducts {Y : SSet.{u}} {S T : SSet.Stratification Y}
    (hST : S ≤ T) :
    (MorphismProperty.coproducts.{u} generatingMonos.{u}).pushouts
      (Hom.mk (X := ⟨Y, S⟩) (Y := ⟨Y, T⟩) (𝟙 Y) fun n _ hx ↦ hST n hx) := by
  let J : Type u := Σ (m : ℕ), { y : Y _⦋m + 1⦌ // T.Mem y }
  let A : J → StratSSet.{u} := fun j ↦ flat.{u}.obj Δ[j.1 + 1]
  let B : J → StratSSet.{u} := fun j ↦ topMarkedSimplex.{u} (j.1 + 1)
  let φ : ∀ j : J, A j ⟶ B j := fun j ↦ flatToTopMarkedInclusion.{u} (j.1 + 1)
  let g₁_comp : ∀ j : J, A j ⟶ ⟨Y, S⟩ := fun j ↦
    Hom.mk (X := A j) (Y := ⟨Y, S⟩) (SSet.yonedaEquiv.symm j.2.1) fun _ _ hx ↦
      S.mem_of_mem_degenerate (SSet.degenerate_app_apply hx _)
  let g₁ : ∐ A ⟶ ⟨Y, S⟩ := Limits.Sigma.desc g₁_comp
  let g₂_comp : ∀ j : J, B j ⟶ ⟨Y, T⟩ := fun j ↦
    Hom.mk (X := B j) (Y := ⟨Y, T⟩) (SSet.yonedaEquiv.symm j.2.1)
      fun k (w : Δ[j.1 + 1] _⦋k⦌) hw ↦ by
        have hw' : (topSimplexStratification.{u} (j.1 + 1)).Mem w := hw
        rcases (mem_topSimplexStratification_iff w).mp hw' with ⟨_, hwdeg | hbij⟩
        · exact T.mem_of_mem_degenerate (SSet.degenerate_app_apply hwdeg _)
        · have hkm : k = j.1 + 1 := by
            have hcard := Fintype.card_of_bijective hbij
            simp only [Fintype.card_fin] at hcard
            lia
          cases hkm
          have hwid : w = SSet.yonedaEquiv (𝟙 Δ[j.1 + 1]) := by
            have hmono : Mono (SSet.stdSimplex.objEquiv w) :=
              SimplexCategory.mono_iff_injective.mpr hbij.1
            apply SSet.stdSimplex.objEquiv.injective
            exact SimplexCategory.eq_id_of_mono _
          change T.Mem ((SSet.yonedaEquiv.symm j.2.1).app (op ⦋j.1 + 1⦌) w)
          rw [hwid, SSet.yonedaEquiv_symm_app_id]
          exact j.2.2
  let g₂ : ∐ B ⟶ ⟨Y, T⟩ := Limits.Sigma.desc g₂_comp
  refine ⟨∐ A, ∐ B, Limits.Sigma.map φ, g₁, g₂, ?_, ?_⟩
  · rw [MorphismProperty.coproducts_iff]
    exact ⟨J, MorphismProperty.colimitsOfShape_colimMap
      (X := Discrete.functor A) (Y := Discrete.functor B)
      (Discrete.natTrans fun ⟨j⟩ ↦ φ j) fun ⟨j⟩ ↦ IsGeneratingMono.topMarked j.1⟩
  · refine IsPushout.of_isColimit' (CommSq.mk ?_) ?_
    · apply Limits.Sigma.hom_ext
      intro j
      simp only [g₁, g₂, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc,
        Limits.Sigma.ι_comp_desc]
      apply hom_ext
      change SSet.yonedaEquiv.symm j.2.1 ≫ 𝟙 Y = 𝟙 Δ[j.1 + 1] ≫ SSet.yonedaEquiv.symm j.2.1
      rw [Category.comp_id, Category.id_comp]
    · refine PushoutCocone.IsColimit.mk _
        (fun s ↦ Hom.mk (X := ⟨Y, T⟩) (Y := s.pt) s.inl.map fun k y hy ↦ by
          cases k with
          | zero => exact absurd hy (T.not_mem_zero y)
          | succ m =>
            let j : J := ⟨m, ⟨y, hy⟩⟩
            have hcond : Limits.Sigma.ι A j ≫ g₁ ≫ s.inl =
                Limits.Sigma.ι A j ≫ Limits.Sigma.map φ ≫ s.inr := by rw [s.condition]
            simp only [g₁, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc] at hcond
            have hmap : SSet.yonedaEquiv.symm y ≫ s.inl.map =
                (Limits.Sigma.ι B j ≫ s.inr).map := by
              have h1 : SSet.yonedaEquiv.symm y ≫ s.inl.map =
                  𝟙 Δ[m + 1] ≫ (Limits.Sigma.ι B j ≫ s.inr).map := congr_arg Hom.map hcond
              exact h1.trans (Category.id_comp _)
            let idm : Δ[m + 1] _⦋m + 1⦌ := SSet.yonedaEquiv (𝟙 Δ[m + 1])
            have hidm : (topMarkedSimplex.{u} (m + 1)).IsMarked idm :=
              (mem_topSimplexStratification_iff idm).mpr
                ⟨Nat.succ_pos m, Or.inr Function.bijective_id⟩
            have hmark := (Limits.Sigma.ι B j ≫ s.inr).map_marked hidm
            have happ : (Limits.Sigma.ι B j ≫ s.inr).map.app (op ⦋m + 1⦌) idm =
                s.inl.map.app (op ⦋m + 1⦌) y := by
              rw [← hmap, NatTrans.comp_app]
              change s.inl.map.app (op ⦋m + 1⦌)
                ((SSet.yonedaEquiv.symm y).app (op ⦋m + 1⦌) (SSet.yonedaEquiv (𝟙 Δ[m + 1]))) = _
              rw [SSet.yonedaEquiv_symm_app_id]
            rwa [happ] at hmark)
        (fun s ↦ hom_ext (Category.id_comp s.inl.map))
        (fun s ↦ by
          apply Limits.Sigma.hom_ext
          intro j
          have hcond : Limits.Sigma.ι A j ≫ g₁ ≫ s.inl =
              Limits.Sigma.ι A j ≫ Limits.Sigma.map φ ≫ s.inr := by rw [s.condition]
          simp only [g₁, g₂, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc] at hcond ⊢
          apply hom_ext
          have h1 : SSet.yonedaEquiv.symm j.2.1 ≫ s.inl.map =
              𝟙 Δ[j.1 + 1] ≫ (Limits.Sigma.ι B j ≫ s.inr).map := congr_arg Hom.map hcond
          exact h1.trans (Category.id_comp _))
        (fun s m hm₁ _ ↦ hom_ext (by
          have h1 : 𝟙 Y ≫ m.map = s.inl.map := congr_arg Hom.map hm₁
          exact (Category.id_comp m.map).symm.trans h1))

private lemma isPushout_map_strat_of_isPushout {A B U V : SSet.{u}} {t : A ⟶ U} {l : A ⟶ B}
    {r : U ⟶ V} {b : B ⟶ V} (hsq : IsPushout t l r b) (S : SSet.Stratification U) :
    IsPushout
      (Hom.mk (X := flat.{u}.obj A) (Y := ⟨U, S⟩) t
        fun _ _ hx ↦ S.mem_of_mem_degenerate (SSet.degenerate_app_apply hx _))
      (flat.{u}.map l)
      (Hom.mk (X := ⟨U, S⟩) (Y := ⟨V, S.map r⟩) r
        fun d _ hx ↦ (SSet.Stratification.map_le_iff_le_comap r S (S.map r)).mp le_rfl d hx)
      (Hom.mk (X := flat.{u}.obj B) (Y := ⟨V, S.map r⟩) b
        fun _ _ hx ↦ (S.map r).mem_of_mem_degenerate (SSet.degenerate_app_apply hx _)) := by
  refine IsPushout.of_isColimit' (CommSq.mk (hom_ext hsq.w)) ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ Hom.mk (X := ⟨V, S.map r⟩) (Y := s.pt)
      (hsq.desc s.inl.map s.inr.map (congr_arg Hom.map s.condition))
      fun d (v : V _⦋d⦌) hv ↦ by
        have hv' : (S.map r).Mem v := hv
        rcases (SSet.Stratification.mem_map_iff r S v).mp hv' with ⟨_, hdeg | ⟨u, hu, rfl⟩⟩
        · exact s.pt.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg _)
        · have hinl := hsq.inl_desc s.inl.map s.inr.map (congr_arg Hom.map s.condition)
          change s.pt.IsMarked ((hsq.desc _ _ _).app (op ⦋d⦌) (r.app (op ⦋d⦌) u))
          rw [← NatTrans.comp_app_apply, hinl]
          exact s.inl.map_marked hu)
    (fun s ↦ hom_ext (hsq.inl_desc _ _ _))
    (fun s ↦ hom_ext (hsq.inr_desc _ _ _))
    (fun s m hm₁ hm₂ ↦ hom_ext <| hsq.hom_ext
      ((congr_arg Hom.map hm₁).trans (hsq.inl_desc _ _ _).symm)
      ((congr_arg Hom.map hm₂).trans (hsq.inr_desc _ _ _).symm))

private noncomputable def isColimitOddSkeletonCocone {X Y : StratSSet.{u}} (f : X ⟶ Y)
    [Mono f.map]
    (step : ∀ n : ℕ,
      (⟨(SSet.skeletonOfMono f.map n).toSSet,
        Y.strat.comap (SSet.skeletonOfMono f.map n).ι⟩ : StratSSet.{u}) ⟶
      ⟨(SSet.skeletonOfMono f.map (n + 1)).toSSet,
        Y.strat.comap (SSet.skeletonOfMono f.map (n + 1)).ι⟩)
    (hstep : ∀ n : ℕ, (step n).map =
      SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono f.map).monotone n.le_succ))
    (ιO : ∀ n : ℕ,
      (⟨(SSet.skeletonOfMono f.map n).toSSet,
        Y.strat.comap (SSet.skeletonOfMono f.map n).ι⟩ : StratSSet.{u}) ⟶ Y)
    (hιO : ∀ n : ℕ, (ιO n).map = (SSet.skeletonOfMono f.map n).ι)
    {hw : ∀ n : ℕ,
      (Functor.ofSequence step).map (homOfLE (Nat.le_add_right n 1)) ≫ ιO (n + 1) =
        ιO n ≫ ((Functor.const ℕ).obj Y).map (homOfLE (Nat.le_add_right n 1))} :
    IsColimit (Cocone.mk Y (NatTrans.ofSequence
      (F := Functor.ofSequence step) (G := (Functor.const ℕ).obj Y) ιO hw)) := by
  let rc := SSet.relativeCellComplexOfMono f.map
  let A : ℕ → Y.obj.Subcomplex := fun n ↦ SSet.skeletonOfMono f.map n
  let r_map : ∀ n, (A n).toSSet ⟶ (A (n + 1)).toSSet :=
    fun n ↦ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono f.map).monotone n.le_succ)
  let O : ℕ → StratSSet.{u} := fun n ↦ ⟨(A n).toSSet, Y.strat.comap (A n).ι⟩
  let F_sset : ℕ ⥤ SSet.{u} := Functor.ofSequence r_map
  have hF_ι : ∀ (i j : ℕ) (h : i ≤ j),
      Functor.OfSequence.map r_map i j h ≫ (A j).ι = (A i).ι := by
    intro i j h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    induction k generalizing j with
    | zero =>
      have hji : j = i := by lia
      cases hji
      rw [Functor.OfSequence.map_id, Category.id_comp]
    | succ k ih =>
      have hji : j = i + k + 1 := by lia
      cases hji
      rw [Functor.OfSequence.map_comp r_map i (i + k) (i + k + 1)
        (Nat.le_add_right i k) (Nat.le_add_right (i + k) 1), Category.assoc,
        Functor.OfSequence.map_le_succ, SSet.Subcomplex.homOfLE_ι]
      exact ih (i + k) (Nat.le_add_right i k) rfl
  let hisoF : F_sset ≅ rc.F :=
    NatIso.ofComponents (fun n ↦ Iso.refl (A n).toSSet) (by
      intro i j φ
      apply (cancel_mono (A j).ι).mp
      let mF : (A i).toSSet ⟶ (A j).toSSet := Functor.OfSequence.map r_map i j (leOfHom φ)
      let mrc : (A i).toSSet ⟶ (A j).toSSet := rc.F.map φ
      have hmrc : mrc = SSet.Subcomplex.homOfLE
          ((SSet.skeletonOfMono f.map).monotone (leOfHom φ)) := rfl
      change (mF ≫ 𝟙 (A j).toSSet) ≫ (A j).ι = (𝟙 (A i).toSSet ≫ mrc) ≫ (A j).ι
      rw [Category.comp_id, Category.id_comp]
      exact (hF_ι i j (leOfHom φ)).trans (hmrc ▸ (SSet.Subcomplex.homOfLE_ι _).symm))
  let c_sset : Cocone F_sset :=
    Cocone.mk Y.obj (NatTrans.ofSequence (F := F_sset) (G := (Functor.const ℕ).obj Y.obj)
      (fun n ↦ (A n).ι) fun n ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (SSet.Subcomplex.homOfLE_ι _).trans (Category.comp_id _).symm)
  have hc_sset : IsColimit c_sset :=
    (IsColimit.precomposeHomEquiv hisoF.symm c_sset)
      (IsColimit.ofIsoColimit rc.isColimit (Cocone.ext (Iso.refl Y.obj) fun n ↦ by
        change (𝟙 (A n).toSSet ≫ (A n).ι) ≫ 𝟙 Y.obj = (A n).ι
        rw [Category.id_comp, Category.comp_id]))
  let toSSetCocone (s : Cocone (Functor.ofSequence step)) : Cocone F_sset :=
    Cocone.mk s.pt.obj (NatTrans.ofSequence
      (F := F_sset) (G := (Functor.const ℕ).obj s.pt.obj)
      (fun n ↦ (s.ι.app n).map) fun n ↦ by
        have hwn := s.w (homOfLE (Nat.le_add_right n 1))
        rw [Functor.ofSequence_map_homOfLE_succ] at hwn ⊢
        have hw_map : (step n).map ≫ (s.ι.app (n + 1)).map = (s.ι.app n).map :=
          congr_arg Hom.map hwn
        have hstep_n : r_map n = (step n).map := (hstep n).symm
        exact ((congr_arg (· ≫ (s.ι.app (n + 1)).map) hstep_n).trans hw_map).trans
          (Category.comp_id _).symm)
  exact
    { desc := fun s ↦ Hom.mk (X := Y) (Y := s.pt) (hc_sset.desc (toSSetCocone s)) fun d y hy ↦ by
        have hy_mem : y ∈ (A (d + 1)).obj (op ⦋d⦌) :=
          SSet.skeleton_le_skeletonOfMono f.map (d + 1) _ (Y.obj.mem_skeleton y)
        let y' : (O (d + 1)).obj _⦋d⦌ := ⟨y, hy_mem⟩
        have hy'_mark : (O (d + 1)).IsMarked y' := hy
        have hfac := hc_sset.fac (toSSetCocone s) (d + 1)
        have h1 : (hc_sset.desc (toSSetCocone s)).app (op ⦋d⦌) y =
            (s.ι.app (d + 1)).map.app (op ⦋d⦌) y' :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋d⦌)) y'
        change s.pt.IsMarked ((hc_sset.desc (toSSetCocone s)).app (op ⦋d⦌) y)
        rw [h1]
        exact (s.ι.app (d + 1)).map_marked hy'_mark
      fac := fun s n ↦ hom_ext <| by
        have hfac : (A n).ι ≫ hc_sset.desc (toSSetCocone s) = (s.ι.app n).map :=
          hc_sset.fac (toSSetCocone s) n
        change (ιO n).map ≫ hc_sset.desc (toSSetCocone s) = (s.ι.app n).map
        rwa [hιO n]
      uniq := fun s m hm ↦ hom_ext <| hc_sset.uniq (toSSetCocone s) m.map fun n ↦ by
        have hmn : (ιO n).map ≫ m.map = (s.ι.app n).map := congr_arg Hom.map (hm n)
        change (A n).ι ≫ m.map = (s.ι.app n).map
        rwa [← hιO n] }

/-- Every monomorphism in `StratSSet` belongs to `saturatedClosure generatingMonos`, and conversely
`saturatedClosure generatingMonos = MorphismProperty.monomorphisms StratSSet`. -/
theorem saturatedClosure_generatingMonos_eq_monomorphisms :
    saturatedClosure.{u} generatingMonos.{u} = MorphismProperty.monomorphisms StratSSet.{u} := by
  apply le_antisymm
  · rw [saturatedClosure_def, MorphismProperty.retracts_le_iff,
      MorphismProperty.transfiniteCompositions_le_iff, MorphismProperty.pushouts_le_iff,
      MorphismProperty.coproducts_le_iff]
    exact generatingMonos_le_monomorphisms
  · intro X Y f hf
    have hmono_map : Mono f.map := (mono_iff_mono_map f).mp hf
    let W := (MorphismProperty.coproducts.{u} generatingMonos.{u}).pushouts
    let rc := SSet.relativeCellComplexOfMono f.map
    let A : ℕ → Y.obj.Subcomplex := fun n ↦ SSet.skeletonOfMono f.map n
    let r_map : ∀ n, (A n).toSSet ⟶ (A (n + 1)).toSSet :=
      fun n ↦ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono f.map).monotone n.le_succ)
    let e_sset : X.obj ≅ (A 0).toSSet :=
      asIso (SSet.Subcomplex.toRange f.map) ≪≫
        SSet.Subcomplex.eqToIso (SSet.skeletonOfMono_zero f.map).symm
    have he_fac : e_sset.hom ≫ (A 0).ι = f.map := by simp [e_sset, A]
    let E : ℕ → StratSSet.{u}
      | 0 => ⟨(A 0).toSSet, X.strat.map e_sset.hom⟩
      | n + 1 => ⟨(A (n + 1)).toSSet, (Y.strat.comap (A n).ι).map (r_map n)⟩
    let O : ℕ → StratSSet.{u} := fun n ↦ ⟨(A n).toSSet, Y.strat.comap (A n).ι⟩
    let fEO : ∀ n, E n ⟶ O n
      | 0 => Hom.mk (X := E 0) (Y := O 0) (𝟙 (A 0).toSSet) fun d z hz ↦ by
          have hle : X.strat.map e_sset.hom ≤ Y.strat.comap (A 0).ι := by
            rw [SSet.Stratification.map_le_iff_le_comap, ← SSet.Stratification.comap_comp, he_fac]
            exact (SSet.Stratification.map_le_iff_le_comap f.map X.strat Y.strat).mp f.map_strat_le
          exact hle d hz
      | n + 1 => Hom.mk (X := E (n + 1)) (Y := O (n + 1)) (𝟙 (A (n + 1)).toSSet) fun d z hz ↦ by
          have hle : (Y.strat.comap (A n).ι).map (r_map n) ≤ Y.strat.comap (A (n + 1)).ι := by
            rw [SSet.Stratification.map_le_iff_le_comap, ← SSet.Stratification.comap_comp]
            have hfac : r_map n ≫ (A (n + 1)).ι = (A n).ι := SSet.Subcomplex.homOfLE_ι _
            rw [hfac]
          exact hle d hz
    let gOE : ∀ n, O n ⟶ E (n + 1) := fun n ↦
      Hom.mk (X := O n) (Y := E (n + 1)) (r_map n) fun d z hz ↦
        (SSet.Stratification.map_le_iff_le_comap (r_map n) (Y.strat.comap (A n).ι) _).mp
          le_rfl d hz
    have hfEO_mem : ∀ n, W (fEO n)
      | 0 => entire_id_mem_pushouts_coproducts _
      | n + 1 => entire_id_mem_pushouts_coproducts _
    have hgOE_mem : ∀ n, W (gOE n) := fun n ↦ by
      let ac := rc.attachCells n (not_isMax n)
      have hsq_sset : IsPushout ac.g₁ ac.m (r_map n) ac.g₂ := ac.isPushout
      have hsq_strat := isPushout_map_strat_of_isPushout hsq_sset (Y.strat.comap (A n).ι)
      refine ⟨_, _, flat.{u}.map ac.m, _, _, ?_, hsq_strat⟩
      rw [MorphismProperty.coproducts_iff]
      refine ⟨ac.ι, MorphismProperty.colimitsOfShape.mk'
        (Discrete.functor (fun _ : ac.ι ↦ ∂Δ[n].toSSet) ⋙ flat.{u})
        (Discrete.functor (fun _ : ac.ι ↦ (Δ[n] : SSet.{u})) ⋙ flat.{u})
        (flat.{u}.mapCocone ac.cofan₁) (flat.{u}.mapCocone ac.cofan₂)
        (isColimitOfPreserves flat.{u} ac.isColimit₁)
        (isColimitOfPreserves flat.{u} ac.isColimit₂)
        (Discrete.natTrans fun _ ↦ boundaryFlatInclusion.{u} n)
        (fun _ ↦ IsGeneratingMono.boundary n) (flat.{u}.map ac.m) fun ⟨i⟩ ↦ ?_⟩
      change flat.{u}.map (ac.cofan₁.inj i) ≫ flat.{u}.map ac.m =
        boundaryFlatInclusion.{u} n ≫ flat.{u}.map (ac.cofan₂.inj i)
      apply hom_ext
      exact ac.hm i
    let ιO : ∀ n, O n ⟶ Y := fun n ↦ Hom.mk (A n).ι fun _ _ hx ↦ hx
    let ιE : ∀ n, E n ⟶ Y := fun n ↦ fEO n ≫ ιO n
    have hf_ι : ∀ n, fEO n ≫ ιO n = ιE n := fun _ ↦ rfl
    have hg_ι : ∀ n, gOE n ≫ ιE (n + 1) = ιO n := fun n ↦ by
      apply hom_ext
      change r_map n ≫ 𝟙 (A (n + 1)).toSSet ≫ (A (n + 1)).ι = (A n).ι
      rw [Category.id_comp]
      exact SSet.Subcomplex.homOfLE_ι _
    have hcO := isColimitOddSkeletonCocone f (fun n ↦ gOE n ≫ fEO (n + 1))
      (fun _ ↦ Category.comp_id _) ιO (fun _ ↦ rfl)
      (hw := fun n ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (Category.assoc _ _ _).trans
          ((congr_arg (gOE n ≫ ·) (hf_ι (n + 1))).trans
            ((hg_ι n).trans (Category.comp_id _).symm)))
    have hc_interleave := interleaveIsColimit fEO gOE ιE ιO hf_ι hg_ι hcO
    let eBot : E 0 ≅ X :=
      { hom := Hom.mk (X := E 0) (Y := X) e_sset.inv fun d z hz ↦ by
          have hz' : (X.strat.map e_sset.hom).Mem z := hz
          rcases (SSet.Stratification.mem_map_iff e_sset.hom X.strat z).mp hz' with
            ⟨_, hdeg | ⟨x, hx, hxz⟩⟩
          · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg _)
          · have hinv : e_sset.inv.app (op ⦋d⦌) z = x := by
              rw [← hxz, ← NatTrans.comp_app_apply, e_sset.hom_inv_id]
              rfl
            change X.IsMarked (e_sset.inv.app (op ⦋d⦌) z)
            rwa [hinv]
        inv := Hom.mk (X := X) (Y := E 0) e_sset.hom fun d x hx ↦
          (SSet.Stratification.mem_map_iff e_sset.hom X.strat _).mpr
            ⟨X.strat.pos_of_mem hx, Or.inr ⟨x, hx, rfl⟩⟩
        hom_inv_id := hom_ext e_sset.inv_hom_id
        inv_hom_id := hom_ext e_sset.hom_inv_id }
    let tc : W.TransfiniteCompositionOfShape ℕ f :=
      { F := Functor.ofSequence (interleaveStep fEO gOE)
        isoBot := eBot
        incl := NatTrans.ofSequence
          (F := Functor.ofSequence (interleaveStep fEO gOE))
          (G := (Functor.const ℕ).obj Y) (interleaveApp ιE ιO) fun k ↦ by
            rw [Functor.ofSequence_map_homOfLE_succ]
            exact (interleaveStep_comp_app hf_ι hg_ι k).trans (Category.comp_id _).symm
        isColimit := hc_interleave
        fac := hom_ext ((congr_arg (e_sset.hom ≫ ·) (Category.id_comp (A 0).ι)).trans he_fac)
        map_mem := fun k _ ↦ by
          change W ((Functor.ofSequence (interleaveStep fEO gOE)).map
            (homOfLE (Nat.le_add_right k 1)))
          rw [Functor.ofSequence_map_homOfLE_succ]
          exact interleaveStep_mem W hfEO_mem hgOE_mem k }
    have hmem_tc : MorphismProperty.transfiniteCompositions.{u} W f :=
      MorphismProperty.transfiniteCompositionsOfShape_le_transfiniteCompositions W
        (Shrink.{u} ℕ) _ (tc.ofOrderIso (orderIsoShrink.{u} ℕ).symm).mem
    exact MorphismProperty.le_retracts _ _ hmem_tc

end PaperLib.StratSSet

end Monomorphisms
