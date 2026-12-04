module

public import PaperLib.Topology.MetricSpace.BoundedMetricCombinators
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# The Symmetric Monoidal Closed Category of 1-Bounded Complete Metric Spaces

Develops the supremum-metric space of non-expansive maps between 1-bounded metric spaces
(`Metric.BoundedNonExpansiveMap`) together with the concrete category
`CategoryTheory.BoundedCompleteMetricCat` of nonempty 1-bounded complete metric spaces and
non-expansive maps.

We establish terminal objects, binary products, binary coproducts, discrete objects with their
universal property for nonempty types, and the symmetric monoidal closed structure on
`BoundedCompleteMetricCat` (with tensor unit `PUnit`, tensor product `BoundedTensor`, and
internal hom `BoundedNonExpansiveMap`). All results are proved under standard Lean axioms.

## Main declarations

- `Metric.BoundedNonExpansiveMap`: 1-bounded complete metric space of non-expansive maps under the
  supremum metric, with evaluation maps `evalMap`/`evalMapSwap` and currying equivalence
  `curryEquiv`.
- `CategoryTheory.BoundedCompleteMetricCat`: concrete category of nonempty 1-bounded complete
  metric spaces and non-expansive maps, with terminal object (`isTerminalUnit`), binary products
  (`isLimitProdBinaryFan`), binary coproducts (`isColimitCoprodBinaryCofan`), discrete objects
  (`discreteObj`, `discreteLift`), `MonoidalCategory`, `SymmetricCategory`, and `MonoidalClosed`
  instances.
-/

public section

open CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology MonoidalCategory

universe u v w

namespace Metric

/-! ### Space of Non-Expansive Maps with the Supremum Metric -/

section BoundedNonExpansiveMap

/-- Non-expansive maps between 1-bounded metric spaces, equipped with the supremum metric. -/
structure BoundedNonExpansiveMap (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [IsOneBoundedMetric X] [IsOneBoundedMetric Y]
    extends NonExpansiveMap X Y

namespace BoundedNonExpansiveMap

/-- Identity map in `BoundedNonExpansiveMap X X`. -/
def id (X : Type u) [MetricSpace X] [IsOneBoundedMetric X] : BoundedNonExpansiveMap X X :=
  ⟨NonExpansiveMap.id X⟩

/-- Constant map in `BoundedNonExpansiveMap X Y`. -/
def const (X : Type u) {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (y : Y) :
    BoundedNonExpansiveMap X Y :=
  ⟨NonExpansiveMap.const X y⟩

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [IsOneBoundedMetric X] [IsOneBoundedMetric Y] [IsOneBoundedMetric Z]

instance instFunLike : FunLike (BoundedNonExpansiveMap X Y) X Y where
  coe f := f.toNonExpansiveMap
  coe_injective := by
    intro f g h
    cases f; cases g
    congr 1
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : BoundedNonExpansiveMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toNonExpansiveMap (f : BoundedNonExpansiveMap X Y) (x : X) :
    f.toNonExpansiveMap x = f x := by rfl

@[simp, grind =]
theorem coe_mk (f : NonExpansiveMap X Y) (x : X) :
    (BoundedNonExpansiveMap.mk f : BoundedNonExpansiveMap X Y) x = f x := by rfl

/-- The underlying map is 1-Lipschitz. -/
theorem lipschitzWith (f : BoundedNonExpansiveMap X Y) : LipschitzWith 1 f :=
  f.toNonExpansiveMap.lipschitzWith

/-- Real-distance non-expansiveness bound. -/
theorem dist_le (f : BoundedNonExpansiveMap X Y) (x y : X) :
    dist (f x) (f y) ≤ dist x y :=
  f.toNonExpansiveMap.dist_le x y

@[simp, grind =]
theorem id_apply (x : X) : id X x = x := by rfl

@[simp, grind =]
theorem const_apply (y : Y) (x : X) : const X y x = y := by rfl

/-- Composition in `BoundedNonExpansiveMap`. -/
def comp (g : BoundedNonExpansiveMap Y Z) (f : BoundedNonExpansiveMap X Y) :
    BoundedNonExpansiveMap X Z :=
  ⟨g.toNonExpansiveMap.comp f.toNonExpansiveMap⟩

@[simp, grind =]
theorem comp_apply (g : BoundedNonExpansiveMap Y Z) (f : BoundedNonExpansiveMap X Y) (x : X) :
    g.comp f x = g (f x) := by rfl

instance instNonempty [Nonempty Y] : Nonempty (BoundedNonExpansiveMap X Y) :=
  ⟨const X (Classical.arbitrary Y)⟩

private theorem bddAbove_dist_range (f g : BoundedNonExpansiveMap X Y) :
    BddAbove (Set.range fun x : X ↦ dist (f x) (g x)) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact IsOneBoundedMetric.dist_le_one (f x) (g x)⟩

noncomputable instance instMetricSpace : MetricSpace (BoundedNonExpansiveMap X Y) where
  dist f g := ⨆ x : X, dist (f x) (g x)
  dist_self f := by
    classical
    by_cases hX : Nonempty X
    · simp [ciSup_const]
    · simp [iSup, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hX)]
  dist_comm f g := by
    simp_rw [dist_comm (f _)]
  dist_triangle f g h := by
    classical
    by_cases hX : Nonempty X
    · refine ciSup_le fun x ↦ (dist_triangle (f x) (g x) (h x)).trans ?_
      exact add_le_add (le_ciSup (bddAbove_dist_range f g) x)
        (le_ciSup (bddAbove_dist_range g h) x)
    · simp [iSup, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hX)]
  eq_of_dist_eq_zero {f g} hfg := by
    ext x
    have hle : dist (f x) (g x) ≤ 0 := hfg ▸ le_ciSup (bddAbove_dist_range f g) x
    exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)

/-- Supremum formula for the metric on `BoundedNonExpansiveMap X Y`. -/
theorem dist_eq_iSup (f g : BoundedNonExpansiveMap X Y) :
    dist f g = ⨆ x : X, dist (f x) (g x) := by rfl

/-- Pointwise distance is bounded by the supremum distance. -/
theorem dist_apply_le_dist (f g : BoundedNonExpansiveMap X Y) (x : X) :
    dist (f x) (g x) ≤ dist f g :=
  le_ciSup (bddAbove_dist_range f g) x

/-- Characterization of upper bounds on the supremum distance. -/
theorem dist_le_iff {f g : BoundedNonExpansiveMap X Y} {r : ℝ} (hr : 0 ≤ r) :
    dist f g ≤ r ↔ ∀ x : X, dist (f x) (g x) ≤ r := by
  classical
  constructor
  · intro h x; exact (dist_apply_le_dist f g x).trans h
  · intro h
    by_cases hX : Nonempty X
    · exact ciSup_le h
    · simpa [dist_eq_iSup, iSup, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hX)] using hr

instance instIsOneBoundedMetric : IsOneBoundedMetric (BoundedNonExpansiveMap X Y) where
  dist_le_one f g := (dist_le_iff zero_le_one).mpr fun x ↦
    IsOneBoundedMetric.dist_le_one (f x) (g x)

instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (BoundedNonExpansiveMap X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : X, CauchySeq (fun n ↦ u n x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn ↦ (dist_apply_le_dist (u m) (u n) x).trans_lt (hN m hm n hn)⟩
  have hlim : ∀ x : X, ∃ y : Y, Tendsto (fun n ↦ u n x) atTop (𝓝 y) := fun x ↦
    cauchySeq_tendsto_of_complete (hpt x)
  let gFun : X → Y := fun x ↦ (hlim x).choose
  have hg_tendsto : ∀ x : X, Tendsto (fun n ↦ u n x) atTop (𝓝 (gFun x)) :=
    fun x ↦ (hlim x).choose_spec
  let g : BoundedNonExpansiveMap X Y :=
    ⟨NonExpansiveMap.ofDistLe gFun fun x y ↦ by
      have ht : Tendsto (fun n ↦ dist (u n x) (u n y)) atTop (𝓝 (dist (gFun x) (gFun y))) :=
        (hg_tendsto x).dist (hg_tendsto y)
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ (u n).dist_le x y)⟩
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : dist (u n) g ≤ ε / 2 := (dist_le_iff (half_pos hε).le).mpr fun x ↦ by
    have ht : Tendsto (fun m ↦ dist (u n x) (u m x)) atTop (𝓝 (dist (u n x) (gFun x))) :=
      tendsto_const_nhds.dist (hg_tendsto x)
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact (dist_apply_le_dist (u n) (u m) x).trans (hN n hn m hm).le
  linarith

/-- Evaluation map `BoundedTensor (BoundedNonExpansiveMap X Y) X → Y`. -/
noncomputable def evalMap : NonExpansiveMap (BoundedTensor (BoundedNonExpansiveMap X Y) X) Y :=
  NonExpansiveMap.ofDistLe (fun p ↦ p.fst p.snd) fun p q ↦ by
    rw [BoundedTensor.dist_eq]
    refine le_min ?_ (IsOneBoundedMetric.dist_le_one _ _)
    exact (dist_triangle (p.fst p.snd) (q.fst p.snd) (q.fst q.snd)).trans
      (add_le_add (dist_apply_le_dist p.fst q.fst p.snd) (q.fst.dist_le p.snd q.snd))

@[simp, grind =]
theorem evalMap_apply (p : BoundedTensor (BoundedNonExpansiveMap X Y) X) :
    evalMap p = p.fst p.snd := by rfl

/-- Swapped evaluation map `BoundedTensor X (BoundedNonExpansiveMap X Y) → Y`. -/
noncomputable def evalMapSwap : NonExpansiveMap (BoundedTensor X (BoundedNonExpansiveMap X Y)) Y :=
  NonExpansiveMap.ofDistLe (fun p ↦ p.snd p.fst) fun p q ↦ by
    rw [BoundedTensor.dist_eq]
    refine le_min ?_ (IsOneBoundedMetric.dist_le_one _ _)
    exact (dist_triangle (p.snd p.fst) (p.snd q.fst) (q.snd q.fst)).trans
      (add_le_add (p.snd.dist_le p.fst q.fst) (dist_apply_le_dist p.snd q.snd q.fst))

@[simp, grind =]
theorem evalMapSwap_apply (p : BoundedTensor X (BoundedNonExpansiveMap X Y)) :
    evalMapSwap p = p.snd p.fst := by rfl

/-- Currying a non-expansive map out of `BoundedTensor X Y`. -/
noncomputable def curryMap (f : NonExpansiveMap (BoundedTensor X Y) Z) :
    NonExpansiveMap X (BoundedNonExpansiveMap Y Z) :=
  NonExpansiveMap.ofDistLe
    (fun x ↦ ⟨NonExpansiveMap.ofDistLe (fun y ↦ f ⟨x, y⟩) fun y y' ↦ by
      have h := f.dist_le ⟨x, y⟩ ⟨x, y'⟩
      simp only [BoundedTensor.dist_eq, dist_self, zero_add] at h
      exact h.trans (min_le_left _ _)⟩)
    fun x x' ↦ (dist_le_iff dist_nonneg).mpr fun y ↦ by
      have h := f.dist_le ⟨x, y⟩ ⟨x', y⟩
      simp only [BoundedTensor.dist_eq, dist_self, add_zero] at h
      exact h.trans (min_le_left _ _)

omit [IsOneBoundedMetric X] in
@[simp, grind =]
theorem curryMap_apply (f : NonExpansiveMap (BoundedTensor X Y) Z) (x : X) (y : Y) :
    curryMap f x y = f ⟨x, y⟩ := by rfl

/-- Uncurrying a non-expansive map into `BoundedNonExpansiveMap Y Z`. -/
noncomputable def uncurryMap (g : NonExpansiveMap X (BoundedNonExpansiveMap Y Z)) :
    NonExpansiveMap (BoundedTensor X Y) Z :=
  NonExpansiveMap.ofDistLe (fun p ↦ g p.fst p.snd) fun p q ↦ by
    rw [BoundedTensor.dist_eq]
    refine le_min ?_ (IsOneBoundedMetric.dist_le_one _ _)
    exact (dist_triangle (g p.fst p.snd) (g q.fst p.snd) (g q.fst q.snd)).trans
      (add_le_add ((dist_apply_le_dist (g p.fst) (g q.fst) p.snd).trans (g.dist_le p.fst q.fst))
        ((g q.fst).dist_le p.snd q.snd))

omit [IsOneBoundedMetric X] in
@[simp, grind =]
theorem uncurryMap_apply (g : NonExpansiveMap X (BoundedNonExpansiveMap Y Z))
    (p : BoundedTensor X Y) : uncurryMap g p = g p.fst p.snd := by rfl

/-- Currying equivalence for non-expansive maps on `BoundedTensor`. -/
noncomputable def curryEquiv :
    NonExpansiveMap (BoundedTensor X Y) Z ≃ NonExpansiveMap X (BoundedNonExpansiveMap Y Z) where
  toFun := curryMap
  invFun := uncurryMap
  left_inv _ := NonExpansiveMap.ext fun _ ↦ rfl
  right_inv _ := NonExpansiveMap.ext fun _ ↦ BoundedNonExpansiveMap.ext fun _ ↦ rfl

omit [IsOneBoundedMetric X] in
@[simp, grind =]
theorem curryEquiv_apply (f : NonExpansiveMap (BoundedTensor X Y) Z) (x : X) (y : Y) :
    curryEquiv f x y = f ⟨x, y⟩ := by rfl

omit [IsOneBoundedMetric X] in
@[simp, grind =]
theorem curryEquiv_symm_apply (g : NonExpansiveMap X (BoundedNonExpansiveMap Y Z))
    (p : BoundedTensor X Y) : curryEquiv.symm g p = g p.fst p.snd := by rfl

end BoundedNonExpansiveMap

end BoundedNonExpansiveMap

end Metric

/-! ### The Category `BoundedCompleteMetricCat` -/

namespace CategoryTheory

open Metric

/-- Bundled object in the category of nonempty 1-bounded complete metric spaces and
non-expansive maps. -/
structure BoundedCompleteMetricCat : Type (u + 1) where
  /-- Construct a bundled object from a nonempty 1-bounded complete metric space. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  [str : MetricSpace carrier]
  [oneBounded : IsOneBoundedMetric carrier]
  [complete : CompleteSpace carrier]
  [nonempty : Nonempty carrier]

attribute [instance] BoundedCompleteMetricCat.str BoundedCompleteMetricCat.oneBounded
  BoundedCompleteMetricCat.complete BoundedCompleteMetricCat.nonempty

namespace BoundedCompleteMetricCat

instance : CoeSort BoundedCompleteMetricCat.{u} (Type u) := ⟨carrier⟩

/-- Morphism in `BoundedCompleteMetricCat`, wrapping a `Metric.NonExpansiveMap`. -/
@[ext]
structure Hom (X Y : BoundedCompleteMetricCat.{u}) where
  /-- The underlying non-expansive map. -/
  hom' : NonExpansiveMap X Y

instance : LargeCategory.{u} BoundedCompleteMetricCat.{u} where
  Hom := Hom
  id X := ⟨NonExpansiveMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (NonExpansiveMap.id_comp _)
  comp_id _ := Hom.ext (NonExpansiveMap.comp_id _)
  assoc _ _ _ := Hom.ext (NonExpansiveMap.comp_assoc _ _ _).symm

instance : ConcreteCategory BoundedCompleteMetricCat.{u} (fun X Y ↦ NonExpansiveMap X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Recover the underlying `Metric.NonExpansiveMap` of a morphism. -/
abbrev Hom.hom {X Y : BoundedCompleteMetricCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := BoundedCompleteMetricCat) f

/-- Lift a `Metric.NonExpansiveMap` to a morphism in `BoundedCompleteMetricCat`. -/
abbrev ofHom {X Y : Type u} [MetricSpace X] [IsOneBoundedMetric X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [IsOneBoundedMetric Y] [CompleteSpace Y] [Nonempty Y]
    (f : NonExpansiveMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom f

@[simp]
theorem coe_of (X : Type u) [MetricSpace X] [IsOneBoundedMetric X]
    [CompleteSpace X] [Nonempty X] : (of X : Type u) = X := by rfl

theorem hom_ofHom {X Y : Type u} [MetricSpace X] [IsOneBoundedMetric X]
    [CompleteSpace X] [Nonempty X] [MetricSpace Y] [IsOneBoundedMetric Y]
    [CompleteSpace Y] [Nonempty Y] (f : NonExpansiveMap X Y) :
    (ofHom f).hom = f := by rfl

theorem id_apply {X : BoundedCompleteMetricCat.{u}} (x : X) : (𝟙 X : X ⟶ X) x = x := by rfl

theorem comp_apply {X Y Z : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by rfl

@[ext]
theorem hom_ext {X Y : BoundedCompleteMetricCat.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) :
    f = g :=
  Hom.ext (NonExpansiveMap.ext h)

/-- Every morphism in `BoundedCompleteMetricCat` is non-expansive. -/
theorem hom_nonExpansive {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) (x y : X) :
    dist (f x) (f y) ≤ dist x y :=
  f.hom'.dist_le x y

instance : Inhabited BoundedCompleteMetricCat.{u} := ⟨of PUnit.{u + 1}⟩

/-! #### Terminal Object -/

/-- The one-point terminal object `PUnit` in `BoundedCompleteMetricCat`. -/
@[reducible, expose]
def unit : BoundedCompleteMetricCat.{u} := of PUnit.{u + 1}

theorem unit_def : unit.{u} = of PUnit.{u + 1} := by rfl

/-- Unique morphism from any object into `unit`. -/
def toUnit (X : BoundedCompleteMetricCat.{u}) : X ⟶ unit :=
  ⟨NonExpansiveMap.const X PUnit.unit⟩

@[simp, grind =]
theorem toUnit_apply (X : BoundedCompleteMetricCat.{u}) (x : X) :
    toUnit X x = PUnit.unit := by rfl

/-- `unit` is a terminal object in `BoundedCompleteMetricCat`. -/
@[expose]
def isTerminalUnit : IsTerminal unit.{u} :=
  IsTerminal.ofUniqueHom (fun X ↦ toUnit X) fun _ _ ↦ hom_ext fun _ ↦ Subsingleton.elim _ _

/-! #### Binary Products -/

/-- Binary product object with the supremum (`max`) metric. -/
@[reducible, expose]
def prodObj (X Y : BoundedCompleteMetricCat.{u}) : BoundedCompleteMetricCat.{u} :=
  of (X × Y)

theorem prodObj_def (X Y : BoundedCompleteMetricCat.{u}) : prodObj X Y = of (X × Y) := by rfl

/-- First projection from `prodObj X Y`. -/
def prodFst (X Y : BoundedCompleteMetricCat.{u}) : prodObj X Y ⟶ X :=
  ⟨NonExpansiveMap.ofDistLe _root_.Prod.fst fun p q ↦ by
    rw [Prod.dist_eq]; exact le_max_left _ _⟩

@[simp, grind =]
theorem prodFst_apply {X Y : BoundedCompleteMetricCat.{u}} (p : prodObj X Y) :
    prodFst X Y p = p.1 := by rfl

/-- Second projection from `prodObj X Y`. -/
def prodSnd (X Y : BoundedCompleteMetricCat.{u}) : prodObj X Y ⟶ Y :=
  ⟨NonExpansiveMap.ofDistLe _root_.Prod.snd fun p q ↦ by
    rw [Prod.dist_eq]; exact le_max_right _ _⟩

@[simp, grind =]
theorem prodSnd_apply {X Y : BoundedCompleteMetricCat.{u}} (p : prodObj X Y) :
    prodSnd X Y p = p.2 := by rfl

/-- Universal pairing into `prodObj X Y`. -/
def prodLift {W X Y : BoundedCompleteMetricCat.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    W ⟶ prodObj X Y :=
  ⟨NonExpansiveMap.ofDistLe (fun w ↦ (f w, g w)) fun w w' ↦ by
    change max (dist (f w) (f w')) (dist (g w) (g w')) ≤ dist w w'
    exact max_le (hom_nonExpansive f w w') (hom_nonExpansive g w w')⟩

@[simp, grind =]
theorem prodLift_apply {W X Y : BoundedCompleteMetricCat.{u}} (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    prodLift f g w = (f w, g w) := by rfl

/-- Binary product fan for `X` and `Y`. -/
@[reducible, expose]
def prodBinaryFan (X Y : BoundedCompleteMetricCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (prodFst X Y) (prodSnd X Y)

@[simp]
theorem prodBinaryFan_pt (X Y : BoundedCompleteMetricCat.{u}) :
    (prodBinaryFan X Y).pt = prodObj X Y := by rfl

@[simp]
theorem prodBinaryFan_fst (X Y : BoundedCompleteMetricCat.{u}) :
    (prodBinaryFan X Y).fst = prodFst X Y := by rfl

@[simp]
theorem prodBinaryFan_snd (X Y : BoundedCompleteMetricCat.{u}) :
    (prodBinaryFan X Y).snd = prodSnd X Y := by rfl

/-- `prodBinaryFan X Y` is a limit cone. -/
@[expose]
def isLimitProdBinaryFan (X Y : BoundedCompleteMetricCat.{u}) :
    IsLimit (prodBinaryFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g)
    (fun _ _ ↦ hom_ext fun _ ↦ by
      rw [comp_apply, prodBinaryFan_fst, prodFst_apply, prodLift_apply])
    (fun _ _ ↦ hom_ext fun _ ↦ by
      rw [comp_apply, prodBinaryFan_snd, prodSnd_apply, prodLift_apply])
    (fun _ _ _ hm1 hm2 ↦ hom_ext fun w ↦ Prod.ext
      (by
        have h1 := congrArg (fun k : _ ⟶ X ↦ k w) hm1
        rw [comp_apply, prodBinaryFan_fst, prodFst_apply] at h1
        rw [prodLift_apply]; exact h1)
      (by
        have h2 := congrArg (fun k : _ ⟶ Y ↦ k w) hm2
        rw [comp_apply, prodBinaryFan_snd, prodSnd_apply] at h2
        rw [prodLift_apply]; exact h2))

/-! #### Binary Coproducts -/

/-- Binary coproduct object with the 1-separated coproduct metric. -/
@[reducible, expose]
def coprodObj (X Y : BoundedCompleteMetricCat.{u}) : BoundedCompleteMetricCat.{u} :=
  of (BoundedCoprod X Y)

theorem coprodObj_def (X Y : BoundedCompleteMetricCat.{u}) :
    coprodObj X Y = of (BoundedCoprod X Y) := by rfl

/-- Left coproduct injection. -/
def coprodInl (X Y : BoundedCompleteMetricCat.{u}) : X ⟶ coprodObj X Y :=
  ⟨BoundedCoprod.inlMap X Y⟩

@[simp, grind =]
theorem coprodInl_apply {X Y : BoundedCompleteMetricCat.{u}} (x : X) :
    coprodInl X Y x = BoundedCoprod.inl x := by rfl

/-- Right coproduct injection. -/
def coprodInr (X Y : BoundedCompleteMetricCat.{u}) : Y ⟶ coprodObj X Y :=
  ⟨BoundedCoprod.inrMap X Y⟩

@[simp, grind =]
theorem coprodInr_apply {X Y : BoundedCompleteMetricCat.{u}} (y : Y) :
    coprodInr X Y y = BoundedCoprod.inr y := by rfl

/-- Universal copairing out of `coprodObj X Y`. -/
def coprodDesc {X Y Z : BoundedCompleteMetricCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    coprodObj X Y ⟶ Z :=
  ⟨BoundedCoprod.elimMap f.hom' g.hom'⟩

@[simp, grind =]
theorem coprodDesc_inl {X Y Z : BoundedCompleteMetricCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (x : X) :
    coprodDesc f g (BoundedCoprod.inl x) = f x := by rfl

@[simp, grind =]
theorem coprodDesc_inr {X Y Z : BoundedCompleteMetricCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (y : Y) :
    coprodDesc f g (BoundedCoprod.inr y) = g y := by rfl

/-- Binary coproduct cofan for `X` and `Y`. -/
@[reducible, expose]
def coprodBinaryCofan (X Y : BoundedCompleteMetricCat.{u}) : BinaryCofan X Y :=
  BinaryCofan.mk (coprodInl X Y) (coprodInr X Y)

@[simp]
theorem coprodBinaryCofan_pt (X Y : BoundedCompleteMetricCat.{u}) :
    (coprodBinaryCofan X Y).pt = coprodObj X Y := by rfl

@[simp]
theorem coprodBinaryCofan_inl (X Y : BoundedCompleteMetricCat.{u}) :
    (coprodBinaryCofan X Y).inl = coprodInl X Y := by rfl

@[simp]
theorem coprodBinaryCofan_inr (X Y : BoundedCompleteMetricCat.{u}) :
    (coprodBinaryCofan X Y).inr = coprodInr X Y := by rfl

/-- `coprodBinaryCofan X Y` is a colimit cocone. -/
@[expose]
def isColimitCoprodBinaryCofan (X Y : BoundedCompleteMetricCat.{u}) :
    IsColimit (coprodBinaryCofan X Y) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ coprodDesc f g)
    (fun _ _ ↦ hom_ext fun _ ↦ by
      rw [comp_apply, coprodBinaryCofan_inl, coprodInl_apply, coprodDesc_inl])
    (fun _ _ ↦ hom_ext fun _ ↦ by
      rw [comp_apply, coprodBinaryCofan_inr, coprodInr_apply, coprodDesc_inr])
    (fun _ _ _ hm1 hm2 ↦ hom_ext fun p ↦ BoundedCoprod.ind
      (fun x ↦ by
        have h1 := congrArg (fun k : X ⟶ _ ↦ k x) hm1
        rw [comp_apply, coprodBinaryCofan_inl, coprodInl_apply] at h1
        rw [coprodDesc_inl]; exact h1)
      (fun y ↦ by
        have h2 := congrArg (fun k : Y ⟶ _ ↦ k y) hm2
        rw [comp_apply, coprodBinaryCofan_inr, coprodInr_apply] at h2
        rw [coprodDesc_inr]; exact h2) p)

/-! #### Tensor Product and Internal Hom -/

/-- Tensor product object in `BoundedCompleteMetricCat`. -/
@[reducible, expose]
def tensorObj (X Y : BoundedCompleteMetricCat.{u}) : BoundedCompleteMetricCat.{u} :=
  of (BoundedTensor X Y)

theorem tensorObj_def (X Y : BoundedCompleteMetricCat.{u}) :
    tensorObj X Y = of (BoundedTensor X Y) := by rfl

/-- Tensor product of morphisms in `BoundedCompleteMetricCat`. -/
@[expose]
def tensorHom {X₁ Y₁ X₂ Y₂ : BoundedCompleteMetricCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  ⟨BoundedTensor.map f.hom' g.hom'⟩

@[simp, grind =]
theorem tensorHom_apply {X₁ Y₁ X₂ Y₂ : BoundedCompleteMetricCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : tensorObj X₁ X₂) : tensorHom f g p = ⟨f p.fst, g p.snd⟩ := by rfl

/-- Curried tensor bifunctor `BoundedCompleteMetricCat ⥤ BoundedCompleteMetricCat ⥤ _`. -/
@[reducible, expose]
def tensorBifunctor :
    BoundedCompleteMetricCat.{u} ⥤
      BoundedCompleteMetricCat.{u} ⥤ BoundedCompleteMetricCat.{u} where
  obj X :=
    { obj := fun Y ↦ tensorObj X Y
      map := fun g ↦ tensorHom (𝟙 X) g
      map_id := fun _ ↦ hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ hom_ext fun _ ↦ rfl }
  map f :=
    { app := fun Y ↦ tensorHom f (𝟙 Y)
      naturality := fun _ _ _ ↦ hom_ext fun _ ↦ rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ hom_ext fun _ ↦ rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ hom_ext fun _ ↦ rfl)

@[simp]
theorem tensorBifunctor_obj_obj (X Y : BoundedCompleteMetricCat.{u}) :
    (tensorBifunctor.obj X).obj Y = tensorObj X Y := by rfl

@[simp]
theorem tensorBifunctor_obj_map (X : BoundedCompleteMetricCat.{u})
    {Y Z : BoundedCompleteMetricCat.{u}} (g : Y ⟶ Z) :
    (tensorBifunctor.obj X).map g = tensorHom (𝟙 X) g := by rfl

@[simp]
theorem tensorBifunctor_map_app {X X' : BoundedCompleteMetricCat.{u}} (f : X ⟶ X')
    (Y : BoundedCompleteMetricCat.{u}) :
    (tensorBifunctor.map f).app Y = tensorHom f (𝟙 Y) := by rfl

/-- Internal hom object `BoundedNonExpansiveMap X Y`. -/
@[reducible, expose]
noncomputable def ihomObj (X Y : BoundedCompleteMetricCat.{u}) : BoundedCompleteMetricCat.{u} :=
  of (BoundedNonExpansiveMap X Y)

theorem ihomObj_def (X Y : BoundedCompleteMetricCat.{u}) :
    ihomObj X Y = of (BoundedNonExpansiveMap X Y) := by rfl

/-- Covariant functorial action on internal homs by postcomposition. -/
@[expose]
noncomputable def ihomMap (X : BoundedCompleteMetricCat.{u})
    {Y Z : BoundedCompleteMetricCat.{u}} (g : Y ⟶ Z) :
    ihomObj X Y ⟶ ihomObj X Z :=
  ⟨NonExpansiveMap.ofDistLe (fun f ↦ ⟨g.hom'.comp f.toNonExpansiveMap⟩) fun f₁ f₂ ↦
    (BoundedNonExpansiveMap.dist_le_iff dist_nonneg).mpr fun x ↦
      (hom_nonExpansive g (f₁ x) (f₂ x)).trans
        (BoundedNonExpansiveMap.dist_apply_le_dist f₁ f₂ x)⟩

@[simp, grind =]
theorem ihomMap_apply {X Y Z : BoundedCompleteMetricCat.{u}} (g : Y ⟶ Z)
    (f : ihomObj X Y) (x : X) : ihomMap X g f x = g (f x) := by rfl

/-- Internal hom functor `ihomObj X -`. -/
@[reducible, expose]
noncomputable def ihomFunctor (X : BoundedCompleteMetricCat.{u}) :
    BoundedCompleteMetricCat.{u} ⥤ BoundedCompleteMetricCat.{u} where
  obj Y := ihomObj X Y
  map g := ihomMap X g
  map_id _ := hom_ext fun _ ↦ BoundedNonExpansiveMap.ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ BoundedNonExpansiveMap.ext fun _ ↦ rfl

@[simp]
theorem ihomFunctor_obj (X Y : BoundedCompleteMetricCat.{u}) :
    (ihomFunctor X).obj Y = ihomObj X Y := by rfl

@[simp]
theorem ihomFunctor_map (X : BoundedCompleteMetricCat.{u}) {Y Z : BoundedCompleteMetricCat.{u}}
    (g : Y ⟶ Z) : (ihomFunctor X).map g = ihomMap X g := by rfl

/-! #### Symmetric Monoidal Closed Structure -/

private theorem min_min_add_one_left {a b c : ℝ} (hc : 0 ≤ c) :
    min (min (a + b) 1 + c) 1 = min (a + b + c) 1 := by
  by_cases hab : 1 ≤ a + b
  · rw [min_eq_right hab, min_eq_right (by linarith : 1 ≤ 1 + c),
      min_eq_right (by linarith : 1 ≤ a + b + c)]
  · rw [min_eq_left (le_of_not_ge hab)]

private theorem min_add_min_one_right {a b c : ℝ} (ha : 0 ≤ a) :
    min (a + min (b + c) 1) 1 = min (a + b + c) 1 := by
  by_cases hbc : 1 ≤ b + c
  · rw [min_eq_right hbc, min_eq_right (by linarith : 1 ≤ a + 1),
      min_eq_right (by linarith : 1 ≤ a + b + c)]
  · rw [min_eq_left (le_of_not_ge hbc), add_assoc]

instance instMonoidalCategoryStruct : MonoidalCategoryStruct BoundedCompleteMetricCat.{u} where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom f g := tensorHom f g
  tensorUnit := unit
  associator X Y Z :=
    { hom := ⟨NonExpansiveMap.ofDistLe (fun p ↦ ⟨p.fst.fst, ⟨p.fst.snd, p.snd⟩⟩) fun p q ↦ by
        change min (dist p.fst.fst q.fst.fst +
            min (dist p.fst.snd q.fst.snd + dist p.snd q.snd) 1) 1 ≤
          min (min (dist p.fst.fst q.fst.fst + dist p.fst.snd q.fst.snd) 1 + dist p.snd q.snd) 1
        rw [min_add_min_one_right dist_nonneg, min_min_add_one_left dist_nonneg]⟩
      inv := ⟨NonExpansiveMap.ofDistLe (fun p ↦ ⟨⟨p.fst, p.snd.fst⟩, p.snd.snd⟩) fun p q ↦ by
        change min (min (dist p.fst q.fst + dist p.snd.fst q.snd.fst) 1 +
            dist p.snd.snd q.snd.snd) 1 ≤
          min (dist p.fst q.fst + min (dist p.snd.fst q.snd.fst + dist p.snd.snd q.snd.snd) 1) 1
        rw [min_min_add_one_left dist_nonneg, min_add_min_one_right dist_nonneg]⟩
      hom_inv_id := hom_ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ rfl }
  leftUnitor X :=
    { hom := ⟨BoundedTensor.sndMap unit X⟩
      inv := ⟨NonExpansiveMap.ofDistLe (fun x ↦ ⟨PUnit.unit, x⟩) fun x y ↦ by
        change min (dist (PUnit.unit : PUnit.{u + 1}) PUnit.unit + dist x y) 1 ≤ dist x y
        simp only [dist_self, zero_add]
        exact min_le_left _ _⟩
      hom_inv_id := hom_ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ rfl }
  rightUnitor X :=
    { hom := ⟨BoundedTensor.fstMap X unit⟩
      inv := ⟨NonExpansiveMap.ofDistLe (fun x ↦ ⟨x, PUnit.unit⟩) fun x y ↦ by
        change min (dist x y + dist (PUnit.unit : PUnit.{u + 1}) PUnit.unit) 1 ≤ dist x y
        simp only [dist_self, add_zero]
        exact min_le_left _ _⟩
      hom_inv_id := hom_ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ rfl }

@[simp]
theorem tensorObj_eq (X Y : BoundedCompleteMetricCat.{u}) :
    (X ⊗ Y) = tensorObj X Y := by rfl

@[simp]
theorem tensorUnit_eq : (𝟙_ BoundedCompleteMetricCat.{u}) = unit := by rfl

@[simp]
theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : BoundedCompleteMetricCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) = tensorHom f g := by rfl

@[simp]
theorem whiskerLeft_eq (X : BoundedCompleteMetricCat.{u}) {Y Z : BoundedCompleteMetricCat.{u}}
    (g : Y ⟶ Z) : (X ◁ g) = tensorHom (𝟙 X) g := by rfl

@[simp]
theorem whiskerRight_eq {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y)
    (Z : BoundedCompleteMetricCat.{u}) : (f ▷ Z) = tensorHom f (𝟙 Z) := by rfl

instance instMonoidalCategory : MonoidalCategory BoundedCompleteMetricCat.{u} where
  tensorHom_def _ _ := hom_ext fun _ ↦ rfl
  id_tensorHom_id _ _ := hom_ext fun _ ↦ rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ ↦ rfl
  whiskerLeft_id _ _ := hom_ext fun _ ↦ rfl
  id_whiskerRight _ _ := hom_ext fun _ ↦ rfl
  associator_naturality _ _ _ := hom_ext fun _ ↦ rfl
  leftUnitor_naturality _ := hom_ext fun _ ↦ rfl
  rightUnitor_naturality _ := hom_ext fun _ ↦ rfl
  pentagon _ _ _ _ := hom_ext fun _ ↦ rfl
  triangle _ _ := hom_ext fun _ ↦ rfl

instance instSymmetricCategory : SymmetricCategory BoundedCompleteMetricCat.{u} where
  braiding X Y :=
    { hom := ⟨NonExpansiveMap.ofDistLe (fun p ↦ ⟨p.snd, p.fst⟩) fun p q ↦ by
        change min (dist p.snd q.snd + dist p.fst q.fst) 1 ≤
          min (dist p.fst q.fst + dist p.snd q.snd) 1
        rw [add_comm]⟩
      inv := ⟨NonExpansiveMap.ofDistLe (fun p ↦ ⟨p.snd, p.fst⟩) fun p q ↦ by
        change min (dist p.snd q.snd + dist p.fst q.fst) 1 ≤
          min (dist p.fst q.fst + dist p.snd q.snd) 1
        rw [add_comm]⟩
      hom_inv_id := hom_ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ rfl }
  braiding_naturality_left _ _ := hom_ext fun _ ↦ rfl
  braiding_naturality_right := by intro _ _ _ _; exact hom_ext fun _ ↦ rfl
  hexagon_forward _ _ _ := hom_ext fun _ ↦ rfl
  hexagon_reverse _ _ _ := hom_ext fun _ ↦ rfl
  symmetry _ _ := hom_ext fun _ ↦ rfl

@[simp]
theorem braiding_hom_apply {X Y : BoundedCompleteMetricCat.{u}}
    (p : (X ⊗ Y : BoundedCompleteMetricCat.{u})) :
    (β_ X Y).hom p = ⟨p.snd, p.fst⟩ := by rfl

/-- Evaluation morphism `X ⊗ ihomObj X Y ⟶ Y` (counit of the closed adjunction). -/
noncomputable def eval (X Y : BoundedCompleteMetricCat.{u}) : X ⊗ ihomObj X Y ⟶ Y :=
  ⟨BoundedNonExpansiveMap.evalMapSwap⟩

@[simp, grind =]
theorem eval_apply {X Y : BoundedCompleteMetricCat.{u}}
    (p : (X ⊗ ihomObj X Y : BoundedCompleteMetricCat.{u})) :
    eval X Y p = p.snd p.fst := by rfl

/-- Coevaluation morphism `Y ⟶ ihomObj X (X ⊗ Y)` (unit of the closed adjunction). -/
noncomputable def coeval (X Y : BoundedCompleteMetricCat.{u}) : Y ⟶ ihomObj X (X ⊗ Y) :=
  ⟨NonExpansiveMap.ofDistLe
    (fun y ↦ ⟨NonExpansiveMap.ofDistLe (fun x ↦ ⟨x, y⟩) fun x x' ↦ by
      change min (dist x x' + dist y y) 1 ≤ dist x x'
      simp only [dist_self, add_zero]
      exact min_le_left _ _⟩)
    fun y y' ↦ (BoundedNonExpansiveMap.dist_le_iff dist_nonneg).mpr fun x ↦ by
      change min (dist x x + dist y y') 1 ≤ dist y y'
      simp only [dist_self, zero_add]
      exact min_le_left _ _⟩

@[simp, grind =]
theorem coeval_apply {X Y : BoundedCompleteMetricCat.{u}} (y : Y) (x : X) :
    coeval X Y y x = ⟨x, y⟩ := by rfl

/-- Adjunction `tensorLeft X ⊣ ihomFunctor X` witnessing monoidal closedness. -/
noncomputable def tensorLeftAdjIhom (X : BoundedCompleteMetricCat.{u}) :
    MonoidalCategory.tensorLeft X ⊣ ihomFunctor X :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y ↦ coeval X Y
          naturality := fun _ _ _ ↦ hom_ext fun _ ↦ BoundedNonExpansiveMap.ext fun _ ↦ rfl }
      counit :=
        { app := fun Y ↦ eval X Y
          naturality := fun _ _ _ ↦ hom_ext fun _ ↦ rfl }
      left_triangle := by
        ext Y p
        rfl
      right_triangle := by
        ext Y f
        exact BoundedNonExpansiveMap.ext fun _ ↦ rfl }

@[simp]
theorem tensorLeftAdjIhom_unit_app (X Y : BoundedCompleteMetricCat.{u}) :
    (tensorLeftAdjIhom X).unit.app Y = coeval X Y := by rfl

@[simp]
theorem tensorLeftAdjIhom_counit_app (X Y : BoundedCompleteMetricCat.{u}) :
    (tensorLeftAdjIhom X).counit.app Y = eval X Y := by rfl

noncomputable instance instMonoidalClosed : MonoidalClosed BoundedCompleteMetricCat.{u} where
  closed X :=
    { rightAdj := ihomFunctor X
      adj := tensorLeftAdjIhom X }

@[simp]
theorem ihom_obj_eq (X Y : BoundedCompleteMetricCat.{u}) :
    (ihom X).obj Y = ihomObj X Y := by rfl

/-! #### Discrete Objects and Universality for Nonempty Types -/

/-- Discrete 1-bounded complete metric space object for any nonempty type `X`. -/
@[reducible, expose]
noncomputable def discreteObj (X : Type u) [Nonempty X] : BoundedCompleteMetricCat.{u} :=
  of (BoundedDiscrete X)

theorem discreteObj_def (X : Type u) [Nonempty X] :
    discreteObj X = of (BoundedDiscrete X) := by rfl

/-- Universal lift of any function `X → Y` from a nonempty type to a morphism
`discreteObj X ⟶ Y`. -/
noncomputable def discreteLift {X : Type u} [Nonempty X] {Y : BoundedCompleteMetricCat.{u}}
    (f : X → Y) : discreteObj X ⟶ Y :=
  ⟨BoundedDiscrete.nonExpansiveMap f⟩

@[simp, grind =]
theorem discreteLift_apply {X : Type u} [Nonempty X] {Y : BoundedCompleteMetricCat.{u}}
    (f : X → Y) (x : discreteObj X) : discreteLift f x = f x.val := by rfl

/-- Uniqueness of the universal morphism out of `discreteObj X`. -/
theorem discreteLift_unique {X : Type u} [Nonempty X] {Y : BoundedCompleteMetricCat.{u}}
    (f : X → Y) (g : discreteObj X ⟶ Y) (hg : ∀ x : X, g ⟨x⟩ = f x) :
    g = discreteLift f :=
  hom_ext fun ⟨x⟩ ↦ hg x

end BoundedCompleteMetricCat

end CategoryTheory
