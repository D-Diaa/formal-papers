module

public import PaperLib.Topology.UniformSpace.LowenSpace.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Lowen Continuity, Product Rectangles, `LFTSCat`, and Classical–Fuzzy Induction

This module develops fuzzy continuous maps (`PaperLib.Topology.LowenContinuous` and
`PaperLib.Topology.LowenContinuousMap`), initial and product Lowen topologies together with the
fuzzy rectangle decomposition of product fuzzy opens, the symmetric cartesian monoidal category
`PaperLib.Topology.LFTSCat` of stratified Lowen fuzzy topological spaces and categorical
exponentiability (`PaperLib.Topology.LowenSpace.IsExponentiable`), and the classical–fuzzy
adjunction pair (`PaperLib.Topology.LowenSpace.inducedFromTop`,
`PaperLib.Topology.WithInducedLowen`, `PaperLib.Topology.crispFuzzySet`, and
`PaperLib.Topology.LowenSpace.toTopologicalSpace`).

## Main definitions

- `PaperLib.Topology.LowenContinuous`, `PaperLib.Topology.LowenContinuousMap`,
  `PaperLib.Topology.LowenSpace.induced`, `PaperLib.Topology.instLowenSpaceProd`,
  `PaperLib.Topology.instLowenSpacePi`: fuzzy continuity, initial and product Lowen topologies, and
  slices.
- `PaperLib.Topology.LFTSCat`, `PaperLib.Topology.LowenSpace.IsExponentiable`: the symmetric
  cartesian monoidal category of Lowen fuzzy topological spaces and categorical exponentiability.
- `PaperLib.Topology.LowenSpace.inducedFromTop`, `PaperLib.Topology.WithInducedLowen`,
  `PaperLib.Topology.crispFuzzySet`, `PaperLib.Topology.LowenSpace.toTopologicalSpace`: the
  lower-semicontinuous Lowen functor from topological spaces and its coreflection back to
  topological spaces.

## Main results

- `PaperLib.Topology.isFuzzyOpen_prod_iff_exists_rectangles`,
  `PaperLib.Topology.FuzzyOpens.eq_biSup_rectangles`: fuzzy rectangle decomposition of product
  fuzzy open sets.
- `PaperLib.Topology.LowenSpace.inducedFromTop_eq_generateFrom`,
  `PaperLib.Topology.LowenSpace.toTopologicalSpace_inducedFromTop`: crisp-step generation and
  coreflection identity.

## References

- R. Lowen, *Fuzzy topological spaces and fuzzy compactness*, J. Math. Anal. Appl. 56 (1976),
  621--633, DOI `10.1016/0022-247x(76)90029-9`.
- R. Lowen, *Initial and final fuzzy topologies and the fuzzy Tychonoff theorem*, J. Math. Anal.
  Appl. 58 (1977), 11--21, DOI `10.1016/0022-247x(77)90223-2`.
- R. Lowen, *Approach Spaces*, Oxford Mathematical Monographs, Clarendon Press, Oxford, 1997,
  DOI `10.1093/oso/9780198500308.001.0001`.
- D. Hofmann, G. J. Seal, and W. Tholen, *Monoidal Topology*, Encyclopedia of Mathematics and its
  Applications 153, Cambridge University Press, 2014, DOI `10.1017/cbo9781107517288`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
-/

public section

namespace PaperLib.Topology

open CategoryTheory MonoidalCategory Limits

universe u v w

/-! ### Fuzzy continuity, bundled morphisms, initial/product topologies, and rectangles -/

/-- A function `f : X → Y` between Lowen fuzzy topological spaces is Lowen continuous if preimage
composition with `f` preserves fuzzy open subsets. -/
@[expose]
def LowenContinuous {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y] (f : X → Y) : Prop :=
  ∀ ⦃v : Y → unitInterval⦄, LowenSpace.IsFuzzyOpen v → LowenSpace.IsFuzzyOpen (v ∘ f)

lemma lowenContinuous_def {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y] (f : X → Y) :
    LowenContinuous f =
      ∀ ⦃v : Y → unitInterval⦄, LowenSpace.IsFuzzyOpen v → LowenSpace.IsFuzzyOpen (v ∘ f) := rfl

@[grind =] lemma lowenContinuous_iff {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y]
    (f : X → Y) : LowenContinuous f ↔
      ∀ ⦃v : Y → unitInterval⦄, LowenSpace.IsFuzzyOpen v → LowenSpace.IsFuzzyOpen (v ∘ f) := Iff.rfl

/-- The identity map on any Lowen fuzzy topological space is Lowen continuous. -/
lemma LowenContinuous.id {X : Type u} [LowenSpace X] : LowenContinuous (id : X → X) :=
  fun _ hv ↦ hv

lemma lowenContinuous_id' {X : Type u} [LowenSpace X] : LowenContinuous (fun x : X ↦ x) :=
  LowenContinuous.id

/-- Composition of Lowen continuous maps is Lowen continuous. -/
lemma LowenContinuous.comp {X : Type u} {Y : Type v} {Z : Type w}
    [LowenSpace X] [LowenSpace Y] [LowenSpace Z] {g : Y → Z} {f : X → Y}
    (hg : LowenContinuous g) (hf : LowenContinuous f) : LowenContinuous (g ∘ f) :=
  fun _ hw ↦ hf (hg hw)

/-- Every constant map between stratified Lowen fuzzy topological spaces is Lowen continuous. -/
lemma lowenContinuous_const {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y] {y : Y} :
    LowenContinuous (fun _ : X ↦ y) :=
  fun v _ ↦ LowenSpace.isFuzzyOpen_const (v y)

/-- Subbasis characterization of Lowen continuity into `LowenSpace.generateFrom g`. -/
theorem lowenContinuous_generateFrom_iff {X : Type u} {Y : Type v}
    [τX : LowenSpace X] {g : Set (Y → unitInterval)} {f : X → Y} :
    @LowenContinuous X Y τX (LowenSpace.generateFrom g) f ↔
      ∀ v ∈ g, @LowenSpace.IsFuzzyOpen X τX (v ∘ f) := by
  refine ⟨fun hf v hv ↦ hf (LowenSpace.mem_generateFrom_of_mem hv), fun hg v hv ↦ ?_⟩
  let τY' : LowenSpace Y :=
    { opens := {w | @LowenSpace.IsFuzzyOpen X τX (w ∘ f)}
      const_mem_opens := fun a ↦ LowenSpace.isFuzzyOpen_const a
      inf_mem_opens := fun hu₁ hu₂ ↦ hu₁.inf hu₂
      sSup_mem_opens := fun {S} hS ↦ by
        have hEq : sSup S ∘ f = ⨆ w : S, w.1 ∘ f := by
          funext x
          rw [Function.comp_apply, _root_.sSup_apply, _root_.iSup_apply]
          rfl
        change LowenSpace.IsFuzzyOpen (sSup S ∘ f)
        rw [hEq]
        exact LowenSpace.isFuzzyOpen_iSup fun w ↦ hS w.1 w.2 }
  exact hv τY' hg

/-- Monotonicity of `LowenContinuous`: refining the domain topology (`τX ≤ τX'`) and coarsening
the codomain topology (`τY' ≤ τY`) preserves continuity. -/
lemma LowenContinuous.mono {X : Type u} {Y : Type v}
    {τX τX' : LowenSpace X} {τY τY' : LowenSpace Y} {f : X → Y}
    (hf : @LowenContinuous X Y τX τY f) (hX : τX ≤ τX') (hY : τY' ≤ τY) :
    @LowenContinuous X Y τX' τY' f :=
  fun _ hv ↦ hX (hf (hY hv))

/-- Refining the domain Lowen topology preserves `LowenContinuous`. -/
lemma LowenContinuous.mono_dom {X : Type u} {Y : Type v}
    {τX τX' : LowenSpace X} [τY : LowenSpace Y] {f : X → Y}
    (hf : @LowenContinuous X Y τX τY f) (hX : τX ≤ τX') :
    @LowenContinuous X Y τX' τY f := hf.mono hX le_rfl

/-- Coarsening the codomain Lowen topology preserves `LowenContinuous`. -/
lemma LowenContinuous.mono_cod {X : Type u} {Y : Type v}
    [τX : LowenSpace X] {τY τY' : LowenSpace Y} {f : X → Y}
    (hf : @LowenContinuous X Y τX τY f) (hY : τY' ≤ τY) :
    @LowenContinuous X Y τX τY' f := hf.mono le_rfl hY

/-- Bundled Lowen continuous map between Lowen fuzzy topological spaces `X` and `Y`. -/
structure LowenContinuousMap (X : Type u) (Y : Type v) [LowenSpace X] [LowenSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Proof that `toFun` is Lowen continuous. -/
  lowenContinuous_toFun : LowenContinuous toFun

namespace LowenContinuousMap

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [LowenSpace X] [LowenSpace Y] [LowenSpace Z]

/-- Function coercion from `LowenContinuousMap X Y` to `X → Y`. -/
instance instDFunLike : DFunLike (LowenContinuousMap X Y) X (fun _ ↦ Y) where
  coe := LowenContinuousMap.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] lemma ext {f g : LowenContinuousMap X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma toFun_eq_coe (f : LowenContinuousMap X Y) : f.toFun = ⇑f := rfl

@[simp, grind =] lemma coe_mk (f : X → Y) (hf : LowenContinuous f) :
    ⇑(⟨f, hf⟩ : LowenContinuousMap X Y) = f := rfl

lemma lowenContinuous (f : LowenContinuousMap X Y) : LowenContinuous ⇑f := f.lowenContinuous_toFun

variable (X) in
/-- Identity bundled Lowen continuous map on `X`. -/
@[expose]
def id : LowenContinuousMap X X := ⟨_root_.id, LowenContinuous.id⟩

lemma id_def : LowenContinuousMap.id X = ⟨_root_.id, LowenContinuous.id⟩ := rfl

@[simp, grind =] lemma coe_id : ⇑(LowenContinuousMap.id X) = _root_.id := rfl

/-- Composition of bundled Lowen continuous maps. -/
@[expose]
def comp (g : LowenContinuousMap Y Z) (f : LowenContinuousMap X Y) : LowenContinuousMap X Z :=
  ⟨g.toFun ∘ f.toFun, g.lowenContinuous_toFun.comp f.lowenContinuous_toFun⟩

lemma comp_def (g : LowenContinuousMap Y Z) (f : LowenContinuousMap X Y) :
    g.comp f = ⟨g.toFun ∘ f.toFun, g.lowenContinuous_toFun.comp f.lowenContinuous_toFun⟩ := rfl

@[simp, grind =] lemma coe_comp (g : LowenContinuousMap Y Z) (f : LowenContinuousMap X Y) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

@[simp, grind =] lemma comp_id (f : LowenContinuousMap X Y) :
    f.comp (LowenContinuousMap.id X) = f := rfl

@[simp, grind =] lemma id_comp (f : LowenContinuousMap X Y) :
    (LowenContinuousMap.id Y).comp f = f := rfl

lemma comp_assoc {W : Type*} [LowenSpace W]
    (h : LowenContinuousMap Z W) (g : LowenContinuousMap Y Z) (f : LowenContinuousMap X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (X) in
/-- Constant bundled Lowen continuous map sending every point of `X` to `y`. -/
@[expose]
def const (y : Y) : LowenContinuousMap X Y := ⟨Function.const X y, lowenContinuous_const⟩

lemma const_def (y : Y) :
    LowenContinuousMap.const X y = ⟨Function.const X y, lowenContinuous_const⟩ := rfl

@[simp, grind =] lemma coe_const (y : Y) : ⇑(LowenContinuousMap.const X y) = Function.const X y :=
  rfl

end LowenContinuousMap

/-- Pullback of a bundled fuzzy open set `v` on `Y` along a `LowenContinuousMap` `f : X → Y`. -/
@[expose]
def FuzzyOpens.comp {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y]
    (v : FuzzyOpens Y) (f : LowenContinuousMap X Y) : FuzzyOpens X :=
  ⟨⇑v ∘ ⇑f, f.lowenContinuous v.isFuzzyOpen⟩

lemma FuzzyOpens.comp_def {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y]
    (v : FuzzyOpens Y) (f : LowenContinuousMap X Y) :
    v.comp f = ⟨⇑v ∘ ⇑f, f.lowenContinuous v.isFuzzyOpen⟩ := rfl

@[simp, grind =] lemma FuzzyOpens.comp_apply {X : Type u} {Y : Type v} [LowenSpace X] [LowenSpace Y]
    (v : FuzzyOpens Y) (f : LowenContinuousMap X Y) (x : X) : (v.comp f) x = v (f x) := rfl

namespace LowenSpace

/-- Initial (induced) Lowen fuzzy topology on `X` pulled back along `f : X → Y` from `τY`. -/
@[expose, instance_reducible]
def induced {X : Type u} {Y : Type v} (f : X → Y) (τY : LowenSpace Y) : LowenSpace X where
  opens := {u | ∃ v ∈ τY, v ∘ f = u}
  const_mem_opens a := ⟨Function.const Y a, τY.isFuzzyOpen_const a, rfl⟩
  inf_mem_opens := by
    rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    exact ⟨v₁ ⊓ v₂, τY.isFuzzyOpen_inf hv₁ hv₂, rfl⟩
  sSup_mem_opens := fun {S} hS ↦ by
    choose v hv hvf using fun u : S ↦ hS u.1 u.2
    refine ⟨⨆ u : S, v u, isFuzzyOpen_iSup (τ := τY) hv, funext fun x ↦ ?_⟩
    change (⨆ u : S, v u) (f x) = ⨆ u : S, u.1 x
    rw [_root_.iSup_apply]
    exact iSup_congr fun u ↦ congrFun (hvf u) x

lemma induced_def {X : Type u} {Y : Type v} (f : X → Y) (τY : LowenSpace Y) :
    (induced f τY : Set (X → unitInterval)) = (· ∘ f) '' (τY : Set (Y → unitInterval)) := rfl

@[grind =] lemma mem_induced_iff {X : Type u} {Y : Type v} {f : X → Y} {τY : LowenSpace Y}
    {u : X → unitInterval} : u ∈ induced f τY ↔ ∃ v ∈ τY, v ∘ f = u := Iff.rfl

/-- `LowenSpace.induced f τY` coincides with the Lowen topology generated by preimages `v ∘ f` of
`τY`-open fuzzy sets. -/
theorem induced_eq_generateFrom {X : Type u} {Y : Type v} (f : X → Y) (τY : LowenSpace Y) :
    induced f τY = generateFrom ((· ∘ f) '' (τY : Set (Y → unitInterval))) :=
  le_antisymm (subset_generateFrom _) (generateFrom_le_iff.mpr subset_rfl)

end LowenSpace

/-- `f : X → Y` is Lowen continuous from `LowenSpace.induced f τY` to `τY`. -/
lemma lowenContinuous_induced_dom {X : Type u} {Y : Type v} {f : X → Y} {τY : LowenSpace Y} :
    @LowenContinuous X Y (LowenSpace.induced f τY) τY f :=
  fun v hv ↦ ⟨v, hv, rfl⟩

/-- Universal property of `LowenSpace.induced`: `g : Z → X` is Lowen continuous into
`LowenSpace.induced f τY` if and only if `f ∘ g` is Lowen continuous into `τY`. -/
theorem lowenContinuous_induced_rng {Z : Type w} {X : Type u} {Y : Type v}
    [τZ : LowenSpace Z] {f : X → Y} {τY : LowenSpace Y} {g : Z → X} :
    @LowenContinuous Z X τZ (LowenSpace.induced f τY) g ↔
      @LowenContinuous Z Y τZ τY (f ∘ g) :=
  ⟨fun hg v hv ↦ @hg (v ∘ f) ⟨v, hv, rfl⟩,
    by rintro hfg u ⟨v, hv, hvu⟩; rw [← hvu]; exact hfg hv⟩

lemma lowenContinuous_iff_induced_le {X : Type u} {Y : Type v}
    [τX : LowenSpace X] [τY : LowenSpace Y] {f : X → Y} :
    LowenContinuous f ↔ LowenSpace.induced f τY ≤ τX := by
  constructor
  · rintro hf u ⟨v, hv, hvu⟩
    rw [← hvu]
    exact hf hv
  · intro h v hv
    have hmem : v ∘ f ∈ LowenSpace.induced f τY := ⟨v, hv, rfl⟩
    exact h hmem

/-- Canonical Lowen fuzzy topology on `PUnit`. -/
instance instLowenSpacePUnit : LowenSpace PUnit := ⊤

/-- Binary product Lowen fuzzy topology on `Z × X`, defined as the supremum of the topologies
induced along `Prod.fst` and `Prod.snd`. -/
instance instLowenSpaceProd {Z : Type u} {X : Type v} [τZ : LowenSpace Z] [τX : LowenSpace X] :
    LowenSpace (Z × X) :=
  LowenSpace.induced Prod.fst τZ ⊔ LowenSpace.induced Prod.snd τX

/-- Dependent product (`Pi`) Lowen fuzzy topology on `∀ i, X i`, defined as the supremum of the
evaluation-induced topologies. -/
instance instLowenSpacePi {ι : Type*} {X : ι → Type*} [τ : ∀ i, LowenSpace (X i)] :
    LowenSpace (∀ i, X i) :=
  ⨆ i, LowenSpace.induced (fun x ↦ x i) (τ i)

section ProductContinuity

variable {W : Type w} {Z : Type u} {X : Type v} [LowenSpace W] [LowenSpace Z] [LowenSpace X]

/-- `Prod.fst` is Lowen continuous on product Lowen spaces. -/
lemma lowenContinuous_fst : LowenContinuous (Prod.fst : Z × X → Z) :=
  lowenContinuous_induced_dom.mono_dom le_sup_left

/-- `Prod.snd` is Lowen continuous on product Lowen spaces. -/
lemma lowenContinuous_snd : LowenContinuous (Prod.snd : Z × X → X) :=
  lowenContinuous_induced_dom.mono_dom le_sup_right

/-- Pairing of Lowen continuous maps into a binary product is Lowen continuous. -/
lemma LowenContinuous.prodMk {f : W → Z} {g : W → X}
    (hf : LowenContinuous f) (hg : LowenContinuous g) :
    LowenContinuous (fun w ↦ (f w, g w)) := by
  change @LowenContinuous W (Z × X) _
    (LowenSpace.generateFrom
      ((LowenSpace.induced (Prod.fst : Z × X → Z) ‹LowenSpace Z› : Set (Z × X → unitInterval)) ∪
        (LowenSpace.induced (Prod.snd : Z × X → X) ‹LowenSpace X› : Set (Z × X → unitInterval))))
    (fun w ↦ (f w, g w))
  rw [lowenContinuous_generateFrom_iff]
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact hf ha
  · exact hg hb

/-- Product map of two Lowen continuous maps is Lowen continuous. -/
lemma LowenContinuous.prodMap {Z₂ : Type*} {X₂ : Type*} [LowenSpace Z₂] [LowenSpace X₂]
    {f : Z → Z₂} {g : X → X₂} (hf : LowenContinuous f) (hg : LowenContinuous g) :
    LowenContinuous (Prod.map f g) :=
  (hf.comp lowenContinuous_fst).prodMk (hg.comp lowenContinuous_snd)

/-- Coordinate evaluation `Function.eval i` on a `Pi` Lowen space is Lowen continuous. -/
lemma lowenContinuous_eval {ι : Type*} {Y : ι → Type*} [τ : ∀ i, LowenSpace (Y i)] (i : ι) :
    LowenContinuous (Function.eval i : (∀ j, Y j) → Y i) :=
  lowenContinuous_induced_dom.mono_dom
    (le_iSup (fun j ↦ LowenSpace.induced (fun x : ∀ k, Y k ↦ x j) (τ j)) i)

/-- Universal property into a `Pi` Lowen space: `w ↦ fun i ↦ f i w` is Lowen continuous when each
component `f i` is Lowen continuous. -/
lemma lowenContinuous_pi {ι : Type*} {Y : ι → Type*} [τ : ∀ i, LowenSpace (Y i)]
    {f : ∀ i, W → Y i} (hf : ∀ i, LowenContinuous (f i)) :
    LowenContinuous (fun w i ↦ f i w) := by
  change @LowenContinuous W (∀ i, Y i) _
    (LowenSpace.generateFrom (⋃ τ' ∈ Set.range (fun i ↦
      LowenSpace.induced (fun x : ∀ k, Y k ↦ x i) (τ i)), (τ' : Set _)))
    (fun w i ↦ f i w)
  rw [lowenContinuous_generateFrom_iff]
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop, forall_exists_index, and_imp]
  rintro _ _ i rfl ⟨v, hv, rfl⟩
  exact hf i hv

/-- Componentwise pairing `(p.1, p.2) ↦ Function.prod p.1 p.2` from `(∀ i, Y₁ i) × (∀ i, Y₂ i)` to
`∀ i, Y₁ i × Y₂ i` is Lowen continuous. -/
lemma lowenContinuous_functionProd {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ i, LowenSpace (Y₁ i)] [∀ i, LowenSpace (Y₂ i)] :
    LowenContinuous (fun p : (∀ i, Y₁ i) × (∀ i, Y₂ i) ↦ Function.prod p.1 p.2) :=
  lowenContinuous_pi fun i ↦
    ((lowenContinuous_eval i).comp lowenContinuous_fst).prodMk
      ((lowenContinuous_eval i).comp lowenContinuous_snd)

/-- First projection as a bundled `LowenContinuousMap`. -/
@[expose]
def LowenContinuousMap.fst : LowenContinuousMap (Z × X) Z := ⟨Prod.fst, lowenContinuous_fst⟩

/-- Second projection as a bundled `LowenContinuousMap`. -/
@[expose]
def LowenContinuousMap.snd : LowenContinuousMap (Z × X) X := ⟨Prod.snd, lowenContinuous_snd⟩

/-- Bundled pairing into a product Lowen space. -/
@[expose]
def LowenContinuousMap.prodMk (f : LowenContinuousMap W Z) (g : LowenContinuousMap W X) :
    LowenContinuousMap W (Z × X) :=
  ⟨fun w ↦ (f w, g w), f.lowenContinuous.prodMk g.lowenContinuous⟩

/-- Bundled product map of two `LowenContinuousMap`s. -/
@[expose]
def LowenContinuousMap.prodMap {Z₂ : Type*} {X₂ : Type*} [LowenSpace Z₂] [LowenSpace X₂]
    (f : LowenContinuousMap Z Z₂) (g : LowenContinuousMap X X₂) :
    LowenContinuousMap (Z × X) (Z₂ × X₂) :=
  ⟨Prod.map f g, f.lowenContinuous.prodMap g.lowenContinuous⟩

/-- Coordinate evaluation on a `Pi` Lowen space as a bundled `LowenContinuousMap`. -/
@[expose]
def LowenContinuousMap.eval {ι : Type*} {Y : ι → Type*} [∀ i, LowenSpace (Y i)] (i : ι) :
    LowenContinuousMap (∀ j, Y j) (Y i) := ⟨Function.eval i, lowenContinuous_eval i⟩

/-- Bundled universal map into a `Pi` Lowen space. -/
@[expose]
def LowenContinuousMap.pi {ι : Type*} {Y : ι → Type*} [∀ i, LowenSpace (Y i)]
    (f : ∀ i, LowenContinuousMap W (Y i)) : LowenContinuousMap W (∀ i, Y i) :=
  ⟨fun w i ↦ f i w, lowenContinuous_pi fun i ↦ (f i).lowenContinuous⟩

/-- Bundled `Pi.prod` pairing `(∀ i, Y₁ i) × (∀ i, Y₂ i) → ∀ i, Y₁ i × Y₂ i`. -/
@[expose]
def LowenContinuousMap.piProd {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ i, LowenSpace (Y₁ i)] [∀ i, LowenSpace (Y₂ i)] :
    LowenContinuousMap ((∀ i, Y₁ i) × (∀ i, Y₂ i)) (∀ i, Y₁ i × Y₂ i) :=
  ⟨fun p ↦ Function.prod p.1 p.2, lowenContinuous_functionProd⟩

@[simp, grind =] lemma LowenContinuousMap.fst_apply (p : Z × X) :
    LowenContinuousMap.fst p = p.1 := rfl

@[simp, grind =] lemma LowenContinuousMap.snd_apply (p : Z × X) :
    LowenContinuousMap.snd p = p.2 := rfl

@[simp, grind =] lemma LowenContinuousMap.prodMk_apply
    (f : LowenContinuousMap W Z) (g : LowenContinuousMap W X) (w : W) :
    LowenContinuousMap.prodMk f g w = (f w, g w) := rfl

@[simp, grind =] lemma LowenContinuousMap.prodMap_apply {Z₂ X₂ : Type*}
    [LowenSpace Z₂] [LowenSpace X₂] (f : LowenContinuousMap Z Z₂) (g : LowenContinuousMap X X₂)
    (p : Z × X) : LowenContinuousMap.prodMap f g p = (f p.1, g p.2) := rfl

@[simp, grind =] lemma LowenContinuousMap.eval_apply {ι : Type*} {Y : ι → Type*}
    [∀ i, LowenSpace (Y i)] (i : ι) (y : ∀ j, Y j) : LowenContinuousMap.eval i y = y i := rfl

@[simp, grind =] lemma LowenContinuousMap.pi_apply {ι : Type*} {Y : ι → Type*}
    [∀ i, LowenSpace (Y i)] (f : ∀ i, LowenContinuousMap W (Y i)) (w : W) (i : ι) :
    LowenContinuousMap.pi f w i = f i w := rfl

@[simp, grind =] lemma LowenContinuousMap.piProd_apply {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ i, LowenSpace (Y₁ i)] [∀ i, LowenSpace (Y₂ i)]
    (p : (∀ i, Y₁ i) × (∀ i, Y₂ i)) (i : ι) :
    LowenContinuousMap.piProd p i = (p.1 i, p.2 i) := rfl

/-- Left slice `x ↦ w (z, x)` of a product fuzzy open set `w : FuzzyOpens (Z × X)` at `z : Z`. -/
@[expose]
def FuzzyOpens.sliceLeft (w : FuzzyOpens (Z × X)) (z : Z) : FuzzyOpens X :=
  w.comp ((LowenContinuousMap.const X z).prodMk (LowenContinuousMap.id X))

/-- Right slice `z ↦ w (z, x)` of a product fuzzy open set `w : FuzzyOpens (Z × X)` at `x : X`. -/
@[expose]
def FuzzyOpens.sliceRight (w : FuzzyOpens (Z × X)) (x : X) : FuzzyOpens Z :=
  w.comp ((LowenContinuousMap.id Z).prodMk (LowenContinuousMap.const Z x))

@[simp, grind =] lemma FuzzyOpens.sliceLeft_apply (w : FuzzyOpens (Z × X)) (z : Z) (x : X) :
    w.sliceLeft z x = w (z, x) := rfl

@[simp, grind =] lemma FuzzyOpens.sliceRight_apply (w : FuzzyOpens (Z × X)) (x : X) (z : Z) :
    w.sliceRight x z = w (z, x) := rfl

end ProductContinuity

section RectangleLemma

variable {Z : Type u} {X : Type v} [LowenSpace Z] [LowenSpace X]

private lemma finset_inf_inf_eq {ι α : Type*} [SemilatticeInf α] [OrderTop α] (s : Finset ι)
    (f g : ι → α) : s.inf f ⊓ s.inf g = s.inf (fun i ↦ f i ⊓ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Finset.inf_insert, ← ih]
    exact inf_inf_inf_comm _ _ _ _

/-- Rectangle lemma for product Lowen spaces: a fuzzy subset `w : Z × X → unitInterval` is fuzzy
open in `Z × X` if and only if it is a supremum of fuzzy open rectangles `(z, x) ↦ a j z ⊓ b j x`
indexed by a type `J : Type (max u v)`. -/
theorem isFuzzyOpen_prod_iff_exists_rectangles {w : Z × X → unitInterval} :
    LowenSpace.IsFuzzyOpen w ↔
      ∃ (J : Type (max u v)) (a : J → FuzzyOpens Z) (b : J → FuzzyOpens X),
        ∀ z x, w (z, x) = ⨆ j, a j z ⊓ b j x := by
  classical
  constructor
  · intro hw
    have hw' : w ∈ LowenSpace.generateFrom
        ((LowenSpace.induced (Prod.fst : Z × X → Z) ‹LowenSpace Z› : Set (Z × X → unitInterval)) ∪
          (LowenSpace.induced (Prod.snd : Z × X → X) ‹LowenSpace X› :
            Set (Z × X → unitInterval))) := hw
    obtain ⟨J, c, F, hFg, rfl⟩ := LowenSpace.mem_generateFrom_iff.mp hw'
    have hRect : ∀ (j : J) (u : F j), ∃ p : FuzzyOpens Z × FuzzyOpens X,
        ∀ z x, u.1 (z, x) = p.1 z ⊓ p.2 x := by
      intro j u
      rcases hFg j u.2 with ⟨α, hα, hαu⟩ | ⟨β, hβ, hβu⟩
      · exact ⟨(⟨α, hα⟩, ⊤), fun z x ↦ by rw [← hαu]; simp [unitInterval.le_one']; rfl⟩
      · exact ⟨(⊤, ⟨β, hβ⟩), fun z x ↦ by rw [← hβu]; simp [unitInterval.le_one']; rfl⟩
    choose rect hrect using hRect
    refine ⟨J, fun j ↦ FuzzyOpens.const (c j) ⊓ (F j).attach.inf (fun u ↦ (rect j u).1),
      fun j ↦ (F j).attach.inf (fun u ↦ (rect j u).2), fun z x ↦ ?_⟩
    rw [_root_.iSup_apply]
    refine iSup_congr fun j ↦ ?_
    simp only [Pi.inf_apply, Function.const_apply, FuzzyOpens.coe_inf, FuzzyOpens.coe_const,
      FuzzyOpens.finset_inf_apply]
    rw [inf_assoc, finset_inf_inf_eq]
    congr 1
    rw [← Finset.inf_attach (F j) id]
    simp only [Finset.inf_apply, id_eq]
    exact Finset.inf_congr rfl fun u _ ↦ hrect j u z x
  · rintro ⟨J, a, b, hw⟩
    have hEq : w = ⨆ j : J,
        (⇑(a j) ∘ (Prod.fst : Z × X → Z)) ⊓ (⇑(b j) ∘ (Prod.snd : Z × X → X)) := by
      funext ⟨z, x⟩
      rw [hw z x, _root_.iSup_apply]
      rfl
    rw [hEq]
    exact LowenSpace.isFuzzyOpen_iSup fun j ↦
      (lowenContinuous_fst (a j).isFuzzyOpen).inf (lowenContinuous_snd (b j).isFuzzyOpen)

/-- The canonical index subtype of fuzzy open rectangles dominated by `w` is inhabited by
`(⊥, ⊥)`. -/
noncomputable instance instInhabitedRectanglesLe (w : FuzzyOpens (Z × X)) :
    Inhabited {p : FuzzyOpens Z × FuzzyOpens X // ∀ z x, p.1 z ⊓ p.2 x ≤ w (z, x)} :=
  ⟨⟨(⊥, ⊥), fun _ _ ↦ by change (0 : unitInterval) ⊓ 0 ≤ _; simp⟩⟩

/-- The canonical index subtype of fuzzy open rectangles dominated by `w` is always nonempty,
witnessed by `(⊥, ⊥)`. -/
lemma nonempty_rectangles_le (w : FuzzyOpens (Z × X)) :
    Nonempty {p : FuzzyOpens Z × FuzzyOpens X // ∀ z x, p.1 z ⊓ p.2 x ≤ w (z, x)} :=
  inferInstance

/-- Canonical subtype-indexed rectangle decomposition of a product fuzzy open set. -/
theorem FuzzyOpens.eq_iSup_rectangles (w : FuzzyOpens (Z × X)) (z : Z) (x : X) :
    w (z, x) =
      ⨆ p : {p : FuzzyOpens Z × FuzzyOpens X // ∀ z' x', p.1 z' ⊓ p.2 x' ≤ w (z', x')},
        p.1.1 z ⊓ p.1.2 x := by
  refine le_antisymm ?_ (iSup_le fun p ↦ p.2 z x)
  obtain ⟨J, a, b, hw⟩ := isFuzzyOpen_prod_iff_exists_rectangles.mp w.isFuzzyOpen
  rw [hw z x]
  refine iSup_le fun j ↦ ?_
  let p₀ : {p : FuzzyOpens Z × FuzzyOpens X // ∀ z' x', p.1 z' ⊓ p.2 x' ≤ w (z', x')} :=
    ⟨(a j, b j), fun z' x' ↦ by
      rw [hw z' x']
      exact le_iSup (fun k ↦ a k z' ⊓ b k x') j⟩
  exact le_iSup (fun p : {p : FuzzyOpens Z × FuzzyOpens X // _} ↦ p.1.1 z ⊓ p.1.2 x) p₀

/-- Bounded-supremum (`biSup`) rectangle decomposition of a product fuzzy open set over all fuzzy
open rectangles dominated by `w`. -/
theorem FuzzyOpens.eq_biSup_rectangles (w : FuzzyOpens (Z × X)) (z : Z) (x : X) :
    w (z, x) =
      ⨆ (a : FuzzyOpens Z) (b : FuzzyOpens X) (_ : ∀ z' x', a z' ⊓ b x' ≤ w (z', x')),
        a z ⊓ b x := by
  rw [w.eq_iSup_rectangles z x, iSup_subtype, iSup_prod]

end RectangleLemma

/-! ### Bundled category `LFTSCat`, symmetric cartesian monoidal structure, and exponentiability -/

/-- The bundled category of stratified Lowen fuzzy topological spaces and Lowen continuous maps. -/
structure LFTSCat : Type (u + 1) where
  /-- Bundle a type equipped with `LowenSpace` as an object of `LFTSCat`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `LowenSpace` instance on `carrier`. -/
  [str : LowenSpace carrier]

attribute [instance] LFTSCat.str

namespace LFTSCat

/-- Coercion from an object of `LFTSCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort LFTSCat.{u} (Type u) := ⟨LFTSCat.carrier⟩

@[simp] lemma coe_of (X : Type u) [LowenSpace X] : (LFTSCat.of X : Type u) = X := rfl

/-- Category structure on `LFTSCat` with `LowenContinuousMap` morphisms. -/
instance instCategory : Category.{u} LFTSCat.{u} where
  Hom X Y := LowenContinuousMap X Y
  id X := LowenContinuousMap.id X
  comp f g := g.comp f

/-- Morphisms in `LFTSCat` coerce to functions between carrier types. -/
instance instFunLike (X Y : LFTSCat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (LowenContinuousMap X Y) X Y)

@[simp, grind =] lemma coe_id (X : LFTSCat.{u}) : ⇑(𝟙 X : X ⟶ X) = _root_.id := rfl

@[simp, grind =] lemma coe_comp {X Y Z : LFTSCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g) = ⇑g ∘ ⇑f := rfl

@[ext] lemma hom_ext {X Y : LFTSCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  LowenContinuousMap.ext h

/-- `LFTSCat.of PUnit` is terminal in `LFTSCat`. -/
@[expose]
def isTerminalPUnit : IsTerminal (LFTSCat.of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun X ↦ LowenContinuousMap.const X PUnit.unit) fun _ _ ↦ by ext

/-- First projection morphism `LFTSCat.of (X × Y) ⟶ X`. -/
abbrev prodFst {X Y : LFTSCat.{u}} : LFTSCat.of (X × Y) ⟶ X := LowenContinuousMap.fst

/-- Second projection morphism `LFTSCat.of (X × Y) ⟶ Y`. -/
abbrev prodSnd {X Y : LFTSCat.{u}} : LFTSCat.of (X × Y) ⟶ Y := LowenContinuousMap.snd

/-- Explicit binary fan on `X` and `Y` in `LFTSCat` with apex `LFTSCat.of (X × Y)`. -/
@[expose]
def prodBinaryFan (X Y : LFTSCat.{u}) : BinaryFan X Y := BinaryFan.mk prodFst prodSnd

/-- `prodBinaryFan X Y` is a limit cone, exhibiting `LFTSCat.of (X × Y)` as the categorical binary
product of `X` and `Y` in `LFTSCat`. -/
@[expose]
def prodBinaryFanIsLimit (X Y : LFTSCat.{u}) : IsLimit (prodBinaryFan X Y) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ LowenContinuousMap.prodMk f g)
    (fun _ _ ↦ by ext; rfl)
    (fun _ _ ↦ by ext; rfl)
    (fun {T} _ _ _ hf hg ↦ by
      ext t
      exact Prod.ext (congrArg (fun k : T ⟶ X ↦ k t) hf) (congrArg (fun k : T ⟶ Y ↦ k t) hg))

/-- Cartesian monoidal structure on `LFTSCat` chosen from `PUnit` and `X × Y`. -/
noncomputable instance instCartesianMonoidalCategory : CartesianMonoidalCategory LFTSCat.{u} :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩
    (fun X Y ↦ ⟨prodBinaryFan X Y, prodBinaryFanIsLimit X Y⟩)

/-- Braided monoidal structure on `LFTSCat` induced by its cartesian monoidal structure. -/
noncomputable instance instBraidedCategory : BraidedCategory LFTSCat.{u} :=
  .ofCartesianMonoidalCategory

/-- Symmetric monoidal structure on `LFTSCat` induced by its cartesian monoidal structure. -/
noncomputable instance instSymmetricCategory : SymmetricCategory LFTSCat.{u} :=
  CartesianMonoidalCategory.toSymmetricCategory

@[simp, grind =] lemma tensor_apply {W X Y Z : LFTSCat.{u}} (f : W ⟶ X) (g : Y ⟶ Z)
    (p : ↑(W ⊗ Y)) : (f ⊗ₘ g) p = (f p.1, g p.2) := rfl

@[simp, grind =] lemma whiskerLeft_apply (X : LFTSCat.{u}) {Y Z : LFTSCat.{u}} (f : Y ⟶ Z)
    (p : ↑(X ⊗ Y)) : (X ◁ f) p = (p.1, f p.2) := rfl

@[simp, grind =] lemma whiskerRight_apply {Y Z : LFTSCat.{u}} (f : Y ⟶ Z) (X : LFTSCat.{u})
    (p : ↑(Y ⊗ X)) : (f ▷ X) p = (f p.1, p.2) := rfl

@[simp, grind =] lemma leftUnitor_hom_apply {X : LFTSCat.{u}} {x : X} {p : PUnit.{u + 1}} :
    (λ_ X).hom (p, x) = x := rfl

@[simp, grind =] lemma leftUnitor_inv_apply {X : LFTSCat.{u}} {x : X} :
    (λ_ X).inv x = (PUnit.unit, x) := rfl

@[simp, grind =] lemma rightUnitor_hom_apply {X : LFTSCat.{u}} {x : X} {p : PUnit.{u + 1}} :
    (ρ_ X).hom (x, p) = x := rfl

@[simp, grind =] lemma rightUnitor_inv_apply {X : LFTSCat.{u}} {x : X} :
    (ρ_ X).inv x = (x, PUnit.unit) := rfl

@[simp, grind =] lemma associator_hom_apply {X Y Z : LFTSCat.{u}} {x : X} {y : Y} {z : Z} :
    (α_ X Y Z).hom ((x, y), z) = (x, (y, z)) := rfl

@[simp, grind =] lemma associator_inv_apply {X Y Z : LFTSCat.{u}} {x : X} {y : Y} {z : Z} :
    (α_ X Y Z).inv (x, (y, z)) = ((x, y), z) := rfl

@[simp, grind =] lemma braiding_hom_apply {X Y : LFTSCat.{u}} {x : X} {y : Y} :
    (β_ X Y).hom (x, y) = (y, x) := rfl

@[simp, grind =] lemma braiding_inv_apply {X Y : LFTSCat.{u}} {x : X} {y : Y} :
    (β_ X Y).inv (y, x) = (x, y) := rfl

@[simp, grind =] protected lemma lift_apply {X Y Z : LFTSCat.{u}} {f : X ⟶ Y} {g : X ⟶ Z} {x : X} :
    CartesianMonoidalCategory.lift f g x = (f x, g x) := rfl

@[simp, grind =] protected lemma fst_apply {X Y : LFTSCat.{u}} (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.fst X Y p = p.1 := rfl

@[simp, grind =] protected lemma snd_apply {X Y : LFTSCat.{u}} (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.snd X Y p = p.2 := rfl

end LFTSCat

namespace LowenSpace

/-- A Lowen fuzzy topological space `X` is categorically exponentiable in `LFTSCat` if the right
cartesian product functor `- ⊗ LFTSCat.of X` (`MonoidalCategory.tensorRight`) admits a right
adjoint. -/
@[expose]
def IsExponentiable (X : Type u) [LowenSpace X] : Prop :=
  (MonoidalCategory.tensorRight (LFTSCat.of X)).IsLeftAdjoint

lemma isExponentiable_def (X : Type u) [LowenSpace X] :
    IsExponentiable X = (MonoidalCategory.tensorRight (LFTSCat.of X)).IsLeftAdjoint := rfl

/-- By symmetry of the cartesian monoidal product on `LFTSCat`, `X` is exponentiable if and only if
`MonoidalCategory.tensorLeft (LFTSCat.of X)` admits a right adjoint. -/
theorem isExponentiable_iff_isLeftAdjoint_tensorLeft (X : Type u) [LowenSpace X] :
    IsExponentiable X ↔ (MonoidalCategory.tensorLeft (LFTSCat.of X)).IsLeftAdjoint :=
  ⟨fun h ↦ @Functor.isLeftAdjoint_of_iso _ _ _ _ _ _
      (BraidedCategory.tensorLeftIsoTensorRight (LFTSCat.of X)).symm h,
    fun h ↦ @Functor.isLeftAdjoint_of_iso _ _ _ _ _ _
      (BraidedCategory.tensorLeftIsoTensorRight (LFTSCat.of X)) h⟩

/-- `X` is exponentiable in `LFTSCat` if and only if `LFTSCat.of X` admits a `CategoryTheory.Closed`
structure. -/
theorem isExponentiable_iff_nonempty_closed (X : Type u) [LowenSpace X] :
    IsExponentiable X ↔ Nonempty (CategoryTheory.Closed (LFTSCat.of X)) := by
  rw [isExponentiable_iff_isLeftAdjoint_tensorLeft]
  exact ⟨fun h ↦ ⟨⟨_, @Adjunction.ofIsLeftAdjoint _ _ _ _ _ h⟩⟩, fun ⟨h⟩ ↦ h.adj.isLeftAdjoint⟩

/-- `X` is exponentiable in `LFTSCat` if and only if the binary categorical product functor
`Limits.prod.functor.obj (LFTSCat.of X)` admits a right adjoint. -/
theorem isExponentiable_iff_isLeftAdjoint_prod (X : Type u) [LowenSpace X] :
    IsExponentiable X ↔ (Limits.prod.functor.obj (LFTSCat.of X)).IsLeftAdjoint := by
  rw [isExponentiable_iff_isLeftAdjoint_tensorLeft]
  exact ⟨fun h ↦ @Functor.isLeftAdjoint_of_iso _ _ _ _ _ _
      (CartesianMonoidalCategory.tensorLeftIsoProd (LFTSCat.of X)) h,
    fun h ↦ @Functor.isLeftAdjoint_of_iso _ _ _ _ _ _
      (CartesianMonoidalCategory.tensorLeftIsoProd (LFTSCat.of X)).symm h⟩

end LowenSpace

/-! ### Classical–fuzzy bridge (`inducedFromTop`, `WithInducedLowen`, `toTopologicalSpace`) -/

/-- Lower-semicontinuous Lowen fuzzy topology induced by a classical topology on `X`: a function
`u : X → unitInterval` is fuzzy open if and only if `u` is lower semicontinuous. -/
@[expose, instance_reducible]
def LowenSpace.inducedFromTop (X : Type u) [TopologicalSpace X] : LowenSpace X where
  opens := {u | LowerSemicontinuous u}
  const_mem_opens _ := lowerSemicontinuous_const
  inf_mem_opens hu hv := hu.inf hv
  sSup_mem_opens {S} hS := lowerSemicontinuous_iSup fun u : S ↦ hS u.1 u.2

lemma LowenSpace.inducedFromTop_def (X : Type u) [TopologicalSpace X] :
    (LowenSpace.inducedFromTop X : Set (X → unitInterval)) =
      {u : X → unitInterval | LowerSemicontinuous u} := rfl

@[simp, grind =]
lemma LowenSpace.mem_inducedFromTop_iff {X : Type u} [TopologicalSpace X] {u : X → unitInterval} :
    u ∈ LowenSpace.inducedFromTop X ↔ LowerSemicontinuous u := Iff.rfl

@[grind =]
lemma LowenSpace.isFuzzyOpen_inducedFromTop_iff {X : Type u} [TopologicalSpace X]
    {u : X → unitInterval} :
    @LowenSpace.IsFuzzyOpen X (LowenSpace.inducedFromTop X) u ↔ LowerSemicontinuous u := Iff.rfl

/-- Type wrapper equipping a topological space `X` with its canonical lower-semicontinuous
`LowenSpace` instance `LowenSpace.inducedFromTop X`. -/
@[ext]
structure WithInducedLowen (X : Type u) where
  /-- Wrap a point of `X` in `WithInducedLowen X`. -/
  of ::
  /-- Extract the underlying point of `X`. -/
  val : X

namespace WithInducedLowen

/-- Canonical equivalence between `WithInducedLowen X` and `X`. -/
@[expose]
def equiv (X : Type u) : WithInducedLowen X ≃ X where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

lemma equiv_def (X : Type u) : equiv X = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma equiv_apply {X : Type u} (x : WithInducedLowen X) : equiv X x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply {X : Type u} (x : X) : (equiv X).symm x = of x := rfl

end WithInducedLowen

/-- Canonical `LowenSpace` instance on `WithInducedLowen X` whose fuzzy open sets are functions
`u : WithInducedLowen X → unitInterval` such that `u ∘ WithInducedLowen.of` is lower
semicontinuous. -/
instance instLowenSpaceWithInducedLowen (X : Type u) [TopologicalSpace X] :
    LowenSpace (WithInducedLowen X) where
  opens := {u | LowerSemicontinuous (u ∘ WithInducedLowen.of)}
  const_mem_opens _ := lowerSemicontinuous_const
  inf_mem_opens hu hv := hu.inf hv
  sSup_mem_opens {S} hS := lowerSemicontinuous_iSup fun u : S ↦ hS u.1 u.2

@[simp, grind =]
lemma isFuzzyOpen_withInducedLowen_iff {X : Type u} [TopologicalSpace X]
    {u : WithInducedLowen X → unitInterval} :
    LowenSpace.IsFuzzyOpen u ↔ LowerSemicontinuous (u ∘ WithInducedLowen.of) := Iff.rfl

/-- Crisp `[0, 1]`-valued characteristic function `A.indicator 1` of a classical subset `A ⊆ X`. -/
@[expose]
noncomputable def crispFuzzySet {X : Type u} (A : Set X) : X → unitInterval := A.indicator 1

lemma crispFuzzySet_def {X : Type u} (A : Set X) : crispFuzzySet A = A.indicator 1 := rfl

@[simp, grind =] lemma crispFuzzySet_of_mem {X : Type u} {A : Set X} {x : X} (hx : x ∈ A) :
    crispFuzzySet A x = 1 := Set.indicator_of_mem hx 1

@[simp, grind =] lemma crispFuzzySet_of_notMem {X : Type u} {A : Set X} {x : X} (hx : x ∉ A) :
    crispFuzzySet A x = 0 := Set.indicator_of_notMem hx 1

/-- The crisp indicator `crispFuzzySet A` is fuzzy open in `LowenSpace.inducedFromTop X` if and only
if `A` is open in `X`. -/
@[simp, grind =]
theorem isFuzzyOpen_crispFuzzySet_inducedFromTop_iff {X : Type u} [TopologicalSpace X]
    {A : Set X} :
    @LowenSpace.IsFuzzyOpen X (LowenSpace.inducedFromTop X) (crispFuzzySet A) ↔ IsOpen A := by
  constructor
  · intro hA
    convert hA.isOpen_preimage (0 : unitInterval) using 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  · intro hA
    exact hA.lowerSemicontinuous_indicator (zero_le_one : (0 : unitInterval) ≤ 1)

/-- One-step generation of `LowenSpace.inducedFromTop X`: the lower-semicontinuous Lowen topology
is generated by scaled crisp open indicators `Function.const X a ⊓ crispFuzzySet U`. -/
theorem LowenSpace.inducedFromTop_eq_generateFrom (X : Type u) [TopologicalSpace X] :
    LowenSpace.inducedFromTop X =
      LowenSpace.generateFrom
        {u : X → unitInterval |
          ∃ (a : unitInterval) (U : TopologicalSpace.Opens X),
            u = Function.const X a ⊓ crispFuzzySet (U : Set X)} := by
  refine le_antisymm ?_ ?_
  · intro u hu
    have hEq : u = ⨆ a : unitInterval,
        Function.const X a ⊓ crispFuzzySet {x : X | a < u x} := by
      funext x
      rw [_root_.iSup_apply]
      refine le_antisymm ?_ (iSup_le fun a ↦ ?_)
      · by_contra! hlt
        obtain ⟨a, hya, hax⟩ := exists_between hlt
        have hxmem : x ∈ {z : X | a < u z} := hax
        have ha : a ≤ ⨆ b : unitInterval,
            (Function.const X b ⊓ crispFuzzySet {z : X | b < u z}) x := by
          refine le_trans ?_ (le_iSup (fun b : unitInterval ↦
            (Function.const X b ⊓ crispFuzzySet {z : X | b < u z}) x) a)
          simp [crispFuzzySet_of_mem hxmem, unitInterval.le_one']
        exact (hya.trans_le ha).false
      · by_cases hax : a < u x
        · have hxmem : x ∈ {z : X | a < u z} := hax
          simp [crispFuzzySet_of_mem hxmem, hax.le]
        · have hxmem : x ∉ {z : X | a < u z} := hax
          simp [crispFuzzySet_of_notMem hxmem]
    rw [hEq]
    exact LowenSpace.isFuzzyOpen_iSup (τ := LowenSpace.generateFrom _) fun a ↦
      LowenSpace.mem_generateFrom_of_mem ⟨a, ⟨{x : X | a < u x}, hu.isOpen_preimage a⟩, rfl⟩
  · rw [LowenSpace.generateFrom_le_iff]
    rintro _ ⟨a, U, rfl⟩
    exact (LowenSpace.inducedFromTop X).isFuzzyOpen_inf
      ((LowenSpace.inducedFromTop X).isFuzzyOpen_const a)
      (isFuzzyOpen_crispFuzzySet_inducedFromTop_iff.mpr U.isOpen)

/-- Underlying classical topology `ι(τ)` of a Lowen fuzzy topological space `X`, generated by strict
upper level sets `{x : X | r < u x}` for `u : FuzzyOpens X` and `r : unitInterval`. -/
@[expose, instance_reducible]
def LowenSpace.toTopologicalSpace (X : Type u) [LowenSpace X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom
    {A : Set X | ∃ (u : FuzzyOpens X) (r : unitInterval), A = {x : X | r < u x}}

lemma LowenSpace.toTopologicalSpace_def (X : Type u) [LowenSpace X] :
    LowenSpace.toTopologicalSpace X =
      TopologicalSpace.generateFrom
        {A : Set X | ∃ (u : FuzzyOpens X) (r : unitInterval), A = {x : X | r < u x}} := rfl

private lemma le_inducedFromTop_of_eq (X : Type u) [LowenSpace X] [t : TopologicalSpace X]
    (ht : t = LowenSpace.toTopologicalSpace X) :
    ‹LowenSpace X› ≤ LowenSpace.inducedFromTop X :=
  fun u hu ↦ lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦
    ht ▸ TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨u, hu⟩, r, rfl⟩

/-- Every fuzzy open set in a Lowen space `X` is lower semicontinuous with respect to
`LowenSpace.toTopologicalSpace X`. -/
theorem LowenSpace.le_inducedFromTop_toTopologicalSpace (X : Type u) [LowenSpace X] :
    ‹LowenSpace X› ≤ @LowenSpace.inducedFromTop X (LowenSpace.toTopologicalSpace X) :=
  le_inducedFromTop_of_eq X (t := LowenSpace.toTopologicalSpace X) rfl

private lemma toTopologicalSpace_eq_of_isFuzzyOpen_iff (X : Type u) [t : TopologicalSpace X]
    [τ : LowenSpace X]
    (h : ∀ u : X → unitInterval, LowenSpace.IsFuzzyOpen u ↔ LowerSemicontinuous u) :
    LowenSpace.toTopologicalSpace X = t := by
  refine le_antisymm ?_ ?_
  · intro U hU
    let u₀ : FuzzyOpens X :=
      ⟨crispFuzzySet U, (h _).mpr (hU.lowerSemicontinuous_indicator zero_le_one)⟩
    refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨u₀, 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, u₀, FuzzyOpens.coe_mk]
    by_cases hx : x ∈ U <;> simp [hx]
  · rw [LowenSpace.toTopologicalSpace_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨u, r, rfl⟩
    exact ((h u).mp u.isFuzzyOpen).isOpen_preimage r

/-- Applying `LowenSpace.toTopologicalSpace` to `LowenSpace.inducedFromTop X` recovers the original
topological space structure on `X`. -/
@[simp]
theorem LowenSpace.toTopologicalSpace_inducedFromTop (X : Type u) [t : TopologicalSpace X] :
    @LowenSpace.toTopologicalSpace X (LowenSpace.inducedFromTop X) = t :=
  toTopologicalSpace_eq_of_isFuzzyOpen_iff X (τ := LowenSpace.inducedFromTop X) (fun _ ↦ Iff.rfl)

/-- A map between topological spaces is continuous if and only if its lifted map on
`WithInducedLowen` is Lowen continuous. -/
theorem lowenContinuous_withInducedLowen_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    LowenContinuous (WithInducedLowen.of ∘ f ∘ WithInducedLowen.val) ↔ Continuous f := by
  refine ⟨fun hf ↦ continuous_def.mpr fun U hU ↦ ?_, fun hf _ hv ↦ hv.comp hf⟩
  have hv : LowenSpace.IsFuzzyOpen (crispFuzzySet U ∘ WithInducedLowen.val) :=
    hU.lowerSemicontinuous_indicator (zero_le_one : (0 : unitInterval) ≤ 1)
  have hcrisp : LowerSemicontinuous (crispFuzzySet (f ⁻¹' U)) := by
    convert isFuzzyOpen_withInducedLowen_iff.mp (hf hv) using 1
    funext x
    by_cases hx : f x ∈ U
    · have hx' : x ∈ f ⁻¹' U := hx
      simp [Function.comp_apply, crispFuzzySet_of_mem hx, crispFuzzySet_of_mem hx']
    · have hx' : x ∉ f ⁻¹' U := hx
      simp [Function.comp_apply, crispFuzzySet_of_notMem hx, crispFuzzySet_of_notMem hx']
  exact isFuzzyOpen_crispFuzzySet_inducedFromTop_iff.mp hcrisp

/-- Every Lowen continuous map `f : X → Y` is continuous between the underlying classical
topologies `LowenSpace.toTopologicalSpace X` and `LowenSpace.toTopologicalSpace Y`. -/
theorem LowenContinuous.continuous_toTopologicalSpace {X : Type u} {Y : Type v}
    [LowenSpace X] [LowenSpace Y] {f : X → Y} (hf : LowenContinuous f) :
    @Continuous X Y (LowenSpace.toTopologicalSpace X) (LowenSpace.toTopologicalSpace Y) f := by
  let _ := LowenSpace.toTopologicalSpace X
  rw [LowenSpace.toTopologicalSpace_def Y, continuous_generateFrom_iff]
  rintro _ ⟨v, r, rfl⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨⇑v ∘ f, hf v.isFuzzyOpen⟩, r, rfl⟩

/-! ### Separation and non-vacuity witnesses -/

/-- On any nontrivial type `X`, singleton crisp indicators do not belong to the indiscrete
stratified Lowen topology `⊥`. -/
theorem not_mem_bot_crispFuzzySet_singleton {X : Type u} [Nontrivial X] (x : X) :
    crispFuzzySet ({x} : Set X) ∉ (⊥ : LowenSpace X) := by
  rw [LowenSpace.mem_bot]
  rintro ⟨a, ha⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have hx1 : (1 : unitInterval) = a := by simpa using congrFun ha x
  have hy0 : (0 : unitInterval) = a := by simpa [hy] using congrFun ha y
  exact one_ne_zero (hx1.trans hy0.symm)

/-- On any nontrivial type `X`, the lattice `LowenSpace X` is nontrivial (`⊥ < ⊤`). -/
instance instNontrivialLowenSpace {X : Type u} [Nontrivial X] : Nontrivial (LowenSpace X) := by
  obtain ⟨x, _⟩ := exists_pair_ne X
  refine ⟨⟨⊥, ⊤, fun h ↦ not_mem_bot_crispFuzzySet_singleton x ?_⟩⟩
  rw [h]
  exact LowenSpace.mem_top _

/-- The crisp singleton `{true}` on `Bool` is not fuzzy open in the constants-only Lowen topology
`⊥`. -/
theorem not_mem_bot_crispFuzzySet_true :
    crispFuzzySet ({true} : Set Bool) ∉ (⊥ : LowenSpace Bool) :=
  not_mem_bot_crispFuzzySet_singleton true

/-- The crisp singleton `{true}` on `Bool` is fuzzy open in the discrete Lowen topology `⊤`. -/
theorem mem_top_crispFuzzySet_true :
    crispFuzzySet ({true} : Set Bool) ∈ (⊤ : LowenSpace Bool) := LowenSpace.mem_top _

/-- Concrete separation witness on `Bool`: the constants-only stratified Lowen topology `⊥` is
strictly coarser than the discrete Lowen topology `⊤`. -/
theorem bot_lt_top_bool : (⊥ : LowenSpace Bool) < (⊤ : LowenSpace Bool) := bot_lt_top

end PaperLib.Topology
