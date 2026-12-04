module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Data.Fintype.List
import Mathlib.Tactic.FinCases

/-!
# Colimits, Coproducts, Quotients, and Wedges of Extended Pseudometric Spaces

This module develops categorical colimits and amalgamation constructions for extended pseudometric
spaces (`PseudoEMetricSpace`) and non-expanding (`1`-Lipschitz) maps (`EMetric.NonExpansiveMap`),
giving the bundled category `EMetric.PseudoEMetricCat`.

## Main declarations

* `EMetric.NonExpansiveMap`: bundled `1`-Lipschitz maps between extended pseudometric spaces, with
  `FunLike`, `ContinuousMapClass`, identity, composition, and `ofEDistLe`.
* `EMetric.PseudoEMetricCat`: the category of extended pseudometric spaces and non-expanding maps,
  with a faithful forgetful functor to `Type u`.
* `EMetric.sigmaEDist`, `EMetric.sigmaPseudoEMetricSpace`, `EMetric.sigmaEMetricSpace`: disjoint
  union extended (pseudo)metric assigning `⊤` between distinct summands.
* `EMetric.IsQuotientChain`, `EMetric.quotientEDist`, `EMetric.quotientPseudoEMetricSpace`:
  path-sum quotient extended pseudometric and its universal property.
* `EMetric.PseudoEMetricCat.hasColimits`,
  `EMetric.PseudoEMetricCat.forget_preservesColimits`: cocompleteness of
  `EMetric.PseudoEMetricCat` and preservation of colimits by the forgetful functor.
* `EMetric.pathInfEDist`, `EMetric.wedgeEDist`, `EMetric.indexedWedgeEDist`: vertex-path infimum,
  binary wedge `(X, d) ∨ (X, d')`, and indexed wedge `⋁ i, (X, d i)` on a shared carrier.
* `EMetric.exists_nodup_pathCost_eq_pathInfEDist`, `EMetric.exists_nodup_wedge_eq`: cycle-free
  shortest-path attainment on finite carriers, plus a concrete `Fin 3` wedge witness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set
open scoped ENNReal NNReal

universe w v u u'

namespace EMetric

/-! ### Non-Expanding Maps -/

/-- A bundled non-expanding (`1`-Lipschitz) map between extended pseudometric spaces. -/
@[ext]
structure NonExpansiveMap (α β : Type*) [PseudoEMetricSpace α] [PseudoEMetricSpace β] where
  /-- The underlying function of a non-expanding map. -/
  toFun : α → β
  /-- Proof that the function does not increase extended distances. -/
  lipschitzWith : LipschitzWith 1 toFun

namespace NonExpansiveMap

section Basic

variable {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]

/-- Coercion from a bundled non-expanding map to its underlying function. -/
instance instFunLike : FunLike (NonExpansiveMap α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every non-expanding map is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (NonExpansiveMap α β) α β where
  map_continuous f := f.lipschitzWith.continuous

@[simp]
theorem toFun_eq_coe {f : NonExpansiveMap α β} : f.toFun = f := rfl

@[simp, grind =]
theorem mk_apply (f : α → β) (hf : LipschitzWith 1 f) (x : α) :
    NonExpansiveMap.mk f hf x = f x := rfl

/-- Pointwise non-expansion inequality `edist (f x) (f y) ≤ edist x y`. -/
protected theorem edist_le (f : NonExpansiveMap α β) (x y : α) :
    edist (f x) (f y) ≤ edist x y := by
  simpa only [toFun_eq_coe, ENNReal.coe_one, one_mul] using f.lipschitzWith x y

/-- Construct a `NonExpansiveMap` directly from the distance inequality
`∀ x y, edist (f x) (f y) ≤ edist x y`. -/
def ofEDistLe (f : α → β) (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) : NonExpansiveMap α β where
  toFun := f
  lipschitzWith := LipschitzWith.of_edist_le hf

@[simp, grind =]
theorem ofEDistLe_apply (f : α → β) (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) (x : α) :
    ofEDistLe f hf x = f x := rfl

/-- Composition of non-expanding maps. -/
def comp (g : NonExpansiveMap β γ) (f : NonExpansiveMap α β) : NonExpansiveMap α γ where
  toFun := g ∘ f
  lipschitzWith := by
    simpa only [toFun_eq_coe, mul_one] using g.lipschitzWith.comp f.lipschitzWith

@[simp, grind =]
theorem comp_apply (g : NonExpansiveMap β γ) (f : NonExpansiveMap α β) (x : α) :
    g.comp f x = g (f x) := rfl

@[simp]
theorem coe_comp (g : NonExpansiveMap β γ) (f : NonExpansiveMap α β) :
    ⇑(g.comp f) = g ∘ f := rfl

end Basic

/-- The identity non-expanding map. -/
def id (α : Type*) [PseudoEMetricSpace α] : NonExpansiveMap α α where
  toFun := _root_.id
  lipschitzWith := LipschitzWith.id

@[simp, grind =]
theorem id_apply {α : Type*} [PseudoEMetricSpace α] (x : α) : NonExpansiveMap.id α x = x := rfl

@[simp]
theorem coe_id (α : Type*) [PseudoEMetricSpace α] : ⇑(NonExpansiveMap.id α) = _root_.id := rfl

/-- A constant map is non-expanding. -/
def const (α : Type*) {β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (b : β) :
    NonExpansiveMap α β where
  toFun _ := b
  lipschitzWith := (LipschitzWith.const b).weaken zero_le

@[simp, grind =]
theorem const_apply {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (b : β) (x : α) : const α b x = b := rfl

end NonExpansiveMap

/-! ### The Category `PseudoEMetricCat` -/

/-- The category of extended pseudometric spaces and non-expanding (`1`-Lipschitz) maps. -/
structure PseudoEMetricCat : Type (u + 1) where
  /-- Construct a bundled object in `PseudoEMetricCat` from a `PseudoEMetricSpace`. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : PseudoEMetricSpace carrier]

attribute [instance] PseudoEMetricCat.str

initialize_simps_projections PseudoEMetricCat (-str)

namespace PseudoEMetricCat

instance instCoeSort : CoeSort PseudoEMetricCat.{u} (Type u) :=
  ⟨PseudoEMetricCat.carrier⟩

@[simp]
theorem coe_of (X : Type u) [PseudoEMetricSpace X] : (of X : Type u) = X := rfl

theorem of_carrier (X : PseudoEMetricCat.{u}) : of X = X := rfl

noncomputable instance instInhabited : Inhabited PseudoEMetricCat.{u} :=
  ⟨@of PUnit (PseudoEMetricSpace.ofEDist (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp))⟩

/-- Morphisms in `PseudoEMetricCat`, wrapping `NonExpansiveMap`. -/
@[ext]
structure Hom (X Y : PseudoEMetricCat.{u}) where
  /-- The underlying `NonExpansiveMap`. -/
  hom' : NonExpansiveMap X Y

instance instCategory : Category.{u, u + 1} PseudoEMetricCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨NonExpansiveMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance instConcreteCategory :
    ConcreteCategory.{u} PseudoEMetricCat.{u} (fun X Y ↦ NonExpansiveMap X Y) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Unwrap a morphism in `PseudoEMetricCat` to a `NonExpansiveMap`. -/
abbrev Hom.hom {X Y : PseudoEMetricCat.{u}} (f : X ⟶ Y) : NonExpansiveMap X Y :=
  ConcreteCategory.hom (C := PseudoEMetricCat) f

/-- Bundle a `NonExpansiveMap` as a morphism in `PseudoEMetricCat`. -/
abbrev ofHom {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : NonExpansiveMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := PseudoEMetricCat) f

/-- Construct a morphism in `PseudoEMetricCat` from a function satisfying
`∀ x y, edist (f x) (f y) ≤ edist x y`. -/
abbrev ofHomOfEDistLe {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) : of X ⟶ of Y :=
  ofHom (NonExpansiveMap.ofEDistLe f hf)

@[simp]
theorem hom_id {X : PseudoEMetricCat.{u}} : (𝟙 X : X ⟶ X).hom = NonExpansiveMap.id X := rfl

@[simp]
theorem id_app (X : PseudoEMetricCat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

theorem coe_id (X : PseudoEMetricCat.{u}) : (𝟙 X : X → X) = id := rfl

@[simp]
theorem hom_comp {X Y Z : PseudoEMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp]
theorem comp_app {X Y Z : PseudoEMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g : X → Z) x = g (f x) := rfl

theorem coe_comp {X Y Z : PseudoEMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[ext]
theorem hom_ext {X Y : PseudoEMetricCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[ext]
theorem ext {X Y : PseudoEMetricCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[simp]
theorem hom_ofHom {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : NonExpansiveMap X Y) : (ofHom f).hom = f := rfl

@[simp]
theorem ofHom_hom {X Y : PseudoEMetricCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

@[simp]
theorem ofHom_id {X : Type u} [PseudoEMetricSpace X] :
    ofHom (NonExpansiveMap.id X) = 𝟙 (of X) := rfl

@[simp]
theorem ofHom_comp {X Y Z : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] (f : NonExpansiveMap X Y) (g : NonExpansiveMap Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

@[simp]
theorem ofHom_apply {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : NonExpansiveMap X Y) (x : X) : ofHom f x = f x := rfl

/-- Every morphism in `PseudoEMetricCat` is non-expanding. -/
theorem edist_map_le {X Y : PseudoEMetricCat.{u}} (f : X ⟶ Y) (x₁ x₂ : X) :
    edist (f x₁) (f x₂) ≤ edist x₁ x₂ :=
  f.hom.edist_le x₁ x₂

/-- Build an isomorphism in `PseudoEMetricCat` from a distance-preserving equivalence. -/
def isoOfIsometryEquiv {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : X ≃ Y) (he : ∀ x₁ x₂, edist (e x₁) (e x₂) = edist x₁ x₂) :
    of X ≅ of Y where
  hom := ofHomOfEDistLe e fun x₁ x₂ ↦ (he x₁ x₂).le
  inv := ofHomOfEDistLe e.symm fun y₁ y₂ ↦ by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm y₁) (e.symm y₂)).symm.le
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

end PseudoEMetricCat

/-! ### Disjoint Union (`Sigma`) Extended Pseudometric -/

section Sigma

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]

/-- The canonical disjoint union extended distance on `Σ i, X i`: equal to the factor distance
within the same summand and `⊤` across distinct summands. -/
noncomputable def sigmaEDist : (Σ i, X i) → (Σ i, X i) → ℝ≥0∞
  | ⟨i, x⟩, ⟨j, y⟩ => by classical exact if h : i = j then edist (h ▸ x) y else ⊤

@[simp]
theorem sigmaEDist_mk_same (i : ι) (x y : X i) :
    sigmaEDist (X := X) ⟨i, x⟩ ⟨i, y⟩ = edist x y := by
  classical
  simp [sigmaEDist]

@[simp]
theorem sigmaEDist_mk_ne {i j : ι} (h : i ≠ j) (x : X i) (y : X j) :
    sigmaEDist (X := X) ⟨i, x⟩ ⟨j, y⟩ = ⊤ := by
  classical
  simp [sigmaEDist, h]

theorem sigmaEDist_self (p : Σ i, X i) : sigmaEDist p p = 0 := by
  rcases p with ⟨i, x⟩
  simp

theorem sigmaEDist_comm (p q : Σ i, X i) : sigmaEDist p q = sigmaEDist q p := by
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  by_cases h : i = j
  · subst h
    simp [edist_comm]
  · simp [h, Ne.symm h]

theorem sigmaEDist_triangle (p q r : Σ i, X i) :
    sigmaEDist p r ≤ sigmaEDist p q + sigmaEDist q r := by
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  rcases r with ⟨k, z⟩
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst hij hjk
    simpa using edist_triangle x y z
  · subst hij
    simp [hjk]
  · subst hjk
    simp [hij]
  · by_cases hik : i = k
    · subst hik
      simp [hij]
    · simp [hij, hik]

variable (ι X) in
/-- The canonical `PseudoEMetricSpace` structure on a disjoint union `Σ i, X i`, placing distinct
summands at distance `⊤`. -/
@[instance_reducible]
noncomputable def sigmaPseudoEMetricSpace : PseudoEMetricSpace (Σ i, X i) :=
  PseudoEMetricSpace.ofEDist sigmaEDist sigmaEDist_self sigmaEDist_comm sigmaEDist_triangle

section SigmaInstance

attribute [local instance] sigmaPseudoEMetricSpace

@[simp]
theorem edist_sigmaMk_same (i : ι) (x y : X i) :
    edist (⟨i, x⟩ : Σ k, X k) ⟨i, y⟩ = edist x y :=
  sigmaEDist_mk_same i x y

@[simp]
theorem edist_sigmaMk_ne {i j : ι} (h : i ≠ j) (x : X i) (y : X j) :
    edist (⟨i, x⟩ : Σ k, X k) ⟨j, y⟩ = ⊤ :=
  sigmaEDist_mk_ne h x y

/-- Each canonical injection `Sigma.mk i : X i → Σ k, X k` is an isometry. -/
theorem isometry_sigmaMk (i : ι) : Isometry (Sigma.mk i : X i → Σ k, X k) :=
  fun x y ↦ edist_sigmaMk_same i x y

/-- A map from `Σ i, X i` to an extended pseudometric space is non-expanding iff each component
`g ∘ Sigma.mk i` is non-expanding. -/
theorem lipschitzWith_sigma_iff {Z : Type*} [PseudoEMetricSpace Z] (g : (Σ i, X i) → Z) :
    LipschitzWith 1 g ↔ ∀ i, LipschitzWith 1 (g ∘ Sigma.mk i) := by
  refine ⟨fun hg i x y ↦ ?_, fun hg ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
  · simpa only [Function.comp_apply, edist_sigmaMk_same] using hg ⟨i, x⟩ ⟨i, y⟩
  · by_cases hij : i = j
    · subst hij
      simpa using hg i x y
    · simp [hij]

end SigmaInstance

variable (ι X) in
/-- If each factor `X i` is a separated `EMetricSpace`, then `Σ i, X i` with `sigmaEDist` is an
`EMetricSpace`. -/
@[instance_reducible]
noncomputable def sigmaEMetricSpace {X : ι → Type*} [∀ i, EMetricSpace (X i)] :
    EMetricSpace (Σ i, X i) :=
  let _ := sigmaPseudoEMetricSpace ι X
  { eq_of_edist_eq_zero := by
      rintro ⟨i, x⟩ ⟨j, y⟩ h
      by_cases hij : i = j
      · subst hij
        rw [edist_sigmaMk_same] at h
        rw [eq_of_edist_eq_zero h]
      · rw [edist_sigmaMk_ne hij] at h
        exact absurd h ENNReal.top_ne_zero }

end Sigma

/-! ### Quotient Extended Pseudometric via Finite Chains -/

section Quotient

variable {X : Type*} {Y : Type*} [PseudoEMetricSpace X]

omit [PseudoEMetricSpace X] in
/-- A finite sequence of point pairs `((x₀, y₀), ..., (xₙ₋₁, yₙ₋₁))` in `X × X` chained along the
fibers of `p : X → Y` from `z` to `w`. -/
def IsQuotientChain (p : X → Y) : Y → Y → List (X × X) → Prop
  | z, w, [] => z = w
  | z, w, (x, y) :: rest => p x = z ∧ IsQuotientChain p (p y) w rest

omit [PseudoEMetricSpace X] in
@[simp]
theorem isQuotientChain_nil (p : X → Y) (z w : Y) :
    IsQuotientChain p z w [] ↔ z = w := Iff.rfl

omit [PseudoEMetricSpace X] in
@[simp]
theorem isQuotientChain_cons (p : X → Y) (z w : Y) (x y : X) (rest : List (X × X)) :
    IsQuotientChain p z w ((x, y) :: rest) ↔ p x = z ∧ IsQuotientChain p (p y) w rest := Iff.rfl

/-- Total distance cost of a list of pairs in `X × X`. -/
noncomputable def chainCost {X : Type*} [EDist X] : List (X × X) → ℝ≥0∞
  | [] => 0
  | (x, y) :: rest => edist x y + chainCost rest

@[simp]
theorem chainCost_nil {X : Type*} [EDist X] : chainCost (X := X) [] = 0 := rfl

@[simp]
theorem chainCost_cons {X : Type*} [EDist X] (x y : X) (rest : List (X × X)) :
    chainCost ((x, y) :: rest) = edist x y + chainCost rest := rfl

omit [PseudoEMetricSpace X] in
theorem isQuotientChain_append {p : X → Y} {z w u : Y} {l₁ l₂ : List (X × X)}
    (h₁ : IsQuotientChain p z w l₁) (h₂ : IsQuotientChain p w u l₂) :
    IsQuotientChain p z u (l₁ ++ l₂) := by
  induction l₁ generalizing z with
  | nil =>
    obtain rfl : z = w := h₁
    exact h₂
  | cons a rest ih =>
    rcases a with ⟨x, y⟩
    exact ⟨h₁.1, ih h₁.2⟩

theorem chainCost_append {X : Type*} [EDist X] (l₁ l₂ : List (X × X)) :
    chainCost (l₁ ++ l₂) = chainCost l₁ + chainCost l₂ := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨x, y⟩
    simp [ih, add_assoc]

omit [PseudoEMetricSpace X] in
theorem isQuotientChain_reverse {p : X → Y} {z w : Y} {l : List (X × X)}
    (h : IsQuotientChain p z w l) :
    IsQuotientChain p w z (l.reverse.map Prod.swap) := by
  induction l generalizing z with
  | nil =>
    obtain rfl : z = w := h
    simp
  | cons a rest ih =>
    rcases a with ⟨x, y⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Prod.swap_prod_mk]
    exact isQuotientChain_append (ih h.2) ⟨rfl, h.1⟩

theorem chainCost_reverse {l : List (X × X)} :
    chainCost (l.reverse.map Prod.swap) = chainCost l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨x, y⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Prod.swap_prod_mk,
      chainCost_append, chainCost_cons, chainCost_nil, add_zero, ih, edist_comm, add_comm]

/-- The quotient extended distance on `Y` induced by `p : X → Y`, defined as the infimum of
`chainCost l` over all `p`-chains `l` from `z` to `w`. -/
noncomputable def quotientEDist (p : X → Y) (z w : Y) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ l : List (X × X), IsQuotientChain p z w l ∧ chainCost l = c }

theorem quotientEDist_le_of_chain {p : X → Y} {z w : Y} {l : List (X × X)}
    (hl : IsQuotientChain p z w l) :
    quotientEDist p z w ≤ chainCost l :=
  sInf_le ⟨l, hl, rfl⟩

theorem quotientEDist_self (p : X → Y) (z : Y) : quotientEDist p z z = 0 :=
  le_antisymm (by simpa using quotientEDist_le_of_chain (p := p) (l := []) rfl) bot_le

theorem quotientEDist_comm (p : X → Y) (z w : Y) :
    quotientEDist p z w = quotientEDist p w z := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨l, hl, rfl⟩
    rw [← chainCost_reverse]
    exact quotientEDist_le_of_chain (isQuotientChain_reverse hl)
  · rintro _ ⟨l, hl, rfl⟩
    rw [← chainCost_reverse]
    exact quotientEDist_le_of_chain (isQuotientChain_reverse hl)

theorem quotientEDist_triangle (p : X → Y) (z w u : Y) :
    quotientEDist p z u ≤ quotientEDist p z w + quotientEDist p w u := by
  set A : Set ℝ≥0∞ := { c | ∃ l, IsQuotientChain p z w l ∧ chainCost l = c }
  set B : Set ℝ≥0∞ := { c | ∃ l, IsQuotientChain p w u l ∧ chainCost l = c }
  change quotientEDist p z u ≤ sInf A + sInf B
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · by_cases hBtop : sInf B = ⊤
      · simp [hBtop]
      rw [← tsub_le_iff_right]
      refine le_sInf fun a ha ↦ ?_
      rcases ha with ⟨l₁, hl₁, rfl⟩
      by_cases hatop : chainCost l₁ = ⊤
      · simp [hatop]
      rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
      refine le_sInf fun b hb ↦ ?_
      rcases hb with ⟨l₂, hl₂, rfl⟩
      rw [tsub_le_iff_right, add_comm]
      exact (quotientEDist_le_of_chain (isQuotientChain_append hl₁ hl₂)).trans_eq
        (chainCost_append l₁ l₂)
    · rw [Set.not_nonempty_iff_eq_empty.mp hB, sInf_empty]
      simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, sInf_empty]
    simp

/-- For a surjective map `p : X → Y`, `quotientEDist p z w` equals the infimum over nonempty
`p`-chains from `z` to `w`. -/
theorem quotientEDist_eq_sInf_nonempty {p : X → Y} (hp : Function.Surjective p) (z w : Y) :
    quotientEDist p z w =
      sInf { c : ℝ≥0∞ |
        ∃ l : List (X × X), l ≠ [] ∧ IsQuotientChain p z w l ∧ chainCost l = c } := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨l, _, hl, rfl⟩
    exact quotientEDist_le_of_chain hl
  · refine le_sInf ?_
    rintro _ ⟨l, hl, rfl⟩
    cases l with
    | nil =>
      obtain rfl : z = w := hl
      obtain ⟨x, rfl⟩ := hp z
      have hmem :
          (0 : ℝ≥0∞) ∈
            { c : ℝ≥0∞ |
              ∃ l : List (X × X), l ≠ [] ∧ IsQuotientChain p (p x) (p x) l ∧ chainCost l = c } :=
        ⟨[(x, x)], by simp, ⟨rfl, rfl⟩, by simp⟩
      exact (sInf_le hmem).trans_eq (by simp)
    | cons a rest =>
      exact sInf_le ⟨a :: rest, by simp, hl, rfl⟩

variable (p : X → Y) in
/-- The quotient extended pseudometric space structure on `Y` induced by `p : X → Y`. -/
@[instance_reducible]
noncomputable def quotientPseudoEMetricSpace : PseudoEMetricSpace Y :=
  PseudoEMetricSpace.ofEDist (quotientEDist p) (quotientEDist_self p)
    (quotientEDist_comm p) (quotientEDist_triangle p)

section QuotientUniversal

/-- With `quotientPseudoEMetricSpace p`, the quotient map `p : X → Y` is non-expanding. -/
theorem lipschitzWith_quotient (p : X → Y) :
    @LipschitzWith X Y _ (quotientPseudoEMetricSpace p) 1 p := by
  let _ := quotientPseudoEMetricSpace p
  intro x₁ x₂
  change quotientEDist p (p x₁) (p x₂) ≤ 1 * edist x₁ x₂
  simpa only [ENNReal.coe_one, one_mul, chainCost_cons, chainCost_nil, add_zero] using
    quotientEDist_le_of_chain (p := p) (z := p x₁) (w := p x₂) (l := [(x₁, x₂)]) ⟨rfl, rfl⟩

/-- Universal property of the quotient extended pseudometric: `g : Y → Z` is non-expanding iff
`g ∘ p` is non-expanding. -/
theorem lipschitzWith_quotient_iff {Z : Type*} [PseudoEMetricSpace Z] (p : X → Y) (g : Y → Z) :
    @LipschitzWith Y Z (quotientPseudoEMetricSpace p) _ 1 g ↔ LipschitzWith 1 (g ∘ p) := by
  let _ := quotientPseudoEMetricSpace p
  refine ⟨fun hg ↦ by simpa only [mul_one] using hg.comp (lipschitzWith_quotient p), fun hgp ↦ ?_⟩
  refine LipschitzWith.of_edist_le fun z w ↦ le_sInf ?_
  rintro _ ⟨l, hl, rfl⟩
  induction l generalizing z with
  | nil =>
    obtain rfl : z = w := hl
    simp
  | cons a rest ih =>
    rcases a with ⟨x, y⟩
    rcases hl with ⟨rfl, hrest⟩
    calc
      edist (g (p x)) (g w) ≤ edist (g (p x)) (g (p y)) + edist (g (p y)) (g w) :=
        edist_triangle _ _ _
      _ ≤ edist x y + chainCost rest := by
        refine add_le_add ?_ (ih (p y) hrest)
        simpa only [Function.comp_apply, ENNReal.coe_one, one_mul] using hgp x y
      _ = chainCost ((x, y) :: rest) := rfl

end QuotientUniversal

end Quotient

/-! ### Path-Infimum Extended Pseudometrics -/

section PathInf

variable {X : Type*}

/-- The final vertex reached by starting at `z` and traversing the vertex list `xs`. -/
def pathEnd (z : X) : List X → X
  | [] => z
  | y :: rest => pathEnd y rest

@[simp]
theorem pathEnd_nil (z : X) : pathEnd z [] = z := rfl

@[simp]
theorem pathEnd_cons (z y : X) (rest : List X) : pathEnd z (y :: rest) = pathEnd y rest := rfl

theorem pathEnd_append (z : X) (xs ys : List X) :
    pathEnd z (xs ++ ys) = pathEnd (pathEnd z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons y rest ih => simp [ih]

/-- Total edge cost of traversing `xs` starting from `z` under step cost `c : X → X → ℝ≥0∞`. -/
noncomputable def pathCost (c : X → X → ℝ≥0∞) (z : X) : List X → ℝ≥0∞
  | [] => 0
  | y :: rest => c z y + pathCost c y rest

@[simp]
theorem pathCost_nil (c : X → X → ℝ≥0∞) (z : X) : pathCost c z [] = 0 := rfl

@[simp]
theorem pathCost_cons (c : X → X → ℝ≥0∞) (z y : X) (rest : List X) :
    pathCost c z (y :: rest) = c z y + pathCost c y rest := rfl

theorem pathCost_append (c : X → X → ℝ≥0∞) (z : X) (xs ys : List X) :
    pathCost c z (xs ++ ys) = pathCost c z xs + pathCost c (pathEnd z xs) ys := by
  induction xs generalizing z with
  | nil => simp
  | cons y rest ih => simp [ih, add_assoc]

theorem exists_reverse_pathCost_eq {c : X → X → ℝ≥0∞} (hc : ∀ x y, c x y = c y x)
    (z : X) (xs : List X) :
    ∃ ys : List X, pathEnd (pathEnd z xs) ys = z ∧
      pathCost c (pathEnd z xs) ys = pathCost c z xs := by
  induction xs generalizing z with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons y rest ih =>
    rcases ih y with ⟨ys, hEnd, hCost⟩
    refine ⟨ys ++ [z], ?_, ?_⟩
    · simp [pathEnd_append, hEnd]
    · simp [pathCost_append, hEnd, hCost, hc y z, add_comm]

/-- The path-infimum distance `d_c(z, w)` induced by a step cost `c : X → X → ℝ≥0∞`, defined as
the infimum of `pathCost c z xs` over all finite vertex sequences `xs` ending at `w`. -/
noncomputable def pathInfEDist (c : X → X → ℝ≥0∞) (z w : X) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ xs : List X, pathEnd z xs = w ∧ pathCost c z xs = r }

theorem pathInfEDist_le_of_path {c : X → X → ℝ≥0∞} {z w : X} {xs : List X}
    (hxs : pathEnd z xs = w) :
    pathInfEDist c z w ≤ pathCost c z xs :=
  sInf_le ⟨xs, hxs, rfl⟩

theorem pathInfEDist_le (c : X → X → ℝ≥0∞) (z w : X) : pathInfEDist c z w ≤ c z w := by
  simpa using pathInfEDist_le_of_path (c := c) (z := z) (w := w) (xs := [w]) rfl

theorem pathInfEDist_self (c : X → X → ℝ≥0∞) (z : X) : pathInfEDist c z z = 0 :=
  le_antisymm (by simpa using pathInfEDist_le_of_path (c := c) (z := z) (xs := []) rfl) bot_le

theorem pathInfEDist_comm {c : X → X → ℝ≥0∞} (hc : ∀ x y, c x y = c y x) (z w : X) :
    pathInfEDist c z w = pathInfEDist c w z := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨xs, hxs, rfl⟩
    rcases exists_reverse_pathCost_eq hc w xs with ⟨ys, hEnd, hCost⟩
    rw [hxs] at hEnd hCost
    rw [← hCost]
    exact pathInfEDist_le_of_path hEnd
  · rintro _ ⟨xs, hxs, rfl⟩
    rcases exists_reverse_pathCost_eq hc z xs with ⟨ys, hEnd, hCost⟩
    rw [hxs] at hEnd hCost
    rw [← hCost]
    exact pathInfEDist_le_of_path hEnd

theorem pathInfEDist_triangle (c : X → X → ℝ≥0∞) (z w u : X) :
    pathInfEDist c z u ≤ pathInfEDist c z w + pathInfEDist c w u := by
  set A : Set ℝ≥0∞ := { r | ∃ xs : List X, pathEnd z xs = w ∧ pathCost c z xs = r }
  set B : Set ℝ≥0∞ := { r | ∃ ys : List X, pathEnd w ys = u ∧ pathCost c w ys = r }
  change pathInfEDist c z u ≤ sInf A + sInf B
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · by_cases hBtop : sInf B = ⊤
      · simp [hBtop]
      rw [← tsub_le_iff_right]
      refine le_sInf fun a ha ↦ ?_
      rcases ha with ⟨xs, hxs, rfl⟩
      by_cases hatop : pathCost c z xs = ⊤
      · simp [hatop]
      rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
      refine le_sInf fun b hb ↦ ?_
      rcases hb with ⟨ys, hys, rfl⟩
      rw [tsub_le_iff_right, add_comm]
      refine (pathInfEDist_le_of_path (xs := xs ++ ys) ?_).trans_eq ?_
      · simp [pathEnd_append, hxs, hys]
      · simp [pathCost_append, hxs]
    · rw [Set.not_nonempty_iff_eq_empty.mp hB, sInf_empty]
      simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, sInf_empty]
    simp

/-- The extended pseudometric space on `X` induced by the path-infimum of a symmetric step cost
`c : X → X → ℝ≥0∞`. -/
@[instance_reducible]
noncomputable def pathInfPseudoEMetricSpace (c : X → X → ℝ≥0∞) (hc : ∀ x y, c x y = c y x) :
    PseudoEMetricSpace X :=
  PseudoEMetricSpace.ofEDist (pathInfEDist c) (pathInfEDist_self c)
    (pathInfEDist_comm hc) (pathInfEDist_triangle c)

/-- A map `g : X → Z` is non-expanding with respect to `pathInfPseudoEMetricSpace c hc` iff it
is bounded pointwise by the step cost `c`. -/
theorem lipschitzWith_pathInf_iff {Z : Type*} [PseudoEMetricSpace Z] (c : X → X → ℝ≥0∞)
    (hc : ∀ x y, c x y = c y x) (g : X → Z) :
    @LipschitzWith X Z (pathInfPseudoEMetricSpace c hc) _ 1 g ↔
      ∀ x y, edist (g x) (g y) ≤ c x y := by
  let _ := pathInfPseudoEMetricSpace c hc
  refine ⟨fun hg x y ↦ ?_, fun hgc ↦ LipschitzWith.of_edist_le fun z w ↦ le_sInf ?_⟩
  · refine le_trans ?_ (pathInfEDist_le c x y)
    have hxy := hg x y
    simp only [ENNReal.coe_one, one_mul] at hxy
    exact hxy
  · rintro _ ⟨xs, hxs, rfl⟩
    induction xs generalizing z with
    | nil =>
      obtain rfl : z = w := hxs
      simp
    | cons y rest ih =>
      calc
        edist (g z) (g w) ≤ edist (g z) (g y) + edist (g y) (g w) := edist_triangle _ _ _
        _ ≤ c z y + pathCost c y rest := add_le_add (hgc z y) (ih y hxs)
        _ = pathCost c z (y :: rest) := rfl

/-- Step cost on `Y` induced by taking infima over fibers of `p : X → Y`. -/
noncomputable def quotientStepCost {Y : Type*} [PseudoEMetricSpace X] (p : X → Y) (u v : Y) :
    ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ x y : X, p x = u ∧ p y = v ∧ edist x y = r }

theorem quotientStepCost_comm {Y : Type*} [PseudoEMetricSpace X] (p : X → Y) (u v : Y) :
    quotientStepCost p u v = quotientStepCost p v u := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨x, y, rfl, rfl, rfl⟩
    rw [edist_comm]
    exact sInf_le ⟨y, x, rfl, rfl, rfl⟩
  · rintro _ ⟨x, y, rfl, rfl, rfl⟩
    rw [edist_comm]
    exact sInf_le ⟨y, x, rfl, rfl, rfl⟩

/-- The quotient extended pseudometric `quotientEDist p` coincides with the path-infimum distance
`pathInfEDist (quotientStepCost p)`. -/
theorem quotientEDist_eq_pathInfEDist {Y : Type*} [PseudoEMetricSpace X] (p : X → Y) (z w : Y) :
    quotientEDist p z w = pathInfEDist (quotientStepCost p) z w := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨xs, hxs, rfl⟩
    induction xs generalizing z with
    | nil =>
      obtain rfl : z = w := hxs
      simp [quotientEDist_self]
    | cons v rest ih =>
      have hstep : quotientEDist p z v ≤ quotientStepCost p z v := by
        refine le_sInf ?_
        rintro _ ⟨x, y, hx, hy, rfl⟩
        exact (quotientEDist_le_of_chain (p := p) (z := z) (w := v) (l := [(x, y)])
          ⟨hx, hy⟩).trans_eq (by simp)
      calc
        quotientEDist p z w ≤ quotientEDist p z v + quotientEDist p v w :=
          quotientEDist_triangle p z v w
        _ ≤ quotientStepCost p z v + pathCost (quotientStepCost p) v rest :=
          add_le_add hstep (ih v hxs)
        _ = pathCost (quotientStepCost p) z (v :: rest) := rfl
  · rintro _ ⟨l, hl, rfl⟩
    induction l generalizing z with
    | nil =>
      obtain rfl : z = w := hl
      simp [pathInfEDist_self]
    | cons a rest ih =>
      rcases a with ⟨x, y⟩
      rcases hl with ⟨rfl, hrest⟩
      have hstep : pathInfEDist (quotientStepCost p) (p x) (p y) ≤ edist x y :=
        (pathInfEDist_le (quotientStepCost p) (p x) (p y)).trans
          (sInf_le ⟨x, y, rfl, rfl, rfl⟩)
      calc
        pathInfEDist (quotientStepCost p) (p x) w
          ≤ pathInfEDist (quotientStepCost p) (p x) (p y) +
              pathInfEDist (quotientStepCost p) (p y) w :=
          pathInfEDist_triangle _ _ _ _
        _ ≤ edist x y + chainCost rest := add_le_add hstep (ih (p y) hrest)
        _ = chainCost ((x, y) :: rest) := rfl

end PathInf

/-! ### Amalgamations (Wedges) on a Shared Carrier -/

section Wedge

variable {ι X : Type*}

/-- Pointwise infimum step cost across an indexed family of extended pseudometrics on `X`. -/
noncomputable def wedgeStepCost (d : ι → PseudoEMetricSpace X) (x y : X) : ℝ≥0∞ :=
  ⨅ i : ι, @edist X (d i).toEDist x y

theorem wedgeStepCost_comm (d : ι → PseudoEMetricSpace X) (x y : X) :
    wedgeStepCost d x y = wedgeStepCost d y x := by
  refine iInf_congr fun i ↦ ?_
  let _ := d i
  exact edist_comm x y

/-- The indexed wedge extended pseudometric distance `⋁ i, (X, d i)` on `X`. -/
noncomputable def indexedWedgeEDist (d : ι → PseudoEMetricSpace X) (z w : X) : ℝ≥0∞ :=
  pathInfEDist (wedgeStepCost d) z w

/-- The indexed wedge `PseudoEMetricSpace` structure on `X` induced by a family `d`. -/
@[instance_reducible]
noncomputable def indexedWedgePseudoEMetricSpace (d : ι → PseudoEMetricSpace X) :
    PseudoEMetricSpace X :=
  pathInfPseudoEMetricSpace (wedgeStepCost d) (wedgeStepCost_comm d)

theorem indexedWedgeEDist_le (d : ι → PseudoEMetricSpace X) (i : ι) (x y : X) :
    indexedWedgeEDist d x y ≤ @edist X (d i).toEDist x y :=
  (pathInfEDist_le (wedgeStepCost d) x y).trans (iInf_le (fun j ↦ @edist X (d j).toEDist x y) i)

/-- The indexed wedge distance equals the quotient extended pseudometric of the canonical
projection `Sigma.snd : (Σ i, X) → X` from the disjoint union of the spaces `(X, d i)`. -/
theorem indexedWedgeEDist_eq_quotientEDist (d : ι → PseudoEMetricSpace X) (z w : X) :
    indexedWedgeEDist d z w =
      @quotientEDist (Σ _ : ι, X) X (@sigmaPseudoEMetricSpace ι (fun _ ↦ X) d)
        Sigma.snd z w := by
  let σInst := @sigmaPseudoEMetricSpace ι (fun _ ↦ X) d
  rw [@quotientEDist_eq_pathInfEDist (Σ _ : ι, X) X σInst Sigma.snd z w]
  have hstep :
      @quotientStepCost (Σ _ : ι, X) X σInst Sigma.snd = wedgeStepCost d := by
    funext u v
    refine le_antisymm ?_ ?_
    · refine le_iInf fun i ↦ ?_
      refine sInf_le ⟨⟨i, u⟩, ⟨i, v⟩, rfl, rfl, ?_⟩
      exact @sigmaEDist_mk_same ι (fun _ ↦ X) d i u v
    · refine le_sInf ?_
      rintro _ ⟨⟨i, u'⟩, ⟨j, v'⟩, rfl, rfl, rfl⟩
      by_cases hij : i = j
      · subst hij
        change wedgeStepCost d u' v' ≤ @edist (Σ _ : ι, X) σInst.toEDist ⟨i, u'⟩ ⟨i, v'⟩
        rw [show @edist (Σ _ : ι, X) σInst.toEDist ⟨i, u'⟩ ⟨i, v'⟩ = @edist X (d i).toEDist u' v'
          from @sigmaEDist_mk_same ι (fun _ ↦ X) d i u' v']
        exact iInf_le (fun k ↦ @edist X (d k).toEDist u' v') i
      · change wedgeStepCost d u' v' ≤ @edist (Σ _ : ι, X) σInst.toEDist ⟨i, u'⟩ ⟨j, v'⟩
        rw [show @edist (Σ _ : ι, X) σInst.toEDist ⟨i, u'⟩ ⟨j, v'⟩ = ⊤
          from @sigmaEDist_mk_ne ι (fun _ ↦ X) d i j hij u' v']
        exact le_top
  rw [hstep]
  rfl

/-- Universal property of the indexed wedge: `g : X → Z` is non-expanding on the wedge iff it
is non-expanding for every factor `d i`. -/
theorem lipschitzWith_indexedWedge_iff {Z : Type*} [PseudoEMetricSpace Z]
    (d : ι → PseudoEMetricSpace X) (g : X → Z) :
    @LipschitzWith X Z (indexedWedgePseudoEMetricSpace d) _ 1 g ↔
      ∀ i : ι, @LipschitzWith X Z (d i) _ 1 g := by
  rw [indexedWedgePseudoEMetricSpace, lipschitzWith_pathInf_iff]
  constructor
  · intro hg i x y
    simpa only [ENNReal.coe_one, one_mul] using
      (hg x y).trans (iInf_le (fun j ↦ @edist X (d j).toEDist x y) i)
  · intro hg x y
    refine le_iInf fun i ↦ ?_
    simpa only [ENNReal.coe_one, one_mul] using hg i x y

/-- Binary wedge extended pseudometric distance `(X, d₁) ∨ (X, d₂)` on `X`. -/
noncomputable def wedgeEDist (d₁ d₂ : PseudoEMetricSpace X) (z w : X) : ℝ≥0∞ :=
  pathInfEDist (fun x y ↦ min (@edist X d₁.toEDist x y) (@edist X d₂.toEDist x y)) z w

theorem wedgeEDist_eq_indexedWedgeEDist (d₁ d₂ : PseudoEMetricSpace X) (z w : X) :
    wedgeEDist d₁ d₂ z w = indexedWedgeEDist (fun b : Bool ↦ cond b d₁ d₂) z w := by
  have hcost : (fun x y : X ↦ min (@edist X d₁.toEDist x y) (@edist X d₂.toEDist x y)) =
      wedgeStepCost (fun b : Bool ↦ cond b d₁ d₂) := by
    funext x y
    rw [wedgeStepCost, iInf_bool_eq]
  simp [wedgeEDist, indexedWedgeEDist, hcost]

/-- The binary wedge `PseudoEMetricSpace` structure `(X, d₁) ∨ (X, d₂)`. -/
@[instance_reducible]
noncomputable def wedgePseudoEMetricSpace (d₁ d₂ : PseudoEMetricSpace X) : PseudoEMetricSpace X :=
  pathInfPseudoEMetricSpace (fun x y ↦ min (@edist X d₁.toEDist x y) (@edist X d₂.toEDist x y))
    (fun x y ↦ by
      let _ := d₁
      have h1 : @edist X d₁.toEDist x y = @edist X d₁.toEDist y x := edist_comm x y
      let _ := d₂
      have h2 : @edist X d₂.toEDist x y = @edist X d₂.toEDist y x := edist_comm x y
      rw [h1, h2])

theorem wedgeEDist_le_left (d₁ d₂ : PseudoEMetricSpace X) (x y : X) :
    wedgeEDist d₁ d₂ x y ≤ @edist X d₁.toEDist x y := by
  rw [wedgeEDist_eq_indexedWedgeEDist]
  exact indexedWedgeEDist_le _ true x y

theorem wedgeEDist_le_right (d₁ d₂ : PseudoEMetricSpace X) (x y : X) :
    wedgeEDist d₁ d₂ x y ≤ @edist X d₂.toEDist x y := by
  rw [wedgeEDist_eq_indexedWedgeEDist]
  exact indexedWedgeEDist_le _ false x y

/-- Universal property of the binary wedge: `g : X → Z` is non-expanding on `(X, d₁) ∨ (X, d₂)` iff
it is non-expanding for both `d₁` and `d₂`. -/
theorem lipschitzWith_wedge_iff {Z : Type*} [PseudoEMetricSpace Z]
    (d₁ d₂ : PseudoEMetricSpace X) (g : X → Z) :
    @LipschitzWith X Z (wedgePseudoEMetricSpace d₁ d₂) _ 1 g ↔
      @LipschitzWith X Z d₁ _ 1 g ∧ @LipschitzWith X Z d₂ _ 1 g := by
  rw [wedgePseudoEMetricSpace, lipschitzWith_pathInf_iff]
  constructor
  · intro hg
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simpa only [ENNReal.coe_one, one_mul] using (hg x y).trans (min_le_left _ _)
    · simpa only [ENNReal.coe_one, one_mul] using (hg x y).trans (min_le_right _ _)
  · rintro ⟨h₁, h₂⟩ x y
    refine le_min ?_ ?_
    · simpa only [ENNReal.coe_one, one_mul] using h₁ x y
    · simpa only [ENNReal.coe_one, one_mul] using h₂ x y

end Wedge

/-! ### Cycle-Free Shortest-Path Attainment on Finite Carriers -/

section FiniteAttainment

private lemma exists_nodup_le_pathCost_aux {X : Type*} (c : X → X → ℝ≥0∞) :
    ∀ (n : ℕ) (z : X) (xs : List X), xs.length ≤ n →
      ∃ xs' : List X, (z :: xs').Nodup ∧ pathEnd z xs' = pathEnd z xs ∧
        pathCost c z xs' ≤ pathCost c z xs ∧ ∀ u ∈ xs', u ∈ xs
  | _, z, [], _ => ⟨[], List.nodup_singleton z, rfl, le_refl _, fun _ h ↦ h⟩
  | 0, z, _ :: _, hlen => False.elim (Nat.not_succ_le_zero _ hlen)
  | n + 1, z, y :: rest, hlen => by
    classical
    by_cases hz : z ∈ y :: rest
    · obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hz
      have hl2_len : l₂.length ≤ n := by
        have hsum := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at hsum hlen
        omega
      rcases exists_nodup_le_pathCost_aux c n z l₂ hl2_len with
        ⟨xs', hnd, hend, hcost, hsub⟩
      refine ⟨xs', hnd, ?_, ?_, fun u hu ↦ ?_⟩
      · rw [hend, heq, pathEnd_append, pathEnd_cons]
      · refine hcost.trans ?_
        rw [heq, pathCost_append, pathCost_cons]
        exact le_trans le_add_self le_add_self
      · have hmem : u ∈ l₁ ++ z :: l₂ :=
          List.mem_append.mpr (Or.inr (List.mem_cons_of_mem z (hsub u hu)))
        rwa [← heq] at hmem
    · have hrest_len : rest.length ≤ n := by
        simp only [List.length_cons] at hlen
        omega
      rcases exists_nodup_le_pathCost_aux c n y rest hrest_len with
        ⟨rest', hnd, hend, hcost, hsub⟩
      refine ⟨y :: rest', ?_, hend, ?_, fun u hu ↦ ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hmem ↦ hz ?_, hnd⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (hsub z hmem')
      · exact add_le_add (le_refl (c z y)) hcost
      · rcases List.mem_cons.mp hu with rfl | hmem'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (hsub u hmem')

/-- Every vertex path in `X` can be shortened to a cycle-free (`Nodup`) path with the same
endpoints and no greater cost. -/
theorem exists_nodup_le_pathCost {X : Type*} (c : X → X → ℝ≥0∞) (z : X) (xs : List X) :
    ∃ xs' : List X, (z :: xs').Nodup ∧ pathEnd z xs' = pathEnd z xs ∧
      pathCost c z xs' ≤ pathCost c z xs := by
  rcases exists_nodup_le_pathCost_aux c xs.length z xs le_rfl with ⟨xs', h1, h2, h3, _⟩
  exact ⟨xs', h1, h2, h3⟩

/-- On a finite type `X`, the path-infimum `pathInfEDist c z w` is attained by a cycle-free
(`Nodup`) vertex path from `z` to `w`. -/
theorem exists_nodup_pathCost_eq_pathInfEDist {X : Type*} [Finite X] (c : X → X → ℝ≥0∞)
    (z w : X) :
    ∃ xs : List X, (z :: xs).Nodup ∧ pathEnd z xs = w ∧
      pathCost c z xs = pathInfEDist c z w := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let S := { p : { l : List X // l.Nodup } //
    ∃ xs : List X, p.1 = z :: xs ∧ pathEnd z xs = w }
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Nonempty S := by
    by_cases hzw : z = w
    · subst hzw
      exact ⟨⟨⟨[z], List.nodup_singleton z⟩, [], rfl, rfl⟩⟩
    · refine ⟨⟨⟨[z, w], ?_⟩, [w], rfl, rfl⟩⟩
      simp [List.nodup_cons, hzw]
  obtain ⟨⟨⟨l, hnd⟩, xs₀, hl, hxs₀⟩, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun p : S ↦ pathCost c z p.1.1.tail)
      Finset.univ_nonempty
  dsimp only at hl
  have htail : l.tail = xs₀ := by rw [hl]; rfl
  have hnd' : (z :: xs₀).Nodup := hl ▸ hnd
  have hsInf_eq : pathCost c z xs₀ = pathInfEDist c z w := by
    refine le_antisymm ?_ (pathInfEDist_le_of_path hxs₀)
    refine le_sInf ?_
    rintro _ ⟨xs, hxs, rfl⟩
    obtain ⟨xs', hnd'', hend', hcost'⟩ := exists_nodup_le_pathCost c z xs
    let p : S := ⟨⟨z :: xs', hnd''⟩, xs', rfl, hend'.trans hxs⟩
    have hmin' := hmin p (Finset.mem_univ p)
    dsimp only at hmin'
    rw [htail] at hmin'
    exact hmin'.trans hcost'
  exact ⟨xs₀, hnd', hxs₀, hsInf_eq⟩

/-- Cost of a sequence of vertex-and-metric-index steps `(x_{k+1}, i_k)` starting from `z`. -/
noncomputable def wedgeStepsCost {ι X : Type*} (d : ι → PseudoEMetricSpace X) (z : X) :
    List (X × ι) → ℝ≥0∞
  | [] => 0
  | (y, i) :: rest => @edist X (d i).toEDist z y + wedgeStepsCost d y rest

@[simp]
theorem wedgeStepsCost_nil {ι X : Type*} (d : ι → PseudoEMetricSpace X) (z : X) :
    wedgeStepsCost d z [] = 0 := rfl

@[simp]
theorem wedgeStepsCost_cons {ι X : Type*} (d : ι → PseudoEMetricSpace X) (z y : X) (i : ι)
    (rest : List (X × ι)) :
    wedgeStepsCost d z ((y, i) :: rest) = @edist X (d i).toEDist z y + wedgeStepsCost d y rest :=
  rfl

private lemma exists_wedgeStepsCost_eq_pathCost {ι X : Type*} [Finite ι] [Nonempty ι]
    (d : ι → PseudoEMetricSpace X) (z : X) (xs : List X) :
    ∃ steps : List (X × ι),
      steps.map Prod.fst = xs ∧ wedgeStepsCost d z steps = pathCost (wedgeStepCost d) z xs := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  induction xs generalizing z with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons y rest ih =>
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_min_image Finset.univ (fun j : ι ↦ @edist X (d j).toEDist z y)
        Finset.univ_nonempty
    have hi_eq : @edist X (d i).toEDist z y = wedgeStepCost d z y :=
      le_antisymm (le_iInf fun j ↦ hi j (Finset.mem_univ j))
        (iInf_le (fun j ↦ @edist X (d j).toEDist z y) i)
    obtain ⟨steps, hmap, hcost⟩ := ih y
    refine ⟨(y, i) :: steps, ?_, ?_⟩
    · simp [hmap]
    · simp [wedgeStepsCost_cons, pathCost_cons, hi_eq, hcost]

/-- On a finite set `X` with a finite nonempty family `(d_i)_{i ∈ ι}` of extended pseudometrics,
the wedge distance `indexedWedgeEDist d z w` is attained by a cycle-free sequence of steps with
explicit factor indices `i_k ∈ ι`. -/
theorem exists_nodup_wedge_eq {ι X : Type*} [Finite ι] [Nonempty ι] [Finite X]
    (d : ι → PseudoEMetricSpace X) (z w : X) :
    ∃ steps : List (X × ι),
      (z :: steps.map Prod.fst).Nodup ∧
      pathEnd z (steps.map Prod.fst) = w ∧
      wedgeStepsCost d z steps = indexedWedgeEDist d z w := by
  obtain ⟨xs, hnd, hend, hcost⟩ := exists_nodup_pathCost_eq_pathInfEDist (wedgeStepCost d) z w
  obtain ⟨steps, hmap, hsteps⟩ := exists_wedgeStepsCost_eq_pathCost d z xs
  refine ⟨steps, hmap ▸ hnd, hmap ▸ hend, hsteps.trans hcost⟩

end FiniteAttainment

/-! ### Finite Three-Point Wedge Witness -/

section Witness

private def finThreeDistA : Fin 3 → Fin 3 → ℝ≥0∞
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 10

private def finThreeDistB : Fin 3 → Fin 3 → ℝ≥0∞
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 10

private lemma finThreeDistA_self (x : Fin 3) : finThreeDistA x x = 0 := by
  fin_cases x <;> rfl

private lemma finThreeDistA_comm (x y : Fin 3) : finThreeDistA x y = finThreeDistA y x := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma finThreeDistA_tri (x y z : Fin 3) :
    finThreeDistA x z ≤ finThreeDistA x y + finThreeDistA y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [finThreeDistA] <;> norm_num

private lemma finThreeDistB_self (x : Fin 3) : finThreeDistB x x = 0 := by
  fin_cases x <;> rfl

private lemma finThreeDistB_comm (x y : Fin 3) : finThreeDistB x y = finThreeDistB y x := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma finThreeDistB_tri (x y z : Fin 3) :
    finThreeDistB x z ≤ finThreeDistB x y + finThreeDistB y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [finThreeDistB] <;> norm_num

/-- On `Fin 3`, the pointwise minimum of two extended metrics `d₁, d₂` fails the triangle
inequality (`10 > 1 + 1`), whereas `wedgeEDist d₁ d₂ 0 2 = 2` is attained by the cycle-free
path `[1, 2]`. -/
theorem finThreeWedge_witness :
    ∃ (d₁ d₂ : EMetricSpace (Fin 3)),
      min (@edist (Fin 3) d₁.toEDist 0 2) (@edist (Fin 3) d₂.toEDist 0 2) = 10 ∧
      min (@edist (Fin 3) d₁.toEDist 0 1) (@edist (Fin 3) d₂.toEDist 0 1) +
        min (@edist (Fin 3) d₁.toEDist 1 2) (@edist (Fin 3) d₂.toEDist 1 2) = 2 ∧
      wedgeEDist d₁.toPseudoEMetricSpace d₂.toPseudoEMetricSpace 0 2 = 2 ∧
      pathEnd (0 : Fin 3) [1, 2] = 2 ∧
      pathCost (fun x y ↦ min (@edist (Fin 3) d₁.toEDist x y) (@edist (Fin 3) d₂.toEDist x y))
        0 [1, 2] = 2 := by
  let p₁ : PseudoEMetricSpace (Fin 3) :=
    PseudoEMetricSpace.ofEDist finThreeDistA finThreeDistA_self
      finThreeDistA_comm finThreeDistA_tri
  let p₂ : PseudoEMetricSpace (Fin 3) :=
    PseudoEMetricSpace.ofEDist finThreeDistB finThreeDistB_self
      finThreeDistB_comm finThreeDistB_tri
  let d₁ : EMetricSpace (Fin 3) :=
    { p₁ with
      eq_of_edist_eq_zero := by
        intro x y h
        change finThreeDistA x y = 0 at h
        fin_cases x <;> fin_cases y <;> simp_all [finThreeDistA] }
  let d₂ : EMetricSpace (Fin 3) :=
    { p₂ with
      eq_of_edist_eq_zero := by
        intro x y h
        change finThreeDistB x y = 0 at h
        fin_cases x <;> fin_cases y <;> simp_all [finThreeDistB] }
  let c : Fin 3 → Fin 3 → ℝ≥0∞ :=
    fun x y ↦ min (@edist (Fin 3) d₁.toEDist x y) (@edist (Fin 3) d₂.toEDist x y)
  have hc01 : c 0 1 = 1 := by
    change min (finThreeDistA 0 1) (finThreeDistB 0 1) = 1
    norm_num [finThreeDistA, finThreeDistB]
  have hc12 : c 1 2 = 1 := by
    change min (finThreeDistA 1 2) (finThreeDistB 1 2) = 1
    norm_num [finThreeDistA, finThreeDistB]
  have hc02 : c 0 2 = 10 := by
    change min (finThreeDistA 0 2) (finThreeDistB 0 2) = 10
    norm_num [finThreeDistA, finThreeDistB]
  have hpath2 : pathCost c 0 [1, 2] = 2 := by
    simp only [pathCost_cons, pathCost_nil, add_zero, hc01, hc12]
    norm_num
  have hstep_ge : ∀ x y : Fin 3, x ≠ y → 1 ≤ c x y := by
    intro x y hxy
    change 1 ≤ min (finThreeDistA x y) (finThreeDistB x y)
    fin_cases x <;> fin_cases y <;> simp_all [finThreeDistA, finThreeDistB]
  have hcost_ge : ∀ xs : List (Fin 3), ∀ u : Fin 3, pathEnd u xs = 2 →
      u ≠ 2 → (1 : ℝ≥0∞) ≤ pathCost c u xs := by
    intro xs
    induction xs with
    | nil =>
      intro u hu hne
      exact False.elim (hne hu)
    | cons v rest ih =>
      intro u hu hne
      rw [pathCost_cons]
      by_cases huv : u = v
      · subst huv
        exact le_trans (ih u hu hne) le_add_self
      · exact le_trans (hstep_ge u v huv) le_self_add
  have hcost_0_2 : ∀ xs : List (Fin 3), pathEnd 0 xs = 2 → (2 : ℝ≥0∞) ≤ pathCost c 0 xs := by
    intro xs hxs
    cases xs with
    | nil => simp at hxs
    | cons v rest =>
      rw [pathCost_cons]
      fin_cases v
      · exact le_trans (by
          -- 0 -> 0 -> ... -> 2 still has cost >= 2 by applying to rest at 0
          have hsub : ∀ ys : List (Fin 3), pathEnd 0 ys = 2 → (2 : ℝ≥0∞) ≤ pathCost c 0 ys := by
            intro ys
            induction ys with
            | nil => intro h; simp at h
            | cons a ys' ihy =>
              intro h
              rw [pathCost_cons]
              fin_cases a
              · exact le_trans (ihy h) le_add_self
              · refine le_trans ?_ (add_le_add (hstep_ge 0 1 (by decide))
                  (hcost_ge ys' 1 h (by decide)))
                norm_num
              · have hc02' : (2 : ℝ≥0∞) ≤ c 0 2 := by rw [hc02]; norm_num
                exact le_trans hc02' le_self_add
          exact hsub rest hxs) le_add_self
      · refine le_trans ?_ (add_le_add (hstep_ge 0 1 (by decide))
          (hcost_ge rest 1 hxs (by decide)))
        norm_num
      · have hc02' : (2 : ℝ≥0∞) ≤ c 0 2 := by rw [hc02]; norm_num
        exact le_trans hc02' le_self_add
  refine ⟨d₁, d₂, hc02, by change c 0 1 + c 1 2 = 2; rw [hc01, hc12]; norm_num, ?_, rfl, hpath2⟩
  refine le_antisymm ?_ (le_sInf ?_)
  · exact (pathInfEDist_le_of_path (c := c) (z := 0) (w := 2) (xs := [1, 2]) rfl).trans_eq hpath2
  · rintro _ ⟨xs, hxs, rfl⟩
    exact hcost_0_2 xs hxs

end Witness

/-! ### Colimits and Cocompleteness of `EMetric.PseudoEMetricCat` -/

namespace PseudoEMetricCat

section Colimits

variable {J : Type v} [Category.{w} J]

/-- The discrete extended metric structure (`0` on diagonal, `⊤` off diagonal) on any type. -/
@[instance_reducible]
noncomputable def discretePseudoEMetric (X : Type u) : PseudoEMetricSpace X :=
  PseudoEMetricSpace.ofEDist (fun x y : X ↦ by classical exact if x = y then 0 else ⊤)
    (fun x ↦ by classical simp)
    (fun x y ↦ by
      classical
      by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      classical
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)

/-- The indiscrete extended pseudometric structure (`edist _ _ = 0`) on any type. -/
@[instance_reducible]
noncomputable def indiscretePseudoEMetric (X : Type u) : PseudoEMetricSpace X :=
  PseudoEMetricSpace.ofEDist (fun _ _ : X ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp)

/-- Equip any type `X` with the discrete extended metric (`0` on diagonal, `⊤` off diagonal). -/
noncomputable def discrete : Type u ⥤ PseudoEMetricCat.{u} where
  obj X := @of X (discretePseudoEMetric X)
  map {X Y} f :=
    @ofHomOfEDistLe X Y (discretePseudoEMetric X) (discretePseudoEMetric Y) (fun x ↦ f x)
      fun x₁ x₂ ↦ by
        classical
        change (if f x₁ = f x₂ then (0 : ℝ≥0∞) else ⊤) ≤ if x₁ = x₂ then 0 else ⊤
        by_cases h : x₁ = x₂
        · subst h; simp
        · simp [h]
  map_id _ := ext fun _ ↦ rfl
  map_comp _ _ := ext fun _ ↦ rfl

/-- Equip any type `X` with the indiscrete extended pseudometric (`edist _ _ = 0`). -/
noncomputable def indiscrete : Type u ⥤ PseudoEMetricCat.{u} where
  obj X := @of X (indiscretePseudoEMetric X)
  map {X Y} f :=
    @ofHomOfEDistLe X Y (indiscretePseudoEMetric X) (indiscretePseudoEMetric Y) (fun x ↦ f x)
      fun _ _ ↦ le_refl 0
  map_id _ := ext fun _ ↦ rfl
  map_comp _ _ := ext fun _ ↦ rfl

/-- The discrete functor is left adjoint to the forgetful functor `PseudoEMetricCat ⥤ Type u`. -/
noncomputable def adjDiscreteForget : discrete.{u} ⊣ forget PseudoEMetricCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ ↾fun x ↦ f x
          invFun := fun g ↦
            @ofHomOfEDistLe X Y (discretePseudoEMetric X) Y.str (fun x ↦ g x) fun x₁ x₂ ↦ by
              classical
              change edist (g x₁) (g x₂) ≤ if x₁ = x₂ then 0 else ⊤
              split_ifs with h
              · subst h; simp
              · exact le_top
          left_inv := fun f ↦ ext fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ ext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The forgetful functor `PseudoEMetricCat ⥤ Type u` is left adjoint to `indiscrete`. -/
noncomputable def adjForgetIndiscrete : forget PseudoEMetricCat.{u} ⊣ indiscrete.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            @ofHomOfEDistLe X Y X.str (indiscretePseudoEMetric Y) (fun x ↦ f x) fun _ _ ↦ by
              change (0 : ℝ≥0∞) ≤ edist _ _
              exact bot_le
          invFun := fun g ↦ ↾fun x ↦ g x
          left_inv := fun _ ↦ rfl
          right_inv := fun g ↦ ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ ext fun _ ↦ rfl }

instance instIsRightAdjointForget : (forget PseudoEMetricCat.{u}).IsRightAdjoint :=
  ⟨_, ⟨adjDiscreteForget⟩⟩

instance instIsLeftAdjointForget : (forget PseudoEMetricCat.{u}).IsLeftAdjoint :=
  ⟨_, ⟨adjForgetIndiscrete⟩⟩

/-- Given `F : J ⥤ PseudoEMetricCat` and a cocone `c` of underlying sets, the underlying type of
the induced extended pseudometric colimit cocone. -/
def coconePtOfCoconeForget {F : J ⥤ PseudoEMetricCat.{u}}
    (c : Cocone (F ⋙ forget PseudoEMetricCat.{u})) : Type u := c.pt

/-- Joint map from the disjoint union `Σ j, F.obj j` into `coconePtOfCoconeForget c`. -/
def coconeMap {F : J ⥤ PseudoEMetricCat.{u}}
    (c : Cocone (F ⋙ forget PseudoEMetricCat.{u})) :
    (Σ j : J, (F.obj j : Type u)) → coconePtOfCoconeForget c :=
  fun p ↦ c.ι.app p.1 p.2

/-- The quotient extended pseudometric structure on `coconePtOfCoconeForget c`. -/
@[instance_reducible]
noncomputable instance pseudoEMetricSpaceCoconePtOfCoconeForget
    {F : J ⥤ PseudoEMetricCat.{u}} (c : Cocone (F ⋙ forget PseudoEMetricCat.{u})) :
    PseudoEMetricSpace (coconePtOfCoconeForget c) :=
  let _ := EMetric.sigmaPseudoEMetricSpace J (fun j ↦ (F.obj j : Type u))
  EMetric.quotientPseudoEMetricSpace (coconeMap c)

/-- The cocone in `PseudoEMetricCat` lifting a cocone `c` of underlying types by equipping `c.pt`
with the quotient extended pseudometric along `coconeMap c`. -/
noncomputable def coconeOfCoconeForget {F : J ⥤ PseudoEMetricCat.{u}}
    (c : Cocone (F ⋙ forget PseudoEMetricCat.{u})) : Cocone F where
  pt := @of (coconePtOfCoconeForget c) (pseudoEMetricSpaceCoconePtOfCoconeForget c)
  ι :=
    { app := fun j ↦
        @ofHomOfEDistLe (F.obj j) (coconePtOfCoconeForget c) (F.obj j).str
          (pseudoEMetricSpaceCoconePtOfCoconeForget c) (fun x ↦ c.ι.app j x) fun x₁ x₂ ↦ by
            have hq :=
              (@EMetric.lipschitzWith_sigma_iff J (fun k ↦ (F.obj k : Type u))
                (fun k ↦ (F.obj k).str) (coconePtOfCoconeForget c)
                (pseudoEMetricSpaceCoconePtOfCoconeForget c) (coconeMap c)).mp
                (@EMetric.lipschitzWith_quotient (Σ k : J, (F.obj k : Type u))
                  (coconePtOfCoconeForget c)
                  (EMetric.sigmaPseudoEMetricSpace J (fun k ↦ (F.obj k : Type u)))
                  (coconeMap c)) j
            simpa only [Function.comp_apply, coconeMap, ENNReal.coe_one, one_mul] using
              hq x₁ x₂
      naturality := fun j j' φ ↦ ext fun x ↦ by
        change c.ι.app j' ((F.map φ) x) = c.ι.app j x
        exact ConcreteCategory.congr_hom (c.ι.naturality φ) x }

/-- If `c : Cocone (F ⋙ forget PseudoEMetricCat)` is a colimit cocone in `Type u`, then
`coconeOfCoconeForget c` is a colimit cocone in `PseudoEMetricCat`. -/
noncomputable def isColimitCoconeOfForget {F : J ⥤ PseudoEMetricCat.{u}}
    (c : Cocone (F ⋙ forget PseudoEMetricCat.{u})) (hc : IsColimit c) :
    IsColimit (coconeOfCoconeForget c) where
  desc s :=
    @ofHomOfEDistLe (coconePtOfCoconeForget c) s.pt (pseudoEMetricSpaceCoconePtOfCoconeForget c)
      s.pt.str (fun x ↦ hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) x) fun a b ↦ by
      let σInst := EMetric.sigmaPseudoEMetricSpace J (fun k ↦ (F.obj k : Type u))
      let _ := pseudoEMetricSpaceCoconePtOfCoconeForget c
      have hq : @LipschitzWith (coconePtOfCoconeForget c) (s.pt : Type u)
          (pseudoEMetricSpaceCoconePtOfCoconeForget c) s.pt.str 1
          (fun x ↦ hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) x) :=
        (@EMetric.lipschitzWith_quotient_iff (Σ k : J, (F.obj k : Type u))
          (coconePtOfCoconeForget c) σInst (s.pt : Type u) s.pt.str (coconeMap c)
          (fun x ↦ hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) x)).mpr
          ((@EMetric.lipschitzWith_sigma_iff J (fun k ↦ (F.obj k : Type u))
            (fun k ↦ (F.obj k).str) (s.pt : Type u) s.pt.str
            ((fun x ↦ hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) x) ∘
              coconeMap c)).mpr fun j ↦ by
            refine LipschitzWith.of_edist_le fun x₁ x₂ ↦ ?_
            have hfac (x : F.obj j) :
                hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) (c.ι.app j x) =
                  s.ι.app j x :=
              ConcreteCategory.congr_hom (hc.fac ((forget PseudoEMetricCat.{u}).mapCocone s) j) x
            change @edist (s.pt : Type u) s.pt.str.toEDist
                (hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) (c.ι.app j x₁))
                (hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) (c.ι.app j x₂)) ≤
              edist x₁ x₂
            rw [hfac x₁, hfac x₂]
            exact edist_map_le (s.ι.app j) x₁ x₂)
      simpa only [ENNReal.coe_one, one_mul] using hq a b
  fac s j := ext fun x ↦ by
    change hc.desc ((forget PseudoEMetricCat.{u}).mapCocone s) (c.ι.app j x) = s.ι.app j x
    exact ConcreteCategory.congr_hom (hc.fac ((forget PseudoEMetricCat.{u}).mapCocone s) j) x
  uniq s m hm := ext fun z ↦ by
    have huniq := hc.uniq ((forget PseudoEMetricCat.{u}).mapCocone s)
      ((forget PseudoEMetricCat.{u}).map m) fun j ↦ by
        ext x
        change m (c.ι.app j x) = s.ι.app j x
        exact ConcreteCategory.congr_hom (hm j) x
    exact ConcreteCategory.congr_hom huniq z

/-- `F : J ⥤ PseudoEMetricCat` has a colimit iff the colimit type of `F ⋙ forget` is `u`-small. -/
theorem hasColimit_iff_small_colimitType (F : J ⥤ PseudoEMetricCat.{u}) :
    HasColimit F ↔ Small.{u} (F ⋙ forget PseudoEMetricCat.{u}).ColimitType := by
  rw [← Limits.Types.hasColimit_iff_small_colimitType]
  constructor
  · intro _
    infer_instance
  · intro _
    exact ⟨⟨_, isColimitCoconeOfForget _ (colimit.isColimit _)⟩⟩

instance hasColimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasColimitsOfShape J PseudoEMetricCat.{u} where
  has_colimit F := by
    rw [hasColimit_iff_small_colimitType]
    infer_instance

instance hasColimitsOfSize [UnivLE.{v, u}] :
    HasColimitsOfSize.{w, v} PseudoEMetricCat.{u} where

instance hasColimits : HasColimits PseudoEMetricCat.{u} :=
  hasColimitsOfSize.{u, u}

instance forget_preservesColimitsOfSize :
    PreservesColimitsOfSize.{w, v} (forget PseudoEMetricCat.{u}) :=
  adjForgetIndiscrete.leftAdjoint_preservesColimits

instance forget_preservesColimits :
    PreservesColimits (forget PseudoEMetricCat.{u}) :=
  forget_preservesColimitsOfSize.{u, u}

/-- Explicit coproduct cofan of an indexed family `X : ι → PseudoEMetricCat.{u}` equipped with
the disjoint union extended pseudometric `EMetric.sigmaPseudoEMetricSpace`. -/
noncomputable def sigmaCofan {ι : Type u} (X : ι → PseudoEMetricCat.{u}) : Cofan X :=
  Cofan.mk
    (@of (Σ i : ι, (X i : Type u))
      (EMetric.sigmaPseudoEMetricSpace ι (fun k ↦ (X k : Type u))))
    fun i ↦
      @ofHomOfEDistLe (X i : Type u) (Σ k : ι, (X k : Type u)) (X i).str
        (EMetric.sigmaPseudoEMetricSpace ι (fun k ↦ (X k : Type u)))
        (fun x ↦ ⟨i, x⟩) fun x y ↦ by
          change EMetric.sigmaEDist (X := fun k ↦ (X k : Type u)) ⟨i, x⟩ ⟨i, y⟩ ≤
            @edist (X i : Type u) (X i).str.toEDist x y
          rw [@EMetric.sigmaEDist_mk_same ι (fun k ↦ (X k : Type u)) (fun k ↦ (X k).str) i x y]

/-- `sigmaCofan X` is a colimit cofan (coproduct) in `PseudoEMetricCat`. -/
noncomputable def isColimitSigmaCofan {ι : Type u} (X : ι → PseudoEMetricCat.{u}) :
    IsColimit (sigmaCofan X) :=
  Cofan.IsColimit.mk (sigmaCofan X)
    (fun s ↦
      @ofHomOfEDistLe (Σ i : ι, (X i : Type u)) s.pt
        (EMetric.sigmaPseudoEMetricSpace ι (fun k ↦ (X k : Type u))) s.pt.str
        (fun p ↦ s.inj p.1 p.2) fun p q ↦ by
          have h :=
            (@EMetric.lipschitzWith_sigma_iff ι (fun k ↦ (X k : Type u)) (fun k ↦ (X k).str)
              (s.pt : Type u) s.pt.str (fun p ↦ s.inj p.1 p.2)).mpr
              fun i ↦ (s.inj i).hom.lipschitzWith
          simpa only [ENNReal.coe_one, one_mul] using h p q)
    (fun s i ↦ ext fun x ↦ rfl)
    (fun s m hm ↦ ext fun p ↦ by
      rcases p with ⟨i, x⟩
      change m (Sigma.mk i x) = s.inj i x
      exact ConcreteCategory.congr_hom (hm i) x)

end Colimits

end PseudoEMetricCat

end EMetric
