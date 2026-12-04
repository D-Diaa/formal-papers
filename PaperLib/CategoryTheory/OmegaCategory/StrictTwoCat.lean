module

public import PaperLib.CategoryTheory.OmegaCategory.OmegaPlusCat
public import PaperLib.CategoryTheory.OmegaCategory.StrictBicatLevels

/-!
# Multi-Sorted Strict Bicategories Extracted from Single-Sorted Strict Two-Categories

This module extracts the canonical multi-sorted strict bicategory associated to any bundled
single-sorted strict $2$-category `X : CategoryTheory.StrictNCat 2`, establishes functoriality of
this extraction on morphisms of `StrictNCat 2` via `StrictPseudofunctor`s, and constructs the
converse object-level bridge from `CategoryTheory.StrictBicat` to `StrictNCat 2`:
1. **Multi-Sorted Strict Bicategory of a Single-Sorted Strict $2$-Category**:
   From `X : StrictNCat 2`, extracting $0$-cells (`CategoryTheory.StreetTwoCatObj`), $1$-cells
   (`CategoryTheory.StreetTwoCatHom₁`), and $2$-cells (`CategoryTheory.StreetTwoCatHom₂`) yields
   vertical hom-categories (`StreetTwoCatObj.instCategoryHom₁`), diagrammatic horizontal $1$-cell
   and $2$-cell compositions (`StreetTwoCatObj.instCategoryStruct`, `StreetTwoCatObj.hComp`), and
   canonical `Bicategory` and `Bicategory.Strict` instances
   (`CategoryTheory.instBicategoryStreetTwoCatObj`,
   `CategoryTheory.instStrictBicategoryStreetTwoCatObj`).
2. **Functoriality on `StrictNCat 2` and Object Bridge from `StrictBicat`**:
   Every morphism `F : X ⟶ Y` in `StrictNCat 2` induces cellwise maps
   (`StrictNCat.mapTwoCatObj`, `StrictNCat.mapTwoCatHom₁`, `StrictNCat.mapTwoCatHom₂`) assembling
   into `CategoryTheory.StrictNCat.toStrictPseudofunctor F`, while every `B : StrictBicat` defines
   a bundled single-sorted strict $2$-category `CategoryTheory.strictBicatToStrictTwoCatObj B` on
   `TwoCellSigma B`.

## Main declarations

- `CategoryTheory.StreetTwoCatObj`, `CategoryTheory.StreetTwoCatHom₁`,
  `CategoryTheory.StreetTwoCatHom₂`: $0$-cell, $1$-morphism, and $2$-morphism carriers extracted
  from `X : StrictNCat 2`.
- `CategoryTheory.StreetTwoCatObj.instCategoryHom₁`,
  `CategoryTheory.StreetTwoCatObj.instCategoryStruct`,
  `CategoryTheory.StreetTwoCatObj.hComp`,
  `CategoryTheory.StreetTwoCatObj.hComp_comp`: vertical hom-categories, horizontal $1$-cell and
  $2$-cell compositions, and middle-four interchange.
- `CategoryTheory.instBicategoryStreetTwoCatObj`,
  `CategoryTheory.instStrictBicategoryStreetTwoCatObj`: small strict bicategory instances on
  `StreetTwoCatObj X`.
- `CategoryTheory.StrictNCat.mapTwoCatObj`, `CategoryTheory.StrictNCat.mapTwoCatHom₁`,
  `CategoryTheory.StrictNCat.mapTwoCatHom₂`,
  `CategoryTheory.StrictNCat.toStrictPseudofunctor`,
  `CategoryTheory.StrictNCat.toStrictPseudofunctor_injective`: strict pseudofunctor induced by a
  morphism in `StrictNCat 2` and its injectivity.
- `CategoryTheory.strictBicatToStrictTwoCatObj`,
  `CategoryTheory.exists_nontrivial_streetTwoCatObj`: bundled `StrictNCat 2` object associated to
  `B : StrictBicat` and universe-polymorphic non-vacuity witness.
-/

@[expose] public section

namespace CategoryTheory

universe u

section MultiSortedBicategory

/-- Object carrier of $0$-cells extracted from a bundled single-sorted strict $2$-category
`X : StrictNCat 2`. -/
@[ext]
structure StreetTwoCatObj (X : StrictNCat.{u} 2) : Type u where
  /-- Underlying $0$-cell in `X`. -/
  val : X
  /-- Proof that `val` is a $0$-cell at level $0$. -/
  isZeroCell : (X.str.level 0).IsZeroCell val

/-- $1$-morphism carrier between two $0$-cells of `X : StrictNCat 2`. -/
@[ext]
structure StreetTwoCatHom₁ {X : StrictNCat.{u} 2} (a b : StreetTwoCatObj X) : Type u where
  /-- Underlying $1$-cell in `X`. -/
  val : X
  /-- Proof that `val` is a $1$-cell (a $0$-cell at level $1$). -/
  isOneCell : (X.str.level 1).IsZeroCell val
  /-- $0$-source condition `(X.str.level 0).src val = a.val`. -/
  src₀_eq : (X.str.level 0).src val = a.val
  /-- $0$-target condition `(X.str.level 0).tgt val = b.val`. -/
  tgt₀_eq : (X.str.level 0).tgt val = b.val

/-- $2$-morphism carrier between two parallel $1$-cells of `X : StrictNCat 2`. -/
@[ext]
structure StreetTwoCatHom₂ {X : StrictNCat.{u} 2} {a b : StreetTwoCatObj X}
    (f g : StreetTwoCatHom₁ a b) : Type u where
  /-- Underlying $2$-cell in `X`. -/
  val : X
  /-- $1$-source condition `(X.str.level 1).src val = f.val`. -/
  src₁_eq : (X.str.level 1).src val = f.val
  /-- $1$-target condition `(X.str.level 1).tgt val = g.val`. -/
  tgt₁_eq : (X.str.level 1).tgt val = g.val

namespace StreetTwoCatObj

/-- Underlying cell projection of `StreetTwoCatObj.mk`. -/
@[simp]
lemma mk_val {X : StrictNCat.{u} 2} (x : X)
    (hx : (X.str.level 0).IsZeroCell x) :
    (StreetTwoCatObj.mk x hx).val = x := rfl

end StreetTwoCatObj

namespace StreetTwoCatHom₁

/-- Underlying cell projection of `StreetTwoCatHom₁.mk`. -/
@[simp]
lemma mk_val {X : StrictNCat.{u} 2} {a b : StreetTwoCatObj X} (x : X)
    (h1 : (X.str.level 1).IsZeroCell x)
    (hs : (X.str.level 0).src x = a.val) (ht : (X.str.level 0).tgt x = b.val) :
    (StreetTwoCatHom₁.mk x h1 hs ht).val = x := rfl

end StreetTwoCatHom₁

namespace StreetTwoCatHom₂

/-- Underlying cell projection of `StreetTwoCatHom₂.mk`. -/
@[simp]
lemma mk_val {X : StrictNCat.{u} 2} {a b : StreetTwoCatObj X}
    {f g : StreetTwoCatHom₁ a b} (x : X)
    (hs : (X.str.level 1).src x = f.val) (ht : (X.str.level 1).tgt x = g.val) :
    (StreetTwoCatHom₂.mk x hs ht).val = x := rfl

end StreetTwoCatHom₂

namespace StreetTwoCatObj

section HomCategory

variable {X : StrictNCat.{u} 2}

/-- Vertical category structure on $1$-cells `StreetTwoCatHom₁ a b` with $2$-cells
`StreetTwoCatHom₂ f g` and vertical composition given by `X.str.level 1` in diagrammatic order. -/
instance instCategoryHom₁ (a b : StreetTwoCatObj X) :
    Category.{u} (StreetTwoCatHom₁ a b) where
  Hom := StreetTwoCatHom₂
  id f := ⟨f.val, f.isOneCell,
    ((X.str.level 1).isZeroCell_iff_tgt_eq_self f.val).mp f.isOneCell⟩
  comp η θ := ⟨(X.str.level 1).comp θ.val η.val (θ.src₁_eq.trans η.tgt₁_eq.symm),
    ((X.str.level 1).src_comp _).trans η.src₁_eq,
    ((X.str.level 1).tgt_comp_eq _).trans θ.tgt₁_eq⟩
  id_comp {f _} η := StreetTwoCatHom₂.ext
    ((X.str.level 1).comp_right_id
      (((X.str.level 1).isZeroCell_iff_tgt_eq_self f.val).mp f.isOneCell)
      (η.src₁_eq.trans (((X.str.level 1).isZeroCell_iff_tgt_eq_self f.val).mp f.isOneCell).symm))
  comp_id {_ g} η := StreetTwoCatHom₂.ext
    ((X.str.level 1).comp_left_id g.isOneCell (g.isOneCell.trans η.tgt₁_eq.symm))
  assoc η θ κ := StreetTwoCatHom₂.ext ((X.str.level 1).comp_assoc'
    (κ.src₁_eq.trans θ.tgt₁_eq.symm) (θ.src₁_eq.trans η.tgt₁_eq.symm) _ _)

/-- Underlying cell of the vertical identity $2$-morphism `𝟙 f`. -/
@[simp, grind =]
lemma hom₂_id_val {a b : StreetTwoCatObj X} (f : StreetTwoCatHom₁ a b) :
    (𝟙 f : f ⟶ f).val = f.val := rfl

/-- Underlying cell of a vertical composite $2$-morphism `η ≫ θ`. -/
@[simp, grind =]
lemma hom₂_comp_val {a b : StreetTwoCatObj X} {f g h : StreetTwoCatHom₁ a b}
    (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = (X.str.level 1).comp θ.val η.val (θ.src₁_eq.trans η.tgt₁_eq.symm) := rfl

/-- Underlying cell of `eqToHom h` between equal $1$-morphisms. -/
@[simp]
lemma hom₂_eqToHom_val {a b : StreetTwoCatObj X} {f g : StreetTwoCatHom₁ a b} (h : f = g) :
    (eqToHom h : f ⟶ g).val = f.val := by
  cases h
  rfl

/-- Precomposing a $2$-morphism with `eqToHom` preserves its underlying cell in `X`. -/
lemma hom₂_eqToHom_comp_val {a b : StreetTwoCatObj X} {f' f g : StreetTwoCatHom₁ a b}
    (hf : f' = f) (η : f ⟶ g) : (eqToHom hf ≫ η).val = η.val := by
  cases hf
  simp only [eqToHom_refl, Category.id_comp]

/-- Postcomposing a $2$-morphism with `eqToHom` preserves its underlying cell in `X`. -/
lemma hom₂_comp_eqToHom_val {a b : StreetTwoCatObj X} {f g g' : StreetTwoCatHom₁ a b}
    (η : f ⟶ g) (hg : g = g') : (η ≫ eqToHom hg).val = η.val := by
  cases hg
  simp only [eqToHom_refl, Category.comp_id]

end HomCategory

/-- Underlying `CategoryStruct` on `StreetTwoCatObj X` with horizontal composition of $1$-cells
given by `X.str.level 0` in diagrammatic order. -/
instance instCategoryStruct (X : StrictNCat.{u} 2) : CategoryStruct (StreetTwoCatObj X) where
  Hom := StreetTwoCatHom₁
  id a := ⟨a.val, (X.str.twoCat Nat.zero_lt_one).isZeroCell_high_of_low a.isZeroCell,
    a.isZeroCell,
    ((X.str.level 0).isZeroCell_iff_tgt_eq_self a.val).mp a.isZeroCell⟩
  comp f g := ⟨(X.str.level 0).comp g.val f.val (g.src₀_eq.trans f.tgt₀_eq.symm),
    (X.str.twoCat Nat.zero_lt_one).isZeroCell_high_comp_low g.isOneCell f.isOneCell _,
    ((X.str.level 0).src_comp _).trans f.src₀_eq,
    ((X.str.level 0).tgt_comp_eq _).trans g.tgt₀_eq⟩

section HorizontalStructure

variable {X : StrictNCat.{u} 2}

/-- Underlying cell of the identity $1$-morphism `𝟙 a` on `a : StreetTwoCatObj X`. -/
@[simp, grind =]
lemma hom₁_id_val (a : StreetTwoCatObj X) :
    (𝟙 a : a ⟶ a).val = a.val := rfl

/-- Underlying cell of a horizontal composite $1$-morphism `f ≫ g` in `StreetTwoCatObj X`. -/
@[simp, grind =]
lemma hom₁_comp_val {a b c : StreetTwoCatObj X} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).val = (X.str.level 0).comp g.val f.val (g.src₀_eq.trans f.tgt₀_eq.symm) := rfl

/-- Category instance on the hom-type `a ⟶ b` for `a b : StreetTwoCatObj X`. -/
instance instCategoryHom (a b : StreetTwoCatObj X) : Category.{u} (a ⟶ b) :=
  inferInstanceAs (Category.{u} (StreetTwoCatHom₁ a b))

/-- Left unit law `𝟙 a ≫ f = f` for $1$-morphisms in `StreetTwoCatObj X`. -/
lemma id_comp_hom₁ {a b : StreetTwoCatObj X} (f : a ⟶ b) : 𝟙 a ≫ f = f :=
  StreetTwoCatHom₁.ext ((X.str.level 0).comp_right_id
    (((X.str.level 0).isZeroCell_iff_tgt_eq_self a.val).mp a.isZeroCell) _)

/-- Right unit law `f ≫ 𝟙 b = f` for $1$-morphisms in `StreetTwoCatObj X`. -/
lemma comp_id_hom₁ {a b : StreetTwoCatObj X} (f : a ⟶ b) : f ≫ 𝟙 b = f :=
  StreetTwoCatHom₁.ext ((X.str.level 0).comp_left_id b.isZeroCell _)

/-- Associativity `(f ≫ g) ≫ h = f ≫ (g ≫ h)` for $1$-morphisms in `StreetTwoCatObj X`. -/
lemma assoc_hom₁ {a b c d : StreetTwoCatObj X} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  StreetTwoCatHom₁.ext ((X.str.level 0).comp_assoc'
    (h.src₀_eq.trans g.tgt₀_eq.symm) (g.src₀_eq.trans f.tgt₀_eq.symm) _ _)

/-- Every $2$-morphism `η : f₁ ⟶ f₂` between $1$-morphisms `a ⟶ b` has $0$-source `a.val`. -/
lemma src₀_of_hom₂ {a b : StreetTwoCatObj X} {f₁ f₂ : a ⟶ b} (η : f₁ ⟶ f₂) :
    (X.str.level 0).src η.val = a.val := by
  have h2 := X.str.twoCat Nat.zero_lt_one
  rw [← h2.src_low_src_high η.val, η.src₁_eq, f₁.src₀_eq]

/-- Every $2$-morphism `η : f₁ ⟶ f₂` between $1$-morphisms `a ⟶ b` has $0$-target `b.val`. -/
lemma tgt₀_of_hom₂ {a b : StreetTwoCatObj X} {f₁ f₂ : a ⟶ b} (η : f₁ ⟶ f₂) :
    (X.str.level 0).tgt η.val = b.val := by
  have h2 := X.str.twoCat Nat.zero_lt_one
  rw [← h2.tgt_low_src_high η.val, η.src₁_eq, f₁.tgt₀_eq]

/-- Horizontal composition of $2$-cells in `StreetTwoCatObj X` induced by `X.str.level 0` in
diagrammatic order. -/
def hComp {a b c : StreetTwoCatObj X} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) : (f₁ ≫ g₁) ⟶ (f₂ ≫ g₂) where
  val := (X.str.level 0).comp θ.val η.val ((src₀_of_hom₂ θ).trans (tgt₀_of_hom₂ η).symm)
  src₁_eq := by
    have h2 := X.str.twoCat Nat.zero_lt_one
    have h' : (X.str.level 0).src ((X.str.level 1).src θ.val) =
        (X.str.level 0).tgt ((X.str.level 1).src η.val) := by
      rw [θ.src₁_eq, η.src₁_eq]
      exact g₁.src₀_eq.trans f₁.tgt₀_eq.symm
    rw [h2.src_high_comp_low _ h']
    exact StreetOneCat.comp_congr_cells θ.src₁_eq η.src₁_eq h' _
  tgt₁_eq := by
    have h2 := X.str.twoCat Nat.zero_lt_one
    have h' : (X.str.level 0).src ((X.str.level 1).tgt θ.val) =
        (X.str.level 0).tgt ((X.str.level 1).tgt η.val) := by
      rw [θ.tgt₁_eq, η.tgt₁_eq]
      exact g₂.src₀_eq.trans f₂.tgt₀_eq.symm
    rw [h2.tgt_high_comp_low _ h']
    exact StreetOneCat.comp_congr_cells θ.tgt₁_eq η.tgt₁_eq h' _

/-- Unfolding equation for `StreetTwoCatObj.hComp`. -/
lemma hComp_def {a b c : StreetTwoCatObj X} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    hComp η θ =
      ⟨(X.str.level 0).comp θ.val η.val ((src₀_of_hom₂ θ).trans (tgt₀_of_hom₂ η).symm),
        (hComp η θ).src₁_eq, (hComp η θ).tgt₁_eq⟩ := rfl

/-- Underlying cell of the horizontal composite `hComp η θ`. -/
@[simp, grind =]
lemma hComp_val {a b c : StreetTwoCatObj X} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    (hComp η θ).val =
      (X.str.level 0).comp θ.val η.val ((src₀_of_hom₂ θ).trans (tgt₀_of_hom₂ η).symm) := rfl

/-- Middle-four interchange law for `hComp` and vertical composition in `StreetTwoCatObj X`. -/
lemma hComp_comp {a b c : StreetTwoCatObj X} {f₁ f₂ f₃ : a ⟶ b} {g₁ g₂ g₃ : b ⟶ c}
    (η₁ : f₁ ⟶ f₂) (η₂ : f₂ ⟶ f₃) (θ₁ : g₁ ⟶ g₂) (θ₂ : g₂ ⟶ g₃) :
    (hComp η₁ θ₁) ≫ (hComp η₂ θ₂) = hComp (η₁ ≫ η₂) (θ₁ ≫ θ₂) :=
  StreetTwoCatHom₂.ext ((X.str.twoCat Nat.zero_lt_one).interchange
    (θ₂.src₁_eq.trans θ₁.tgt₁_eq.symm)
    (η₂.src₁_eq.trans η₁.tgt₁_eq.symm)
    ((src₀_of_hom₂ θ₂).trans (tgt₀_of_hom₂ η₂).symm)
    ((src₀_of_hom₂ θ₁).trans (tgt₀_of_hom₂ η₁).symm) _ _).symm

/-- Horizontal composition of identity $2$-morphisms `𝟙 f` and `𝟙 g` is `𝟙 (f ≫ g)`. -/
@[simp]
lemma id_hComp_id {a b c : StreetTwoCatObj X} (f : a ⟶ b) (g : b ⟶ c) :
    hComp (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g) :=
  StreetTwoCatHom₂.ext rfl

/-- Horizontal composition of `eqToHom` $2$-morphisms is `eqToHom`. -/
@[simp]
lemma eqToHom_hComp_eqToHom {a b c : StreetTwoCatObj X}
    {f f' : a ⟶ b} (hf : f = f') {g g' : b ⟶ c} (hg : g = g') :
    hComp (eqToHom hf) (eqToHom hg) = eqToHom (hf ▸ hg ▸ rfl) := by
  cases hf
  cases hg
  simp only [eqToHom_refl, id_hComp_id]

private lemma id_hComp_eqToHom {a b c : StreetTwoCatObj X}
    (f : a ⟶ b) {g g' : b ⟶ c} (hg : g = g') :
    hComp (𝟙 f) (eqToHom hg) = eqToHom (hg ▸ rfl) := by
  cases hg
  exact id_hComp_id f g

private lemma eqToHom_hComp_id {a b c : StreetTwoCatObj X}
    {f f' : a ⟶ b} (hf : f = f') (g : b ⟶ c) :
    hComp (eqToHom hf) (𝟙 g) = eqToHom (hf ▸ rfl) := by
  cases hf
  exact id_hComp_id f g

end HorizontalStructure

end StreetTwoCatObj

/-- Bicategory structure on `StreetTwoCatObj X` for any `X : StrictNCat 2`, with strict unitors
and associators given by `eqToIso`. -/
instance instBicategoryStreetTwoCatObj (X : StrictNCat.{u} 2) :
    Bicategory.{u, u} (StreetTwoCatObj X) where
  homCategory a b := StreetTwoCatObj.instCategoryHom a b
  whiskerLeft {_ _ _} f {_ _} η := StreetTwoCatObj.hComp (𝟙 f) η
  whiskerRight η g := StreetTwoCatObj.hComp η (𝟙 g)
  associator f g h := eqToIso (StreetTwoCatObj.assoc_hom₁ f g h)
  leftUnitor f := eqToIso (StreetTwoCatObj.id_comp_hom₁ f)
  rightUnitor f := eqToIso (StreetTwoCatObj.comp_id_hom₁ f)
  whiskerLeft_id f g := StreetTwoCatHom₂.ext (StreetTwoCatObj.hComp_val (𝟙 f) (𝟙 g))
  whiskerLeft_comp {_ _ _} f {_ _ _} η θ := by
    refine StreetTwoCatHom₂.ext ?_
    have hcomp := congrArg StreetTwoCatHom₂.val (StreetTwoCatObj.hComp_comp (𝟙 f) (𝟙 f) η θ).symm
    rw [Category.comp_id] at hcomp
    exact hcomp
  id_whiskerLeft {a _} {_ _} η := StreetTwoCatHom₂.ext <| by
    dsimp [StreetTwoCatObj.hComp]
    rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
    exact (X.str.level 0).comp_right_id
      (((X.str.level 0).isZeroCell_iff_tgt_eq_self a.val).mp a.isZeroCell) _
  comp_whiskerLeft {_ _ _ _} f g {_ _} η := StreetTwoCatHom₂.ext <| by
    dsimp [StreetTwoCatObj.hComp]
    rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
    exact (X.str.level 0).comp_assoc' _ _ _ _
  id_whiskerRight f g := StreetTwoCatHom₂.ext (StreetTwoCatObj.hComp_val (𝟙 f) (𝟙 g))
  comp_whiskerRight η θ g := by
    refine StreetTwoCatHom₂.ext ?_
    have hcomp := congrArg StreetTwoCatHom₂.val (StreetTwoCatObj.hComp_comp η θ (𝟙 g) (𝟙 g)).symm
    rw [Category.comp_id] at hcomp
    exact hcomp
  whiskerRight_id {_ b} {_ _} η := StreetTwoCatHom₂.ext <| by
    dsimp [StreetTwoCatObj.hComp]
    rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
    exact (X.str.level 0).comp_left_id b.isZeroCell _
  whiskerRight_comp η g h := StreetTwoCatHom₂.ext <| by
    dsimp [StreetTwoCatObj.hComp]
    rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
    exact ((X.str.level 0).comp_assoc' _ _ _ _).symm
  whisker_assoc {_ _ _ _} f {_ _} η h := StreetTwoCatHom₂.ext <| by
    dsimp [StreetTwoCatObj.hComp]
    rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
    exact (X.str.level 0).comp_assoc' _ _ _ _
  whisker_exchange {_ _ _} {f g} {h i} η θ := by
    have h1 := StreetTwoCatObj.hComp_comp (𝟙 f) η θ (𝟙 i)
    have h2 := StreetTwoCatObj.hComp_comp η (𝟙 g) (𝟙 h) θ
    rw [Category.id_comp, Category.comp_id] at h1 h2
    exact h1.trans h2.symm
  pentagon _ _ _ _ := by
    simp only [eqToIso.hom, StreetTwoCatObj.id_hComp_eqToHom,
      StreetTwoCatObj.eqToHom_hComp_id, eqToHom_trans]
  triangle _ _ := by
    simp only [eqToIso.hom, StreetTwoCatObj.id_hComp_eqToHom,
      StreetTwoCatObj.eqToHom_hComp_id, eqToHom_trans]

/-- The bicategory `StreetTwoCatObj X` associated to a single-sorted strict $2$-category
`X : StrictNCat 2` is strict (`Bicategory.Strict`). -/
instance instStrictBicategoryStreetTwoCatObj (X : StrictNCat.{u} 2) :
    Bicategory.Strict (StreetTwoCatObj X) where
  id_comp := StreetTwoCatObj.id_comp_hom₁
  comp_id := StreetTwoCatObj.comp_id_hom₁
  assoc := StreetTwoCatObj.assoc_hom₁
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end MultiSortedBicategory

section FunctorialityAndBridge

namespace StrictNCat

/-- Object map of `StrictNCat.toStrictPseudofunctor` sending a $0$-cell of `X` to its image in
`Y`. -/
def mapTwoCatObj {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) (a : StreetTwoCatObj X) :
    StreetTwoCatObj Y :=
  ⟨F.fn a.val, (F.isFunctor 0).map_isZeroCell a.isZeroCell⟩

/-- Unfolding equation for `StrictNCat.mapTwoCatObj`. -/
lemma mapTwoCatObj_def {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) (a : StreetTwoCatObj X) :
    mapTwoCatObj F a = ⟨F.fn a.val, (F.isFunctor 0).map_isZeroCell a.isZeroCell⟩ := rfl

/-- Underlying cell of `StrictNCat.mapTwoCatObj F a`. -/
@[simp, grind =]
lemma mapTwoCatObj_val {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) (a : StreetTwoCatObj X) :
    (mapTwoCatObj F a).val = F.fn a.val := rfl

/-- $1$-morphism map of `StrictNCat.toStrictPseudofunctor`. -/
def mapTwoCatHom₁ {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) {a b : StreetTwoCatObj X}
    (f : StreetTwoCatHom₁ a b) : StreetTwoCatHom₁ (mapTwoCatObj F a) (mapTwoCatObj F b) :=
  ⟨F.fn f.val, (F.isFunctor 1).map_isZeroCell f.isOneCell,
   ((F.isFunctor 0).map_src f.val).symm.trans (congrArg F.fn f.src₀_eq),
   ((F.isFunctor 0).map_tgt f.val).symm.trans (congrArg F.fn f.tgt₀_eq)⟩

/-- Unfolding equation for `StrictNCat.mapTwoCatHom₁`. -/
lemma mapTwoCatHom₁_def {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) {a b : StreetTwoCatObj X}
    (f : StreetTwoCatHom₁ a b) :
    mapTwoCatHom₁ F f =
      ⟨F.fn f.val, (F.isFunctor 1).map_isZeroCell f.isOneCell,
       ((F.isFunctor 0).map_src f.val).symm.trans (congrArg F.fn f.src₀_eq),
       ((F.isFunctor 0).map_tgt f.val).symm.trans (congrArg F.fn f.tgt₀_eq)⟩ := rfl

/-- Underlying cell of `StrictNCat.mapTwoCatHom₁ F f`. -/
@[simp, grind =]
lemma mapTwoCatHom₁_val {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) {a b : StreetTwoCatObj X}
    (f : StreetTwoCatHom₁ a b) :
    (mapTwoCatHom₁ F f).val = F.fn f.val := rfl

/-- $2$-morphism map of `StrictNCat.toStrictPseudofunctor`. -/
def mapTwoCatHom₂ {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) {a b : StreetTwoCatObj X}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    StreetTwoCatHom₂ (mapTwoCatHom₁ F f) (mapTwoCatHom₁ F g) :=
  ⟨F.fn η.val,
   ((F.isFunctor 1).map_src η.val).symm.trans (congrArg F.fn η.src₁_eq),
   ((F.isFunctor 1).map_tgt η.val).symm.trans (congrArg F.fn η.tgt₁_eq)⟩

/-- Unfolding equation for `StrictNCat.mapTwoCatHom₂`. -/
lemma mapTwoCatHom₂_def {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) {a b : StreetTwoCatObj X}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    mapTwoCatHom₂ F η =
      ⟨F.fn η.val,
       ((F.isFunctor 1).map_src η.val).symm.trans (congrArg F.fn η.src₁_eq),
       ((F.isFunctor 1).map_tgt η.val).symm.trans (congrArg F.fn η.tgt₁_eq)⟩ := rfl

/-- Underlying cell of `StrictNCat.mapTwoCatHom₂ F η`. -/
@[simp, grind =]
lemma mapTwoCatHom₂_val {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) {a b : StreetTwoCatObj X}
    {f g : StreetTwoCatHom₁ a b} (η : StreetTwoCatHom₂ f g) :
    (mapTwoCatHom₂ F η).val = F.fn η.val := rfl

/-- Every morphism `F : X ⟶ Y` in `StrictNCat 2` induces a `StrictPseudofunctor` between the
associated strict bicategories `StreetTwoCatObj X` and `StreetTwoCatObj Y`. -/
@[simps!]
def toStrictPseudofunctor {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) :
    StrictPseudofunctor (StreetTwoCatObj X) (StreetTwoCatObj Y) :=
  StrictPseudofunctor.mk''
    { obj := mapTwoCatObj F
      map := mapTwoCatHom₁ F
      map₂ := mapTwoCatHom₂ F
      map₂_id f := StreetTwoCatHom₂.ext (congrArg (fun x ↦ F.fn x) (StreetTwoCatObj.hom₂_id_val f))
      map₂_comp {_ _} {f g h} (η : StreetTwoCatHom₂ f g) (θ : StreetTwoCatHom₂ g h) :=
        StreetTwoCatHom₂.ext ((F.isFunctor 1).map_comp (θ.src₁_eq.trans η.tgt₁_eq.symm) _)
      map_id a := StreetTwoCatHom₁.ext (congrArg (fun x ↦ F.fn x) (StreetTwoCatObj.hom₁_id_val a))
      map_comp {a b c} (f : StreetTwoCatHom₁ a b) (g : StreetTwoCatHom₁ b c) :=
        StreetTwoCatHom₁.ext ((F.isFunctor 0).map_comp (g.src₀_eq.trans f.tgt₀_eq.symm) _)
      map₂_whisker_left {a b c} (f : StreetTwoCatHom₁ a b) {g g'}
          (η : StreetTwoCatHom₂ g g') := StreetTwoCatHom₂.ext (by
        rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
        exact (F.isFunctor 0).map_comp _ _)
      map₂_whisker_right {a b c} {f f'} (η : StreetTwoCatHom₂ f f')
          (g : StreetTwoCatHom₁ b c) := StreetTwoCatHom₂.ext (by
        rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
        exact (F.isFunctor 0).map_comp _ _) }

/-- Unfolding equation for `StrictNCat.toStrictPseudofunctor`. -/
lemma toStrictPseudofunctor_def {X Y : StrictNCat.{u} 2} (F : X ⟶ Y) :
    toStrictPseudofunctor F =
      StrictPseudofunctor.mk''
        { obj := mapTwoCatObj F
          map := mapTwoCatHom₁ F
          map₂ := mapTwoCatHom₂ F
          map₂_id := fun f ↦
            StreetTwoCatHom₂.ext (congrArg (fun x ↦ F.fn x) (StreetTwoCatObj.hom₂_id_val f))
          map₂_comp := fun {_ _} {_ _ _} η θ ↦
            StreetTwoCatHom₂.ext ((F.isFunctor 1).map_comp (θ.src₁_eq.trans η.tgt₁_eq.symm) _)
          map_id := fun a ↦
            StreetTwoCatHom₁.ext (congrArg (fun x ↦ F.fn x) (StreetTwoCatObj.hom₁_id_val a))
          map_comp := fun {_ _ _} f g ↦
            StreetTwoCatHom₁.ext ((F.isFunctor 0).map_comp (g.src₀_eq.trans f.tgt₀_eq.symm) _)
          map₂_whisker_left := fun {_ _ _} f {_ _} η ↦ StreetTwoCatHom₂.ext (by
            rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
            exact (F.isFunctor 0).map_comp _ _)
          map₂_whisker_right := fun {_ _ _} {_ _} η g ↦ StreetTwoCatHom₂.ext (by
            rw [StreetTwoCatObj.hom₂_eqToHom_comp_val, StreetTwoCatObj.hom₂_comp_eqToHom_val]
            exact (F.isFunctor 0).map_comp _ _) } := rfl

/-- `StrictNCat.toStrictPseudofunctor` is injective on morphisms of `StrictNCat 2`, since every
cell of `X` occurs as the underlying cell of a $2$-morphism in `StreetTwoCatObj X`. -/
lemma toStrictPseudofunctor_injective (X Y : StrictNCat.{u} 2) :
    Function.Injective (toStrictPseudofunctor (X := X) (Y := Y)) := by
  intro F₁ F₂ h
  refine OmegaPlusCat.Hom.ext_fn (funext fun x ↦ ?_)
  let h2 := X.str.twoCat Nat.zero_lt_one
  let a : StreetTwoCatObj X := ⟨(X.str.level 0).src x, (X.str.level 0).isZeroCell_src x⟩
  let b : StreetTwoCatObj X := ⟨(X.str.level 0).tgt x, (X.str.level 0).isZeroCell_tgt x⟩
  let f : a ⟶ b := ⟨(X.str.level 1).src x, (X.str.level 1).isZeroCell_src x,
    h2.src_low_src_high x, h2.tgt_low_src_high x⟩
  let g : a ⟶ b := ⟨(X.str.level 1).tgt x, (X.str.level 1).isZeroCell_tgt x,
    h2.src_low_tgt_high x, h2.tgt_low_tgt_high x⟩
  let η : f ⟶ g := ⟨x, rfl, rfl⟩
  exact congrArg
    (fun P : StrictPseudofunctor (StreetTwoCatObj X) (StreetTwoCatObj Y) ↦ (P.map₂ η).val) h

end StrictNCat

/-- Bundled single-sorted strict $2$-category object in `StrictNCat 2` associated to a small
strict bicategory `B`, with total cell carrier `TwoCellSigma B` and levels
`(StreetOneCat.ofStrictBicatLow B, StreetOneCat.ofStrictBicatHigh B)`. -/
def strictBicatToStrictTwoCatObj (B : StrictBicat.{u}) : StrictNCat.{u} 2 :=
  StrictNCat.of 2 (TwoCellSigma B)
    (StreetOmegaPlusCat.ofTwoCat (isStreetTwoCat_ofStrictBicat B))

/-- Unfolding equation for `strictBicatToStrictTwoCatObj`. -/
lemma strictBicatToStrictTwoCatObj_def (B : StrictBicat.{u}) :
    strictBicatToStrictTwoCatObj B =
      StrictNCat.of 2 (TwoCellSigma B)
        (StreetOmegaPlusCat.ofTwoCat (isStreetTwoCat_ofStrictBicat B)) := rfl

/-- Underlying carrier type of `strictBicatToStrictTwoCatObj B`. -/
@[simp, grind =]
lemma strictBicatToStrictTwoCatObj_carrier (B : StrictBicat.{u}) :
    (strictBicatToStrictTwoCatObj B).Carrier = TwoCellSigma B := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `strictBicatToStrictTwoCatObj B`. -/
@[simp, grind =]
lemma strictBicatToStrictTwoCatObj_str (B : StrictBicat.{u}) :
    (strictBicatToStrictTwoCatObj B).str =
      StreetOmegaPlusCat.ofTwoCat (isStreetTwoCat_ofStrictBicat B) := rfl

/-- Universe-polymorphic non-vacuity witness: there exists `B : StrictBicat.{u}` such that the
strict bicategory `StreetTwoCatObj (strictBicatToStrictTwoCatObj B)` has a nontrivial $0$-cell
carrier, parallel $1$-morphisms connected by a non-identity-valued $2$-morphism, and a
non-identity endomorphism in `StrictNCat 2` inducing a non-identity `StrictPseudofunctor`. -/
lemma exists_nontrivial_streetTwoCatObj :
    ∃ (B : StrictBicat.{u})
      (_ : Nontrivial (StreetTwoCatObj (strictBicatToStrictTwoCatObj B)))
      (a b : StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) (f g : a ⟶ b) (η : f ⟶ g)
      (G : strictBicatToStrictTwoCatObj B ⟶ strictBicatToStrictTwoCatObj B),
      η.val ≠ (𝟙 f : f ⟶ f).val ∧
      StrictNCat.toStrictPseudofunctor G ≠
        StrictPseudofunctor.id (StreetTwoCatObj (strictBicatToStrictTwoCatObj B)) := by
  obtain ⟨B, hNB, _, _, _, α₂, _, F, _, _, _, hnα₂, _, hF_ne_id, _, hF_low, hF_high⟩ :=
    exists_nontrivial_strictBicatLevels.{u}
  let X : StrictNCat.{u} 2 := strictBicatToStrictTwoCatObj B
  have hNX : Nontrivial (StreetTwoCatObj X) := by
    obtain ⟨x₀, y₀, hne⟩ := @exists_pair_ne B hNB
    have hx₀ : ((strictBicatToStrictTwoCatObj B).str.level 0).IsZeroCell
        (TwoCellSigma.idZero x₀) :=
      (StreetOneCat.isZeroCell_ofStrictBicatLow_iff (TwoCellSigma.idZero x₀)).mpr ⟨x₀, rfl⟩
    have hy₀ : ((strictBicatToStrictTwoCatObj B).str.level 0).IsZeroCell
        (TwoCellSigma.idZero y₀) :=
      (StreetOneCat.isZeroCell_ofStrictBicatLow_iff (TwoCellSigma.idZero y₀)).mpr ⟨y₀, rfl⟩
    exact ⟨⟨TwoCellSigma.idZero x₀, hx₀⟩, ⟨TwoCellSigma.idZero y₀, hy₀⟩,
      fun h ↦ hne (TwoCellSigma.idZero_inj (congrArg StreetTwoCatObj.val h))⟩
  let h2 := X.str.twoCat Nat.zero_lt_one
  let a : StreetTwoCatObj X := ⟨(X.str.level 0).src α₂, (X.str.level 0).isZeroCell_src α₂⟩
  let b : StreetTwoCatObj X := ⟨(X.str.level 0).tgt α₂, (X.str.level 0).isZeroCell_tgt α₂⟩
  let f : a ⟶ b := ⟨(X.str.level 1).src α₂, (X.str.level 1).isZeroCell_src α₂,
    h2.src_low_src_high α₂, h2.tgt_low_src_high α₂⟩
  let g : a ⟶ b := ⟨(X.str.level 1).tgt α₂, (X.str.level 1).isZeroCell_tgt α₂,
    h2.src_low_tgt_high α₂, h2.tgt_low_tgt_high α₂⟩
  let η : f ⟶ g := ⟨α₂, rfl, rfl⟩
  let G : X ⟶ X := StrictNCat.Hom.mk' (X := X) (Y := X) (TwoCellSigma.mapPseudofunctor F)
    (IsOmegaPlusFunctor.ofTwoCat (isStreetTwoCat_ofStrictBicat B)
      (isStreetTwoCat_ofStrictBicat B) hF_low hF_high)
  refine ⟨B, hNX, a, b, f, g, η, G, ?_, ?_⟩
  · intro hval
    apply hnα₂
    rw [StreetOneCat.isZeroCell_iff]
    exact hval.symm
  · intro hEq
    have hId : StrictNCat.toStrictPseudofunctor (𝟙 X) =
        StrictPseudofunctor.id (StreetTwoCatObj X) :=
      StrictBicat.strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    have hG : G = 𝟙 X := StrictNCat.toStrictPseudofunctor_injective X X (hEq.trans hId.symm)
    exact hF_ne_id (congrArg OmegaPlusCat.Hom.fn hG)

end FunctorialityAndBridge

end CategoryTheory
