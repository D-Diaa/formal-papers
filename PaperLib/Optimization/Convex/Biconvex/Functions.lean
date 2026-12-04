module

public import PaperLib.Optimization.Convex.Biconvex.Sets
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Analysis.Convex.Prod

/-!
# Biconvex, Biconcave, Biaffine, and Extended-Real Functions

This module develops biconvex, biconcave, biaffine, and extended-real epigraph-biconvex functions
on product spaces `E × F`:

1. **Affine restrictions**: `PaperLib.Optimization.AffineOn` on a convex set `X`, its equivalence
   `PaperLib.ConvexOn.and_concaveOn_iff_affineOn`, and affine maps
   `PaperLib.LinearMap.affineOn_add_const`.
2. **Biconvex, biconcave, and biaffine functions**: `PaperLib.Optimization.BiconvexOn`,
   `PaperLib.Optimization.Biconvex`, `PaperLib.Optimization.BiconcaveOn`,
   `PaperLib.Optimization.Biconcave`, `PaperLib.Optimization.BiaffineOn`,
   `PaperLib.Optimization.Biaffine`, negation duality `PaperLib.Optimization.biconcaveOn_iff_neg`,
   `PaperLib.Optimization.biaffineOn_iff_biconvexOn_and_biconcaveOn`, joint convexity inheritance
   `PaperLib.ConvexOn.biconvexOn`, and bilinear / shifted inner-product instances
   `PaperLib.LinearMap.bilinear_biaffineOn` and `PaperLib.LinearMap.inner_affine_biaffineOn`.
3. **Extended-real functions and sublevel sets**: `PaperLib.Optimization.biconvexDomain`,
   `PaperLib.Optimization.EpiBiconvexOn`, `PaperLib.Optimization.EpiBiconvex`,
   `PaperLib.Optimization.epiBiconvexOn_coe_iff`, and slice biconvexity of effective domains and
   sublevel sets (`PaperLib.Optimization.EpiBiconvexOn.isBiconvexOn_biconvexDomain`,
   `PaperLib.Optimization.EpiBiconvexOn.isBiconvexOn_sublevel`,
   `PaperLib.Optimization.BiconvexOn.isBiconvexOn_sublevel`).
4. **Calculus and nonconvex witness**: closure under nonnegative combinations, extended-real
   addition and positive scaling, biaffine and monotone convex compositions, pointwise extrema,
   disjoint-block products, and the biconvex nonconvex witness `(x, y) ↦ x ^ 2 * y ^ 2`
   (`PaperLib.Optimization.biconvex_sq_mul_sq`, `PaperLib.Optimization.not_convexOn_sq_mul_sq`).

## Main declarations

- `PaperLib.Optimization.AffineOn`, `PaperLib.ConvexOn.and_concaveOn_iff_affineOn`,
  `PaperLib.LinearMap.affineOn_add_const`.
- `PaperLib.Optimization.BiconvexOn`, `PaperLib.Optimization.Biconvex`,
  `PaperLib.Optimization.BiconcaveOn`, `PaperLib.Optimization.Biconcave`,
  `PaperLib.Optimization.BiaffineOn`, `PaperLib.Optimization.Biaffine`.
- `PaperLib.Optimization.biconvexDomain`, `PaperLib.Optimization.EpiBiconvexOn`,
  `PaperLib.Optimization.EpiBiconvex`, `PaperLib.Optimization.epiBiconvexOn_coe_iff`.
- `PaperLib.Optimization.EpiBiconvexOn.isBiconvexOn_biconvexDomain`,
  `PaperLib.Optimization.EpiBiconvexOn.isBiconvexOn_sublevel`,
  `PaperLib.Optimization.BiconvexOn.isBiconvexOn_sublevel`.
- `PaperLib.Optimization.BiconvexOn.smul`, `PaperLib.Optimization.BiconvexOn.add`,
  `PaperLib.Optimization.BiconvexOn.finset_sum`, `PaperLib.Optimization.EpiBiconvexOn.add`,
  `PaperLib.Optimization.EpiBiconvexOn.smul_pos`, `PaperLib.ConvexOn.comp_biaffineOn`,
  `PaperLib.Optimization.BiconvexOn.sup`, `PaperLib.Optimization.BiconvexOn.iSup`,
  `PaperLib.Optimization.EpiBiconvexOn.iSup`, `PaperLib.Optimization.BiconvexOn.comp_monotone`,
  `PaperLib.Optimization.BiconvexOn.comp_pi_monotone`.
- `PaperLib.Optimization.BiaffineOn.mul_prod`, `PaperLib.Optimization.BiconvexOn.mul_convex_nonneg`,
  `PaperLib.Optimization.biconvex_sq_mul_sq`, `PaperLib.Optimization.not_convexOn_sq_mul_sq`.

## References

- J. Gorski, F. Pfeuffer, and K. Klamroth, *Biconvex sets and optimization with biconvex
  functions: a survey and extensions*, Mathematical Methods of Operations Research (2007),
  doi:10.1007/s00186-007-0161-1.
- C. A. Floudas and V. Visweswaran, *A global optimization algorithm (GOP) for certain classes of
  nonconvex NLPs—I. Theory*, Computers & Chemical Engineering (1990),
  doi:10.1016/0098-1354(90)80020-c.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
-/

public section

open scoped InnerProductSpace

namespace PaperLib

namespace Optimization

/-! ### Affine restrictions -/

section AffineOn

section Basic
variable {E G : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid G] [SMul ℝ G]

/-- A function `f : E → G` is *affine on `X`* if `X` is convex and `f` preserves convex
combinations of points in `X`. -/
@[expose] def AffineOn (f : E → G) (X : Set E) : Prop :=
  Convex ℝ X ∧ ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) = a • f x + b • f y

/-- Definitional equality for `AffineOn`. -/
lemma affineOn_def (f : E → G) (X : Set E) :
    AffineOn f X = (Convex ℝ X ∧ ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) = a • f x + b • f y) := rfl

/-- Unfolding characterization of `AffineOn`. -/
@[grind =] lemma affineOn_iff {f : E → G} {X : Set E} :
    AffineOn f X ↔ Convex ℝ X ∧ ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) = a • f x + b • f y := .rfl

/-- Extracts convexity of the domain `X` from `AffineOn f X`. -/
theorem AffineOn.convex {f : E → G} {X : Set E} (hf : AffineOn f X) : Convex ℝ X :=
  hf.1

/-- An affine map on `X` preserves convex combinations of points in `X`. -/
theorem AffineOn.map_combo {f : E → G} {X : Set E} (hf : AffineOn f X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y :=
  hf.2 hx hy ha hb hab

end Basic

end AffineOn

end Optimization

section AffineOnMathlib
open Optimization

section Order
variable {E G β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid β] [PartialOrder β]
  [SMul ℝ β]

/-- On any set `X`, a function is both convex and concave on `X` if and only if it is affine on
`X`. -/
theorem ConvexOn.and_concaveOn_iff_affineOn {f : E → β} {X : Set E} :
    ConvexOn ℝ X f ∧ ConcaveOn ℝ X f ↔ AffineOn f X :=
  ⟨fun h ↦ ⟨h.1.1, (h.1.1.convexOn_and_concaveOn_iff).mp h⟩,
    fun h ↦ (h.1.convexOn_and_concaveOn_iff).mpr h.2⟩

/-- Precomposing a convex function on `Z` with an affine map on `X` mapping `X` into `Z` yields a
convex function on `X`. -/
theorem ConvexOn.comp_affineOn [AddCommMonoid G] [SMul ℝ G] {g : E → G} {X : Set E} {Z : Set G}
    {h : G → β} (hh : ConvexOn ℝ Z h) (hg : AffineOn g X) (hgZ : g '' X ⊆ Z) :
    ConvexOn ℝ X (h ∘ g) := by
  refine ⟨hg.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, hg.map_combo hx hy ha hb hab]
  exact hh.2 (hgZ (_root_.Set.mem_image_of_mem g hx)) (hgZ (_root_.Set.mem_image_of_mem g hy))
    ha hb hab

end Order

section Linear
variable {E G : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid G] [Module ℝ G]

/-- Adding a constant to a real linear map yields an affine function on every convex set. -/
theorem LinearMap.affineOn_add_const (L : E →ₗ[ℝ] G) (c : G) {X : Set E} (hX : Convex ℝ X) :
    AffineOn (fun x ↦ L x + c) X := by
  refine ⟨hX, fun x _ y _ a b _ _ hab ↦ ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, Convex.combo_self hab]

/-- Every real linear map is affine on every convex set. -/
theorem LinearMap.affineOn (L : E →ₗ[ℝ] G) {X : Set E} (hX : Convex ℝ X) : AffineOn L X := by
  simpa using LinearMap.affineOn_add_const L 0 hX

end Linear

end AffineOnMathlib

namespace Optimization

section AffineOnOrder
variable {E β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

/-- Every function affine on `X` is convex on `X`. -/
theorem AffineOn.convexOn {f : E → β} {X : Set E} (hf : AffineOn f X) : ConvexOn ℝ X f :=
  (ConvexOn.and_concaveOn_iff_affineOn.mpr hf).1

/-- Every function affine on `X` is concave on `X`. -/
theorem AffineOn.concaveOn {f : E → β} {X : Set E} (hf : AffineOn f X) : ConcaveOn ℝ X f :=
  (ConvexOn.and_concaveOn_iff_affineOn.mpr hf).2

end AffineOnOrder

section AffineOnConst
variable {E G : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid G] [Module ℝ G]

/-- Every constant map is affine on every convex set. -/
theorem affineOn_const (c : G) {X : Set E} (hX : Convex ℝ X) : AffineOn (fun _ : E ↦ c) X := by
  simpa using LinearMap.affineOn_add_const (0 : E →ₗ[ℝ] G) c hX

end AffineOnConst

/-! ### Biconvex, biconcave, and biaffine functions -/

section BiconvexDefs

section Ordered
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

/-- A function `f : E × F → β` is *biconvex on `(X, Y)`* if `X` and `Y` are convex, `x ↦ f (x, y)`
is convex on `X` for every `y ∈ Y`, and `y ↦ f (x, y)` is convex on `Y` for every `x ∈ X`. -/
@[expose] def BiconvexOn (f : E × F → β) (X : Set E) (Y : Set F) : Prop :=
  Convex ℝ X ∧ Convex ℝ Y ∧
    (∀ y ∈ Y, ConvexOn ℝ X fun x ↦ f (x, y)) ∧
    (∀ x ∈ X, ConvexOn ℝ Y fun y ↦ f (x, y))

/-- Definitional equality for `BiconvexOn`. -/
lemma biconvexOn_def (f : E × F → β) (X : Set E) (Y : Set F) :
    BiconvexOn f X Y = (Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, ConvexOn ℝ X fun x ↦ f (x, y)) ∧
      (∀ x ∈ X, ConvexOn ℝ Y fun y ↦ f (x, y))) := rfl

/-- Unfolding characterization of `BiconvexOn`. -/
@[grind =] lemma biconvexOn_iff {f : E × F → β} {X : Set E} {Y : Set F} :
    BiconvexOn f X Y ↔ Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, ConvexOn ℝ X fun x ↦ f (x, y)) ∧
      (∀ x ∈ X, ConvexOn ℝ Y fun y ↦ f (x, y)) := .rfl

/-- Extracts convexity of `X` from `BiconvexOn f X Y`. -/
theorem BiconvexOn.convex_left {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) : Convex ℝ X := hf.1

/-- Extracts convexity of `Y` from `BiconvexOn f X Y`. -/
theorem BiconvexOn.convex_right {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) : Convex ℝ Y := hf.2.1

/-- Every left slice `x ↦ f (x, y)` (`y ∈ Y`) of a biconvex function on `(X, Y)` is convex on
`X`. -/
theorem BiconvexOn.convexOn_left {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) {y : F} (hy : y ∈ Y) : ConvexOn ℝ X fun x ↦ f (x, y) :=
  hf.2.2.1 y hy

/-- Every right slice `y ↦ f (x, y)` (`x ∈ X`) of a biconvex function on `(X, Y)` is convex on
`Y`. -/
theorem BiconvexOn.convexOn_right {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) {x : E} (hx : x ∈ X) : ConvexOn ℝ Y fun y ↦ f (x, y) :=
  hf.2.2.2 x hx

/-- A function `f : E × F → β` is globally *biconvex* if every coordinate slice in `E` and `F` is
convex on `Set.univ`. -/
@[expose] def Biconvex (f : E × F → β) : Prop :=
  (∀ y : F, ConvexOn ℝ _root_.Set.univ fun x ↦ f (x, y)) ∧
    (∀ x : E, ConvexOn ℝ _root_.Set.univ fun y ↦ f (x, y))

/-- Definitional equality for `Biconvex`. -/
lemma biconvex_def (f : E × F → β) :
    Biconvex f = ((∀ y : F, ConvexOn ℝ _root_.Set.univ fun x ↦ f (x, y)) ∧
      (∀ x : E, ConvexOn ℝ _root_.Set.univ fun y ↦ f (x, y))) := rfl

/-- Unfolding characterization of `Biconvex`. -/
@[grind =] lemma biconvex_iff {f : E × F → β} :
    Biconvex f ↔ (∀ y : F, ConvexOn ℝ _root_.Set.univ fun x ↦ f (x, y)) ∧
      (∀ x : E, ConvexOn ℝ _root_.Set.univ fun y ↦ f (x, y)) := .rfl

/-- Biconvexity on `(Set.univ, Set.univ)` agrees with global `Biconvex`. -/
theorem biconvexOn_univ_iff {f : E × F → β} :
    BiconvexOn f _root_.Set.univ _root_.Set.univ ↔ Biconvex f := by
  simp [biconvexOn_iff, biconvex_iff, convex_univ]

/-- Restricting a globally biconvex function to convex sets `(X, Y)` gives `BiconvexOn`. -/
theorem Biconvex.biconvexOn {f : E × F → β} (hf : Biconvex f) {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) : BiconvexOn f X Y :=
  ⟨hX, hY, fun y _ ↦ (hf.1 y).subset (_root_.Set.subset_univ _) hX,
    fun x _ ↦ (hf.2 x).subset (_root_.Set.subset_univ _) hY⟩

/-- A function `f : E × F → β` is *biconcave on `(X, Y)`* if `X` and `Y` are convex, `x ↦ f (x, y)`
is concave on `X` for every `y ∈ Y`, and `y ↦ f (x, y)` is concave on `Y` for every `x ∈ X`. -/
@[expose] def BiconcaveOn (f : E × F → β) (X : Set E) (Y : Set F) : Prop :=
  Convex ℝ X ∧ Convex ℝ Y ∧
    (∀ y ∈ Y, ConcaveOn ℝ X fun x ↦ f (x, y)) ∧
    (∀ x ∈ X, ConcaveOn ℝ Y fun y ↦ f (x, y))

/-- Definitional equality for `BiconcaveOn`. -/
lemma biconcaveOn_def (f : E × F → β) (X : Set E) (Y : Set F) :
    BiconcaveOn f X Y = (Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, ConcaveOn ℝ X fun x ↦ f (x, y)) ∧
      (∀ x ∈ X, ConcaveOn ℝ Y fun y ↦ f (x, y))) := rfl

/-- Unfolding characterization of `BiconcaveOn`. -/
@[grind =] lemma biconcaveOn_iff {f : E × F → β} {X : Set E} {Y : Set F} :
    BiconcaveOn f X Y ↔ Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, ConcaveOn ℝ X fun x ↦ f (x, y)) ∧
      (∀ x ∈ X, ConcaveOn ℝ Y fun y ↦ f (x, y)) := .rfl

/-- Extracts convexity of `X` from `BiconcaveOn f X Y`. -/
theorem BiconcaveOn.convex_left {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconcaveOn f X Y) : Convex ℝ X := hf.1

/-- Extracts convexity of `Y` from `BiconcaveOn f X Y`. -/
theorem BiconcaveOn.convex_right {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconcaveOn f X Y) : Convex ℝ Y := hf.2.1

/-- Every left slice `x ↦ f (x, y)` (`y ∈ Y`) of a biconcave function on `(X, Y)` is concave on
`X`. -/
theorem BiconcaveOn.concaveOn_left {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconcaveOn f X Y) {y : F} (hy : y ∈ Y) : ConcaveOn ℝ X fun x ↦ f (x, y) :=
  hf.2.2.1 y hy

/-- Every right slice `y ↦ f (x, y)` (`x ∈ X`) of a biconcave function on `(X, Y)` is concave on
`Y`. -/
theorem BiconcaveOn.concaveOn_right {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconcaveOn f X Y) {x : E} (hx : x ∈ X) : ConcaveOn ℝ Y fun y ↦ f (x, y) :=
  hf.2.2.2 x hx

/-- A function `f : E × F → β` is globally *biconcave* if every coordinate slice in `E` and `F` is
concave on `Set.univ`. -/
@[expose] def Biconcave (f : E × F → β) : Prop :=
  (∀ y : F, ConcaveOn ℝ _root_.Set.univ fun x ↦ f (x, y)) ∧
    (∀ x : E, ConcaveOn ℝ _root_.Set.univ fun y ↦ f (x, y))

/-- Definitional equality for `Biconcave`. -/
lemma biconcave_def (f : E × F → β) :
    Biconcave f = ((∀ y : F, ConcaveOn ℝ _root_.Set.univ fun x ↦ f (x, y)) ∧
      (∀ x : E, ConcaveOn ℝ _root_.Set.univ fun y ↦ f (x, y))) := rfl

/-- Unfolding characterization of `Biconcave`. -/
@[grind =] lemma biconcave_iff {f : E × F → β} :
    Biconcave f ↔ (∀ y : F, ConcaveOn ℝ _root_.Set.univ fun x ↦ f (x, y)) ∧
      (∀ x : E, ConcaveOn ℝ _root_.Set.univ fun y ↦ f (x, y)) := .rfl

/-- Biconcavity on `(Set.univ, Set.univ)` agrees with global `Biconcave`. -/
theorem biconcaveOn_univ_iff {f : E × F → β} :
    BiconcaveOn f _root_.Set.univ _root_.Set.univ ↔ Biconcave f := by
  simp [biconcaveOn_iff, biconcave_iff, convex_univ]

/-- Restricting a globally biconcave function to convex sets `(X, Y)` gives `BiconcaveOn`. -/
theorem Biconcave.biconcaveOn {f : E × F → β} (hf : Biconcave f) {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) : BiconcaveOn f X Y :=
  ⟨hX, hY, fun y _ ↦ (hf.1 y).subset (_root_.Set.subset_univ _) hX,
    fun x _ ↦ (hf.2 x).subset (_root_.Set.subset_univ _) hY⟩

end Ordered

section Neg
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ β]

/-- A function `f` is biconcave on `(X, Y)` if and only if `-f` is biconvex on `(X, Y)`. -/
theorem biconcaveOn_iff_neg {f : E × F → β} {X : Set E} {Y : Set F} :
    BiconcaveOn f X Y ↔ BiconvexOn (-f) X Y := by
  simp only [biconcaveOn_iff, biconvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun y _ ↦ ?_
    exact (neg_convexOn_iff (𝕜 := ℝ) (s := X) (f := fun x ↦ f (x, y))).symm
  · refine forall₂_congr fun x _ ↦ ?_
    exact (neg_convexOn_iff (𝕜 := ℝ) (s := Y) (f := fun y ↦ f (x, y))).symm

/-- Global biconcavity of `f` is equivalent to global biconvexity of `-f`. -/
theorem biconcave_iff_neg {f : E × F → β} :
    Biconcave f ↔ Biconvex (-f) := by
  rw [← biconcaveOn_univ_iff, ← biconvexOn_univ_iff]
  exact biconcaveOn_iff_neg

/-- Negating a biconvex function yields a biconcave function. -/
theorem BiconvexOn.neg {f : E × F → β} {X : Set E} {Y : Set F} (hf : BiconvexOn f X Y) :
    BiconcaveOn (-f) X Y := by
  rw [biconcaveOn_iff_neg, neg_neg]
  exact hf

/-- Negating a biconcave function yields a biconvex function. -/
theorem BiconcaveOn.neg {f : E × F → β} {X : Set E} {Y : Set F} (hf : BiconcaveOn f X Y) :
    BiconvexOn (-f) X Y :=
  biconcaveOn_iff_neg.mp hf

end Neg

section Biaffine
variable {E F G : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid G] [SMul ℝ G]

/-- A map `g : E × F → G` is *biaffine on `(X, Y)`* if `X` and `Y` are convex and every partial
map `x ↦ g (x, y)` (`y ∈ Y`) is affine on `X` and every partial map `y ↦ g (x, y)` (`x ∈ X`) is
affine on `Y`. -/
@[expose] def BiaffineOn (g : E × F → G) (X : Set E) (Y : Set F) : Prop :=
  Convex ℝ X ∧ Convex ℝ Y ∧
    (∀ y ∈ Y, AffineOn (fun x ↦ g (x, y)) X) ∧
    (∀ x ∈ X, AffineOn (fun y ↦ g (x, y)) Y)

/-- Definitional equality for `BiaffineOn`. -/
lemma biaffineOn_def (g : E × F → G) (X : Set E) (Y : Set F) :
    BiaffineOn g X Y = (Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, AffineOn (fun x ↦ g (x, y)) X) ∧
      (∀ x ∈ X, AffineOn (fun y ↦ g (x, y)) Y)) := rfl

/-- Unfolding characterization of `BiaffineOn`. -/
@[grind =] lemma biaffineOn_iff {g : E × F → G} {X : Set E} {Y : Set F} :
    BiaffineOn g X Y ↔ Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, AffineOn (fun x ↦ g (x, y)) X) ∧
      (∀ x ∈ X, AffineOn (fun y ↦ g (x, y)) Y) := .rfl

/-- Extracts convexity of `X` from `BiaffineOn g X Y`. -/
theorem BiaffineOn.convex_left {g : E × F → G} {X : Set E} {Y : Set F}
    (hg : BiaffineOn g X Y) : Convex ℝ X := hg.1

/-- Extracts convexity of `Y` from `BiaffineOn g X Y`. -/
theorem BiaffineOn.convex_right {g : E × F → G} {X : Set E} {Y : Set F}
    (hg : BiaffineOn g X Y) : Convex ℝ Y := hg.2.1

/-- Every left slice `x ↦ g (x, y)` (`y ∈ Y`) of a biaffine map on `(X, Y)` is affine on `X`. -/
theorem BiaffineOn.affineOn_left {g : E × F → G} {X : Set E} {Y : Set F}
    (hg : BiaffineOn g X Y) {y : F} (hy : y ∈ Y) : AffineOn (fun x ↦ g (x, y)) X :=
  hg.2.2.1 y hy

/-- Every right slice `y ↦ g (x, y)` (`x ∈ X`) of a biaffine map on `(X, Y)` is affine on `Y`. -/
theorem BiaffineOn.affineOn_right {g : E × F → G} {X : Set E} {Y : Set F}
    (hg : BiaffineOn g X Y) {x : E} (hx : x ∈ X) : AffineOn (fun y ↦ g (x, y)) Y :=
  hg.2.2.2 x hx

/-- A map `g : E × F → G` is globally *biaffine* if every coordinate slice is affine on
`Set.univ`. -/
@[expose] def Biaffine (g : E × F → G) : Prop :=
  (∀ y : F, AffineOn (fun x ↦ g (x, y)) _root_.Set.univ) ∧
    (∀ x : E, AffineOn (fun y ↦ g (x, y)) _root_.Set.univ)

/-- Definitional equality for `Biaffine`. -/
lemma biaffine_def (g : E × F → G) :
    Biaffine g = ((∀ y : F, AffineOn (fun x ↦ g (x, y)) _root_.Set.univ) ∧
      (∀ x : E, AffineOn (fun y ↦ g (x, y)) _root_.Set.univ)) := rfl

/-- Unfolding characterization of `Biaffine`. -/
@[grind =] lemma biaffine_iff {g : E × F → G} :
    Biaffine g ↔ (∀ y : F, AffineOn (fun x ↦ g (x, y)) _root_.Set.univ) ∧
      (∀ x : E, AffineOn (fun y ↦ g (x, y)) _root_.Set.univ) := .rfl

/-- Biaffinity on `(Set.univ, Set.univ)` agrees with global `Biaffine`. -/
theorem biaffineOn_univ_iff {g : E × F → G} :
    BiaffineOn g _root_.Set.univ _root_.Set.univ ↔ Biaffine g := by
  simp [biaffineOn_iff, biaffine_iff, convex_univ]

/-- Restricting a globally biaffine map to convex sets `(X, Y)` gives `BiaffineOn`. -/
theorem Biaffine.biaffineOn {g : E × F → G} (hg : Biaffine g) {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) : BiaffineOn g X Y :=
  ⟨hX, hY, fun y _ ↦ ⟨hX, fun x₁ _ x₂ _ a b ha hb hab ↦
      (hg.1 y).map_combo (_root_.Set.mem_univ x₁) (_root_.Set.mem_univ x₂)
        (a := a) (b := b) ha hb hab⟩,
    fun x _ ↦ ⟨hY, fun y₁ _ y₂ _ a b ha hb hab ↦
      (hg.2 x).map_combo (_root_.Set.mem_univ y₁) (_root_.Set.mem_univ y₂)
        (a := a) (b := b) ha hb hab⟩⟩

end Biaffine

section BiaffineOrder
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

/-- A function into an ordered real vector space is biaffine on `(X, Y)` if and only if it is
both biconvex and biconcave on `(X, Y)`. -/
theorem biaffineOn_iff_biconvexOn_and_biconcaveOn {f : E × F → β} {X : Set E} {Y : Set F} :
    BiaffineOn f X Y ↔ BiconvexOn f X Y ∧ BiconcaveOn f X Y := by
  constructor
  · intro h
    refine ⟨⟨h.convex_left, h.convex_right, fun y hy ↦ (h.affineOn_left hy).convexOn,
        fun x hx ↦ (h.affineOn_right hx).convexOn⟩,
      ⟨h.convex_left, h.convex_right, fun y hy ↦ (h.affineOn_left hy).concaveOn,
        fun x hx ↦ (h.affineOn_right hx).concaveOn⟩⟩
  · rintro ⟨hc, hv⟩
    refine ⟨hc.convex_left, hc.convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · exact ConvexOn.and_concaveOn_iff_affineOn.mp ⟨hc.convexOn_left hy, hv.concaveOn_left hy⟩
    · exact ConvexOn.and_concaveOn_iff_affineOn.mp ⟨hc.convexOn_right hx, hv.concaveOn_right hx⟩

/-- Every biaffine function into an ordered real vector space is biconvex. -/
theorem BiaffineOn.biconvexOn {f : E × F → β} {X : Set E} {Y : Set F} (hf : BiaffineOn f X Y) :
    BiconvexOn f X Y :=
  (biaffineOn_iff_biconvexOn_and_biconcaveOn.mp hf).1

/-- Every biaffine function into an ordered real vector space is biconcave. -/
theorem BiaffineOn.biconcaveOn {f : E × F → β} {X : Set E} {Y : Set F} (hf : BiaffineOn f X Y) :
    BiconcaveOn f X Y :=
  (biaffineOn_iff_biconvexOn_and_biconcaveOn.mp hf).2

end BiaffineOrder

end BiconvexDefs

end Optimization

section JointConvexMathlib
open Optimization
variable {E F β : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

/-- Every function jointly convex on `X ×ˢ Y` with convex `X` and `Y` is biconvex on `(X, Y)`. -/
theorem ConvexOn.biconvexOn {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : ConvexOn ℝ (X ×ˢ Y) f) (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    BiconvexOn f X Y := by
  refine ⟨hX, hY, fun y hy ↦ ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
    fun x hx ↦ ⟨hY, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩⟩
  · simpa [Prod.smul_mk, Prod.mk_add_mk, Convex.combo_self hab] using
      hf.2 (x := (x₁, y)) ⟨hx₁, hy⟩ (y := (x₂, y)) ⟨hx₂, hy⟩ ha hb hab
  · simpa [Prod.smul_mk, Prod.mk_add_mk, Convex.combo_self hab] using
      hf.2 (x := (x, y₁)) ⟨hx, hy₁⟩ (y := (x, y₂)) ⟨hx, hy₂⟩ ha hb hab

/-- Every globally jointly convex function on `E × F` is globally biconvex. -/
theorem ConvexOn.biconvex {f : E × F → β} (hf : ConvexOn ℝ _root_.Set.univ f) : Biconvex f :=
  biconvexOn_univ_iff.mp
    (ConvexOn.biconvexOn (_root_.Set.univ_prod_univ ▸ hf) convex_univ convex_univ)

/-- Every function jointly concave on `X ×ˢ Y` with convex `X` and `Y` is biconcave on
`(X, Y)`. -/
theorem ConcaveOn.biconcaveOn {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : ConcaveOn ℝ (X ×ˢ Y) f) (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    BiconcaveOn f X Y := by
  refine ⟨hX, hY, fun y hy ↦ ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
    fun x hx ↦ ⟨hY, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩⟩
  · simpa [Prod.smul_mk, Prod.mk_add_mk, Convex.combo_self hab] using
      hf.2 (x := (x₁, y)) ⟨hx₁, hy⟩ (y := (x₂, y)) ⟨hx₂, hy⟩ ha hb hab
  · simpa [Prod.smul_mk, Prod.mk_add_mk, Convex.combo_self hab] using
      hf.2 (x := (x, y₁)) ⟨hx, hy₁⟩ (y := (x, y₂)) ⟨hx, hy₂⟩ ha hb hab

/-- Every globally jointly concave function on `E × F` is globally biconcave. -/
theorem ConcaveOn.biconcave {f : E × F → β} (hf : ConcaveOn ℝ _root_.Set.univ f) :
    Biconcave f :=
  biconcaveOn_univ_iff.mp
    (ConcaveOn.biconcaveOn (_root_.Set.univ_prod_univ ▸ hf) convex_univ convex_univ)

end JointConvexMathlib

section BilinearMathlib
open Optimization
variable {E F G H : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Every bilinear map `B : E →ₗ[ℝ] F →ₗ[ℝ] G` induces a biaffine map `(x, y) ↦ B x y` on any
pair of convex sets `(X, Y)`. -/
theorem LinearMap.bilinear_biaffineOn [AddCommMonoid G] [Module ℝ G] (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    BiaffineOn (fun p ↦ B p.1 p.2) X Y := by
  refine ⟨hX, hY, fun y _ ↦ ⟨hX, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩,
    fun x _ ↦ ⟨hY, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩⟩
  · simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply]
  · simp only [map_add, map_smul]

/-- For linear maps `A₁ : E →ₗ[ℝ] H`, `A₂ : F →ₗ[ℝ] H` into a real inner product space `H` and
shifts `b₁, b₂ : H`, the map `(x, y) ↦ ⟪A₁ x + b₁, A₂ y + b₂⟫_ℝ` is biaffine on convex `(X, Y)`. -/
theorem LinearMap.inner_affine_biaffineOn [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A₁ : E →ₗ[ℝ] H) (A₂ : F →ₗ[ℝ] H) (b₁ b₂ : H) {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    BiaffineOn (fun p : E × F ↦ ⟪A₁ p.1 + b₁, A₂ p.2 + b₂⟫_ℝ) X Y := by
  refine ⟨hX, hY, fun y _ ↦ ⟨hX, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩,
    fun x _ ↦ ⟨hY, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩
  · have hlin : A₁ (a • x₁ + b • x₂) + b₁ = a • (A₁ x₁ + b₁) + b • (A₁ x₂ + b₁) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, Convex.combo_self hab]
    dsimp only
    rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  · have hlin : A₂ (a • y₁ + b • y₂) + b₂ = a • (A₂ y₁ + b₂) + b • (A₂ y₂ + b₂) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, Convex.combo_self hab]
    dsimp only
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul,
      smul_eq_mul]

end BilinearMathlib

namespace Optimization

/-! ### Extended-real functions, epigraphs, and sublevel sets -/

section ExtendedReal

section Domain
variable {E F : Type*}

/-- Effective domain of an extended-real function `f : E × F → WithTop ℝ` relative to `(X, Y)`,
namely `{p ∈ X ×ˢ Y | f p < ⊤}`. -/
@[expose] def biconvexDomain (f : E × F → WithTop ℝ) (X : Set E) (Y : Set F) : Set (E × F) :=
  {p ∈ X ×ˢ Y | f p < ⊤}

/-- Definitional equality for `biconvexDomain`. -/
lemma biconvexDomain_def (f : E × F → WithTop ℝ) (X : Set E) (Y : Set F) :
    biconvexDomain f X Y = {p ∈ X ×ˢ Y | f p < ⊤} := rfl

/-- Membership characterization for `biconvexDomain`. -/
@[grind =] lemma mem_biconvexDomain_iff {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    {p : E × F} : p ∈ biconvexDomain f X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ f p < ⊤ := by
  simp [biconvexDomain, and_assoc]

/-- `biconvexDomain f X Y` is contained in `X ×ˢ Y`. -/
lemma biconvexDomain_subset_prod (f : E × F → WithTop ℝ) (X : Set E) (Y : Set F) :
    biconvexDomain f X Y ⊆ X ×ˢ Y := fun _ hp ↦
  ⟨(mem_biconvexDomain_iff.mp hp).1, (mem_biconvexDomain_iff.mp hp).2.1⟩

end Domain

section Epi
variable {E F : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- An extended-real function `f : E × F → WithTop ℝ` is *epigraph-biconvex on `(X, Y)`* if `X`
and `Y` are convex and all slice real epigraphs are convex in `E × ℝ` and `F × ℝ`. -/
@[expose] def EpiBiconvexOn (f : E × F → WithTop ℝ) (X : Set E) (Y : Set F) : Prop :=
  Convex ℝ X ∧ Convex ℝ Y ∧
    (∀ y ∈ Y, Convex ℝ {p : E × ℝ | p.1 ∈ X ∧ f (p.1, y) ≤ (p.2 : WithTop ℝ)}) ∧
    (∀ x ∈ X, Convex ℝ {q : F × ℝ | q.1 ∈ Y ∧ f (x, q.1) ≤ (q.2 : WithTop ℝ)})

/-- Definitional equality for `EpiBiconvexOn`. -/
lemma epiBiconvexOn_def (f : E × F → WithTop ℝ) (X : Set E) (Y : Set F) :
    EpiBiconvexOn f X Y = (Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, Convex ℝ {p : E × ℝ | p.1 ∈ X ∧ f (p.1, y) ≤ (p.2 : WithTop ℝ)}) ∧
      (∀ x ∈ X, Convex ℝ {q : F × ℝ | q.1 ∈ Y ∧ f (x, q.1) ≤ (q.2 : WithTop ℝ)})) := rfl

/-- Unfolding characterization of `EpiBiconvexOn`. -/
@[grind =] lemma epiBiconvexOn_iff {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F} :
    EpiBiconvexOn f X Y ↔ Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, Convex ℝ {p : E × ℝ | p.1 ∈ X ∧ f (p.1, y) ≤ (p.2 : WithTop ℝ)}) ∧
      (∀ x ∈ X, Convex ℝ {q : F × ℝ | q.1 ∈ Y ∧ f (x, q.1) ≤ (q.2 : WithTop ℝ)}) := .rfl

/-- Extracts convexity of `X` from `EpiBiconvexOn f X Y`. -/
theorem EpiBiconvexOn.convex_left {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) : Convex ℝ X := hf.1

/-- Extracts convexity of `Y` from `EpiBiconvexOn f X Y`. -/
theorem EpiBiconvexOn.convex_right {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) : Convex ℝ Y := hf.2.1

/-- Every left slice epigraph of an epigraph-biconvex function on `(X, Y)` is convex in `E × ℝ`. -/
theorem EpiBiconvexOn.convex_epigraph_left {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) {y : F} (hy : y ∈ Y) :
    Convex ℝ {p : E × ℝ | p.1 ∈ X ∧ f (p.1, y) ≤ (p.2 : WithTop ℝ)} :=
  hf.2.2.1 y hy

/-- Every right slice epigraph of an epigraph-biconvex function on `(X, Y)` is convex in
`F × ℝ`. -/
theorem EpiBiconvexOn.convex_epigraph_right {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) {x : E} (hx : x ∈ X) :
    Convex ℝ {q : F × ℝ | q.1 ∈ Y ∧ f (x, q.1) ≤ (q.2 : WithTop ℝ)} :=
  hf.2.2.2 x hx

/-- An extended-real function `f : E × F → WithTop ℝ` is globally *epigraph-biconvex* if every
coordinate slice real epigraph is convex. -/
@[expose] def EpiBiconvex (f : E × F → WithTop ℝ) : Prop :=
  (∀ y : F, Convex ℝ {p : E × ℝ | f (p.1, y) ≤ (p.2 : WithTop ℝ)}) ∧
    (∀ x : E, Convex ℝ {q : F × ℝ | f (x, q.1) ≤ (q.2 : WithTop ℝ)})

/-- Definitional equality for `EpiBiconvex`. -/
lemma epiBiconvex_def (f : E × F → WithTop ℝ) :
    EpiBiconvex f = ((∀ y : F, Convex ℝ {p : E × ℝ | f (p.1, y) ≤ (p.2 : WithTop ℝ)}) ∧
      (∀ x : E, Convex ℝ {q : F × ℝ | f (x, q.1) ≤ (q.2 : WithTop ℝ)})) := rfl

/-- Unfolding characterization of `EpiBiconvex`. -/
@[grind =] lemma epiBiconvex_iff {f : E × F → WithTop ℝ} :
    EpiBiconvex f ↔ (∀ y : F, Convex ℝ {p : E × ℝ | f (p.1, y) ≤ (p.2 : WithTop ℝ)}) ∧
      (∀ x : E, Convex ℝ {q : F × ℝ | f (x, q.1) ≤ (q.2 : WithTop ℝ)}) := .rfl

/-- Epigraph-biconvexity on `(Set.univ, Set.univ)` agrees with global `EpiBiconvex`. -/
theorem epiBiconvexOn_univ_iff {f : E × F → WithTop ℝ} :
    EpiBiconvexOn f _root_.Set.univ _root_.Set.univ ↔ EpiBiconvex f := by
  simp [epiBiconvexOn_iff, epiBiconvex_iff, convex_univ]

/-- Restricting a globally epigraph-biconvex function to convex sets `(X, Y)` gives
`EpiBiconvexOn`. -/
theorem EpiBiconvex.epiBiconvexOn {f : E × F → WithTop ℝ} (hf : EpiBiconvex f)
    {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    EpiBiconvexOn f X Y := by
  refine ⟨hX, hY, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
  · have heq : {p : E × ℝ | p.1 ∈ X ∧ f (p.1, y) ≤ (p.2 : WithTop ℝ)} =
        (X ×ˢ _root_.Set.univ) ∩ {p : E × ℝ | f (p.1, y) ≤ (p.2 : WithTop ℝ)} := by
      ext p
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
        _root_.Set.mem_univ, and_true]
    rw [heq]
    exact (hX.prod convex_univ).inter (hf.1 y)
  · have heq : {q : F × ℝ | q.1 ∈ Y ∧ f (x, q.1) ≤ (q.2 : WithTop ℝ)} =
        (Y ×ˢ _root_.Set.univ) ∩ {q : F × ℝ | f (x, q.1) ≤ (q.2 : WithTop ℝ)} := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
        _root_.Set.mem_univ, and_true]
    rw [heq]
    exact (hY.prod convex_univ).inter (hf.2 x)

/-- Coercing a real-valued function `f : E × F → ℝ` into `WithTop ℝ` makes it epigraph-biconvex on
`(X, Y)` if and only if `f` is biconvex on `(X, Y)`. -/
theorem epiBiconvexOn_coe_iff {f : E × F → ℝ} {X : Set E} {Y : Set F} :
    EpiBiconvexOn (fun p ↦ (f p : WithTop ℝ)) X Y ↔ BiconvexOn f X Y := by
  simp only [epiBiconvexOn_iff, biconvexOn_iff, WithTop.coe_le_coe, convexOn_iff_convex_epigraph]

/-- Every biconvex real-valued function coerces to an epigraph-biconvex `WithTop ℝ` function. -/
theorem BiconvexOn.epiBiconvexOn_coe {f : E × F → ℝ} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) : EpiBiconvexOn (fun p ↦ (f p : WithTop ℝ)) X Y :=
  epiBiconvexOn_coe_iff.mpr hf

/-- Coercing a real-valued function `f : E × F → ℝ` into `WithTop ℝ` makes it globally
epigraph-biconvex if and only if `f` is globally biconvex. -/
theorem epiBiconvex_coe_iff {f : E × F → ℝ} :
    EpiBiconvex (fun p ↦ (f p : WithTop ℝ)) ↔ Biconvex f := by
  rw [← epiBiconvexOn_univ_iff, ← biconvexOn_univ_iff]
  exact epiBiconvexOn_coe_iff

private lemma convex_slice_domain_of_epigraph {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {X : Set V} {u : V → WithTop ℝ}
    (hX : Convex ℝ X) (hepi : Convex ℝ {p : V × ℝ | p.1 ∈ X ∧ u p.1 ≤ (p.2 : WithTop ℝ)}) :
    Convex ℝ {x ∈ X | u x < ⊤} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hx₁.2)
  obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hx₂.2)
  have hmem := hepi (x := (x₁, r₁)) (y := (x₂, r₂)) ⟨hx₁.1, hr₁.ge⟩ ⟨hx₂.1, hr₂.ge⟩ ha hb hab
  refine ⟨hX hx₁.1 hx₂.1 ha hb hab, ?_⟩
  exact lt_of_le_of_lt hmem.2 (WithTop.coe_lt_top _)

private lemma convex_slice_sublevel_of_epigraph {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {X : Set V} {u : V → WithTop ℝ} {α : ℝ}
    (hX : Convex ℝ X) (hepi : Convex ℝ {p : V × ℝ | p.1 ∈ X ∧ u p.1 ≤ (p.2 : WithTop ℝ)}) :
    Convex ℝ {x ∈ X | u x ≤ (α : WithTop ℝ)} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hmem := hepi (x := (x₁, α)) (y := (x₂, α)) ⟨hx₁.1, hx₁.2⟩ ⟨hx₂.1, hx₂.2⟩ ha hb hab
  refine ⟨hX hx₁.1 hx₂.1 ha hb hab, ?_⟩
  simpa [smul_eq_mul, ← add_mul, hab] using hmem.2

/-- The effective domain `biconvexDomain f X Y` of an epigraph-biconvex function on `(X, Y)` is
biconvex on `(X, Y)`. -/
theorem EpiBiconvexOn.isBiconvexOn_biconvexDomain {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) : Set.IsBiconvexOn (biconvexDomain f X Y) X Y := by
  refine Set.isBiconvexOn_iff.mpr ⟨biconvexDomain_subset_prod f X Y, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hslice : Set.biconvexSliceLeft (biconvexDomain f X Y) X y = {x ∈ X | f (x, y) < ⊤} := by
      ext x
      simp only [Set.mem_biconvexSliceLeft_iff, mem_biconvexDomain_iff, _root_.Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, _, _, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, hx, hy, hlt⟩⟩
    rw [hslice]
    exact convex_slice_domain_of_epigraph hf.convex_left (hf.convex_epigraph_left hy)
  · have hslice : Set.biconvexSliceRight (biconvexDomain f X Y) Y x =
        {y ∈ Y | f (x, y) < ⊤} := by
      ext y
      simp only [Set.mem_biconvexSliceRight_iff, mem_biconvexDomain_iff, _root_.Set.mem_ofPred_eq]
      exact ⟨fun ⟨hy, _, _, hlt⟩ ↦ ⟨hy, hlt⟩, fun ⟨hy, hlt⟩ ↦ ⟨hy, hx, hy, hlt⟩⟩
    rw [hslice]
    exact convex_slice_domain_of_epigraph hf.convex_right (hf.convex_epigraph_right hx)

/-- Every real sublevel set `{p ∈ biconvexDomain f X Y | f p ≤ (α : WithTop ℝ)}` of an
epigraph-biconvex function on `(X, Y)` is biconvex on `(X, Y)`. -/
theorem EpiBiconvexOn.isBiconvexOn_sublevel {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) (α : ℝ) :
    Set.IsBiconvexOn {p ∈ biconvexDomain f X Y | f p ≤ (α : WithTop ℝ)} X Y := by
  refine Set.isBiconvexOn_iff.mpr
    ⟨(_root_.Set.sep_subset _ _).trans (biconvexDomain_subset_prod f X Y),
      fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hslice : Set.biconvexSliceLeft {p ∈ biconvexDomain f X Y | f p ≤ (α : WithTop ℝ)} X y =
        {x ∈ X | f (x, y) ≤ (α : WithTop ℝ)} := by
      ext x
      simp only [Set.mem_biconvexSliceLeft_iff, _root_.Set.mem_ofPred_eq, mem_biconvexDomain_iff]
      exact ⟨fun ⟨hx, _, hle⟩ ↦ ⟨hx, hle⟩,
        fun ⟨hx, hle⟩ ↦ ⟨hx, ⟨hx, hy, lt_of_le_of_lt hle (WithTop.coe_lt_top α)⟩, hle⟩⟩
    rw [hslice]
    exact convex_slice_sublevel_of_epigraph hf.convex_left (hf.convex_epigraph_left hy)
  · have hslice : Set.biconvexSliceRight {p ∈ biconvexDomain f X Y | f p ≤ (α : WithTop ℝ)} Y x =
        {y ∈ Y | f (x, y) ≤ (α : WithTop ℝ)} := by
      ext y
      simp only [Set.mem_biconvexSliceRight_iff, _root_.Set.mem_ofPred_eq, mem_biconvexDomain_iff]
      exact ⟨fun ⟨hy, _, hle⟩ ↦ ⟨hy, hle⟩,
        fun ⟨hy, hle⟩ ↦ ⟨hy, ⟨hx, hy, lt_of_le_of_lt hle (WithTop.coe_lt_top α)⟩, hle⟩⟩
    rw [hslice]
    exact convex_slice_sublevel_of_epigraph hf.convex_right (hf.convex_epigraph_right hx)

private lemma convex_epigraph_add {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {X : Set V} {u v : V → WithTop ℝ}
    (hX : Convex ℝ X)
    (hu : Convex ℝ {p : V × ℝ | p.1 ∈ X ∧ u p.1 ≤ (p.2 : WithTop ℝ)})
    (hv : Convex ℝ {p : V × ℝ | p.1 ∈ X ∧ v p.1 ≤ (p.2 : WithTop ℝ)}) :
    Convex ℝ {p : V × ℝ | p.1 ∈ X ∧ u p.1 + v p.1 ≤ (p.2 : WithTop ℝ)} := by
  rintro ⟨x₁, t₁⟩ ⟨hx₁, hsum₁⟩ ⟨x₂, t₂⟩ ⟨hx₂, hsum₂⟩ a b ha hb hab
  have hu₁ : u x₁ ≠ ⊤ := by intro htop; simp [htop] at hsum₁
  have hv₁ : v x₁ ≠ ⊤ := by intro htop; simp [htop] at hsum₁
  have hu₂ : u x₂ ≠ ⊤ := by intro htop; simp [htop] at hsum₂
  have hv₂ : v x₂ ≠ ⊤ := by intro htop; simp [htop] at hsum₂
  obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp hu₁
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hv₁
  obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp hu₂
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hv₂
  have hrs₁ : r₁ + s₁ ≤ t₁ := by
    rw [← hr₁, ← hs₁, ← WithTop.coe_add, WithTop.coe_le_coe] at hsum₁; exact hsum₁
  have hrs₂ : r₂ + s₂ ≤ t₂ := by
    rw [← hr₂, ← hs₂, ← WithTop.coe_add, WithTop.coe_le_coe] at hsum₂; exact hsum₂
  have hmemu := hu (x := (x₁, r₁)) (y := (x₂, r₂)) ⟨hx₁, hr₁.ge⟩ ⟨hx₂, hr₂.ge⟩ ha hb hab
  have hmemv := hv (x := (x₁, s₁)) (y := (x₂, s₂)) ⟨hx₁, hs₁.ge⟩ ⟨hx₂, hs₂.ge⟩ ha hb hab
  refine ⟨hX hx₁ hx₂ ha hb hab, ?_⟩
  have hadd := add_le_add hmemu.2 hmemv.2
  have hcomb : a * r₁ + b * r₂ + (a * s₁ + b * s₂) ≤ a * t₁ + b * t₂ := by
    have h1 : a * r₁ + b * r₂ + (a * s₁ + b * s₂) = a * (r₁ + s₁) + b * (r₂ + s₂) := by ring
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left hrs₁ ha) (mul_le_mul_of_nonneg_left hrs₂ hb)
  have hle : ((a * r₁ + b * r₂ : ℝ) : WithTop ℝ) + ((a * s₁ + b * s₂ : ℝ) : WithTop ℝ) ≤
      ((a * t₁ + b * t₂ : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    exact hcomb
  exact hadd.trans (by simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hle)

/-- The sum of two epigraph-biconvex functions on `(X, Y)` is epigraph-biconvex on `(X, Y)`. -/
theorem EpiBiconvexOn.add {f g : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) (hg : EpiBiconvexOn g X Y) :
    EpiBiconvexOn (f + g) X Y :=
  ⟨hf.convex_left, hf.convex_right,
    fun y hy ↦ by
      simpa only [Pi.add_apply] using
        convex_epigraph_add (u := fun x ↦ f (x, y)) (v := fun x ↦ g (x, y))
          hf.convex_left (hf.convex_epigraph_left (y := y) hy)
          (hg.convex_epigraph_left (y := y) hy),
    fun x hx ↦ by
      simpa only [Pi.add_apply] using
        convex_epigraph_add (u := fun y ↦ f (x, y)) (v := fun y ↦ g (x, y))
          hf.convex_right (hf.convex_epigraph_right (x := x) hx)
          (hg.convex_epigraph_right (x := x) hx)⟩

/-- Positive scalar multiplication `fun p ↦ (f p).map (w * ·)` (`0 < w`) preserves
epigraph-biconvexity on `(X, Y)`. -/
theorem EpiBiconvexOn.smul_pos {f : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) {w : ℝ} (hw : 0 < w) :
    EpiBiconvexOn (fun p ↦ (f p).map (w * ·)) X Y := by
  refine ⟨hf.convex_left, hf.convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · refine TauCeti.convex_of_height_scale hw.ne' (fun u τ ↦ ?_) (hf.convex_epigraph_left hy)
    simp only [_root_.Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hmap : ((w * τ : ℝ) : WithTop ℝ) = (τ : WithTop ℝ).map (w * ·) := rfl
    rw [hmap, WithTop.map_le_iff (w * ·) (fun {a b} ↦ mul_le_mul_iff_right₀ hw)]
  · refine TauCeti.convex_of_height_scale hw.ne' (fun v τ ↦ ?_) (hf.convex_epigraph_right hx)
    simp only [_root_.Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hmap : ((w * τ : ℝ) : WithTop ℝ) = (τ : WithTop ℝ).map (w * ·) := rfl
    rw [hmap, WithTop.map_le_iff (w * ·) (fun {a b} ↦ mul_le_mul_iff_right₀ hw)]

/-- The pointwise maximum of two epigraph-biconvex functions on `(X, Y)` is epigraph-biconvex on
`(X, Y)`. -/
theorem EpiBiconvexOn.sup {f g : E × F → WithTop ℝ} {X : Set E} {Y : Set F}
    (hf : EpiBiconvexOn f X Y) (hg : EpiBiconvexOn g X Y) :
    EpiBiconvexOn (f ⊔ g) X Y := by
  refine ⟨hf.convex_left, hf.convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : {p : E × ℝ | p.1 ∈ X ∧ (f ⊔ g) (p.1, y) ≤ (p.2 : WithTop ℝ)} =
        {p : E × ℝ | p.1 ∈ X ∧ f (p.1, y) ≤ (p.2 : WithTop ℝ)} ∩
        {p : E × ℝ | p.1 ∈ X ∧ g (p.1, y) ≤ (p.2 : WithTop ℝ)} := by
      ext p
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, Pi.sup_apply, sup_le_iff]
      tauto
    rw [heq]
    exact (hf.convex_epigraph_left hy).inter (hg.convex_epigraph_left hy)
  · have heq : {q : F × ℝ | q.1 ∈ Y ∧ (f ⊔ g) (x, q.1) ≤ (q.2 : WithTop ℝ)} =
        {q : F × ℝ | q.1 ∈ Y ∧ f (x, q.1) ≤ (q.2 : WithTop ℝ)} ∩
        {q : F × ℝ | q.1 ∈ Y ∧ g (x, q.1) ≤ (q.2 : WithTop ℝ)} := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, Pi.sup_apply, sup_le_iff]
      tauto
    rw [heq]
    exact (hf.convex_epigraph_right hx).inter (hg.convex_epigraph_right hx)

/-- The pointwise supremum of a nonempty family of epigraph-biconvex functions on `(X, Y)` into
`WithTop ℝ` is epigraph-biconvex on `(X, Y)`. -/
theorem EpiBiconvexOn.iSup {ι : Type*} [Nonempty ι] {f : ι → E × F → WithTop ℝ}
    {X : Set E} {Y : Set F} (hf : ∀ i, EpiBiconvexOn (f i) X Y) :
    EpiBiconvexOn (fun p ↦ ⨆ i, f i p) X Y := by
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨(hf i₀).convex_left, (hf i₀).convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : {p : E × ℝ | p.1 ∈ X ∧ (⨆ i, f i (p.1, y)) ≤ (p.2 : WithTop ℝ)} =
        ⋂ i, {p : E × ℝ | p.1 ∈ X ∧ f i (p.1, y) ≤ (p.2 : WithTop ℝ)} := by
      ext p
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_iInter,
        ciSup_le_iff (OrderTop.bddAbove _)]
      exact ⟨fun ⟨hx', h⟩ i ↦ ⟨hx', h i⟩, fun h ↦ ⟨(h i₀).1, fun i ↦ (h i).2⟩⟩
    rw [heq]
    exact convex_iInter fun i ↦ (hf i).convex_epigraph_left hy
  · have heq : {q : F × ℝ | q.1 ∈ Y ∧ (⨆ i, f i (x, q.1)) ≤ (q.2 : WithTop ℝ)} =
        ⋂ i, {q : F × ℝ | q.1 ∈ Y ∧ f i (x, q.1) ≤ (q.2 : WithTop ℝ)} := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_iInter,
        ciSup_le_iff (OrderTop.bddAbove _)]
      exact ⟨fun ⟨hy', h⟩ i ↦ ⟨hy', h i⟩, fun h ↦ ⟨(h i₀).1, fun i ↦ (h i).2⟩⟩
    rw [heq]
    exact convex_iInter fun i ↦ (hf i).convex_epigraph_right hx

end Epi

section Sublevel
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ β] [PosSMulMono ℝ β]

/-- Every sublevel set `{p ∈ X ×ˢ Y | f p ≤ α}` of a biconvex function on `(X, Y)` is biconvex on
`(X, Y)`. -/
theorem BiconvexOn.isBiconvexOn_sublevel {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) (α : β) :
    Set.IsBiconvexOn {p ∈ X ×ˢ Y | f p ≤ α} X Y := by
  refine Set.isBiconvexOn_iff.mpr ⟨_root_.Set.sep_subset _ _, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hslice : Set.biconvexSliceLeft {p ∈ X ×ˢ Y | f p ≤ α} X y = {x ∈ X | f (x, y) ≤ α} := by
      ext x
      simp only [Set.mem_biconvexSliceLeft_iff, _root_.Set.mem_ofPred_eq, _root_.Set.mem_prod]
      exact ⟨fun ⟨hx, _, hle⟩ ↦ ⟨hx, hle⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, ⟨hx, hy⟩, hle⟩⟩
    rw [hslice]
    exact (hf.convexOn_left hy).convex_le α
  · have hslice : Set.biconvexSliceRight {p ∈ X ×ˢ Y | f p ≤ α} Y x = {y ∈ Y | f (x, y) ≤ α} := by
      ext y
      simp only [Set.mem_biconvexSliceRight_iff, _root_.Set.mem_ofPred_eq, _root_.Set.mem_prod]
      exact ⟨fun ⟨hy, _, hle⟩ ↦ ⟨hy, hle⟩, fun ⟨hy, hle⟩ ↦ ⟨hy, ⟨hx, hy⟩, hle⟩⟩
    rw [hslice]
    exact (hf.convexOn_right hx).convex_le α

end Sublevel

end ExtendedReal

/-! ### Calculus of biconvex functions -/

section Calculus

section NonnegCombos
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [PartialOrder β]

/-- Every constant function is biconvex on any pair of convex sets `(X, Y)`. -/
theorem biconvexOn_const [Module ℝ β] (c : β) {X : Set E} {Y : Set F} (hX : Convex ℝ X)
    (hY : Convex ℝ Y) : BiconvexOn (fun _ : E × F ↦ c) X Y :=
  ⟨hX, hY, fun _ _ ↦ convexOn_const c hX, fun _ _ ↦ convexOn_const c hY⟩

/-- Nonnegative scalar multiplication (`0 ≤ w`) preserves biconvexity on `(X, Y)`. -/
theorem BiconvexOn.smul [Module ℝ β] [PosSMulMono ℝ β] {f : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) {w : ℝ} (hw : 0 ≤ w) :
    BiconvexOn (fun p ↦ w • f p) X Y :=
  ⟨hf.convex_left, hf.convex_right,
    fun y hy ↦ (hf.convexOn_left (y := y) hy).smul hw,
    fun x hx ↦ (hf.convexOn_right (x := x) hx).smul hw⟩

/-- The sum of two biconvex functions on `(X, Y)` is biconvex on `(X, Y)`. -/
theorem BiconvexOn.add [IsOrderedAddMonoid β] [DistribMulAction ℝ β] {f g : E × F → β}
    {X : Set E} {Y : Set F} (hf : BiconvexOn f X Y) (hg : BiconvexOn g X Y) :
    BiconvexOn (f + g) X Y :=
  ⟨hf.convex_left, hf.convex_right,
    fun y hy ↦ (hf.convexOn_left (y := y) hy).add (hg.convexOn_left (y := y) hy),
    fun x hx ↦ (hf.convexOn_right (x := x) hx).add (hg.convexOn_right (x := x) hx)⟩

/-- Any finite nonnegative linear combination of biconvex functions on convex `(X, Y)` is biconvex
on `(X, Y)`. -/
theorem BiconvexOn.finset_sum [IsOrderedAddMonoid β] [Module ℝ β] [PosSMulMono ℝ β]
    {ι : Type*} {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y)
    {s : Finset ι} {w : ι → ℝ} {f : ι → E × F → β}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, BiconvexOn (f i) X Y) :
    BiconvexOn (fun p ↦ ∑ i ∈ s, w i • f i p) X Y := by
  classical
  induction s using Finset.induction with
  | empty => simpa using biconvexOn_const (0 : β) hX hY
  | insert i s hi ih =>
    have hwi : 0 ≤ w i := hw i (Finset.mem_insert_self i s)
    have hfi : BiconvexOn (f i) X Y := hf i (Finset.mem_insert_self i s)
    have ih' : BiconvexOn (fun p ↦ ∑ j ∈ s, w j • f j p) X Y :=
      ih (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have heq : (fun p ↦ ∑ j ∈ insert i s, w j • f j p) =
        (fun p ↦ w i • f i p) + fun p ↦ ∑ j ∈ s, w j • f j p := by
      ext p; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hfi.smul hwi).add ih'

end NonnegCombos

end Calculus

end Optimization

section BiaffineCompMathlib
open Optimization
variable {E F G H β : Type*} [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

/-- Composing a convex function `h : G → β` on `Z` with a biaffine map `g : E × F → G` on `(X, Y)`
satisfying `g '' (X ×ˢ Y) ⊆ Z` yields a biconvex function on `(X, Y)`. -/
theorem ConvexOn.comp_biaffineOn [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    [AddCommMonoid G] [SMul ℝ G]
    {g : E × F → G} {X : Set E} {Y : Set F} {Z : Set G} {h : G → β}
    (hh : ConvexOn ℝ Z h) (hg : BiaffineOn g X Y) (hgZ : g '' (X ×ˢ Y) ⊆ Z) :
    BiconvexOn (h ∘ g) X Y := by
  refine ⟨hg.convex_left, hg.convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · refine ConvexOn.comp_affineOn hh (hg.affineOn_left hy) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hgZ (_root_.Set.mem_image_of_mem g ⟨hx, hy⟩)
  · refine ConvexOn.comp_affineOn hh (hg.affineOn_right hx) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hgZ (_root_.Set.mem_image_of_mem g ⟨hx, hy⟩)

/-- For linear maps `A₁ : E →ₗ[ℝ] H`, `A₂ : F →ₗ[ℝ] H` into a real inner product space `H`, shifts
`b₁, b₂ : H`, and a convex function `h : ℝ → β`, the composition
`(x, y) ↦ h ⟪A₁ x + b₁, A₂ y + b₂⟫_ℝ` is biconvex on convex `(X, Y)`. -/
theorem ConvexOn.comp_inner_affine_biconvexOn
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : ℝ → β} (hh : ConvexOn ℝ _root_.Set.univ h) (A₁ : E →ₗ[ℝ] H) (A₂ : F →ₗ[ℝ] H)
    (b₁ b₂ : H) {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    BiconvexOn (fun p : E × F ↦ h ⟪A₁ p.1 + b₁, A₂ p.2 + b₂⟫_ℝ) X Y :=
  ConvexOn.comp_biaffineOn hh (LinearMap.inner_affine_biaffineOn A₁ A₂ b₁ b₂ hX hY)
    (_root_.Set.subset_univ _)

end BiaffineCompMathlib

namespace Optimization

section Sup
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β] [Module ℝ β] [PosSMulStrictMono ℝ β]

/-- The pointwise maximum of two biconvex functions on `(X, Y)` is biconvex on `(X, Y)`. -/
theorem BiconvexOn.sup {f g : E × F → β} {X : Set E} {Y : Set F}
    (hf : BiconvexOn f X Y) (hg : BiconvexOn g X Y) :
    BiconvexOn (f ⊔ g) X Y :=
  ⟨hf.convex_left, hf.convex_right,
    fun y hy ↦ (hf.convexOn_left (y := y) hy).sup (hg.convexOn_left (y := y) hy),
    fun x hx ↦ (hf.convexOn_right (x := x) hx).sup (hg.convexOn_right (x := x) hx)⟩

/-- The finite nonempty supremum of biconvex functions on `(X, Y)` is biconvex on `(X, Y)`. -/
theorem BiconvexOn.finset_sup' {ι : Type*} {X : Set E} {Y : Set F}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → E × F → β}
    (hf : ∀ i ∈ s, BiconvexOn (f i) X Y) :
    BiconvexOn (fun p ↦ s.sup' hs (fun i ↦ f i p)) X Y := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs' ih =>
    have hfa : BiconvexOn (f a) X Y := hf a (Finset.mem_cons_self a s)
    have ih' : BiconvexOn (fun p ↦ s.sup' hs' (fun i ↦ f i p)) X Y :=
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    have heq : (fun p ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has)
        (fun i ↦ f i p)) = f a ⊔ fun p ↦ s.sup' hs' (fun i ↦ f i p) := by
      ext p
      exact Finset.sup'_cons (f := fun i ↦ f i p) (H := hs')
    rw [heq]
    exact hfa.sup ih'

end Sup

section ISup
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [ConditionallyCompleteLattice β] [IsOrderedAddMonoid β] [Module ℝ β]
  [PosSMulMono ℝ β]

private lemma convexOn_iSup {ι V : Type*} [Nonempty ι] [AddCommMonoid V] [SMul ℝ V]
    {s : Set V} {f : ι → V → β}
    (hf : ∀ i, ConvexOn ℝ s (f i)) (hbdd : ∀ x ∈ s, BddAbove (_root_.Set.range fun i ↦ f i x)) :
    ConvexOn ℝ s (fun x ↦ ⨆ i, f i x) := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine ciSup_le fun i ↦ ?_
  calc
    f i (a • x + b • y) ≤ a • f i x + b • f i y := (hf i).2 hx hy ha hb hab
    _ ≤ a • (⨆ j, f j x) + b • (⨆ j, f j y) := by
      gcongr
      · exact le_ciSup (hbdd x hx) i
      · exact le_ciSup (hbdd y hy) i

/-- The pointwise supremum of a nonempty family of biconvex functions on `(X, Y)` that is bounded
above at every point of `X ×ˢ Y` is biconvex on `(X, Y)`. -/
theorem BiconvexOn.iSup {ι : Type*} [Nonempty ι] {f : ι → E × F → β} {X : Set E} {Y : Set F}
    (hf : ∀ i, BiconvexOn (f i) X Y)
    (hbdd : ∀ p ∈ X ×ˢ Y, BddAbove (_root_.Set.range fun i ↦ f i p)) :
    BiconvexOn (fun p ↦ ⨆ i, f i p) X Y := by
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨(hf i₀).convex_left, (hf i₀).convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · exact convexOn_iSup (fun i ↦ (hf i).convexOn_left hy) fun x hx ↦ hbdd (x, y) ⟨hx, hy⟩
  · exact convexOn_iSup (fun i ↦ (hf i).convexOn_right hx) fun y hy ↦ hbdd (x, y) ⟨hx, hy⟩

end ISup

section MonotoneComp
variable {E F α β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid α] [PartialOrder α] [SMul ℝ α]
  [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

private lemma convexOn_comp_monotone {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {s : Set V} {Z : Set α} {g : V → α} {h : α → β}
    (hg : ConvexOn ℝ s g) (hh : ConvexOn ℝ Z h) (hhm : MonotoneOn h Z) (hgZ : g '' s ⊆ Z) :
    ConvexOn ℝ s (h ∘ g) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxZ : g x ∈ Z := hgZ (_root_.Set.mem_image_of_mem g hx)
  have hyZ : g y ∈ Z := hgZ (_root_.Set.mem_image_of_mem g hy)
  have hxyZ : g (a • x + b • y) ∈ Z :=
    hgZ (_root_.Set.mem_image_of_mem g (hg.1 hx hy ha hb hab))
  have hcomboZ : a • g x + b • g y ∈ Z := hh.1 hxZ hyZ ha hb hab
  exact (hhm hxyZ hcomboZ (hg.2 hx hy ha hb hab)).trans (hh.2 hxZ hyZ ha hb hab)

/-- If `g : E × F → α` is biconvex on `(X, Y)` with `g '' (X ×ˢ Y) ⊆ Z` and `h : α → β` is convex
and monotone on `Z`, then `h ∘ g` is biconvex on `(X, Y)`. -/
theorem BiconvexOn.comp_monotone {g : E × F → α} {X : Set E} {Y : Set F} {Z : Set α}
    {h : α → β} (hg : BiconvexOn g X Y) (hh : ConvexOn ℝ Z h) (hhm : MonotoneOn h Z)
    (hgZ : g '' (X ×ˢ Y) ⊆ Z) :
    BiconvexOn (h ∘ g) X Y := by
  refine ⟨hg.convex_left, hg.convex_right, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · refine convexOn_comp_monotone (hg.convexOn_left hy) hh hhm ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hgZ (_root_.Set.mem_image_of_mem g ⟨hx, hy⟩)
  · refine convexOn_comp_monotone (hg.convexOn_right hx) hh hhm ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hgZ (_root_.Set.mem_image_of_mem g ⟨hx, hy⟩)

end MonotoneComp

section PiMonotoneComp
variable {E F β : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommMonoid β] [PartialOrder β] [SMul ℝ β]

/-- If `g i : E × F → ℝ` (`i : ι`) are biconvex on `(X, Y)` with convex `(X, Y)`, and
`h : (ι → ℝ) → β` is convex and componentwise nondecreasing on `Z` containing
`fun i ↦ g i p` for every `p ∈ X ×ˢ Y`, then `fun p ↦ h fun i ↦ g i p` is biconvex on
`(X, Y)`. -/
theorem BiconvexOn.comp_pi_monotone {ι : Type*} {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) {g : ι → E × F → ℝ} (hg : ∀ i, BiconvexOn (g i) X Y)
    {Z : Set (ι → ℝ)} {h : (ι → ℝ) → β} (hh : ConvexOn ℝ Z h) (hhm : MonotoneOn h Z)
    (hgZ : (fun p i ↦ g i p) '' (X ×ˢ Y) ⊆ Z) :
    BiconvexOn (fun p ↦ h fun i ↦ g i p) X Y := by
  have hpi : BiconvexOn (fun p i ↦ g i p) X Y := by
    refine ⟨hX, hY, fun y hy ↦ ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab i ↦ ?_⟩,
      fun x hx ↦ ⟨hY, fun y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦ ?_⟩⟩
    · exact ((hg i).convexOn_left hy).2 hx₁ hx₂ ha hb hab
    · exact ((hg i).convexOn_right hx).2 hy₁ hy₂ ha hb hab
  exact hpi.comp_monotone hh hhm hgZ

end PiMonotoneComp

section DisjointProducts
variable {E F : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- The product `(x, y) ↦ f x * g y` of an affine function `f` on `X` and an affine function `g`
on `Y` is biaffine on `(X, Y)`. -/
theorem BiaffineOn.mul_prod {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : AffineOn f X) (hg : AffineOn g Y) :
    BiaffineOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.convex, hg.convex, fun y _ ↦ ⟨hf.convex, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
    fun x _ ↦ ⟨hg.convex, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩⟩
  · simp only [hf.map_combo hx₁ hx₂ ha hb hab, smul_eq_mul]; ring
  · simp only [hg.map_combo hy₁ hy₂ ha hb hab, smul_eq_mul]; ring

/-- The product `(x, y) ↦ f x * g y` is biconvex on `(X, Y)` when `f` is affine and nonnegative
on `X` and `g` is convex on `Y`. -/
theorem BiconvexOn.mul_affine_nonneg_convex {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : AffineOn f X) (hf0 : ∀ x ∈ X, 0 ≤ f x) (hg : ConvexOn ℝ Y g) :
    BiconvexOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.convex, hg.1, fun y _ ↦ ⟨hf.convex, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · simp only [hf.map_combo hx₁ hx₂ ha hb hab, smul_eq_mul]; linarith
  · simpa [smul_eq_mul] using hg.smul (hf0 x hx)

/-- The product `(x, y) ↦ f x * g y` is biconvex on `(X, Y)` when `f` is convex on `X` and `g` is
affine and nonnegative on `Y`. -/
theorem BiconvexOn.mul_convex_affine_nonneg {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : ConvexOn ℝ X f) (hg : AffineOn g Y) (hg0 : ∀ y ∈ Y, 0 ≤ g y) :
    BiconvexOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.1, hg.convex, fun y hy ↦ ?_,
    fun x _ ↦ ⟨hg.convex, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩⟩
  · simpa [smul_eq_mul, mul_comm] using hf.smul (hg0 y hy)
  · simp only [hg.map_combo hy₁ hy₂ ha hb hab, smul_eq_mul]; linarith

/-- The product `(x, y) ↦ f x * g y` is biconvex on `(X, Y)` when `f` is affine and nonpositive
on `X` and `g` is concave on `Y`. -/
theorem BiconvexOn.mul_affine_nonpos_concave {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : AffineOn f X) (hf0 : ∀ x ∈ X, f x ≤ 0) (hg : ConcaveOn ℝ Y g) :
    BiconvexOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.convex, hg.1, fun y _ ↦ ⟨hf.convex, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · simp only [hf.map_combo hx₁ hx₂ ha hb hab, smul_eq_mul]; linarith
  · simpa [smul_eq_mul, neg_mul_neg] using hg.neg.smul (neg_nonneg.mpr (hf0 x hx))

/-- The product `(x, y) ↦ f x * g y` is biconvex on `(X, Y)` when `f` is concave on `X` and `g`
is affine and nonpositive on `Y`. -/
theorem BiconvexOn.mul_concave_affine_nonpos {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : ConcaveOn ℝ X f) (hg : AffineOn g Y) (hg0 : ∀ y ∈ Y, g y ≤ 0) :
    BiconvexOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.1, hg.convex, fun y hy ↦ ?_,
    fun x _ ↦ ⟨hg.convex, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩⟩
  · simpa [smul_eq_mul, mul_comm, neg_mul_neg] using hf.neg.smul (neg_nonneg.mpr (hg0 y hy))
  · simp only [hg.map_combo hy₁ hy₂ ha hb hab, smul_eq_mul]; linarith

/-- The product `(x, y) ↦ f x * g y` is biconvex on `(X, Y)` when `f` is convex and nonnegative
on `X` and `g` is convex and nonnegative on `Y`. -/
theorem BiconvexOn.mul_convex_nonneg {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : ConvexOn ℝ X f) (hf0 : ∀ x ∈ X, 0 ≤ f x)
    (hg : ConvexOn ℝ Y g) (hg0 : ∀ y ∈ Y, 0 ≤ g y) :
    BiconvexOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.1, hg.1, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [smul_eq_mul, mul_comm] using hf.smul (hg0 y hy)
  · simpa [smul_eq_mul] using hg.smul (hf0 x hx)

/-- The product `(x, y) ↦ f x * g y` is biconvex on `(X, Y)` when `f` is concave and nonpositive
on `X` and `g` is concave and nonpositive on `Y`. -/
theorem BiconvexOn.mul_concave_nonpos {f : E → ℝ} {g : F → ℝ} {X : Set E} {Y : Set F}
    (hf : ConcaveOn ℝ X f) (hf0 : ∀ x ∈ X, f x ≤ 0)
    (hg : ConcaveOn ℝ Y g) (hg0 : ∀ y ∈ Y, g y ≤ 0) :
    BiconvexOn (fun p : E × F ↦ f p.1 * g p.2) X Y := by
  refine ⟨hf.1, hg.1, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [smul_eq_mul, mul_comm, neg_mul_neg] using hf.neg.smul (neg_nonneg.mpr (hg0 y hy))
  · simpa [smul_eq_mul, neg_mul_neg] using hg.neg.smul (neg_nonneg.mpr (hf0 x hx))

end DisjointProducts

/-! ### Nonconvex witness -/

section Witness

/-- The function `(x, y) ↦ x ^ 2 * y ^ 2` on `ℝ × ℝ` is globally biconvex. -/
theorem biconvex_sq_mul_sq : Biconvex fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2 := by
  have hsq : ConvexOn ℝ _root_.Set.univ fun x : ℝ ↦ x ^ 2 := even_two.convexOn_pow
  exact biconvexOn_univ_iff.mp
    (BiconvexOn.mul_convex_nonneg hsq (fun x _ ↦ sq_nonneg x) hsq (fun y _ ↦ sq_nonneg y))

/-- The function `(x, y) ↦ x ^ 2 * y ^ 2` is not jointly convex on `ℝ × ℝ`, as
`(3 / 2) ^ 4 = 81 / 16 > 4` at the midpoint of `(1, 2)` and `(2, 1)`. -/
theorem not_convexOn_sq_mul_sq :
    ¬ ConvexOn ℝ _root_.Set.univ fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2 := by
  intro hconv
  have hineq := hconv.2 (_root_.Set.mem_univ ((1 : ℝ), (2 : ℝ)))
    (_root_.Set.mem_univ ((2 : ℝ), (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [Prod.smul_mk, Prod.mk_add_mk] at hineq

end Witness

end Optimization

end PaperLib
