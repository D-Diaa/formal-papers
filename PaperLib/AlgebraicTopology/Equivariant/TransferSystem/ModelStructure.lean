module

public import Mathlib.CategoryTheory.Localization.Predicate
public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
public import PaperLib.AlgebraicTopology.Equivariant.TransferSystem.Basic

import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Decomposability, Weak Equivalence Properties, and Model Structures on Finite Lattices

This module develops the homotopy-theoretic classification of closed model category structures
(`HomotopicalAlgebra.ModelCategory`) on preorders and finite bounded lattices via transfer and
cotransfer subcategories:

1. **Object equivalence, thin homotopy categories, and component comparison on preorders**:
   zig-zag object equivalence `PaperLib.CategoryTheory.MorphismProperty.ObjEqv`
   (`PaperLib.HomotopicalAlgebra.WeakEqvRel`), thinness of localizations
   (`PaperLib.HomotopicalAlgebra.subsingleton_hom_of_isLocalization`),
   cofibrant-to-fibrant order comparison, and connected-component criteria for weak equivalences.
2. **Decomposable morphism properties and Droz–Zakharevich decomposability**:
   `PaperLib.CategoryTheory.MorphismProperty.IsDecomposable`, automatic two-out-of-three closure
   (`PaperLib.CategoryTheory.MorphismProperty.instHasTwoOutOfThreePropertyOfIsDecomposable`), and
   Droz–Zakharevich decomposability
   `PaperLib.HomotopicalAlgebra.instIsDecomposableWeakEquivalences` on preorder (hence lattice)
   model categories.
3. **Extremal contained (co)transfer subcategories and weak equivalence characterizations**:
   `PaperLib.CategoryTheory.MorphismProperty.maxTransferSubcategory`,
   `PaperLib.CategoryTheory.MorphismProperty.maxCotransferSubcategory`,
   `PaperLib.CategoryTheory.MorphismProperty.minAcyclicFibrations`, short-arrow chain
   factorizations, and the Mazur–Osorno–Roitzheim–Santhanam–Van Niel–Zapata Castro theorems
   `PaperLib.HomotopicalAlgebra.isWeakEquivalenceProperty_iff_comp_eq` and
   `PaperLib.HomotopicalAlgebra.isWeakEquivalenceProperty_iff_shortArrow_factorization`.
4. **Acyclic-fibration interval theorem, classification, finiteness, and `Bool` benchmark**:
   `PaperLib.HomotopicalAlgebra.minTransferSubcategory`, explicit model-structure constructor
   `PaperLib.HomotopicalAlgebra.ModelCategory.ofWeakEquivalenceAndTransfer`, interval
   characterizations `PaperLib.HomotopicalAlgebra.exists_modelCategory_with_trivialFibrations_iff`
   and `PaperLib.HomotopicalAlgebra.exists_modelCategory_with_trivialFibrations_iff_le`,
   sigma-interval equivalence
   `PaperLib.HomotopicalAlgebra.ModelCategory.equivSigmaTransferInterval`, `Finite` / `Fintype` /
   `DecidableEq` instances on `ModelCategory L`, and
   `PaperLib.HomotopicalAlgebra.ModelCategory.card_bool`.

## Main definitions

- `PaperLib.CategoryTheory.MorphismProperty.ObjEqv`, `PaperLib.HomotopicalAlgebra.WeakEqvRel`:
  zig-zag connected-component equivalence relation of a morphism property and of weak equivalences.
- `PaperLib.CategoryTheory.MorphismProperty.IsDecomposable`: morphism properties closed under
  factoring compositions.
- `PaperLib.HomotopicalAlgebra.IsWeakEquivalenceProperty`: predicate asserting that a morphism
  property is the class of weak equivalences of some closed model category structure.
- `PaperLib.CategoryTheory.MorphismProperty.maxTransferSubcategory`,
  `PaperLib.CategoryTheory.MorphismProperty.maxCotransferSubcategory`,
  `PaperLib.CategoryTheory.MorphismProperty.minAcyclicFibrations`,
  `PaperLib.HomotopicalAlgebra.minTransferSubcategory`: extremal transfer and cotransfer
  subcategories contained in or generated from a morphism property.
- `PaperLib.CategoryTheory.MorphismProperty.HasShortArrowFactorization`: short-arrow
  pushout/pullback factorization property on a lattice.
- `PaperLib.HomotopicalAlgebra.ModelCategory.trivialFibrationTransfer`,
  `PaperLib.HomotopicalAlgebra.ModelCategory.ofWeakEquivalenceAndTransfer`,
  `PaperLib.HomotopicalAlgebra.ModelCategory.equivSigmaTransferInterval`,
  `PaperLib.HomotopicalAlgebra.ModelCategory.equivFinThreeBool`: bundled trivial-fibration transfer
  subcategories, interval model-structure constructor, and `Bool` classification equivalence.

## Main results

- `PaperLib.HomotopicalAlgebra.subsingleton_hom_of_isLocalization`,
  `PaperLib.HomotopicalAlgebra.nonempty_hom_of_objEqv_of_isCofibrant_of_isFibrant`,
  `PaperLib.HomotopicalAlgebra.le_of_objEqv_of_isCofibrant_of_isFibrant`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_of_objEqv`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_iff_objEqv`.
- `PaperLib.CategoryTheory.MorphismProperty.instHasTwoOutOfThreePropertyOfIsDecomposable`,
  `PaperLib.HomotopicalAlgebra.instIsDecomposableWeakEquivalences`.
- `PaperLib.CategoryTheory.exists_shortArrow_chain`,
  `PaperLib.HomotopicalAlgebra.isWeakEquivalenceProperty_iff_comp_eq`,
  `PaperLib.HomotopicalAlgebra.isWeakEquivalenceProperty_iff_shortArrow_factorization`,
  `PaperLib.HomotopicalAlgebra.isWeakEquivalenceProperty_tfae`.
- `PaperLib.HomotopicalAlgebra.minTransferSubcategory_le_maxTransferSubcategory`,
  `PaperLib.HomotopicalAlgebra.exists_modelCategory_with_trivialFibrations_iff`,
  `PaperLib.HomotopicalAlgebra.exists_modelCategory_with_trivialFibrations_iff_le`,
  `PaperLib.HomotopicalAlgebra.ModelCategory.card_bool`,
  `PaperLib.HomotopicalAlgebra.ModelCategory.fintypeCard_bool`.

## References

- D. G. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics 43, Springer-Verlag, 1967.
  DOI: `10.1007/bfb0097438`.
- P. S. Hirschhorn, *Model Categories and Their Localizations*, Mathematical Surveys and
  Monographs 99, American Mathematical Society, 2003. DOI: `10.1090/surv/099`.
- J.-M. Droz and I. Zakharevich, *Model categories with simple homotopy categories*, Theory Appl.
  Categ. 30 (2015), No. 2, 15–39. DOI: `10.70930/tac/edjvflmi`.
- E. E. Franchere, K. Ormsby, A. M. Osorno, W. Qin, and R. Waugh, *Self-duality of the lattice of
  transfer systems via weak factorization systems*, Homology, Homotopy and Applications 24(2)
  (2022), 115–134. DOI: `10.4310/hha.2022.v24.n2.a6`.
- S. Balchin, K. Ormsby, A. M. Osorno, and C. Roitzheim, *Model structures on finite total
  orders*, Math. Z. 304 (2023), art. 40. DOI: `10.1007/s00209-023-03287-6`.
-/

public section

universe v v₁ u u₁

/-! ### Part 1: Object Equivalence, Thin Homotopy Categories, and Component Comparison -/

namespace PaperLib.CategoryTheory.MorphismProperty

open _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty
open PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.TransferSystem

section ObjEqv

variable {C : Type u} [Category.{v} C]

/-- Two objects `x, y : C` lie in the same `W`-connected component (`ObjEqv W x y`) if they are
linked by a finite zig-zag of morphisms belonging to `W : MorphismProperty C`. -/
@[expose] def ObjEqv (W : MorphismProperty C) : C → C → Prop :=
  Relation.EqvGen (fun x y ↦ ∃ f : x ⟶ y, W f)

lemma objEqv_def (W : MorphismProperty C) :
    ObjEqv W = Relation.EqvGen (fun x y ↦ ∃ f : x ⟶ y, W f) := rfl

@[grind =]
lemma objEqv_iff (W : MorphismProperty C) (x y : C) :
    ObjEqv W x y ↔ Relation.EqvGen (fun x y ↦ ∃ f : x ⟶ y, W f) x y := Iff.rfl

/-- Any morphism `f : x ⟶ y` satisfying `W f` witnesses `ObjEqv W x y`. -/
theorem ObjEqv.of_hom {W : MorphismProperty C} {x y : C} (f : x ⟶ y) (hf : W f) :
    ObjEqv W x y := Relation.EqvGen.rel x y ⟨f, hf⟩

/-- Reflexivity of `ObjEqv`. -/
@[refl]
theorem ObjEqv.refl (W : MorphismProperty C) (x : C) : ObjEqv W x x :=
  Relation.EqvGen.refl x

/-- Symmetry of `ObjEqv`. -/
@[symm]
theorem ObjEqv.symm {W : MorphismProperty C} {x y : C} (h : ObjEqv W x y) : ObjEqv W y x :=
  Relation.EqvGen.symm x y h

/-- Transitivity of `ObjEqv`. -/
@[trans]
theorem ObjEqv.trans {W : MorphismProperty C} {x y z : C}
    (h₁ : ObjEqv W x y) (h₂ : ObjEqv W y z) : ObjEqv W x z :=
  Relation.EqvGen.trans x y z h₁ h₂

/-- `ObjEqv W` is an equivalence relation on the objects of `C`. -/
theorem ObjEqv.equivalence (W : MorphismProperty C) : _root_.Equivalence (ObjEqv W) :=
  Relation.EqvGen.is_equivalence _

/-- Monotonicity of `ObjEqv` with respect to inclusion of morphism properties. -/
theorem ObjEqv.mono {W W' : MorphismProperty C} (hWW' : W ≤ W') {x y : C} (h : ObjEqv W x y) :
    ObjEqv W' x y := by
  induction h with
  | rel _ _ hf => obtain ⟨f, hf⟩ := hf; exact .of_hom f (hWW' f hf)
  | refl u => exact .refl W' u
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any functor `L : C ⥤ H` inverting `W` sends `W`-equivalent objects to isomorphic objects. -/
theorem ObjEqv.nonempty_iso_of_inverts {W : MorphismProperty C} {H : Type u₁} [Category.{v₁} H]
    (L : C ⥤ H) (hL : W.IsInvertedBy L) {x y : C} (h : ObjEqv W x y) :
    Nonempty (L.obj x ≅ L.obj y) := by
  induction h with
  | rel _ _ hf =>
    obtain ⟨f, hf⟩ := hf
    have : IsIso (L.map f) := hL f hf
    exact ⟨asIso (L.map f)⟩
  | refl u => exact ⟨Iso.refl (L.obj u)⟩
  | symm _ _ _ ih => obtain ⟨e⟩ := ih; exact ⟨e.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂; exact ⟨e₁.trans e₂⟩

end ObjEqv

end PaperLib.CategoryTheory.MorphismProperty

namespace PaperLib.HomotopicalAlgebra

open _root_.HomotopicalAlgebra _root_.CategoryTheory Category Limits MorphismProperty
open PaperLib.CategoryTheory.MorphismProperty

section WeakEqvRelAndCofibrantFibrant

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- Two objects `x, y : C` are weakly equivalent (`WeakEqvRel C x y`) if they lie in the same
`(weakEquivalences C)`-connected component. -/
@[expose] def WeakEqvRel [CategoryWithWeakEquivalences C] : C → C → Prop :=
  ObjEqv (weakEquivalences C)

variable (C) in
lemma weakEqvRel_def [CategoryWithWeakEquivalences C] :
    WeakEqvRel C = ObjEqv (weakEquivalences C) := rfl

@[simp, grind =]
lemma weakEqvRel_iff [CategoryWithWeakEquivalences C] (x y : C) :
    WeakEqvRel C x y ↔ ObjEqv (weakEquivalences C) x y := Iff.rfl

/-- Any weak equivalence `f : x ⟶ y` witnesses `WeakEqvRel C x y`. -/
theorem WeakEqvRel.of_weakEquivalence [CategoryWithWeakEquivalences C] {x y : C} (f : x ⟶ y)
    [WeakEquivalence f] : WeakEqvRel C x y :=
  ObjEqv.of_hom f (mem_weakEquivalences f)

/-- In any model category `C`, if `q` is cofibrant, `t` is fibrant, and
`ObjEqv (weakEquivalences C) q t`, then `Nonempty (q ⟶ t)`. -/
theorem nonempty_hom_of_objEqv_of_isCofibrant_of_isFibrant [ModelCategory C] {q t : C}
    [IsCofibrant q] [IsFibrant t] (h : ObjEqv (weakEquivalences C) q t) :
    Nonempty (q ⟶ t) := by
  let L := (weakEquivalences C).Q
  obtain ⟨e⟩ := h.nonempty_iso_of_inverts L (Localization.inverts L (weakEquivalences C))
  obtain ⟨f, _⟩ := map_surjective_of_isLocalization L q t e.hom
  exact ⟨f⟩

end WeakEqvRelAndCofibrantFibrant

section ThinHomotopyOnPreorders

variable {C : Type u} [Preorder C] [ModelCategory C]

/-- **Thinness of the homotopy category of a preorder model category**: for any localization functor
`L : C ⥤ H` with respect to `weakEquivalences C`, every hom-type `L.obj X ⟶ L.obj Y` is a
`Subsingleton`. -/
theorem subsingleton_hom_of_isLocalization {H : Type u₁} [Category.{v₁} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] (X Y : C) :
    Subsingleton (L.obj X ⟶ L.obj Y) := by
  let qX := factorizationData (cofibrations C) (trivialFibrations C) (initial.to X)
  let rY := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from Y)
  have : IsCofibrant qX.Z := by
    rw [isCofibrant_iff_of_isInitial qX.i initialIsInitial]; infer_instance
  have : IsFibrant rY.Z := by
    rw [isFibrant_iff_of_isTerminal rY.p terminalIsTerminal]; infer_instance
  have : IsIso (L.map qX.p) :=
    Localization.inverts L (weakEquivalences C) qX.p (mem_weakEquivalences qX.p)
  have : IsIso (L.map rY.i) :=
    Localization.inverts L (weakEquivalences C) rY.i (mem_weakEquivalences rY.i)
  have : Subsingleton (L.obj qX.Z ⟶ L.obj rY.Z) := ⟨fun u v ↦ by
    obtain ⟨u₀, rfl⟩ := map_surjective_of_isLocalization L qX.Z rY.Z u
    obtain ⟨v₀, rfl⟩ := map_surjective_of_isLocalization L qX.Z rY.Z v
    exact congrArg L.map (Subsingleton.elim u₀ v₀)⟩
  exact (Iso.homCongr (asIso (L.map qX.p)) (asIso (L.map rY.i)).symm).symm.injective.subsingleton

/-- In a preorder model category `C`, if `q` is cofibrant, `t` is fibrant, and
`ObjEqv (weakEquivalences C) q t`, then `q ≤ t`. -/
theorem le_of_objEqv_of_isCofibrant_of_isFibrant {q t : C}
    [IsCofibrant q] [IsFibrant t] (h : ObjEqv (weakEquivalences C) q t) : q ≤ t :=
  let ⟨f⟩ := nonempty_hom_of_objEqv_of_isCofibrant_of_isFibrant h; f.le

/-- **Cofibrant-to-fibrant comparison for the homotopy preorder**: for any localization functor
`L : C ⥤ H` of a preorder model category `C`, cofibrant `c` with
`ObjEqv (weakEquivalences C) x c`, and fibrant `d` with `ObjEqv (weakEquivalences C) y d`,
`Nonempty (L.obj x ⟶ L.obj y) ↔ c ≤ d`. -/
theorem nonempty_hom_localization_iff_le_of_isCofibrant_of_isFibrant
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {x y c d : C} [IsCofibrant c] [IsFibrant d]
    (hxc : ObjEqv (weakEquivalences C) x c) (hyd : ObjEqv (weakEquivalences C) y d) :
    Nonempty (L.obj x ⟶ L.obj y) ↔ c ≤ d := by
  obtain ⟨ex⟩ := hxc.nonempty_iso_of_inverts L (Localization.inverts L (weakEquivalences C))
  obtain ⟨ey⟩ := hyd.nonempty_iso_of_inverts L (Localization.inverts L (weakEquivalences C))
  refine ⟨fun ⟨u⟩ ↦ ?_, fun hcd ↦ ⟨ex.hom ≫ L.map (homOfLE hcd) ≫ ey.inv⟩⟩
  obtain ⟨f, _⟩ := map_surjective_of_isLocalization L c d (ex.inv ≫ u ≫ ey.hom); exact f.le

private lemma exists_bifibrant_objEqv (x : C) :
    ∃ r : C, IsCofibrant r ∧ IsFibrant r ∧ ObjEqv (weakEquivalences C) x r := by
  let q := factorizationData (cofibrations C) (trivialFibrations C) (initial.to x)
  let r := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from q.Z)
  have : IsCofibrant q.Z := by
    rw [isCofibrant_iff_of_isInitial q.i initialIsInitial]; infer_instance
  refine ⟨r.Z, isCofibrant_of_cofibration r.i, ?_,
    (ObjEqv.of_hom q.p (mem_weakEquivalences q.p)).symm.trans
      (ObjEqv.of_hom r.i (mem_weakEquivalences r.i))⟩
  rw [isFibrant_iff_of_isTerminal r.p terminalIsTerminal]; infer_instance

/-- Two objects `x, y` of a preorder model category `C` lie in the same `(weakEquivalences C)`
component if and only if their images in any localization `L : C ⥤ H` are isomorphic. -/
theorem objEqv_weakEquivalences_iff_nonempty_iso {H : Type u₁} [Category.{v₁} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] (x y : C) :
    ObjEqv (weakEquivalences C) x y ↔ Nonempty (L.obj x ≅ L.obj y) := by
  refine ⟨fun h ↦ h.nonempty_iso_of_inverts L (Localization.inverts L (weakEquivalences C)),
    fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨rx, _, _, hx⟩ := exists_bifibrant_objEqv x
  obtain ⟨ry, _, _, hy⟩ := exists_bifibrant_objEqv y
  have hxy : rx ≤ ry :=
    (nonempty_hom_localization_iff_le_of_isCofibrant_of_isFibrant L hx hy).mp ⟨e.hom⟩
  have hyx : ry ≤ rx :=
    (nonempty_hom_localization_iff_le_of_isCofibrant_of_isFibrant L hy hx).mp ⟨e.inv⟩
  have : IsIso (homOfLE hxy) := ⟨⟨homOfLE hyx, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact hx.trans ((ObjEqv.of_hom (homOfLE hxy) (mem_weakEquivalences _)).trans hy.symm)

/-- Mutual-morphism criterion for `ObjEqv (weakEquivalences C) x y` in any localization
`L : C ⥤ H` of a preorder model category `C`. -/
theorem objEqv_weakEquivalences_iff_nonempty_hom {H : Type u₁} [Category.{v₁} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] (x y : C) :
    ObjEqv (weakEquivalences C) x y ↔
      Nonempty (L.obj x ⟶ L.obj y) ∧ Nonempty (L.obj y ⟶ L.obj x) := by
  rw [objEqv_weakEquivalences_iff_nonempty_iso L]
  have := subsingleton_hom_of_isLocalization L x x
  have := subsingleton_hom_of_isLocalization L y y
  exact ⟨fun ⟨e⟩ ↦ ⟨⟨e.hom⟩, ⟨e.inv⟩⟩,
    fun ⟨⟨u⟩, ⟨v⟩⟩ ↦ ⟨⟨u, v, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

/-- In a preorder model category `C`, any morphism `f : x ⟶ y` between objects in the same
`(weakEquivalences C)`-connected component is a weak equivalence. -/
theorem weakEquivalence_of_objEqv {x y : C} (h : ObjEqv (weakEquivalences C) x y) (f : x ⟶ y) :
    WeakEquivalence f := by
  let L := (weakEquivalences C).Q
  obtain ⟨e⟩ := h.nonempty_iso_of_inverts L (Localization.inverts L (weakEquivalences C))
  have := subsingleton_hom_of_isLocalization L x x
  have := subsingleton_hom_of_isLocalization L y y
  have hiso : IsIso (L.map f) := ⟨⟨e.inv, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact (isIso_map_iff_weakEquivalence L f).mp hiso

/-- In a preorder model category `C`, `f : x ⟶ y` is a weak equivalence iff
`ObjEqv (weakEquivalences C) x y`. -/
theorem weakEquivalence_iff_objEqv {x y : C} (f : x ⟶ y) :
    WeakEquivalence f ↔ ObjEqv (weakEquivalences C) x y :=
  ⟨fun hf ↦ ObjEqv.of_hom f ((weakEquivalence_iff f).mp hf),
   fun h ↦ weakEquivalence_of_objEqv h f⟩

end ThinHomotopyOnPreorders

end PaperLib.HomotopicalAlgebra

/-! ### Part 2: Decomposable Morphism Properties and the Droz–Zakharevich Lemma -/

namespace PaperLib.CategoryTheory.MorphismProperty

open _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty

section IsDecomposable

variable {C : Type*} [Category* C]

/-- A morphism property `W` on `C` is decomposable (`IsDecomposable W`) if whenever `f ≫ g`
belongs to `W`, both factors `f` and `g` belong to `W`. -/
class IsDecomposable (W : MorphismProperty C) : Prop where
  /-- Membership of `f ≫ g` in `W` forces both `f` and `g` to belong to `W`. -/
  of_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : W (f ≫ g) → W f ∧ W g

/-- Equivalence unfolding `IsDecomposable`. -/
@[grind =]
lemma isDecomposable_iff (W : MorphismProperty C) :
    IsDecomposable W ↔ ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), W (f ≫ g) → W f ∧ W g :=
  ⟨fun h _ _ _ f g hfg ↦ h.of_comp f g hfg, fun h ↦ ⟨fun f g hfg ↦ h f g hfg⟩⟩

/-- Propositional equality unfolding `IsDecomposable`. -/
lemma isDecomposable_def (W : MorphismProperty C) :
    IsDecomposable W = (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), W (f ≫ g) → W f ∧ W g) :=
  propext (isDecomposable_iff W)

/-- Left-factor projection for a decomposable morphism property `W`. -/
theorem of_comp_left {W : MorphismProperty C} [IsDecomposable W] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : W (f ≫ g)) : W f := (IsDecomposable.of_comp f g hfg).1

/-- Right-factor projection for a decomposable morphism property `W`. -/
theorem of_comp_right {W : MorphismProperty C} [IsDecomposable W] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : W (f ≫ g)) : W g := (IsDecomposable.of_comp f g hfg).2

/-- Every decomposable morphism property `W` satisfies `W.HasOfPostcompProperty W'`. -/
scoped instance (priority := 100) instHasOfPostcompPropertyOfIsDecomposable
    (W W' : MorphismProperty C) [IsDecomposable W] : W.HasOfPostcompProperty W' where
  of_postcomp f g _ hfg := of_comp_left f g hfg

/-- Every decomposable morphism property `W` satisfies `W.HasOfPrecompProperty W'`. -/
scoped instance (priority := 100) instHasOfPrecompPropertyOfIsDecomposable
    (W W' : MorphismProperty C) [IsDecomposable W] : W.HasOfPrecompProperty W' where
  of_precomp f g _ hfg := of_comp_right f g hfg

/-- Every multiplicative decomposable morphism property satisfies the two-out-of-three property. -/
scoped instance (priority := 100) instHasTwoOutOfThreePropertyOfIsDecomposable
    (W : MorphismProperty C) [W.IsMultiplicative] [IsDecomposable W] :
    W.HasTwoOutOfThreeProperty where

/-- `⊤` is decomposable. -/
instance instIsDecomposableTop : IsDecomposable (⊤ : MorphismProperty C) where
  of_comp _ _ _ := ⟨trivial, trivial⟩

/-- `⊥` is decomposable. -/
instance instIsDecomposableBot : IsDecomposable (⊥ : MorphismProperty C) where
  of_comp _ _ h := False.elim h

/-- Binary meets preserve `IsDecomposable`. -/
instance instIsDecomposableInf {W₁ W₂ : MorphismProperty C}
    [IsDecomposable W₁] [IsDecomposable W₂] : IsDecomposable (W₁ ⊓ W₂) where
  of_comp f g h := ⟨⟨of_comp_left f g h.1, of_comp_left f g h.2⟩,
    ⟨of_comp_right f g h.1, of_comp_right f g h.2⟩⟩

/-- Arbitrary `sInf` intersections preserve `IsDecomposable`. -/
theorem IsDecomposable.sInf {S : Set (MorphismProperty C)}
    (h : ∀ W ∈ S, IsDecomposable W) : IsDecomposable (sInf S) where
  of_comp f g hfg := by
    rw [sInf_iff, sInf_iff]; rw [sInf_iff] at hfg
    exact ⟨fun W hW ↦ @of_comp_left _ _ W (h W hW) _ _ _ f g (hfg W hW),
      fun W hW ↦ @of_comp_right _ _ W (h W hW) _ _ _ f g (hfg W hW)⟩

/-- Indexed `iInf` intersections preserve `IsDecomposable`. -/
instance IsDecomposable.iInf {ι : Sort*} {W : ι → MorphismProperty C}
    [∀ i, IsDecomposable (W i)] : IsDecomposable (⨅ i, W i) :=
  IsDecomposable.sInf (by rintro _ ⟨i, rfl⟩; infer_instance)

/-- Preimages of decomposable morphism properties under any functor are decomposable. -/
instance IsDecomposable.inverseImage {D : Type*} [Category* D] {W : MorphismProperty D}
    [IsDecomposable W] (F : C ⥤ D) : IsDecomposable (W.inverseImage F) where
  of_comp f g hfg := by
    change W (F.map (f ≫ g)) at hfg; rw [F.map_comp] at hfg
    exact ⟨of_comp_left (F.map f) (F.map g) hfg, of_comp_right (F.map f) (F.map g) hfg⟩

/-- Passing to `Cᵒᵖ` preserves `IsDecomposable`. -/
instance instIsDecomposableOp (W : MorphismProperty C) [IsDecomposable W] :
    IsDecomposable W.op where
  of_comp f g hfg := ⟨of_comp_right g.unop f.unop hfg, of_comp_left g.unop f.unop hfg⟩

/-- Passing from `Cᵒᵖ` preserves `IsDecomposable`. -/
instance instIsDecomposableUnop (W : MorphismProperty Cᵒᵖ) [IsDecomposable W] :
    IsDecomposable W.unop where
  of_comp f g hfg := ⟨of_comp_right g.op f.op hfg, of_comp_left g.op f.op hfg⟩

/-- `W.op` is decomposable on `Cᵒᵖ` if and only if `W` is decomposable on `C`. -/
@[grind =]
theorem isDecomposable_op_iff (W : MorphismProperty C) : IsDecomposable W.op ↔ IsDecomposable W :=
  ⟨fun h ↦ @instIsDecomposableUnop _ _ W.op h, fun _ ↦ inferInstance⟩

/-- `W.unop` is decomposable on `C` if and only if `W` is decomposable on `Cᵒᵖ`. -/
@[grind =]
theorem isDecomposable_unop_iff (W : MorphismProperty Cᵒᵖ) :
    IsDecomposable W.unop ↔ IsDecomposable W :=
  ⟨fun h ↦ @instIsDecomposableOp _ _ W.unop h, fun _ ↦ inferInstance⟩

end IsDecomposable

/-- On any preorder `P`, `isomorphisms P` is decomposable. -/
instance instIsDecomposableIsomorphismsOfPreorder {P : Type*} [Preorder P] :
    IsDecomposable (isomorphisms P) where
  of_comp f g (_ : IsIso (f ≫ g)) :=
    let hzx := (inv (f ≫ g)).le
    ⟨⟨⟨homOfLE (g.le.trans hzx), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
     ⟨⟨homOfLE (hzx.trans f.le), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

end PaperLib.CategoryTheory.MorphismProperty

namespace PaperLib.HomotopicalAlgebra

open _root_.HomotopicalAlgebra _root_.CategoryTheory Category MorphismProperty
open PaperLib.CategoryTheory.MorphismProperty

/-- **Droz–Zakharevich decomposability lemma**: on any preorder `P` equipped with a closed model
category structure (and in particular on any lattice model category), `weakEquivalences P` is
decomposable. -/
instance instIsDecomposableWeakEquivalences {P : Type u} [Preorder P] [ModelCategory P] :
    IsDecomposable (weakEquivalences P) where
  of_comp {x y _} f g hfg := by
    let L := (weakEquivalences P).Q
    have : IsIso (L.map (f ≫ g)) := Localization.inverts L (weakEquivalences P) (f ≫ g) hfg
    have := subsingleton_hom_of_isLocalization L x x
    have := subsingleton_hom_of_isLocalization L y y
    have hf_iso : IsIso (L.map f) :=
      ⟨⟨L.map g ≫ inv (L.map (f ≫ g)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have hf : WeakEquivalence f := (isIso_map_iff_weakEquivalence L f).mp hf_iso
    have : WeakEquivalence (f ≫ g) := (weakEquivalence_iff _).mpr hfg
    have hg : WeakEquivalence g := weakEquivalence_of_precomp f g
    exact ⟨(weakEquivalence_iff f).mp hf, (weakEquivalence_iff g).mp hg⟩

/-- Left-factor projection of Droz–Zakharevich decomposability for `WeakEquivalence`. -/
theorem weakEquivalence_of_comp_left {P : Type u} [Preorder P] [ModelCategory P]
    {x y z : P} (f : x ⟶ y) (g : y ⟶ z) [WeakEquivalence (f ≫ g)] : WeakEquivalence f :=
  (weakEquivalence_iff f).mpr (of_comp_left f g (mem_weakEquivalences (f ≫ g)))

/-- Right-factor projection of Droz–Zakharevich decomposability for `WeakEquivalence`. -/
theorem weakEquivalence_of_comp_right {P : Type u} [Preorder P] [ModelCategory P]
    {x y z : P} (f : x ⟶ y) (g : y ⟶ z) [WeakEquivalence (f ≫ g)] : WeakEquivalence g :=
  (weakEquivalence_iff g).mpr (of_comp_right f g (mem_weakEquivalences (f ≫ g)))

end PaperLib.HomotopicalAlgebra

/-! ### Part 3: Extremal Contained (Co)Transfer Subcategories and Short-Arrow Chains -/

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Category Limits

/-- Every inequality `x ≤ y` in a finite partial order `P` factors into a finite chain of short
arrows `u 0 ⟶ u 1 ⟶ ⋯ ⟶ u n` with `u 0 = x` and `u (Fin.last n) = y`. -/
theorem exists_shortArrow_chain {P : Type*} [PartialOrder P] [Finite P] {x y : P} (hxy : x ≤ y) :
    ∃ (n : ℕ) (u : Fin (n + 1) → P) (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ),
      u 0 = x ∧ u (Fin.last n) = y ∧ ∀ i : Fin n, IsShortArrow (homOfLE (hu i)) := by
  refine @WellFounded.induction P (· > ·) wellFounded_gt
    (fun x ↦ x ≤ y → ∃ (n : ℕ) (u : Fin (n + 1) → P) (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ),
      u 0 = x ∧ u (Fin.last n) = y ∧ ∀ i : Fin n, IsShortArrow (homOfLE (hu i)))
    x (fun x ih hxy ↦ ?_) hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨0, fun _ ↦ x, fun i ↦ Fin.elim0 i, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  · let S : Set P := { z | x < z ∧ z ≤ y }
    have hSne : S.Nonempty := ⟨y, hlt, le_rfl⟩
    let x₁ : P := wellFounded_lt.min S hSne
    obtain ⟨hxx₁, hx₁y⟩ : x < x₁ ∧ x₁ ≤ y := wellFounded_lt.min_mem S hSne
    have hcov : x ⋖ x₁ :=
      ⟨hxx₁, fun c hxc hcx₁ ↦ wellFounded_lt.not_lt_min S ⟨hxc, hcx₁.le.trans hx₁y⟩ hcx₁⟩
    obtain ⟨m, v, hv, hv0, hvm, hshort⟩ := ih x₁ hxx₁ hx₁y
    let u' : Fin (m + 2) → P := Fin.cons x v
    have hu' (i : Fin (m + 1)) : u' i.castSucc ≤ u' i.succ := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change x ≤ v 0; exact hv0.symm ▸ hxx₁.le
      · rw [Fin.castSucc_succ]; change v j.castSucc ≤ v j.succ; exact hv j
    refine ⟨m + 1, u', hu', rfl, ?_, fun i ↦ ?_⟩
    · rw [← Fin.succ_last]; exact hvm
    · rw [isShortArrow_homOfLE_iff]
      refine Fin.cases (by change x ⋖ v 0; exact hv0.symm ▸ hcov) (fun j ↦ ?_) i
      rw [Fin.castSucc_succ]; change v j.castSucc ⋖ v j.succ
      exact (isShortArrow_homOfLE_iff (hv j)).mp (hshort j)

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty
open scoped PaperLib.CategoryTheory.TransferSystem

section ExtremalDefs

variable {C : Type u} [Category.{v} C]

/-- The largest bundled transfer subcategory on `C` contained in `W`. -/
@[expose] def maxTransferSubcategory (W : MorphismProperty C) : TransferSubcategory C :=
  sSup { T : TransferSubcategory C | T.toMorphismProperty ≤ W }

lemma maxTransferSubcategory_def (W : MorphismProperty C) :
    maxTransferSubcategory W = sSup { T : TransferSubcategory C | T.toMorphismProperty ≤ W } := rfl

/-- Monotonicity of `maxTransferSubcategory`. -/
theorem maxTransferSubcategory_mono : Monotone (maxTransferSubcategory (C := C)) :=
  fun _ _ h ↦ sSup_le_sSup fun _ hT ↦ hT.trans h

/-- The largest bundled cotransfer subcategory on `C` contained in `W`. -/
@[expose] def maxCotransferSubcategory (W : MorphismProperty C) : CotransferSubcategory C :=
  sSup { K : CotransferSubcategory C | K.toMorphismProperty ≤ W }

lemma maxCotransferSubcategory_def (W : MorphismProperty C) :
    maxCotransferSubcategory W =
      sSup { K : CotransferSubcategory C | K.toMorphismProperty ≤ W } := rfl

/-- Monotonicity of `maxCotransferSubcategory`. -/
theorem maxCotransferSubcategory_mono : Monotone (maxCotransferSubcategory (C := C)) :=
  fun _ _ h ↦ sSup_le_sSup fun _ hK ↦ hK.trans h

/-- Minimal acyclic-fibration morphism property `(maxCotransferSubcategory W).rlp ⊓ W`. -/
@[expose] def minAcyclicFibrations (W : MorphismProperty C) : MorphismProperty C :=
  (maxCotransferSubcategory W).toMorphismProperty.rlp ⊓ W

/-- Definitional unfolding of `minAcyclicFibrations`. -/
lemma minAcyclicFibrations_def (W : MorphismProperty C) :
    minAcyclicFibrations W = (maxCotransferSubcategory W).toMorphismProperty.rlp ⊓ W := rfl

@[simp, grind =]
lemma mem_minAcyclicFibrations_iff (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    minAcyclicFibrations W f ↔
      (maxCotransferSubcategory W).toMorphismProperty.rlp f ∧ W f :=
  Iff.rfl

/-- `minAcyclicFibrations W` is always contained in `W`. -/
lemma minAcyclicFibrations_le (W : MorphismProperty C) : minAcyclicFibrations W ≤ W :=
  inf_le_right

end ExtremalDefs

section MaxTransferOnLattices

variable {L : Type u} [Lattice L]

private instance instContainsIdentitiesUniversally (W : MorphismProperty L)
    [W.ContainsIdentities] : W.universally.ContainsIdentities where
  id_mem _ _ _ _ _ f' sq := by
    obtain rfl := (PartialOrder.isIso_iff_eq f').mp sq.flip.isIso_snd_of_isIso
    rw [Subsingleton.elim f' (𝟙 _)]; exact W.id_mem _

private instance instIsTransferUniversally (W : MorphismProperty L) [W.IsMultiplicative] :
    IsTransfer W.universally where
  isMultiplicative := ⟨⟩

private lemma universally_eq_maxTransfer (W : MorphismProperty L) [W.IsMultiplicative] :
    (maxTransferSubcategory W).toMorphismProperty = W.universally := by
  let U : TransferSubcategory L := { toMorphismProperty := W.universally }
  have hle : maxTransferSubcategory W ≤ U := sSup_le fun T hT ↦
    (IsStableUnderBaseChange.universally_eq (P := T.toMorphismProperty)).symm.le.trans
      (universally_mono hT)
  exact congrArg TransferSubcategory.toMorphismProperty <| le_antisymm hle
    (le_sSup (s := { T : TransferSubcategory L | T.toMorphismProperty ≤ W }) W.universally_le)

/-- On any lattice `L`, when `W` is multiplicative, `maxTransferSubcategory W ≤ W`. -/
theorem maxTransferSubcategory_toMorphismProperty_le (W : MorphismProperty L) [W.IsMultiplicative] :
    (maxTransferSubcategory W).toMorphismProperty ≤ W := by
  rw [universally_eq_maxTransfer W]; exact W.universally_le

/-- On any lattice `L`, when `W` is multiplicative, `f ∈ maxTransferSubcategory W` iff all
pullbacks of `f` belong to `W`. -/
@[simp, grind =]
theorem mem_maxTransferSubcategory_iff (W : MorphismProperty L) [W.IsMultiplicative]
    {x y : L} (f : x ⟶ y) :
    (maxTransferSubcategory W).toMorphismProperty f ↔ (single f).pullbacks ≤ W := by
  rw [universally_eq_maxTransfer W]
  refine ⟨fun hf _ _ q ⟨_, _, _, _, _, hs, sq⟩ ↦ ?_, fun hf _ _ i₁ i₂ f' sq ↦ ?_⟩
  · obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ f) _).mp hs
    cases hmk; exact hf _ _ _ sq.flip
  · exact hf f' ((single f).pullbacks_mk sq.flip (prop_single f))

/-- Meet characterization of membership in `maxTransferSubcategory W` on a lattice `L`. -/
theorem mem_maxTransferSubcategory_homOfLE_iff (W : MorphismProperty L) [W.IsMultiplicative]
    {x y : L} (hxy : x ≤ y) :
    (maxTransferSubcategory W).toMorphismProperty (homOfLE hxy) ↔
      ∀ z ≤ y, W (homOfLE (inf_le_right : x ⊓ z ≤ z)) := by
  rw [mem_maxTransferSubcategory_iff]
  refine ⟨fun h z hzy ↦ h _ ((pullbacks_homOfLE_iff (single (homOfLE hxy)) inf_le_right).mpr
    ⟨x, y, hxy, prop_single _, hzy, rfl⟩), fun h p q g hg ↦ ?_⟩
  obtain ⟨u, v, huv, hs, hqv, hp⟩ := (pullbacks_homOfLE_iff (single (homOfLE hxy)) g.le).mp hg
  obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ homOfLE hxy) (homOfLE huv)).mp hs
  cases congrArg Arrow.left hmk; cases congrArg Arrow.right hmk
  subst hp; rw [Subsingleton.elim g (homOfLE inf_le_right)]; exact h q hqv

/-- Greatest-element universal property of `maxTransferSubcategory W` on a lattice `L`. -/
@[simp, grind =]
theorem le_maxTransferSubcategory_iff (W : MorphismProperty L) [W.IsMultiplicative]
    (T : TransferSubcategory L) :
    T ≤ maxTransferSubcategory W ↔ T.toMorphismProperty ≤ W :=
  ⟨fun h ↦ (TransferSubcategory.le_def.mp h).trans (maxTransferSubcategory_toMorphismProperty_le W),
    fun h ↦ le_sSup h⟩

private def pushoutContainedCotransfer (W : MorphismProperty L) [W.IsMultiplicative] :
    CotransferSubcategory L where
  toMorphismProperty := fun _ _ f ↦ (single f).pushouts ≤ W
  isMultiplicative' :=
    { id_mem := fun x p q g hg ↦ by
        obtain ⟨u, v, huv, hs, hup, hqq⟩ := (pushouts_homOfLE_iff (single (𝟙 x)) g.le).mp hg
        obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ 𝟙 x) (homOfLE huv)).mp hs
        have huv_eq : u = v := (congrArg Arrow.left hmk).trans (congrArg Arrow.right hmk).symm
        subst huv_eq
        obtain rfl : p = q := (hqq.trans (sup_eq_left.mpr hup)).symm
        rw [Subsingleton.elim g (𝟙 p)]; exact W.id_mem p
      comp_mem := fun {a b c} f₁ f₂ h₁ h₂ p q g hg ↦ by
        obtain ⟨u, v, huv, hs, hup, hq⟩ := (pushouts_homOfLE_iff (single (f₁ ≫ f₂)) g.le).mp hg
        obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ f₁ ≫ f₂) (homOfLE huv)).mp hs
        cases congrArg Arrow.left hmk; cases congrArg Arrow.right hmk; subst hq
        have hg₁ : W (homOfLE (le_sup_left : p ≤ p ⊔ b)) :=
          h₁ _ ((pushouts_homOfLE_iff (single f₁) le_sup_left).mpr
            ⟨a, b, f₁.le, prop_single f₁, hup, rfl⟩)
        have hc_eq : (p ⊔ b) ⊔ c = p ⊔ c := by rw [sup_assoc, sup_eq_right.mpr f₂.le]
        have hg₂ : W (homOfLE (hc_eq ▸ (le_sup_left : p ⊔ b ≤ (p ⊔ b) ⊔ c))) :=
          h₂ _ ((pushouts_homOfLE_iff (single f₂) _).mpr
            ⟨b, c, f₂.le, prop_single f₂, le_sup_right, hc_eq.symm⟩)
        rw [Subsingleton.elim g (homOfLE (le_sup_left : p ≤ p ⊔ b) ≫
          homOfLE (hc_eq ▸ (le_sup_left : p ⊔ b ≤ (p ⊔ b) ⊔ c)))]
        exact W.comp_mem _ _ hg₁ hg₂ }
  isStableUnderCobaseChange' :=
    { of_isPushout := fun {A A' B B' f g f' g'} sq hf _ _ q ⟨_, _, _, _, _, hs, sq'⟩ ↦ by
        obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ f') _).mp hs
        cases hmk; exact hf _ ((single f).pushouts_mk (sq.paste_horiz sq') (prop_single f)) }

private lemma eq_pushoutContainedCotransfer (W : MorphismProperty L) [W.IsMultiplicative] :
    maxCotransferSubcategory W = pushoutContainedCotransfer W := by
  refine le_antisymm (sSup_le fun K hK _ _ f hf _ _ q hq ↦ ?_)
    (le_sSup fun _ _ f hf ↦ hf f (le_pushouts _ f (prop_single f)))
  exact hK q (((pushouts_monotone (single_le_iff K.toMorphismProperty f |>.mpr hf)).trans
    K.toMorphismProperty.pushouts_le) q hq)

/-- On any lattice `L`, when `W` is multiplicative, `maxCotransferSubcategory W ≤ W`. -/
theorem maxCotransferSubcategory_toMorphismProperty_le (W : MorphismProperty L)
    [W.IsMultiplicative] : (maxCotransferSubcategory W).toMorphismProperty ≤ W := by
  rw [eq_pushoutContainedCotransfer W]
  exact fun _ _ f hf ↦ hf f (le_pushouts _ f (prop_single f))

/-- On any lattice `L`, when `W` is multiplicative, `f ∈ maxCotransferSubcategory W` iff all
pushouts of `f` belong to `W`. -/
@[simp, grind =]
theorem mem_maxCotransferSubcategory_iff (W : MorphismProperty L) [W.IsMultiplicative]
    {x y : L} (f : x ⟶ y) :
    (maxCotransferSubcategory W).toMorphismProperty f ↔ (single f).pushouts ≤ W := by
  rw [eq_pushoutContainedCotransfer W]; rfl

/-- Join characterization of membership in `maxCotransferSubcategory W` on a lattice `L`. -/
theorem mem_maxCotransferSubcategory_homOfLE_iff (W : MorphismProperty L) [W.IsMultiplicative]
    {x y : L} (hxy : x ≤ y) :
    (maxCotransferSubcategory W).toMorphismProperty (homOfLE hxy) ↔
      ∀ z, x ≤ z → W (homOfLE (le_sup_left : z ≤ z ⊔ y)) := by
  rw [mem_maxCotransferSubcategory_iff]
  refine ⟨fun h z hxz ↦ h _ ((pushouts_homOfLE_iff (single (homOfLE hxy)) le_sup_left).mpr
    ⟨x, y, hxy, prop_single _, hxz, rfl⟩), fun h p q g hg ↦ ?_⟩
  obtain ⟨u, v, huv, hs, hup, hq⟩ := (pushouts_homOfLE_iff (single (homOfLE hxy)) g.le).mp hg
  obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ homOfLE hxy) (homOfLE huv)).mp hs
  cases congrArg Arrow.left hmk; cases congrArg Arrow.right hmk
  subst hq; rw [Subsingleton.elim g (homOfLE le_sup_left)]; exact h p hup

/-- Greatest-element universal property of `maxCotransferSubcategory W` on a lattice `L`. -/
@[simp, grind =]
theorem le_maxCotransferSubcategory_iff (W : MorphismProperty L) [W.IsMultiplicative]
    (K : CotransferSubcategory L) :
    K ≤ maxCotransferSubcategory W ↔ K.toMorphismProperty ≤ W :=
  ⟨fun h ↦ (CotransferSubcategory.le_def.mp h).trans
    (maxCotransferSubcategory_toMorphismProperty_le W), fun h ↦ le_sSup h⟩

/-- A morphism property `W` on a lattice `L` admits short-arrow pushout/pullback factorizations
(`HasShortArrowFactorization W`) if every morphism in `W` factors into short arrows whose initial
segment has pushouts in `W` and whose terminal segment has pullbacks in `W`. -/
@[expose] def HasShortArrowFactorization (W : MorphismProperty L) : Prop :=
  ∀ ⦃x y : L⦄ (f : x ⟶ y), W f →
    ∃ (n : ℕ) (u : Fin (n + 1) → L) (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ)
      (k : Fin (n + 1)),
      u 0 = x ∧ u (Fin.last n) = y ∧ (∀ i : Fin n, IsShortArrow (homOfLE (hu i))) ∧
      (∀ i : Fin n, i.castSucc < k → (single (homOfLE (hu i))).pushouts ≤ W) ∧
      (∀ i : Fin n, k ≤ i.castSucc → (single (homOfLE (hu i))).pullbacks ≤ W)

lemma hasShortArrowFactorization_def (W : MorphismProperty L) :
    HasShortArrowFactorization W =
      (∀ ⦃x y : L⦄ (f : x ⟶ y), W f →
        ∃ (n : ℕ) (u : Fin (n + 1) → L) (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ)
          (k : Fin (n + 1)),
          u 0 = x ∧ u (Fin.last n) = y ∧ (∀ i : Fin n, IsShortArrow (homOfLE (hu i))) ∧
          (∀ i : Fin n, i.castSucc < k → (single (homOfLE (hu i))).pushouts ≤ W) ∧
          (∀ i : Fin n, k ≤ i.castSucc → (single (homOfLE (hu i))).pullbacks ≤ W)) := rfl

@[grind =]
lemma hasShortArrowFactorization_iff (W : MorphismProperty L) :
    HasShortArrowFactorization W ↔
      ∀ ⦃x y : L⦄ (f : x ⟶ y), W f →
        ∃ (n : ℕ) (u : Fin (n + 1) → L) (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ)
          (k : Fin (n + 1)),
          u 0 = x ∧ u (Fin.last n) = y ∧ (∀ i : Fin n, IsShortArrow (homOfLE (hu i))) ∧
          (∀ i : Fin n, i.castSucc < k → (single (homOfLE (hu i))).pushouts ≤ W) ∧
          (∀ i : Fin n, k ≤ i.castSucc → (single (homOfLE (hu i))).pullbacks ≤ W) := Iff.rfl

end MaxTransferOnLattices

end MorphismProperty

end PaperLib.CategoryTheory

/-! ### Part 4: Weak Equivalence Characterizations and the Acyclic-Fibration Interval Theorem -/

namespace PaperLib.HomotopicalAlgebra

open _root_.HomotopicalAlgebra _root_.CategoryTheory Category Limits MorphismProperty
open PaperLib.CategoryTheory PaperLib.CategoryTheory.MorphismProperty
open scoped PaperLib.CategoryTheory.TransferSystem

section GeneralModelTransfer

variable {C : Type u} [Category.{v} C]

/-- A morphism property `W` on `C` is a weak equivalence property (`IsWeakEquivalenceProperty W`)
if `W` is the class of weak equivalences of some closed model category structure on `C`. -/
@[expose] def IsWeakEquivalenceProperty (W : MorphismProperty C) : Prop :=
  ∃ M : ModelCategory C, @weakEquivalences C _ M.categoryWithWeakEquivalences = W

/-- Definitional unfolding of `IsWeakEquivalenceProperty`. -/
lemma isWeakEquivalenceProperty_def (W : MorphismProperty C) :
    IsWeakEquivalenceProperty W =
      (∃ M : ModelCategory C, @weakEquivalences C _ M.categoryWithWeakEquivalences = W) := rfl

/-- Equivalence unfolding `IsWeakEquivalenceProperty`. -/
@[grind =]
lemma isWeakEquivalenceProperty_iff (W : MorphismProperty C) :
    IsWeakEquivalenceProperty W ↔
      ∃ M : ModelCategory C, @weakEquivalences C _ M.categoryWithWeakEquivalences = W := Iff.rfl

variable (C) in
/-- In any model category `C`, `weakEquivalences C` is a weak equivalence property. -/
theorem isWeakEquivalenceProperty_weakEquivalences [M : ModelCategory C] :
    IsWeakEquivalenceProperty (weakEquivalences C) := ⟨M, rfl⟩

variable (C) in
/-- On any finitely bicomplete category `C`, `isomorphisms C` is a weak equivalence property. -/
theorem isWeakEquivalenceProperty_isomorphisms [HasFiniteLimits C] [HasFiniteColimits C] :
    IsWeakEquivalenceProperty (isomorphisms C) := ⟨ModelCategory.discrete C, rfl⟩

variable (C) in
/-- On any finitely bicomplete category `C`, `⊤` is a weak equivalence property. -/
theorem isWeakEquivalenceProperty_top [HasFiniteLimits C] [HasFiniteColimits C] :
    IsWeakEquivalenceProperty (⊤ : MorphismProperty C) := ⟨ModelCategory.leftIndiscrete C, rfl⟩

/-- In any model category `C`, `trivialFibrations C` is a transfer subcategory. -/
instance instIsTransferTrivialFibrations [ModelCategory C] :
    IsTransfer (trivialFibrations C) := by rw [← cofibrations_rlp C]; infer_instance

/-- In any model category `C`, `trivialCofibrations C` is a cotransfer subcategory. -/
instance instIsCotransferTrivialCofibrations [ModelCategory C] :
    IsCotransfer (trivialCofibrations C) := by rw [← fibrations_llp C]; infer_instance

/-- Bundled transfer subcategory of trivial fibrations associated to `M : ModelCategory C`. -/
@[expose]
def ModelCategory.trivialFibrationTransfer (M : ModelCategory C) : TransferSubcategory C where
  toMorphismProperty :=
    @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences
  isMultiplicative' := @IsTransfer.isMultiplicative _ _ _ (@instIsTransferTrivialFibrations C _ M)
  isStableUnderBaseChange' :=
    @IsTransfer.isStableUnderBaseChange _ _ _ (@instIsTransferTrivialFibrations C _ M)

lemma ModelCategory.trivialFibrationTransfer_def (M : ModelCategory C) :
    (ModelCategory.trivialFibrationTransfer M).toMorphismProperty =
      @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences := rfl

@[simp, grind =]
lemma ModelCategory.trivialFibrationTransfer_toMorphismProperty (M : ModelCategory C) :
    (ModelCategory.trivialFibrationTransfer M).toMorphismProperty =
      @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences := rfl

namespace LatticeModelCategory

/-- Classical decidable equality on `ModelCategory C`. -/
noncomputable scoped instance instDecidableEqModelCategory :
    DecidableEq (ModelCategory C) :=
  Classical.decEq _

end LatticeModelCategory

end GeneralModelTransfer

section LatticeMinTransfer

variable {L : Type u} [Lattice L]

private lemma minAcyclicFibrations_le_maxTransferSubcategory_of_comp_le {W : MorphismProperty L}
    (hcomp : W ≤ (maxCotransferSubcategory W).toMorphismProperty.comp
      (maxTransferSubcategory W).toMorphismProperty) :
    minAcyclicFibrations W ≤ (maxTransferSubcategory W).toMorphismProperty := by
  intro x _ f ⟨hrlp, hfW⟩
  obtain ⟨⟨u, i, p, _, hi, hp⟩⟩ := hcomp f hfW
  obtain rfl : u = x :=
    le_antisymm ((hasLiftingProperty_iff_le i f).mp (hrlp i hi) le_rfl p.le) i.le
  rwa [Subsingleton.elim f p]

private lemma isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) :
    W.IsMultiplicative ∧ IsDecomposable W ∧
      W = (maxCotransferSubcategory W).toMorphismProperty.comp
        (maxTransferSubcategory W).toMorphismProperty := by
  obtain ⟨M, rfl⟩ := hW
  let _ : ModelCategory L := M
  have hmult : (weakEquivalences L).IsMultiplicative :=
    { id_mem := fun x ↦ mem_weakEquivalences (𝟙 x)
      comp_mem := fun f g hf hg ↦ (weakEquivalences L).comp_mem f g hf hg }
  refine ⟨hmult, inferInstance, le_antisymm ?_ ?_⟩
  · intro _ _ f hf
    rw [weakEquivalences_eq_trivialCofibrations_comp_trivialFibrations] at hf
    obtain ⟨d⟩ := hf
    have htc : trivialCofibrations L ≤
        (maxCotransferSubcategory (weakEquivalences L)).toMorphismProperty :=
      (le_maxCotransferSubcategory_iff (weakEquivalences L)
        { toMorphismProperty := trivialCofibrations L }).mpr inf_le_right
    have htf : trivialFibrations L ≤
        (maxTransferSubcategory (weakEquivalences L)).toMorphismProperty :=
      (le_maxTransferSubcategory_iff (weakEquivalences L)
        { toMorphismProperty := trivialFibrations L }).mpr inf_le_right
    exact ⟨⟨d.Z, d.i, d.p, d.fac, htc d.i d.hi, htf d.p d.hp⟩⟩
  · rintro _ _ _ ⟨d⟩
    exact d.fac ▸ (weakEquivalences L).comp_mem d.i d.p
      (maxCotransferSubcategory_toMorphismProperty_le (weakEquivalences L) d.i d.hi)
      (maxTransferSubcategory_toMorphismProperty_le (weakEquivalences L) d.p d.hp)

/-- On any lattice `L`, when `W` is a weak equivalence property, `minAcyclicFibrations W` is a
transfer subcategory. -/
theorem isTransfer_minAcyclicFibrations {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) : IsTransfer (minAcyclicFibrations W) := by
  obtain ⟨hmult, _, hcomp⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
  have heq : minAcyclicFibrations W =
      (maxCotransferSubcategory W).toMorphismProperty.rlp ⊓
        (maxTransferSubcategory W).toMorphismProperty :=
    le_antisymm (le_inf inf_le_left
      (minAcyclicFibrations_le_maxTransferSubcategory_of_comp_le hcomp.le))
      (inf_le_inf_left _ (maxTransferSubcategory_toMorphismProperty_le W))
  rw [heq]; infer_instance

/-- Bundled minimal acyclic-fibration transfer subcategory associated to
`hW : IsWeakEquivalenceProperty W` on a lattice `L`. -/
@[expose] def minTransferSubcategory {W : MorphismProperty L} (hW : IsWeakEquivalenceProperty W) :
    TransferSubcategory L where
  toMorphismProperty := minAcyclicFibrations W
  isMultiplicative' := (isTransfer_minAcyclicFibrations hW).isMultiplicative
  isStableUnderBaseChange' := (isTransfer_minAcyclicFibrations hW).isStableUnderBaseChange

lemma minTransferSubcategory_def {W : MorphismProperty L} (hW : IsWeakEquivalenceProperty W) :
    (minTransferSubcategory hW).toMorphismProperty = minAcyclicFibrations W := rfl

@[simp, grind =]
lemma minTransferSubcategory_toMorphismProperty {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) :
    (minTransferSubcategory hW).toMorphismProperty = minAcyclicFibrations W := rfl

/-- For any weak equivalence property `hW : IsWeakEquivalenceProperty W` on a lattice `L`,
`minTransferSubcategory hW ≤ maxTransferSubcategory W`. -/
theorem minTransferSubcategory_le_maxTransferSubcategory {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) :
    minTransferSubcategory hW ≤ maxTransferSubcategory W := by
  obtain ⟨_, _, hcomp⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
  exact minAcyclicFibrations_le_maxTransferSubcategory_of_comp_le hcomp.le

/-- For any model category structure `M` on a lattice `L`,
`ModelCategory.trivialFibrationTransfer M` lies in the interval
`Set.Icc (minTransferSubcategory ⟨M, rfl⟩) (maxTransferSubcategory weakEquivalences)`. -/
theorem ModelCategory.trivialFibrationTransfer_mem_Icc (M : ModelCategory L) :
    let W := @weakEquivalences L _ M.categoryWithWeakEquivalences
    ModelCategory.trivialFibrationTransfer M ∈
      Set.Icc (minTransferSubcategory (⟨M, rfl⟩ : IsWeakEquivalenceProperty W))
        (maxTransferSubcategory W) := by
  let _ : ModelCategory L := M
  have : (weakEquivalences L).IsMultiplicative :=
    { id_mem := fun x ↦ mem_weakEquivalences (𝟙 x)
      comp_mem := fun f g hf hg ↦ (weakEquivalences L).comp_mem f g hf hg }
  refine ⟨?_, (le_maxTransferSubcategory_iff (weakEquivalences L)
    (ModelCategory.trivialFibrationTransfer M)).mpr inf_le_right⟩
  have htc : trivialCofibrations L ≤
      (maxCotransferSubcategory (weakEquivalences L)).toMorphismProperty :=
    (le_maxCotransferSubcategory_iff (weakEquivalences L)
      { toMorphismProperty := trivialCofibrations L }).mpr inf_le_right
  have hrlp : (maxCotransferSubcategory (weakEquivalences L)).toMorphismProperty.rlp ≤
      fibrations L := by rw [← trivialCofibrations_rlp L]; exact antitone_rlp htc
  exact inf_le_inf_right (weakEquivalences L) hrlp

end LatticeMinTransfer

section FiniteBoundedLatticeClassification

private lemma chain_monotone {P : Type*} [Preorder P] {n : ℕ} {u : Fin (n + 1) → P}
    (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ) : Monotone u :=
  Fin.monotone_iff_le_succ.mpr hu

private lemma chain_segment_mem {L : Type u} [Preorder L] {M : MorphismProperty L}
    [M.IsMultiplicative] {n : ℕ} {u : Fin (n + 1) → L}
    (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ) {a : Fin (n + 1)} :
    ∀ (b : Fin (n + 1)) (hab : a ≤ b),
      (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → M (homOfLE (hu i))) →
      M (homOfLE (chain_monotone hu hab)) := by
  refine Fin.induction (fun hab _ ↦ ?_) (fun j ih hab hseg ↦ ?_)
  · obtain rfl : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hab))
    rw [Subsingleton.elim (homOfLE (chain_monotone hu hab)) (𝟙 (u 0))]; exact M.id_mem (u 0)
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Subsingleton.elim (homOfLE (chain_monotone hu hab)) (𝟙 _)]; exact M.id_mem _
    · have haj : a ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have h₁ : M (homOfLE (chain_monotone hu haj)) :=
        ih haj fun i hia hij ↦ hseg i hia (hij.trans j.castSucc_le_succ)
      rw [Subsingleton.elim (homOfLE (chain_monotone hu hab))
        (homOfLE (chain_monotone hu haj) ≫ homOfLE (hu j))]
      exact M.comp_mem _ _ h₁ (hseg j haj le_rfl)

section FiniteLatticeLlpRlpAux

variable {L : Type u} [Lattice L] [Finite L]

private lemma isCotransfer_llp_inf_of_minAcyclicFibrations_le {W : MorphismProperty L}
    [W.IsMultiplicative] [IsDecomposable W] {T : TransferSubcategory L}
    (hmin : minAcyclicFibrations W ≤ T.toMorphismProperty) :
    IsCotransfer (T.toMorphismProperty.llp ⊓ W) := by
  have heq : T.toMorphismProperty.llp ⊓ W =
      T.toMorphismProperty.llp ⊓ (maxCotransferSubcategory W).toMorphismProperty := by
    refine le_antisymm (fun _ b f ⟨hf_llp, hfW⟩ ↦ ⟨hf_llp, ?_⟩)
      (inf_le_inf_left _ (maxCotransferSubcategory_toMorphismProperty_le W))
    let d := factorizationData (maxCotransferSubcategory W).toMorphismProperty
      (maxCotransferSubcategory W).toMorphismProperty.rlp f
    have hpT : T.toMorphismProperty d.p := hmin d.p ⟨d.hp, of_comp_right d.i d.p (d.fac.symm ▸ hfW)⟩
    have hZb : d.Z = b :=
      le_antisymm d.p.le ((hasLiftingProperty_iff_le f d.p).mp (hf_llp d.p hpT) d.i.le le_rfl)
    rw [Subsingleton.elim f (d.i ≫ eqToHom hZb)]
    exact (maxCotransferSubcategory W).toMorphismProperty.comp_mem _ _ d.hi
      (IsCotransfer.isomorphisms_le _ _ inferInstance)
  rw [heq]; infer_instance

private lemma rlp_llp_inf_inf_eq_of_le {W : MorphismProperty L}
    [IsDecomposable W] {T : TransferSubcategory L}
    (hTW : T.toMorphismProperty ≤ W) :
    (T.toMorphismProperty.llp ⊓ W).rlp ⊓ W = T.toMorphismProperty := by
  have hrlp : T.toMorphismProperty ≤ (T.toMorphismProperty.llp ⊓ W).rlp :=
    (rlp_llp_of_isTransfer T.toMorphismProperty).symm.le.trans (antitone_rlp inf_le_left)
  refine le_antisymm (fun x _ g ⟨hg_rlp, hgW⟩ ↦ ?_) (le_inf hrlp hTW)
  let d := factorizationData T.toMorphismProperty.llp T.toMorphismProperty g
  have hiW : W d.i := of_comp_left d.i d.p (d.fac.symm ▸ hgW)
  have hZx : x = d.Z := le_antisymm d.i.le
    ((hasLiftingProperty_iff_le d.i g).mp (hg_rlp d.i ⟨d.hi, hiW⟩) le_rfl d.p.le)
  rw [Subsingleton.elim g (eqToHom hZx ≫ d.p)]
  exact T.toMorphismProperty.comp_mem _ _ (IsTransfer.isomorphisms_le _ _ inferInstance) d.hp

end FiniteLatticeLlpRlpAux

variable {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]

/-- **Mazur–Osorno–Roitzheim–Santhanam–Van Niel–Zapata Castro characterization of weak equivalence
properties (composition form)** on a finite bounded lattice `L`. -/
theorem isWeakEquivalenceProperty_iff_comp_eq (W : MorphismProperty L) :
    IsWeakEquivalenceProperty W ↔
      W.IsMultiplicative ∧ IsDecomposable W ∧
        W = (maxCotransferSubcategory W).toMorphismProperty.comp
          (maxTransferSubcategory W).toMorphismProperty := by
  refine ⟨isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty,
    fun ⟨hmult, hdec, hcomp⟩ ↦ ?_⟩
  let T := maxTransferSubcategory W
  let cwf : CategoryWithFibrations L := ⟨(T.toMorphismProperty.llp ⊓ W).rlp⟩
  let cwc : CategoryWithCofibrations L := ⟨T.toMorphismProperty.llp⟩
  let cww : CategoryWithWeakEquivalences L := ⟨W⟩
  refine ⟨@ModelCategory.mk' L _ cwf cwc cww inferInstance inferInstance
    (inferInstanceAs W.HasTwoOutOfThreeProperty) ?_ ?_, rfl⟩
  · change IsWeakFactorizationSystem T.toMorphismProperty.llp
      ((T.toMorphismProperty.llp ⊓ W).rlp ⊓ W)
    rw [rlp_llp_inf_inf_eq_of_le (maxTransferSubcategory_toMorphismProperty_le W)]; infer_instance
  · have : IsCotransfer (T.toMorphismProperty.llp ⊓ W) :=
      isCotransfer_llp_inf_of_minAcyclicFibrations_le
        (minAcyclicFibrations_le_maxTransferSubcategory_of_comp_le hcomp.le)
    change IsWeakFactorizationSystem (T.toMorphismProperty.llp ⊓ W)
      (T.toMorphismProperty.llp ⊓ W).rlp
    infer_instance

/-- **Mazur–Osorno–Roitzheim–Santhanam–Van Niel–Zapata Castro characterization of weak equivalence
properties (short-arrow factorization form)** on a finite bounded lattice `L`. -/
theorem isWeakEquivalenceProperty_iff_shortArrow_factorization (W : MorphismProperty L) :
    IsWeakEquivalenceProperty W ↔
      W.IsMultiplicative ∧ IsDecomposable W ∧ HasShortArrowFactorization W := by
  rw [isWeakEquivalenceProperty_iff_comp_eq]
  refine ⟨fun ⟨hmult, hdec, hcomp⟩ ↦ ⟨hmult, hdec, fun x y f hfW ↦ ?_⟩,
    fun ⟨hmult, hdec, hshort⟩ ↦ ⟨hmult, hdec, ?_⟩⟩
  · obtain ⟨⟨z, i, p, _, hiK, hpT⟩⟩ :
      ((maxCotransferSubcategory W).toMorphismProperty.comp
        (maxTransferSubcategory W).toMorphismProperty) f := hcomp ▸ hfW
    obtain ⟨n₁, u₁, hu₁, hu₁0, hu₁last, hshort₁⟩ := exists_shortArrow_chain i.le
    obtain ⟨n₂, u₂, hu₂, hu₂0, hu₂last, hshort₂⟩ := exists_shortArrow_chain p.le
    let u : Fin (n₁ + n₂ + 1) → L := fun j ↦
      if hj : j.1 ≤ n₁ then u₁ ⟨j.1, by omega⟩ else u₂ ⟨j.1 - n₁, by omega⟩
    have hu_left (j : Fin (n₁ + n₂ + 1)) (hj : j.1 ≤ n₁) : u j = u₁ ⟨j.1, by omega⟩ := by
      simp only [u, hj, ↓reduceDIte]
    have hu_right (j : Fin (n₁ + n₂ + 1)) (hj : n₁ ≤ j.1) : u j = u₂ ⟨j.1 - n₁, by omega⟩ := by
      by_cases hle : j.1 ≤ n₁
      · rw [hu_left j hle, show (⟨j.1, _⟩ : Fin (n₁ + 1)) = Fin.last n₁ from
            Fin.ext (Nat.le_antisymm hle hj),
          show (⟨j.1 - n₁, _⟩ : Fin (n₂ + 1)) = 0 from Fin.ext (Nat.sub_eq_zero_of_le hle),
          hu₁last, hu₂0]
      · simp only [u, hle, ↓reduceDIte]
    have hstep₁ (idx : Fin (n₁ + n₂)) (hlt : idx.1 < n₁) :
        u idx.castSucc = u₁ (⟨idx.1, hlt⟩ : Fin n₁).castSucc ∧
          u idx.succ = u₁ (⟨idx.1, hlt⟩ : Fin n₁).succ :=
      ⟨hu_left idx.castSucc (Nat.le_of_lt hlt), hu_left idx.succ hlt⟩
    have hstep₂ (idx : Fin (n₁ + n₂)) (hge : n₁ ≤ idx.1) :
        let j₂ : Fin n₂ := ⟨idx.1 - n₁, by omega⟩
        u idx.castSucc = u₂ j₂.castSucc ∧ u idx.succ = u₂ j₂.succ := by
      refine ⟨hu_right idx.castSucc hge, (hu_right idx.succ (Nat.le_succ_of_le hge)).trans ?_⟩
      exact congrArg u₂ (Fin.ext (by change idx.1 + 1 - n₁ = idx.1 - n₁ + 1; omega))
    have hu (idx : Fin (n₁ + n₂)) : u idx.castSucc ≤ u idx.succ := by
      by_cases hlt : idx.1 < n₁
      · rw [(hstep₁ idx hlt).1, (hstep₁ idx hlt).2]; exact hu₁ ⟨idx.1, hlt⟩
      · have hge := Nat.not_lt.mp hlt
        rw [(hstep₂ idx hge).1, (hstep₂ idx hge).2]; exact hu₂ ⟨idx.1 - n₁, by omega⟩
    refine ⟨n₁ + n₂, u, hu, ⟨n₁, by omega⟩, (hu_left 0 (Nat.zero_le n₁)).trans hu₁0, ?_,
      fun idx ↦ ?_, fun idx hlt ↦ ?_, fun idx hge ↦ ?_⟩
    · rw [hu_right (Fin.last (n₁ + n₂)) (Nat.le_add_right n₁ n₂),
        show (⟨(Fin.last (n₁ + n₂)).1 - n₁, _⟩ : Fin (n₂ + 1)) = Fin.last n₂ from
          Fin.ext (Nat.add_sub_cancel_left n₁ n₂), hu₂last]
    · rw [isShortArrow_homOfLE_iff]
      by_cases hlt : idx.1 < n₁
      · rw [(hstep₁ idx hlt).1, (hstep₁ idx hlt).2]
        exact (isShortArrow_homOfLE_iff _).mp (hshort₁ ⟨idx.1, hlt⟩)
      · have hge := Nat.not_lt.mp hlt
        rw [(hstep₂ idx hge).1, (hstep₂ idx hge).2]
        exact (isShortArrow_homOfLE_iff _).mp (hshort₂ ⟨idx.1 - n₁, by omega⟩)
    · have hlt' : idx.1 < n₁ := hlt
      rw [← mem_maxCotransferSubcategory_iff, mem_maxCotransferSubcategory_homOfLE_iff]
      intro w hwu
      have hxu : x ≤ u idx.castSucc := by
        rw [(hstep₁ idx hlt').1, ← hu₁0]; exact chain_monotone hu₁ (Fin.zero_le _)
      have huz : u idx.succ ≤ z := by
        rw [(hstep₁ idx hlt').2, ← hu₁last]; exact chain_monotone hu₁ (Fin.le_last _)
      have hpo : W (homOfLE (le_sup_left : w ≤ w ⊔ z)) :=
        (mem_maxCotransferSubcategory_homOfLE_iff W i.le).mp
          (Subsingleton.elim i (homOfLE i.le) ▸ hiK) w (hxu.trans hwu)
      rw [Subsingleton.elim (homOfLE (le_sup_left : w ≤ w ⊔ z))
        (homOfLE (le_sup_left : w ≤ w ⊔ u idx.succ) ≫ homOfLE (sup_le_sup_left huz w))] at hpo
      exact of_comp_left _ _ hpo
    · have hge' : n₁ ≤ idx.1 := hge
      rw [← mem_maxTransferSubcategory_iff, mem_maxTransferSubcategory_homOfLE_iff]
      intro w hwu
      have hzu : z ≤ u idx.castSucc := by
        rw [(hstep₂ idx hge').1, ← hu₂0]; exact chain_monotone hu₂ (Fin.zero_le _)
      have huy : u idx.succ ≤ y := by
        rw [(hstep₂ idx hge').2, ← hu₂last]; exact chain_monotone hu₂ (Fin.le_last _)
      have hpb : W (homOfLE (inf_le_right : z ⊓ w ≤ w)) :=
        (mem_maxTransferSubcategory_homOfLE_iff W p.le).mp
          (Subsingleton.elim p (homOfLE p.le) ▸ hpT) w (hwu.trans huy)
      rw [Subsingleton.elim (homOfLE (inf_le_right : z ⊓ w ≤ w))
        (homOfLE (inf_le_inf_right w hzu) ≫ homOfLE (inf_le_right : u idx.castSucc ⊓ w ≤ w))] at hpb
      exact of_comp_right _ _ hpb
  · refine le_antisymm (fun x y f hfW ↦ ?_) (fun _ _ _ ⟨d⟩ ↦ d.fac ▸ W.comp_mem d.i d.p
      (maxCotransferSubcategory_toMorphismProperty_le W d.i d.hi)
      (maxTransferSubcategory_toMorphismProperty_le W d.p d.hp))
    obtain ⟨n, u, hu, k, hu0, hulast, _, hpo, hpb⟩ := hshort f hfW
    have hk_left : (maxCotransferSubcategory W).toMorphismProperty
        (homOfLE (chain_monotone hu (Fin.zero_le k))) :=
      chain_segment_mem hu k (Fin.zero_le k) fun i _ hik ↦
        (mem_maxCotransferSubcategory_iff W _).mpr
          (hpo i (Fin.lt_def.mpr (Nat.lt_of_succ_le (Fin.le_def.mp hik))))
    have hk_right : (maxTransferSubcategory W).toMorphismProperty
        (homOfLE (chain_monotone hu (Fin.le_last k))) :=
      chain_segment_mem hu (Fin.last n) (Fin.le_last k) fun i hki _ ↦
        (mem_maxTransferSubcategory_iff W _).mpr (hpb i hki)
    subst hu0 hulast
    exact ⟨⟨u k, homOfLE (chain_monotone hu (Fin.zero_le k)),
      homOfLE (chain_monotone hu (Fin.le_last k)), Subsingleton.elim _ _, hk_left, hk_right⟩⟩

/-- **Three-way equivalence for weak equivalence properties on a finite bounded lattice**. -/
theorem isWeakEquivalenceProperty_tfae (W : MorphismProperty L) :
    List.TFAE
      [ IsWeakEquivalenceProperty W,
        W.IsMultiplicative ∧ IsDecomposable W ∧
          W = (maxCotransferSubcategory W).toMorphismProperty.comp
            (maxTransferSubcategory W).toMorphismProperty,
        W.IsMultiplicative ∧ IsDecomposable W ∧ HasShortArrowFactorization W ] := by
  tfae_have 1 ↔ 2 := isWeakEquivalenceProperty_iff_comp_eq W
  tfae_have 1 ↔ 3 := isWeakEquivalenceProperty_iff_shortArrow_factorization W
  tfae_finish

/-- Explicit constructor building a closed `ModelCategory L` structure on a finite bounded lattice
`L` from `hW : IsWeakEquivalenceProperty W` and `T` in the interval
`[minTransferSubcategory hW, maxTransferSubcategory W]`, with cofibrations `T.llp`, weak
equivalences `W`, fibrations `(T.llp ⊓ W).rlp`, and trivial fibrations `T`. -/
@[instance_reducible, expose]
def ModelCategory.ofWeakEquivalenceAndTransfer {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L)
    (hT : minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W) :
    ModelCategory L :=
  let cwf : CategoryWithFibrations L := ⟨(T.toMorphismProperty.llp ⊓ W).rlp⟩
  let cwc : CategoryWithCofibrations L := ⟨T.toMorphismProperty.llp⟩
  let cww : CategoryWithWeakEquivalences L := ⟨W⟩
  @ModelCategory.mk' L _ cwf cwc cww inferInstance inferInstance
    (by obtain ⟨_, _, _⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
        exact inferInstanceAs W.HasTwoOutOfThreeProperty)
    (by obtain ⟨_, _, _⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
        change IsWeakFactorizationSystem T.toMorphismProperty.llp
          ((T.toMorphismProperty.llp ⊓ W).rlp ⊓ W)
        rw [rlp_llp_inf_inf_eq_of_le ((le_maxTransferSubcategory_iff W T).mp hT.2)]
        infer_instance)
    (by obtain ⟨_, _, _⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
        have : IsCotransfer (T.toMorphismProperty.llp ⊓ W) :=
          isCotransfer_llp_inf_of_minAcyclicFibrations_le hT.1
        change IsWeakFactorizationSystem (T.toMorphismProperty.llp ⊓ W)
          (T.toMorphismProperty.llp ⊓ W).rlp
        infer_instance)

lemma ModelCategory.ofWeakEquivalenceAndTransfer_cofibrations {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L)
    (hT : minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W) :
    @cofibrations L _
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithCofibrations =
      T.toMorphismProperty.llp := rfl

lemma ModelCategory.ofWeakEquivalenceAndTransfer_fibrations {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L)
    (hT : minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W) :
    @fibrations L _
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithFibrations =
      (T.toMorphismProperty.llp ⊓ W).rlp := rfl

lemma ModelCategory.ofWeakEquivalenceAndTransfer_weakEquivalences {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L)
    (hT : minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W) :
    @weakEquivalences L _
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithWeakEquivalences = W := rfl

lemma ModelCategory.ofWeakEquivalenceAndTransfer_trivialCofibrations {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L)
    (hT : minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W) :
    @trivialCofibrations L _
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithCofibrations
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithWeakEquivalences =
      T.toMorphismProperty.llp ⊓ W := rfl

lemma ModelCategory.ofWeakEquivalenceAndTransfer_trivialFibrations {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L)
    (hT : minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W) :
    @trivialFibrations L _
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithFibrations
      (ModelCategory.ofWeakEquivalenceAndTransfer hW T hT).categoryWithWeakEquivalences =
      T.toMorphismProperty := by
  obtain ⟨_, _, _⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
  exact rlp_llp_inf_inf_eq_of_le ((le_maxTransferSubcategory_iff W T).mp hT.2)

/-- **Acyclic-fibration interval theorem**: for `hW : IsWeakEquivalenceProperty W` on a finite
bounded lattice `L` and `T : TransferSubcategory L`, a closed model structure on `L` with weak
equivalences `W` and trivial fibrations `T` exists iff
`minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W`. -/
theorem exists_modelCategory_with_trivialFibrations_iff {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L) :
    (∃ M : ModelCategory L,
      @weakEquivalences L _ M.categoryWithWeakEquivalences = W ∧
        @trivialFibrations L _ M.categoryWithFibrations M.categoryWithWeakEquivalences =
          T.toMorphismProperty) ↔
      minTransferSubcategory hW ≤ T ∧ T ≤ maxTransferSubcategory W := by
  refine ⟨fun ⟨M, hMW, hMT⟩ ↦ ?_,
    fun hT ↦ ⟨ModelCategory.ofWeakEquivalenceAndTransfer hW T hT, rfl,
      ModelCategory.ofWeakEquivalenceAndTransfer_trivialFibrations hW T hT⟩⟩
  subst hMW
  have hTeq : ModelCategory.trivialFibrationTransfer M = T := TransferSubcategory.ext hMT
  exact hTeq ▸ ModelCategory.trivialFibrationTransfer_mem_Icc M

/-- Inclusion form of the acyclic-fibration interval theorem via `T.toMorphismProperty ≤ W`. -/
theorem exists_modelCategory_with_trivialFibrations_iff_le {W : MorphismProperty L}
    (hW : IsWeakEquivalenceProperty W) (T : TransferSubcategory L) :
    (∃ M : ModelCategory L,
      @weakEquivalences L _ M.categoryWithWeakEquivalences = W ∧
        @trivialFibrations L _ M.categoryWithFibrations M.categoryWithWeakEquivalences =
          T.toMorphismProperty) ↔
      minTransferSubcategory hW ≤ T ∧ T.toMorphismProperty ≤ W := by
  obtain ⟨_, _, _⟩ := isMultiplicative_and_comp_eq_of_isWeakEquivalenceProperty hW
  rw [exists_modelCategory_with_trivialFibrations_iff hW T, le_maxTransferSubcategory_iff]

variable (L) in
/-- **Classification of closed model structures on a finite bounded lattice**: canonical
equivalence between `ModelCategory L` and pairs `(W, T)` with `IsWeakEquivalenceProperty W` and
`T ∈ Set.Icc (minTransferSubcategory W.2) (maxTransferSubcategory W.1)`. -/
@[expose] def ModelCategory.equivSigmaTransferInterval :
    ModelCategory L ≃
      Σ W : { W : MorphismProperty L // IsWeakEquivalenceProperty W },
        Set.Icc (minTransferSubcategory W.2) (maxTransferSubcategory W.1) where
  toFun M :=
    ⟨⟨@weakEquivalences L _ M.categoryWithWeakEquivalences, ⟨M, rfl⟩⟩,
      ⟨ModelCategory.trivialFibrationTransfer M, ModelCategory.trivialFibrationTransfer_mem_Icc M⟩⟩
  invFun p := ModelCategory.ofWeakEquivalenceAndTransfer p.1.2 p.2.1 p.2.2
  left_inv M := by
    rw [ModelCategory.eq_iff_cofibrations_and_weakEquivalences]
    refine ⟨?_, rfl⟩
    let _ : ModelCategory L := M
    exact trivialFibrations_llp L
  right_inv p := by
    rcases p with ⟨⟨W, hW⟩, ⟨T, hT⟩⟩
    refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext (TransferSubcategory.ext ?_)))
    exact ModelCategory.ofWeakEquivalenceAndTransfer_trivialFibrations hW T hT

@[simp, grind =]
lemma ModelCategory.equivSigmaTransferInterval_apply_fst (M : ModelCategory L) :
    (ModelCategory.equivSigmaTransferInterval L M).1.1 =
      @weakEquivalences L _ M.categoryWithWeakEquivalences := rfl

@[simp, grind =]
lemma ModelCategory.equivSigmaTransferInterval_apply_snd (M : ModelCategory L) :
    (ModelCategory.equivSigmaTransferInterval L M).2.1 =
      ModelCategory.trivialFibrationTransfer M := rfl

@[simp, grind =]
lemma ModelCategory.equivSigmaTransferInterval_symm_apply
    (p : Σ W : { W : MorphismProperty L // IsWeakEquivalenceProperty W },
      Set.Icc (minTransferSubcategory W.2) (maxTransferSubcategory W.1)) :
    (ModelCategory.equivSigmaTransferInterval L).symm p =
      ModelCategory.ofWeakEquivalenceAndTransfer p.1.2 p.2.1 p.2.2 := rfl

end FiniteBoundedLatticeClassification

section FinitePreorderModelCategory

private lemma finite_morphismProperty_of_preorder (P : Type*) [Preorder P] [Finite P] :
    Finite (MorphismProperty P) :=
  Finite.of_injective (fun (W : MorphismProperty P) (x y : P) (g : x ⟶ y) ↦ W g) fun _ _ h ↦
    MorphismProperty.ext _ _ fun x y g ↦
      iff_of_eq (congrFun (congrFun (congrFun h x) y) g)

namespace LatticeModelCategory

/-- On any finite preorder `P` (and in particular on any finite bounded lattice), `ModelCategory P`
is finite. -/
scoped instance instFiniteModelCategory
    {P : Type u} [Preorder P] [Finite P] :
    Finite (ModelCategory P) := by
  have : Finite (MorphismProperty P) := finite_morphismProperty_of_preorder P
  refine Finite.of_injective
    (fun M : ModelCategory P ↦
      (@weakEquivalences P _ M.categoryWithWeakEquivalences,
        ModelCategory.trivialFibrationTransfer M))
    fun M₁ M₂ h ↦ (ModelCategory.eq_iff_cofibrations_and_weakEquivalences M₁ M₂).mpr ⟨?_,
      congrArg Prod.fst h⟩
  have htf : @trivialFibrations P _ M₁.categoryWithFibrations M₁.categoryWithWeakEquivalences =
      @trivialFibrations P _ M₂.categoryWithFibrations M₂.categoryWithWeakEquivalences :=
    congrArg TransferSubcategory.toMorphismProperty (congrArg Prod.snd h)
  have h₁ : @cofibrations P _ M₁.categoryWithCofibrations =
      (@trivialFibrations P _ M₁.categoryWithFibrations M₁.categoryWithWeakEquivalences).llp := by
    let _ : ModelCategory P := M₁; exact (trivialFibrations_llp P).symm
  have h₂ : @cofibrations P _ M₂.categoryWithCofibrations =
      (@trivialFibrations P _ M₂.categoryWithFibrations M₂.categoryWithWeakEquivalences).llp := by
    let _ : ModelCategory P := M₂; exact (trivialFibrations_llp P).symm
  rw [h₁, h₂, htf]

/-- On any `Fintype` preorder `P` (and in particular on any `Fintype` bounded lattice),
`ModelCategory P` carries a `Fintype` instance. -/
noncomputable scoped instance instFintypeModelCategory
    {P : Type u} [Preorder P] [Fintype P] :
    Fintype (ModelCategory P) :=
  by open scoped LatticeModelCategory in exact Fintype.ofFinite (ModelCategory P)

end LatticeModelCategory

end FinitePreorderModelCategory

/-! ### Part 5: Concrete Classification and Enumeration on `Bool` -/

section BoolBenchmark

open scoped LatticeModelCategory

/-- Every closed model category structure on `Bool` (`{false < true}`) is equal to one of the three
extremal structures `discrete Bool`, `leftIndiscrete Bool`, or `rightIndiscrete Bool`. -/
theorem ModelCategory.eq_discrete_or_leftIndiscrete_or_rightIndiscrete_bool
    (M : ModelCategory Bool) :
    M = ModelCategory.discrete Bool ∨
      M = ModelCategory.leftIndiscrete Bool ∨
      M = ModelCategory.rightIndiscrete Bool := by
  let f₀₁ : false ⟶ true := homOfLE (Bool.false_le true)
  let W : MorphismProperty Bool := @weakEquivalences Bool _ M.categoryWithWeakEquivalences
  have hM_id (b : Bool) : W (𝟙 b) := by
    let _ : ModelCategory Bool := M; exact mem_weakEquivalences (𝟙 b)
  by_cases hf : W f₀₁
  · have hW : W = ⊤ := by
      ext x y g; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      cases x <;> cases y
      · exact Subsingleton.elim g (𝟙 false) ▸ hM_id false
      · exact Subsingleton.elim g f₀₁ ▸ hf
      · exact absurd g.le (by decide)
      · exact Subsingleton.elim g (𝟙 true) ▸ hM_id true
    cases hb : TransferSubcategory.orderIsoBool (ModelCategory.trivialFibrationTransfer M)
    · have hT : ModelCategory.trivialFibrationTransfer M = ⊥ :=
        TransferSubcategory.orderIsoBool.injective
          (hb.trans TransferSubcategory.orderIsoBool_bot.symm)
      refine Or.inr (Or.inr ((ModelCategory.eq_iff_cofibrations_and_weakEquivalences _ _).mpr
        ⟨?_, hW⟩))
      let _ : ModelCategory Bool := M
      rw [← trivialFibrations_llp Bool, ← ModelCategory.trivialFibrationTransfer_toMorphismProperty,
        hT, TransferSubcategory.bot_toMorphismProperty, llp_isomorphisms,
        ModelCategory.rightIndiscrete_cofibrations]
    · have hT : ModelCategory.trivialFibrationTransfer M = ⊤ :=
        TransferSubcategory.orderIsoBool.injective
          (hb.trans TransferSubcategory.orderIsoBool_top.symm)
      refine Or.inr (Or.inl ((ModelCategory.eq_iff_cofibrations_and_weakEquivalences _ _).mpr
        ⟨?_, hW⟩))
      let _ : ModelCategory Bool := M
      rw [← trivialFibrations_llp Bool, ← ModelCategory.trivialFibrationTransfer_toMorphismProperty,
        hT, TransferSubcategory.top_toMorphismProperty, llp_top,
        ModelCategory.leftIndiscrete_cofibrations]
  · have hW : W = isomorphisms Bool := by
      ext x y g; cases x <;> cases y
      · exact Subsingleton.elim g (𝟙 false) ▸
          ⟨fun _ ↦ isomorphisms.infer_property _, fun _ ↦ hM_id false⟩
      · exact Subsingleton.elim g f₀₁ ▸ ⟨fun h ↦ False.elim (hf h), fun (h : IsIso f₀₁) ↦
          False.elim (Bool.false_ne_true ((PartialOrder.isIso_iff_eq f₀₁).mp h))⟩
      · exact absurd g.le (by decide)
      · exact Subsingleton.elim g (𝟙 true) ▸
          ⟨fun _ ↦ isomorphisms.infer_property _, fun _ ↦ hM_id true⟩
    have hT : (ModelCategory.trivialFibrationTransfer M).toMorphismProperty = isomorphisms Bool :=
      le_antisymm (hW ▸ (inf_le_right :
        @trivialFibrations Bool _ M.categoryWithFibrations M.categoryWithWeakEquivalences ≤ W))
        (IsTransfer.isomorphisms_le _)
    refine Or.inl ((ModelCategory.eq_iff_cofibrations_and_weakEquivalences _ _).mpr ⟨?_, hW⟩)
    let _ : ModelCategory Bool := M
    rw [← trivialFibrations_llp Bool, ← ModelCategory.trivialFibrationTransfer_toMorphismProperty,
      hT, llp_isomorphisms, ModelCategory.discrete_cofibrations]

/-- Explicit bijection between `ModelCategory Bool` and `Fin 3` (`0 ↦ discrete Bool`,
`1 ↦ leftIndiscrete Bool`, `2 ↦ rightIndiscrete Bool`). -/
@[expose] noncomputable def ModelCategory.equivFinThreeBool : ModelCategory Bool ≃ Fin 3 where
  toFun M := by
    classical
    exact if M = ModelCategory.discrete Bool then 0
      else if M = ModelCategory.leftIndiscrete Bool then 1 else 2
  invFun i := match i with
    | 0 => ModelCategory.discrete Bool
    | 1 => ModelCategory.leftIndiscrete Bool
    | 2 => ModelCategory.rightIndiscrete Bool
  left_inv M := by
    classical
    obtain ⟨hne₀₁, hne₀₂, hne₁₂⟩ := ModelCategory.extremal_pairwise_ne_bool
    rcases ModelCategory.eq_discrete_or_leftIndiscrete_or_rightIndiscrete_bool M with h | h | h
    · simp [h]
    · simp [h, hne₀₁.symm]
    · simp [h, hne₀₂.symm, hne₁₂.symm]
  right_inv i := by
    classical
    obtain ⟨hne₀₁, hne₀₂, hne₁₂⟩ := ModelCategory.extremal_pairwise_ne_bool
    fin_cases i
    · simp
    · simp [hne₀₁.symm]
    · simp [hne₀₂.symm, hne₁₂.symm]

/-- There are `3` closed model category structures on `Bool` (`Nat.card`). -/
@[grind =]
theorem ModelCategory.card_bool : Nat.card (ModelCategory Bool) = 3 := by
  rw [Nat.card_congr ModelCategory.equivFinThreeBool]; simp

/-- `Fintype.card` version: `Fintype.card (ModelCategory Bool) = 3`. -/
@[simp, grind =]
theorem ModelCategory.fintypeCard_bool : Fintype.card (ModelCategory Bool) = 3 := by
  rw [Fintype.card_congr ModelCategory.equivFinThreeBool]; simp

end BoolBenchmark

end PaperLib.HomotopicalAlgebra
