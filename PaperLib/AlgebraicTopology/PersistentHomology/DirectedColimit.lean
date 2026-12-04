module

public import PaperLib.AlgebraicTopology.PersistentHomology.InterleavingPoset
public import TauCeti.Topology.Order.Sublevel

/-!
# Filtered Topological Colimits of Closed Embeddings and One-Critical Birth Filtrations

This module establishes cocone leg-range monotonicity and the cospan preimage identity in concrete
categories, proves that filtered colimits of closed topological embeddings in `TopCat` have closed
topological embedding legs, introduces one-critical cocones and canonical birth-index maps over
preordered parameter sets together with sublevel reconstruction and Galois-adjoint whiskering,
deduces birth-index stability and exact `δ`-shift formulas over `InterleavingPoset δ`, and proves
one-criticality of `TauCeti.sublevelCocone` alongside the Euclidean sublevel ray colimit and the
constant-zero non-colimit and non-one-critical separation counterexamples in `TopCat`. All
constructions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical`,
  `PaperLib.CategoryTheory.Limits.Cocone.birthIndex`: one-critical cocones over preordered index
  sets and their canonical birth-index maps.
- `PaperLib.TopCat.realRayDescFun`, `PaperLib.TopCat.isColimitRealSublevelCocone`: mediating map
  and explicit colimit cocone for the Euclidean sublevel ray diagram `r ↦ (-∞, r]`.
- `PaperLib.TopCat.realConstZeroSublevelCocone`: constant-zero cocone over the Euclidean sublevel
  ray diagram serving as a non-colimit and non-one-critical counterexample.

## Main results

- `PaperLib.CategoryTheory.Limits.Cocone.range_iota_app_subset`,
  `PaperLib.CategoryTheory.Limits.Cocone.range_iota_app_subset_of_le`,
  `PaperLib.CategoryTheory.Limits.Cocone.preimage_image_iota_app_eq`: monotonicity of cocone leg
  ranges and the cospan preimage identity in concrete categories.
- `PaperLib.CategoryTheory.Limits.Cocone.isOneCritical_iff`,
  `PaperLib.CategoryTheory.Limits.Cocone.isLeast_birthIndex`,
  `PaperLib.CategoryTheory.Limits.Cocone.mem_range_birthIndex`,
  `PaperLib.CategoryTheory.Limits.Cocone.birthIndex_le_of_mem_range`,
  `PaperLib.CategoryTheory.Limits.Cocone.birthIndex_le_iff`,
  `PaperLib.CategoryTheory.Limits.Cocone.setOf_birthIndex_le`,
  `PaperLib.CategoryTheory.Limits.Cocone.birthIndex_eq_of_isLeast`,
  `PaperLib.CategoryTheory.Limits.Cocone.eq_birthIndex_iff_isLeast`,
  `PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical.whisker_of_galoisConnection`,
  `PaperLib.CategoryTheory.Limits.Cocone.birthIndex_whisker_of_galoisConnection`: sublevel
  reconstruction, partial-order uniqueness, and Galois-adjoint whiskering for birth-index maps.
- `PaperLib.CategoryTheory.InterleavingPoset.abs_birthIndex_whisker_sub_le`,
  `PaperLib.CategoryTheory.InterleavingPoset.isOneCritical_whisker_embed₀`,
  `PaperLib.CategoryTheory.InterleavingPoset.isOneCritical_whisker_embed₁`,
  `PaperLib.CategoryTheory.InterleavingPoset.birthIndex_whisker_embed₀`,
  `PaperLib.CategoryTheory.InterleavingPoset.birthIndex_whisker_embed₁`,
  `PaperLib.CategoryTheory.InterleavingPoset.abs_birthIndex_whisker_sub_eq`: birth-index stability
  (`≤ δ`) and exact branch shift (`= δ`) over `InterleavingPoset δ`.
- `PaperLib.TopCat.injective_iota_app_of_isColimit`,
  `PaperLib.TopCat.isClosedMap_iota_app_of_isColimit`,
  `PaperLib.TopCat.isClosedEmbedding_iota_app_of_isColimit`,
  `PaperLib.TopCat.isClosedEmbedding_colimit_iota`: closed topological embeddings into filtered
  colimits in `TopCat`.
- `PaperLib.TopCat.range_sublevelCocone_iota_app`,
  `PaperLib.TopCat.isOneCritical_sublevelCocone`,
  `PaperLib.TopCat.birthIndex_sublevelCocone_apply`,
  `PaperLib.TopCat.birthIndex_sublevelCocone`,
  `PaperLib.TopCat.isClosedEmbedding_sublevelFunctor_map`,
  `PaperLib.TopCat.realRayDescFun_apply`,
  `PaperLib.TopCat.isColimitRealSublevelCocone_desc_apply`,
  `PaperLib.TopCat.nonempty_isColimit_realSublevelCocone`,
  `PaperLib.TopCat.isClosedEmbedding_realSublevelFunctor_map`,
  `PaperLib.TopCat.isClosedEmbedding_realSublevelCocone_iota_app`,
  `PaperLib.TopCat.realConstZeroSublevelCocone_pt`,
  `PaperLib.TopCat.realConstZeroSublevelCocone_iota_app_apply`,
  `PaperLib.TopCat.not_nonempty_isColimit_realConstZeroSublevelCocone`,
  `PaperLib.TopCat.not_isOneCritical_realConstZeroSublevelCocone`: sublevel birth reconstruction
  on `TauCeti.sublevelCocone`, the Euclidean ray colimit in `TopCat`, and the constant-zero
  separation counterexamples.

## References

* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ, Ch.
  2–3, §§16, 18, 22, ISBN 0-13-181629-2.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Appendix, ISBN 0-521-79540-0, Zbl 1044.55001.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 3–4, ISBN
  048680903X.
* P. Bubenik, V. de Silva, and J. Scott, *Metrics for generalized persistence modules*,
  Foundations of Computational Mathematics **15** (2015), 1501–1531.

## Tags

filtered colimit, closed embedding, one-critical cocone, birth index, interleaving poset, sublevel
-/

public section

open scoped NNReal

universe w v u v₁ u₁

namespace PaperLib

namespace CategoryTheory

namespace Limits

open _root_.CategoryTheory _root_.CategoryTheory.Limits

section CoconeRangeAndPreimage

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]

private lemma cocone_hom_map_apply {J : Type u₁} [Category.{v₁} J] {F : J ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) {a b : J} (f : a ⟶ b) (x : ToType (F.obj a)) :
    ConcreteCategory.hom (c.ι.app b) (ConcreteCategory.hom (F.map f) x) =
      ConcreteCategory.hom (c.ι.app a) x := by
  rw [← ConcreteCategory.comp_apply, c.w f]

/-- Along any morphism `f : a ⟶ b` in `J`, the underlying range of the cocone leg `c.ι.app a` is
contained in the underlying range of `c.ι.app b`. -/
theorem Cocone.range_iota_app_subset {J : Type u₁} [Category.{v₁} J] {F : J ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) {a b : J} (f : a ⟶ b) :
    Set.range (ConcreteCategory.hom (c.ι.app a)) ⊆
      Set.range (ConcreteCategory.hom (c.ι.app b)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨ConcreteCategory.hom (F.map f) x, cocone_hom_map_apply c f x⟩

/-- Over a preordered index type `P`, `a ≤ b` implies that the underlying range of `c.ι.app a` is
contained in the underlying range of `c.ι.app b`. -/
theorem Cocone.range_iota_app_subset_of_le {P : Type u₁} [Preorder P] {F : Preorder.Diagram P C}
    (c : _root_.CategoryTheory.Limits.Cocone F) {a b : P} (hab : a ≤ b) :
    Set.range (ConcreteCategory.hom (c.ι.app a)) ⊆
      Set.range (ConcreteCategory.hom (c.ι.app b)) :=
  Cocone.range_iota_app_subset c (homOfLE hab)

/-- Cospan preimage identity: for morphisms `f : a ⟶ d` and `g : b ⟶ d` in `J` whose common target
cocone leg `c.ι.app d` is injective on underlying types, pulling back `c.ι.app a '' U` along
`c.ι.app b` agrees with pulling back `F.map f '' U` along `F.map g`. -/
theorem Cocone.preimage_image_iota_app_eq {J : Type u₁} [Category.{v₁} J] {F : J ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) {a b d : J} (f : a ⟶ d) (g : b ⟶ d)
    (hd : Function.Injective (ConcreteCategory.hom (c.ι.app d))) (U : Set (ToType (F.obj a))) :
    ConcreteCategory.hom (c.ι.app b) ⁻¹' (ConcreteCategory.hom (c.ι.app a) '' U) =
      ConcreteCategory.hom (F.map g) ⁻¹' (ConcreteCategory.hom (F.map f) '' U) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← cocone_hom_map_apply c f x, ← cocone_hom_map_apply c g y, hd.eq_iff]

end CoconeRangeAndPreimage

section OneCriticalAndBirthIndex

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]

/-- A cocone `c` over a preorder-indexed diagram `F : P ⥤ C` in a concrete category is
*one-critical* if for every element `z` of the underlying apex `ToType c.pt`, the set of parameters
`{a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))}` has a least element in `P`. -/
def Cocone.IsOneCritical {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) : Prop :=
  ∀ z : ToType c.pt,
    ∃ a₀ : P, IsLeast {a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))} a₀

/-- Unfolding characterization of `PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical`. -/
@[grind =]
lemma Cocone.isOneCritical_iff {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) :
    Cocone.IsOneCritical c ↔
      ∀ z : ToType c.pt,
        ∃ a₀ : P, IsLeast {a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))} a₀ :=
  Iff.rfl

/-- Canonical birth-index map `ToType c.pt → P` of a one-critical cocone `c`, assigning to each
`z` a chosen least parameter `a₀` at which `z` enters the range of `c.ι.app a₀`. -/
noncomputable def Cocone.birthIndex {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    (z : ToType c.pt) : P :=
  (hc z).choose

/-- `Cocone.birthIndex c hc z` is a least element of
`{a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))}`. -/
theorem Cocone.isLeast_birthIndex {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    (z : ToType c.pt) :
    IsLeast {a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))}
      (Cocone.birthIndex c hc z) :=
  (hc z).choose_spec

/-- Every apex element `z` belongs to the leg range at its birth index
`Cocone.birthIndex c hc z`. -/
theorem Cocone.mem_range_birthIndex {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    (z : ToType c.pt) :
    z ∈ Set.range (ConcreteCategory.hom (c.ι.app (Cocone.birthIndex c hc z))) :=
  (Cocone.isLeast_birthIndex c hc z).1

/-- Minimality of `Cocone.birthIndex c hc z`: if `z` lies in the range of `c.ι.app a`, then
`Cocone.birthIndex c hc z ≤ a`. -/
theorem Cocone.birthIndex_le_of_mem_range {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    {z : ToType c.pt} {a : P} (ha : z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))) :
    Cocone.birthIndex c hc z ≤ a :=
  (Cocone.isLeast_birthIndex c hc z).2 ha

/-- Sublevel equivalence of `Cocone.birthIndex`: `Cocone.birthIndex c hc z ≤ a` holds if and only
if `z` belongs to the leg range `Set.range (ConcreteCategory.hom (c.ι.app a))`. -/
@[simp, grind =]
theorem Cocone.birthIndex_le_iff {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    {z : ToType c.pt} {a : P} :
    Cocone.birthIndex c hc z ≤ a ↔ z ∈ Set.range (ConcreteCategory.hom (c.ι.app a)) :=
  ⟨fun ha ↦ Cocone.range_iota_app_subset c (homOfLE ha) (Cocone.mem_range_birthIndex c hc z),
    Cocone.birthIndex_le_of_mem_range c hc⟩

/-- Sublevel reconstruction: the `a`-sublevel set of `Cocone.birthIndex c hc` equals the leg range
`Set.range (ConcreteCategory.hom (c.ι.app a))`. -/
theorem Cocone.setOf_birthIndex_le {P : Type*} [Preorder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c) (a : P) :
    {z : ToType c.pt | Cocone.birthIndex c hc z ≤ a} =
      Set.range (ConcreteCategory.hom (c.ι.app a)) :=
  Set.ext fun _ ↦ Cocone.birthIndex_le_iff c hc

/-- Over a partially ordered set `P`, any least element of `{a | z ∈ Set.range (c.ι.app a)}` equals
`Cocone.birthIndex c hc z`. -/
theorem Cocone.birthIndex_eq_of_isLeast {P : Type*} [PartialOrder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    {z : ToType c.pt} {a₀ : P}
    (ha₀ : IsLeast {a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))} a₀) :
    Cocone.birthIndex c hc z = a₀ :=
  (Cocone.isLeast_birthIndex c hc z).unique ha₀

/-- Over a partially ordered set `P`, `a₀ = Cocone.birthIndex c hc z` holds if and only if `a₀` is
the least element of `{a | z ∈ Set.range (c.ι.app a)}`. -/
theorem Cocone.eq_birthIndex_iff_isLeast {P : Type*} [PartialOrder P] {F : P ⥤ C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    {z : ToType c.pt} {a₀ : P} :
    a₀ = Cocone.birthIndex c hc z ↔
      IsLeast {a : P | z ∈ Set.range (ConcreteCategory.hom (c.ι.app a))} a₀ :=
  ⟨fun h ↦ h ▸ Cocone.isLeast_birthIndex c hc z,
    fun h ↦ (Cocone.birthIndex_eq_of_isLeast c hc h).symm⟩

private lemma isLeast_whisker_of_galoisConnection {P Q : Type*} [Preorder P] [Preorder Q]
    {F : P ⥤ C} (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    {π : P → Q} {E : Q ⥤ P} (hgal : GaloisConnection π E.obj) (z : ToType c.pt) :
    IsLeast
      {q : Q | z ∈ Set.range (ConcreteCategory.hom ((c.whisker E).ι.app q))}
      (π (Cocone.birthIndex c hc z)) := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · change z ∈ Set.range (ConcreteCategory.hom (c.ι.app (E.obj (π (Cocone.birthIndex c hc z)))))
    rw [← Cocone.birthIndex_le_iff c hc]
    exact (hgal (Cocone.birthIndex c hc z) (π (Cocone.birthIndex c hc z))).mp le_rfl
  · change z ∈ Set.range (ConcreteCategory.hom (c.ι.app (E.obj q))) at hq
    rw [← Cocone.birthIndex_le_iff c hc] at hq
    exact (hgal (Cocone.birthIndex c hc z) q).mpr hq

/-- Galois-adjoint whiskering of one-critical cocones: if `(π, E.obj)` is a Galois connection
between preorders `P` and `Q`, then whiskering a one-critical cocone `c` along `E` yields a
one-critical cocone `c.whisker E` over `E ⋙ F`. -/
theorem Cocone.IsOneCritical.whisker_of_galoisConnection {P Q : Type*} [Preorder P] [Preorder Q]
    {F : P ⥤ C} {c : _root_.CategoryTheory.Limits.Cocone F} (hc : Cocone.IsOneCritical c)
    {π : P → Q} {E : Q ⥤ P} (hgal : GaloisConnection π E.obj) :
    Cocone.IsOneCritical (c.whisker E) :=
  fun z ↦ ⟨π (Cocone.birthIndex c hc z), isLeast_whisker_of_galoisConnection c hc hgal z⟩

/-- Over a partially ordered target `Q`, whiskering a one-critical cocone `c` along the upper
adjoint `E` of a Galois connection `(π, E.obj)` transforms its birth-index map by postcomposition
with the lower adjoint `π`. -/
theorem Cocone.birthIndex_whisker_of_galoisConnection {P Q : Type*} [Preorder P] [PartialOrder Q]
    {F : P ⥤ C} (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Cocone.IsOneCritical c)
    {π : P → Q} {E : Q ⥤ P} (hgal : GaloisConnection π E.obj)
    (hcE : Cocone.IsOneCritical (c.whisker E)) (z : ToType c.pt) :
    Cocone.birthIndex (c.whisker E) hcE z = π (Cocone.birthIndex c hc z) :=
  Cocone.birthIndex_eq_of_isLeast (c.whisker E) hcE
    (isLeast_whisker_of_galoisConnection c hc hgal z)

end OneCriticalAndBirthIndex

end Limits

namespace InterleavingPoset

section BirthStability

open _root_.CategoryTheory _root_.CategoryTheory.InterleavingPoset

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]

/-- Birth-index stability over `InterleavingPoset δ`: if both slice whiskered cocones of
`c : CategoryTheory.Limits.Cocone F` along `embed₀ δ` and `embed₁ δ` are one-critical over `ℝ`,
then their birth-index maps differ by at most `(δ : ℝ)` at every apex element `z`. -/
theorem abs_birthIndex_whisker_sub_le {δ : ℝ≥0}
    {F : Preorder.Diagram (_root_.CategoryTheory.InterleavingPoset δ) C}
    (c : _root_.CategoryTheory.Limits.Cocone F)
    (hc₀ : Limits.Cocone.IsOneCritical (c.whisker (embed₀ δ)))
    (hc₁ : Limits.Cocone.IsOneCritical (c.whisker (embed₁ δ))) (z : ToType c.pt) :
    |Limits.Cocone.birthIndex (c.whisker (embed₀ δ)) hc₀ z -
        Limits.Cocone.birthIndex (c.whisker (embed₁ δ)) hc₁ z| ≤
      (δ : ℝ) := by
  set r₀ := Limits.Cocone.birthIndex (c.whisker (embed₀ δ)) hc₀ z
  set r₁ := Limits.Cocone.birthIndex (c.whisker (embed₁ δ)) hc₁ z
  have hz₀ : z ∈ Set.range (ConcreteCategory.hom (c.ι.app ⟨r₀, 0⟩)) :=
    Limits.Cocone.mem_range_birthIndex (c.whisker (embed₀ δ)) hc₀ z
  have hz₁ : z ∈ Set.range (ConcreteCategory.hom (c.ι.app ⟨r₁, 1⟩)) :=
    Limits.Cocone.mem_range_birthIndex (c.whisker (embed₁ δ)) hc₁ z
  have hle₀₁ : (⟨r₀, 0⟩ : _root_.CategoryTheory.InterleavingPoset δ) ≤ ⟨r₀ + (δ : ℝ), 1⟩ :=
    Or.inl le_rfl
  have hle₁₀ : (⟨r₁, 1⟩ : _root_.CategoryTheory.InterleavingPoset δ) ≤ ⟨r₁ + (δ : ℝ), 0⟩ :=
    Or.inl le_rfl
  have hr₁ : r₁ ≤ r₀ + (δ : ℝ) :=
    Limits.Cocone.birthIndex_le_of_mem_range (c.whisker (embed₁ δ)) hc₁
      (Limits.Cocone.range_iota_app_subset c (homOfLE hle₀₁) hz₀)
  have hr₀ : r₀ ≤ r₁ + (δ : ℝ) :=
    Limits.Cocone.birthIndex_le_of_mem_range (c.whisker (embed₀ δ)) hc₀
      (Limits.Cocone.range_iota_app_subset c (homOfLE hle₁₀) hz₁)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- If `c` is one-critical over `InterleavingPoset δ`, then its `0`-branch slice whiskered cocone
`c.whisker (embed₀ δ)` is one-critical over `ℝ`. -/
theorem isOneCritical_whisker_embed₀ {δ : ℝ≥0}
    {F : Preorder.Diagram (_root_.CategoryTheory.InterleavingPoset δ) C}
    {c : _root_.CategoryTheory.Limits.Cocone F} (hc : Limits.Cocone.IsOneCritical c) :
    Limits.Cocone.IsOneCritical (c.whisker (embed₀ δ)) :=
  hc.whisker_of_galoisConnection (galoisConnection_sliceProj₀ δ)

/-- If `c` is one-critical over `InterleavingPoset δ`, then its `1`-branch slice whiskered cocone
`c.whisker (embed₁ δ)` is one-critical over `ℝ`. -/
theorem isOneCritical_whisker_embed₁ {δ : ℝ≥0}
    {F : Preorder.Diagram (_root_.CategoryTheory.InterleavingPoset δ) C}
    {c : _root_.CategoryTheory.Limits.Cocone F} (hc : Limits.Cocone.IsOneCritical c) :
    Limits.Cocone.IsOneCritical (c.whisker (embed₁ δ)) :=
  hc.whisker_of_galoisConnection (galoisConnection_sliceProj₁ δ)

/-- Birth-index projection formula for the `0`-branch slice of a one-critical cocone over
`InterleavingPoset δ`. -/
theorem birthIndex_whisker_embed₀ {δ : ℝ≥0}
    {F : Preorder.Diagram (_root_.CategoryTheory.InterleavingPoset δ) C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Limits.Cocone.IsOneCritical c)
    (hc₀ : Limits.Cocone.IsOneCritical (c.whisker (embed₀ δ))) (z : ToType c.pt) :
    Limits.Cocone.birthIndex (c.whisker (embed₀ δ)) hc₀ z =
      sliceProj₀ δ (Limits.Cocone.birthIndex c hc z) :=
  Limits.Cocone.birthIndex_whisker_of_galoisConnection c hc
    (galoisConnection_sliceProj₀ δ) hc₀ z

/-- Birth-index projection formula for the `1`-branch slice of a one-critical cocone over
`InterleavingPoset δ`. -/
theorem birthIndex_whisker_embed₁ {δ : ℝ≥0}
    {F : Preorder.Diagram (_root_.CategoryTheory.InterleavingPoset δ) C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Limits.Cocone.IsOneCritical c)
    (hc₁ : Limits.Cocone.IsOneCritical (c.whisker (embed₁ δ))) (z : ToType c.pt) :
    Limits.Cocone.birthIndex (c.whisker (embed₁ δ)) hc₁ z =
      sliceProj₁ δ (Limits.Cocone.birthIndex c hc z) :=
  Limits.Cocone.birthIndex_whisker_of_galoisConnection c hc
    (galoisConnection_sliceProj₁ δ) hc₁ z

/-- Exact `δ`-shift identity: if `c` itself is one-critical over `InterleavingPoset δ`, then its
two slice birth-index maps satisfy `|ζ⁰(z) - ζ¹(z)| = (δ : ℝ)` at every apex element `z`. -/
theorem abs_birthIndex_whisker_sub_eq {δ : ℝ≥0}
    {F : Preorder.Diagram (_root_.CategoryTheory.InterleavingPoset δ) C}
    (c : _root_.CategoryTheory.Limits.Cocone F) (hc : Limits.Cocone.IsOneCritical c)
    (hc₀ : Limits.Cocone.IsOneCritical (c.whisker (embed₀ δ)) := isOneCritical_whisker_embed₀ hc)
    (hc₁ : Limits.Cocone.IsOneCritical (c.whisker (embed₁ δ)) := isOneCritical_whisker_embed₁ hc)
    (z : ToType c.pt) :
    |Limits.Cocone.birthIndex (c.whisker (embed₀ δ)) hc₀ z -
        Limits.Cocone.birthIndex (c.whisker (embed₁ δ)) hc₁ z| =
      (δ : ℝ) := by
  rw [birthIndex_whisker_embed₀ c hc hc₀ z, birthIndex_whisker_embed₁ c hc hc₁ z,
    abs_sliceProj₀_sub_sliceProj₁]

end BirthStability

end InterleavingPoset

end CategoryTheory

namespace TopCat

open _root_.CategoryTheory _root_.CategoryTheory.Limits TauCeti

section FilteredClosedEmbeddings

variable {J : Type v} [Category.{w} J] [IsFilteredOrEmpty J] {F : J ⥤ _root_.TopCat.{u}}

/-- In `TopCat`, if every transition map of a diagram `F : J ⥤ TopCat` over a filtered (or empty)
index category `J` is injective, then every leg of any colimit cocone `c` for `F` is injective. -/
theorem injective_iota_app_of_isColimit (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Function.Injective (F.map f)) (a : J) :
    Function.Injective (c.ι.app a) := by
  intro x y hxy
  have : IsFiltered J := { nonempty := ⟨a⟩ }
  let hc' : IsColimit ((forget _root_.TopCat).mapCocone c) :=
    isColimitOfPreserves (forget _root_.TopCat) hc
  obtain ⟨d, f, hf⟩ :=
    (_root_.CategoryTheory.Limits.Types.FilteredColimit.isColimit_eq_iff' hc' x y).mp hxy
  exact hF f hf

/-- In `TopCat`, if every transition map of a diagram `F : J ⥤ TopCat` over a filtered (or empty)
index category `J` is injective and closed, then every leg of any colimit cocone `c` for `F` is a
closed map. -/
theorem isClosedMap_iota_app_of_isColimit (c : Cocone F) (hc : IsColimit c)
    (hinj : ∀ ⦃i j : J⦄ (f : i ⟶ j), Function.Injective (F.map f))
    (hcl : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsClosedMap (F.map f)) (a : J) :
    IsClosedMap (c.ι.app a) := by
  intro U hU
  have : IsFiltered J := { nonempty := ⟨a⟩ }
  rw [_root_.TopCat.isClosed_iff_of_isColimit c hc]
  intro b
  let d := IsFiltered.max a b
  let f : a ⟶ d := IsFiltered.leftToMax a b
  let g : b ⟶ d := IsFiltered.rightToMax a b
  have hd : Function.Injective (ConcreteCategory.hom (c.ι.app d)) :=
    injective_iota_app_of_isColimit c hc hinj d
  have hpre : c.ι.app b ⁻¹' (c.ι.app a '' U) = F.map g ⁻¹' (F.map f '' U) :=
    PaperLib.CategoryTheory.Limits.Cocone.preimage_image_iota_app_eq c f g hd U
  rw [hpre]
  exact (hcl f U hU).preimage (F.map g).hom.continuous

/-- Closed topological embeddings into filtered topological colimits: if every transition morphism
`F.map f` of a diagram `F : J ⥤ TopCat` over a filtered (or empty) category `J` is a closed
topological embedding, then every leg `c.ι.app a` of any colimit cocone `c` is a closed topological
embedding. -/
theorem isClosedEmbedding_iota_app_of_isColimit (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Topology.IsClosedEmbedding (F.map f)) (a : J) :
    Topology.IsClosedEmbedding (c.ι.app a) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (c.ι.app a).hom.continuous
    (injective_iota_app_of_isColimit c hc (fun _ _ f ↦ (hF f).injective) a)
    (isClosedMap_iota_app_of_isColimit c hc
      (fun _ _ f ↦ (hF f).injective) (fun _ _ f ↦ (hF f).isClosedMap) a)

/-- Canonical colimit leg corollary: if `F : J ⥤ TopCat` (`[IsFilteredOrEmpty J]`, `[HasColimit F]`)
maps every morphism to a closed topological embedding, then `colimit.ι F a` is a closed topological
embedding for every `a : J`. -/
theorem isClosedEmbedding_colimit_iota [HasColimit F]
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Topology.IsClosedEmbedding (F.map f)) (a : J) :
    Topology.IsClosedEmbedding (colimit.ι F a) :=
  isClosedEmbedding_iota_app_of_isColimit (colimit.cocone F) (colimit.isColimit F) hF a

end FilteredClosedEmbeddings

section SublevelCoconeAndRealRay

/-- The underlying range of the `b`-leg of `TauCeti.sublevelCocone f` is `{x : X | f x ≤ b}`. -/
theorem range_sublevelCocone_iota_app {X : Type u} [TopologicalSpace X] {P : Type*} [Preorder P]
    (f : X → P) (b : P) :
    Set.range (ConcreteCategory.hom ((sublevelCocone f).ι.app b)) = {x : X | f x ≤ b} :=
  Subtype.range_coe

/-- For any topological space `X`, preordered set `P`, and function `f : X → P`, the canonical
sublevel cocone `TauCeti.sublevelCocone f` over `TauCeti.sublevelFunctor f` is one-critical. -/
theorem isOneCritical_sublevelCocone {X : Type u} [TopologicalSpace X] {P : Type*} [Preorder P]
    (f : X → P) :
    PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical (sublevelCocone f) :=
  fun x ↦ ⟨f x, ⟨⟨x, le_rfl⟩, rfl⟩, by rintro _ ⟨y, rfl⟩; exact y.2⟩

/-- Over a partially ordered set `P`, the birth-index map of `TauCeti.sublevelCocone f` recovers
`f x` at every point `x : X`. -/
@[simp]
theorem birthIndex_sublevelCocone_apply {X : Type u} [TopologicalSpace X] {P : Type*}
    [PartialOrder P] (f : X → P)
    (hc : PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical (sublevelCocone f)) (x : X) :
    PaperLib.CategoryTheory.Limits.Cocone.birthIndex (sublevelCocone f) hc x = f x :=
  PaperLib.CategoryTheory.Limits.Cocone.birthIndex_eq_of_isLeast (sublevelCocone f) hc
    ⟨⟨⟨x, le_rfl⟩, rfl⟩, by rintro _ ⟨y, rfl⟩; exact y.2⟩

/-- Over a partially ordered set `P`, the birth-index map of `TauCeti.sublevelCocone f` equals `f`
as a function `X → P`. -/
theorem birthIndex_sublevelCocone {X : Type u} [TopologicalSpace X] {P : Type*} [PartialOrder P]
    (f : X → P)
    (hc : PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical (sublevelCocone f) :=
      isOneCritical_sublevelCocone f) :
    PaperLib.CategoryTheory.Limits.Cocone.birthIndex (sublevelCocone f) hc = f :=
  funext (birthIndex_sublevelCocone_apply f hc)

/-- For continuous `f : X → P` into a preorder `P` with closed lower intervals, every transition
morphism of `TauCeti.sublevelFunctor f` is a closed topological embedding. -/
theorem isClosedEmbedding_sublevelFunctor_map {X : Type u} [TopologicalSpace X] {P : Type*}
    [Preorder P] [TopologicalSpace P] [ClosedIicTopology P] {f : X → P} (hf : Continuous f)
    {a b : P} (g : a ⟶ b) :
    Topology.IsClosedEmbedding ((sublevelFunctor f).map g) :=
  Topology.IsClosedEmbedding.inclusion (sublevel_mono f (leOfHom g))
    ((isClosed_Iic.preimage hf).preimage continuous_subtype_val)

/-- Canonical mediating map `ℝ → s.pt` out of the Euclidean sublevel ray diagram sending `z` to
`s.ι.app z ⟨z, le_rfl⟩`. -/
@[expose]
def realRayDescFun (s : Cocone (sublevelFunctor (id : ℝ → ℝ))) (z : ℝ) : s.pt :=
  s.ι.app z ⟨z, (le_rfl : id z ≤ z)⟩

/-- Evaluation of `PaperLib.TopCat.realRayDescFun s z` as `s.ι.app z ⟨z, le_rfl⟩`. -/
@[grind =]
lemma realRayDescFun_apply (s : Cocone (sublevelFunctor (id : ℝ → ℝ))) (z : ℝ) :
    realRayDescFun s z = s.ι.app z ⟨z, (le_rfl : id z ≤ z)⟩ := rfl

private lemma realRayDescFun_eq (s : Cocone (sublevelFunctor (id : ℝ → ℝ))) {z r : ℝ}
    (hz : z ≤ r) :
    realRayDescFun s z = s.ι.app r ⟨z, hz⟩ :=
  (ConcreteCategory.congr_hom (s.w (homOfLE hz))
    (⟨z, (le_rfl : id z ≤ z)⟩ : {x : ℝ | id x ≤ z})).symm

private lemma continuous_realRayDescFun (s : Cocone (sublevelFunctor (id : ℝ → ℝ))) :
    Continuous (realRayDescFun s) := by
  refine continuous_def.mpr fun V hV ↦ ?_
  -- Step 1: Express `(realRayDescFun s) ⁻¹' V` as a union over open rays `(-∞, z₀ + 1)`, where
  -- `realRayDescFun s` factors continuously through stage `z₀ + 1`.
  have hcov : realRayDescFun s ⁻¹' V =
      ⋃ z₀ : ℝ, ((fun z : ℝ ↦
        s.ι.app (z₀ + 1) ⟨min z (z₀ + 1), min_le_right z (z₀ + 1)⟩) ⁻¹' V) ∩
          Set.Iio (z₀ + 1) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iio]
    refine ⟨fun hz ↦ ⟨z, ?_, lt_add_one z⟩, ?_⟩
    · have hsub : (⟨min z (z + 1), min_le_right z (z + 1)⟩ : {x : ℝ | id x ≤ z + 1}) =
          ⟨z, (lt_add_one z).le⟩ := Subtype.ext (min_eq_left (lt_add_one z).le)
      rw [hsub, ← realRayDescFun_eq s (lt_add_one z).le]
      exact hz
    · rintro ⟨z₀, hzV, hzlt⟩
      have hsub : (⟨min z (z₀ + 1), min_le_right z (z₀ + 1)⟩ : {x : ℝ | id x ≤ z₀ + 1}) =
          ⟨z, hzlt.le⟩ := Subtype.ext (min_eq_left hzlt.le)
      rw [hsub, ← realRayDescFun_eq s hzlt.le] at hzV
      exact hzV
  -- Step 2: Each member of the union is open as an intersection of open preimages.
  rw [hcov]
  refine isOpen_iUnion fun z₀ ↦ ?_
  have hg : Continuous (fun z : ℝ ↦
      s.ι.app (z₀ + 1) ⟨min z (z₀ + 1), min_le_right z (z₀ + 1)⟩) :=
    (s.ι.app (z₀ + 1)).hom.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)
  exact (hV.preimage hg).inter isOpen_Iio

/-- Explicit colimit witness showing that the Euclidean sublevel ray cocone
`TauCeti.sublevelCocone (id : ℝ → ℝ)` over `r ↦ (-∞, r]` is a colimit cocone in `TopCat`. -/
@[expose]
def isColimitRealSublevelCocone : IsColimit (sublevelCocone (id : ℝ → ℝ)) where
  desc s := _root_.TopCat.ofHom ⟨realRayDescFun s, by exact continuous_realRayDescFun s⟩
  fac s r := by
    ext x
    exact realRayDescFun_eq s x.2
  uniq s m hm := by
    ext z
    let z' : ℝ := z
    exact ConcreteCategory.congr_hom (hm z') ⟨z', (le_rfl : id z' ≤ z')⟩

/-- Evaluation of the mediating map `PaperLib.TopCat.isColimitRealSublevelCocone.desc s` at
`z : ℝ`. -/
@[grind =]
lemma isColimitRealSublevelCocone_desc_apply (s : Cocone (sublevelFunctor (id : ℝ → ℝ))) (z : ℝ) :
    isColimitRealSublevelCocone.desc s z = s.ι.app z ⟨z, (le_rfl : id z ≤ z)⟩ := rfl

/-- The Euclidean sublevel ray cocone `TauCeti.sublevelCocone (id : ℝ → ℝ)` is colimiting in
`TopCat`. -/
theorem nonempty_isColimit_realSublevelCocone :
    Nonempty (IsColimit (sublevelCocone (id : ℝ → ℝ))) :=
  ⟨isColimitRealSublevelCocone⟩

/-- Every transition map of `TauCeti.sublevelFunctor (id : ℝ → ℝ)` is a closed topological
embedding. -/
theorem isClosedEmbedding_realSublevelFunctor_map {r s : ℝ} (f : r ⟶ s) :
    Topology.IsClosedEmbedding ((sublevelFunctor (id : ℝ → ℝ)).map f) :=
  isClosedEmbedding_sublevelFunctor_map continuous_id f

/-- Every leg of `TauCeti.sublevelCocone (id : ℝ → ℝ)` is a closed topological embedding into `ℝ`.
-/
theorem isClosedEmbedding_realSublevelCocone_iota_app (r : ℝ) :
    Topology.IsClosedEmbedding ((sublevelCocone (id : ℝ → ℝ)).ι.app r) :=
  isClosedEmbedding_iota_app_of_isColimit
    (sublevelCocone (id : ℝ → ℝ)) isColimitRealSublevelCocone
    (fun _ _ f ↦ isClosedEmbedding_realSublevelFunctor_map f) r

/-- Constant-zero cocone over the Euclidean sublevel ray diagram `TauCeti.sublevelFunctor id` with
apex `TopCat.of ℝ` and legs sending every element of `(-∞, r]` to `(0 : ℝ)`. -/
@[expose]
def realConstZeroSublevelCocone : Cocone (sublevelFunctor (id : ℝ → ℝ)) where
  pt := _root_.TopCat.of ℝ
  ι :=
    { app _ := _root_.TopCat.ofHom ⟨fun _ ↦ (0 : ℝ), continuous_const⟩
      naturality _ _ _ := by ext; rfl }

/-- Apex object of `PaperLib.TopCat.realConstZeroSublevelCocone` is `TopCat.of ℝ`. -/
@[simp, grind =]
lemma realConstZeroSublevelCocone_pt :
    realConstZeroSublevelCocone.pt = _root_.TopCat.of ℝ := rfl

/-- Every leg of `PaperLib.TopCat.realConstZeroSublevelCocone` sends every point to `(0 : ℝ)`. -/
@[grind =]
lemma realConstZeroSublevelCocone_iota_app_apply (r : ℝ)
    (x : (sublevelFunctor (id : ℝ → ℝ)).obj r) :
    realConstZeroSublevelCocone.ι.app r x = (0 : ℝ) := rfl

/-- Negative colimit counterexample: `PaperLib.TopCat.realConstZeroSublevelCocone` is not a colimit
cocone in `TopCat`, since `Set.Ioi (0 : ℝ)` has empty (hence closed) preimage under every leg yet
is not closed in `ℝ`. -/
theorem not_nonempty_isColimit_realConstZeroSublevelCocone :
    ¬ Nonempty (IsColimit realConstZeroSublevelCocone) := by
  rintro ⟨hc⟩
  let U : Set realConstZeroSublevelCocone.pt := (Set.Ioi (0 : ℝ) : Set ℝ)
  have hclosedU : IsClosed U :=
    (_root_.TopCat.isClosed_iff_of_isColimit realConstZeroSublevelCocone hc U).mpr fun r ↦ by
      have hpre : realConstZeroSublevelCocone.ι.app r ⁻¹' U = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp hx)
      rw [hpre]
      exact isClosed_empty
  have hclosed : IsClosed (Set.Ioi (0 : ℝ)) := hclosedU
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_rfl
  rw [hclosed.closure_eq] at h0
  exact lt_irrefl (0 : ℝ) h0

/-- Negative one-criticality counterexample: `PaperLib.TopCat.realConstZeroSublevelCocone` is not
one-critical over `ℝ`, since `(1 : ℝ)` belongs to no leg range. -/
theorem not_isOneCritical_realConstZeroSublevelCocone :
    ¬ PaperLib.CategoryTheory.Limits.Cocone.IsOneCritical realConstZeroSublevelCocone := by
  intro hc
  obtain ⟨r₀, ⟨x, hx⟩, _⟩ :=
    (PaperLib.CategoryTheory.Limits.Cocone.isOneCritical_iff realConstZeroSublevelCocone).mp hc
      (1 : ℝ)
  have hx0 : (0 : ℝ) = 1 := hx
  exact zero_ne_one hx0

end SublevelCoconeAndRealRay

end TopCat

end PaperLib
