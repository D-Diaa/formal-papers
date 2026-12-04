/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Dimension.Product
public import PaperLib.Order.UpperLower.CompactPoset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Sigma

import PaperLib.Order.Dimension.Hiraguchi
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order

/-!
# Dushnik–Miller Order Dimension, Conjugate Orders, Standard Examples, and Width Bounds

This module develops the structural theory of Dushnik–Miller order dimension for arbitrary and
finite partially ordered sets under standard Lean axioms, building on the canonical order-dimension
and antichain-width infrastructure in `PaperLib.Order.Dimension` and
`PaperLib.Order.UpperLower.CompactPoset`:

- Bundled linear-extension realizers (`PaperLib.Order.Dimension.LinearExtensionRealizer`) with
  extensionality, reindexing, pullback along order embeddings, transport along order isomorphisms,
  duality, direct-product combination via lexicographic tie-breaking, and the canonical realizer of
  all linear extensions.
- Szpilrajn's separation and intersection theorems
  (`PaperLib.Order.Dimension.exists_linearExtension_separating`,
  `PaperLib.Order.Dimension.szpilrajn_partialOrder_intersectionOfLinear`).
- Poset order dimension in `ℕ∞` (`PaperLib.Order.Dimension.posetOrderDimension`), bridged to
  `Order.orderDim` and `Order.posetDim`, with characterizations of dimensions `0` and `1`,
  subposet monotonicity, isomorphism and duality invariance, general product subadditivity, and
  Kirby Baker's exact additivity for bounded orders.
- Exact dimensions of standard examples `Order.StandardExample n` and Boolean cubes `Fin n → Bool`,
  including an explicit order embedding `Order.StandardExample n ↪o (Fin n → Bool)` for `n ≥ 3`.
- Conjugate partial orders (`PaperLib.Order.Dimension.IsConjugateOrder`), the Dushnik–Miller
  characterization of arbitrary posets of dimension at most `2`, and the plane-embedding
  characterization into `ℝ × ℝ` for finite posets.
- Dilworth's antichain-width upper bound and Hiraguchi's half-cardinality upper bound, together
  with concrete dimension computations and sharpness examples.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Order.Dimension.LinearExtensionRealizer`: a bundled indexed family of linear extensions
  whose pointwise intersection recovers a partial order.
- `PaperLib.Order.Dimension.posetOrderDimension`: the Dushnik–Miller order dimension in `ℕ∞`.
- `PaperLib.Order.Dimension.standardExampleToBoolCube`: explicit order embedding
  `Order.StandardExample n ↪o (Fin n → Bool)` for `n ≥ 3`.
- `PaperLib.Order.Dimension.IsConjugateOrder`: transitive orientation of the incomparability graph
  of a partial order.
- `PaperLib.Order.Dimension.standardExampleTwoConjugateRel`,
  `PaperLib.Order.Dimension.standardExampleTwoToRealProd`: explicit conjugate order and planar
  order embedding for `Order.StandardExample 2`.

## Main results

- `PaperLib.Order.Dimension.exists_linearExtension_separating`,
  `PaperLib.Order.Dimension.szpilrajn_partialOrder_intersectionOfLinear`: Szpilrajn's linear
  extension separation and intersection theorems.
- `PaperLib.Order.Dimension.posetOrderDimension_eq_orderDim`,
  `PaperLib.Order.Dimension.posetOrderDimension_le_coe_iff`,
  `PaperLib.Order.Dimension.posetOrderDimension_prod_le`,
  `PaperLib.Order.Dimension.posetOrderDimension_prod_of_boundedOrder`: comparison with
  `Order.orderDim`, product subadditivity, and Kirby Baker's theorem for bounded orders.
- `PaperLib.Order.Dimension.dushnikMiller_standardExample_dim_eq_n`,
  `PaperLib.Order.Dimension.posetOrderDimension_boolCube`: exact dimensions of standard examples
  and Boolean cubes.
- `PaperLib.Order.Dimension.posetDimension_two_iff_comparabilityComplement`,
  `PaperLib.Order.Dimension.posetOrderDimension_le_two_iff_nonempty_orderEmbedding_real_prod`:
  Dushnik–Miller 2-dimensional and planar-embedding characterizations.
- `PaperLib.Order.Dimension.posetDimension_le_dilworthWidth`,
  `PaperLib.Order.Dimension.posetDimension_le_half_card`: Dilworth width and Hiraguchi
  half-cardinality bounds.

## References

* E. Szpilrajn, *Sur l'extension de l'ordre partiel* (1930), Fundamenta Mathematicae 16, 386–389,
  doi:10.4064/fm-16-1-386-389.
* B. Dushnik and E. W. Miller, *Partially ordered sets* (1941), American Journal of Mathematics
  63(3), 600–610, doi:10.2307/2371374.
* W. T. Trotter, *Combinatorics and Partially Ordered Sets: Dimension Theory* (1992), Johns Hopkins
  University Press, Baltimore, MD, Ch. 1–3, ISBN 0-8018-4425-8.

## Tags

order dimension, Dushnik-Miller dimension, realizer, Szpilrajn theorem, conjugate order,
standard example, Kirby Baker theorem, Dilworth width, Hiraguchi inequality
-/

public section

universe u v w z

open Order

namespace PaperLib.Order.Dimension

/-! ### Section 1: Bundled Linear-Extension Realizers -/

/-- A family of linear extensions of a partial order `P`, indexed by `ι`, whose pointwise
intersection recovers the order on `P`. -/
@[expose]
def LinearExtensionRealizer (P : Type u) [PartialOrder P] (ι : Type v) :
    Type (max u v) :=
  { L : ι → P → P → Prop // IsRealizer L }

namespace LinearExtensionRealizer

/-- The indexed family of binary relations underlying a `LinearExtensionRealizer`. -/
def rel {P : Type u} [PartialOrder P] {ι : Type v} (R : LinearExtensionRealizer P ι) :
    ι → P → P → Prop :=
  R.1

/-- Two linear-extension realizers are equal iff their relations agree pointwise. -/
@[ext]
theorem ext {P : Type u} [PartialOrder P] {ι : Type v}
    {R₁ R₂ : LinearExtensionRealizer P ι} (h : ∀ i x y, R₁.rel i x y ↔ R₂.rel i x y) :
    R₁ = R₂ := by
  apply Subtype.ext
  funext i x y
  exact propext (h i x y)

/-- Construct a `LinearExtensionRealizer` from a family of linear orders extending `≤` whose
intersection recovers `≤`. -/
def mk {P : Type u} [PartialOrder P] {ι : Type v} (rel : ι → P → P → Prop)
    (isLinear : ∀ i, IsLinearOrder P (rel i))
    (extends_le : ∀ i ⦃x y : P⦄, x ≤ y → rel i x y)
    (le_of_forall : ∀ ⦃x y : P⦄, (∀ i, rel i x y) → x ≤ y) :
    LinearExtensionRealizer P ι :=
  ⟨rel, IsRealizer.of_forall_isLinearOrder isLinear
    (fun _ _ ↦ ⟨fun h i ↦ extends_le i h, fun h ↦ le_of_forall h⟩)⟩

@[simp]
theorem mk_rel_apply {P : Type u} [PartialOrder P] {ι : Type v} (rel : ι → P → P → Prop)
    (isLinear : ∀ i, IsLinearOrder P (rel i))
    (extends_le : ∀ i ⦃x y : P⦄, x ≤ y → rel i x y)
    (le_of_forall : ∀ ⦃x y : P⦄, (∀ i, rel i x y) → x ≤ y) (i : ι) (x y : P) :
    (mk rel isLinear extends_le le_of_forall).rel i x y ↔ rel i x y := by rfl

/-- Each relation in a `LinearExtensionRealizer` is a linear order on `P`. -/
theorem isLinear {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) (i : ι) : IsLinearOrder P (R.rel i) :=
  R.2.isLinearOrder i

/-- Each relation in a `LinearExtensionRealizer` extends the partial order on `P`. -/
theorem extends_le {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) (i : ι) ⦃x y : P⦄ (h : x ≤ y) : R.rel i x y :=
  R.2.le_of_le i h

/-- The partial order is recovered as the intersection of the family. -/
theorem le_of_forall {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) ⦃x y : P⦄ (h : ∀ i, R.rel i x y) : x ≤ y :=
  R.2.le_iff.mpr h

/-- A realizer characterizes `x ≤ y` as holding in every linear extension of the family. -/
theorem le_iff_forall_rel {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) {x y : P} :
    x ≤ y ↔ ∀ i, R.rel i x y :=
  ⟨fun h i ↦ R.extends_le i h, fun h ↦ R.le_of_forall h⟩

/-- Every `LinearExtensionRealizer` yields an `Order.IsRealizer` witness. -/
theorem toIsRealizer {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) : IsRealizer R.rel :=
  R.2

/-- Construct a `LinearExtensionRealizer` from an `Order.IsRealizer` proof. -/
def ofIsRealizer {P : Type u} [PartialOrder P] {ι : Type v}
    {L : ι → P → P → Prop} (hL : IsRealizer L) :
    LinearExtensionRealizer P ι :=
  ⟨L, hL⟩

/-- The underlying relation family of `ofIsRealizer hL` is `L`. -/
theorem ofIsRealizer_rel {P : Type u} [PartialOrder P] {ι : Type v}
    {L : ι → P → P → Prop} (hL : IsRealizer L) :
    (ofIsRealizer hL).rel = L := by rfl

@[simp]
theorem ofIsRealizer_rel_apply {P : Type u} [PartialOrder P] {ι : Type v}
    {L : ι → P → P → Prop} (hL : IsRealizer L) (i : ι) (x y : P) :
    (ofIsRealizer hL).rel i x y ↔ L i x y := by rfl

/-- Bridge characterization between `Order.IsRealizer` and `LinearExtensionRealizer`. -/
theorem isRealizer_iff {P : Type u} [PartialOrder P] {ι : Type v}
    {L : ι → P → P → Prop} :
    IsRealizer L ↔ ∃ R : LinearExtensionRealizer P ι, R.rel = L :=
  ⟨fun h ↦ ⟨ofIsRealizer h, ofIsRealizer_rel h⟩, fun ⟨R, hR⟩ ↦ hR ▸ R.toIsRealizer⟩

/-- Existence of a `LinearExtensionRealizer` is equivalent to existence of an `Order.IsRealizer`. -/
theorem nonempty_iff_exists_isRealizer {P : Type u} [PartialOrder P] {ι : Type v} :
    Nonempty (LinearExtensionRealizer P ι) ↔ ∃ L : ι → P → P → Prop, IsRealizer L :=
  ⟨fun ⟨R⟩ ↦ ⟨R.rel, R.toIsRealizer⟩, fun ⟨_, hL⟩ ↦ ⟨ofIsRealizer hL⟩⟩

/-- Reindex a linear-extension realizer along an equivalence of index types. -/
def reindex {P : Type u} [PartialOrder P] {ι : Type v} {ι' : Type w}
    (R : LinearExtensionRealizer P ι) (e : ι' ≃ ι) :
    LinearExtensionRealizer P ι' :=
  ofIsRealizer (R.toIsRealizer.comp_equiv e)

@[simp]
theorem reindex_rel_apply {P : Type u} [PartialOrder P] {ι : Type v} {ι' : Type w}
    (R : LinearExtensionRealizer P ι) (e : ι' ≃ ι) (i : ι') (x y : P) :
    (R.reindex e).rel i x y ↔ R.rel (e i) x y := Iff.rfl

@[simp]
theorem reindex_refl {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) :
    R.reindex (Equiv.refl ι) = R := by
  ext i x y
  rfl

/-- Reindexing along a composition of equivalences composes contravariantly. -/
theorem reindex_trans {P : Type u} [PartialOrder P] {ι : Type v} {ι' : Type w} {ι'' : Type z}
    (R : LinearExtensionRealizer P ι) (e₁ : ι' ≃ ι) (e₂ : ι'' ≃ ι') :
    (R.reindex e₁).reindex e₂ = R.reindex (e₂.trans e₁) := by
  ext i x y
  rfl

/-- Pull back a linear-extension realizer along an order embedding `P ↪o Q`. -/
def comap {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q] {ι : Type v}
    (R : LinearExtensionRealizer Q ι) (f : P ↪o Q) :
    LinearExtensionRealizer P ι :=
  ofIsRealizer (R.toIsRealizer.comap f)

@[simp]
theorem comap_rel_apply {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q] {ι : Type v}
    (R : LinearExtensionRealizer Q ι) (f : P ↪o Q) (i : ι) (x y : P) :
    (R.comap f).rel i x y ↔ R.rel i (f x) (f y) := Iff.rfl

@[simp]
theorem comap_id {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) :
    R.comap (RelEmbedding.refl (· ≤ ·)) = R := by
  ext i x y
  rfl

/-- Pulling back a realizer along composed order embeddings composes contravariantly. -/
theorem comap_comp {P : Type u} {Q : Type w} {T : Type z}
    [PartialOrder P] [PartialOrder Q] [PartialOrder T] {ι : Type v}
    (R : LinearExtensionRealizer T ι) (f : P ↪o Q) (g : Q ↪o T) :
    (R.comap g).comap f = R.comap (f.trans g) := by
  ext i x y
  rfl

/-- Transport a linear-extension realizer forward along an order isomorphism `P ≃o Q`. -/
def mapOrderIso {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q] {ι : Type v}
    (R : LinearExtensionRealizer P ι) (e : P ≃o Q) :
    LinearExtensionRealizer Q ι :=
  ofIsRealizer (R.toIsRealizer.map_orderIso e)

@[simp]
theorem mapOrderIso_rel_apply {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {ι : Type v} (R : LinearExtensionRealizer P ι) (e : P ≃o Q) (i : ι) (x y : Q) :
    (R.mapOrderIso e).rel i x y ↔ R.rel i (e.symm x) (e.symm y) := Iff.rfl

@[simp]
theorem mapOrderIso_refl {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) :
    R.mapOrderIso (OrderIso.refl P) = R := by
  ext i x y
  rfl

/-- The dual realizer on `Pᵒᵈ`, reversing every linear extension in the family. -/
def dual {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) :
    LinearExtensionRealizer Pᵒᵈ ι :=
  ofIsRealizer R.toIsRealizer.dual

@[simp]
theorem dual_rel_apply {P : Type u} [PartialOrder P] {ι : Type v}
    (R : LinearExtensionRealizer P ι) (i : ι) (x y : Pᵒᵈ) :
    R.dual.rel i x y ↔ R.rel i (OrderDual.ofDual y) (OrderDual.ofDual x) := Iff.rfl

private def lexRel {P : Type u} {Q : Type w}
    (R₁ : P → P → Prop) (R₂ : Q → Q → Prop) (x y : P × Q) : Prop :=
  (x.1 ≠ y.1 ∧ R₁ x.1 y.1) ∨ (x.1 = y.1 ∧ R₂ x.2 y.2)

private lemma isLinearOrder_lexRel {P : Type u} {Q : Type w}
    {R₁ : P → P → Prop} {R₂ : Q → Q → Prop}
    (h₁ : IsLinearOrder P R₁) (h₂ : IsLinearOrder Q R₂) :
    IsLinearOrder (P × Q) (lexRel R₁ R₂) := by
  have : Std.Refl R₁ := h₁.toIsPreorder.toRefl
  have : IsTrans P R₁ := h₁.toIsPreorder.toIsTrans
  have : Std.Antisymm R₁ := h₁.toIsPartialOrder.toAntisymm
  have : Std.Total R₁ := h₁.toTotal
  have : Std.Refl R₂ := h₂.toIsPreorder.toRefl
  have : IsTrans Q R₂ := h₂.toIsPreorder.toIsTrans
  have : Std.Antisymm R₂ := h₂.toIsPartialOrder.toAntisymm
  have : Std.Total R₂ := h₂.toTotal
  refine
    { refl := fun x ↦ Or.inr ⟨rfl, refl x.2⟩
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with ⟨hne₁, hxy₁⟩ | ⟨heq₁, hxy₂⟩ <;>
        rcases hyz with ⟨hne₂, hyz₁⟩ | ⟨heq₂, hyz₂⟩
        · by_cases hxz : x.1 = z.1
          · exfalso
            exact hne₁ (antisymm hxy₁ (hxz ▸ hyz₁))
          · exact Or.inl ⟨hxz, _root_.trans hxy₁ hyz₁⟩
        · exact Or.inl ⟨heq₂ ▸ hne₁, heq₂ ▸ hxy₁⟩
        · exact Or.inl ⟨heq₁.symm ▸ hne₂, heq₁.symm ▸ hyz₁⟩
        · exact Or.inr ⟨heq₁.trans heq₂, _root_.trans hxy₂ hyz₂⟩
      antisymm := fun x y hxy hyx ↦ by
        rcases hxy with ⟨hne₁, hxy₁⟩ | ⟨heq₁, hxy₂⟩
        · rcases hyx with ⟨_, hyx₁⟩ | ⟨heq₂, _⟩
          · exact (hne₁ (antisymm hxy₁ hyx₁)).elim
          · exact (hne₁ heq₂.symm).elim
        · rcases hyx with ⟨hne₂, _⟩ | ⟨_, hyx₂⟩
          · exact (hne₂ heq₁.symm).elim
          · exact Prod.ext heq₁ (antisymm hxy₂ hyx₂)
      total := fun x y ↦ by
        by_cases h : x.1 = y.1
        · rcases total_of R₂ x.2 y.2 with h₂' | h₂'
          · exact Or.inl (Or.inr ⟨h, h₂'⟩)
          · exact Or.inr (Or.inr ⟨h.symm, h₂'⟩)
        · rcases total_of R₁ x.1 y.1 with h₁' | h₁'
          · exact Or.inl (Or.inl ⟨h, h₁'⟩)
          · exact Or.inr (Or.inl ⟨Ne.symm h, h₁'⟩) }

private lemma lexRel_of_le {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {R₁ : P → P → Prop} {R₂ : Q → Q → Prop}
    (h₁ : ∀ a b : P, a ≤ b → R₁ a b) (h₂ : ∀ a b : Q, a ≤ b → R₂ a b)
    {x y : P × Q} (hxy : x ≤ y) : lexRel R₁ R₂ x y := by
  by_cases h : x.1 = y.1
  · exact Or.inr ⟨h, h₂ _ _ hxy.2⟩
  · exact Or.inl ⟨h, h₁ _ _ hxy.1⟩

private lemma lexRel_fst {P : Type u} {Q : Type w}
    {R₁ : P → P → Prop} {R₂ : Q → Q → Prop} (h₁ : IsLinearOrder P R₁)
    {x y : P × Q} (h : lexRel R₁ R₂ x y) : R₁ x.1 y.1 := by
  have : Std.Refl R₁ := h₁.toIsPreorder.toRefl
  rcases h with ⟨_, h₁'⟩ | ⟨heq, _⟩
  · exact h₁'
  · rw [heq]
    exact refl _

/-- Combine realizers of `P` (indexed by `ι`) and `Q` (indexed by `κ`) into a realizer of the
direct product `P × Q` indexed by `ι ⊕ κ`, using lexicographic tie-breaking with fixed linear
extensions of `Q` and `P`. Works uniformly even when `ι` or `κ` is empty. -/
noncomputable def prod {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {ι : Type v} {κ : Type z}
    (RP : LinearExtensionRealizer P ι) (RQ : LinearExtensionRealizer Q κ) :
    LinearExtensionRealizer (P × Q) (ι ⊕ κ) := by
  let LP₀ := (exists_linearExtension P).choose
  let hLP₀ := (exists_linearExtension P).choose_spec
  let LQ₀ := (exists_linearExtension Q).choose
  let hLQ₀ := (exists_linearExtension Q).choose_spec
  refine LinearExtensionRealizer.mk
    (fun k x y ↦ match k with
      | Sum.inl i => lexRel (RP.rel i) LQ₀ x y
      | Sum.inr j => lexRel (RQ.rel j) LP₀ (Prod.swap x) (Prod.swap y))
    (fun k ↦ by
      cases k with
      | inl i => exact isLinearOrder_lexRel (RP.isLinear i) hLQ₀.1
      | inr j =>
        have hlin := isLinearOrder_lexRel (RQ.isLinear j) hLP₀.1
        exact
          { refl := fun x ↦ hlin.toIsPreorder.toRefl.refl (Prod.swap x)
            trans := fun _ _ _ h₁ h₂ ↦ hlin.toIsPreorder.toIsTrans.trans _ _ _ h₁ h₂
            antisymm := fun _ _ h₁ h₂ ↦
              Prod.swap_injective (hlin.toIsPartialOrder.toAntisymm.antisymm _ _ h₁ h₂)
            total := fun x y ↦ hlin.toTotal.total (Prod.swap x) (Prod.swap y) })
    (fun k x y hxy ↦ by
      cases k with
      | inl i =>
        exact lexRel_of_le (fun _ _ h ↦ RP.extends_le i h) (fun _ _ h ↦ hLQ₀.2 _ _ h) hxy
      | inr j =>
        exact lexRel_of_le (fun _ _ h ↦ RQ.extends_le j h) (fun _ _ h ↦ hLP₀.2 _ _ h)
          ⟨hxy.2, hxy.1⟩)
    (fun x y h ↦ by
      constructor
      · exact RP.le_of_forall fun i ↦ lexRel_fst (RP.isLinear i) (h (Sum.inl i))
      · exact RQ.le_of_forall fun j ↦ lexRel_fst (RQ.isLinear j) (h (Sum.inr j)))

/-- On pairs with distinct first coordinates, the `Sum.inl i` component of `RP.prod RQ` agrees
with `RP.rel i` on the first coordinate. -/
theorem prod_rel_inl_of_ne {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {ι : Type v} {κ : Type z}
    (RP : LinearExtensionRealizer P ι) (RQ : LinearExtensionRealizer Q κ)
    (i : ι) {x y : P × Q} (h : x.1 ≠ y.1) :
    (RP.prod RQ).rel (Sum.inl i) x y ↔ RP.rel i x.1 y.1 := by
  change lexRel (RP.rel i) _ x y ↔ RP.rel i x.1 y.1
  simp [lexRel, h]

/-- On pairs with distinct second coordinates, the `Sum.inr j` component of `RP.prod RQ` agrees
with `RQ.rel j` on the second coordinate. -/
theorem prod_rel_inr_of_ne {P : Type u} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {ι : Type v} {κ : Type z}
    (RP : LinearExtensionRealizer P ι) (RQ : LinearExtensionRealizer Q κ)
    (j : κ) {x y : P × Q} (h : x.2 ≠ y.2) :
    (RP.prod RQ).rel (Sum.inr j) x y ↔ RQ.rel j x.2 y.2 := by
  change lexRel (RQ.rel j) _ (Prod.swap x) (Prod.swap y) ↔ RQ.rel j x.2 y.2
  simp [lexRel, h]

/-- The canonical realizer of `P` consisting of all linear extensions of `P`. -/
def allLinearExtensions (P : Type u) [PartialOrder P] :
    LinearExtensionRealizer P {L : P → P → Prop // IsLinearOrder P L ∧ (· ≤ ·) ≤ L} :=
  ofIsRealizer (isRealizer_linearExtensions P)

@[simp]
theorem allLinearExtensions_rel_apply {P : Type u} [PartialOrder P]
    (L : {L : P → P → Prop // IsLinearOrder P L ∧ (· ≤ ·) ≤ L}) (x y : P) :
    (allLinearExtensions P).rel L x y ↔ L.1 x y := Iff.rfl

instance instInhabitedAllLinearExtensions (P : Type u) [PartialOrder P] :
    Inhabited (LinearExtensionRealizer P {L : P → P → Prop // IsLinearOrder P L ∧ (· ≤ ·) ≤ L}) :=
  ⟨allLinearExtensions P⟩

end LinearExtensionRealizer

/-! ### Section 2: Szpilrajn's Linear-Extension Theorem -/

/-- Whenever `¬ a ≤ b` in a partial order `P`, there exists a linear extension `L` of `P`
reversing the pair, i.e., `L b a` and `¬ L a b`. -/
theorem exists_linearExtension_separating {P : Type u} [PartialOrder P] {a b : P}
    (hab : ¬ a ≤ b) :
    ∃ L : P → P → Prop, IsLinearOrder P L ∧ (∀ x y : P, x ≤ y → L x y) ∧ L b a ∧ ¬ L a b := by
  have : IsPartialOrder P (singlePairExtension a b) :=
    isPartialOrder_singlePairExtension hab
  obtain ⟨L, hLlin, hLext⟩ := extend_partialOrder (singlePairExtension a b)
  have hLle : ∀ x y : P, x ≤ y → L x y := fun x y hxy ↦
    hLext _ _ (le_singlePairExtension a b x y hxy)
  have hba : L b a := hLext _ _ (singlePairExtension_swap hab).1
  have hnab : ¬ L a b := by
    intro hLab
    have : Std.Antisymm L := hLlin.toIsPartialOrder.toAntisymm
    have heq : a = b := antisymm hLab hba
    exact hab (heq ▸ le_rfl)
  exact ⟨L, hLlin, hLle, hba, hnab⟩

/-- **Szpilrajn's Theorem**: every partial order is the intersection of all its linear
extensions. -/
theorem szpilrajn_partialOrder_intersectionOfLinear {P : Type u} [PartialOrder P] (x y : P) :
    x ≤ y ↔
      ∀ (L : P → P → Prop), IsLinearOrder P L → (∀ a b : P, a ≤ b → L a b) → L x y := by
  constructor
  · intro hxy L _ hL
    exact hL x y hxy
  · intro hall
    by_contra hnot
    obtain ⟨L, hlin, hext, _, hnotL⟩ := exists_linearExtension_separating hnot
    exact hnotL (hall L hlin hext)

/-! ### Section 3: Dushnik–Miller Poset Order Dimension -/

/-- The Dushnik–Miller order dimension of a partial order `P`, taking values in `ℕ∞`: the
infimum of natural numbers `d` for which `P` admits a `Fin d`-indexed `LinearExtensionRealizer`. -/
noncomputable def posetOrderDimension (P : Type u) [PartialOrder P] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : Nonempty (LinearExtensionRealizer P (Fin d))), (d : ℕ∞)

/-- `posetOrderDimension` agrees identically with `Order.orderDim`. -/
theorem posetOrderDimension_eq_orderDim (P : Type u) [PartialOrder P] :
    posetOrderDimension P = orderDim P := by
  apply le_antisymm
  · rw [orderDim_def]
    refine le_iInf fun ⟨d, hd⟩ ↦ ?_
    have hne : Nonempty (LinearExtensionRealizer P (Fin d)) :=
      LinearExtensionRealizer.nonempty_iff_exists_isRealizer.mpr
        (hasChainProductEmbedding_iff_exists_isRealizer.mp hd)
    exact iInf₂_le d hne
  · dsimp only [posetOrderDimension]
    refine le_iInf fun d ↦ le_iInf fun hne ↦ ?_
    exact orderDim_le_coe_iff_exists_isRealizer.mpr
      (LinearExtensionRealizer.nonempty_iff_exists_isRealizer.mp hne)

/-- `posetOrderDimension P ≤ d` holds if and only if `P` admits a `Fin d`-indexed realizer. -/
theorem posetOrderDimension_le_coe_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    posetOrderDimension P ≤ d ↔ Nonempty (LinearExtensionRealizer P (Fin d)) := by
  rw [posetOrderDimension_eq_orderDim, orderDim_le_coe_iff_exists_isRealizer,
    LinearExtensionRealizer.nonempty_iff_exists_isRealizer]

/-- For finite posets, `posetOrderDimension` agrees with the `ℕ`-valued `Order.posetDim`. -/
theorem posetOrderDimension_eq_posetDim (P : Type u) [PartialOrder P] [Finite P] :
    posetOrderDimension P = (posetDim P : ℕ∞) := by
  rw [posetOrderDimension_eq_orderDim, coe_posetDim_eq_orderDim]

/-- A partial order has order dimension `0` if and only if it is a subsingleton. -/
theorem posetOrderDimension_eq_zero_iff (P : Type u) [PartialOrder P] :
    posetOrderDimension P = 0 ↔ Subsingleton P := by
  rw [posetOrderDimension_eq_orderDim, orderDim_eq_zero_iff]

/-- A partial order has order dimension at most `1` if and only if its order is total. -/
theorem posetOrderDimension_le_one_iff (P : Type u) [PartialOrder P] :
    posetOrderDimension P ≤ 1 ↔ Std.Total (α := P) (· ≤ ·) := by
  rw [posetOrderDimension_eq_orderDim, orderDim_le_one_iff]

/-- A partial order has order dimension `1` if and only if it is nontrivial and totally ordered. -/
theorem posetOrderDimension_eq_one_iff (P : Type u) [PartialOrder P] :
    posetOrderDimension P = 1 ↔ Nontrivial P ∧ Std.Total (α := P) (· ≤ ·) := by
  rw [posetOrderDimension_eq_orderDim, orderDim_eq_one_iff]

/-- Induced-subposet monotonicity along any order embedding `P ↪o Q`. -/
theorem posetOrderDimension_le_of_orderEmbedding {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) :
    posetOrderDimension P ≤ posetOrderDimension Q := by
  rw [posetOrderDimension_eq_orderDim, posetOrderDimension_eq_orderDim]
  exact f.orderDim_le

/-- Monotonicity for induced subposets `S : Set P`. -/
theorem posetOrderDimension_subtype_le {P : Type u} [PartialOrder P] (S : Set P) :
    posetOrderDimension S ≤ posetOrderDimension P :=
  posetOrderDimension_le_of_orderEmbedding (OrderEmbedding.subtype (· ∈ S))

/-- Order dimension is invariant under order isomorphism. -/
theorem posetOrderDimension_congr {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    posetOrderDimension P = posetOrderDimension Q := by
  rw [posetOrderDimension_eq_orderDim, posetOrderDimension_eq_orderDim]
  exact e.orderDim_eq

/-- Order dimension is invariant under order duality. -/
@[simp]
theorem posetOrderDimension_orderDual (P : Type u) [PartialOrder P] :
    posetOrderDimension Pᵒᵈ = posetOrderDimension P := by
  rw [posetOrderDimension_eq_orderDim, posetOrderDimension_eq_orderDim]
  exact orderDim_orderDual P

/-- Product subadditivity for arbitrary (possibly infinite) partial orders:
`dim(P × Q) ≤ dim(P) + dim(Q)`. -/
theorem posetOrderDimension_prod_le (P : Type u) (Q : Type v)
    [PartialOrder P] [PartialOrder Q] :
    posetOrderDimension (P × Q) ≤ posetOrderDimension P + posetOrderDimension Q := by
  cases hP : posetOrderDimension P with
  | top => simp
  | coe a =>
    cases hQ : posetOrderDimension Q with
    | top => simp
    | coe b =>
      obtain ⟨RP⟩ := posetOrderDimension_le_coe_iff.mp hP.le
      obtain ⟨RQ⟩ := posetOrderDimension_le_coe_iff.mp hQ.le
      have hPQ : Nonempty (LinearExtensionRealizer (P × Q) (Fin (a + b))) :=
        ⟨(RP.prod RQ).reindex finSumFinEquiv.symm⟩
      have hle : posetOrderDimension (P × Q) ≤ ((a + b : ℕ) : ℕ∞) :=
        posetOrderDimension_le_coe_iff.mpr hPQ
      simpa [Nat.cast_add] using hle

/-- The direct product of two partial orders of finite order dimension has finite order
dimension. -/
theorem posetOrderDimension_prod_lt_top {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q]
    (hP : posetOrderDimension P < ⊤) (hQ : posetOrderDimension Q < ⊤) :
    posetOrderDimension (P × Q) < ⊤ :=
  lt_of_le_of_lt (posetOrderDimension_prod_le P Q) (WithTop.add_lt_top.mpr ⟨hP, hQ⟩)

private lemma exists_finset_le_posetDim_of_lt_orderDim {P : Type u} [PartialOrder P] {m : ℕ}
    (hm : (m : ℕ∞) < orderDim P) :
    ∃ s : Finset P, m + 1 ≤ posetDim s := by
  have hnot : ¬ orderDim P ≤ m := not_le.mpr hm
  rw [orderDim_le_coe_iff_forall_finset] at hnot
  push Not at hnot
  exact hnot

private lemma exists_bounded_superset_finset {P : Type u} [PartialOrder P] [BoundedOrder P]
    (s : Finset P) :
    ∃ s' : Finset P, Nonempty (s ↪o s') ∧ (∃ b : s', IsBot b) ∧ (∃ t : s', IsTop t) := by
  classical
  refine ⟨insert ⊥ (insert ⊤ s), ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩, ?_⟩, Iff.rfl⟩⟩
    intro _ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · exact ⟨⟨⊥, Finset.mem_insert_self ⊥ _⟩, fun _ ↦ bot_le⟩
  · exact ⟨⟨⊤, Finset.mem_insert_of_mem (Finset.mem_insert_self ⊤ _)⟩, fun _ ↦ le_top⟩

private lemma finset_prod_bounded_le_orderDim {P : Type u} {Q : Type v}
    [PartialOrder P] [BoundedOrder P] [PartialOrder Q] [BoundedOrder Q]
    (s : Finset P) (t : Finset Q) :
    (posetDim s : ℕ∞) + (posetDim t : ℕ∞) ≤ orderDim (P × Q) := by
  obtain ⟨s', ⟨embS⟩, hbS, htS⟩ := exists_bounded_superset_finset s
  obtain ⟨t', ⟨embT⟩, hbT, htT⟩ := exists_bounded_superset_finset t
  let embProd : (s' × t') ↪o (P × Q) :=
    ⟨⟨fun p ↦ (p.1.1, p.2.1), fun _ _ h ↦
        Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩,
      Iff.rfl⟩
  have hprod : posetDim (s' × t') = posetDim s' + posetDim t' :=
    posetDim_prod_of_exists_isBot_isTop hbS htS hbT htT
  have h1 : posetDim s + posetDim t ≤ posetDim (s' × t') := by
    rw [hprod]
    have hS : posetDim s ≤ posetDim s' := embS.posetDim_le
    have hT : posetDim t ≤ posetDim t' := embT.posetDim_le
    bound
  calc
    (posetDim s : ℕ∞) + (posetDim t : ℕ∞)
      = ((posetDim s + posetDim t : ℕ) : ℕ∞) := by norm_cast
    _ ≤ (posetDim (s' × t') : ℕ∞) := by exact_mod_cast h1
    _ = orderDim (s' × t') := coe_posetDim_eq_orderDim _
    _ ≤ orderDim (P × Q) := embProd.orderDim_le

private lemma orderDim_ne_top_of_forall_finset_posetDim_le {P : Type u} [PartialOrder P] {k : ℕ}
    (h : ∀ s : Finset P, posetDim s ≤ k) : orderDim P ≠ ⊤ := by
  intro htop
  obtain ⟨s, hs⟩ := exists_finset_le_posetDim_of_lt_orderDim
    (P := P) (m := k) (by rw [htop]; exact ENat.natCast_lt_top k)
  have hsk := h s
  omega

private lemma exists_finset_ge_of_orderDim_eq_coe {P : Type u} [PartialOrder P] {a : ℕ}
    (ha : orderDim P = a) : ∃ s : Finset P, a ≤ posetDim s := by
  cases a with
  | zero => exact ⟨∅, Nat.zero_le _⟩
  | succ a' =>
    have hlt : (a' : ℕ∞) < orderDim P := by
      rw [ha]
      exact_mod_cast Nat.lt_succ_self a'
    exact exists_finset_le_posetDim_of_lt_orderDim hlt

/-- **Kirby Baker's Theorem**: for any bounded partial orders `P` and `Q` (finite or infinite),
`dim(P × Q) = dim(P) + dim(Q)`. -/
theorem posetOrderDimension_prod_of_boundedOrder (P : Type u) (Q : Type v)
    [PartialOrder P] [BoundedOrder P] [PartialOrder Q] [BoundedOrder Q] :
    posetOrderDimension (P × Q) = posetOrderDimension P + posetOrderDimension Q := by
  apply le_antisymm (posetOrderDimension_prod_le P Q)
  rw [posetOrderDimension_eq_orderDim, posetOrderDimension_eq_orderDim,
    posetOrderDimension_eq_orderDim]
  cases hPQ : orderDim (P × Q) with
  | top => exact le_top
  | coe k =>
    -- Step 1: deduce finiteness of `orderDim P` and `orderDim Q` from the finite-subset bound.
    have hP_ne_top : orderDim P ≠ ⊤ :=
      orderDim_ne_top_of_forall_finset_posetDim_le (k := k) fun s ↦ by
        have hbound := finset_prod_bounded_le_orderDim s (∅ : Finset Q)
        rw [hPQ] at hbound
        have h1 : (posetDim s : ℕ∞) ≤ (k : ℕ∞) := le_trans le_self_add hbound
        exact_mod_cast h1
    have hQ_ne_top : orderDim Q ≠ ⊤ :=
      orderDim_ne_top_of_forall_finset_posetDim_le (k := k) fun t ↦ by
        have hbound := finset_prod_bounded_le_orderDim (∅ : Finset P) t
        rw [hPQ] at hbound
        have h1 : (posetDim t : ℕ∞) ≤ (k : ℕ∞) := le_trans le_add_self hbound
        exact_mod_cast h1
    -- Step 2: attain `orderDim P` and `orderDim Q` on finite subsets and apply finite Kirby Baker.
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hP_ne_top
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hQ_ne_top
    rw [← ha, ← hb]
    obtain ⟨s, hs⟩ := exists_finset_ge_of_orderDim_eq_coe ha.symm
    obtain ⟨t, ht⟩ := exists_finset_ge_of_orderDim_eq_coe hb.symm
    have hbound := finset_prod_bounded_le_orderDim s t
    rw [hPQ] at hbound
    calc
      (a : ℕ∞) + (b : ℕ∞)
        ≤ (posetDim s : ℕ∞) + (posetDim t : ℕ∞) :=
          add_le_add (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht)
      _ ≤ (k : ℕ∞) := hbound

/-! ### Section 4: Standard Examples and Boolean Cubes -/

/-- **Dushnik–Miller Standard Example Theorem**: for every `n ≥ 2`, the standard example `S_n`
has order dimension exactly `n`. -/
theorem dushnikMiller_standardExample_dim_eq_n {n : ℕ} (hn : 2 ≤ n) :
    posetOrderDimension (StandardExample n) = (n : ℕ∞) := by
  rw [posetOrderDimension_eq_posetDim, posetDim_standardExample hn]

/-- Boundary case `n = 0`: the empty standard example `S_0` has order dimension `0`. -/
theorem posetOrderDimension_standardExample_zero :
    posetOrderDimension (StandardExample 0) = 0 := by
  rw [posetOrderDimension_eq_posetDim, posetDim_standardExample_zero]
  rfl

/-- Boundary case `n = 1`: the `2`-element antichain `S_1` has order dimension `2`. -/
theorem posetOrderDimension_standardExample_one :
    posetOrderDimension (StandardExample 1) = 2 := by
  rw [posetOrderDimension_eq_posetDim, posetDim_standardExample_one]
  rfl

private lemma exists_ne_pair_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have h1 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have h2 : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

/-- Explicit order embedding of the standard example `S_n` into the Boolean cube `Fin n → Bool`
for `n ≥ 3`, sending `atom i` to the singleton indicator `{i}` and `coatom i` to the
co-singleton indicator `Fin n \ {i}`. -/
def standardExampleToBoolCube {n : ℕ} (hn : 3 ≤ n) :
    StandardExample n ↪o (Fin n → Bool) :=
  OrderEmbedding.ofMapLEIff
    (fun x k ↦ if x.upper then decide (k ≠ x.idx) else decide (k = x.idx))
    (fun x y ↦ by
      rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp only [StandardExample.atom_le_atom_iff, StandardExample.upper_atom,
          StandardExample.idx_atom, Bool.false_eq_true, ↓reduceIte, Pi.le_def]
        constructor
        · intro h
          by_contra hij
          have hi : true ≤ false := by simpa [hij] using h i
          exact absurd hi (by decide)
        · rintro rfl k
          exact le_rfl
      · simp only [StandardExample.atom_le_coatom_iff, StandardExample.upper_atom,
          StandardExample.idx_atom, StandardExample.upper_coatom,
          StandardExample.idx_coatom, Bool.false_eq_true, ↓reduceIte, Pi.le_def]
        constructor
        · intro h hij
          subst hij
          have hi : true ≤ false := by simpa using h i
          exact absurd hi (by decide)
        · intro hij k
          by_cases hk : k = i
          · subst hk
            simp [hij]
          · simp [hk]
      · simp only [StandardExample.not_coatom_le_atom, StandardExample.upper_coatom,
          StandardExample.idx_coatom, StandardExample.upper_atom,
          StandardExample.idx_atom, Bool.false_eq_true, ↓reduceIte, Pi.le_def, iff_false]
        intro h
        obtain ⟨k, hki, hkj⟩ := exists_ne_pair_of_three_le hn i j
        have hk : true ≤ false := by simpa [hki, hkj] using h k
        exact absurd hk (by decide)
      · simp only [StandardExample.coatom_le_coatom_iff, StandardExample.upper_coatom,
          StandardExample.idx_coatom, ↓reduceIte, Pi.le_def]
        constructor
        · intro h
          by_contra hij
          have hj : true ≤ false := by simpa [Ne.symm hij] using h j
          exact absurd hj (by decide)
        · rintro rfl k
          exact le_rfl)

@[simp]
theorem standardExampleToBoolCube_atom {n : ℕ} (hn : 3 ≤ n) (i k : Fin n) :
    standardExampleToBoolCube hn (StandardExample.atom i) k = decide (k = i) := by
  dsimp [standardExampleToBoolCube]
  rfl

@[simp]
theorem standardExampleToBoolCube_coatom {n : ℕ} (hn : 3 ≤ n) (i k : Fin n) :
    standardExampleToBoolCube hn (StandardExample.coatom i) k = decide (k ≠ i) := by
  dsimp [standardExampleToBoolCube]
  rfl

/-- The Boolean cube `Fin n → Bool` has order dimension `n` for every `n ≥ 1`. For `n ≥ 3`,
the lower bound follows directly from `standardExampleToBoolCube` and
`dushnikMiller_standardExample_dim_eq_n`. -/
theorem posetOrderDimension_boolCube {n : ℕ} (hn : 1 ≤ n) :
    posetOrderDimension (Fin n → Bool) = (n : ℕ∞) := by
  have hupper : posetOrderDimension (Fin n → Bool) ≤ (n : ℕ∞) := by
    rw [posetOrderDimension_eq_posetDim, posetDim_pi_bool]
  apply le_antisymm hupper
  by_cases h3 : 3 ≤ n
  · calc
      (n : ℕ∞) = posetOrderDimension (StandardExample n) :=
        (dushnikMiller_standardExample_dim_eq_n (by omega)).symm
      _ ≤ posetOrderDimension (Fin n → Bool) :=
        posetOrderDimension_le_of_orderEmbedding (standardExampleToBoolCube h3)
  · have hlt : n ≤ 2 := by omega
    interval_cases n
    · have hnt : Nontrivial (Fin 1 → Bool) :=
        ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
      have htot : Std.Total (α := Fin 1 → Bool) (· ≤ ·) :=
        ⟨fun f g ↦ by
          rcases total_of (· ≤ ·) (f 0) (g 0) with h | h
          · exact Or.inl fun i ↦ by fin_cases i; exact h
          · exact Or.inr fun i ↦ by fin_cases i; exact h⟩
      rw [(posetOrderDimension_eq_one_iff (Fin 1 → Bool)).mpr ⟨hnt, htot⟩]
      rfl
    · change (2 : ℕ∞) ≤ posetOrderDimension (Fin 2 → Bool)
      rw [posetOrderDimension_eq_orderDim, two_le_orderDim_iff]
      refine ⟨![true, false], ![false, true], ?_, ?_⟩
      · intro h
        have h0 : true ≤ false := h 0
        exact absurd h0 (by decide)
      · intro h
        have h1 : true ≤ false := h 1
        exact absurd h1 (by decide)

/-! ### Section 5: Conjugate Orders and Dushnik–Miller 2D Characterization -/

/-- A binary relation `R` on a partial order `P` is a **conjugate order** (transitive orientation
of the incomparability graph) of `P` if `R` is a partial order on `P` such that distinct elements
of `P` are comparable under `≤` if and only if they are incomparable under `R`. -/
def IsConjugateOrder (P : Type u) [PartialOrder P] (R : P → P → Prop) : Prop :=
  IsPartialOrder P R ∧
    ∀ x y : P, x ≠ y → ((x ≤ y ∨ y ≤ x) ↔ ¬ (R x y ∨ R y x))

/-- Characterization of `IsConjugateOrder` in terms of partial-order axioms and comparability
complementarity. -/
theorem isConjugateOrder_iff {P : Type u} [PartialOrder P] {R : P → P → Prop} :
    IsConjugateOrder P R ↔
      IsPartialOrder P R ∧
        ∀ x y : P, x ≠ y → ((x ≤ y ∨ y ≤ x) ↔ ¬ (R x y ∨ R y x)) := Iff.rfl

namespace IsConjugateOrder

/-- A conjugate order `R` is in particular a partial order on `P`. -/
theorem isPartialOrder {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) : IsPartialOrder P R :=
  hR.1

/-- Distinct elements are comparable in `P` iff they are incomparable in a conjugate order `R`. -/
theorem comparable_iff_not_rel {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) {x y : P} (hne : x ≠ y) :
    (x ≤ y ∨ y ≤ x) ↔ ¬ (R x y ∨ R y x) :=
  hR.2 x y hne

/-- Distinct elements are incomparable in `P` iff they are comparable in a conjugate order `R`. -/
theorem incomparable_iff_rel {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) {x y : P} (hne : x ≠ y) :
    (¬ x ≤ y ∧ ¬ y ≤ x) ↔ (R x y ∨ R y x) := by
  have h := hR.comparable_iff_not_rel hne
  tauto

/-- Distinct elements with `x ≤ y` are incomparable under any conjugate order `R`. -/
theorem not_rel_of_le {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) {x y : P} (hne : x ≠ y) (hxy : x ≤ y) :
    ¬ R x y ∧ ¬ R y x := by
  have h := (hR.comparable_iff_not_rel hne).mp (Or.inl hxy)
  tauto

/-- Distinct elements related by a conjugate order `R` are incomparable in `P`. -/
theorem not_le_of_rel {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) {x y : P} (hne : x ≠ y) (hxy : R x y) :
    ¬ x ≤ y ∧ ¬ y ≤ x :=
  (hR.incomparable_iff_rel hne).mpr (Or.inl hxy)

/-- Reversing a conjugate order yields another conjugate order on the same partial order `P`. -/
theorem symm {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) :
    IsConjugateOrder P (fun x y ↦ R y x) := by
  have : Std.Refl R := hR.1.toIsPreorder.toRefl
  have : IsTrans P R := hR.1.toIsPreorder.toIsTrans
  have : Std.Antisymm R := hR.1.toAntisymm
  refine ⟨{ refl := fun x ↦ refl x
            trans := fun _ _ _ h₁ h₂ ↦ _root_.trans h₂ h₁
            antisymm := fun _ _ h₁ h₂ ↦ antisymm h₂ h₁ }, fun x y hne ↦ ?_⟩
  simpa [or_comm] using hR.2 x y hne

/-- A conjugate order of `P` induces a conjugate order of the order dual `Pᵒᵈ`. -/
theorem dual {P : Type u} [PartialOrder P] {R : P → P → Prop}
    (hR : IsConjugateOrder P R) :
    IsConjugateOrder Pᵒᵈ (fun x y ↦ R (OrderDual.ofDual x) (OrderDual.ofDual y)) := by
  have : Std.Refl R := hR.1.toIsPreorder.toRefl
  have : IsTrans P R := hR.1.toIsPreorder.toIsTrans
  have : Std.Antisymm R := hR.1.toAntisymm
  refine ⟨{ refl := fun x ↦ refl (OrderDual.ofDual x)
            trans := fun _ _ _ h₁ h₂ ↦ _root_.trans h₁ h₂
            antisymm := fun _ _ h₁ h₂ ↦ OrderDual.ofDual.injective (antisymm h₁ h₂) },
    fun x y hne ↦ ?_⟩
  have hne' : OrderDual.ofDual x ≠ OrderDual.ofDual y := fun h ↦
    hne (OrderDual.ofDual.injective h)
  simpa [or_comm] using hR.2 (OrderDual.ofDual x) (OrderDual.ofDual y) hne'

/-- Pulling back a conjugate order along an order embedding `f : P ↪o Q` yields a conjugate order
on `P`. -/
theorem comap {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {R : Q → Q → Prop} (hR : IsConjugateOrder Q R) (f : P ↪o Q) :
    IsConjugateOrder P (fun x y ↦ R (f x) (f y)) := by
  have : Std.Refl R := hR.1.toIsPreorder.toRefl
  have : IsTrans Q R := hR.1.toIsPreorder.toIsTrans
  have : Std.Antisymm R := hR.1.toAntisymm
  refine ⟨{ refl := fun x ↦ refl (f x)
            trans := fun _ _ _ h₁ h₂ ↦ _root_.trans h₁ h₂
            antisymm := fun _ _ h₁ h₂ ↦ f.injective (antisymm h₁ h₂) }, fun x y hne ↦ ?_⟩
  have hne' : f x ≠ f y := fun h ↦ hne (f.injective h)
  simpa [f.le_iff_le] using hR.2 (f x) (f y) hne'

/-- On any totally ordered partial order `P`, equality `Eq` is a conjugate order. -/
theorem eq_of_total {P : Type u} [PartialOrder P] (htot : Std.Total (α := P) (· ≤ ·)) :
    IsConjugateOrder P Eq := by
  refine ⟨{ refl := fun _ ↦ rfl
            trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
            antisymm := fun _ _ h₁ _ ↦ h₁ }, fun x y hne ↦ ?_⟩
  simp [htot.total x y, hne, hne.symm]

end IsConjugateOrder

private lemma isLinearOrder_union_conjugate {P : Type u} [PartialOrder P]
    {R : P → P → Prop} (hR : IsConjugateOrder P R) :
    IsLinearOrder P (fun x y ↦ x ≤ y ∨ R x y) := by
  have : Std.Refl R := hR.1.toIsPreorder.toRefl
  have : IsTrans P R := hR.1.toIsPreorder.toIsTrans
  have : Std.Antisymm R := hR.1.toAntisymm
  refine
    { refl := fun x ↦ Or.inl le_rfl
      trans := fun x y z hxy hyz ↦ by
        by_cases hxy_eq : x = y
        · rwa [hxy_eq]
        by_cases hyz_eq : y = z
        · rwa [← hyz_eq]
        by_cases hxz_eq : x = z
        · exact Or.inl hxz_eq.le
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (by order)
        · by_contra hnot
          have hnot_le : ¬ x ≤ z := fun h ↦ hnot (Or.inl h)
          have hnot_R : ¬ R x z := fun h ↦ hnot (Or.inr h)
          by_cases hzx : z ≤ x
          · exact (hR.not_le_of_rel hyz_eq hyz).2 (by order)
          · have hcomp := (hR.incomparable_iff_rel hxz_eq).mp ⟨hnot_le, hzx⟩
            have hRzx : R z x := hcomp.resolve_left hnot_R
            have hRyx : R y x := _root_.trans hyz hRzx
            exact (hR.not_rel_of_le hxy_eq hxy).2 hRyx
        · by_contra hnot
          have hnot_le : ¬ x ≤ z := fun h ↦ hnot (Or.inl h)
          have hnot_R : ¬ R x z := fun h ↦ hnot (Or.inr h)
          by_cases hzx : z ≤ x
          · exact (hR.not_le_of_rel hxy_eq hxy).2 (by order)
          · have hcomp := (hR.incomparable_iff_rel hxz_eq).mp ⟨hnot_le, hzx⟩
            have hRzx : R z x := hcomp.resolve_left hnot_R
            have hRzy : R z y := _root_.trans hRzx hxy
            exact (hR.not_rel_of_le hyz_eq hyz).2 hRzy
        · exact Or.inr (_root_.trans hxy hyz)
      antisymm := fun x y hxy hyx ↦ by
        by_contra hne
        rcases hxy with hxy | hxy <;> rcases hyx with hyx | hyx
        · order
        · exact (hR.not_rel_of_le hne hxy).2 hyx
        · exact (hR.not_le_of_rel hne hxy).2 hyx
        · exact hne (antisymm hxy hyx)
      total := fun x y ↦ by
        by_cases hne : x = y
        · exact Or.inl (Or.inl hne.le)
        · by_cases hcomp : x ≤ y ∨ y ≤ x
          · rcases hcomp with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
          · have hRcomp : R x y ∨ R y x := by
              have h := hR.comparable_iff_not_rel hne
              tauto
            rcases hRcomp with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h) }

/-- **Dushnik–Miller 2-Dimensional Characterization**: an arbitrary (not necessarily finite)
partial order `P` has order dimension at most `2` if and only if it admits a conjugate partial
order `R` (a transitive orientation of its incomparability graph). -/
theorem posetDimension_two_iff_comparabilityComplement (P : Type u) [PartialOrder P] :
    posetOrderDimension P ≤ 2 ↔ ∃ R : P → P → Prop, IsConjugateOrder P R := by
  constructor
  · -- Step 1: from a `Fin 2`-realizer `(L₀, L₁)`, form the conjugate order `L₀ ∩ L₁ᵒᵖ`.
    intro hdim
    have hle : posetOrderDimension P ≤ ((2 : ℕ) : ℕ∞) := hdim
    obtain ⟨L⟩ := posetOrderDimension_le_coe_iff.mp hle
    let L₀ := L.rel 0
    let L₁ := L.rel 1
    have hL₀ : IsLinearOrder P L₀ := L.isLinear 0
    have hL₁ : IsLinearOrder P L₁ := L.isLinear 1
    have : Std.Refl L₀ := hL₀.toIsPreorder.toRefl
    have : IsTrans P L₀ := hL₀.toIsPreorder.toIsTrans
    have : Std.Antisymm L₀ := hL₀.toIsPartialOrder.toAntisymm
    have : Std.Total L₀ := hL₀.toTotal
    have : Std.Refl L₁ := hL₁.toIsPreorder.toRefl
    have : IsTrans P L₁ := hL₁.toIsPreorder.toIsTrans
    have : Std.Antisymm L₁ := hL₁.toIsPartialOrder.toAntisymm
    have : Std.Total L₁ := hL₁.toTotal
    refine ⟨fun x y ↦ L₀ x y ∧ L₁ y x, ?_, ?_⟩
    · exact
        { refl := fun x ↦ ⟨refl x, refl x⟩
          trans := fun _ _ _ h₁ h₂ ↦ ⟨_root_.trans h₁.1 h₂.1, _root_.trans h₂.2 h₁.2⟩
          antisymm := fun _ _ h₁ h₂ ↦ antisymm h₁.1 h₂.1 }
    · intro x y hne
      constructor
      · intro hcomp hR
        rcases hcomp with hxy | hyx
        · have h₀ : L₀ x y := L.extends_le 0 hxy
          have h₁ : L₁ x y := L.extends_le 1 hxy
          rcases hR with ⟨_, h₁'⟩ | ⟨h₀', _⟩
          · exact hne (antisymm h₁ h₁')
          · exact hne (antisymm h₀ h₀')
        · have h₀ : L₀ y x := L.extends_le 0 hyx
          have h₁ : L₁ y x := L.extends_le 1 hyx
          rcases hR with ⟨h₀', _⟩ | ⟨_, h₁'⟩
          · exact hne (antisymm h₀' h₀)
          · exact hne (antisymm h₁' h₁)
      · intro hnotR
        rcases total_of L₀ x y with h₀ | h₀
        · have hnot₁ : ¬ L₁ y x := fun h₁' ↦ hnotR (Or.inl ⟨h₀, h₁'⟩)
          have h₁ : L₁ x y := (total_of L₁ x y).resolve_right hnot₁
          refine Or.inl (L.le_of_forall fun i ↦ ?_)
          fin_cases i
          · exact h₀
          · exact h₁
        · have hnot₁ : ¬ L₁ x y := fun h₁' ↦ hnotR (Or.inr ⟨h₀, h₁'⟩)
          have h₁ : L₁ y x := (total_of L₁ y x).resolve_right hnot₁
          refine Or.inr (L.le_of_forall fun i ↦ ?_)
          fin_cases i
          · exact h₀
          · exact h₁
  · -- Step 2: from a conjugate order `R`, build the 2-realizer `(≤ ∪ R, ≤ ∪ Rᵒᵖ)`.
    rintro ⟨R, hR⟩
    have : Std.Antisymm R := hR.1.toAntisymm
    have hL₀ : IsLinearOrder P (fun x y ↦ x ≤ y ∨ R x y) :=
      isLinearOrder_union_conjugate hR
    have hL₁ : IsLinearOrder P (fun x y ↦ x ≤ y ∨ R y x) :=
      isLinearOrder_union_conjugate hR.symm
    let rel : Fin 2 → P → P → Prop := fun i x y ↦
      if i = 0 then x ≤ y ∨ R x y else x ≤ y ∨ R y x
    have hreal : LinearExtensionRealizer P (Fin 2) :=
      LinearExtensionRealizer.mk rel
        (fun i ↦ by
          fin_cases i
          · simpa [rel] using hL₀
          · simpa [rel] using hL₁)
        (fun i x y hxy ↦ by
          fin_cases i <;> exact Or.inl hxy)
        (fun x y hall ↦ by
          have h0 : x ≤ y ∨ R x y := by simpa [rel] using hall 0
          have h1 : x ≤ y ∨ R y x := by simpa [rel] using hall 1
          rcases h0 with h | hRxy
          · exact h
          · rcases h1 with h | hRyx
            · exact h
            · exact (antisymm hRxy hRyx).le)
    exact posetOrderDimension_le_coe_iff.mpr ⟨hreal⟩

/-- The coordinatewise real plane `ℝ × ℝ` has order dimension `2`. -/
theorem posetOrderDimension_real_prod :
    posetOrderDimension (ℝ × ℝ) = 2 := by
  have hR : posetOrderDimension ℝ ≤ 1 :=
    (posetOrderDimension_le_one_iff ℝ).mpr ⟨le_total⟩
  have hupper : posetOrderDimension (ℝ × ℝ) ≤ 2 := by
    calc
      posetOrderDimension (ℝ × ℝ) ≤ posetOrderDimension ℝ + posetOrderDimension ℝ :=
        posetOrderDimension_prod_le ℝ ℝ
      _ ≤ 1 + 1 := add_le_add hR hR
      _ = 2 := rfl
  have hlower : 2 ≤ posetOrderDimension (ℝ × ℝ) := by
    rw [posetOrderDimension_eq_orderDim, two_le_orderDim_iff]
    refine ⟨((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ)), ?_, ?_⟩
    · intro h
      linarith [h.2]
    · intro h
      linarith [h.1]
  exact le_antisymm hupper hlower

/-- **Plane-Embedding Characterization**: a finite partial order `P` has order dimension at most
`2` if and only if `P` admits an order embedding into the coordinatewise real plane `ℝ × ℝ`. -/
theorem posetOrderDimension_le_two_iff_nonempty_orderEmbedding_real_prod
    (P : Type u) [PartialOrder P] [Finite P] :
    posetOrderDimension P ≤ 2 ↔ Nonempty (P ↪o (ℝ × ℝ)) := by
  constructor
  · intro hdim
    have hnat : posetDim P ≤ 2 := by
      rw [posetOrderDimension_eq_posetDim] at hdim
      exact_mod_cast hdim
    obtain ⟨f⟩ := posetDim_le_iff_nonempty_orderEmbedding_nat.mp hnat
    let g : (Fin 2 → ℕ) ↪o (ℝ × ℝ) :=
      OrderEmbedding.ofMapLEIff
        (fun v ↦ ((v 0 : ℝ), (v 1 : ℝ)))
        (fun u v ↦ by
          simp only [Prod.mk_le_mk, Nat.cast_le, Pi.le_def, Fin.forall_fin_two])
    exact ⟨f.trans g⟩
  · rintro ⟨f⟩
    calc
      posetOrderDimension P ≤ posetOrderDimension (ℝ × ℝ) :=
        posetOrderDimension_le_of_orderEmbedding f
      _ = 2 := posetOrderDimension_real_prod

/-! ### Section 6: Dilworth Width Bound and Hiraguchi Half-Cardinality Bound -/

/-- **Dilworth's Width Bound**: the order dimension of any finite partial order is at most its
antichain width. -/
theorem posetDimension_le_dilworthWidth (P : Type*) [PartialOrder P] [Fintype P] :
    posetOrderDimension P ≤ (antichainWidth P : ℕ∞) := by
  rw [posetOrderDimension_eq_posetDim]
  exact_mod_cast posetDim_le_antichainWidth P

/-- **Hiraguchi's Inequality**: every finite partial order of cardinality at least `4` has order
dimension at most `⌊|P| / 2⌋`. -/
theorem posetDimension_le_half_card (P : Type*) [PartialOrder P] [Fintype P]
    (hcard : 4 ≤ Fintype.card P) :
    posetOrderDimension P ≤ ((Fintype.card P / 2 : ℕ) : ℕ∞) := by
  rw [posetOrderDimension_eq_posetDim]
  exact_mod_cast posetDim_le_half_card hcard

/-! ### Section 7: Concrete Computations and Sharpness Examples -/

/-- The singleton chain `Fin 1` has order dimension `0`. -/
theorem posetOrderDimension_fin_one :
    posetOrderDimension (Fin 1) = 0 := by
  rw [posetOrderDimension_eq_posetDim, posetDim_fin_one]
  rfl

/-- The `2`-element chain `Fin 2` has order dimension `1`. -/
theorem posetOrderDimension_fin_two :
    posetOrderDimension (Fin 2) = 1 := by
  rw [posetOrderDimension_eq_posetDim, posetDim_fin_two]
  rfl

/-- The standard example `S_2` has order dimension `2`. -/
theorem posetOrderDimension_standardExample_two :
    posetOrderDimension (StandardExample 2) = 2 :=
  dushnikMiller_standardExample_dim_eq_n (by omega)

/-- Explicit conjugate partial order on `Order.StandardExample 2`, orienting every pair between
the chain `{atom 0, coatom 1}` and the chain `{atom 1, coatom 0}` from the first chain to the
second. -/
def standardExampleTwoConjugateRel (x y : StandardExample 2) : Prop :=
  x = y ∨
    ((x = StandardExample.atom 0 ∨ x = StandardExample.coatom 1) ∧
     (y = StandardExample.atom 1 ∨ y = StandardExample.coatom 0))

/-- Pointwise characterization of `standardExampleTwoConjugateRel`. -/
theorem standardExampleTwoConjugateRel_iff {x y : StandardExample 2} :
    standardExampleTwoConjugateRel x y ↔
      x = y ∨
        ((x = StandardExample.atom 0 ∨ x = StandardExample.coatom 1) ∧
         (y = StandardExample.atom 1 ∨ y = StandardExample.coatom 0)) := Iff.rfl

/-- `standardExampleTwoConjugateRel` is an explicit conjugate order on `Order.StandardExample 2`. -/
theorem isConjugateOrder_standardExampleTwo :
    IsConjugateOrder (StandardExample 2) standardExampleTwoConjugateRel := by
  refine ⟨{ refl := fun _ ↦ Or.inl rfl
            trans := fun x y z hxy hyz ↦ by
              rcases hxy with rfl | ⟨hx, hy⟩
              · exact hyz
              · rcases hyz with rfl | ⟨hy', _⟩
                · exact Or.inr ⟨hx, hy⟩
                · exfalso
                  rcases hy with rfl | rfl <;> rcases hy' with h | h <;> simp at h
            antisymm := fun x y hxy hyx ↦ by
              rcases hxy with rfl | ⟨_, hy⟩
              · rfl
              · rcases hyx with rfl | ⟨hy', _⟩
                · rfl
                · exfalso
                  rcases hy with rfl | rfl <;> rcases hy' with h | h <;> simp at h },
    fun x y hne ↦ ?_⟩
  rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
  fin_cases i <;> fin_cases j <;>
  simp_all [standardExampleTwoConjugateRel_iff, StandardExample.atom_le_atom_iff,
    StandardExample.atom_le_coatom_iff, StandardExample.coatom_le_coatom_iff,
    StandardExample.not_coatom_le_atom, StandardExample.atom_ne_coatom,
    StandardExample.coatom_ne_atom]

/-- Explicit order embedding `Order.StandardExample 2 ↪o (ℝ × ℝ)` mapping `atom 0 ↦ (0, 2)`,
`coatom 1 ↦ (1, 3)`, `atom 1 ↦ (2, 0)`, and `coatom 0 ↦ (3, 1)`. -/
def standardExampleTwoToRealProd : StandardExample 2 ↪o (ℝ × ℝ) :=
  OrderEmbedding.ofMapLEIff
    (fun x ↦
      if x = StandardExample.atom 0 then ((0 : ℝ), (2 : ℝ))
      else if x = StandardExample.coatom 1 then ((1 : ℝ), (3 : ℝ))
      else if x = StandardExample.atom 1 then ((2 : ℝ), (0 : ℝ))
      else ((3 : ℝ), (1 : ℝ)))
    (fun x y ↦ by
      rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [StandardExample.atom_le_atom_iff, StandardExample.atom_le_coatom_iff,
        StandardExample.coatom_le_coatom_iff, StandardExample.not_coatom_le_atom,
        StandardExample.atom_ne_coatom, StandardExample.coatom_ne_atom,
        StandardExample.atom_inj, StandardExample.coatom_inj])

@[simp]
theorem standardExampleTwoToRealProd_atom_zero :
    standardExampleTwoToRealProd (StandardExample.atom 0) = ((0 : ℝ), (2 : ℝ)) := by
  simp [standardExampleTwoToRealProd]

@[simp]
theorem standardExampleTwoToRealProd_coatom_one :
    standardExampleTwoToRealProd (StandardExample.coatom 1) = ((1 : ℝ), (3 : ℝ)) := by
  simp [standardExampleTwoToRealProd, StandardExample.coatom_ne_atom]

@[simp]
theorem standardExampleTwoToRealProd_atom_one :
    standardExampleTwoToRealProd (StandardExample.atom 1) = ((2 : ℝ), (0 : ℝ)) := by
  simp [standardExampleTwoToRealProd, StandardExample.atom_inj,
    StandardExample.atom_ne_coatom]

@[simp]
theorem standardExampleTwoToRealProd_coatom_zero :
    standardExampleTwoToRealProd (StandardExample.coatom 0) = ((3 : ℝ), (1 : ℝ)) := by
  simp [standardExampleTwoToRealProd, StandardExample.coatom_ne_atom,
    StandardExample.coatom_inj]

/-- The standard example `S_3` has order dimension `3`. -/
theorem posetOrderDimension_standardExample_three :
    posetOrderDimension (StandardExample 3) = 3 :=
  dushnikMiller_standardExample_dim_eq_n (by omega)

/-- Sharpness for the 2D characterization: `Order.StandardExample 3` admits no conjugate
partial order. -/
theorem not_exists_isConjugateOrder_standardExample_three :
    ¬ ∃ R : StandardExample 3 → StandardExample 3 → Prop,
      IsConjugateOrder (StandardExample 3) R := by
  intro h
  have hle : posetOrderDimension (StandardExample 3) ≤ 2 :=
    (posetDimension_two_iff_comparabilityComplement (StandardExample 3)).mpr h
  rw [posetOrderDimension_standardExample_three] at hle
  norm_num at hle

/-- Sharpness for Dilworth's width bound: on the `3`-element antichain `Σ _ : Fin 3, PUnit`,
the order dimension is strictly smaller than the antichain width (`2 < 3`). -/
theorem posetOrderDimension_sigma_punit_three_lt_antichainWidth :
    posetOrderDimension (Σ _ : Fin 3, PUnit) <
      (antichainWidth (Σ _ : Fin 3, PUnit) : ℕ∞) := by
  rw [posetOrderDimension_eq_posetDim]
  exact_mod_cast posetDim_sigma_punit_three_lt_antichainWidth

-- Sanity checks on non-degenerate finite and infinite instances.
example : IsConjugateOrder (Fin 3) Eq :=
  IsConjugateOrder.eq_of_total ⟨le_total⟩

example : Nonempty (StandardExample 2 ↪o (ℝ × ℝ)) :=
  ⟨standardExampleTwoToRealProd⟩

end PaperLib.Order.Dimension
