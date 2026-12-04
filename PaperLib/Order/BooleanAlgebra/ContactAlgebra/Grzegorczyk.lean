module

public import PaperLib.Order.BooleanAlgebra.ContactAlgebra.Topological
public import PaperLib.Order.BooleanAlgebra.DeVriesAlgebra.Duality
public import PaperLib.SetTheory.Forcing.ChainCondition
public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.Separation.Concentric

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Grzegorczyk Contact Algebras, Grzegorczyk Points, and Concentric Spatial Duality

This module develops the representation and duality theory of **Grzegorczyk contact algebras**
(Grzegorczyk 1960; Roeper 1997; Düntsch–Winter 2005), connecting Grzegorczyk contact algebras
`(B, C)` and concentric topological spaces `X` (with spatial duality `X ≃ₜ GrzPoint (RegularOpen X)`
under the countable chain condition):

1. **Grzegorczyk representatives (`PaperLib.BooleanContactAlgebra.IsGRepresentative`)**: nonempty
   `⊥`-free chains under `wellInsideOfContact C` (`≪`) with no `≪`-minimum and the focal contact
   property, truncation `IsGRepresentative.trunc`, and `PaperLib.Order.PFilter.ofGRepresentative`.
2. **Grzegorczyk points (`PaperLib.BooleanContactAlgebra.IsGrzPoint`, `GrzPoint`)**: roundness,
   properness, Maltese-cross property, contact separation, De Vries end property
   (`IsGrzPoint.isDeVriesEnd`) without `(DV6)`, and the canonical embedding `GrzPoint.toDeVriesEnd`.
3. **Grzegorczyk contact algebras (`PaperLib.BooleanContactAlgebra.IsGrzegorczykContact`)**:
   axioms `(G1)` and `(G2)`, redundancy of join distributivity `(C4)`
   (`isContactRelation_of_G1_G2`), and redundancy of `(DV7)`
   (`exists_ne_bot_wellInside_of_isGrzegorczykContact`).
4. **Concentric space `GrzPoint C` & algebraic representation**: regular-open basis
   `GrzPoint.basicSet`, closure formula `GrzPoint.closure_basicSet_eq`, concentricity
   (`GrzPoint.instIsConcentricSpace`), dense De Vries embedding `GrzPoint.regularOpenEmbedding`, and
   complete-algebra isomorphism `GrzPoint.completeRegularOpenIso`.
5. **Concentric spaces, CCC transfer, and spatial duality**: canonical Grzegorczyk contact
   structures on `RegularOpen X` and `RegularCloseds X` for concentric spaces `X`, CCC transfer
   between `TopologicalSpace.HasSuslinProperty` and `Forcing.HasCCC`, mutual covering equivalence,
   spatial duality `PaperLib.TopologicalSpace.grzPointHomeomorph`, and witnesses on `ℝ`, `Bool²`.

## Main declarations

- `PaperLib.BooleanContactAlgebra.IsGRepresentative`,
  `PaperLib.BooleanContactAlgebra.IsGRepresentative.trunc`,
  `PaperLib.Order.PFilter.ofGRepresentative`, `PaperLib.Order.PFilter.mem_ofGRepresentative_iff`
- `PaperLib.BooleanContactAlgebra.IsGrzPoint`, `PaperLib.BooleanContactAlgebra.IsGrzPoint.isRound`,
  `PaperLib.BooleanContactAlgebra.IsGrzPoint.isProper`,
  `PaperLib.BooleanContactAlgebra.IsGrzPoint.maltese`,
  `PaperLib.BooleanContactAlgebra.IsGrzPoint.compl_mem_of_not_contact`,
  `PaperLib.BooleanContactAlgebra.IsGrzPoint.isDeVriesEnd`,
  `PaperLib.BooleanContactAlgebra.GrzPoint`, `PaperLib.BooleanContactAlgebra.GrzPoint.toDeVriesEnd`
- `PaperLib.BooleanContactAlgebra.IsGrzegorczykContact`,
  `PaperLib.BooleanContactAlgebra.isContactRelation_of_G1_G2`,
  `PaperLib.BooleanContactAlgebra.exists_ne_bot_wellInside_of_isGrzegorczykContact`
- `PaperLib.BooleanContactAlgebra.GrzPoint.basicSet`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.instTopologicalSpace`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.closure_basicSet_eq`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.isRegularOpen_basicSet`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.contact_iff_nonempty_inter_closure_basicSet`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.instIsConcentricSpace`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.regularOpenEmbedding`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.regularOpenEmbedding_isDense`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.contact_regularOpenEmbedding_iff`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.completeRegularOpenIso`
- `PaperLib.TopologicalSpace.RegularOpen.instIsGrzegorczykContact`,
  `PaperLib.TopologicalSpace.RegularCloseds.instIsGrzegorczykContact`,
  `PaperLib.Forcing.hasCCC_nonzero_of_hasSuslinProperty`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.hasSuslinProperty_of_hasCCC`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.ofGRepresentative_eq_iff_mutual_cover`,
  `PaperLib.TopologicalSpace.grzPointHomeomorph`,
  `PaperLib.BooleanContactAlgebra.GrzPoint.realHomeomorph`,
  `PaperLib.BooleanContactAlgebra.not_isGrzegorczykContact_maxContact_bool_prod`
-/

public section

/-! ### Grzegorczyk representatives and generated order filters -/

namespace PaperLib.BooleanContactAlgebra

section GRepresentative

variable {B : Type*} [BooleanAlgebra B]

/-- A subset `Q : Set B` is a **Grzegorczyk representative** (G-representative) with respect to a
binary relation `C : B → B → Prop` if:
1. `Q` is nonempty;
2. `⊥ ∉ Q`;
3. any two elements of `Q` are equal or comparable under `wellInsideOfContact C`;
4. every `u ∈ Q` dominates some `v ∈ Q` with `wellInsideOfContact C v u`;
5. any `x, y : B` meeting every `u ∈ Q` (`u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥`) satisfy `C x y`. -/
@[expose] def IsGRepresentative (C : B → B → Prop) (Q : Set B) : Prop :=
  Q.Nonempty ∧
  ⊥ ∉ Q ∧
  (∀ u ∈ Q, ∀ v ∈ Q, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u) ∧
  (∀ u ∈ Q, ∃ v ∈ Q, wellInsideOfContact C v u) ∧
  (∀ x y : B, (∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) → C x y)

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsGRepresentative`. -/
lemma isGRepresentative_def (C : B → B → Prop) (Q : Set B) :
    IsGRepresentative C Q = (Q.Nonempty ∧ ⊥ ∉ Q ∧
      (∀ u ∈ Q, ∀ v ∈ Q, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u) ∧
      (∀ u ∈ Q, ∃ v ∈ Q, wellInsideOfContact C v u) ∧
      (∀ x y : B, (∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) → C x y)) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsGRepresentative`. -/
@[grind =]
theorem isGRepresentative_iff {C : B → B → Prop} {Q : Set B} :
    IsGRepresentative C Q ↔ Q.Nonempty ∧ ⊥ ∉ Q ∧
      (∀ u ∈ Q, ∀ v ∈ Q, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u) ∧
      (∀ u ∈ Q, ∃ v ∈ Q, wellInsideOfContact C v u) ∧
      (∀ x y : B, (∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) → C x y) := Iff.rfl

/-- Every G-representative is nonempty. -/
lemma IsGRepresentative.nonempty {C : B → B → Prop} {Q : Set B}
    (hQ : IsGRepresentative C Q) : Q.Nonempty := hQ.1

/-- No G-representative contains `⊥`. -/
lemma IsGRepresentative.bot_notMem {C : B → B → Prop} {Q : Set B}
    (hQ : IsGRepresentative C Q) : ⊥ ∉ Q := hQ.2.1

/-- Any two members of a G-representative are equal or `≪`-comparable. -/
lemma IsGRepresentative.linear {C : B → B → Prop} {Q : Set B} (hQ : IsGRepresentative C Q) :
    ∀ u ∈ Q, ∀ v ∈ Q, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u := hQ.2.2.1

/-- Every member of a G-representative dominates a strictly smaller `≪`-member. -/
lemma IsGRepresentative.exists_wellInside {C : B → B → Prop} {Q : Set B}
    (hQ : IsGRepresentative C Q) : ∀ u ∈ Q, ∃ v ∈ Q, wellInsideOfContact C v u := hQ.2.2.2.1

/-- Focal property of a G-representative: elements meeting every member of `Q` are in contact. -/
lemma IsGRepresentative.contact_of_forall_inf_ne_bot {C : B → B → Prop} {Q : Set B}
    (hQ : IsGRepresentative C Q) :
    ∀ {x y : B}, (∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) → C x y := @hQ.2.2.2.2

/-- Every element of a G-representative is nonzero. -/
lemma IsGRepresentative.ne_bot {C : B → B → Prop} {Q : Set B} (hQ : IsGRepresentative C Q)
    {u : B} (hu : u ∈ Q) : u ≠ ⊥ := fun h ↦ hQ.bot_notMem (h ▸ hu)

/-- Under `[IsContactRelation C]`, any two elements of a G-representative are comparable under
`≤`. -/
lemma IsGRepresentative.le_total {C : B → B → Prop} [IsContactRelation C] {Q : Set B}
    (hQ : IsGRepresentative C Q) {u v : B} (hu : u ∈ Q) (hv : v ∈ Q) : u ≤ v ∨ v ≤ u := by
  rcases hQ.linear u hu v hv with rfl | huv | hvu
  · exact Or.inl le_rfl
  · exact Or.inl (le_of_wellInsideOfContact huv)
  · exact Or.inr (le_of_wellInsideOfContact hvu)

/-- Truncating a G-representative `Q` at any member `x ∈ Q` yields a G-representative
`{y ∈ Q | y ≤ x}`. -/
theorem IsGRepresentative.trunc {C : B → B → Prop} [IsContactRelation C] {Q : Set B}
    (hQ : IsGRepresentative C Q) {x : B} (hx : x ∈ Q) :
    IsGRepresentative C {y ∈ Q | y ≤ x} := by
  refine ⟨⟨x, hx, le_rfl⟩, fun hbot ↦ hQ.bot_notMem hbot.1,
    fun u hu v hv ↦ hQ.linear u hu.1 v hv.1, fun u hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨v, hvQ, hvu⟩ := hQ.exists_wellInside u hu.1
    exact ⟨v, ⟨hvQ, (le_of_wellInsideOfContact hvu).trans hu.2⟩, hvu⟩
  · refine hQ.contact_of_forall_inf_ne_bot fun w hwQ ↦ ?_
    rcases hQ.le_total hwQ hx with hwx | hxw
    · exact hab w ⟨hwQ, hwx⟩
    · obtain ⟨hxa, hxb⟩ := hab x ⟨hx, le_rfl⟩
      exact ⟨fun h ↦ hxa (le_bot_iff.mp (h ▸ inf_le_inf_right a hxw)),
        fun h ↦ hxb (le_bot_iff.mp (h ▸ inf_le_inf_right b hxw))⟩

end GRepresentative

end PaperLib.BooleanContactAlgebra

namespace PaperLib.Order.PFilter

section GRepresentativeFilter

variable {B : Type*} [BooleanAlgebra B]

/-- The upward-closed order filter `{y : B | ∃ x ∈ Q, x ≤ y}` generated by `Q`. -/
@[expose] def ofGRepresentative {C : B → B → Prop}
    [PaperLib.BooleanContactAlgebra.IsContactRelation C] {Q : Set B}
    (hQ : PaperLib.BooleanContactAlgebra.IsGRepresentative C Q) : _root_.Order.PFilter B :=
  _root_.Order.IsPFilter.toPFilter <| _root_.Order.IsPFilter.of_def
    (F := {y : B | ∃ x ∈ Q, x ≤ y})
    (let ⟨x, hx⟩ := hQ.nonempty; ⟨x, x, hx, le_rfl⟩)
    (fun y₁ ⟨x₁, hx₁, hx₁y₁⟩ y₂ ⟨x₂, hx₂, hx₂y₂⟩ ↦ (hQ.le_total hx₁ hx₂).elim
      (fun h12 ↦ ⟨y₁ ⊓ y₂, ⟨x₁, hx₁, le_inf hx₁y₁ (h12.trans hx₂y₂)⟩, inf_le_left, inf_le_right⟩)
      (fun h21 ↦ ⟨y₁ ⊓ y₂, ⟨x₂, hx₂, le_inf (h21.trans hx₁y₁) hx₂y₂⟩, inf_le_left, inf_le_right⟩))
    (fun hyz ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy.trans hyz⟩)

/-- Membership characterization for `PaperLib.Order.PFilter.ofGRepresentative`. -/
@[grind =]
theorem mem_ofGRepresentative_iff {C : B → B → Prop}
    [PaperLib.BooleanContactAlgebra.IsContactRelation C] {Q : Set B}
    (hQ : PaperLib.BooleanContactAlgebra.IsGRepresentative C Q) (y : B) :
    y ∈ ofGRepresentative hQ ↔ ∃ x ∈ Q, x ≤ y := Iff.rfl

/-- Underlying carrier set of `PaperLib.Order.PFilter.ofGRepresentative`. -/
lemma coe_ofGRepresentative {C : B → B → Prop}
    [PaperLib.BooleanContactAlgebra.IsContactRelation C] {Q : Set B}
    (hQ : PaperLib.BooleanContactAlgebra.IsGRepresentative C Q) :
    (ofGRepresentative hQ : Set B) = {y : B | ∃ x ∈ Q, x ≤ y} := rfl

end GRepresentativeFilter

end PaperLib.Order.PFilter

/-! ### Grzegorczyk points and De Vries ends -/

namespace PaperLib.BooleanContactAlgebra

section GrzPointPredicate

variable {B : Type*} [BooleanAlgebra B]

/-- An order filter `F : Order.PFilter B` is a **Grzegorczyk point** (G-point) with respect to
`C : B → B → Prop` if `F` is upward-generated by some Grzegorczyk representative `Q : Set B`. -/
@[expose] def IsGrzPoint (C : B → B → Prop) (F : _root_.Order.PFilter B) : Prop :=
  ∃ Q : Set B, IsGRepresentative C Q ∧ (F : Set B) = {y : B | ∃ x ∈ Q, x ≤ y}

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsGrzPoint`. -/
lemma isGrzPoint_def (C : B → B → Prop) (F : _root_.Order.PFilter B) :
    IsGrzPoint C F =
      (∃ Q : Set B, IsGRepresentative C Q ∧ (F : Set B) = {y : B | ∃ x ∈ Q, x ≤ y}) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsGrzPoint`. -/
@[grind =]
theorem isGrzPoint_iff {C : B → B → Prop} {F : _root_.Order.PFilter B} :
    IsGrzPoint C F ↔
      ∃ Q : Set B, IsGRepresentative C Q ∧ (F : Set B) = {y : B | ∃ x ∈ Q, x ≤ y} := Iff.rfl

/-- The order filter `PaperLib.Order.PFilter.ofGRepresentative hQ` is a Grzegorczyk point. -/
theorem isGrzPoint_ofGRepresentative {C : B → B → Prop} [IsContactRelation C]
    {Q : Set B} (hQ : IsGRepresentative C Q) :
    IsGrzPoint C (PaperLib.Order.PFilter.ofGRepresentative hQ) := ⟨Q, hQ, rfl⟩

/-- Every Grzegorczyk point is a round filter with respect to `wellInsideOfContact C`. -/
theorem IsGrzPoint.isRound {C : B → B → Prop} [IsContactRelation C]
    {F : _root_.Order.PFilter B} (hF : IsGrzPoint C F) :
    PaperLib.Order.PFilter.IsRound (wellInsideOfContact C) F := by
  rw [PaperLib.Order.PFilter.isRound_iff]
  obtain ⟨Q, hQ, hFQ⟩ := hF; intro y hy
  have hy' : ∃ x ∈ Q, x ≤ y := by rw [← SetLike.mem_coe, hFQ] at hy; exact hy
  obtain ⟨x, hxQ, hxy⟩ := hy'
  obtain ⟨v, hvQ, hvx⟩ := hQ.exists_wellInside x hxQ
  have hvF : v ∈ F := by rw [← SetLike.mem_coe, hFQ]; exact ⟨v, hvQ, le_rfl⟩
  exact ⟨v, hvF, wellInsideOfContact_mono le_rfl hvx hxy⟩

/-- Every Grzegorczyk point is a proper order filter (`⊥ ∉ F`). -/
theorem IsGrzPoint.isProper {C : B → B → Prop} {F : _root_.Order.PFilter B} (hF : IsGrzPoint C F) :
    F.IsProper := by
  obtain ⟨Q, hQ, hFQ⟩ := hF; rw [_root_.Order.PFilter.isProper_iff_bot_notMem]; intro hbot
  rw [← SetLike.mem_coe, hFQ] at hbot; obtain ⟨x, hxQ, hxbot⟩ := hbot
  exact hQ.bot_notMem (le_bot_iff.mp hxbot ▸ hxQ)

/-- Maltese-cross property for Grzegorczyk points: any two elements in contact with every member
of a G-point `F` are in contact with each other. -/
theorem IsGrzPoint.maltese {C : B → B → Prop} [IsContactRelation C]
    {F : _root_.Order.PFilter B} (hF : IsGrzPoint C F) :
    ∀ x y : B, (∀ z ∈ F, C z x) → (∀ z ∈ F, C z y) → C x y := by
  obtain ⟨Q, hQ, hFQ⟩ := hF; intro x y hx hy
  refine hQ.contact_of_forall_inf_ne_bot fun u huQ ↦ ?_
  obtain ⟨v, hvQ, hvu⟩ := hQ.exists_wellInside u huQ
  have hvF : v ∈ F := by rw [← SetLike.mem_coe, hFQ]; exact ⟨v, hvQ, le_rfl⟩
  rw [wellInsideOfContact_iff] at hvu
  exact ⟨fun hux ↦ hvu (contact_mono_right (hx v hvF)
      (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (inf_comm u x ▸ hux)))),
    fun huy ↦ hvu (contact_mono_right (hy v hvF)
      (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (inf_comm u y ▸ huy))))⟩

/-- Contact-separation property for Grzegorczyk points: if `¬ C x y`, then `xᶜ ∈ F ∨ yᶜ ∈ F`. -/
theorem IsGrzPoint.compl_mem_of_not_contact {C : B → B → Prop} [IsContactRelation C]
    {F : _root_.Order.PFilter B} (hF : IsGrzPoint C F) {x y : B} (hnc : ¬ C x y) :
    xᶜ ∈ F ∨ yᶜ ∈ F := by
  have hmem : ∀ w : B, wᶜ ∉ F → ∀ z ∈ F, C z w := by
    intro w hwc z hzF; by_contra hnz; rw [← compl_compl w] at hnz
    exact hwc (F.mem_of_le (le_of_wellInsideOfContact (wellInsideOfContact_iff.mpr hnz)) hzF)
  by_cases hxc : xᶜ ∈ F
  · exact Or.inl hxc
  · exact Or.inr (by_contra fun hyc ↦ hnc (hF.maltese x y (hmem x hxc) (hmem y hyc)))

/-- Every Grzegorczyk point is a De Vries end with respect to `wellInsideOfContact C`, without
requiring the dense interpolation axiom `(DV6)`. -/
theorem IsGrzPoint.isDeVriesEnd {C : B → B → Prop} [IsContactRelation C]
    {F : _root_.Order.PFilter B} (hF : IsGrzPoint C F) :
    PaperLib.Order.PFilter.IsDeVriesEnd (wellInsideOfContact C) F := by
  rw [PaperLib.Order.PFilter.isDeVriesEnd_iff]
  refine ⟨hF.isRound, hF.isProper, fun G hGround hGprop hFG ↦ le_antisymm hFG fun y hyG ↦ ?_⟩
  obtain ⟨x, hxG, hxy⟩ := PaperLib.Order.PFilter.isRound_iff.mp hGround y hyG
  rcases hF.compl_mem_of_not_contact (wellInsideOfContact_iff.mp hxy) with hxcF | hyccF
  · exact False.elim ((_root_.Order.PFilter.isProper_iff_bot_notMem.mp hGprop)
      ((inf_compl_eq_bot (a := x)) ▸ G.inf_mem hxG (hFG hxcF)))
  · simpa only [compl_compl] using hyccF

end GrzPointPredicate

/-- The bundled type of **Grzegorczyk points** (G-points) of `(B, C)`. -/
@[ext]
structure GrzPoint {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) where
  /-- The underlying order filter on `B`. -/
  toPFilter : _root_.Order.PFilter B
  /-- Proof that `toPFilter` is a Grzegorczyk point with respect to `C`. -/
  isGrzPoint : IsGrzPoint C toPFilter

namespace GrzPoint

section Core

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}

/-- `SetLike` instance viewing a `GrzPoint C` as a subset of `B`. -/
instance instSetLike : SetLike (GrzPoint C) B where
  coe G := G.toPFilter
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

variable (C) in
/-- Equivalence between `GrzPoint C` and `{F : Order.PFilter B // IsGrzPoint C F}`. -/
@[expose] def equivSubtype : GrzPoint C ≃ {F : _root_.Order.PFilter B // IsGrzPoint C F} where
  toFun G := ⟨G.toPFilter, G.isGrzPoint⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma mem_mk {F : _root_.Order.PFilter B} {hF : IsGrzPoint C F} {a : B} :
    a ∈ (⟨F, hF⟩ : GrzPoint C) ↔ a ∈ F := Iff.rfl

@[simp, grind =]
lemma mem_toPFilter {G : GrzPoint C} {a : B} : a ∈ G.toPFilter ↔ a ∈ G := Iff.rfl

/-- Construct a `GrzPoint C` from a Grzegorczyk representative `hQ : IsGRepresentative C Q`. -/
@[expose] def ofGRepresentative [IsContactRelation C] {Q : Set B} (hQ : IsGRepresentative C Q) :
    GrzPoint C := ⟨PaperLib.Order.PFilter.ofGRepresentative hQ, isGrzPoint_ofGRepresentative hQ⟩

@[simp, grind =]
lemma mem_ofGRepresentative [IsContactRelation C] {Q : Set B} (hQ : IsGRepresentative C Q)
    (y : B) : y ∈ ofGRepresentative hQ ↔ ∃ x ∈ Q, x ≤ y := Iff.rfl

/-- Every Grzegorczyk point is round with respect to `wellInsideOfContact C`. -/
theorem isRound [IsContactRelation C] (G : GrzPoint C) :
    PaperLib.Order.PFilter.IsRound (wellInsideOfContact C) G.toPFilter := G.isGrzPoint.isRound

/-- Every Grzegorczyk point is a proper order filter. -/
theorem isProper (G : GrzPoint C) : G.toPFilter.IsProper := G.isGrzPoint.isProper

/-- Every Grzegorczyk point is a De Vries end with respect to `wellInsideOfContact C`. -/
theorem isDeVriesEnd [IsContactRelation C] (G : GrzPoint C) :
    PaperLib.Order.PFilter.IsDeVriesEnd (wellInsideOfContact C) G.toPFilter :=
  G.isGrzPoint.isDeVriesEnd

/-- Maximality of Grzegorczyk points: if `G₁.toPFilter ≤ G₂.toPFilter`, then `G₁ = G₂`. -/
theorem eq_of_le [IsContactRelation C] {G₁ G₂ : GrzPoint C} (hle : G₁.toPFilter ≤ G₂.toPFilter) :
    G₁ = G₂ := GrzPoint.ext (G₁.isDeVriesEnd.eq_of_le G₂.isRound G₂.isProper hle)

/-- Upward closure of membership in a Grzegorczyk point. -/
lemma mem_of_le {G : GrzPoint C} {a b : B} (hab : a ≤ b) (ha : a ∈ G) :
    b ∈ G := G.toPFilter.mem_of_le hab ha

@[simp]
lemma bot_notMem (G : GrzPoint C) :
    (⊥ : B) ∉ G := _root_.Order.PFilter.isProper_iff_bot_notMem.mp G.isProper

@[simp]
lemma top_mem (G : GrzPoint C) : (⊤ : B) ∈ G := G.toPFilter.top_mem

lemma inf_mem {G : GrzPoint C} {a b : B} (ha : a ∈ G) (hb : b ∈ G) :
    a ⊓ b ∈ G := G.toPFilter.inf_mem ha hb

@[simp, grind =]
lemma inf_mem_iff {G : GrzPoint C} {a b : B} :
    a ⊓ b ∈ G ↔ a ∈ G ∧ b ∈ G := G.toPFilter.inf_mem_iff

/-- Contact separation for bundled Grzegorczyk points: `¬ C x y → xᶜ ∈ G ∨ yᶜ ∈ G`. -/
theorem compl_mem_of_not_contact [IsContactRelation C] (G : GrzPoint C) {x y : B}
    (hnc : ¬ C x y) : xᶜ ∈ G ∨ yᶜ ∈ G := G.isGrzPoint.compl_mem_of_not_contact hnc

/-- Prime-like property for bundled Grzegorczyk points:
`wellInsideOfContact C x y → xᶜ ∈ G ∨ y ∈ G`. -/
theorem wellInside_mem_or_compl_mem [IsContactRelation C] (G : GrzPoint C) {x y : B}
    (hxy : wellInsideOfContact C x y) : xᶜ ∈ G ∨ y ∈ G := by
  simpa only [compl_compl] using G.compl_mem_of_not_contact (wellInsideOfContact_iff.mp hxy)

/-- Maltese-cross property for bundled Grzegorczyk points. -/
theorem maltese [IsContactRelation C] (G : GrzPoint C) {x y : B}
    (hx : ∀ z ∈ G, C z x) (hy : ∀ z ∈ G, C z y) : C x y := G.isGrzPoint.maltese x y hx hy

variable (C) in
/-- Canonical embedding of Grzegorczyk points `GrzPoint C` into De Vries ends
`PaperLib.Order.DeVries.DeVriesEnd (wellInsideOfContact C)`. -/
@[expose] def toDeVriesEnd [IsContactRelation C] :
    GrzPoint C ↪ PaperLib.Order.DeVries.DeVriesEnd (wellInsideOfContact C) where
  toFun G := ⟨G.toPFilter, G.isDeVriesEnd⟩
  inj' _ _ h := GrzPoint.ext (congrArg PaperLib.Order.DeVries.DeVriesEnd.toPFilter h)

@[simp, grind =]
lemma toDeVriesEnd_apply [IsContactRelation C] (G : GrzPoint C) :
    toDeVriesEnd C G = ⟨G.toPFilter, G.isDeVriesEnd⟩ := rfl

end Core

end GrzPoint

/-! ### Grzegorczyk contact algebras and axiom redundancy -/

section GrzegorczykAxioms

/-- A contact relation `C` on a Boolean algebra `B` makes `(B, C)` a **Grzegorczyk contact
algebra** if it satisfies the two Grzegorczyk point-existence axioms:
- `(G1)` every nonzero element `x ≠ ⊥` belongs to at least one Grzegorczyk representative `Q`;
- `(G2)` every pair `x, y` in contact (`C x y`) admits a Grzegorczyk representative `Q` every
  member of which meets both `x` and `y` (`u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥`). -/
class IsGrzegorczykContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop
    extends IsContactRelation C where
  /-- `(G1)`: every nonzero element belongs to a Grzegorczyk representative. -/
  exists_gRepresentative_mem : ∀ ⦃x : B⦄, x ≠ ⊥ → ∃ Q : Set B, IsGRepresentative C Q ∧ x ∈ Q
  /-- `(G2)`: any two elements in contact admit a common focal Grzegorczyk representative. -/
  exists_gRepresentative_of_contact :
    ∀ ⦃x y : B⦄, C x y → ∃ Q : Set B, IsGRepresentative C Q ∧ ∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsGrzegorczykContact`. -/
lemma isGrzegorczykContact_def {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) :
    IsGrzegorczykContact C = (IsContactRelation C ∧
      (∀ ⦃x : B⦄, x ≠ ⊥ → ∃ Q : Set B, IsGRepresentative C Q ∧ x ∈ Q) ∧
      (∀ ⦃x y : B⦄, C x y →
        ∃ Q : Set B, IsGRepresentative C Q ∧ ∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥)) :=
  propext ⟨fun h ↦ ⟨h.toIsContactRelation, h.exists_gRepresentative_mem,
    h.exists_gRepresentative_of_contact⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsGrzegorczykContact`. -/
@[grind =]
theorem isGrzegorczykContact_iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} :
    IsGrzegorczykContact C ↔ IsContactRelation C ∧
      (∀ ⦃x : B⦄, x ≠ ⊥ → ∃ Q : Set B, IsGRepresentative C Q ∧ x ∈ Q) ∧
      (∀ ⦃x y : B⦄, C x y →
        ∃ Q : Set B, IsGRepresentative C Q ∧ ∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) := by
  rw [isGrzegorczykContact_def]

section Calculus

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsGrzegorczykContact C]

/-- `(G1)`: every nonzero element `x ≠ ⊥` belongs to a Grzegorczyk representative. -/
theorem exists_gRepresentative_mem {x : B} (hx : x ≠ ⊥) :
    ∃ Q : Set B, IsGRepresentative C Q ∧ x ∈ Q := IsGrzegorczykContact.exists_gRepresentative_mem hx

/-- `(G2)`: if `C x y`, there is a Grzegorczyk representative whose members all meet `x` and `y`. -/
theorem exists_gRepresentative_of_contact {x y : B} (hxy : C x y) :
    ∃ Q : Set B, IsGRepresentative C Q ∧ ∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥ :=
  IsGrzegorczykContact.exists_gRepresentative_of_contact hxy

/-- Every nonzero element `x ≠ ⊥` belongs to at least one Grzegorczyk point. -/
theorem exists_grzPoint_mem {x : B} (hx : x ≠ ⊥) : ∃ G : GrzPoint C, x ∈ G :=
  let ⟨_, hQ, hxQ⟩ := exists_gRepresentative_mem (C := C) hx
  ⟨GrzPoint.ofGRepresentative hQ, x, hxQ, le_rfl⟩

/-- If `C x y` in a Grzegorczyk contact algebra, there exists a Grzegorczyk point `G` every member
of which meets both `x` and `y`. -/
theorem exists_grzPoint_of_contact {x y : B} (hxy : C x y) :
    ∃ G : GrzPoint C, ∀ u ∈ G, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥ := by
  obtain ⟨Q, hQ, hQxy⟩ := exists_gRepresentative_of_contact hxy
  refine ⟨GrzPoint.ofGRepresentative hQ, fun u hu ↦ ?_⟩
  obtain ⟨q, hqQ, hqu⟩ := (GrzPoint.mem_ofGRepresentative hQ u).mp hu
  obtain ⟨hqx, hqy⟩ := hQxy q hqQ
  exact ⟨fun h ↦ hqx (le_bot_iff.mp (h ▸ inf_le_inf_right x hqu)),
    fun h ↦ hqy (le_bot_iff.mp (h ▸ inf_le_inf_right y hqu))⟩

/-- `GrzPoint C` is nonempty if and only if the Grzegorczyk contact algebra `B` is nontrivial. -/
theorem GrzPoint.nonempty_iff_nontrivial : Nonempty (GrzPoint C) ↔ Nontrivial B :=
  ⟨fun ⟨G⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ G.bot_notMem (h ▸ G.top_mem)⟩⟩,
   fun _ ↦ let ⟨G, _⟩ := exists_grzPoint_mem (C := C) (top_ne_bot (α := B)); ⟨G⟩⟩

end Calculus

section Redundancy

/-- **Redundancy of `(C4)`**: in any Boolean algebra `B` equipped with a binary relation `C`
satisfying `(C0)`–`(C3)` and Grzegorczyk's contact axiom `(G2)`, the join-distributivity axiom
`(C4)` (`C x (y ⊔ z) → C x y ∨ C x z`) holds automatically, yielding `IsContactRelation C`. -/
theorem isContactRelation_of_G1_G2 {B : Type*} [BooleanAlgebra B] (C : B → B → Prop)
    (h0 : ∀ x : B, ¬ C ⊥ x) (h1 : ∀ x : B, x ≠ ⊥ → C x x)
    (h2 : ∀ x y : B, C x y → C y x) (h3 : ∀ x y z : B, C x y → y ≤ z → C x z)
    (hG2 : ∀ x y : B, C x y →
      ∃ Q : Set B, IsGRepresentative C Q ∧ ∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) :
    IsContactRelation C where
  contact_bot_left := h0
  contact_self_of_ne_bot hx := h1 _ hx
  contact_symm hxy := h2 _ _ hxy
  contact_mono_right hxy hyz := h3 _ _ _ hxy hyz
  contact_sup_right {x y z} hxyz := by
    obtain ⟨Q, hQ, hQxyz⟩ := hG2 x (y ⊔ z) hxyz
    have hle_of_wi : ∀ u v : B, wellInsideOfContact C u v → u ≤ v := by
      intro u v huv
      rw [wellInsideOfContact_iff] at huv
      rw [← sdiff_eq_bot_iff, sdiff_eq]
      by_contra hne
      exact huv (h2 _ _ (h3 _ _ _ (h2 _ _ (h3 _ _ _ (h1 _ hne) inf_le_right)) inf_le_left))
    have hex_disj : ∀ w : B, ¬ C x w → ∃ u ∈ Q, u ⊓ w = ⊥ := by
      intro w hnxw; by_contra hno; push Not at hno
      exact hnxw (hQ.contact_of_forall_inf_ne_bot fun u hu ↦ ⟨(hQxyz u hu).1, hno u hu⟩)
    by_contra hnot; rw [not_or] at hnot
    obtain ⟨u₁, hu₁Q, hu₁y⟩ := hex_disj y hnot.1
    obtain ⟨u₂, hu₂Q, hu₂z⟩ := hex_disj z hnot.2
    rcases hQ.linear u₁ hu₁Q u₂ hu₂Q with rfl | h12 | h21
    · exact (hQxyz u₁ hu₁Q).2 (by rw [inf_sup_left, hu₁y, hu₂z, bot_sup_eq])
    · have hu₁z : u₁ ⊓ z = ⊥ := le_bot_iff.mp (hu₂z ▸ inf_le_inf_right z (hle_of_wi _ _ h12))
      exact (hQxyz u₁ hu₁Q).2 (by rw [inf_sup_left, hu₁y, hu₁z, bot_sup_eq])
    · have hu₂y : u₂ ⊓ y = ⊥ := le_bot_iff.mp (hu₁y ▸ inf_le_inf_right y (hle_of_wi _ _ h21))
      exact (hQxyz u₂ hu₂Q).2 (by rw [inf_sup_left, hu₂y, hu₂z, bot_sup_eq])

/-- **Redundancy of `(DV7)`**: in every Grzegorczyk contact algebra, every nonzero element
`x ≠ ⊥` dominates a nonzero element `y ≠ ⊥` with `wellInsideOfContact C y x` (derived from
`(G1)`, `(r2)`, and `(r0)`). -/
theorem exists_ne_bot_wellInside_of_isGrzegorczykContact {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} [IsGrzegorczykContact C] {x : B} (hx : x ≠ ⊥) :
    ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x :=
  let ⟨_, hQ, hxQ⟩ := exists_gRepresentative_mem (C := C) hx
  let ⟨y, hyQ, hyx⟩ := hQ.exists_wellInside x hxQ
  ⟨y, hQ.ne_bot hyQ, hyx⟩

end Redundancy

end GrzegorczykAxioms

end PaperLib.BooleanContactAlgebra

/-! ### Concentric topology on `GrzPoint C` and algebraic representation -/

namespace PaperLib.BooleanContactAlgebra

namespace GrzPoint

section TopologyBasics

variable {B : Type*} [BooleanAlgebra B] (C : B → B → Prop)

/-- Basic open subset `basicSet C x = {G : GrzPoint C | x ∈ G}` of `GrzPoint C`. -/
@[expose] def basicSet (x : B) : Set (GrzPoint C) := {G | x ∈ G}

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.GrzPoint.basicSet`. -/
lemma basicSet_def (x : B) : basicSet C x = {G : GrzPoint C | x ∈ G} := rfl

@[simp, grind =]
lemma mem_basicSet {x : B} {G : GrzPoint C} : G ∈ basicSet C x ↔ x ∈ G := Iff.rfl

/-- The basic set of `⊥` is empty. -/
@[simp, grind =]
theorem basicSet_bot : basicSet C (⊥ : B) = ∅ := by ext G; simp

/-- The basic set of `⊤` is the whole space `GrzPoint C`. -/
@[simp, grind =]
theorem basicSet_top : basicSet C (⊤ : B) = Set.univ := by ext G; simp

/-- Basic sets convert binary meets to intersections. -/
@[simp, grind =]
theorem basicSet_inf (x y : B) :
    basicSet C (x ⊓ y) = basicSet C x ∩ basicSet C y := by ext G; simp

/-- Basic sets of an element and its complement are disjoint. -/
theorem basicSet_disjoint_compl (x : B) : Disjoint (basicSet C x) (basicSet C xᶜ) := by
  rw [Set.disjoint_left]; intro G hx hxc
  exact G.bot_notMem ((inf_compl_eq_bot (a := x)) ▸ G.inf_mem hx hxc)

/-- Monotonicity of `GrzPoint.basicSet`. -/
lemma basicSet_mono {x y : B} (hxy : x ≤ y) :
    basicSet C x ⊆ basicSet C y := fun _ hx ↦ mem_of_le hxy hx

/-- A basic set `basicSet C x` is nonempty if and only if `x ≠ ⊥`. -/
theorem basicSet_nonempty_iff [IsGrzegorczykContact C] {x : B} :
    (basicSet C x).Nonempty ↔ x ≠ ⊥ :=
  ⟨fun ⟨G, hxG⟩ hbot ↦ G.bot_notMem (hbot ▸ hxG),
   fun hx ↦ let ⟨G, hxG⟩ := exists_grzPoint_mem (C := C) hx; ⟨G, hxG⟩⟩

/-- Inclusion of basic sets characterizes the partial order on a Grzegorczyk contact algebra. -/
@[simp, grind =]
theorem basicSet_subset_iff [IsGrzegorczykContact C] {x y : B} :
    basicSet C x ⊆ basicSet C y ↔ x ≤ y := by
  refine ⟨fun hsub ↦ ?_, basicSet_mono C⟩
  rw [← sdiff_eq_bot_iff]; by_contra hne
  obtain ⟨G, hxyG⟩ := (basicSet_nonempty_iff C).mpr hne
  rw [mem_basicSet, sdiff_eq, inf_mem_iff] at hxyG
  exact G.bot_notMem ((inf_compl_eq_bot (a := y)) ▸ G.inf_mem (hsub hxyG.1) hxyG.2)

/-- The canonical topology on `GrzPoint C`, generated by `Set.range (basicSet C)`. -/
instance instTopologicalSpace : _root_.TopologicalSpace (GrzPoint C) :=
  _root_.TopologicalSpace.generateFrom (Set.range (basicSet C))

/-- The family `Set.range (basicSet C)` is a topological basis for `GrzPoint C`. -/
theorem isTopologicalBasis_range_basicSet :
    _root_.TopologicalSpace.IsTopologicalBasis (Set.range (basicSet C)) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ G hG
    exact ⟨basicSet C (a ⊓ b), ⟨a ⊓ b, rfl⟩, by simpa using hG, by simp⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, basicSet_top C⟩, trivial⟩
  eq_generateFrom := rfl

/-- Every basic set `basicSet C x` is open in `GrzPoint C`. -/
theorem isOpen_basicSet (x : B) :
    IsOpen (basicSet C x) := _root_.TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

end TopologyBasics

section ConcentricAndClosure

variable {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) [IsGrzegorczykContact C]

/-- The Grzegorczyk point space `GrzPoint C` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (GrzPoint C) := by
  rw [t2Space_iff]; intro G₁ G₂ hne
  have hnle : ¬ G₁.toPFilter ≤ G₂.toPFilter := fun hle ↦ hne (G₁.eq_of_le hle)
  rw [IsConcreteLE.le_iff] at hnle; push Not at hnle
  obtain ⟨x, hx₁, hx₂⟩ := hnle
  obtain ⟨y, hy₁, hyx⟩ := PaperLib.Order.PFilter.isRound_iff.mp G₁.isRound x hx₁
  obtain ⟨u, hu₁, huy⟩ := PaperLib.Order.PFilter.isRound_iff.mp G₁.isRound y hy₁
  obtain ⟨v, hv₂, hvy⟩ := PaperLib.Order.PFilter.isRound_iff.mp G₂.isRound yᶜ
    ((G₂.wellInside_mem_or_compl_mem hyx).resolve_right hx₂)
  refine ⟨basicSet C u, basicSet C v, isOpen_basicSet C u, isOpen_basicSet C v, hu₁, hv₂, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← basicSet_inf,
    le_bot_iff.mp ((inf_le_inf (le_of_wellInsideOfContact huy)
      (le_of_wellInsideOfContact hvy)).trans (inf_compl_eq_bot (a := y)).le),
    basicSet_bot]

/-- Closure formula in `GrzPoint C`: `closure (basicSet C x) = (basicSet C xᶜ)ᶜ`. -/
@[simp, grind =]
theorem closure_basicSet_eq (x : B) :
    closure (basicSet C x) = (basicSet C xᶜ)ᶜ := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.subset_compl_iff_disjoint_right.mpr (basicSet_disjoint_compl C x))
      (isOpen_basicSet C xᶜ).isClosed_compl) ?_
  intro G hxcG; rw [mem_closure_iff]; intro O hO hGO
  obtain ⟨_, ⟨y, rfl⟩, hyG, hyO⟩ :=
    (isTopologicalBasis_range_basicSet C).exists_subset_of_mem_open hGO hO
  have hyx : y ⊓ x ≠ ⊥ := fun hbot ↦
    hxcG (G.mem_of_le (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)) hyG)
  obtain ⟨G', hG'⟩ := (basicSet_nonempty_iff C).mpr hyx
  rw [basicSet_inf, Set.mem_inter_iff] at hG'
  exact ⟨G', hyO hG'.1, hG'.2⟩

/-- Every basic set `basicSet C x` is regular open in `GrzPoint C`. -/
theorem isRegularOpen_basicSet (x : B) :
    _root_.TopologicalSpace.IsRegularOpen (basicSet C x) := by
  rw [_root_.TopologicalSpace.isRegularOpen_iff, closure_basicSet_eq]
  refine Set.Subset.antisymm ?_
    (interior_maximal (Set.subset_compl_iff_disjoint_right.mpr (basicSet_disjoint_compl C x))
      (isOpen_basicSet C x))
  intro G hG
  obtain ⟨_, ⟨y, rfl⟩, hyG, hysub⟩ :=
    (isTopologicalBasis_range_basicSet C).exists_subset_of_mem_open hG isOpen_interior
  have hyxc : y ⊓ xᶜ = ⊥ := by
    by_contra hne; obtain ⟨G', hG'⟩ := (basicSet_nonempty_iff C).mpr hne
    rw [basicSet_inf, Set.mem_inter_iff] at hG'
    exact (interior_subset (hysub hG'.1)) hG'.2
  exact G.mem_of_le (sdiff_eq_bot_iff.mp (by rw [sdiff_eq]; exact hyxc)) hyG

/-- Contact in a Grzegorczyk contact algebra is equivalent to nonempty intersection of closures
of the corresponding basic open sets in `GrzPoint C`. -/
theorem contact_iff_nonempty_inter_closure_basicSet (x y : B) :
    C x y ↔ (closure (basicSet C x) ∩ closure (basicSet C y)).Nonempty := by
  rw [closure_basicSet_eq, closure_basicSet_eq]
  refine ⟨fun hxy ↦ ?_, fun ⟨G, hxG, hyG⟩ ↦ by_contra fun hnc ↦
    (G.compl_mem_of_not_contact hnc).elim hxG hyG⟩
  obtain ⟨G, hG⟩ := exists_grzPoint_of_contact hxy
  exact ⟨G, fun hxcG ↦ (hG xᶜ hxcG).1 (compl_inf_self x),
    fun hycG ↦ (hG yᶜ hycG).2 (compl_inf_self y)⟩

/-- The Grzegorczyk point space `GrzPoint C` of any Grzegorczyk contact algebra is a concentric
topological space (`TopologicalSpace.IsConcentricSpace`). -/
instance instIsConcentricSpace : _root_.TopologicalSpace.IsConcentricSpace (GrzPoint C) where
  t1Space := inferInstance
  exists_basis G := by
    obtain ⟨Q, hQ, hGQ⟩ := G.isGrzPoint
    refine ⟨basicSet C '' Q, ?_, ?_, ?_⟩
    · rw [Filter.hasBasis_iff]
      intro O
      refine ⟨fun hO ↦ ?_, fun ⟨_, ⟨u, huQ, rfl⟩, huO⟩ ↦ ?_⟩
      · rcases (isTopologicalBasis_range_basicSet C).mem_nhds_iff.mp hO with
          ⟨_, ⟨y, rfl⟩, hyG, hyO⟩
        have hy' : ∃ u ∈ Q, u ≤ y := by change y ∈ (G.toPFilter : Set B) at hyG; rwa [hGQ] at hyG
        obtain ⟨u, huQ, huy⟩ := hy'
        exact ⟨basicSet C u, ⟨u, huQ, rfl⟩, (basicSet_mono C huy).trans hyO⟩
      · have huG : u ∈ G := by change u ∈ (G.toPFilter : Set B); rw [hGQ]; exact ⟨u, huQ, le_rfl⟩
        exact Filter.mem_of_superset ((isOpen_basicSet C u).mem_nhds huG) huO
    · rintro _ ⟨u, _, rfl⟩
      exact isRegularOpen_basicSet C u
    · rintro _ ⟨u, huQ, rfl⟩ _ ⟨v, hvQ, rfl⟩
      rcases hQ.linear u huQ v hvQ with rfl | huv | hvu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by
          rw [closure_basicSet_eq]
          exact fun G' huc ↦ (G'.wellInside_mem_or_compl_mem huv).resolve_left huc))
      · exact Or.inr (Or.inr (by
          rw [closure_basicSet_eq]
          exact fun G' hvc ↦ (G'.wellInside_mem_or_compl_mem hvu).resolve_left hvc))

end ConcentricAndClosure

section AlgebraicRepresentation

variable {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) [IsGrzegorczykContact C]

/-- Bundled regular open set `basicRegularOpen C x` in
`TopologicalSpace.RegularOpen (GrzPoint C)`. -/
@[expose] def basicRegularOpen (x : B) : _root_.TopologicalSpace.RegularOpen (GrzPoint C) :=
  ⟨basicSet C x, isRegularOpen_basicSet C x⟩

/-- Definitional unfolding of `GrzPoint.basicRegularOpen`. -/
lemma basicRegularOpen_def (x : B) :
    basicRegularOpen C x = ⟨basicSet C x, isRegularOpen_basicSet C x⟩ := rfl

@[simp, norm_cast, grind =]
lemma coe_basicRegularOpen (x : B) :
    (basicRegularOpen C x : Set (GrzPoint C)) = basicSet C x := rfl

@[simp, grind =]
lemma mem_basicRegularOpen {x : B} {G : GrzPoint C} :
    G ∈ basicRegularOpen C x ↔ x ∈ G := Iff.rfl

/-- Algebraic representation: canonical dense De Vries embedding
`(B, wellInsideOfContact C) ↪ (RegularOpen (GrzPoint C), RegularOpen.wellInside)`. -/
@[expose] def regularOpenEmbedding :
    PaperLib.Order.DeVries.DeVriesEmbedding (wellInsideOfContact C)
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := GrzPoint C)) where
  toRelEmbedding := OrderEmbedding.ofMapLEIff (basicRegularOpen C) fun _ _ ↦ basicSet_subset_iff C
  map_bot' := _root_.TopologicalSpace.RegularOpen.ext (basicSet_bot C)
  map_top' := _root_.TopologicalSpace.RegularOpen.ext (basicSet_top C)
  map_inf' x y := _root_.TopologicalSpace.RegularOpen.ext (basicSet_inf C x y)
  map_sup' x y := by
    change basicRegularOpen C (x ⊔ y) = basicRegularOpen C x ⊔ basicRegularOpen C y
    have hcompl : ∀ z : B, basicRegularOpen C zᶜ = (basicRegularOpen C z)ᶜ := fun z ↦
      _root_.TopologicalSpace.RegularOpen.ext (by simp [closure_basicSet_eq])
    calc basicRegularOpen C (x ⊔ y)
        = basicRegularOpen C (xᶜ ⊓ yᶜ)ᶜ := by rw [← compl_sup, compl_compl]
      _ = (basicRegularOpen C (xᶜ ⊓ yᶜ))ᶜ := hcompl (xᶜ ⊓ yᶜ)
      _ = (basicRegularOpen C xᶜ ⊓ basicRegularOpen C yᶜ)ᶜ := by
          congr 1; exact _root_.TopologicalSpace.RegularOpen.ext (basicSet_inf C xᶜ yᶜ)
      _ = ((basicRegularOpen C x)ᶜ ⊓ (basicRegularOpen C y)ᶜ)ᶜ := by rw [hcompl x, hcompl y]
      _ = basicRegularOpen C x ⊔ basicRegularOpen C y := by rw [← compl_sup, compl_compl]
  map_compl' x := by
    change basicRegularOpen C xᶜ = (basicRegularOpen C x)ᶜ
    exact _root_.TopologicalSpace.RegularOpen.ext (by simp [closure_basicSet_eq])
  map_wellInside_iff' {x y} := by
    change wellInsideOfContact C x y ↔ closure (basicSet C x) ⊆ basicSet C y
    rw [closure_basicSet_eq]
    refine ⟨fun hxy G hxc ↦ (G.wellInside_mem_or_compl_mem hxy).resolve_left hxc, fun hsub ↦ ?_⟩
    by_contra hnxy
    have hcont : C x yᶜ := by rw [wellInsideOfContact_iff, not_not] at hnxy; exact hnxy
    obtain ⟨G, hxG, hyG⟩ := (contact_iff_nonempty_inter_closure_basicSet C x yᶜ).mp hcont
    rw [closure_basicSet_eq] at hxG
    rw [closure_basicSet_eq, compl_compl] at hyG
    exact hyG (hsub hxG)

@[simp, grind =]
lemma regularOpenEmbedding_apply (x : B) :
    regularOpenEmbedding C x = basicRegularOpen C x := rfl

/-- The canonical embedding `GrzPoint.regularOpenEmbedding` is dense in
`TopologicalSpace.RegularOpen (GrzPoint C)`. -/
theorem regularOpenEmbedding_isDense : (regularOpenEmbedding C).IsDense := by
  intro U hU
  obtain ⟨G, hGU⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦
    hU (_root_.TopologicalSpace.RegularOpen.ext h)
  obtain ⟨_, ⟨x, rfl⟩, hxG, hxU⟩ :=
    (isTopologicalBasis_range_basicSet C).exists_subset_of_mem_open hGU U.isOpen
  exact ⟨x, (basicSet_nonempty_iff C).mp ⟨G, hxG⟩, hxU⟩

/-- Contact preservation along `GrzPoint.regularOpenEmbedding`:
`contactOfWellInside RegularOpen.wellInside (regularOpenEmbedding C x) (regularOpenEmbedding C y)`
holds if and only if `C x y`. -/
theorem contact_regularOpenEmbedding_iff (x y : B) :
    PaperLib.Order.DeVries.contactOfWellInside
        (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := GrzPoint C))
        (regularOpenEmbedding C x) (regularOpenEmbedding C y) ↔ C x y := by
  rw [PaperLib.Order.DeVries.contactOfWellInside_iff, ← (regularOpenEmbedding C).map_compl y,
    (regularOpenEmbedding C).map_wellInside_iff x yᶜ, wellInsideOfContact_iff, compl_compl,
    not_not]

end AlgebraicRepresentation

section CompleteAlgebraicRepresentation

/-- Complete Grzegorczyk contact algebra representation: when `[CompleteBooleanAlgebra B]`,
`GrzPoint.basicRegularOpen` is a De Vries isomorphism
`(B, wellInsideOfContact C) ≃ (RegularOpen (GrzPoint C), RegularOpen.wellInside)` with inverse
`U ↦ sSup {a : B | basicSet C a ⊆ U}`. -/
@[expose] noncomputable def completeRegularOpenIso {B : Type*} [CompleteBooleanAlgebra B]
    (C : B → B → Prop) [IsGrzegorczykContact C] :
    PaperLib.Order.DeVries.DeVriesIso (wellInsideOfContact C)
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := GrzPoint C)) where
  toRelIso := RelIso.ofSurjective (regularOpenEmbedding C).toRelEmbedding <| by
    intro U
    let S : Set B := {a : B | basicSet C a ⊆ U}
    refine ⟨sSup S, _root_.TopologicalSpace.RegularOpen.ext ?_⟩
    change (basicRegularOpen C (sSup S) : Set (GrzPoint C)) = U
    rw [coe_basicRegularOpen]
    refine Set.Subset.antisymm ?_ fun G hGU ↦ ?_
    · refine (interior_maximal ?_ (isOpen_basicSet C (sSup S))).trans U.interior_closure_coe.subset
      intro G hxG
      rw [mem_closure_iff]
      intro O hO hGO
      obtain ⟨_, ⟨b, rfl⟩, hbG, hbO⟩ :=
        (isTopologicalBasis_range_basicSet C).exists_subset_of_mem_open hGO hO
      have hxb_ne : sSup S ⊓ b ≠ ⊥ := fun hbot ↦ G.bot_notMem (hbot ▸ G.inf_mem hxG hbG)
      rw [sSup_inf_eq, iSup_subtype'] at hxb_ne
      have hex : ∃ a : S, a.1 ⊓ b ≠ ⊥ := by
        by_contra hno; push Not at hno; apply hxb_ne; simp [hno]
      obtain ⟨⟨a, haS⟩, hab_ne⟩ := hex
      obtain ⟨G', hG'⟩ := (basicSet_nonempty_iff C).mpr hab_ne
      rw [basicSet_inf, Set.mem_inter_iff] at hG'
      exact ⟨G', hbO hG'.2, haS hG'.1⟩
    · obtain ⟨_, ⟨a, rfl⟩, haG, haU⟩ :=
        (isTopologicalBasis_range_basicSet C).exists_subset_of_mem_open hGU U.isOpen
      exact basicSet_mono C (le_sSup haU) haG
  map_wellInside_iff' := (regularOpenEmbedding C).map_wellInside_iff'

@[simp, grind =]
lemma completeRegularOpenIso_apply {B : Type*} [CompleteBooleanAlgebra B]
    (C : B → B → Prop) [IsGrzegorczykContact C] (x : B) :
    completeRegularOpenIso C x = basicRegularOpen C x := rfl

/-- Contact-algebra isomorphism between `(B, C)` and
`(RegularOpen (GrzPoint C), contactOfWellInside RegularOpen.wellInside)` when
`[CompleteBooleanAlgebra B] [IsGrzegorczykContact C]`. -/
@[expose] noncomputable def completeContactIso {B : Type*} [CompleteBooleanAlgebra B]
    (C : B → B → Prop) [IsGrzegorczykContact C] :
    ContactIso C
      (PaperLib.Order.DeVries.contactOfWellInside
        (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := GrzPoint C))) where
  toRelIso := (completeRegularOpenIso C).toRelIso
  map_contact_iff' {x y} := contact_regularOpenEmbedding_iff C x y

@[simp, grind =]
lemma completeContactIso_apply {B : Type*} [CompleteBooleanAlgebra B]
    (C : B → B → Prop) [IsGrzegorczykContact C] (x : B) :
    completeContactIso C x = basicRegularOpen C x := rfl

end CompleteAlgebraicRepresentation

end GrzPoint

end PaperLib.BooleanContactAlgebra

/-! ### Concentric spaces, CCC transfer, and spatial duality -/

namespace PaperLib.BooleanContactAlgebra

section ContactIsoTransfer

variable {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
  {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop}

private lemma map_ne_bot_iff_of_iso (e : ContactIso C₁ C₂) {x : B₁} : e x ≠ ⊥ ↔ x ≠ ⊥ :=
  ⟨fun h0 hx ↦ h0 (hx ▸ e.map_bot),
   fun hx h0 ↦ hx ((EquivLike.injective e) (h0.trans e.map_bot.symm))⟩

private lemma isGRepresentative_image (e : ContactIso C₁ C₂) {Q : Set B₁}
    (hQ : IsGRepresentative C₁ Q) : IsGRepresentative C₂ (e '' Q) := by
  have hwi : ∀ u v : B₁, wellInsideOfContact C₂ (e u) (e v) ↔ wellInsideOfContact C₁ u v :=
    fun u v ↦ by rw [wellInsideOfContact_iff, wellInsideOfContact_iff, ← e.map_compl,
      e.map_contact_iff]
  refine ⟨hQ.nonempty.image e, fun ⟨u, huQ, he⟩ ↦ hQ.bot_notMem
    (EquivLike.injective e (he.trans e.map_bot.symm) ▸ huQ), ?_, ?_, ?_⟩
  · rintro _ ⟨u, huQ, rfl⟩ _ ⟨v, hvQ, rfl⟩
    rcases hQ.linear u huQ v hvQ with rfl | huv | hvu
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((hwi u v).mpr huv))
    · exact Or.inr (Or.inr ((hwi v u).mpr hvu))
  · rintro _ ⟨u, huQ, rfl⟩
    obtain ⟨v, hvQ, hvu⟩ := hQ.exists_wellInside u huQ
    exact ⟨e v, ⟨v, hvQ, rfl⟩, (hwi v u).mpr hvu⟩
  · intro x' y' hxy
    obtain ⟨x, rfl⟩ := EquivLike.surjective e x'
    obtain ⟨y, rfl⟩ := EquivLike.surjective e y'
    rw [e.map_contact_iff]
    refine hQ.contact_of_forall_inf_ne_bot fun u huQ ↦ ?_
    have h := hxy (e u) ⟨u, huQ, rfl⟩
    rwa [← e.map_inf, ← e.map_inf, map_ne_bot_iff_of_iso e, map_ne_bot_iff_of_iso e] at h

private theorem isGrzegorczykContact_of_iso (e : ContactIso C₁ C₂)
    (h : IsGrzegorczykContact C₂) : IsGrzegorczykContact C₁ where
  toIsContactRelation := e.isContactRelation_iff.mp h.toIsContactRelation
  exists_gRepresentative_mem {x} hx := by
    obtain ⟨Q, hQ, hxQ⟩ :=
      @exists_gRepresentative_mem B₂ _ C₂ h (e x) ((map_ne_bot_iff_of_iso e).mpr hx)
    exact ⟨e.symm '' Q, isGRepresentative_image e.symm hQ, ⟨e x, hxQ, e.symm_apply_apply x⟩⟩
  exists_gRepresentative_of_contact {x y} hxy := by
    obtain ⟨Q, hQ, hQxy⟩ :=
      @exists_gRepresentative_of_contact B₂ _ C₂ h (e x) (e y) ((e.map_contact_iff x y).mpr hxy)
    refine ⟨e.symm '' Q, isGRepresentative_image e.symm hQ, ?_⟩
    rintro _ ⟨u, huQ, rfl⟩
    rw [← map_ne_bot_iff_of_iso e, ← map_ne_bot_iff_of_iso e, e.map_inf, e.map_inf,
      e.apply_symm_apply]
    exact hQxy u huQ

/-- A contact isomorphism preserves and reflects `IsGrzegorczykContact`. -/
theorem ContactIso.isGrzegorczykContact_iff (e : ContactIso C₁ C₂) :
    IsGrzegorczykContact C₂ ↔ IsGrzegorczykContact C₁ :=
  ⟨isGrzegorczykContact_of_iso e, isGrzegorczykContact_of_iso e.symm⟩

end ContactIsoTransfer

end PaperLib.BooleanContactAlgebra

namespace PaperLib.TopologicalSpace

section ConcentricContactAlgebras

open PaperLib.BooleanContactAlgebra _root_.TopologicalSpace

/-- In any topological space `X`,
`PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside)` is a Boolean contact
relation on `RegularOpen X`. -/
instance RegularOpen.instIsContactRelationContactOfWellInside {X : Type*}
    [_root_.TopologicalSpace X] :
    IsContactRelation
      (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X))) :=
  PaperLib.Order.DeVries.isContactRelation_contactOfWellInside_of_axioms
    (RegularOpen.top_wellInside_top (X := X)) RegularOpen.le_of_wellInside
    RegularOpen.wellInside_of_le_of_wellInside_of_le RegularOpen.wellInside_inf
    RegularOpen.wellInside_compl

private lemma regularOpen_ne_bot_iff_nonempty {X : Type*} [_root_.TopologicalSpace X]
    {U : RegularOpen X} : U ≠ ⊥ ↔ (U : Set X).Nonempty :=
  ⟨fun hne ↦ Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (RegularOpen.ext h),
   fun ⟨x, hx⟩ hbot ↦ by rw [hbot, RegularOpen.coe_bot] at hx; exact hx⟩

private lemma wellInsideOfContact_regularOpen_iff {X : Type*} [_root_.TopologicalSpace X]
    {U V : RegularOpen X} :
    wellInsideOfContact
        (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X))) U V ↔
      closure (U : Set X) ⊆ V := by
  rw [wellInsideOfContact_iff, PaperLib.Order.DeVries.contactOfWellInside_iff, compl_compl,
    not_not, RegularOpen.wellInside_iff]

private lemma exists_gRepresentative_regularOpen_at {X : Type*} [_root_.TopologicalSpace X]
    [hX : IsConcentricSpace X] (p : X) :
    ∃ Q : Set (RegularOpen X),
      IsGRepresentative
        (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X))) Q ∧
      (∀ U ∈ Q, p ∈ (U : Set X)) ∧
      (∀ O ∈ nhds p, ∃ U ∈ Q, (U : Set X) ⊆ O) := by
  obtain ⟨ℬ, hBasis, hReg, hConc⟩ := hX.exists_basis p
  let Q : Set (RegularOpen X) := {U | (U : Set X) ∈ ℬ}
  have hp_mem : ∀ U ∈ Q, p ∈ (U : Set X) := fun U hU ↦ mem_of_mem_nhds (hBasis.mem_of_mem hU)
  have hcl_of_inf : ∀ A : RegularOpen X, (∀ U ∈ Q, U ⊓ A ≠ ⊥) → p ∈ closure (A : Set X) := by
    intro A hA
    rw [mem_closure_iff]
    intro O hO hpO
    obtain ⟨U₀, hU₀, hUO⟩ := hBasis.mem_iff.mp (hO.mem_nhds hpO)
    obtain ⟨x, hxU, hxA⟩ := regularOpen_ne_bot_iff_nonempty.mp (hA ⟨U₀, hReg U₀ hU₀⟩ hU₀)
    exact ⟨x, hUO hxU, hxA⟩
  refine ⟨Q, ⟨?_, fun hbot ↦ mem_of_mem_nhds (hBasis.mem_of_mem hbot), ?_, ?_, ?_⟩,
    hp_mem, fun O hO ↦ let ⟨U₀, hU₀, hUO⟩ := hBasis.mem_iff.mp hO; ⟨⟨U₀, hReg U₀ hU₀⟩, hU₀, hUO⟩⟩
  · obtain ⟨U₀, hU₀, _⟩ := hBasis.mem_iff.mp Filter.univ_mem
    exact ⟨⟨U₀, hReg U₀ hU₀⟩, hU₀⟩
  · intro U hU V hV
    rcases hConc (U : Set X) hU (V : Set X) hV with heq | hUV | hVU
    · exact Or.inl (RegularOpen.ext heq)
    · exact Or.inr (Or.inl (wellInsideOfContact_regularOpen_iff.mpr hUV))
    · exact Or.inr (Or.inr (wellInsideOfContact_regularOpen_iff.mpr hVU))
  · intro U hU
    by_cases hcl : closure (U : Set X) ⊆ U
    · exact ⟨U, hU, wellInsideOfContact_regularOpen_iff.mpr hcl⟩
    · have hex : ∃ V ∈ ℬ, ¬ ((U : Set X) ⊆ V) := by
        by_contra hsub
        push Not at hsub
        have hUp : (U : Set X) = {p} := Set.Subset.antisymm (fun y hy ↦ by_contra fun hne ↦ by
          obtain ⟨V, hV, hVy⟩ :=
            hBasis.mem_iff.mp (isOpen_compl_singleton.mem_nhds fun h ↦ hne (h ▸ rfl))
          exact hVy (hsub V hV hy) rfl) (Set.singleton_subset_iff.mpr (hp_mem U hU))
        exact hcl (by rw [hUp, isClosed_singleton.closure_eq])
      obtain ⟨V₀, hV₀, hnUV⟩ := hex
      rcases hConc (U : Set X) hU V₀ hV₀ with heq | hUV | hVU
      · exact False.elim (hnUV (heq ▸ Set.Subset.rfl))
      · exact False.elim (hnUV (subset_closure.trans hUV))
      · exact ⟨⟨V₀, hReg V₀ hV₀⟩, hV₀, wellInsideOfContact_regularOpen_iff.mpr hVU⟩
  · intro A B hAB
    rw [RegularOpen.contactOfWellInside_wellInside_iff]
    exact ⟨p, hcl_of_inf A fun U hU ↦ (hAB U hU).1, hcl_of_inf B fun U hU ↦ (hAB U hU).2⟩

/-- Every concentric space `X` induces a complete Grzegorczyk contact algebra
`(RegularOpen X, contactOfWellInside RegularOpen.wellInside)`. -/
theorem RegularOpen.isGrzegorczykContact {X : Type*} [_root_.TopologicalSpace X]
    [hX : IsConcentricSpace X] :
    IsGrzegorczykContact
      (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X))) where
  toIsContactRelation := inferInstance
  exists_gRepresentative_mem {A} hA := by
    obtain ⟨p, hpA⟩ := regularOpen_ne_bot_iff_nonempty.mp hA
    obtain ⟨Q, hQ, _, hQbasis⟩ := exists_gRepresentative_regularOpen_at p
    obtain ⟨W, hWreg, hpW, hWcl⟩ := hX.exists_isRegularOpen_closure_subset (A.isOpen.mem_nhds hpA)
    obtain ⟨U₀, hU₀Q, hU₀W⟩ := hQbasis W (hWreg.isOpen.mem_nhds hpW)
    let Q₀ : Set (RegularOpen X) := {U ∈ Q | closure (U : Set X) ⊆ A}
    have hU₀Q₀ : U₀ ∈ Q₀ := ⟨hU₀Q, (closure_mono hU₀W).trans hWcl⟩
    refine ⟨insert A Q₀, ⟨⟨A, Set.mem_insert A Q₀⟩, ?_, ?_, ?_, ?_⟩, Set.mem_insert A Q₀⟩
    · rintro (hbot | hbot)
      · exact hA hbot.symm
      · exact hQ.bot_notMem hbot.1
    · rintro U (hUA | hU) V (hVA | hV)
      · exact Or.inl (hUA.trans hVA.symm)
      · exact Or.inr (Or.inr (hUA ▸ wellInsideOfContact_regularOpen_iff.mpr hV.2))
      · exact Or.inr (Or.inl (hVA ▸ wellInsideOfContact_regularOpen_iff.mpr hU.2))
      · exact hQ.linear U hU.1 V hV.1
    · rintro U (hUA | hU)
      · exact ⟨U₀, Set.mem_insert_of_mem A hU₀Q₀,
          hUA ▸ wellInsideOfContact_regularOpen_iff.mpr hU₀Q₀.2⟩
      · obtain ⟨V, hVQ, hVU⟩ := hQ.exists_wellInside U hU.1
        exact ⟨V, Set.mem_insert_of_mem A ⟨hVQ, (wellInsideOfContact_regularOpen_iff.mp hVU).trans
          (subset_closure.trans hU.2)⟩, hVU⟩
    · intro X₁ X₂ hX₁₂
      refine hQ.contact_of_forall_inf_ne_bot fun W hWQ ↦ ?_
      rcases hQ.linear W hWQ U₀ hU₀Q with hWU₀ | hWU₀ | hU₀W
      · rw [hWU₀]; exact hX₁₂ U₀ (Set.mem_insert_of_mem A hU₀Q₀)
      · exact hX₁₂ W (Set.mem_insert_of_mem A ⟨hWQ,
          (wellInsideOfContact_regularOpen_iff.mp hWU₀).trans (subset_closure.trans hU₀Q₀.2)⟩)
      · have hle : U₀ ≤ W := le_of_wellInsideOfContact hU₀W
        obtain ⟨h1, h2⟩ := hX₁₂ U₀ (Set.mem_insert_of_mem A hU₀Q₀)
        exact ⟨fun h ↦ h1 (le_bot_iff.mp (h ▸ inf_le_inf_right X₁ hle)),
          fun h ↦ h2 (le_bot_iff.mp (h ▸ inf_le_inf_right X₂ hle))⟩
  exists_gRepresentative_of_contact {A B} hAB := by
    rw [RegularOpen.contactOfWellInside_wellInside_iff] at hAB
    obtain ⟨p, hpA, hpB⟩ := hAB
    obtain ⟨Q, hQ, hpQ, _⟩ := exists_gRepresentative_regularOpen_at p
    refine ⟨Q, hQ, fun U hUQ ↦ ?_⟩
    exact ⟨regularOpen_ne_bot_iff_nonempty.mpr (mem_closure_iff.mp hpA _ U.isOpen (hpQ U hUQ)),
      regularOpen_ne_bot_iff_nonempty.mpr (mem_closure_iff.mp hpB _ U.isOpen (hpQ U hUQ))⟩

/-- Global `IsGrzegorczykContact` instance on `RegularOpen X` for concentric spaces `X`. -/
instance RegularOpen.instIsGrzegorczykContact {X : Type*} [_root_.TopologicalSpace X]
    [IsConcentricSpace X] :
    IsGrzegorczykContact
      (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X))) :=
  RegularOpen.isGrzegorczykContact

/-- Canonical contact isomorphism between `(RegularCloseds X, RegularCloseds.contact X)` and
`(RegularOpen X, contactOfWellInside RegularOpen.wellInside)` induced by
`RegularCloseds.orderIsoRegularOpens`. -/
@[expose] def RegularCloseds.contactIsoRegularOpen (X : Type*) [_root_.TopologicalSpace X] :
    ContactIso (RegularCloseds.contact X)
      (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X))) where
  toFun F := ⟨((_root_.TopologicalSpace.RegularCloseds.orderIsoRegularOpens X F : Opens X) : Set X),
    by
      have hV : (((_root_.TopologicalSpace.RegularCloseds.orderIsoRegularOpens X F :
          Opens X)ᶜᶜ : Opens X) : Set X) =
          ((_root_.TopologicalSpace.RegularCloseds.orderIsoRegularOpens X F : Opens X) : Set X) :=
        congrArg SetLike.coe (_root_.TopologicalSpace.RegularCloseds.orderIsoRegularOpens X F).prop
      rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl,
        interior_compl, interior_compl, closure_compl, compl_compl] at hV
      exact isRegularOpen_iff.mpr hV⟩
  invFun U := ⟨closure (U : Set X), isRegularClosed_closure_of_isOpen U.isOpen⟩
  left_inv F := _root_.TopologicalSpace.RegularCloseds.ext F.isRegularClosed
  right_inv U := RegularOpen.ext U.interior_closure_coe
  map_rel_iff' {F₁ F₂} := ⟨fun h ↦ by
      change interior (F₁ : Set X) ⊆ interior (F₂ : Set X) at h
      have h' := closure_mono h; rwa [F₁.isRegularClosed, F₂.isRegularClosed] at h',
    fun h ↦ interior_mono h⟩
  map_contact_iff' {F₁ F₂} := by
    rw [RegularOpen.contactOfWellInside_wellInside_iff, RegularCloseds.contact_iff]
    change (closure (interior (F₁ : Set X)) ∩ closure (interior (F₂ : Set X))).Nonempty ↔
      ((F₁ : Set X) ∩ F₂).Nonempty
    rw [F₁.isRegularClosed, F₂.isRegularClosed]

/-- Every concentric space `X` induces a complete Grzegorczyk contact algebra
`(RegularCloseds X, RegularCloseds.contact X)`. -/
theorem RegularCloseds.isGrzegorczykContact {X : Type*} [_root_.TopologicalSpace X]
    [IsConcentricSpace X] : IsGrzegorczykContact (RegularCloseds.contact X) :=
  (RegularCloseds.contactIsoRegularOpen X).isGrzegorczykContact_iff.mp
    RegularOpen.isGrzegorczykContact

/-- Global `IsGrzegorczykContact` instance on `RegularCloseds X` for concentric spaces `X`. -/
instance RegularCloseds.instIsGrzegorczykContact {X : Type*} [_root_.TopologicalSpace X]
    [IsConcentricSpace X] : IsGrzegorczykContact (RegularCloseds.contact X) :=
  RegularCloseds.isGrzegorczykContact

end ConcentricContactAlgebras

end PaperLib.TopologicalSpace

/-! ### CCC transfer between `HasSuslinProperty` and `Forcing.HasCCC` -/

namespace PaperLib.Forcing

open _root_.Forcing _root_.TopologicalSpace

/-- If a topological space `X` satisfies the Suslin property (`HasSuslinProperty X`), then the
forcing poset `{U : RegularOpen X // U ≠ ⊥}` of nonzero regular open subsets of `X` satisfies the
countable chain condition (`HasCCC`). -/
theorem hasCCC_nonzero_of_hasSuslinProperty {X : Type*} [_root_.TopologicalSpace X]
    (hX : HasSuslinProperty X) : HasCCC {U : RegularOpen X // U ≠ ⊥} where
  countable_of_isAntichain A hA := by
    let φ : {U : RegularOpen X // U ≠ ⊥} → Set X := fun U ↦ (U.1 : Set X)
    have hφ_inj : Function.Injective φ := fun U V h ↦ Subtype.ext (RegularOpen.ext h)
    have hcell : IsCellularFamily (φ '' A) := by
      refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨U, _, rfl⟩
        exact ⟨U.1.isOpen, Set.nonempty_iff_ne_empty.mpr fun h ↦ U.2 (RegularOpen.ext h)⟩
      · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne
        have hncompat : ¬ Compat U V :=
          isAntichain_compat_iff.mp hA hU hV fun h ↦ hne (congrArg φ h)
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hemp
        exact hncompat ⟨⟨U.1 ⊓ V.1, fun hbot ↦ hemp (congrArg SetLike.coe hbot)⟩,
          Subtype.coe_le_coe.mp inf_le_left, Subtype.coe_le_coe.mp inf_le_right⟩
    exact Set.countable_of_injective_of_countable_image hφ_inj.injOn
      (Cardinal.le_aleph0_iff_set_countable.mp
        ((card_le_cellularity_of_isCellularFamily hcell).trans (hasSuslinProperty_iff.mp hX)))

end PaperLib.Forcing

namespace PaperLib.BooleanContactAlgebra

namespace GrzPoint

section CCCTransfer

open _root_.Forcing _root_.TopologicalSpace

/-- If `(B, C)` is a Grzegorczyk contact algebra whose nonzero forcing poset `{b : B // b ≠ ⊥}`
satisfies `Forcing.HasCCC`, then `GrzPoint C` satisfies `TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_of_hasCCC {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} [IsGrzegorczykContact C]
    (hB : HasCCC {b : B // b ≠ ⊥}) : HasSuslinProperty (GrzPoint C) := by
  classical
  rw [hasSuslinProperty_iff, cellularity_def]
  refine csSup_le (nonempty_cellularity_set (GrzPoint C)) ?_
  rintro κ ⟨𝒞, h𝒞, rfl⟩
  rw [Cardinal.le_aleph0_iff_set_countable]
  have hsub : ∀ U : 𝒞, ∃ b : {b : B // b ≠ ⊥}, basicSet C b.1 ⊆ U.1 := fun U ↦
    let ⟨G, hGU⟩ := h𝒞.nonempty U.2
    let ⟨_, ⟨b, rfl⟩, hbG, hbU⟩ :=
      (isTopologicalBasis_range_basicSet C).exists_subset_of_mem_open hGU (h𝒞.isOpen U.2)
    ⟨⟨b, (basicSet_nonempty_iff C).mp ⟨G, hbG⟩⟩, hbU⟩
  choose f hf using hsub
  have hf_inj : Function.Injective f := by
    intro U₁ U₂ heq
    obtain ⟨G, hG⟩ := (basicSet_nonempty_iff C).mpr (f U₁).2
    by_contra hne
    exact Set.disjoint_left.mp (h𝒞.pairwiseDisjoint U₁.2 U₂.2 (Subtype.coe_ne_coe.mpr hne))
      (hf U₁ hG) (hf U₂ (congrArg Subtype.val heq ▸ hG))
  have hanti : IsAntichain (Compat (P := {b : B // b ≠ ⊥})) (Set.range f) := by
    rw [isAntichain_compat_iff]
    rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩ hne ⟨w, hw₁, hw₂⟩
    obtain ⟨G, hGw⟩ := (basicSet_nonempty_iff C).mpr w.2
    exact Set.disjoint_left.mp
      (h𝒞.pairwiseDisjoint U₁.2 U₂.2 (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg f h)))
      (hf U₁ (basicSet_mono C hw₁ hGw)) (hf U₂ (basicSet_mono C hw₂ hGw))
  have : Countable (Set.range f) := Set.countable_coe_iff.mpr (hB.countable hanti)
  have : Countable 𝒞 := (Set.rangeFactorization_injective.mpr hf_inj).countable
  exact Set.countable_coe_iff.mp this

/-- If `(B, C)` is a Grzegorczyk contact algebra whose nonzero poset `{b : B // b ≠ ⊥}` satisfies
`Forcing.HasCCC`, then `{U : RegularOpen (GrzPoint C) // U ≠ ⊥}` also satisfies
`Forcing.HasCCC`. -/
theorem hasCCC_nonzeroRegularOpen_of_hasCCC {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} [IsGrzegorczykContact C]
    (hB : HasCCC {b : B // b ≠ ⊥}) : HasCCC {U : RegularOpen (GrzPoint C) // U ≠ ⊥} :=
  PaperLib.Forcing.hasCCC_nonzero_of_hasSuslinProperty (hasSuslinProperty_of_hasCCC hB)

end CCCTransfer

/-! ### Mutual covering equivalence and CCC concentric spatial duality -/

section CoveringEquivalence

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsContactRelation C]

/-- Two Grzegorczyk representatives generate the same Grzegorczyk point if and only if each
covers (refines) the other (`∀ x ∈ Q₁, ∃ y ∈ Q₂, y ≤ x` and `∀ y ∈ Q₂, ∃ x ∈ Q₁, x ≤ y`). -/
theorem ofGRepresentative_eq_iff_mutual_cover {Q₁ Q₂ : Set B}
    (hQ₁ : IsGRepresentative C Q₁) (hQ₂ : IsGRepresentative C Q₂) :
    ofGRepresentative hQ₁ = ofGRepresentative hQ₂ ↔
      (∀ x ∈ Q₁, ∃ y ∈ Q₂, y ≤ x) ∧ (∀ y ∈ Q₂, ∃ x ∈ Q₁, x ≤ y) := by
  refine ⟨fun heq ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h12, h21⟩ ↦ ?_⟩
  · exact (mem_ofGRepresentative hQ₂ x).mp (heq ▸ (mem_ofGRepresentative hQ₁ x).mpr ⟨x, hx, le_rfl⟩)
  · exact (mem_ofGRepresentative hQ₁ y).mp (heq ▸ (mem_ofGRepresentative hQ₂ y).mpr ⟨y, hy, le_rfl⟩)
  · refine GrzPoint.ext (SetLike.ext fun z ↦ ?_)
    change z ∈ ofGRepresentative hQ₁ ↔ z ∈ ofGRepresentative hQ₂
    simp only [mem_ofGRepresentative]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ let ⟨y, hy, hyx⟩ := h12 x hx; ⟨y, hy, hyx.trans hxz⟩,
      fun ⟨y, hy, hyz⟩ ↦ let ⟨x, hx, hxy⟩ := h21 y hy; ⟨x, hx, hxy.trans hyz⟩⟩

/-- Well-inside covering equivalence: two Grzegorczyk representatives generate the same
Grzegorczyk point if and only if each `≪`-refines the other. -/
theorem ofGRepresentative_eq_iff_mutual_wellInside {Q₁ Q₂ : Set B}
    (hQ₁ : IsGRepresentative C Q₁) (hQ₂ : IsGRepresentative C Q₂) :
    ofGRepresentative hQ₁ = ofGRepresentative hQ₂ ↔
      (∀ x ∈ Q₁, ∃ y ∈ Q₂, wellInsideOfContact C y x) ∧
      (∀ y ∈ Q₂, ∃ x ∈ Q₁, wellInsideOfContact C x y) := by
  rw [ofGRepresentative_eq_iff_mutual_cover hQ₁ hQ₂]
  refine ⟨fun ⟨h12, h21⟩ ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
    fun ⟨h12, h21⟩ ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨x', hx', hx'x⟩ := hQ₁.exists_wellInside x hx
    obtain ⟨y, hy, hyx'⟩ := h12 x' hx'
    exact ⟨y, hy, wellInsideOfContact_mono hyx' hx'x le_rfl⟩
  · obtain ⟨y', hy', hy'y⟩ := hQ₂.exists_wellInside y hy
    obtain ⟨x, hx, hxy'⟩ := h21 y' hy'
    exact ⟨x, hx, wellInsideOfContact_mono hxy' hy'y le_rfl⟩
  · obtain ⟨y, hy, hyx⟩ := h12 x hx; exact ⟨y, hy, le_of_wellInsideOfContact hyx⟩
  · obtain ⟨x, hx, hxy⟩ := h21 y hy; exact ⟨x, hx, le_of_wellInsideOfContact hxy⟩

end CoveringEquivalence

end GrzPoint

end PaperLib.BooleanContactAlgebra

namespace PaperLib.TopologicalSpace

section SpatialDuality

open PaperLib.BooleanContactAlgebra _root_.TopologicalSpace
open PaperLib.Order.DeVries Set
open scoped Topology

private lemma regularOpen_coe_ne_empty {X : Type*} [_root_.TopologicalSpace X]
    {U : RegularOpen X} : (U : Set X) ≠ ∅ ↔ U ≠ ⊥ :=
  ⟨fun h hemp ↦ h (congrArg SetLike.coe hemp), fun h hemp ↦ h (RegularOpen.ext hemp)⟩

private lemma exists_focal_point_of_grzPoint {X : Type*} [_root_.TopologicalSpace X]
    (hX : HasSuslinProperty X)
    (G : GrzPoint (contactOfWellInside (RegularOpen.wellInside (X := X)))) :
    ∃ p : X, ∀ U ∈ G, p ∈ (U : Set X) := by
  classical
  obtain ⟨Q, hQ, hGQ⟩ := G.isGrzPoint
  suffices hfocal : ∃ p : X, ∀ U ∈ Q, p ∈ closure (U : Set X) by
    obtain ⟨p, hp⟩ := hfocal
    refine ⟨p, fun W hW ↦ ?_⟩
    change W ∈ (G.toPFilter : Set (RegularOpen X)) at hW
    rw [hGQ] at hW
    obtain ⟨U, hUQ, hUW⟩ := hW
    obtain ⟨V, hVQ, hVU⟩ := hQ.exists_wellInside U hUQ
    exact hUW ((wellInsideOfContact_regularOpen_iff.mp hVU) (hp V hVQ))
  by_contra hno
  push Not at hno
  by_cases hmin : ∃ U₀ ∈ Q, ∀ U ∈ Q, U₀ ≤ U
  · obtain ⟨U₀, hU₀Q, hU₀min⟩ := hmin
    obtain ⟨p, hpU₀⟩ :=
      Set.nonempty_iff_ne_empty.mpr (regularOpen_coe_ne_empty.mpr (hQ.ne_bot hU₀Q))
    obtain ⟨U, hUQ, hpU⟩ := hno p
    exact hpU (subset_closure (hU₀min U hUQ hpU₀))
  · push Not at hmin
    let 𝒮 : Set (Set X) := {W | ∃ U ∈ Q, ∃ V ∈ Q, closure (V : Set X) ⊆ U ∧
      W = (U : Set X) \ closure (V : Set X) ∧ W.Nonempty}
    let ℱ : Set (Set (Set X)) := {𝒞 | 𝒞 ⊆ 𝒮 ∧ 𝒞.Pairwise Disjoint}
    have hchain : ∀ c ⊆ ℱ, IsChain (· ≤ ·) c → ∀ 𝒞₀ ∈ c, ∃ ub ∈ ℱ, ∀ 𝒞 ∈ c, 𝒞 ≤ ub :=
      fun c hcℱ hc _ _ ↦ ⟨⋃₀ c, ⟨Set.sUnion_subset fun 𝒞 h𝒞 ↦ (hcℱ h𝒞).1,
        fun _ ⟨𝒞₁, h𝒞₁, hW₁⟩ _ ⟨𝒞₂, h𝒞₂, hW₂⟩ hne ↦ (hc.total h𝒞₁ h𝒞₂).elim
          (fun h12 ↦ (hcℱ h𝒞₂).2 (h12 hW₁) hW₂ hne)
          (fun h21 ↦ (hcℱ h𝒞₁).2 hW₁ (h21 hW₂) hne)⟩,
        fun _ h𝒞 ↦ Set.subset_sUnion_of_mem h𝒞⟩
    obtain ⟨𝒞, -, ⟨h𝒞sub, h𝒞disj⟩, h𝒞max⟩ :=
      zorn_le_nonempty₀ ℱ hchain ∅ ⟨Set.empty_subset _, Set.pairwise_empty _⟩
    have hcell : IsCellularFamily 𝒞 := by
      refine isCellularFamily_iff.mpr ⟨fun W hW ↦ ?_, h𝒞disj⟩
      obtain ⟨U, _, V, _, _, rfl, hWne⟩ := h𝒞sub hW
      exact ⟨U.isOpen.sdiff isClosed_closure, hWne⟩
    have h𝒞cnt : 𝒞.Countable := Cardinal.le_aleph0_iff_set_countable.mp
      ((card_le_cellularity_of_isCellularFamily hcell).trans (hasSuslinProperty_iff.mp hX))
    choose U_W _ V_W hV_W _ hW_eq _ using fun W : 𝒞 ↦ h𝒞sub W.2
    have hcoinit : ∀ U₀ ∈ Q, ∃ W : 𝒞, V_W W ≤ U₀ := by
      intro U₀ hU₀Q; by_contra hnot; push Not at hnot
      obtain ⟨p, hpU₀⟩ :=
        Set.nonempty_iff_ne_empty.mpr (regularOpen_coe_ne_empty.mpr (hQ.ne_bot hU₀Q))
      obtain ⟨V₀, hV₀Q, hpV₀⟩ := hno p
      have hclV₀ : closure (V₀ : Set X) ⊆ U₀ := by
        rcases hQ.linear U₀ hU₀Q V₀ hV₀Q with rfl | h12 | h21
        · exact False.elim (hpV₀ (subset_closure hpU₀))
        · exact False.elim (hpV₀ (subset_closure (le_of_wellInsideOfContact h12 hpU₀)))
        · exact wellInsideOfContact_regularOpen_iff.mp h21
      let W₀ : Set X := (U₀ : Set X) \ closure (V₀ : Set X)
      have hdisjW₀ : ∀ W ∈ 𝒞, Disjoint W₀ W := by
        intro W hW; let W' : 𝒞 := ⟨W, hW⟩
        have hle : U₀ ≤ V_W W' := (hQ.le_total hU₀Q (hV_W W')).resolve_right (hnot W')
        rw [Set.disjoint_left]; intro y hyW₀ hyW
        have hWeq : W = (U_W W' : Set X) \ closure (V_W W' : Set X) := hW_eq W'
        rw [hWeq] at hyW; exact hyW.2 (subset_closure (hle hyW₀.1))
      have hmem𝒞 : W₀ ∈ 𝒞 := h𝒞max
        ⟨Set.insert_subset_iff.mpr ⟨⟨U₀, hU₀Q, V₀, hV₀Q, hclV₀, rfl, ⟨p, hpU₀, hpV₀⟩⟩, h𝒞sub⟩,
          h𝒞disj.insert fun W hW _ ↦ ⟨hdisjW₀ W hW, (hdisjW₀ W hW).symm⟩⟩
        (Set.subset_insert W₀ 𝒞) (Set.mem_insert W₀ 𝒞)
      exact Set.disjoint_left.mp (hdisjW₀ W₀ hmem𝒞) ⟨hpU₀, hpV₀⟩ ⟨hpU₀, hpV₀⟩
    obtain ⟨U₀, hU₀Q⟩ := hQ.nonempty
    obtain ⟨W₀⟩ := hcoinit U₀ hU₀Q
    have : Countable 𝒞 := h𝒞cnt.to_subtype
    have : Nonempty 𝒞 := ⟨W₀⟩
    obtain ⟨e, he⟩ := exists_surjective_nat 𝒞
    have hex_next : ∀ cur Vt : {U : RegularOpen X // U ∈ Q},
        ∃ nxt : {U : RegularOpen X // U ∈ Q},
          closure (nxt.1 : Set X) ⊆ cur.1 ∧ nxt.1 < cur.1 ∧ nxt.1 ≤ Vt.1 := by
      intro cur Vt
      let M : {U : RegularOpen X // U ∈ Q} := if cur.1 ≤ Vt.1 then cur else Vt
      have hM1 : M.1 ≤ cur.1 := by
        dsimp [M]
        split_ifs <;> first | exact le_rfl | exact (hQ.le_total cur.2 Vt.2).resolve_left ‹_›
      have hM2 : M.1 ≤ Vt.1 := by dsimp [M]; split_ifs <;> first | exact ‹_› | exact le_rfl
      obtain ⟨V', hV'Q, hnMV'⟩ := hmin M.1 M.2
      have hV'lt : V' < M.1 := lt_of_le_not_ge ((hQ.le_total M.2 hV'Q).resolve_left hnMV') hnMV'
      obtain ⟨U', hU'Q, hU'V'⟩ := hQ.exists_wellInside V' hV'Q
      have hU'le : U' ≤ V' := le_of_wellInsideOfContact hU'V'
      exact ⟨⟨U', hU'Q⟩, (wellInsideOfContact_regularOpen_iff.mp hU'V').trans
        (hV'lt.le.trans hM1), (hU'le.trans_lt hV'lt).trans_le hM1,
        (hU'le.trans hV'lt.le).trans hM2⟩
    let seq : ℕ → {U : RegularOpen X // U ∈ Q} :=
      Nat.rec ⟨U₀, hU₀Q⟩ fun n cur ↦ Classical.choose (hex_next cur ⟨V_W (e n), hV_W (e n)⟩)
    let U : ℕ → RegularOpen X := fun n ↦ (seq n).1
    have hstep_prop : ∀ n, closure (U (n + 1) : Set X) ⊆ U n ∧
        U (n + 1) < U n ∧ U (n + 1) ≤ V_W (e n) :=
      fun n ↦ Classical.choose_spec (hex_next (seq n) ⟨V_W (e n), hV_W (e n)⟩)
    have hU_anti : Antitone U := antitone_nat_of_succ_le fun n ↦ (hstep_prop n).2.1.le
    let P : ℕ → Set X := fun n ↦ (U n : Set X) \ closure (U (n + 1) : Set X)
    have hP_ne : ∀ n, (P n).Nonempty := by
      intro n; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hle : U n ≤ U (n + 1) := by
        change (U n : Set X) ⊆ (U (n + 1) : Set X)
        rw [← (U (n + 1)).interior_closure_coe, ← (U n).isOpen.interior_eq]
        exact interior_mono hemp
      exact not_lt_of_ge hle (hstep_prop n).2.1
    have hU_empty : ∀ p : X, ∃ n : ℕ, p ∉ closure (U n : Set X) := fun p ↦
      let ⟨U₁, hU₁Q, hpU₁⟩ := hno p
      let ⟨W, hVW⟩ := hcoinit U₁ hU₁Q
      let ⟨n, hn⟩ := he W
      ⟨n + 1, fun hmem ↦ hpU₁ (closure_mono ((hstep_prop n).2.2.trans (hn ▸ hVW)) hmem)⟩
    let A₀ : Set X := ⋃ k : ℕ, P (4 * k)
    let B₀ : Set X := ⋃ k : ℕ, P (4 * k + 2)
    have hA₀_open : IsOpen A₀ := isOpen_iUnion fun k ↦ (U (4 * k)).isOpen.sdiff isClosed_closure
    have hB₀_open : IsOpen B₀ :=
      isOpen_iUnion fun k ↦ (U (4 * k + 2)).isOpen.sdiff isClosed_closure
    let A : RegularOpen X := RegularOpen.ofSet A₀
    let B : RegularOpen X := RegularOpen.ofSet B₀
    have hAB : contactOfWellInside (RegularOpen.wellInside (X := X)) A B := by
      refine hQ.contact_of_forall_inf_ne_bot fun W hWQ ↦ ?_
      obtain ⟨W', hVW'⟩ := hcoinit W hWQ; obtain ⟨n, rfl⟩ := he W'
      have hle_W : ∀ m : ℕ, n + 1 ≤ m → U m ≤ W :=
        fun m hm ↦ (hU_anti hm).trans ((hstep_prop n).2.2.trans hVW')
      obtain ⟨x₁, hx₁⟩ := hP_ne (4 * (n + 1))
      obtain ⟨x₂, hx₂⟩ := hP_ne (4 * (n + 1) + 2)
      refine ⟨regularOpen_ne_bot_iff_nonempty.mpr ⟨x₁, hle_W (4 * (n + 1)) (by omega) hx₁.1, ?_⟩,
        regularOpen_ne_bot_iff_nonempty.mpr ⟨x₂, hle_W (4 * (n + 1) + 2) (by omega) hx₂.1, ?_⟩⟩
      · rw [RegularOpen.coe_ofSet]
        exact hA₀_open.subset_interior_closure (Set.mem_iUnion.mpr ⟨n + 1, hx₁⟩)
      · rw [RegularOpen.coe_ofSet]
        exact hB₀_open.subset_interior_closure (Set.mem_iUnion.mpr ⟨n + 1, hx₂⟩)
    rw [RegularOpen.contactOfWellInside_wellInside_iff] at hAB
    have hcl_ofSet : ∀ s : Set X, IsOpen s →
        closure (RegularOpen.ofSet s : Set X) = closure s := by
      intro s hs; rw [RegularOpen.coe_ofSet]
      exact Subset.antisymm isClosed_closure.closure_interior_subset
        (closure_mono hs.subset_interior_closure)
    rw [hcl_ofSet A₀ hA₀_open, hcl_ofSet B₀ hB₀_open] at hAB
    obtain ⟨p, hpA, hpB⟩ := hAB
    by_cases hp0 : p ∈ closure (U 0 : Set X)
    · let m₀ := Nat.find (hU_empty p)
      have hm₀_spec : p ∉ closure (U m₀ : Set X) := Nat.find_spec (hU_empty p)
      have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h ↦ hm₀_spec (h ▸ hp0)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
      have hpn : p ∈ closure (U n : Set X) := by
        by_contra hnot; have hle : m₀ ≤ n := Nat.find_le hnot; omega
      have hpn1 : p ∉ closure (U (n + 1) : Set X) := by simpa [hn] using hm₀_spec
      let O : Set X :=
        (closure (U (n + 1) : Set X))ᶜ ∩ (if 2 ≤ n then (U (n - 1) : Set X) else Set.univ)
      have hO_open : IsOpen O := isClosed_closure.isOpen_compl.inter
        (by split_ifs <;> first | exact (U (n - 1)).isOpen | exact isOpen_univ)
      have hpO : p ∈ O := ⟨hpn1, by
        split_ifs with hn2
        · exact ((by omega : (n - 1) + 1 = n) ▸ (hstep_prop (n - 1)).1) hpn
        · trivial⟩
      have hO_inter : ∀ m : ℕ, (O ∩ P m).Nonempty → m = n ∨ m + 1 = n := by
        rintro m ⟨y, hyO, hyP⟩; by_contra hnot
        rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
        · have hn2 : 2 ≤ n := by omega
          have hy2 := hyO.2; split_ifs at hy2
          exact hyP.2 (subset_closure (hU_anti (by omega : m + 1 ≤ n - 1) hy2))
        · exact hnot (Or.inr heq)
        · exact hyO.1 (subset_closure (hU_anti (by omega : n + 1 ≤ m) hyP.1))
      obtain ⟨y₁, hy₁O, _, ⟨k₁, rfl⟩, hy₁P⟩ := mem_closure_iff.mp hpA O hO_open hpO
      obtain ⟨y₂, hy₂O, _, ⟨k₂, rfl⟩, hy₂P⟩ := mem_closure_iff.mp hpB O hO_open hpO
      have hk₁ := hO_inter (4 * k₁) ⟨y₁, hy₁O, hy₁P⟩
      have hk₂ := hO_inter (4 * k₂ + 2) ⟨y₂, hy₂O, hy₂P⟩
      omega
    · exact hp0 (closure_mono (Set.iUnion_subset fun k ↦
        Set.sdiff_subset.trans (hU_anti (Nat.zero_le (4 * k)))) hpA)

/-- **Spatial Duality for CCC Concentric Spaces**: every concentric space `X` satisfying the
Suslin property (`HasSuslinProperty X`) is homeomorphic to the Grzegorczyk point space
`GrzPoint (PaperLib.Order.DeVries.contactOfWellInside (RegularOpen.wellInside (X := X)))`. -/
@[expose] noncomputable def grzPointHomeomorph (X : Type*) [_root_.TopologicalSpace X]
    [IsConcentricSpace X] (hX : HasSuslinProperty X) :
    X ≃ₜ GrzPoint (contactOfWellInside (RegularOpen.wellInside (X := X))) :=
  let toGrz : X → GrzPoint (contactOfWellInside (RegularOpen.wellInside (X := X))) := fun p ↦
    { toPFilter := _root_.Order.IsPFilter.toPFilter <|
        _root_.Order.IsPFilter.of_def (F := {U : RegularOpen X | p ∈ (U : Set X)}) ⟨⊤, trivial⟩
          (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
      isGrzPoint := by
        obtain ⟨Q, hQ, hpQ, hQbasis⟩ := exists_gRepresentative_regularOpen_at p
        refine ⟨Q, hQ, Set.ext fun U ↦ ?_⟩
        change p ∈ (U : Set X) ↔ ∃ V ∈ Q, V ≤ U
        exact ⟨fun hpU ↦ hQbasis U (U.isOpen.mem_nhds hpU), fun ⟨V, hVQ, hVU⟩ ↦ hVU (hpQ V hVQ)⟩ }
  have hinj : Function.Injective toGrz := by
    intro p₁ p₂ hp; by_contra hne
    have : T3Space X := IsConcentricSpace.t3Space
    have : T2Space X := inferInstance
    obtain ⟨U, _, hUo, _, hp₁U, hp₂V, hdisj⟩ := t2Space_iff_exists_disjoint_isRegularOpen.mp ‹_› hne
    have hp₁mem : (⟨U, hUo⟩ : RegularOpen X) ∈ toGrz p₁ := hp₁U
    rw [hp] at hp₁mem
    exact Set.disjoint_right.mp hdisj hp₂V hp₁mem
  have hsurj : Function.Surjective toGrz := by
    intro G; obtain ⟨p, hp⟩ := exists_focal_point_of_grzPoint hX G
    exact ⟨p, (G.eq_of_le fun U hUG ↦ hp U hUG).symm⟩
  let e : X ≃ GrzPoint (contactOfWellInside (RegularOpen.wellInside (X := X))) :=
    { toFun := toGrz, invFun := Function.surjInv hsurj,
      left_inv := Function.leftInverse_surjInv ⟨hinj, hsurj⟩,
      right_inv := Function.rightInverse_surjInv hsurj }
  have hopen : IsOpenMap toGrz := by
    intro O hO; rw [isOpen_iff_forall_mem_open]; rintro _ ⟨p, hpO, rfl⟩
    obtain ⟨U₀, hU₀reg, hpU₀, hU₀O⟩ :=
      IsConcentricSpace.exists_isRegularOpen_closure_subset (hO.mem_nhds hpO)
    refine ⟨GrzPoint.basicSet _ (⟨U₀, hU₀reg⟩ : RegularOpen X), ?_,
      GrzPoint.isOpen_basicSet _ _, hpU₀⟩
    rintro G' hG'; obtain ⟨p', rfl⟩ := hsurj G'; exact ⟨p', hU₀O (subset_closure hG'), rfl⟩
  { toEquiv := e
    continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨U, hs⟩ ↦ hs ▸ U.isOpen
    continuous_invFun := by
      rw [continuous_def]; intro s hs; change IsOpen (⇑e.symm ⁻¹' s)
      have himg : ⇑e.symm ⁻¹' s = toGrz '' s := by
        ext G; refine ⟨fun hG ↦ ⟨e.symm G, hG, e.apply_symm_apply G⟩, ?_⟩
        rintro ⟨x, hx, rfl⟩; change Function.surjInv hsurj (toGrz x) ∈ s
        rwa [Function.leftInverse_surjInv ⟨hinj, hsurj⟩ x]
      rw [himg]; exact hopen s hs }

@[simp, grind =]
lemma mem_grzPointHomeomorph_apply {X : Type*} [_root_.TopologicalSpace X] [IsConcentricSpace X]
    (hX : HasSuslinProperty X) (p : X) (U : RegularOpen X) :
    U ∈ grzPointHomeomorph X hX p ↔ p ∈ (U : Set X) := Iff.rfl

end SpatialDuality

end PaperLib.TopologicalSpace

/-! ### Positive and separation witnesses -/

namespace PaperLib.BooleanContactAlgebra

open _root_.TopologicalSpace PaperLib.Order.DeVries

section Witnesses

/-- If a Grzegorczyk contact algebra `(B, C)` contains a nontrivial element `x ∉ {⊥, ⊤}`,
then `GrzPoint C` is nontrivial (`Nontrivial (GrzPoint C)`). -/
theorem GrzPoint.nontrivial_of_exists_ne_bot_ne_top {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} [IsGrzegorczykContact C] (h : ∃ x : B, x ≠ ⊥ ∧ x ≠ ⊤) :
    Nontrivial (GrzPoint C) := by
  obtain ⟨x, hxbot, hxtop⟩ := h
  obtain ⟨G₁, hxG₁⟩ := exists_grzPoint_mem (C := C) hxbot
  obtain ⟨G₂, hxcG₂⟩ := exists_grzPoint_mem (C := C) (compl_eq_bot.not.mpr hxtop)
  exact ⟨G₁, G₂, fun heq ↦ G₂.bot_notMem
    ((inf_compl_eq_bot (a := x)) ▸ G₂.inf_mem (heq ▸ hxG₁) hxcG₂)⟩

/-- Positive witness on `ℝ`: canonical homeomorphism between `ℝ` and the Grzegorczyk point space
of `RegularOpen ℝ`. -/
@[expose] noncomputable def GrzPoint.realHomeomorph :
    ℝ ≃ₜ GrzPoint (contactOfWellInside
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := ℝ))) :=
  have : IsConcentricSpace ℝ := isConcentricSpace_real
  PaperLib.TopologicalSpace.grzPointHomeomorph ℝ hasSuslinProperty_real

/-- Positive witness on `ℝ`: the Grzegorczyk point space of `RegularOpen ℝ` is nontrivial,
concentric, has the Suslin property, and is homeomorphic to `ℝ`. -/
private theorem GrzPoint.real_witnesses :
    let C := contactOfWellInside (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := ℝ))
    Nontrivial (GrzPoint C) ∧ IsConcentricSpace (GrzPoint C) ∧
      HasSuslinProperty (GrzPoint C) ∧ Nonempty (ℝ ≃ₜ GrzPoint C) := by
  have : IsConcentricSpace ℝ := isConcentricSpace_real
  exact ⟨GrzPoint.realHomeomorph.injective.nontrivial, inferInstance,
    hasSuslinProperty_real.of_continuous_surjective
      GrzPoint.realHomeomorph.continuous GrzPoint.realHomeomorph.surjective,
    ⟨GrzPoint.realHomeomorph⟩⟩

/-- Separation witness: on `Bool × Bool`, `maxContact (Bool × Bool)` is a Boolean contact
relation (`IsContactRelation`) that fails to be a Grzegorczyk contact relation
(`¬ IsGrzegorczykContact`). -/
theorem not_isGrzegorczykContact_maxContact_bool_prod :
    ¬ IsGrzegorczykContact (maxContact (Bool × Bool)) := by
  intro h
  obtain ⟨Q, hQ, hxQ⟩ := @exists_gRepresentative_mem (Bool × Bool) _
    (maxContact (Bool × Bool)) h (true, false) (by decide)
  obtain ⟨v, hvQ, hvx⟩ := hQ.exists_wellInside (true, false) hxQ
  rw [wellInsideOfContact_iff, maxContact_iff, not_and_or, not_not, not_not] at hvx
  rcases hvx with rfl | hbot
  · exact hQ.bot_notMem hvQ
  · exact absurd hbot (by decide)

end Witnesses

end PaperLib.BooleanContactAlgebra
