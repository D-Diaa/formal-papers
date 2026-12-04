module

public import PaperLib.Order.Ladder.Ideal
public import PaperLib.Order.Frame.Regular
public import PaperLib.Topology.Order.ScottLawson

import Mathlib.Order.Bounds.OrderIso

/-!
# Ladder Way-Below, Generalized Continuity, Openness, Stability, and Algebraicity

This module develops generalized domain-theoretic continuity and algebraicity parameterized by
discrete ladders (`Order.Ladder`), building on `PaperLib.Order.Ladder.Defs` and
`PaperLib.Order.Ladder.Ideal`:

- `Order.LadderWayBelow`: the `α`-way-below relation `x ≪_α y`, sections `Order.twoHeadDownSet`
  and `Order.twoHeadUpSet`, order compatibility, ladder monotonicity, and `OrderIso` invariance.
- `Order.IsLadderContinuous`: `α`-continuous posets, `Order.twoHeadDown`, the adjunction string
  `twoHeadDown α P ⊣ LadderIdeal.liftHom hP OrderHom.id ⊣ LadderIdeal.principalHom α P`
  (`Order.isLadderContinuous_iff_exists_galoisConnection`), interpolation
  (`Order.LadderWayBelow.exists_between`), and `OrderIso` invariance.
- `Order.IsLadderOpen`, `Order.IsLadderClosed`, `Order.IsLadderCoOpen`: `α`-open, `α`-closed, and
  `α`-co-open sets, union closure, preimages under `PreservesLadderFilteredSup`, and the way-below
  basis characterization on `α`-continuous posets.
- Base cases at `Order.Ladder.all` (`∞`) and `Order.Ladder.finite` (`ω`), recovering `≤` and
  continuous dcpos (`Order.IsDirectedComplete`, `Order.IsContinuousPreorder`, `Order.WayBelow`).
- `Order.IsLadderStablyContinuous`, `Order.IsLadderCompact`, `Order.LadderCompactElements`, and
  `Order.IsLadderAlgebraic`: `α`-stable `β`-continuity (`PreservesLadderInf α (twoHeadDown β P)`),
  `β`-compact elements, ideal algebraicity (`Order.ladderCompactElementsIdealOrderIso`), and the
  characterization of `β`-algebraic posets (`Order.isLadderAlgebraic_iff`).

## Main declarations

- `Order.LadderWayBelow`, `Order.twoHeadDownSet`, `Order.twoHeadUpSet`, `Order.LadderWayBelow.le`,
  `Order.LadderWayBelow.mono`, `Order.LadderWayBelow.of_le`, `OrderIso.ladderWayBelow_iff`.
- `Order.IsLadderContinuous`, `Order.twoHeadDown`,
  `Order.galoisConnection_liftHom_principalHom`, `Order.galoisConnection_twoHeadDown_liftHom`,
  `Order.isLadderContinuous_iff_exists_galoisConnection`, `Order.LadderWayBelow.exists_between`,
  `Order.IsLadderContinuous.of_orderIso`, `Order.isLadderContinuous_iff_of_orderIso`.
- `Order.IsLadderOpen`, `Order.IsLadderClosed`, `Order.IsLadderCoOpen`,
  `Order.isLadderOpen_twoHeadUpSet`, `Order.isLadderOpen_iff_exists_wayBelow`,
  `Order.isLadderOpen_iff_eq_biUnion_twoHeadUpSet`.
- `Order.isLadderFiltered_all_iff`, `Order.hasLadderFilteredSup_all`,
  `Order.ladderWayBelow_all_iff`, `Order.isLadderContinuous_all`, `Order.isLadderOpen_all_iff`,
  `Order.isLadderFiltered_finite_iff`, `Order.hasLadderFilteredSup_finite_iff`,
  `Order.ladderWayBelow_finite_iff`, `Order.isLadderContinuous_finite_iff`,
  `Order.isLadderOpen_finite_iff`.
- `Order.IsLadderStablyContinuous`, `Order.isLadderStablyContinuous_iff_preservesLadderInf`,
  `Order.IsLadderCompact`, `Order.LadderCompactElements`, `Order.IsLadderAlgebraic`,
  `Order.isLadderContinuous_ladderIdeal`, `Order.ladderWayBelow_ladderIdeal_iff`,
  `Order.isLadderCompact_ladderIdeal_iff`, `Order.ladderCompactElementsIdealOrderIso`,
  `Order.isLadderAlgebraic_iff_exists_isLadderCompact_between`, `Order.isLadderAlgebraic_iff`.
-/

@[expose] public section

namespace Order

universe u

section Helpers

private theorem range_subtype_orderHom {P : Type u} [Preorder P] (S : Set P) :
    Set.range (OrderEmbedding.subtype (· ∈ S)).toOrderHom = S := by
  ext p; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

private theorem isLadderFilteredOn_range {α : Ladder.{u}} {I P : Type u} [Preorder I] [Preorder P]
    (hI : IsLadderFiltered α I) (f : I →o P) : IsLadderFilteredOn α (Set.range f) := by
  intro J hJ g hg; classical
  choose idx hidx using hg; obtain ⟨k, hk⟩ := hI.bddAbove hJ idx
  exact ⟨f k, ⟨k, rfl⟩, fun j ↦ (hidx j).symm.le.trans (f.monotone (hk j))⟩

private theorem isLadderFiltered_punit (α : Ladder.{u}) : IsLadderFiltered α PUnit.{u + 1} :=
  ⟨fun _ _ ↦ ⟨PUnit.unit, fun _ ↦ le_rfl⟩⟩

end Helpers

/-! ### Ladder Way-Below Relation -/

section WayBelow

/-- In a preorder `P`, `x` is *`α`-way below* `y` (`LadderWayBelow α x y`) if every `α`-filtered
monotone diagram `f : I →o P` with least upper bound `u ≥ y` has a term `f i ≥ x`. -/
def LadderWayBelow (α : Ladder.{u}) {P : Type u} [Preorder P] (x y : P) : Prop :=
  ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I → ∀ (f : I →o P) (u : P),
    IsLUB (Set.range f) u → y ≤ u → ∃ i : I, x ≤ f i

/-- Unfolding equation for `Order.LadderWayBelow`. -/
theorem ladderWayBelow_def (α : Ladder.{u}) {P : Type u} [Preorder P] (x y : P) :
    LadderWayBelow α x y = (∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I →
      ∀ (f : I →o P) (u : P), IsLUB (Set.range f) u → y ≤ u → ∃ i : I, x ≤ f i) := rfl

/-- Characterization of `Order.LadderWayBelow`. -/
@[simp, grind =]
theorem ladderWayBelow_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {x y : P} :
    LadderWayBelow α x y ↔ ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I →
      ∀ (f : I →o P) (u : P), IsLUB (Set.range f) u → y ≤ u → ∃ i : I, x ≤ f i := Iff.rfl

/-- Set-based characterization of `Order.LadderWayBelow` via `α`-filtered subsets. -/
theorem ladderWayBelow_iff_set {α : Ladder.{u}} {P : Type u} [Preorder P] {x y : P} :
    LadderWayBelow α x y ↔
      ∀ ⦃S : Set P⦄, IsLadderFilteredOn α S → ∀ (u : P), IsLUB S u → y ≤ u → ∃ s ∈ S, x ≤ s := by
  refine ⟨fun h S hS u hu hyu ↦ ?_, fun h _ _ hI f u hu hyu ↦ ?_⟩
  · let f : ↥S →o P := (OrderEmbedding.subtype (· ∈ S)).toOrderHom
    obtain ⟨⟨s, hsS⟩, hxs⟩ := h hS.isLadderFiltered f u (by rwa [range_subtype_orderHom]) hyu
    exact ⟨s, hsS, hxs⟩
  · obtain ⟨s, ⟨i, rfl⟩, hxs⟩ := h (isLadderFilteredOn_range hI f) u hu hyu; exact ⟨i, hxs⟩

/-- Characterization of `Order.LadderWayBelow` via `Order.ladderFilteredSup`. -/
theorem ladderWayBelow_iff_filteredSup {α : Ladder.{u}} {P : Type u} [PartialOrder P]
    (hP : HasLadderFilteredSup α P) {x y : P} :
    LadderWayBelow α x y ↔
      ∀ ⦃I : Type u⦄ [Preorder I] (hI : IsLadderFiltered α I) (f : I →o P),
        y ≤ ladderFilteredSup α hP hI f → ∃ i : I, x ≤ f i :=
  ⟨fun h _ _ hI f hy ↦ h hI f (ladderFilteredSup α hP hI f) (isLUB_ladderFilteredSup hP hI f) hy,
    fun h _ _ hI f _ hu hyu ↦ h hI f (ladderFilteredSup_eq_of_isLUB hP hI hu ▸ hyu)⟩

/-- In any preorder, `LadderWayBelow α x y` implies `x ≤ y`. -/
theorem LadderWayBelow.le {α : Ladder.{u}} {P : Type u} [Preorder P] {x y : P}
    (h : LadderWayBelow α x y) : x ≤ y := by
  let f : PUnit.{u + 1} →o P := OrderHom.const PUnit.{u + 1} y
  have hlub : IsLUB (Set.range f) y :=
    ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun _ hb ↦ hb ⟨PUnit.unit, rfl⟩⟩
  exact (h (isLadderFiltered_punit α) f y hlub le_rfl).choose_spec

/-- `LadderWayBelow α` is antitone in its first argument and monotone in its second argument. -/
theorem LadderWayBelow.mono {α : Ladder.{u}} {P : Type u} [Preorder P] {x' x y y' : P}
    (hx : x' ≤ x) (hxy : LadderWayBelow α x y) (hy : y ≤ y') : LadderWayBelow α x' y' :=
  fun _ _ hI f u hu hy'u ↦ let ⟨i, hxi⟩ := hxy hI f u hu (hy.trans hy'u); ⟨i, hx.trans hxi⟩

/-- Upward monotonicity of `LadderWayBelow` in the ladder parameter. -/
theorem LadderWayBelow.of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β)
    {x y : P} (h : LadderWayBelow α x y) : LadderWayBelow β x y :=
  fun _ _ hI f u hu hyu ↦ h (hI.of_le hαβ) f u hu hyu

/-- `LadderWayBelow` is invariant under order isomorphisms. -/
theorem _root_.OrderIso.ladderWayBelow_iff {α : Ladder.{u}} {P Q : Type u} [Preorder P]
    [Preorder Q] (e : P ≃o Q) {x y : P} :
    LadderWayBelow α (e x) (e y) ↔ LadderWayBelow α x y := by
  have fwd : ∀ {A B : Type u} [Preorder A] [Preorder B] (e' : A ≃o B) {a b : A},
      LadderWayBelow α a b → LadderWayBelow α (e' a) (e' b) := by
    intro A B _ _ e' a b hab I _ hI f u hu hbu
    let f' : I →o A := (e'.symm : B →o A).comp f
    have hu' : IsLUB (Set.range f') (e'.symm u) := by
      have himg : e'.symm '' Set.range f = Set.range f' := by ext z; simp [f']
      exact himg ▸ e'.symm.isLUB_image'.mpr hu
    obtain ⟨i, hai⟩ := hab hI f' (e'.symm u) hu' (e'.le_symm_apply.mpr hbu)
    exact ⟨i, e'.le_symm_apply.mp hai⟩
  exact ⟨fun h ↦ by simpa only [e.symm_apply_apply] using fwd e.symm h, fwd e⟩

/-- The lower `α`-way-below section `{x : P | LadderWayBelow α x y}`. -/
def twoHeadDownSet (α : Ladder.{u}) {P : Type u} [Preorder P] (y : P) : Set P :=
  {x | LadderWayBelow α x y}

/-- Unfolding equation for `Order.twoHeadDownSet`. -/
theorem twoHeadDownSet_def (α : Ladder.{u}) {P : Type u} [Preorder P] (y : P) :
    twoHeadDownSet α y = {x | LadderWayBelow α x y} := rfl

/-- Membership characterization for `Order.twoHeadDownSet`. -/
@[simp, grind =]
theorem mem_twoHeadDownSet_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {x y : P} :
    x ∈ twoHeadDownSet α y ↔ LadderWayBelow α x y := Iff.rfl

/-- For every `y : P`, `twoHeadDownSet α y` is a lower set. -/
theorem isLowerSet_twoHeadDownSet (α : Ladder.{u}) {P : Type u} [Preorder P] (y : P) :
    IsLowerSet (twoHeadDownSet α y) := fun _ _ hba hxy ↦ hxy.mono hba le_rfl

/-- The upper `α`-way-below cone `{y : P | LadderWayBelow α x y}`. -/
def twoHeadUpSet (α : Ladder.{u}) {P : Type u} [Preorder P] (x : P) : Set P :=
  {y | LadderWayBelow α x y}

/-- Unfolding equation for `Order.twoHeadUpSet`. -/
theorem twoHeadUpSet_def (α : Ladder.{u}) {P : Type u} [Preorder P] (x : P) :
    twoHeadUpSet α x = {y | LadderWayBelow α x y} := rfl

/-- Membership characterization for `Order.twoHeadUpSet`. -/
@[simp, grind =]
theorem mem_twoHeadUpSet_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {x y : P} :
    y ∈ twoHeadUpSet α x ↔ LadderWayBelow α x y := Iff.rfl

/-- For every `x : P`, `twoHeadUpSet α x` is an upper set. -/
theorem isUpperSet_twoHeadUpSet (α : Ladder.{u}) {P : Type u} [Preorder P] (x : P) :
    IsUpperSet (twoHeadUpSet α x) := fun _ _ hab hxa ↦ hxa.mono le_rfl hab

end WayBelow

/-! ### Ladder Continuity -/

section Continuity

/-- A partial order `P` is *`α`-continuous* if `P` has `α`-filtered suprema and every element
`y : P` is the least upper bound of its `α`-filtered lower `α`-way-below section
`twoHeadDownSet α y`. -/
class IsLadderContinuous (α : Ladder.{u}) (P : Type u) [PartialOrder P] : Prop where
  /-- `P` has `α`-filtered suprema. -/
  hasLadderFilteredSup : HasLadderFilteredSup α P
  /-- Each `twoHeadDownSet α y` is `α`-filtered. -/
  isLadderFilteredOn_twoHeadDownSet : ∀ y : P, IsLadderFilteredOn α (twoHeadDownSet α y)
  /-- Each element `y : P` is the least upper bound of `twoHeadDownSet α y`. -/
  isLUB_twoHeadDownSet : ∀ y : P, IsLUB (twoHeadDownSet α y) y

/-- Unfolding characterization of `Order.IsLadderContinuous`. -/
@[grind =]
theorem isLadderContinuous_iff {α : Ladder.{u}} {P : Type u} [PartialOrder P] :
    IsLadderContinuous α P ↔
      HasLadderFilteredSup α P ∧
        (∀ y : P, IsLadderFilteredOn α (twoHeadDownSet α y)) ∧
        (∀ y : P, IsLUB (twoHeadDownSet α y) y) :=
  ⟨fun h ↦ ⟨h.hasLadderFilteredSup, h.isLadderFilteredOn_twoHeadDownSet, h.isLUB_twoHeadDownSet⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- In an `α`-continuous poset `P`, the monotone map sending `y : P` to `twoHeadDownSet α y`. -/
def twoHeadDown (α : Ladder.{u}) (P : Type u) [PartialOrder P] [IsLadderContinuous α P] :
    P →o LadderIdeal α P where
  toFun y := LadderIdeal.ofSet (twoHeadDownSet α y)
    ⟨isLowerSet_twoHeadDownSet α y, IsLadderContinuous.isLadderFilteredOn_twoHeadDownSet y⟩
  monotone' _ _ hyz _ hxy := hxy.mono le_rfl hyz

/-- Underlying set of `Order.twoHeadDown α P y`. -/
@[simp]
theorem coe_twoHeadDown {α : Ladder.{u}} {P : Type u} [PartialOrder P] [IsLadderContinuous α P]
    (y : P) : (twoHeadDown α P y : Set P) = twoHeadDownSet α y := rfl

/-- Membership characterization for `Order.twoHeadDown α P y`. -/
@[simp]
theorem mem_twoHeadDown_iff {α : Ladder.{u}} {P : Type u} [PartialOrder P]
    [IsLadderContinuous α P] {x y : P} : x ∈ twoHeadDown α P y ↔ LadderWayBelow α x y := Iff.rfl

/-- For any poset `P` with `α`-filtered suprema, `LadderIdeal.liftHom hP OrderHom.id` is left
adjoint to `LadderIdeal.principalHom α P`. -/
theorem galoisConnection_liftHom_principalHom (α : Ladder.{u}) {P : Type u} [PartialOrder P]
    (hP : HasLadderFilteredSup α P) :
    GaloisConnection (LadderIdeal.liftHom hP OrderHom.id) (LadderIdeal.principalHom α P) := by
  intro I p
  rw [LadderIdeal.liftHom_apply, ladderFilteredSup_le_iff, LadderIdeal.coe_principalHom,
    LadderIdeal.le_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h hx⟩

/-- In an `α`-continuous poset `P`, `Order.twoHeadDown α P` is left adjoint to
`LadderIdeal.liftHom IsLadderContinuous.hasLadderFilteredSup OrderHom.id`. -/
theorem galoisConnection_twoHeadDown_liftHom (α : Ladder.{u}) (P : Type u) [PartialOrder P]
    [IsLadderContinuous α P] :
    GaloisConnection (twoHeadDown α P)
      (LadderIdeal.liftHom IsLadderContinuous.hasLadderFilteredSup OrderHom.id) := by
  intro y I
  let hP := IsLadderContinuous.hasLadderFilteredSup (α := α) (P := P)
  let g : ↥(I : Set P) →o P :=
    OrderHom.id.comp (OrderEmbedding.subtype (· ∈ (I : Set P))).toOrderHom
  have hglub : IsLUB (Set.range g) (LadderIdeal.liftHom hP OrderHom.id I) := by
    rw [LadderIdeal.liftHom_apply]; exact isLUB_ladderFilteredSup hP I.isLadderFiltered g
  refine ⟨fun hyI ↦ (IsLadderContinuous.isLUB_twoHeadDownSet (α := α) y).2 fun x hx ↦
    hglub.1 ⟨⟨x, hyI hx⟩, rfl⟩, fun hy x hx ↦ ?_⟩
  obtain ⟨z, hxz⟩ := hx I.isLadderFiltered g (LadderIdeal.liftHom hP OrderHom.id I) hglub hy
  exact I.isLowerSet hxz z.2

/-- A poset `P` is `α`-continuous if and only if `P` has `α`-filtered suprema and
`LadderIdeal.liftHom hP OrderHom.id : LadderIdeal α P →o P` admits a left adjoint. -/
theorem isLadderContinuous_iff_exists_galoisConnection {α : Ladder.{u}} {P : Type u}
    [PartialOrder P] :
    IsLadderContinuous α P ↔
      ∃ (hP : HasLadderFilteredSup α P) (f : P →o LadderIdeal α P),
        GaloisConnection f (LadderIdeal.liftHom hP OrderHom.id) := by
  refine ⟨fun _ ↦ ⟨IsLadderContinuous.hasLadderFilteredSup, twoHeadDown α P,
    galoisConnection_twoHeadDown_liftHom α P⟩, ?_⟩
  rintro ⟨hP, f, hgc⟩
  let s := LadderIdeal.liftHom hP OrderHom.id
  have hfeq : ∀ y : P, (f y : Set P) = twoHeadDownSet α y := fun y ↦ by
    ext x; constructor
    · intro hxf I _ hI g u hu hyu
      let J := LadderIdeal.filteredSup hI ((LadderIdeal.principalHom α P).comp g)
      have hJlub : IsLUB (J : Set P) u :=
        ⟨fun z hz ↦ let ⟨i, hi⟩ := (LadderIdeal.mem_filteredSup hI _).mp hz
          (LadderIdeal.mem_principal.mp hi).trans (hu.1 ⟨i, rfl⟩),
         fun b hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb ((LadderIdeal.mem_filteredSup hI _).mpr
           ⟨i, LadderIdeal.mem_principal.mpr le_rfl⟩))⟩
      have hJs : s J = u := by
        have h1 : IsLUB (Set.range (OrderHom.id.comp
            (OrderEmbedding.subtype (· ∈ (J : Set P))).toOrderHom)) u := by
          simpa [OrderHom.id_comp, range_subtype_orderHom] using hJlub
        exact ladderFilteredSup_eq_of_isLUB hP J.isLadderFiltered h1
      obtain ⟨i, hi⟩ := (LadderIdeal.mem_filteredSup hI _).mp (((hgc y J).mpr (hJs ▸ hyu)) hxf)
      exact ⟨i, LadderIdeal.mem_principal.mp hi⟩
    · intro hxy
      let g : ↥(f y : Set P) →o P :=
        OrderHom.id.comp (OrderEmbedding.subtype (· ∈ (f y : Set P))).toOrderHom
      have hglub : IsLUB (Set.range g) (s (f y)) := by
        rw [LadderIdeal.liftHom_apply]; exact isLUB_ladderFilteredSup hP (f y).isLadderFiltered g
      obtain ⟨z, hxz⟩ := hxy (f y).isLadderFiltered g (s (f y)) hglub (hgc.le_u_l y)
      exact (f y).isLowerSet hxz z.2
  refine ⟨hP, fun y ↦ hfeq y ▸ (f y).isLadderFilteredOn, fun y ↦ ⟨fun x hx ↦ hx.le, fun b hb ↦ ?_⟩⟩
  have hsb : s (f y) ≤ b := by
    rw [LadderIdeal.liftHom_apply, ladderFilteredSup_le_iff]
    exact fun ⟨x, hx⟩ ↦ hb ((hfeq y) ▸ hx)
  exact (hgc.le_u_l y).trans hsb

/-- **Ladder Way-Below Interpolation**: in any `α`-continuous poset `P`, if `LadderWayBelow α x z`,
then there exists `y : P` with `LadderWayBelow α x y` and `LadderWayBelow α y z`. -/
theorem LadderWayBelow.exists_between {α : Ladder.{u}} {P : Type u} [PartialOrder P]
    [IsLadderContinuous α P] {x z : P} (hxz : LadderWayBelow α x z) :
    ∃ y : P, LadderWayBelow α x y ∧ LadderWayBelow α y z := by
  let I := ↥(twoHeadDownSet α z)
  have hI : IsLadderFiltered α I := IsLadderFilteredOn.isLadderFiltered
    (IsLadderContinuous.isLadderFilteredOn_twoHeadDownSet (α := α) z)
  let g : I →o LadderIdeal α P :=
    (twoHeadDown α P).comp (OrderEmbedding.subtype (· ∈ twoHeadDownSet α z)).toOrderHom
  let J : LadderIdeal α P := LadderIdeal.filteredSup hI g
  have hJlub : IsLUB (J : Set P) z :=
    ⟨fun w hw ↦ let ⟨y, hy⟩ := (LadderIdeal.mem_filteredSup hI g).mp hw; hy.le.trans y.2.le,
     fun b hb ↦ (IsLadderContinuous.isLUB_twoHeadDownSet (α := α) z).2 fun y hy ↦
       (IsLadderContinuous.isLUB_twoHeadDownSet (α := α) y).2 fun w hw ↦
         hb ((LadderIdeal.mem_filteredSup hI g).mpr ⟨⟨y, hy⟩, hw⟩)⟩
  let ι : ↥(J : Set P) →o P := (OrderEmbedding.subtype (· ∈ (J : Set P))).toOrderHom
  have hιlub : IsLUB (Set.range ι) z := by rwa [range_subtype_orderHom]
  obtain ⟨⟨w, hwJ⟩, hxw⟩ := hxz J.isLadderFiltered ι z hιlub le_rfl
  obtain ⟨⟨y, hyz⟩, hwy⟩ := (LadderIdeal.mem_filteredSup hI g).mp hwJ
  exact ⟨y, hwy.mono hxw le_rfl, hyz⟩

/-- `IsLadderContinuous α` transfers along an order isomorphism. -/
theorem IsLadderContinuous.of_orderIso {α : Ladder.{u}} {P Q : Type u} [PartialOrder P]
    [PartialOrder Q] [IsLadderContinuous α P] (e : P ≃o Q) : IsLadderContinuous α Q := by
  have himg_down : ∀ q : Q, twoHeadDownSet α q = e '' twoHeadDownSet α (e.symm q) := fun q ↦ by
    ext y
    refine ⟨fun hyq ↦ ⟨e.symm y, e.symm.ladderWayBelow_iff.mpr hyq, e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hxq, rfl⟩
    simpa only [mem_twoHeadDownSet_iff, e.apply_symm_apply] using
      (e.ladderWayBelow_iff (x := x) (y := e.symm q)).mpr hxq
  refine ⟨fun I _ hI f ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsLadderContinuous.hasLadderFilteredSup hI ((e.symm : Q →o P).comp f)
    have himg : e '' Set.range ((e.symm : Q →o P).comp f) = Set.range f := by ext q; simp
    exact ⟨e u, himg ▸ e.isLUB_image'.mpr hu⟩
  · rw [himg_down q]
    intro J hJ g hg
    have hg' : ∀ j : J, e.symm (g j) ∈ twoHeadDownSet α (e.symm q) := fun j ↦ by
      obtain ⟨x, hx, hxj⟩ := hg j; rwa [← hxj, e.symm_apply_apply]
    obtain ⟨u, hu, hgu⟩ := IsLadderContinuous.isLadderFilteredOn_twoHeadDownSet
      (α := α) (e.symm q) hJ (fun j ↦ e.symm (g j)) hg'
    exact ⟨e u, ⟨u, hu, rfl⟩, fun j ↦ e.symm_apply_le.mp (hgu j)⟩
  · rw [himg_down q]
    simpa only [e.apply_symm_apply] using
      e.isLUB_image'.mpr (IsLadderContinuous.isLUB_twoHeadDownSet (α := α) (e.symm q))

/-- `α`-continuity is invariant under order isomorphism. -/
theorem isLadderContinuous_iff_of_orderIso {α : Ladder.{u}} {P Q : Type u} [PartialOrder P]
    [PartialOrder Q] (e : P ≃o Q) : IsLadderContinuous α P ↔ IsLadderContinuous α Q :=
  ⟨fun _ ↦ IsLadderContinuous.of_orderIso e, fun _ ↦ IsLadderContinuous.of_orderIso e.symm⟩

end Continuity

/-! ### Ladder Openness, Closedness, and Co-Openness -/

section OpenClosedCoOpen

/-- A subset `U` of a preorder `P` is *`α`-open* if it is an upper set and whenever an `α`-filtered
monotone diagram has a least upper bound in `U`, at least one term lies in `U`. -/
def IsLadderOpen (α : Ladder.{u}) {P : Type u} [Preorder P] (U : Set P) : Prop :=
  IsUpperSet U ∧ ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I → ∀ (f : I →o P) (u : P),
    IsLUB (Set.range f) u → u ∈ U → ∃ i : I, f i ∈ U

/-- Unfolding equation for `Order.IsLadderOpen`. -/
theorem isLadderOpen_def (α : Ladder.{u}) {P : Type u} [Preorder P] (U : Set P) :
    IsLadderOpen α U = (IsUpperSet U ∧ ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I →
      ∀ (f : I →o P) (u : P), IsLUB (Set.range f) u → u ∈ U → ∃ i : I, f i ∈ U) := rfl

/-- Characterization of `Order.IsLadderOpen`. -/
@[simp, grind =]
theorem isLadderOpen_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {U : Set P} :
    IsLadderOpen α U ↔ IsUpperSet U ∧ ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I →
      ∀ (f : I →o P) (u : P), IsLUB (Set.range f) u → u ∈ U → ∃ i : I, f i ∈ U := Iff.rfl

/-- Set-based characterization of `Order.IsLadderOpen` via `α`-filtered subsets. -/
theorem isLadderOpen_iff_set {α : Ladder.{u}} {P : Type u} [Preorder P] {U : Set P} :
    IsLadderOpen α U ↔ IsUpperSet U ∧ ∀ ⦃S : Set P⦄, IsLadderFilteredOn α S →
      ∀ (u : P), IsLUB S u → u ∈ U → ∃ s ∈ S, s ∈ U := by
  refine and_congr_right fun _ ↦ ⟨fun h S hS u hu huU ↦ ?_, fun h _ _ hI f u hu huU ↦ ?_⟩
  · let f : ↥S →o P := (OrderEmbedding.subtype (· ∈ S)).toOrderHom
    obtain ⟨⟨s, hsS⟩, hsU⟩ := h hS.isLadderFiltered f u (by rwa [range_subtype_orderHom]) huU
    exact ⟨s, hsS, hsU⟩
  · obtain ⟨s, ⟨i, rfl⟩, hsU⟩ := h (isLadderFilteredOn_range hI f) u hu huU; exact ⟨i, hsU⟩

/-- The empty set is `α`-open for every ladder `α`. -/
theorem isLadderOpen_empty (α : Ladder.{u}) (P : Type u) [Preorder P] :
    IsLadderOpen α (∅ : Set P) := ⟨isUpperSet_empty, fun _ _ _ _ _ _ hu ↦ hu.elim⟩

/-- Arbitrary unions of `α`-open sets are `α`-open. -/
theorem isLadderOpen_sUnion {α : Ladder.{u}} {P : Type u} [Preorder P] {𝒮 : Set (Set P)}
    (h𝒮 : ∀ U ∈ 𝒮, IsLadderOpen α U) : IsLadderOpen α (⋃₀ 𝒮) := by
  refine ⟨isUpperSet_sUnion fun U hU ↦ (h𝒮 U hU).1, fun _ _ hI f u hu huS ↦ ?_⟩
  obtain ⟨U, hU𝒮, huU⟩ := Set.mem_sUnion.mp huS
  obtain ⟨i, hiU⟩ := (h𝒮 U hU𝒮).2 hI f u hu huU
  exact ⟨i, Set.mem_sUnion.mpr ⟨U, hU𝒮, hiU⟩⟩

/-- Indexed unions of `α`-open sets are `α`-open. -/
theorem isLadderOpen_iUnion {α : Ladder.{u}} {P : Type u} [Preorder P] {ι : Sort*}
    {U : ι → Set P} (hU : ∀ i, IsLadderOpen α (U i)) : IsLadderOpen α (⋃ i, U i) :=
  isLadderOpen_sUnion (by rintro _ ⟨i, rfl⟩; exact hU i)

/-- Upward monotonicity of `IsLadderOpen` in the ladder parameter. -/
theorem isLadderOpen_of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β) {U : Set P}
    (hU : IsLadderOpen α U) : IsLadderOpen β U :=
  ⟨hU.1, fun _ _ hI f u hu huU ↦ hU.2 (hI.of_le hαβ) f u hu huU⟩

/-- Preimages of `α`-open sets under maps preserving `α`-filtered suprema are `α`-open. -/
theorem isLadderOpen_preimage {α : Ladder.{u}} {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} (hf : PreservesLadderFilteredSup α f) {U : Set Q} (hU : IsLadderOpen α U) :
    IsLadderOpen α (f ⁻¹' U) := by
  refine ⟨fun _ _ hxy hx ↦ hU.1 (hf.monotone hxy) hx, fun _ _ hI g u hu hu_mem ↦ ?_⟩
  let fg : _ →o Q := ⟨f ∘ g, hf.monotone.comp g.monotone⟩
  exact hU.2 hI fg (f u) (by simpa [fg, Set.range_comp] using hf hI g u hu) hu_mem

/-- A subset `C` of a preorder `P` is *`α`-closed* if its complement `Cᶜ` is `α`-open. -/
def IsLadderClosed (α : Ladder.{u}) {P : Type u} [Preorder P] (C : Set P) : Prop :=
  IsLadderOpen α Cᶜ

/-- Unfolding equation for `Order.IsLadderClosed`. -/
theorem isLadderClosed_def (α : Ladder.{u}) {P : Type u} [Preorder P] (C : Set P) :
    IsLadderClosed α C = IsLadderOpen α Cᶜ := rfl

/-- Characterization of `Order.IsLadderClosed` via lower sets closed under `α`-filtered sups. -/
@[grind =]
theorem isLadderClosed_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {C : Set P} :
    IsLadderClosed α C ↔ IsLowerSet C ∧ ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I →
      ∀ (f : I →o P) (u : P), IsLUB (Set.range f) u → (∀ i : I, f i ∈ C) → u ∈ C := by
  rw [isLadderClosed_def, isLadderOpen_iff, isUpperSet_compl]
  refine and_congr_right fun _ ↦ ⟨fun h _ _ hI f u hu hmem ↦ ?_, fun h _ _ hI f u hu huC ↦ ?_⟩
  · by_contra huC; exact (h hI f u hu huC).elim fun i hi ↦ hi (hmem i)
  · by_contra! hmem; exact huC (h hI f u hu fun i ↦ not_not.mp (hmem i))

/-- A subset `D` of a preorder `P` is *`α`-co-open* if it is `α`-open in `Pᵒᵈ`. -/
def IsLadderCoOpen (α : Ladder.{u}) {P : Type u} [Preorder P] (D : Set P) : Prop :=
  IsLadderOpen α (OrderDual.ofDual ⁻¹' D)

/-- Unfolding equation for `Order.IsLadderCoOpen`. -/
theorem isLadderCoOpen_def (α : Ladder.{u}) {P : Type u} [Preorder P] (D : Set P) :
    IsLadderCoOpen α D = IsLadderOpen α (OrderDual.ofDual ⁻¹' D) := rfl

/-- Explicit characterization of `Order.IsLadderCoOpen`. -/
@[grind =]
theorem isLadderCoOpen_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {D : Set P} :
    IsLadderCoOpen α D ↔ IsLowerSet D ∧ ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α Iᵒᵈ →
      ∀ (f : I →o P) (l : P), IsGLB (Set.range f) l → l ∈ D → ∃ i : I, f i ∈ D := by
  rw [isLadderCoOpen_def, isLadderOpen_iff]
  have hlow : IsUpperSet (OrderDual.ofDual ⁻¹' D) ↔ IsLowerSet D :=
    ⟨fun h _ _ hba ha ↦ h hba ha, fun h _ _ hab ha ↦ h hab ha⟩
  rw [hlow]
  refine and_congr_right fun _ ↦ ⟨fun h _ _ hI f l hl hlD ↦ ?_, fun h I _ hI f u hu huD ↦ ?_⟩
  · have hl' : IsLUB (Set.range f.dual) (OrderDual.toDual l) :=
      ⟨by rintro _ ⟨i, rfl⟩; exact hl.1 ⟨OrderDual.ofDual i, rfl⟩,
        fun _ hb ↦ hl.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨OrderDual.toDual i, rfl⟩)⟩
    obtain ⟨i, hi⟩ := h hI f.dual (OrderDual.toDual l) hl' hlD; exact ⟨OrderDual.ofDual i, hi⟩
  · have hI' : IsLadderFiltered α (Iᵒᵈ)ᵒᵈ := ⟨fun hJ g ↦
      let ⟨v, hv⟩ := hI.bddAbove hJ (OrderDual.ofDual ∘ OrderDual.ofDual ∘ g)
      ⟨OrderDual.toDual (OrderDual.toDual v), hv⟩⟩
    let f' : Iᵒᵈ →o P := ⟨OrderDual.ofDual ∘ f ∘ OrderDual.ofDual, fun _ _ hxy ↦ f.monotone hxy⟩
    have hu' : IsGLB (Set.range f') (OrderDual.ofDual u) :=
      ⟨by rintro _ ⟨i, rfl⟩; exact hu.1 ⟨OrderDual.ofDual i, rfl⟩,
        fun _ hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨OrderDual.toDual i, rfl⟩)⟩
    obtain ⟨i, hi⟩ := h hI' f' (OrderDual.ofDual u) hu' huD; exact ⟨OrderDual.ofDual i, hi⟩

/-- The empty set is `α`-co-open for every ladder `α`. -/
theorem isLadderCoOpen_empty (α : Ladder.{u}) (P : Type u) [Preorder P] :
    IsLadderCoOpen α (∅ : Set P) := isLadderOpen_empty α Pᵒᵈ

/-- Arbitrary unions of `α`-co-open sets are `α`-co-open. -/
theorem isLadderCoOpen_sUnion {α : Ladder.{u}} {P : Type u} [Preorder P] {𝒮 : Set (Set P)}
    (h𝒮 : ∀ D ∈ 𝒮, IsLadderCoOpen α D) : IsLadderCoOpen α (⋃₀ 𝒮) := by
  rw [isLadderCoOpen_def, Set.preimage_sUnion]
  exact isLadderOpen_iUnion fun D ↦ isLadderOpen_iUnion fun hD ↦ h𝒮 D hD

/-- Indexed unions of `α`-co-open sets are `α`-co-open. -/
theorem isLadderCoOpen_iUnion {α : Ladder.{u}} {P : Type u} [Preorder P] {ι : Sort*}
    {D : ι → Set P} (hD : ∀ i, IsLadderCoOpen α (D i)) : IsLadderCoOpen α (⋃ i, D i) :=
  isLadderCoOpen_sUnion (by rintro _ ⟨i, rfl⟩; exact hD i)

/-- Upward monotonicity of `IsLadderCoOpen` in the ladder parameter. -/
theorem isLadderCoOpen_of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β)
    {D : Set P} (hD : IsLadderCoOpen α D) : IsLadderCoOpen β D := isLadderOpen_of_le hαβ hD

section ContinuousOpen

variable {α : Ladder.{u}} {P : Type u} [PartialOrder P] [IsLadderContinuous α P]

/-- In an `α`-continuous poset, every upper `α`-way-below cone `twoHeadUpSet α x` is `α`-open. -/
theorem isLadderOpen_twoHeadUpSet (x : P) : IsLadderOpen α (twoHeadUpSet α x) := by
  refine ⟨isUpperSet_twoHeadUpSet α x, fun _ _ hI f u hu hxu ↦ ?_⟩
  obtain ⟨y, hxy, hyu⟩ := (mem_twoHeadUpSet_iff.mp hxu).exists_between
  obtain ⟨i, hyfi⟩ := hyu hI f u hu le_rfl
  exact ⟨i, hxy.mono le_rfl hyfi⟩

/-- Characterization of `α`-open sets in an `α`-continuous poset. -/
theorem isLadderOpen_iff_exists_wayBelow {F : Set P} :
    IsLadderOpen α F ↔ IsUpperSet F ∧ ∀ x ∈ F, ∃ y ∈ F, LadderWayBelow α y x := by
  refine ⟨fun hF ↦ ⟨hF.1, fun x hxF ↦ ?_⟩, fun ⟨hFup, hwb⟩ ↦ ⟨hFup, fun _ _ hI f u hu huF ↦ ?_⟩⟩
  · obtain ⟨y, hyx, hyF⟩ := (isLadderOpen_iff_set.mp hF).2
      (IsLadderContinuous.isLadderFilteredOn_twoHeadDownSet (α := α) x) x
      (IsLadderContinuous.isLUB_twoHeadDownSet (α := α) x) hxF
    exact ⟨y, hyF, hyx⟩
  · obtain ⟨y, hyF, hyu⟩ := hwb u huF
    obtain ⟨i, hyfi⟩ := hyu hI f u hu le_rfl; exact ⟨i, hFup hyfi hyF⟩

/-- In an `α`-continuous poset, `α`-open sets are precisely unions of cones `twoHeadUpSet α y`. -/
theorem isLadderOpen_iff_eq_biUnion_twoHeadUpSet {F : Set P} :
    IsLadderOpen α F ↔ ∃ S : Set P, F = ⋃ y ∈ S, twoHeadUpSet α y := by
  refine ⟨fun hF ↦ ⟨F, Set.Subset.antisymm (fun x hxF ↦ ?_) (fun x hx ↦ ?_)⟩, ?_⟩
  · obtain ⟨y, hyF, hyx⟩ := (isLadderOpen_iff_exists_wayBelow.mp hF).2 x hxF
    exact Set.mem_biUnion hyF hyx
  · obtain ⟨y, hyF, hyx⟩ := Set.mem_iUnion₂.mp hx; exact hF.1 hyx.le hyF
  · rintro ⟨S, rfl⟩
    exact isLadderOpen_iUnion fun y ↦ isLadderOpen_iUnion fun _ ↦ isLadderOpen_twoHeadUpSet y

end ContinuousOpen

end OpenClosedCoOpen

/-! ### Base Cases: `Ladder.all` (`∞`) and `Ladder.finite` (`ω`) -/

section BaseCases

section AllBase

/-- A preorder `I` is `Ladder.all`-filtered if and only if `I` has a top element. -/
theorem isLadderFiltered_all_iff {I : Type u} [Preorder I] :
    IsLadderFiltered Ladder.all I ↔ ∃ u : I, IsTop u :=
  ⟨fun h ↦ h.bddAbove (J := I) (Ladder.mem_all_iff.mpr trivial) id,
    fun ⟨u, hu⟩ ↦ ⟨fun _ g ↦ ⟨u, fun j ↦ hu (g j)⟩⟩⟩

/-- Every preorder has `Ladder.all`-filtered suprema. -/
theorem hasLadderFilteredSup_all (P : Type u) [Preorder P] :
    HasLadderFilteredSup Ladder.all P := by
  intro I _ hI f
  obtain ⟨u, hu⟩ := isLadderFiltered_all_iff.mp hI
  exact ⟨f u, ⟨by rintro _ ⟨i, rfl⟩; exact f.monotone (hu i), fun _ hb ↦ hb ⟨u, rfl⟩⟩⟩

/-- At `Ladder.all`, `LadderWayBelow` coincides with `≤`. -/
theorem ladderWayBelow_all_iff {P : Type u} [Preorder P] {x y : P} :
    LadderWayBelow Ladder.all x y ↔ x ≤ y := by
  refine ⟨LadderWayBelow.le, fun hxy I _ hI f u hu hyu ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := isLadderFiltered_all_iff.mp hI
  have huf : u ≤ f i₀ := hu.2 (by rintro _ ⟨i, rfl⟩; exact f.monotone (hi₀ i))
  exact ⟨i₀, hxy.trans (hyu.trans huf)⟩

/-- Every partial order is `Ladder.all`-continuous. -/
theorem isLadderContinuous_all (P : Type u) [PartialOrder P] :
    IsLadderContinuous Ladder.all P := by
  have hset : ∀ y : P, twoHeadDownSet Ladder.all y = Set.Iic y :=
    fun y ↦ Set.ext fun _ ↦ ladderWayBelow_all_iff
  exact ⟨hasLadderFilteredSup_all P, fun y ↦ hset y ▸ fun _ _ hg ↦ ⟨y, le_rfl, hg⟩,
    fun y ↦ hset y ▸ isLUB_Iic⟩

/-- At `Ladder.all`, `α`-open sets coincide with arbitrary upper sets. -/
theorem isLadderOpen_all_iff {P : Type u} [Preorder P] {U : Set P} :
    IsLadderOpen Ladder.all U ↔ IsUpperSet U := by
  refine ⟨fun h ↦ h.1, fun hU ↦ ⟨hU, fun I _ hI f u hu huU ↦ ?_⟩⟩
  obtain ⟨i₀, hi₀⟩ := isLadderFiltered_all_iff.mp hI
  exact ⟨i₀, hU (hu.2 (by rintro _ ⟨i, rfl⟩; exact f.monotone (hi₀ i))) huU⟩

end AllBase

section FiniteBase

/-- A preorder `I` is `Ladder.finite`-filtered if and only if `I` is nonempty and
upward-directed. -/
theorem isLadderFiltered_finite_iff {I : Type u} [Preorder I] :
    IsLadderFiltered Ladder.finite I ↔ Nonempty I ∧ Directed (· ≤ ·) (id : I → I) := by
  constructor
  · intro h
    refine ⟨?_, fun x y ↦ ?_⟩
    · obtain ⟨u, _⟩ :=
        h.bddAbove (J := PEmpty.{u + 1}) (Ladder.mem_finite_iff.mpr inferInstance) PEmpty.elim
      exact ⟨u⟩
    · let g : ULift.{u} Bool → I := fun b ↦ if b.down then x else y
      obtain ⟨u, hu⟩ := h.bddAbove (J := ULift.{u} Bool) (Ladder.mem_finite_iff.mpr inferInstance) g
      exact ⟨u, hu ⟨true⟩, hu ⟨false⟩⟩
  · rintro ⟨⟨i₀⟩, hdir⟩
    have hS : IsLadderFilteredOn Ladder.finite (Set.univ : Set I) :=
      isLadderFilteredOn_finite_iff.mpr
        ⟨⟨i₀, trivial⟩, fun x _ y _ ↦ let ⟨u, hxu, hyu⟩ := hdir x y; ⟨u, trivial, hxu, hyu⟩⟩
    exact ⟨fun hJ g ↦ let ⟨u, _, hu⟩ := hS hJ g (fun _ ↦ trivial); ⟨u, hu⟩⟩

/-- Order-class variant of `Order.isLadderFiltered_finite_iff`. -/
theorem isLadderFiltered_finite_iff_isDirectedOrder {I : Type u} [Preorder I] :
    IsLadderFiltered Ladder.finite I ↔ Nonempty I ∧ IsDirectedOrder I := by
  rw [isLadderFiltered_finite_iff, directed_id_iff]

/-- `HasLadderFilteredSup Ladder.finite P` coincides with `Order.IsDirectedComplete P`. -/
theorem hasLadderFilteredSup_finite_iff {P : Type u} [Preorder P] :
    HasLadderFilteredSup Ladder.finite P ↔ IsDirectedComplete P := by
  rw [hasLadderFilteredSup_iff_set, isDirectedComplete_iff]
  simp_rw [isLadderFilteredOn_finite_iff, and_imp]

/-- At `Ladder.finite`, `LadderWayBelow` coincides with `Order.WayBelow`. -/
theorem ladderWayBelow_finite_iff {P : Type u} [Preorder P] {x y : P} :
    LadderWayBelow Ladder.finite x y ↔ WayBelow x y := by
  rw [ladderWayBelow_iff_set, wayBelow_iff]
  simp_rw [isLadderFilteredOn_finite_iff, and_imp]
  exact ⟨fun h D u hne hdir ↦ h hne hdir u, fun h S hne hdir u ↦ h u hne hdir⟩

/-- A poset `P` is `Ladder.finite`-continuous if and only if `P` is directed-complete and
continuous (`IsDirectedComplete P ∧ IsContinuousPreorder P`). -/
theorem isLadderContinuous_finite_iff {P : Type u} [PartialOrder P] :
    IsLadderContinuous Ladder.finite P ↔ IsDirectedComplete P ∧ IsContinuousPreorder P := by
  have hset : ∀ y : P, twoHeadDownSet Ladder.finite y = {x : P | WayBelow x y} :=
    fun y ↦ Set.ext fun _ ↦ ladderWayBelow_finite_iff
  rw [isLadderContinuous_iff, hasLadderFilteredSup_finite_iff, isContinuousPreorder_iff]
  simp only [hset, isLadderFilteredOn_finite_iff, forall_and, and_assoc]

/-- At `Ladder.finite`, `IsLadderOpen` coincides with upper sets inaccessible by nonempty
upward-directed suprema (Scott-open sets). -/
theorem isLadderOpen_finite_iff {P : Type u} [Preorder P] {U : Set P} :
    IsLadderOpen Ladder.finite U ↔
      IsUpperSet U ∧ ∀ D : Set P, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u : P,
        IsLUB D u → u ∈ U → ∃ d ∈ D, d ∈ U := by
  rw [isLadderOpen_iff_set]; simp_rw [isLadderFilteredOn_finite_iff, and_imp]

end FiniteBase

end BaseCases

/-! ### Stable Continuity, Compactness, and Algebraicity -/

section StablyContinuous

/-- A poset `P` is *`α`-stably `β`-continuous* if `P` has `α`-meets, `P` is `β`-continuous, and
`LadderWayBelow β x` is preserved by `α`-meets. -/
class IsLadderStablyContinuous (α β : Ladder.{u}) (P : Type u) [PartialOrder P] : Prop where
  /-- `P` has `α`-meets. -/
  hasLadderInf : HasLadderInf α P
  /-- `P` is `β`-continuous. -/
  isLadderContinuous : IsLadderContinuous β P
  /-- `LadderWayBelow β x` is stable under `α`-meets. -/
  ladderWayBelow_isGLB :
    ∀ {I : Type u}, α.Mem I → ∀ (f : I → P) (l x : P),
      IsGLB (Set.range f) l → (∀ i, LadderWayBelow β x (f i)) → LadderWayBelow β x l

/-- Unfolding characterization of `Order.IsLadderStablyContinuous`. -/
@[grind =]
theorem isLadderStablyContinuous_iff {α β : Ladder.{u}} {P : Type u} [PartialOrder P] :
    IsLadderStablyContinuous α β P ↔
      HasLadderInf α P ∧ IsLadderContinuous β P ∧
        ∀ {I : Type u}, α.Mem I → ∀ (f : I → P) (l x : P),
          IsGLB (Set.range f) l → (∀ i, LadderWayBelow β x (f i)) → LadderWayBelow β x l :=
  ⟨fun h ↦ ⟨h.hasLadderInf, h.isLadderContinuous, h.ladderWayBelow_isGLB⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- In a `β`-continuous poset, `twoHeadDown β P` preserves `α`-meets if and only if
`LadderWayBelow β x` is stable under `α`-meets. -/
theorem preservesLadderInf_twoHeadDown_iff {α β : Ladder.{u}} {P : Type u} [PartialOrder P]
    [IsLadderContinuous β P] :
    PreservesLadderInf α (twoHeadDown β P) ↔
      ∀ {I : Type u}, α.Mem I → ∀ (f : I → P) (l x : P),
        IsGLB (Set.range f) l → (∀ i, LadderWayBelow β x (f i)) → LadderWayBelow β x l := by
  refine ⟨fun hpres I hI f l x hl hx ↦ ?_, fun hstab I hI f l hl ↦ ⟨?_, fun K hK x hxK ↦ ?_⟩⟩
  · have hKlb : ∀ J ∈ twoHeadDown β P '' Set.range f, LadderIdeal.principal x ≤ J := by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact LadderIdeal.principal_le_iff.mpr (hx i)
    exact LadderIdeal.principal_le_iff.mp ((hpres hI f l hl).2 hKlb)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact (twoHeadDown β P).monotone (hl.1 ⟨i, rfl⟩)
  · exact hstab hI f l x hl fun i ↦ hK ⟨f i, ⟨i, rfl⟩, rfl⟩ hxK

/-- In an `α`-stably `β`-continuous poset, `twoHeadDown β P` preserves `α`-meets. -/
theorem IsLadderStablyContinuous.preservesLadderInf {α β : Ladder.{u}} {P : Type u}
    [PartialOrder P] [h : IsLadderStablyContinuous α β P] :
    PreservesLadderInf α (@twoHeadDown β P _ h.isLadderContinuous) :=
  @preservesLadderInf_twoHeadDown_iff α β P _ h.isLadderContinuous |>.mpr h.ladderWayBelow_isGLB

/-- Characterization of `Order.IsLadderStablyContinuous` via `PreservesLadderInf`. -/
theorem isLadderStablyContinuous_iff_preservesLadderInf {α β : Ladder.{u}} {P : Type u}
    [PartialOrder P] :
    IsLadderStablyContinuous α β P ↔
      HasLadderInf α P ∧ ∃ hc : IsLadderContinuous β P,
        PreservesLadderInf α (@twoHeadDown β P _ hc) := by
  rw [isLadderStablyContinuous_iff]
  exact ⟨fun ⟨hInf, hc, hstab⟩ ↦ ⟨hInf, hc, (@preservesLadderInf_twoHeadDown_iff α β P _ hc).mpr
    hstab⟩, fun ⟨hInf, hc, hpres⟩ ↦ ⟨hInf, hc,
    (@preservesLadderInf_twoHeadDown_iff α β P _ hc).mp hpres⟩⟩

/-- Characterization of `Order.IsLadderStablyContinuous` when `[IsLadderContinuous β P]` is
already in context. -/
theorem isLadderStablyContinuous_iff_preservesLadderInf_of_isLadderContinuous
    {α β : Ladder.{u}} {P : Type u} [PartialOrder P] [IsLadderContinuous β P] :
    IsLadderStablyContinuous α β P ↔
      HasLadderInf α P ∧ PreservesLadderInf α (twoHeadDown β P) := by
  rw [isLadderStablyContinuous_iff, preservesLadderInf_twoHeadDown_iff]
  exact ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, inferInstance, h₃⟩⟩

/-- Any poset with `α`-meets is `α`-stably `Ladder.all`-continuous. -/
theorem isLadderStablyContinuous_all {α : Ladder.{u}} {P : Type u} [PartialOrder P]
    (hInf : HasLadderInf α P) : IsLadderStablyContinuous α Ladder.all P := by
  refine ⟨hInf, isLadderContinuous_all P, fun _ f l x hl hx ↦ ?_⟩
  simp_rw [ladderWayBelow_all_iff] at hx ⊢
  exact hl.2 (by rintro _ ⟨i, rfl⟩; exact hx i)

/-- Every `β`-continuous poset is `Ladder.singleton`-stably `β`-continuous. -/
theorem isLadderStablyContinuous_singleton {β : Ladder.{u}} {P : Type u} [PartialOrder P]
    [IsLadderContinuous β P] : IsLadderStablyContinuous Ladder.singleton β P := by
  refine ⟨hasLadderInf_singleton P, inferInstance, fun {I} hI f l x hl hx ↦ ?_⟩
  obtain ⟨⟨i₀⟩, _⟩ := Ladder.mem_singleton_iff.mp hI
  have hl_eq : l = f i₀ := le_antisymm (hl.1 ⟨i₀, rfl⟩)
    (hl.2 (by rintro _ ⟨i, rfl⟩; rw [Subsingleton.elim i i₀]))
  exact hl_eq ▸ hx i₀

end StablyContinuous

section Compactness

/-- An element `k` of a preorder `P` is *`β`-compact* if `LadderWayBelow β k k`. -/
def IsLadderCompact (β : Ladder.{u}) {P : Type u} [Preorder P] (k : P) : Prop :=
  LadderWayBelow β k k

/-- Unfolding equation for `Order.IsLadderCompact`. -/
theorem isLadderCompact_def (β : Ladder.{u}) {P : Type u} [Preorder P] (k : P) :
    IsLadderCompact β k = LadderWayBelow β k k := rfl

/-- Characterization of `Order.IsLadderCompact`. -/
@[simp, grind =]
theorem isLadderCompact_iff {β : Ladder.{u}} {P : Type u} [Preorder P] {k : P} :
    IsLadderCompact β k ↔ LadderWayBelow β k k := Iff.rfl

/-- A `β`-compact element lying below `y` is `β`-way below `y`. -/
theorem IsLadderCompact.ladderWayBelow_of_le {β : Ladder.{u}} {P : Type u} [Preorder P]
    {k y : P} (hk : IsLadderCompact β k) (hky : k ≤ y) : LadderWayBelow β k y :=
  hk.mono le_rfl hky

/-- A principal upper set `Set.Ici k` is `β`-open if and only if `k` is `β`-compact. -/
theorem isLadderOpen_Ici_iff_isLadderCompact {β : Ladder.{u}} {P : Type u} [Preorder P] {k : P} :
    IsLadderOpen β (Set.Ici k) ↔ IsLadderCompact β k :=
  ⟨fun h _ _ hI f u hu hku ↦ h.2 hI f u hu hku,
    fun hk ↦ ⟨IsUpperSet.Ici k, fun _ _ hI f u hu hku ↦ hk hI f u hu hku⟩⟩

/-- At `Ladder.finite`, `IsLadderCompact` coincides with `IsCompactElement`. -/
theorem isLadderCompact_finite_iff {P : Type u} [Preorder P] {k : P} :
    IsLadderCompact Ladder.finite k ↔ IsCompactElement k := by
  rw [isLadderCompact_iff, ladderWayBelow_finite_iff, wayBelow_self_iff_isCompactElement]

/-- Bundled `β`-compact elements of a preorder `P`. -/
structure LadderCompactElements (β : Ladder.{u}) (P : Type u) [Preorder P] : Type u where
  /-- The underlying `β`-compact element of `P`. -/
  val : P
  /-- Proof that `val` is `β`-compact. -/
  isLadderCompact' : IsLadderCompact β val

attribute [coe] LadderCompactElements.val

namespace LadderCompactElements

section Preorder

variable {β : Ladder.{u}} {P : Type u} [Preorder P]

instance instCoeOut : CoeOut (LadderCompactElements β P) P := ⟨val⟩

@[simp] theorem coe_mk (k : P) (hk : IsLadderCompact β k) :
    ((⟨k, hk⟩ : LadderCompactElements β P) : P) = k := rfl

/-- Every bundled `k : LadderCompactElements β P` is `β`-compact in `P`. -/
protected theorem isLadderCompact (k : LadderCompactElements β P) : IsLadderCompact β (k : P) :=
  k.isLadderCompact'

/-- The coercion `LadderCompactElements β P → P` is injective. -/
theorem coe_injective : Function.Injective ((↑) : LadderCompactElements β P → P) := by
  rintro ⟨a, _⟩ ⟨b, _⟩ (rfl : a = b); rfl

@[ext] theorem ext {a b : LadderCompactElements β P} (h : (a : P) = b) : a = b := coe_injective h

instance instPreorder : Preorder (LadderCompactElements β P) :=
  Preorder.lift ((↑) : LadderCompactElements β P → P)

@[simp, norm_cast] theorem coe_le_coe {a b : LadderCompactElements β P} :
    (a : P) ≤ b ↔ a ≤ b := Iff.rfl

end Preorder

instance instPartialOrder {β : Ladder.{u}} {P : Type u} [PartialOrder P] :
    PartialOrder (LadderCompactElements β P) :=
  PartialOrder.lift ((↑) : LadderCompactElements β P → P) coe_injective

end LadderCompactElements

end Compactness

section Algebraicity

/-- A preorder `P` is *`β`-algebraic* if it is order-isomorphic to `LadderIdeal β Q` for some
partial order `Q`. -/
def IsLadderAlgebraic (β : Ladder.{u}) (P : Type u) [Preorder P] : Prop :=
  ∃ (Q : Type u) (_ : PartialOrder Q), Nonempty (P ≃o LadderIdeal β Q)

/-- Unfolding equation for `Order.IsLadderAlgebraic`. -/
theorem isLadderAlgebraic_def (β : Ladder.{u}) (P : Type u) [Preorder P] :
    IsLadderAlgebraic β P =
      (∃ (Q : Type u) (_ : PartialOrder Q), Nonempty (P ≃o LadderIdeal β Q)) := rfl

/-- In `LadderIdeal β Q`, `LadderWayBelow β I J` holds iff `I ≤ LadderIdeal.principal q` for
some `q ∈ J`. -/
theorem ladderWayBelow_ladderIdeal_iff {β : Ladder.{u}} {Q : Type u} [Preorder Q]
    {I J : LadderIdeal β Q} : LadderWayBelow β I J ↔ ∃ q ∈ J, I ≤ LadderIdeal.principal q := by
  constructor
  · intro hIJ
    let f : ↥(J : Set Q) →o LadderIdeal β Q :=
      (LadderIdeal.principalHom β Q).comp (OrderEmbedding.subtype (· ∈ (J : Set Q))).toOrderHom
    have hJlub : IsLUB (Set.range f) J :=
      ⟨by rintro _ ⟨⟨q, hq⟩, rfl⟩; exact LadderIdeal.principal_le_iff.mpr hq,
       fun B hB q hq ↦ LadderIdeal.principal_le_iff.mp (hB ⟨⟨q, hq⟩, rfl⟩)⟩
    obtain ⟨⟨q, hqJ⟩, hIq⟩ := hIJ J.isLadderFiltered f J hJlub le_rfl; exact ⟨q, hqJ, hIq⟩
  · rintro ⟨q, hqJ, hIq⟩ K _ hK f U hU hJU
    have hqU : q ∈ LadderIdeal.filteredSup hK f :=
      hU.unique (LadderIdeal.isLUB_filteredSup hK f) ▸ hJU hqJ
    obtain ⟨k, hqk⟩ := (LadderIdeal.mem_filteredSup hK f).mp hqU
    exact ⟨k, hIq.trans (LadderIdeal.principal_le_iff.mpr hqk)⟩

/-- An ideal `I : LadderIdeal β Q` is `β`-compact if and only if it is principal. -/
theorem isLadderCompact_ladderIdeal_iff {β : Ladder.{u}} {Q : Type u} [Preorder Q]
    {I : LadderIdeal β Q} : IsLadderCompact β I ↔ ∃ q : Q, I = LadderIdeal.principal q := by
  rw [isLadderCompact_iff, ladderWayBelow_ladderIdeal_iff]
  exact ⟨fun ⟨q, hqI, hIq⟩ ↦ ⟨q, le_antisymm hIq (LadderIdeal.principal_le_iff.mpr hqI)⟩,
    fun ⟨q, hIq⟩ ↦ ⟨q, hIq ▸ LadderIdeal.mem_principal.mpr le_rfl, hIq.le⟩⟩

/-- For any preorder `Q`, the ideal completion `LadderIdeal β Q` is `β`-continuous. -/
theorem isLadderContinuous_ladderIdeal (β : Ladder.{u}) (Q : Type u) [Preorder Q] :
    IsLadderContinuous β (LadderIdeal β Q) := by
  refine ⟨hasLadderFilteredSup_ladderIdeal β Q, fun J A hA g hg ↦ ?_, fun J ↦
    ⟨fun _ hI ↦ hI.le, fun B hB q hqJ ↦ (hB (ladderWayBelow_ladderIdeal_iff.mpr
      ⟨q, hqJ, le_rfl⟩)) (LadderIdeal.mem_principal.mpr le_rfl)⟩⟩
  classical
  choose q hqJ hgq using fun a ↦ ladderWayBelow_ladderIdeal_iff.mp (hg a)
  obtain ⟨u, huJ, hqu⟩ := J.isLadderFilteredOn hA q hqJ
  exact ⟨LadderIdeal.principal u, mem_twoHeadDownSet_iff.mpr
    (ladderWayBelow_ladderIdeal_iff.mpr ⟨u, huJ, le_rfl⟩), fun a ↦ (hgq a).trans
      (LadderIdeal.principal_le_principal_iff.mpr (hqu a))⟩

/-- For any preorder `Q` with `α`-meets, `LadderIdeal β Q` is `α`-stably `β`-continuous. -/
theorem isLadderStablyContinuous_ladderIdeal {α β : Ladder.{u}} {Q : Type u} [Preorder Q]
    (hQ : HasLadderInf α Q) : IsLadderStablyContinuous α β (LadderIdeal β Q) := by
  refine ⟨hasLadderInf_ladderIdeal hQ, isLadderContinuous_ladderIdeal β Q,
    fun {_} hI f L X hL hX ↦ ?_⟩
  classical
  choose q hqf hXq using fun i ↦ ladderWayBelow_ladderIdeal_iff.mp (hX i)
  obtain ⟨l, hl⟩ := hQ hI q
  have hlL : l ∈ L := (hL.2 fun _ ⟨i, hfi⟩ ↦ hfi ▸ LadderIdeal.principal_le_iff.mpr
    ((f i).isLowerSet (hl.1 ⟨i, rfl⟩) (hqf i))) (LadderIdeal.mem_principal.mpr le_rfl)
  exact ladderWayBelow_ladderIdeal_iff.mpr ⟨l, hlL, fun x hxX ↦
    LadderIdeal.mem_principal.mpr (hl.2 (by rintro _ ⟨i, rfl⟩; exact hXq i hxX))⟩

/-- For any partial order `Q`, `LadderCompactElements β (LadderIdeal β Q) ≃o Q`. -/
noncomputable def ladderCompactElementsIdealOrderIso (β : Ladder.{u}) (Q : Type u)
    [PartialOrder Q] : LadderCompactElements β (LadderIdeal β Q) ≃o Q where
  toFun k := (isLadderCompact_ladderIdeal_iff.mp k.isLadderCompact).choose
  invFun q := ⟨LadderIdeal.principal q, isLadderCompact_ladderIdeal_iff.mpr ⟨q, rfl⟩⟩
  left_inv k := LadderCompactElements.ext
    (isLadderCompact_ladderIdeal_iff.mp k.isLadderCompact).choose_spec.symm
  right_inv q := by
    have heq := (isLadderCompact_ladderIdeal_iff.mp
      (isLadderCompact_ladderIdeal_iff.mpr ⟨q, rfl⟩ :
        IsLadderCompact β (LadderIdeal.principal q))).choose_spec
    exact le_antisymm (LadderIdeal.principal_le_principal_iff.mp heq.ge)
      (LadderIdeal.principal_le_principal_iff.mp heq.le)
  map_rel_iff' {a b} := by
    change (isLadderCompact_ladderIdeal_iff.mp a.isLadderCompact).choose ≤
        (isLadderCompact_ladderIdeal_iff.mp b.isLadderCompact).choose ↔ a ≤ b
    have ha := (isLadderCompact_ladderIdeal_iff.mp a.isLadderCompact).choose_spec
    have hb := (isLadderCompact_ladderIdeal_iff.mp b.isLadderCompact).choose_spec
    rw [← LadderIdeal.principal_le_principal_iff, ← ha, ← hb]; rfl

private def compactDownIdeal {β : Ladder.{u}} {P : Type u} [PartialOrder P]
    (hK : ∀ x : P, IsLadderFilteredOn β {k : P | IsLadderCompact β k ∧ k ≤ x} ∧
      IsLUB {k : P | IsLadderCompact β k ∧ k ≤ x} x) (x : P) :
    LadderIdeal β (LadderCompactElements β P) :=
  LadderIdeal.ofSet {k : LadderCompactElements β P | (k : P) ≤ x}
    (isLadderIdeal_iff.mpr ⟨fun _ _ hba hax ↦ le_trans hba hax, fun {_} hJ g hg ↦
      let ⟨u, hu, hgu⟩ := (hK x).1 hJ (fun j ↦ (g j : P)) fun j ↦
        ⟨(g j).isLadderCompact, hg j⟩
      ⟨⟨u, hu.1⟩, hu.2, hgu⟩⟩)

private theorem isLUB_compact_of_compact_between {β : Ladder.{u}} {P : Type u} [PartialOrder P]
    (hc : IsLadderContinuous β P)
    (hinterp : ∀ ⦃x y : P⦄, LadderWayBelow β x y → ∃ k : P, IsLadderCompact β k ∧ x ≤ k ∧ k ≤ y)
    (x : P) :
    IsLadderFilteredOn β {k : P | IsLadderCompact β k ∧ k ≤ x} ∧
      IsLUB {k : P | IsLadderCompact β k ∧ k ≤ x} x := by
  refine ⟨fun {J} hJ g hg ↦ ?_, ⟨fun k hk ↦ hk.2, fun b hb ↦ ?_⟩⟩
  · obtain ⟨y, hyx, hgy⟩ := IsLadderContinuous.isLadderFilteredOn_twoHeadDownSet (α := β) x hJ g
      fun j ↦ (hg j).1.ladderWayBelow_of_le (hg j).2
    obtain ⟨k, hk, hyk, hkx⟩ := hinterp hyx
    exact ⟨k, ⟨hk, hkx⟩, fun j ↦ (hgy j).trans hyk⟩
  · refine (IsLadderContinuous.isLUB_twoHeadDownSet (α := β) x).2 fun y hyx ↦ ?_
    obtain ⟨k, hk, hyk, hkx⟩ := hinterp hyx
    exact hyk.trans (hb ⟨hk, hkx⟩)

private theorem isLadderAlgebraic_of_isLUB_compact {β : Ladder.{u}} {P : Type u} [PartialOrder P]
    (hc : IsLadderContinuous β P)
    (hK : ∀ x : P, IsLadderFilteredOn β {k : P | IsLadderCompact β k ∧ k ≤ x} ∧
      IsLUB {k : P | IsLadderCompact β k ∧ k ≤ x} x) :
    IsLadderAlgebraic β P := by
  let Q := LadderCompactElements β P
  let fromIdeal : LadderIdeal β Q → P := fun I ↦
    ladderFilteredSup β hc.hasLadderFilteredSup I.isLadderFiltered
      ⟨fun k ↦ (k.1 : P), fun _ _ h ↦ h⟩
  refine ⟨Q, inferInstance, ⟨⟨⟨compactDownIdeal hK, fromIdeal, fun x ↦ ?_, fun I ↦ ?_⟩, ?_⟩⟩⟩
  · let f : ↥(compactDownIdeal hK x : Set Q) →o P := ⟨fun k ↦ (k.1 : P), fun _ _ h ↦ h⟩
    have himg : Set.range f = {k : P | IsLadderCompact β k ∧ k ≤ x} := by
      ext y
      refine ⟨fun ⟨⟨k, hkx⟩, hy⟩ ↦ hy ▸ ⟨k.isLadderCompact, LadderIdeal.mem_ofSet.mp hkx⟩,
        fun ⟨hy, hyx⟩ ↦ ⟨⟨⟨y, hy⟩, LadderIdeal.mem_ofSet.mpr hyx⟩, rfl⟩⟩
    exact ladderFilteredSup_eq_of_isLUB hc.hasLadderFilteredSup
      (compactDownIdeal hK x).isLadderFiltered (himg ▸ (hK x).2)
  · ext k
    let f : ↥(I : Set Q) →o P := ⟨fun m ↦ (m.1 : P), fun _ _ h ↦ h⟩
    have hflub : IsLUB (Set.range f) (fromIdeal I) :=
      isLUB_ladderFilteredSup hc.hasLadderFilteredSup I.isLadderFiltered f
    change k ∈ compactDownIdeal hK (fromIdeal I) ↔ k ∈ I
    rw [compactDownIdeal, LadderIdeal.mem_ofSet]
    refine ⟨fun hkf ↦ ?_, fun hkI ↦ hflub.1 ⟨⟨k, hkI⟩, rfl⟩⟩
    obtain ⟨⟨m, hmI⟩, hkm⟩ := k.isLadderCompact I.isLadderFiltered f (fromIdeal I) hflub hkf
    exact I.isLowerSet hkm hmI
  · intro x y
    change (compactDownIdeal hK x : Set Q) ⊆ compactDownIdeal hK y ↔ x ≤ y
    rw [compactDownIdeal, compactDownIdeal, LadderIdeal.coe_ofSet, LadderIdeal.coe_ofSet]
    exact ⟨fun hsub ↦ (hK x).2.2 fun k hk ↦ hsub (a := ⟨k, hk.1⟩) hk.2,
      fun hxy k hkx ↦ le_trans hkx hxy⟩

private theorem ladderWayBelow_between_of_algebraic {β : Ladder.{u}} {P : Type u} [PartialOrder P]
    (h : IsLadderAlgebraic β P) :
    IsLadderContinuous β P ∧
      ∀ ⦃x y : P⦄, LadderWayBelow β x y → ∃ k : P, IsLadderCompact β k ∧ x ≤ k ∧ k ≤ y := by
  rcases h with ⟨Q, _, ⟨e⟩⟩
  have _ : IsLadderContinuous β (LadderIdeal β Q) := isLadderContinuous_ladderIdeal β Q
  refine ⟨IsLadderContinuous.of_orderIso e.symm, fun x y hxy ↦ ?_⟩
  obtain ⟨q, hqy, hxq⟩ := ladderWayBelow_ladderIdeal_iff.mp (e.ladderWayBelow_iff.mpr hxy)
  refine ⟨e.symm (LadderIdeal.principal q), ?_, e.le_symm_apply.mpr hxq,
    e.symm_apply_le.mpr (LadderIdeal.principal_le_iff.mpr hqy)⟩
  rw [isLadderCompact_iff, e.symm.ladderWayBelow_iff]
  exact isLadderCompact_ladderIdeal_iff.mpr ⟨q, rfl⟩

/-- A partial order `P` is `β`-algebraic if and only if `P` is `β`-continuous and every element
`x : P` is the least upper bound of the `β`-filtered subset of `β`-compact elements below `x`. -/
theorem isLadderAlgebraic_iff {β : Ladder.{u}} {P : Type u} [PartialOrder P] :
    IsLadderAlgebraic β P ↔
      IsLadderContinuous β P ∧ ∀ x : P,
        IsLadderFilteredOn β {k : P | IsLadderCompact β k ∧ k ≤ x} ∧
          IsLUB {k : P | IsLadderCompact β k ∧ k ≤ x} x :=
  ⟨fun h ↦ let ⟨hc, hinterp⟩ := ladderWayBelow_between_of_algebraic h
    ⟨hc, fun x ↦ isLUB_compact_of_compact_between hc hinterp x⟩,
   fun ⟨hc, hK⟩ ↦ isLadderAlgebraic_of_isLUB_compact hc hK⟩

/-- A partial order `P` is `β`-algebraic if and only if `P` is `β`-continuous and every
`β`-way-below pair interpolates through a `β`-compact element. -/
theorem isLadderAlgebraic_iff_exists_isLadderCompact_between {β : Ladder.{u}} {P : Type u}
    [PartialOrder P] :
    IsLadderAlgebraic β P ↔
      IsLadderContinuous β P ∧
        ∀ ⦃x y : P⦄, LadderWayBelow β x y → ∃ k : P, IsLadderCompact β k ∧ x ≤ k ∧ k ≤ y :=
  ⟨ladderWayBelow_between_of_algebraic, fun ⟨hc, hinterp⟩ ↦
    isLadderAlgebraic_of_isLUB_compact hc (fun x ↦ isLUB_compact_of_compact_between hc hinterp x)⟩

/-- Every `β`-algebraic partial order is `β`-continuous. -/
theorem IsLadderAlgebraic.isLadderContinuous {β : Ladder.{u}} {P : Type u} [PartialOrder P]
    (h : IsLadderAlgebraic β P) : IsLadderContinuous β P :=
  (isLadderAlgebraic_iff.mp h).1

/-- For any preorder `Q`, `LadderIdeal β Q` is `β`-algebraic. -/
theorem isLadderAlgebraic_ladderIdeal (β : Ladder.{u}) (Q : Type u) [Preorder Q] :
    IsLadderAlgebraic β (LadderIdeal β Q) := by
  rw [isLadderAlgebraic_iff_exists_isLadderCompact_between]
  refine ⟨isLadderContinuous_ladderIdeal β Q, fun I J hIJ ↦ ?_⟩
  obtain ⟨q, hqJ, hIq⟩ := ladderWayBelow_ladderIdeal_iff.mp hIJ
  exact ⟨LadderIdeal.principal q, isLadderCompact_ladderIdeal_iff.mpr ⟨q, rfl⟩,
    hIq, LadderIdeal.principal_le_iff.mpr hqJ⟩

/-- `IsLadderAlgebraic β` transfers along an order isomorphism. -/
theorem IsLadderAlgebraic.of_orderIso {β : Ladder.{u}} {P Q : Type u} [Preorder P] [Preorder Q]
    (h : IsLadderAlgebraic β P) (e : P ≃o Q) : IsLadderAlgebraic β Q :=
  let ⟨R, _, ⟨eR⟩⟩ := h; ⟨R, inferInstance, ⟨e.symm.trans eR⟩⟩

/-- `β`-algebraicity is invariant under order isomorphism. -/
theorem isLadderAlgebraic_iff_of_orderIso {β : Ladder.{u}} {P Q : Type u} [Preorder P]
    [Preorder Q] (e : P ≃o Q) : IsLadderAlgebraic β P ↔ IsLadderAlgebraic β Q :=
  ⟨fun h ↦ h.of_orderIso e, fun h ↦ h.of_orderIso e.symm⟩

end Algebraicity

end Order
