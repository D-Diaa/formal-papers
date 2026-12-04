module

public import Mathlib.Order.Cofinal
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# PCF Theory: Filter-Relative Dominance, Scales, and True Cofinality

This module develops the order-theoretic and cardinal foundations of Shelah's PCF theory on
canonical `Mathlib` carriers (`Ordinal`, `Cardinal`, `Filter`, `Order.IsCofinal`):

1. **Pointwise dominance modulo a filter (`PaperLib.Ordinal.EventuallyLtMod`,
   `PaperLib.Ordinal.EventuallyLeMod`)**:
   Given a filter `F : Filter ι` and a family of ordered types `α : ι → Type*`, we define
   `PaperLib.Ordinal.EventuallyLtMod F f g` as `∀ᶠ i in F, f i < g i` and
   `PaperLib.Ordinal.EventuallyLeMod F f g` as `∀ᶠ i in F, f i ≤ g i`, with definitional
   unfolding (`_def`, `@[grind =] _iff`), transitivity, irreflexivity/asymmetry when `F.NeBot`,
   and `Filter.atTop` characterizations.
2. **Modular scales and true cofinality (`PaperLib.Cardinal.IsModScale`,
   `PaperLib.Cardinal.HasTrueCofinality`)**:
   For a cardinal sequence `lam : ι → Cardinal.{u}` and filter `F : Filter ι`, a map
   `f : κ.ord.ToType → ∀ i, (lam i).ord.ToType` is a modular scale of length `κ`
   (`PaperLib.Cardinal.IsModScale lam F κ f`) if it is strictly increasing modulo `F` and cofinal
   modulo `F` with respect to `<` (`EventuallyLtMod`). For `ℵ₀ ≤ κ`, cofinality with `<` is
   equivalent to cofinality with `≤` (`PaperLib.Cardinal.isModScale_iff_le`). We define
   `PaperLib.Cardinal.HasTrueCofinality lam F κ` as `κ.IsRegular ∧ ∃ f, IsModScale lam F κ f`,
   prove uniqueness of true cofinality when `F.NeBot`
   (`PaperLib.Cardinal.HasTrueCofinality.unique`), minimality among all scale lengths
   (`PaperLib.Cardinal.HasTrueCofinality.le_of_isModScale`), and equivalence with being the least
   length of a modular scale when `ℵ₀ ≤ κ`
   (`PaperLib.Cardinal.hasTrueCofinality_iff_isLeast_isModScale`).
3. **Cofinal projections along `Filter.atTop`**:
   For a positive cardinal `θ`, `lam : θ.ord.ToType → Cardinal.{u}` with `∀ i, 0 < lam i`, a
   cardinal `κ`, a scale `IsModScale lam Filter.atTop κ f`, and any `A : Set κ.ord.ToType`
   with `#A = κ`, eventually for `i` in `Filter.atTop`, the image `{ f α i | α ∈ A }` is cofinal
   in `(lam i).ord.ToType` (`PaperLib.Cardinal.eventually_isCofinal_image_of_isModScale`). When
   each `lam i` is regular, this yields `∀ᶠ i in Filter.atTop, #{ f α i | α ∈ A } = lam i`
   (`PaperLib.Cardinal.eventually_mk_image_eq_of_isModScale`).
4. **Filter-relative scales (`PaperLib.Cardinal.IsFilterScale`)**:
   We formalize filter-relative scales with respect to a family of coordinate filters
   `D : ∀ i, Filter (lam i).ord.ToType` and base filter `F : Filter ι`, prove unfolding equations,
   and prove that every modular scale `IsModScale lam F κ f` with `∀ i, 0 < lam i` is a
   filter-relative scale for `fun _ ↦ Filter.atTop` (`PaperLib.Cardinal.IsModScale.isFilterScale`).
5. **Concrete witnesses**:
   We verify `PaperLib.Cardinal.HasTrueCofinality (fun _ : (ℵ₀ : Cardinal.{u}).ord.ToType ↦ ℵ₁)
   Filter.atTop ℵ₁` (`PaperLib.Cardinal.hasTrueCofinality_const_aleph_one`) and refute true
   cofinality `ℵ₀` for the same constant sequence
   (`PaperLib.Cardinal.not_hasTrueCofinality_const_aleph_one_aleph0`).

## Main declarations

- `PaperLib.Ordinal.EventuallyLtMod`, `PaperLib.Ordinal.eventuallyLtMod_def`,
  `PaperLib.Ordinal.eventuallyLtMod_iff`, `PaperLib.Ordinal.EventuallyLtMod.eventuallyLeMod`,
  `PaperLib.Ordinal.EventuallyLtMod.trans`, `PaperLib.Ordinal.EventuallyLtMod.trans_le`,
  `PaperLib.Ordinal.EventuallyLtMod.irrefl`, `PaperLib.Ordinal.EventuallyLtMod.asymm`,
  `PaperLib.Ordinal.eventuallyLtMod_atTop_iff`
- `PaperLib.Ordinal.EventuallyLeMod`, `PaperLib.Ordinal.eventuallyLeMod_def`,
  `PaperLib.Ordinal.eventuallyLeMod_iff`, `PaperLib.Ordinal.EventuallyLeMod.refl`,
  `PaperLib.Ordinal.EventuallyLeMod.trans`, `PaperLib.Ordinal.EventuallyLeMod.trans_lt`,
  `PaperLib.Ordinal.eventuallyLeMod_atTop_iff`
- `PaperLib.Cardinal.IsModScale`, `PaperLib.Cardinal.isModScale_def`,
  `PaperLib.Cardinal.isModScale_iff`, `PaperLib.Cardinal.isModScale_iff_le`
- `PaperLib.Cardinal.HasTrueCofinality`, `PaperLib.Cardinal.hasTrueCofinality_def`,
  `PaperLib.Cardinal.hasTrueCofinality_iff`, `PaperLib.Cardinal.HasTrueCofinality.unique`,
  `PaperLib.Cardinal.HasTrueCofinality.le_of_isModScale`,
  `PaperLib.Cardinal.hasTrueCofinality_iff_isLeast_isModScale`
- `PaperLib.Cardinal.eventually_isCofinal_image_of_isModScale`,
  `PaperLib.Cardinal.eventually_mk_image_eq_of_isModScale`
- `PaperLib.Cardinal.IsFilterScale`, `PaperLib.Cardinal.isFilterScale_def`,
  `PaperLib.Cardinal.isFilterScale_iff`, `PaperLib.Cardinal.IsModScale.isFilterScale`
- `PaperLib.Cardinal.hasTrueCofinality_const_aleph_one`,
  `PaperLib.Cardinal.not_hasTrueCofinality_const_aleph_one_aleph0`

- (`\label{sec:pcf-scales}`, following
  S. Shelah, *Cardinal Arithmetic*, Oxford Logic Guides 29, 1994):
  - `\label{def:pcf-scales-eventually-mod-order}`: `PaperLib.Ordinal.EventuallyLtMod`,
    `PaperLib.Ordinal.EventuallyLeMod`.
  - `\label{lem:pcf-scales-eventually-mod-order-props}`: `PaperLib.Ordinal.EventuallyLtMod.trans`,
    `PaperLib.Ordinal.EventuallyLtMod.irrefl`, `PaperLib.Ordinal.EventuallyLtMod.asymm`,
    `PaperLib.Ordinal.eventuallyLtMod_atTop_iff`, `PaperLib.Ordinal.EventuallyLeMod.refl`,
    `PaperLib.Ordinal.EventuallyLeMod.trans`, `PaperLib.Ordinal.eventuallyLeMod_atTop_iff`.
  - `\label{def:pcf-scales-mod-scale-and-tcf}`: `PaperLib.Cardinal.IsModScale`,
    `PaperLib.Cardinal.HasTrueCofinality`.
  - `\label{lem:pcf-scales-isModScale-iff-le}`: `PaperLib.Cardinal.isModScale_iff_le`.
  - `\label{thm:pcf-scales-hasTrueCofinality-unique-and-isLeast}`:
    `PaperLib.Cardinal.HasTrueCofinality.unique`,
    `PaperLib.Cardinal.HasTrueCofinality.le_of_isModScale`,
    `PaperLib.Cardinal.hasTrueCofinality_iff_isLeast_isModScale`.
  - `\label{thm:pcf-scales-eventually-isCofinal-image-of-isModScale}`:
    `PaperLib.Cardinal.eventually_isCofinal_image_of_isModScale`,
    `PaperLib.Cardinal.eventually_mk_image_eq_of_isModScale`.
  - `\label{def:pcf-scales-isFilterScale}`: `PaperLib.Cardinal.IsFilterScale`.
  - `\label{thm:pcf-scales-isModScale-isFilterScale}`:
    `PaperLib.Cardinal.IsModScale.isFilterScale`.
  - `\label{ex:pcf-scales-tcf-const-aleph-one}`:
    `PaperLib.Cardinal.hasTrueCofinality_const_aleph_one`,
    `PaperLib.Cardinal.not_hasTrueCofinality_const_aleph_one_aleph0`.
-/

public section

open Filter Order Set
open scoped Cardinal Ordinal

universe u

namespace PaperLib.Ordinal

section EventuallyMod

variable {ι : Type*} {α : ι → Type*}

/-- Pointwise strict dominance modulo a filter `F`: `EventuallyLtMod F f g` holds when
`f i < g i` for `F`-almost every `i : ι`. -/
@[expose] def EventuallyLtMod (F : Filter ι) {α : ι → Type*} [∀ i, LT (α i)]
    (f g : ∀ i, α i) : Prop :=
  ∀ᶠ i in F, f i < g i

/-- Definitional unfolding of `PaperLib.Ordinal.EventuallyLtMod`. -/
theorem eventuallyLtMod_def (F : Filter ι) [∀ i, LT (α i)] (f g : ∀ i, α i) :
    EventuallyLtMod F f g = (∀ᶠ i in F, f i < g i) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Ordinal.EventuallyLtMod`. -/
@[grind =]
theorem eventuallyLtMod_iff {F : Filter ι} [∀ i, LT (α i)] {f g : ∀ i, α i} :
    EventuallyLtMod F f g ↔ ∀ᶠ i in F, f i < g i :=
  Iff.rfl

/-- Pointwise weak dominance modulo a filter `F`: `EventuallyLeMod F f g` holds when
`f i ≤ g i` for `F`-almost every `i : ι`. -/
@[expose] def EventuallyLeMod (F : Filter ι) {α : ι → Type*} [∀ i, LE (α i)]
    (f g : ∀ i, α i) : Prop :=
  ∀ᶠ i in F, f i ≤ g i

/-- Definitional unfolding of `PaperLib.Ordinal.EventuallyLeMod`. -/
theorem eventuallyLeMod_def (F : Filter ι) [∀ i, LE (α i)] (f g : ∀ i, α i) :
    EventuallyLeMod F f g = (∀ᶠ i in F, f i ≤ g i) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Ordinal.EventuallyLeMod`. -/
@[grind =]
theorem eventuallyLeMod_iff {F : Filter ι} [∀ i, LE (α i)] {f g : ∀ i, α i} :
    EventuallyLeMod F f g ↔ ∀ᶠ i in F, f i ≤ g i :=
  Iff.rfl

/-- Strict dominance modulo `F` implies weak dominance modulo `F` when `∀ i, Preorder (α i)`. -/
theorem EventuallyLtMod.eventuallyLeMod {F : Filter ι} [∀ i, Preorder (α i)] {f g : ∀ i, α i}
    (h : EventuallyLtMod F f g) : EventuallyLeMod F f g :=
  h.mono fun _ hi ↦ hi.le

/-- Strict dominance modulo `F` is transitive when every fiber is a preorder. -/
theorem EventuallyLtMod.trans {F : Filter ι} [∀ i, Preorder (α i)] {f g h : ∀ i, α i}
    (hfg : EventuallyLtMod F f g) (hgh : EventuallyLtMod F g h) : EventuallyLtMod F f h :=
  (hfg.and hgh).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- Weak dominance modulo `F` is reflexive when every fiber is a preorder. -/
theorem EventuallyLeMod.refl (F : Filter ι) [∀ i, Preorder (α i)] (f : ∀ i, α i) :
    EventuallyLeMod F f f :=
  Eventually.of_forall fun _ ↦ le_rfl

/-- Weak dominance modulo `F` is transitive when every fiber is a preorder. -/
theorem EventuallyLeMod.trans {F : Filter ι} [∀ i, Preorder (α i)] {f g h : ∀ i, α i}
    (hfg : EventuallyLeMod F f g) (hgh : EventuallyLeMod F g h) : EventuallyLeMod F f h :=
  (hfg.and hgh).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- Mixed transitivity: `f < g` modulo `F` and `g ≤ h` modulo `F` imply `f < h` modulo `F`. -/
theorem EventuallyLtMod.trans_le {F : Filter ι} [∀ i, Preorder (α i)] {f g h : ∀ i, α i}
    (hfg : EventuallyLtMod F f g) (hgh : EventuallyLeMod F g h) : EventuallyLtMod F f h :=
  (hfg.and hgh).mono fun _ ⟨h1, h2⟩ ↦ lt_of_lt_of_le h1 h2

/-- Mixed transitivity: `f ≤ g` modulo `F` and `g < h` modulo `F` imply `f < h` modulo `F`. -/
theorem EventuallyLeMod.trans_lt {F : Filter ι} [∀ i, Preorder (α i)] {f g h : ∀ i, α i}
    (hfg : EventuallyLeMod F f g) (hgh : EventuallyLtMod F g h) : EventuallyLtMod F f h :=
  (hfg.and hgh).mono fun _ ⟨h1, h2⟩ ↦ lt_of_le_of_lt h1 h2

/-- Strict dominance modulo a nontrivial filter `F` is irreflexive. -/
theorem EventuallyLtMod.irrefl {F : Filter ι} [F.NeBot] [∀ i, Preorder (α i)] (f : ∀ i, α i) :
    ¬ EventuallyLtMod F f f := fun h ↦ by
  obtain ⟨i, hi⟩ := h.exists
  exact (lt_irrefl (f i)) hi

/-- Strict dominance modulo a nontrivial filter `F` is asymmetric. -/
theorem EventuallyLtMod.asymm {F : Filter ι} [F.NeBot] [∀ i, Preorder (α i)] {f g : ∀ i, α i}
    (hfg : EventuallyLtMod F f g) (hgf : EventuallyLtMod F g f) : False :=
  EventuallyLtMod.irrefl f (hfg.trans hgf)

/-- Characterization of `EventuallyLtMod` along `Filter.atTop` on a nonempty directed preorder. -/
theorem eventuallyLtMod_atTop_iff [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [∀ i, LT (α i)]
    {f g : ∀ i, α i} :
    EventuallyLtMod (Filter.atTop : Filter ι) f g ↔ ∃ i₀ : ι, ∀ i, i₀ ≤ i → f i < g i := by
  rw [eventuallyLtMod_iff, Filter.eventually_atTop]

/-- Characterization of `EventuallyLeMod` along `Filter.atTop` on a nonempty directed preorder. -/
theorem eventuallyLeMod_atTop_iff [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [∀ i, LE (α i)]
    {f g : ∀ i, α i} :
    EventuallyLeMod (Filter.atTop : Filter ι) f g ↔ ∃ i₀ : ι, ∀ i, i₀ ≤ i → f i ≤ g i := by
  rw [eventuallyLeMod_iff, Filter.eventually_atTop]

end EventuallyMod

end PaperLib.Ordinal

open Cardinal

namespace PaperLib.Cardinal

section ScalesAndTrueCofinality

variable {ι : Type u}

/-- A map `f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType` is a modular scale in
$\prod_{i} \lambda_i$ modulo `F` of length `κ` if it is strictly increasing modulo `F` and every
element of the product is strictly bounded modulo `F` by some `f α`. -/
@[expose] def IsModScale (lam : ι → Cardinal.{u}) (F : Filter ι) (κ : Cardinal.{u})
    (f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType) : Prop :=
  (∀ ⦃α β : κ.ord.ToType⦄, α < β → ∀ᶠ i in F, f α i < f β i) ∧
    (∀ g : ∀ i : ι, (lam i).ord.ToType, ∃ α : κ.ord.ToType, ∀ᶠ i in F, g i < f α i)

/-- Definitional unfolding of `PaperLib.Cardinal.IsModScale`. -/
theorem isModScale_def (lam : ι → Cardinal.{u}) (F : Filter ι) (κ : Cardinal.{u})
    (f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType) :
    IsModScale lam F κ f =
      ((∀ ⦃α β : κ.ord.ToType⦄, α < β → ∀ᶠ i in F, f α i < f β i) ∧
        (∀ g : ∀ i : ι, (lam i).ord.ToType, ∃ α : κ.ord.ToType, ∀ᶠ i in F, g i < f α i)) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Cardinal.IsModScale`. -/
@[grind =]
theorem isModScale_iff {lam : ι → Cardinal.{u}} {F : Filter ι} {κ : Cardinal.{u}}
    {f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType} :
    IsModScale lam F κ f ↔
      (∀ ⦃α β : κ.ord.ToType⦄, α < β → ∀ᶠ i in F, f α i < f β i) ∧
        (∀ g : ∀ i : ι, (lam i).ord.ToType, ∃ α : κ.ord.ToType, ∀ᶠ i in F, g i < f α i) :=
  Iff.rfl

/-- For an infinite length `ℵ₀ ≤ κ`, a strictly `F`-increasing sequence in
$\prod_i \lambda_i$ is cofinal with respect to `<` modulo `F` if and only if it is cofinal with
respect to `≤` modulo `F`. -/
theorem isModScale_iff_le {lam : ι → Cardinal.{u}} {F : Filter ι} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) {f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType} :
    IsModScale lam F κ f ↔
      (∀ ⦃α β : κ.ord.ToType⦄, α < β → ∀ᶠ i in F, f α i < f β i) ∧
        (∀ g : ∀ i : ι, (lam i).ord.ToType, ∃ α : κ.ord.ToType, ∀ᶠ i in F, g i ≤ f α i) := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  refine ⟨fun ⟨hmono, hcof⟩ ↦ ⟨hmono, fun g ↦ ?_⟩, fun ⟨hmono, hcof⟩ ↦ ⟨hmono, fun g ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := hcof g
    exact ⟨α, hα.mono fun _ hi ↦ hi.le⟩
  · obtain ⟨α, hα⟩ := hcof g
    obtain ⟨β, hαβ⟩ := exists_gt α
    exact ⟨β, (hα.and (hmono hαβ)).mono fun _ ⟨h1, h2⟩ ↦ lt_of_le_of_lt h1 h2⟩

/-- The cardinal `κ` is the true cofinality of $\prod_{i} \lambda_i$ modulo `F`
(`HasTrueCofinality lam F κ`) if `κ` is regular and there exists a modular scale of length `κ`. -/
@[expose] def HasTrueCofinality (lam : ι → Cardinal.{u}) (F : Filter ι) (κ : Cardinal.{u}) : Prop :=
  κ.IsRegular ∧ ∃ f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType, IsModScale lam F κ f

/-- Definitional unfolding of `PaperLib.Cardinal.HasTrueCofinality`. -/
theorem hasTrueCofinality_def (lam : ι → Cardinal.{u}) (F : Filter ι) (κ : Cardinal.{u}) :
    HasTrueCofinality lam F κ =
      (κ.IsRegular ∧ ∃ f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType, IsModScale lam F κ f) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Cardinal.HasTrueCofinality`. -/
@[grind =]
theorem hasTrueCofinality_iff {lam : ι → Cardinal.{u}} {F : Filter ι} {κ : Cardinal.{u}} :
    HasTrueCofinality lam F κ ↔
      κ.IsRegular ∧ ∃ f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType, IsModScale lam F κ f :=
  Iff.rfl

private lemma exists_bddAbove_of_isModScale_of_lt {lam : ι → Cardinal.{u}} {F : Filter ι}
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType} (hf : IsModScale lam F κ f)
    {μ : Cardinal.{u}} (hμ : μ < κ) (g : μ.ord.ToType → ∀ i : ι, (lam i).ord.ToType) :
    ∃ α : κ.ord.ToType, ∀ β : μ.ord.ToType, ∀ᶠ i in F, g β i < f α i := by
  choose ψ hψ using fun β : μ.ord.ToType ↦ hf.2 (g β)
  have hcard : #(Set.range ψ) < Order.cof κ.ord.ToType := by
    rw [Ordinal.cof_toType, hκ.cof_ord]
    exact (mk_range_le.trans_eq (mk_ord_toType μ)).trans_lt hμ
  have hnc : ¬ IsCofinal (Set.range ψ) := fun hc ↦ hcard.not_ge (Order.cof_le hc)
  rw [IsCofinal] at hnc
  push Not at hnc
  obtain ⟨α, hα⟩ := hnc
  refine ⟨α, fun β ↦ ?_⟩
  have hlt : ψ β < α := hα (ψ β) (Set.mem_range_self β)
  exact ((hψ β).and (hf.1 hlt)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- If `F.NeBot` and `HasTrueCofinality lam F κ`, then every modular scale for `(lam, F)` has
length at least `κ`. -/
theorem HasTrueCofinality.le_of_isModScale {lam : ι → Cardinal.{u}} {F : Filter ι} [F.NeBot]
    {κ κ' : Cardinal.{u}} (hκ : HasTrueCofinality lam F κ)
    {f' : κ'.ord.ToType → ∀ i : ι, (lam i).ord.ToType} (hf' : IsModScale lam F κ' f') :
    κ ≤ κ' := by
  by_contra! hlt
  obtain ⟨hκreg, f, hf⟩ := hκ
  obtain ⟨α, hα⟩ := exists_bddAbove_of_isModScale_of_lt hκreg hf hlt f'
  obtain ⟨β, hβ⟩ := hf'.2 (f α)
  obtain ⟨i, hi1, hi2⟩ := (hβ.and (hα β)).exists
  exact (lt_irrefl (f α i)) (hi1.trans hi2)

/-- Uniqueness of true cofinality when the filter `F` is nontrivial (`F.NeBot`). -/
theorem HasTrueCofinality.unique {lam : ι → Cardinal.{u}} {F : Filter ι} [F.NeBot]
    {κ₁ κ₂ : Cardinal.{u}} (h₁ : HasTrueCofinality lam F κ₁)
    (h₂ : HasTrueCofinality lam F κ₂) : κ₁ = κ₂ :=
  le_antisymm (h₁.le_of_isModScale h₂.2.choose_spec) (h₂.le_of_isModScale h₁.2.choose_spec)

private lemma exists_strictMono_cofinal_isModScale {lam : ι → Cardinal.{u}} {F : Filter ι}
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType}
    (hf : IsModScale lam F κ f) :
    ∃ g : κ.ord.cof.ord.ToType → ∀ i : ι, (lam i).ord.ToType,
      IsModScale lam F κ.ord.cof g := by
  have : Nonempty κ.ord.ToType :=
    mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ (aleph0_pos.trans_le hκ).ne')
  obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hs_type
  have hsub : κ.ord.cof.ord = typeLT s := hs_type.symm
  let e : κ.ord.cof.ord.ToType ≃o s :=
    OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (by rw [Ordinal.type_toType, hsub])).some
  refine ⟨fun γ ↦ f (e γ).1, fun γ₁ γ₂ hlt ↦ hf.1 (Subtype.coe_lt_coe.mpr (e.strictMono hlt)),
    fun g ↦ ?_⟩
  obtain ⟨α, hα⟩ := hf.2 g
  obtain ⟨β, hβs, hαβ⟩ := hs_cof α
  refine ⟨e.symm ⟨β, hβs⟩, ?_⟩
  dsimp only
  rw [show (e (e.symm ⟨β, hβs⟩) : κ.ord.ToType) = β by rw [OrderIso.apply_symm_apply]]
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact hα
  · exact (hα.and (hf.1 hlt)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- When `F.NeBot` and `ℵ₀ ≤ κ`, `HasTrueCofinality lam F κ` holds if and only if `κ` is the
least cardinal admitting a modular scale in `(lam, F)`. -/
theorem hasTrueCofinality_iff_isLeast_isModScale {lam : ι → Cardinal.{u}} {F : Filter ι} [F.NeBot]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    HasTrueCofinality lam F κ ↔
      (∃ f : κ.ord.ToType → ∀ i : ι, (lam i).ord.ToType, IsModScale lam F κ f) ∧
        ∀ κ' : Cardinal.{u},
          (∃ f' : κ'.ord.ToType → ∀ i : ι, (lam i).ord.ToType, IsModScale lam F κ' f') →
            κ ≤ κ' := by
  constructor
  · intro h
    exact ⟨h.2, fun κ' ⟨f', hf'⟩ ↦ h.le_of_isModScale hf'⟩
  · rintro ⟨⟨f, hf⟩, hmin⟩
    refine ⟨⟨hκ, ?_⟩, f, hf⟩
    exact hmin κ.ord.cof (exists_strictMono_cofinal_isModScale hκ hf)

end ScalesAndTrueCofinality

section CofinalProjections

/-- **Key PCF projection lemma**: let `θ` be a positive cardinal, `lam : θ.ord.ToType →
Cardinal.{u}` with `∀ i, 0 < lam i`, and `f` a modular scale in `lam` modulo `Filter.atTop` of
length `κ`. Then for any `A : Set κ.ord.ToType` of cardinality `#A = κ`, eventually for `i` in
`Filter.atTop`, the projection `{ f α i | α ∈ A }` is cofinal in `(lam i).ord.ToType`. -/
theorem eventually_isCofinal_image_of_isModScale {θ κ : Cardinal.{u}}
    (hθ : 0 < θ) (lam : θ.ord.ToType → Cardinal.{u}) (hlam : ∀ i, 0 < lam i)
    {f : κ.ord.ToType → ∀ i : θ.ord.ToType, (lam i).ord.ToType}
    (hf : IsModScale lam Filter.atTop κ f) {A : Set κ.ord.ToType} (hA : #A = κ) :
    ∀ᶠ i in Filter.atTop, IsCofinal { x : (lam i).ord.ToType | ∃ α ∈ A, f α i = x } := by
  classical
  have : Nonempty θ.ord.ToType :=
    mk_ne_zero_iff.mp ((mk_ord_toType θ).symm ▸ hθ.ne')
  have hne_lam : ∀ i, Nonempty (lam i).ord.ToType := fun i ↦
    mk_ne_zero_iff.mp ((mk_ord_toType (lam i)).symm ▸ (hlam i).ne')
  have hA_cof : IsCofinal A := by
    by_contra hnc
    rw [IsCofinal] at hnc
    push Not at hnc
    obtain ⟨β, hβ⟩ := hnc
    have hsub : A ⊆ Set.Iio β := fun α hα ↦ hβ α hα
    have hlt : #A < κ :=
      (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        ((Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType κ))
    exact hlt.ne hA
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  have hbad_cof : IsCofinal { i : θ.ord.ToType |
      ¬ IsCofinal { x : (lam i).ord.ToType | ∃ α ∈ A, f α i = x } } := fun j ↦ by
    obtain ⟨i, hij, hi⟩ := hnot j
    exact ⟨i, hi, hij⟩
  choose g_of hg_of using fun (i : θ.ord.ToType)
      (hi : ¬ IsCofinal { x : (lam i).ord.ToType | ∃ α ∈ A, f α i = x }) ↦
    not_isCofinal_iff.mp hi
  let bound : ∀ i : θ.ord.ToType, (lam i).ord.ToType := fun i ↦
    if hi : ¬ IsCofinal { x : (lam i).ord.ToType | ∃ α ∈ A, f α i = x } then
      g_of i hi
    else
      Classical.arbitrary (lam i).ord.ToType
  obtain ⟨α₀, hα₀⟩ := hf.2 bound
  rw [Filter.eventually_atTop] at hα₀
  obtain ⟨i₀, hi₀⟩ := hα₀
  obtain ⟨α, hαA, hα₀α⟩ := hA_cof α₀
  have hlt_tail : ∃ i₁ : θ.ord.ToType, ∀ i, i₁ ≤ i → bound i < f α i := by
    rcases eq_or_lt_of_le hα₀α with rfl | hlt
    · exact ⟨i₀, hi₀⟩
    · obtain ⟨i₁', hi₁'⟩ := Filter.eventually_atTop.mp (hf.1 hlt)
      obtain ⟨j, hj1, hj2⟩ := exists_ge_ge i₀ i₁'
      exact ⟨j, fun i hi ↦ (hi₀ i (hj1.trans hi)).trans (hi₁' i (hj2.trans hi))⟩
  obtain ⟨i₁, hi₁⟩ := hlt_tail
  obtain ⟨i, hncof, hi_le⟩ := hbad_cof i₁
  have hbound : f α i < bound i := by
    have hmem : f α i ∈ { x : (lam i).ord.ToType | ∃ α' ∈ A, f α' i = x } := ⟨α, hαA, rfl⟩
    have hncof' : ¬ IsCofinal { x : (lam i).ord.ToType | ∃ α ∈ A, f α i = x } := hncof
    have hspec := hg_of i hncof' (f α i) hmem
    dsimp only [bound]
    rw [dite_eq_left hncof']
    exact hspec
  exact (lt_asymm hbound) (hi₁ i hi_le)

/-- Corollary of `PaperLib.Cardinal.eventually_isCofinal_image_of_isModScale`: if every coordinate
`lam i` is regular, then for any `A : Set κ.ord.ToType` with `#A = κ`, eventually for `i` in
`Filter.atTop`, the projection `{ f α i | α ∈ A }` has cardinality `lam i`. -/
theorem eventually_mk_image_eq_of_isModScale {θ κ : Cardinal.{u}}
    (hθ : 0 < θ) (lam : θ.ord.ToType → Cardinal.{u})
    (hlam : ∀ i, (lam i).IsRegular)
    {f : κ.ord.ToType → ∀ i : θ.ord.ToType, (lam i).ord.ToType}
    (hf : IsModScale lam Filter.atTop κ f) {A : Set κ.ord.ToType} (hA : #A = κ) :
    ∀ᶠ i in Filter.atTop, #{ x : (lam i).ord.ToType | ∃ α ∈ A, f α i = x } = lam i := by
  refine (eventually_isCofinal_image_of_isModScale hθ lam (fun i ↦ (hlam i).pos)
    hf hA).mono fun i hicof ↦ ?_
  apply le_antisymm
  · exact (Cardinal.mk_set_le _).trans_eq (mk_ord_toType (lam i))
  · have hle := Order.cof_le hicof
    rwa [Ordinal.cof_toType, (hlam i).cof_ord] at hle

end CofinalProjections

section FilterScales

variable {ι : Type u}

/-- A map `η : κ.ord.ToType → ∀ i, (lam i).ord.ToType` is a filter-relative scale with respect
to coordinate filters `D : ∀ i, Filter (lam i).ord.ToType` and base filter `F : Filter ι` if for
every family `(A i ∈ D i)`, there exists `α₀ : κ.ord.ToType` such that for all `α ≥ α₀`,
`∀ᶠ i in F, η α i ∈ A i`. -/
@[expose] def IsFilterScale (lam : ι → Cardinal.{u}) (D : ∀ i, Filter (lam i).ord.ToType)
    (F : Filter ι) (κ : Cardinal.{u}) (η : κ.ord.ToType → ∀ i, (lam i).ord.ToType) : Prop :=
  ∀ A : (i : ι) → Set (lam i).ord.ToType, (∀ i, A i ∈ D i) →
    ∃ α₀ : κ.ord.ToType, ∀ α, α₀ ≤ α → ∀ᶠ i in F, η α i ∈ A i

/-- Definitional unfolding of `PaperLib.Cardinal.IsFilterScale`. -/
theorem isFilterScale_def (lam : ι → Cardinal.{u}) (D : ∀ i, Filter (lam i).ord.ToType)
    (F : Filter ι) (κ : Cardinal.{u}) (η : κ.ord.ToType → ∀ i, (lam i).ord.ToType) :
    IsFilterScale lam D F κ η =
      (∀ A : (i : ι) → Set (lam i).ord.ToType, (∀ i, A i ∈ D i) →
        ∃ α₀ : κ.ord.ToType, ∀ α, α₀ ≤ α → ∀ᶠ i in F, η α i ∈ A i) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Cardinal.IsFilterScale`. -/
@[grind =]
theorem isFilterScale_iff {lam : ι → Cardinal.{u}} {D : ∀ i, Filter (lam i).ord.ToType}
    {F : Filter ι} {κ : Cardinal.{u}} {η : κ.ord.ToType → ∀ i, (lam i).ord.ToType} :
    IsFilterScale lam D F κ η ↔
      ∀ A : (i : ι) → Set (lam i).ord.ToType, (∀ i, A i ∈ D i) →
        ∃ α₀ : κ.ord.ToType, ∀ α, α₀ ≤ α → ∀ᶠ i in F, η α i ∈ A i :=
  Iff.rfl

/-- Every modular scale `IsModScale lam F κ f` with `∀ i, 0 < lam i` is a filter-relative scale
with respect to the coordinate tail filters `fun _ ↦ Filter.atTop`. -/
theorem IsModScale.isFilterScale {lam : ι → Cardinal.{u}} (hlam : ∀ i, 0 < lam i)
    {F : Filter ι} {κ : Cardinal.{u}} {f : κ.ord.ToType → ∀ i, (lam i).ord.ToType}
    (hf : IsModScale lam F κ f) :
    IsFilterScale lam (fun _ ↦ Filter.atTop) F κ f := by
  have : ∀ i, Nonempty (lam i).ord.ToType := fun i ↦
    mk_ne_zero_iff.mp ((mk_ord_toType (lam i)).symm ▸ (hlam i).ne')
  intro A hA
  choose g hg using fun i ↦ Filter.eventually_atTop.mp (Filter.eventually_iff.mpr (hA i))
  obtain ⟨α₀, hα₀⟩ := hf.2 g
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact hα₀.mono fun i hi ↦ hg i (f α₀ i) hi.le
  · exact (hα₀.and (hf.1 hlt)).mono fun i ⟨h1, h2⟩ ↦ hg i (f α i) (h1.trans h2).le

end FilterScales

section Witnesses

/-- Positive witness: the constant sequence `ℵ₁` indexed by `ℵ₀` has true cofinality `ℵ₁`
modulo `Filter.atTop`. -/
theorem hasTrueCofinality_const_aleph_one :
    HasTrueCofinality (fun _ : (ℵ₀ : Cardinal.{u}).ord.ToType ↦ (ℵ₁ : Cardinal.{u}))
      Filter.atTop (ℵ₁ : Cardinal.{u}) := by
  refine ⟨isRegular_aleph_one, fun α _ ↦ α, fun α β hlt ↦ Eventually.of_forall fun _ ↦ hlt,
    fun g ↦ ?_⟩
  have hcard : #(Set.range g) < Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]
    exact (mk_range_le.trans_eq (mk_ord_toType ℵ₀)).trans_lt aleph0_lt_aleph_one
  have hnc : ¬ IsCofinal (Set.range g) := fun hc ↦ hcard.not_ge (Order.cof_le hc)
  rw [IsCofinal] at hnc
  push Not at hnc
  obtain ⟨α, hα⟩ := hnc
  exact ⟨α, Eventually.of_forall fun i ↦ hα (g i) (Set.mem_range_self i)⟩

/-- Negative witness: the constant sequence `ℵ₁` indexed by `ℵ₀` does not have true cofinality
`ℵ₀` modulo `Filter.atTop`. -/
theorem not_hasTrueCofinality_const_aleph_one_aleph0 :
    ¬ HasTrueCofinality (fun _ : (ℵ₀ : Cardinal.{u}).ord.ToType ↦ (ℵ₁ : Cardinal.{u}))
      Filter.atTop (ℵ₀ : Cardinal.{u}) := by
  intro h
  have heq := hasTrueCofinality_const_aleph_one.unique h
  exact aleph0_lt_aleph_one.ne' heq

end Witnesses

end PaperLib.Cardinal
