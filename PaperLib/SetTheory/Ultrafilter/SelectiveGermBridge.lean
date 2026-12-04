module

public import PaperLib.Order.Filter.SelectiveUltrafilter
public import Mathlib.Order.Filter.Germ.Basic

import PaperLib.Order.Filter.BoundedUltralimit
import PaperLib.Order.Filter.ModFiniteTukey
import PaperLib.Order.Filter.PuritzSky
import PaperLib.Order.Filter.RapidUltrafilter
import PaperLib.Order.Filter.RudinKeisler
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Selective, P-Point, and Q-Point Ultrafilters via Filter Germs

This module builds a germ-theoretic bridge between filter-modulo-sets predicates
(`Filter.IsInjMod`, `Filter.IsAlmostInjMod`, `Filter.IsBoundedMod`), finite partitions of
$\mathbb{N}$ (`Filter.IsFiniteNatPartition`), and the P-point, Q-point, and Ramsey selective
ultrafilter hierarchies (`Ultrafilter.IsPPointOn`, `Ultrafilter.IsPPoint`, `Ultrafilter.IsQPoint`,
`Ultrafilter.IsSelectiveOn`, `Ultrafilter.IsSelective`).

## Main declarations

- `PaperLib.SetTheory.Ultrafilter.IsGermInj`,
  `PaperLib.SetTheory.Ultrafilter.IsGermFiniteToOne`,
  `PaperLib.SetTheory.Ultrafilter.IsGermBounded`: germ-level lifts of injectivity, finite-to-one
  behavior, and upper boundedness modulo a filter, together with `_def`, `_iff`, `_coe`,
  filter-monotonicity, `Filter.Germ.compTendsto`, and `Filter.Germ.map` APIs, plus
  `PaperLib.SetTheory.Ultrafilter.isGermBounded_iff_isConstant_of_ultrafilter`.
- `PaperLib.SetTheory.Ultrafilter.partitionIndex`: canonical index map of a finite partition of
  $\mathbb{N}$ (`Filter.IsFiniteNatPartition`), proved to be finite-to-one as a germ at every
  filter and injective as a germ iff the filter contains a partition selector.
- `PaperLib.SetTheory.Ultrafilter.isSelective_iff_pPoint_and_qPoint`,
  `PaperLib.SetTheory.Ultrafilter.isSelective_iff_isPPointOn_and_isQPoint`,
  `PaperLib.SetTheory.Ultrafilter.isSelectiveOn_iff_isPPointOn_and_isQPoint`: Booth–Kunen
  equivalences linking `Ultrafilter.IsSelectiveOn`, `Ultrafilter.IsSelective`,
  `Ultrafilter.IsPPointOn`, `Ultrafilter.IsPPoint`, and `Ultrafilter.IsQPoint`.
- `PaperLib.SetTheory.Ultrafilter.pPoint_germSequence_almostMonochromaticOrFinite`,
  `PaperLib.SetTheory.Ultrafilter.qPoint_finiteToOne_germInjective`,
  `PaperLib.SetTheory.Ultrafilter.selectiveUltrafilter_germConstOrInjective`: canonical germ
  dichotomies and full iff characterizations on arbitrary carriers and on $\mathbb{N}$,
  countable germ-equality pseudo-intersections, Rudin–Keisler minimality of selective
  ultrafilters, and Rudin–Keisler transport of germ predicates along `Filter.Germ.compTendsto`.
- Non-vacuity, finite-partition, separation, and Continuum Hypothesis existence witnesses.

## Source correspondence

- Companion TeX outline (`SelectiveGermBridge.tex`):
  - `sec:spqg_germ_predicates`, `sec:spqg_finite_partitions`, `sec:spqg_booth_kunen`,
    `sec:spqg_germ_dichotomies`, `sec:spqg_witnesses`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Cardinal Filter Set

namespace PaperLib.SetTheory.Ultrafilter

/-! ### Section 1: Germ-Level Injectivity, Finite-to-One, and Boundedness Predicates -/

section GermPredicates

variable {α β γ : Type*}

/-- A germ `g : Filter.Germ l β` is *injective* (`IsGermInj`) if it is represented by a function
`f : α → β` that is injective on some member of the filter `l` (`l.IsInjMod f`). -/
def IsGermInj {l : Filter α} (g : Filter.Germ l β) : Prop :=
  ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsInjMod f

/-- Definitional unfolding of `IsGermInj`. -/
theorem isGermInj_def {l : Filter α} (g : Filter.Germ l β) :
    IsGermInj g = ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsInjMod f := by rfl

/-- Logical equivalence unfolding `IsGermInj`. -/
theorem isGermInj_iff {l : Filter α} {g : Filter.Germ l β} :
    IsGermInj g ↔ ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsInjMod f := by rfl

/-- A coerced function germ `(f : Filter.Germ l β)` is germ-injective iff `l.IsInjMod f`. -/
@[simp, grind =]
theorem isGermInj_coe {l : Filter α} (f : α → β) :
    IsGermInj (f : Filter.Germ l β) ↔ l.IsInjMod f := by
  refine ⟨fun ⟨f', hEq, hf'⟩ ↦ hf'.congr (Filter.Germ.coe_eq.mp hEq), fun hf ↦ ⟨f, rfl, hf⟩⟩

/-- Explicit set-witness characterization of `IsGermInj`. -/
theorem isGermInj_iff_exists_injOn {l : Filter α} {g : Filter.Germ l β} :
    IsGermInj g ↔ ∃ f : α → β, (f : Filter.Germ l β) = g ∧ ∃ X ∈ l, Set.InjOn f X := by
  simp only [isGermInj_iff, Filter.isInjMod_iff]

/-- Every globally injective map yields a germ-injective germ at every filter. -/
theorem isGermInj_of_injective (l : Filter α) {f : α → β} (hf : Function.Injective f) :
    IsGermInj (f : Filter.Germ l β) :=
  (isGermInj_coe f).mpr (Filter.isInjMod_of_injective l hf)

/-- The identity germ is germ-injective at every filter. -/
theorem isGermInj_id (l : Filter α) : IsGermInj ((id : α → α) : Filter.Germ l α) :=
  (isGermInj_coe id).mpr (Filter.isInjMod_id l)

/-- Every germ at the improper filter `⊥` is germ-injective. -/
theorem isGermInj_bot (g : Filter.Germ (⊥ : Filter α) β) : IsGermInj g := by
  induction g using Filter.Germ.inductionOn with
  | h f => exact (isGermInj_coe f).mpr (Filter.isInjMod_bot f)

/-- Germ injectivity is preserved when restricting to a finer filter `l₁ ≤ l₂`. -/
theorem IsGermInj.mono_filter {l₁ l₂ : Filter α} (h : l₁ ≤ l₂) {g : Filter.Germ l₂ β}
    (hg : IsGermInj g) : IsGermInj (g.compTendsto id h) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermInj_coe] at hg
    change IsGermInj (f : Filter.Germ l₁ β)
    rw [isGermInj_coe]
    exact hg.mono_filter h

/-- Precomposing a germ-injective germ along a map `φ` tending to `l` that is injective modulo `lc`
preserves germ injectivity. -/
theorem IsGermInj.compTendsto {l : Filter α} {lc : Filter γ} {g : Filter.Germ l β} {φ : γ → α}
    (hφ : Filter.Tendsto φ lc l) (hg : IsGermInj g) (hφ_inj : lc.IsInjMod φ) :
    IsGermInj (g.compTendsto φ hφ) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermInj_coe] at hg
    rw [Filter.Germ.coe_compTendsto, isGermInj_coe]
    exact (hg.mono_filter hφ).comp hφ_inj

/-- If `g.compTendsto φ hφ` is germ-injective, then `φ` is injective modulo `lc`. -/
theorem IsGermInj.of_compTendsto {l : Filter α} {lc : Filter γ} {g : Filter.Germ l β} {φ : γ → α}
    (hφ : Filter.Tendsto φ lc l) (hg : IsGermInj (g.compTendsto φ hφ)) : lc.IsInjMod φ := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.coe_compTendsto, isGermInj_coe] at hg
    exact hg.of_comp

/-- Postcomposing a germ-injective germ with a globally injective map preserves germ injectivity. -/
theorem IsGermInj.map_of_injective {l : Filter α} {g : Filter.Germ l β} (hg : IsGermInj g)
    {op : β → γ} (hop : Function.Injective op) : IsGermInj (g.map op) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermInj_coe] at hg
    rw [Filter.Germ.map_coe, isGermInj_coe]
    obtain ⟨X, hXl, hfinj⟩ := Filter.isInjMod_iff.mp hg
    exact Filter.isInjMod_iff.mpr ⟨X, hXl, fun x hx y hy hxy ↦ hfinj hx hy (hop hxy)⟩

/-- If `g.map op` is germ-injective, then `g` is already germ-injective. -/
theorem IsGermInj.of_map {l : Filter α} {g : Filter.Germ l β} {op : β → γ}
    (hg : IsGermInj (g.map op)) : IsGermInj g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.map_coe, isGermInj_coe] at hg
    rw [isGermInj_coe]
    exact hg.of_comp

/-- A germ `g : Filter.Germ l β` is *finite-to-one* (`IsGermFiniteToOne`) if it is represented by a
function `f : α → β` that is almost injective (finite-to-one on some set in `l`) modulo `l`. -/
def IsGermFiniteToOne {l : Filter α} (g : Filter.Germ l β) : Prop :=
  ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsAlmostInjMod f

/-- Definitional unfolding of `IsGermFiniteToOne`. -/
theorem isGermFiniteToOne_def {l : Filter α} (g : Filter.Germ l β) :
    IsGermFiniteToOne g = ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsAlmostInjMod f := by rfl

/-- Logical equivalence unfolding `IsGermFiniteToOne`. -/
theorem isGermFiniteToOne_iff {l : Filter α} {g : Filter.Germ l β} :
    IsGermFiniteToOne g ↔ ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsAlmostInjMod f := by rfl

/-- A coerced function germ `(f : Filter.Germ l β)` is finite-to-one iff `l.IsAlmostInjMod f`. -/
@[simp, grind =]
theorem isGermFiniteToOne_coe {l : Filter α} (f : α → β) :
    IsGermFiniteToOne (f : Filter.Germ l β) ↔ l.IsAlmostInjMod f := by
  refine ⟨fun ⟨f', hEq, hf'⟩ ↦ hf'.congr (Filter.Germ.coe_eq.mp hEq), fun hf ↦ ⟨f, rfl, hf⟩⟩

/-- Explicit finite-fiber witness characterization of `IsGermFiniteToOne`. -/
theorem isGermFiniteToOne_iff_exists_finite_fibers {l : Filter α} {g : Filter.Germ l β} :
    IsGermFiniteToOne g ↔
      ∃ f : α → β, (f : Filter.Germ l β) = g ∧ ∃ X ∈ l, ∀ y : β, (X ∩ f ⁻¹' {y}).Finite := by
  simp only [isGermFiniteToOne_iff, Filter.isAlmostInjMod_iff]

/-- Every germ-injective germ is finite-to-one. -/
theorem IsGermInj.isGermFiniteToOne {l : Filter α} {g : Filter.Germ l β} (hg : IsGermInj g) :
    IsGermFiniteToOne g := by
  rcases hg with ⟨f, rfl, hf⟩
  exact ⟨f, rfl, hf.isAlmostInjMod⟩

/-- Every globally injective map yields a finite-to-one germ at every filter. -/
theorem isGermFiniteToOne_of_injective (l : Filter α) {f : α → β} (hf : Function.Injective f) :
    IsGermFiniteToOne (f : Filter.Germ l β) :=
  (isGermInj_of_injective l hf).isGermFiniteToOne

/-- The identity germ is finite-to-one at every filter. -/
theorem isGermFiniteToOne_id (l : Filter α) :
    IsGermFiniteToOne ((id : α → α) : Filter.Germ l α) :=
  (isGermInj_id l).isGermFiniteToOne

/-- Every germ at the improper filter `⊥` is finite-to-one. -/
theorem isGermFiniteToOne_bot (g : Filter.Germ (⊥ : Filter α) β) : IsGermFiniteToOne g :=
  (isGermInj_bot g).isGermFiniteToOne

/-- Any map with globally finite fibers yields a finite-to-one germ at every filter. -/
theorem isGermFiniteToOne_of_forall_fiber_finite (l : Filter α) {f : α → β}
    (hf : ∀ y : β, (f ⁻¹' {y}).Finite) : IsGermFiniteToOne (f : Filter.Germ l β) := by
  rw [isGermFiniteToOne_coe, Filter.isAlmostInjMod_iff]
  exact ⟨Set.univ, Filter.univ_mem, fun y ↦ by simpa only [Set.univ_inter] using hf y⟩

/-- Finite-to-one germ behavior is preserved when restricting to a finer filter `l₁ ≤ l₂`. -/
theorem IsGermFiniteToOne.mono_filter {l₁ l₂ : Filter α} (h : l₁ ≤ l₂) {g : Filter.Germ l₂ β}
    (hg : IsGermFiniteToOne g) : IsGermFiniteToOne (g.compTendsto id h) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermFiniteToOne_coe] at hg
    change IsGermFiniteToOne (f : Filter.Germ l₁ β)
    rw [isGermFiniteToOne_coe]
    exact hg.mono_filter h

/-- Precomposing a finite-to-one germ along a map `φ` tending to `l` that is finite-to-one modulo
`lc` preserves finite-to-one germ behavior. -/
theorem IsGermFiniteToOne.compTendsto {l : Filter α} {lc : Filter γ} {g : Filter.Germ l β}
    {φ : γ → α} (hφ : Filter.Tendsto φ lc l) (hg : IsGermFiniteToOne g)
    (hφ_fin : lc.IsAlmostInjMod φ) : IsGermFiniteToOne (g.compTendsto φ hφ) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermFiniteToOne_coe] at hg
    rw [Filter.Germ.coe_compTendsto, isGermFiniteToOne_coe]
    exact (hg.mono_filter hφ).comp hφ_fin

/-- If `g.compTendsto φ hφ` is finite-to-one, then `φ` is finite-to-one modulo `lc`. -/
theorem IsGermFiniteToOne.of_compTendsto {l : Filter α} {lc : Filter γ} {g : Filter.Germ l β}
    {φ : γ → α} (hφ : Filter.Tendsto φ lc l) (hg : IsGermFiniteToOne (g.compTendsto φ hφ)) :
    lc.IsAlmostInjMod φ := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.coe_compTendsto, isGermFiniteToOne_coe] at hg
    exact hg.of_comp

/-- Postcomposing a finite-to-one germ with a finite-to-one map preserves finite-to-one behavior. -/
theorem IsGermFiniteToOne.map_of_forall_fiber_finite {l : Filter α} {g : Filter.Germ l β}
    (hg : IsGermFiniteToOne g) {op : β → γ} (hop : ∀ z : γ, (op ⁻¹' {z}).Finite) :
    IsGermFiniteToOne (g.map op) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermFiniteToOne_coe] at hg
    rw [Filter.Germ.map_coe, isGermFiniteToOne_coe]
    exact (Filter.isAlmostInjMod_comp_iff_of_forall_fiber_finite hop).mpr hg

/-- If `g.map op` is finite-to-one, then `g` is already finite-to-one. -/
theorem IsGermFiniteToOne.of_map {l : Filter α} {g : Filter.Germ l β} {op : β → γ}
    (hg : IsGermFiniteToOne (g.map op)) : IsGermFiniteToOne g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.map_coe, isGermFiniteToOne_coe] at hg
    rw [isGermFiniteToOne_coe]
    exact hg.of_comp

/-- A germ `g : Filter.Germ l β` into a type with `≤` is *bounded* (`IsGermBounded`) if it is
represented by a function `f : α → β` that is eventually bounded above modulo `l`. -/
def IsGermBounded [LE β] {l : Filter α} (g : Filter.Germ l β) : Prop :=
  ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsBoundedMod f

/-- Definitional unfolding of `IsGermBounded`. -/
theorem isGermBounded_def [LE β] {l : Filter α} (g : Filter.Germ l β) :
    IsGermBounded g = ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsBoundedMod f := by rfl

/-- Logical equivalence unfolding `IsGermBounded`. -/
theorem isGermBounded_iff [LE β] {l : Filter α} {g : Filter.Germ l β} :
    IsGermBounded g ↔ ∃ f : α → β, (f : Filter.Germ l β) = g ∧ l.IsBoundedMod f := by rfl

/-- A coerced function germ `(f : Filter.Germ l β)` is germ-bounded iff `l.IsBoundedMod f`. -/
@[simp, grind =]
theorem isGermBounded_coe [LE β] {l : Filter α} (f : α → β) :
    IsGermBounded (f : Filter.Germ l β) ↔ l.IsBoundedMod f := by
  refine ⟨fun ⟨f', hEq, c, hc⟩ ↦ ?_, fun hf ↦ ⟨f, rfl, hf⟩⟩
  refine ⟨c, ?_⟩
  filter_upwards [Filter.Germ.coe_eq.mp hEq, hc] with x hxeq hxle
  exact hxeq ▸ hxle

/-- Every constant germ into a preordered type is germ-bounded. -/
theorem isGermBounded_const [Preorder β] (l : Filter α) (b : β) :
    IsGermBounded (Filter.Germ.const b : Filter.Germ l β) :=
  (isGermBounded_coe (fun _ : α ↦ b)).mpr (Filter.IsBoundedMod.const l b)

/-- Every germ into an inhabited type with `≤` is bounded at the improper filter `⊥`. -/
theorem isGermBounded_bot [LE β] [Nonempty β] (g : Filter.Germ (⊥ : Filter α) β) :
    IsGermBounded g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    obtain ⟨b⟩ := ‹Nonempty β›
    exact (isGermBounded_coe f).mpr ⟨b, by simp⟩

/-- Downward monotonicity of `IsGermBounded`: if `g₁ ≤ g₂` and `g₂` is bounded, so is `g₁`. -/
theorem IsGermBounded.of_le [Preorder β] {l : Filter α} {g₁ g₂ : Filter.Germ l β}
    (hle : g₁ ≤ g₂) (hg₂ : IsGermBounded g₂) : IsGermBounded g₁ := by
  induction g₁, g₂ using Filter.Germ.inductionOn₂ with
  | h f₁ f₂ =>
    rw [isGermBounded_coe] at hg₂ ⊢
    exact hg₂.of_eventuallyLE (Filter.Germ.coe_le.mp hle)

/-- Germ boundedness is preserved when restricting to a finer filter `l₁ ≤ l₂`. -/
theorem IsGermBounded.mono_filter [LE β] {l₁ l₂ : Filter α} (h : l₁ ≤ l₂)
    {g : Filter.Germ l₂ β} (hg : IsGermBounded g) : IsGermBounded (g.compTendsto id h) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermBounded_coe] at hg
    change IsGermBounded (f : Filter.Germ l₁ β)
    rw [isGermBounded_coe]
    exact hg.mono_filter h

/-- Precomposing a bounded germ along any map `φ` tending to `l` preserves germ boundedness. -/
theorem IsGermBounded.compTendsto [LE β] {l : Filter α} {lc : Filter γ} {g : Filter.Germ l β}
    {φ : γ → α} (hφ : Filter.Tendsto φ lc l) (hg : IsGermBounded g) :
    IsGermBounded (g.compTendsto φ hφ) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermBounded_coe] at hg
    rw [Filter.Germ.coe_compTendsto, isGermBounded_coe]
    exact Filter.isBoundedMod_map_iff.mp (hg.mono_filter hφ)

/-- Postcomposing a bounded germ with a monotone map preserves germ boundedness. -/
theorem IsGermBounded.map_of_monotone [Preorder β] [Preorder γ] {l : Filter α}
    {g : Filter.Germ l β} (hg : IsGermBounded g) {op : β → γ} (hop : Monotone op) :
    IsGermBounded (g.map op) := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermBounded_coe] at hg
    rw [Filter.Germ.map_coe, isGermBounded_coe]
    obtain ⟨c, hc⟩ := hg
    exact ⟨op c, hc.mono fun _ hx ↦ hop hx⟩

/-- A germ `g : Filter.Germ l β` is constant iff it equals `Filter.Germ.const b` for some `b`. -/
theorem isConstant_germ_iff_exists_const {l : Filter α} {g : Filter.Germ l β} :
    g.IsConstant ↔ ∃ b : β, g = Filter.Germ.const b := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, Filter.Germ.coe_eq.mpr hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
    exact Filter.Germ.coe_eq.mp hb

/-- A coerced function germ `(f : Filter.Germ l β)` is constant iff `f` is eventually constant. -/
theorem isConstant_germ_coe_iff {l : Filter α} (f : α → β) :
    (f : Filter.Germ l β).IsConstant ↔ ∃ b : β, f =ᶠ[l] fun _ ↦ b := Iff.rfl

/-- Every constant germ into a preordered type is germ-bounded. -/
theorem IsGermBounded.of_isConstant [Preorder β] {l : Filter α} {g : Filter.Germ l β}
    (hg : g.IsConstant) : IsGermBounded g := by
  obtain ⟨b, rfl⟩ := isConstant_germ_iff_exists_const.mp hg
  exact isGermBounded_const l b

/-- Along an ultrafilter `U`, a germ of `ℕ`-valued functions is bounded if and only if it is
constant. -/
theorem isGermBounded_iff_isConstant_of_ultrafilter (U : Ultrafilter α)
    (g : Filter.Germ (U : Filter α) ℕ) : IsGermBounded g ↔ g.IsConstant := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermBounded_coe, isConstant_germ_coe_iff]
    rw [← not_iff_not, Ultrafilter.not_isBoundedMod_iff_isNonconstantMod,
      ← not_iff_not, Ultrafilter.not_isNonconstantMod_iff_exists_eventuallyEq_const, not_not]

/-- At any proper filter refining `Filter.cofinite`, no constant germ can be finite-to-one. -/
theorem not_isGermFiniteToOne_of_isConstant_of_le_cofinite {l : Filter α} [l.NeBot]
    (hl : l ≤ Filter.cofinite) {g : Filter.Germ l β} (hg : g.IsConstant) :
    ¬ IsGermFiniteToOne g := by
  obtain ⟨b, rfl⟩ := isConstant_germ_iff_exists_const.mp hg
  rw [Filter.Germ.const, isGermFiniteToOne_coe, Filter.isAlmostInjMod_iff]
  rintro ⟨X, hXl, hfin⟩
  have hXfin : X.Finite := by simpa only [Set.preimage_const_of_mem (Set.mem_singleton b),
    Set.inter_univ] using hfin b
  have hXc : Xᶜ ∈ l := hl (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hXfin))
  exact Filter.empty_notMem l (Set.inter_compl_self X ▸ Filter.inter_mem hXl hXc)

/-- At any proper filter refining `Filter.cofinite`, no constant germ can be germ-injective. -/
theorem not_isGermInj_of_isConstant_of_le_cofinite {l : Filter α} [l.NeBot]
    (hl : l ≤ Filter.cofinite) {g : Filter.Germ l β} (hg : g.IsConstant) :
    ¬ IsGermInj g :=
  fun hinj ↦ not_isGermFiniteToOne_of_isConstant_of_le_cofinite hl hg hinj.isGermFiniteToOne

end GermPredicates

/-! ### Section 2: Finite Partitions of `ℕ` and Partition-Index Germs -/

section FiniteNatPartitionGerms

/-- The unique block index `n : ℕ` such that `x ∈ I n`, for a finite partition `I` of `ℕ`. -/
noncomputable def partitionIndex {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I)
    (x : ℕ) : ℕ :=
  Classical.choose
    (Set.mem_iUnion.mp ((Filter.isFiniteNatPartition_iff.mp hI).2.2 ▸ Set.mem_univ x))

/-- Every natural number `x` belongs to the block `I (partitionIndex hI x)`. -/
theorem mem_partitionIndex {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I) (x : ℕ) :
    x ∈ I (partitionIndex hI x) :=
  Classical.choose_spec
    (Set.mem_iUnion.mp ((Filter.isFiniteNatPartition_iff.mp hI).2.2 ▸ Set.mem_univ x))

/-- The partition index of `x` equals `n` if and only if `x ∈ I n`. -/
@[simp]
theorem partitionIndex_eq_iff {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I) {x n : ℕ} :
    partitionIndex hI x = n ↔ x ∈ I n := by
  refine ⟨fun h ↦ h ▸ mem_partitionIndex hI x, fun hx ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp ((Filter.isFiniteNatPartition_iff.mp hI).2.1 hne)
    (mem_partitionIndex hI x) hx

/-- The fiber of `partitionIndex hI` over `n` is the `n`-th block `I n`. -/
@[simp]
theorem preimage_partitionIndex_singleton {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I)
    (n : ℕ) : partitionIndex hI ⁻¹' {n} = I n := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, partitionIndex_eq_iff hI]

/-- The partition-index germ of any finite partition of `ℕ` is finite-to-one at every filter `l`. -/
theorem isGermFiniteToOne_partitionIndex (l : Filter ℕ) {I : ℕ → Set ℕ}
    (hI : Filter.IsFiniteNatPartition I) :
    IsGermFiniteToOne (partitionIndex hI : Filter.Germ l ℕ) :=
  isGermFiniteToOne_of_forall_fiber_finite l fun n ↦ by
    rw [preimage_partitionIndex_singleton hI n]
    exact (Filter.isFiniteNatPartition_iff.mp hI).1 n

/-- `partitionIndex hI` is injective on `X` iff `X` meets every block in at most one element
(expressed via `Set.ncard`). -/
theorem injOn_partitionIndex_iff_ncard_le_one {I : ℕ → Set ℕ}
    (hI : Filter.IsFiniteNatPartition I) (X : Set ℕ) :
    Set.InjOn (partitionIndex hI) X ↔ ∀ n : ℕ, (X ∩ I n).ncard ≤ 1 := by
  have hfin : ∀ n : ℕ, (X ∩ I n).Finite := fun n ↦
    ((Filter.isFiniteNatPartition_iff.mp hI).1 n).subset Set.inter_subset_right
  refine ⟨fun hinj n ↦ (Set.ncard_le_one_iff (hfin n)).mpr fun {a b} ha hb ↦ ?_,
    fun hcard a ha b hb hEq ↦ ?_⟩
  · exact hinj ha.1 hb.1
      (((partitionIndex_eq_iff hI).mpr ha.2).trans ((partitionIndex_eq_iff hI).mpr hb.2).symm)
  · exact (Set.ncard_le_one_iff (hfin (partitionIndex hI a))).mp (hcard (partitionIndex hI a))
      ⟨ha, mem_partitionIndex hI a⟩ ⟨hb, (partitionIndex_eq_iff hI).mp hEq.symm⟩

/-- `partitionIndex hI` is injective on `X` iff `X ∩ I n` is a subsingleton for all `n`. -/
theorem injOn_partitionIndex_iff_subsingleton {I : ℕ → Set ℕ}
    (hI : Filter.IsFiniteNatPartition I) (X : Set ℕ) :
    Set.InjOn (partitionIndex hI) X ↔ ∀ n : ℕ, (X ∩ I n).Subsingleton := by
  rw [injOn_partitionIndex_iff_ncard_le_one hI X]
  refine forall_congr' fun n ↦ ?_
  have hfin : (X ∩ I n).Finite :=
    ((Filter.isFiniteNatPartition_iff.mp hI).1 n).subset Set.inter_subset_right
  have : Finite ↑(X ∩ I n) := hfin.to_subtype
  exact Set.ncard_le_one_iff_subsingleton

/-- The partition-index germ is germ-injective at `l` iff `l` contains a selector meeting each
block in at most one point (in `Set.ncard` form). -/
theorem isGermInj_partitionIndex_iff_selector (l : Filter ℕ) {I : ℕ → Set ℕ}
    (hI : Filter.IsFiniteNatPartition I) :
    IsGermInj (partitionIndex hI : Filter.Germ l ℕ) ↔
      ∃ X ∈ l, ∀ n : ℕ, (X ∩ I n).ncard ≤ 1 := by
  rw [isGermInj_coe, Filter.isInjMod_iff]
  exact exists_congr fun X ↦ and_congr_right fun _ ↦
    injOn_partitionIndex_iff_ncard_le_one hI X

/-- The partition-index germ is germ-injective at `l` iff `l` contains a selector meeting each
block in a subsingleton. -/
theorem isGermInj_partitionIndex_iff_subsingleton (l : Filter ℕ) {I : ℕ → Set ℕ}
    (hI : Filter.IsFiniteNatPartition I) :
    IsGermInj (partitionIndex hI : Filter.Germ l ℕ) ↔
      ∃ X ∈ l, ∀ n : ℕ, (X ∩ I n).Subsingleton := by
  rw [isGermInj_coe, Filter.isInjMod_iff]
  exact exists_congr fun X ↦ and_congr_right fun _ ↦
    injOn_partitionIndex_iff_subsingleton hI X

/-- At any proper filter refining `Filter.cofinite`, the partition-index germ of a finite partition
of `ℕ` is never constant. -/
theorem not_isConstant_partitionIndex_of_le_cofinite {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ Filter.cofinite) {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I) :
    ¬ (partitionIndex hI : Filter.Germ l ℕ).IsConstant :=
  fun hconst ↦ not_isGermFiniteToOne_of_isConstant_of_le_cofinite hl hconst
    (isGermFiniteToOne_partitionIndex l hI)

end FiniteNatPartitionGerms

/-! ### Section 3: Booth–Kunen Theorem and Cross-Stack Selective Bridge -/

section BoothKunenBridge

/-- Booth–Kunen theorem bridging `Ultrafilter.IsSelectiveOn` with `Ultrafilter.IsPPoint` and
`Ultrafilter.IsQPoint`: an ultrafilter on `ℕ` is selective iff it is both a P-point and a
Q-point. -/
theorem isSelective_iff_pPoint_and_qPoint (U : Ultrafilter ℕ) :
    U.IsSelectiveOn ↔ U.IsPPoint ∧ U.IsQPoint :=
  U.isSelectiveOn_nat_iff.trans Ultrafilter.isSelective_iff_isPPoint_and_isQPoint

/-- Booth–Kunen theorem bridging `Ultrafilter.IsSelective` with `Ultrafilter.IsPPointOn` and
`Ultrafilter.IsQPoint`. -/
theorem isSelective_iff_isPPointOn_and_isQPoint (U : Ultrafilter ℕ) :
    U.IsSelective ↔ U.IsPPointOn ∧ U.IsQPoint :=
  Ultrafilter.isSelective_iff_isPPoint_and_isQPoint.trans
    (and_congr_left fun _ ↦ Ultrafilter.isPPointOn_nat_iff.symm)

/-- Booth–Kunen theorem bridging `Ultrafilter.IsSelectiveOn` with `Ultrafilter.IsPPointOn` and
`Ultrafilter.IsQPoint`. -/
theorem isSelectiveOn_iff_isPPointOn_and_isQPoint (U : Ultrafilter ℕ) :
    U.IsSelectiveOn ↔ U.IsPPointOn ∧ U.IsQPoint :=
  (isSelective_iff_pPoint_and_qPoint U).trans
    (and_congr_left fun _ ↦ Ultrafilter.isPPointOn_nat_iff.symm)

/-- Every selective ultrafilter on `ℕ` (in the `IsSelectiveOn` sense) is a P-point. -/
theorem isSelectiveOn_nat_imp_isPPoint {U : Ultrafilter ℕ} (hU : U.IsSelectiveOn) : U.IsPPoint :=
  ((isSelective_iff_pPoint_and_qPoint U).mp hU).1

/-- Every selective ultrafilter on `ℕ` (in the `IsSelectiveOn` sense) is a Q-point. -/
theorem isSelectiveOn_nat_imp_isQPoint {U : Ultrafilter ℕ} (hU : U.IsSelectiveOn) : U.IsQPoint :=
  ((isSelective_iff_pPoint_and_qPoint U).mp hU).2

/-- Every selective ultrafilter on `ℕ` (in the `IsSelectiveOn` sense) is rapid. -/
theorem isSelectiveOn_nat_imp_isRapid {U : Ultrafilter ℕ} (hU : U.IsSelectiveOn) : U.IsRapid :=
  (isSelectiveOn_nat_imp_isQPoint hU).isRapid

end BoothKunenBridge

/-! ### Section 4: Germ Dichotomies and Rudin–Keisler Transport -/

section GermDichotomies

variable {α β γ : Type*}

/-- Canonical P-point germ dichotomy on an arbitrary carrier `α`: at a P-point ultrafilter `U`,
every germ `g : Filter.Germ (U : Filter α) ℕ` is either constant or finite-to-one. -/
theorem pPoint_germSequence_almostMonochromaticOrFinite {U : Ultrafilter α} (hU : U.IsPPointOn)
    (g : Filter.Germ (U : Filter α) ℕ) : g.IsConstant ∨ IsGermFiniteToOne g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    by_cases hex : ∃ n : ℕ, f ⁻¹' {n} ∈ U
    · obtain ⟨n, hn⟩ := hex
      exact Or.inl ⟨n, hn⟩
    · push Not at hex
      have hcompl : ∀ n : ℕ, (f ⁻¹' {n})ᶜ ∈ (U : Filter α) := fun n ↦
        Ultrafilter.compl_mem_iff_notMem.mpr (hex n)
      obtain ⟨X, hXU, hfin⟩ :=
        Filter.hasCountablePseudointersections_iff.mp hU.hasCountablePseudointersections
          (fun n ↦ (f ⁻¹' {n})ᶜ) hcompl
      refine Or.inr ((isGermFiniteToOne_coe f).mpr (Filter.isAlmostInjMod_iff.mpr ⟨X, hXU, ?_⟩))
      intro n
      have hEq : X ∩ f ⁻¹' {n} = X \ (f ⁻¹' {n})ᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, not_not]
      exact hEq ▸ hfin n

/-- Full germ-dichotomy characterization of P-points on an arbitrary carrier `α`. -/
theorem isPPointOn_iff_forall_germ_constOrFiniteToOne (U : Ultrafilter α) :
    U.IsPPointOn ↔
      U.IsFree ∧ ∀ g : Filter.Germ (U : Filter α) ℕ, g.IsConstant ∨ IsGermFiniteToOne g := by
  classical
  refine ⟨fun hU ↦ ⟨hU.isFree, pPoint_germSequence_almostMonochromaticOrFinite hU⟩, ?_⟩
  rintro ⟨hfree, hgerm⟩
  rw [Ultrafilter.isPPointOn_iff]
  refine ⟨hfree, Filter.hasCountablePseudointersections_iff.mpr fun S hSu ↦ ?_⟩
  let A : ℕ → Set α := fun n ↦ ⋂ k ∈ Finset.range (n + 1), S k
  have hAu : ∀ n : ℕ, A n ∈ (U : Filter α) := fun n ↦
    (Filter.biInter_mem (Finset.finite_toSet _)).mpr fun k _ ↦ hSu k
  have hmem_A : ∀ {x : α} {n k : ℕ}, x ∈ A n → k ≤ n → x ∈ S k := fun {x n k} hx hkn ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp hx k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  by_cases hinter : (⋂ n : ℕ, A n) ∈ U
  · refine ⟨⋂ n : ℕ, A n, hinter, fun n ↦ Set.finite_empty.subset fun x ⟨hx, hnot⟩ ↦ ?_⟩
    exact hnot (hmem_A (Set.mem_iInter.mp hx n) le_rfl)
  · have hcompl : (⋂ n : ℕ, A n)ᶜ ∈ (U : Filter α) :=
      Ultrafilter.compl_mem_iff_notMem.mpr hinter
    let f : α → ℕ := fun x ↦ if hx : ∃ n : ℕ, x ∉ A n then Nat.find hx else 0
    rcases hgerm (f : Filter.Germ (U : Filter α) ℕ) with ⟨c, hc⟩ | hfin
    · exfalso
      have hmem : {x : α | f x = c} ∩ ((⋂ n : ℕ, A n)ᶜ ∩ A c) ∈ (U : Filter α) :=
        Filter.inter_mem hc (Filter.inter_mem hcompl (hAu c))
      obtain ⟨x, hfx, hxnotAll, hxAc⟩ := Filter.nonempty_of_mem hmem
      have hex : ∃ n : ℕ, x ∉ A n := by
        simpa only [Set.mem_compl_iff, Set.mem_iInter, not_forall] using hxnotAll
      have hfind_eq : Nat.find hex = c := by
        have hfx' : f x = c := hfx
        simpa only [f, dite_eq_left hex] using hfx'
      exact Nat.find_spec hex (hfind_eq.symm ▸ hxAc)
    · obtain ⟨X, hXU, hfib⟩ := Filter.isAlmostInjMod_iff.mp ((isGermFiniteToOne_coe f).mp hfin)
      refine ⟨X ∩ (⋂ n : ℕ, A n)ᶜ, Filter.inter_mem hXU hcompl, fun n ↦ ?_⟩
      have hsub : (X ∩ (⋂ m : ℕ, A m)ᶜ) \ S n ⊆
          ⋃ k ∈ Finset.range (n + 1), (X ∩ f ⁻¹' {k}) := by
        intro x ⟨⟨hxX, hxnotAll⟩, hxnotSn⟩
        have hxnotAn : x ∉ A n := fun hxAn ↦ hxnotSn (hmem_A hxAn le_rfl)
        have hex : ∃ m : ℕ, x ∉ A m := ⟨n, hxnotAn⟩
        have hle : f x ≤ n := by
          simpa only [f, dite_eq_left hex] using Nat.find_min' hex hxnotAn
        exact Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hxX, rfl⟩
      exact ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦ hfib k).subset hsub

/-- Full germ-dichotomy characterization of P-points on `ℕ`. -/
theorem isPPoint_iff_forall_germ_constOrFiniteToOne (U : Ultrafilter ℕ) :
    U.IsPPoint ↔
      U.IsFree ∧ ∀ g : Filter.Germ (U : Filter ℕ) ℕ, g.IsConstant ∨ IsGermFiniteToOne g :=
  Ultrafilter.isPPointOn_nat_iff.symm.trans (isPPointOn_iff_forall_germ_constOrFiniteToOne U)

/-- At a P-point ultrafilter `U`, a germ into `ℕ` is constant iff it is not finite-to-one. -/
theorem pPoint_isConstant_iff_not_isGermFiniteToOne {U : Ultrafilter α} (hU : U.IsPPointOn)
    (g : Filter.Germ (U : Filter α) ℕ) : g.IsConstant ↔ ¬ IsGermFiniteToOne g :=
  ⟨not_isGermFiniteToOne_of_isConstant_of_le_cofinite ((Ultrafilter.isFree_iff U).mp hU.isFree),
    fun hnot ↦ (pPoint_germSequence_almostMonochromaticOrFinite hU g).resolve_right hnot⟩

/-- Countable germ-equality pseudo-intersection for P-points: if `f n` and `h n` agree as germs
at a P-point `U` for all `n : ℕ`, then a single `X ∈ U` witnesses that each pair disagrees on at
most finitely many points of `X`. -/
theorem pPoint_countable_germEq_pseudointersection {U : Ultrafilter α} (hU : U.IsPPointOn)
    (f h : ℕ → α → β)
    (heq : ∀ n : ℕ, (f n : Filter.Germ (U : Filter α) β) = h n) :
    ∃ X ∈ U, ∀ n : ℕ, {x ∈ X | f n x ≠ h n x}.Finite := by
  have hmem : ∀ n : ℕ, {x : α | f n x = h n x} ∈ (U : Filter α) := fun n ↦
    Filter.Germ.coe_eq.mp (heq n)
  obtain ⟨X, hXU, hfin⟩ :=
    Filter.hasCountablePseudointersections_iff.mp hU.hasCountablePseudointersections
      (fun n ↦ {x : α | f n x = h n x}) hmem
  refine ⟨X, hXU, fun n ↦ ?_⟩
  have hEq : {x ∈ X | f n x ≠ h n x} = X \ {x : α | f n x = h n x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  exact hEq ▸ hfin n

/-- Canonical Q-point germ theorem: at a Q-point ultrafilter on `ℕ`, every finite-to-one germ is
germ-injective. -/
theorem qPoint_finiteToOne_germInjective {U : Ultrafilter ℕ} (hU : U.IsQPoint)
    (g : Filter.Germ (U : Filter ℕ) ℕ) (hg : IsGermFiniteToOne g) : IsGermInj g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [isGermFiniteToOne_coe] at hg
    exact (isGermInj_coe f).mpr ((Ultrafilter.isQPoint_iff.mp hU).2 f hg)

/-- At a Q-point ultrafilter on `ℕ`, finite-to-one and injective germs coincide. -/
theorem qPoint_isGermFiniteToOne_iff_isGermInj {U : Ultrafilter ℕ} (hU : U.IsQPoint)
    (g : Filter.Germ (U : Filter ℕ) ℕ) : IsGermFiniteToOne g ↔ IsGermInj g :=
  ⟨qPoint_finiteToOne_germInjective hU g, IsGermInj.isGermFiniteToOne⟩

/-- Full germ-level characterization of Q-points on `ℕ`. -/
theorem isQPoint_iff_forall_germ_finiteToOne_imp_inj (U : Ultrafilter ℕ) :
    U.IsQPoint ↔
      U.IsFree ∧ ∀ g : Filter.Germ (U : Filter ℕ) ℕ, IsGermFiniteToOne g → IsGermInj g := by
  rw [Ultrafilter.isQPoint_iff_isFree_and_forall]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h f hf ↦ ?_⟩
  · induction g using Filter.Germ.inductionOn with
    | h f => exact (isGermInj_coe f).mpr (h f ((isGermFiniteToOne_coe f).mp hg))
  · exact (isGermInj_coe f).mp (h f ((isGermFiniteToOne_coe f).mpr hf))

/-- Finite-partition germ characterization of Q-points on `ℕ`: a free ultrafilter `U` is a Q-point
iff the partition-index germ of every finite partition of `ℕ` is germ-injective at `U`. -/
theorem qPoint_iff_forall_finiteNatPartition_germInj (U : Ultrafilter ℕ) :
    U.IsQPoint ↔
      U.IsFree ∧
        ∀ (I : ℕ → Set ℕ) (hI : Filter.IsFiniteNatPartition I),
          IsGermInj (partitionIndex hI : Filter.Germ (U : Filter ℕ) ℕ) := by
  rw [Ultrafilter.isQPoint_iff_forall_finite_partition_selector, ← Ultrafilter.isFree_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun I hI ↦ ?_
  exact (isGermInj_partitionIndex_iff_selector (U : Filter ℕ) hI).symm

/-- Canonical Ramsey selective germ dichotomy on an arbitrary carrier `α`: at a selective
ultrafilter `U`, every germ `g : Filter.Germ (U : Filter α) ℕ` is either constant or
germ-injective. -/
theorem selectiveUltrafilter_germConstOrInjective {U : Ultrafilter α} (hU : U.IsSelectiveOn)
    (g : Filter.Germ (U : Filter α) ℕ) : g.IsConstant ∨ IsGermInj g := by
  induction g using Filter.Germ.inductionOn with
  | h f =>
    by_cases hex : ∃ n : ℕ, f ⁻¹' {n} ∈ U
    · obtain ⟨n, hn⟩ := hex
      exact Or.inl ⟨n, hn⟩
    · push Not at hex
      have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ f ⁻¹' {n}) := fun i j hij ↦
        Set.disjoint_left.mpr fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
      have hcov : (⋃ n : ℕ, f ⁻¹' {n}) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩
      obtain ⟨X, hXU, hsub⟩ :=
        (Ultrafilter.isSelectiveOn_iff.mp hU).2 (fun n ↦ f ⁻¹' {n}) hdisj hcov hex
      exact Or.inr ((isGermInj_coe f).mpr (Filter.isInjMod_iff.mpr
        ⟨X, hXU, fun x hx y hy hxy ↦ hsub (f x) ⟨hx, rfl⟩ ⟨hy, hxy.symm⟩⟩))

/-- At a selective ultrafilter `U`, a germ into `ℕ` is constant iff it is not germ-injective. -/
theorem selectiveUltrafilter_isConstant_iff_not_isGermInj {U : Ultrafilter α}
    (hU : U.IsSelectiveOn) (g : Filter.Germ (U : Filter α) ℕ) :
    g.IsConstant ↔ ¬ IsGermInj g :=
  ⟨not_isGermInj_of_isConstant_of_le_cofinite ((Ultrafilter.isFree_iff U).mp hU.isFree),
    fun hnot ↦ (selectiveUltrafilter_germConstOrInjective hU g).resolve_right hnot⟩

/-- Full germ-dichotomy characterization of selective ultrafilters on an arbitrary carrier `α`. -/
theorem isSelectiveOn_iff_forall_germ_constOrInj (U : Ultrafilter α) :
    U.IsSelectiveOn ↔
      U.IsFree ∧ ∀ g : Filter.Germ (U : Filter α) ℕ, g.IsConstant ∨ IsGermInj g := by
  refine ⟨fun hU ↦ ⟨hU.isFree, selectiveUltrafilter_germConstOrInjective hU⟩, ?_⟩
  rintro ⟨hfree, hgerm⟩
  rw [Ultrafilter.isSelectiveOn_iff]
  refine ⟨hfree, fun C hdisj hcov hnot ↦ ?_⟩
  let f : α → ℕ := fun x ↦ Classical.choose (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x))
  have hf_mem : ∀ x : α, x ∈ C (f x) := fun x ↦
    Classical.choose_spec (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x))
  rcases hgerm (f : Filter.Germ (U : Filter α) ℕ) with ⟨n, hn⟩ | hinj
  · exfalso
    have hsub : {x : α | f x = n} ⊆ C n := fun x hx ↦ hx ▸ hf_mem x
    exact hnot n (Filter.mem_of_superset hn hsub)
  · obtain ⟨X, hXU, hinjX⟩ := Filter.isInjMod_iff.mp ((isGermInj_coe f).mp hinj)
    refine ⟨X, hXU, fun n x hx y hy ↦ hinjX hx.1 hy.1 ?_⟩
    have hfx : f x = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hf_mem x) hx.2
    have hfy : f y = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hf_mem y) hy.2
    exact hfx.trans hfy.symm

/-- Full germ-dichotomy characterization of selective ultrafilters on `ℕ`. -/
theorem isSelective_iff_forall_germ_constOrInj (U : Ultrafilter ℕ) :
    U.IsSelective ↔
      U.IsFree ∧ ∀ g : Filter.Germ (U : Filter ℕ) ℕ, g.IsConstant ∨ IsGermInj g :=
  Ultrafilter.isSelectiveOn_nat_iff.symm.trans (isSelectiveOn_iff_forall_germ_constOrInj U)

/-- Selective germ dichotomy specialized to `Ultrafilter.IsSelective` on `ℕ`. -/
theorem selectiveUltrafilter_nat_germConstOrInjective {U : Ultrafilter ℕ} (hU : U.IsSelective)
    (g : Filter.Germ (U : Filter ℕ) ℕ) : g.IsConstant ∨ IsGermInj g :=
  selectiveUltrafilter_germConstOrInjective (Ultrafilter.isSelectiveOn_nat_iff.mpr hU) g

/-- Set-level form of the selective dichotomy: for every `f : α → ℕ` and selective `U`, there is
`X ∈ U` on which `f` is either constant or injective. -/
theorem selectiveUltrafilter_exists_const_or_injOn {U : Ultrafilter α} (hU : U.IsSelectiveOn)
    (f : α → ℕ) : ∃ X ∈ U, (∃ c : ℕ, ∀ x ∈ X, f x = c) ∨ Set.InjOn f X := by
  rcases selectiveUltrafilter_germConstOrInjective hU (f : Filter.Germ (U : Filter α) ℕ) with
    ⟨c, hc⟩ | hinj
  · exact ⟨{x : α | f x = c}, hc, Or.inl ⟨c, fun _ hx ↦ hx⟩⟩
  · obtain ⟨X, hXU, hinjX⟩ := Filter.isInjMod_iff.mp ((isGermInj_coe f).mp hinj)
    exact ⟨X, hXU, Or.inr hinjX⟩

/-- Pushforward equality `Ultrafilter.map π V = U` implies `Filter.Tendsto π V U`. -/
theorem tendsto_of_ultrafilter_map_eq {U : Ultrafilter α} {V : Ultrafilter β} {π : β → α}
    (hmap : Ultrafilter.map π V = U) : Filter.Tendsto π (V : Filter β) (U : Filter α) := by
  rw [Filter.Tendsto, ← Ultrafilter.coe_map, hmap]

/-- Conversely, `Filter.Tendsto π V U` for ultrafilters `V` and `U` forces
`Ultrafilter.map π V = U`. -/
theorem ultrafilter_map_eq_of_tendsto {U : Ultrafilter α} {V : Ultrafilter β} {π : β → α}
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α)) : Ultrafilter.map π V = U :=
  Ultrafilter.eq_of_le (by rw [Ultrafilter.coe_map]; exact hTendsto)

/-- Rudin–Keisler minimality of selective ultrafilters via germs: every `ℕ`-valued pushforward of
a selective ultrafilter `U` on `α` is either principal or Rudin–Keisler equivalent to `U`. -/
theorem selectiveUltrafilter_map_eq_pure_or_rudinKeislerEquiv {U : Ultrafilter α}
    (hU : U.IsSelectiveOn) (f : α → ℕ) :
    (∃ c : ℕ, Ultrafilter.map f U = pure c) ∨ (Ultrafilter.map f U).RudinKeislerEquiv U := by
  rcases selectiveUltrafilter_germConstOrInjective hU (f : Filter.Germ (U : Filter α) ℕ) with
    ⟨c, hc⟩ | hinj
  · refine Or.inl ⟨c, Ultrafilter.ext fun s ↦ ?_⟩
    rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    refine ⟨fun hs ↦ ?_, fun hc_mem ↦ Filter.mem_of_superset hc fun x hx ↦ ?_⟩
    · obtain ⟨x, hxf, hxs⟩ := Filter.nonempty_of_mem (Filter.inter_mem hc hs)
      have hfc : f x = c := hxf
      exact hfc ▸ hxs
    · exact show f x ∈ s from hx.symm ▸ hc_mem
  · exact Or.inr
      ((Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod f U).mpr ((isGermInj_coe f).mp hinj))

/-- Universe-polymorphic Rudin–Keisler minimality: any free ultrafilter on `ℕ` Rudin–Keisler below
a selective ultrafilter `U` on `α` is Rudin–Keisler equivalent to `U`. -/
theorem selectiveUltrafilter_rudinKeislerMinimal_of_isFree {U : Ultrafilter α}
    (hU : U.IsSelectiveOn) {V : Ultrafilter ℕ} (hV : V.IsFree) (hVU : V.RudinKeislerLe U) :
    V.RudinKeislerEquiv U := by
  obtain ⟨f, rfl⟩ := Ultrafilter.rudinKeislerLe_iff.mp hVU
  rcases selectiveUltrafilter_map_eq_pure_or_rudinKeislerEquiv hU f with ⟨c, hc⟩ | hequiv
  · exact absurd (hc ▸ hV) (Ultrafilter.not_isFree_pure c)
  · exact hequiv

/-- Transport of `IsGermInj` along a Rudin–Keisler equivalence map `π` between ultrafilters. -/
theorem rudinKeislerEquiv_isGermInj_iff {U : Ultrafilter α} {V : Ultrafilter β} {π : β → α}
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) (g : Filter.Germ (U : Filter α) γ) :
    IsGermInj (g.compTendsto π hTendsto) ↔ IsGermInj g := by
  refine ⟨fun hcomp ↦ ?_, fun hg ↦ hg.compTendsto hTendsto hπ⟩
  have hmap : Ultrafilter.map π V = U := ultrafilter_map_eq_of_tendsto hTendsto
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.coe_compTendsto, isGermInj_coe, Filter.isInjMod_iff] at hcomp
    rw [isGermInj_coe, Filter.isInjMod_iff]
    obtain ⟨Y, hYV, hinjY⟩ := hcomp
    have hmemU : π '' Y ∈ (U : Filter α) := by
      rw [← hmap, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.mem_of_superset hYV (Set.subset_preimage_image π Y)
    refine ⟨π '' Y, hmemU, ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hEq
    exact congrArg π (hinjY hy₁ hy₂ hEq)

/-- Transport of `IsGermFiniteToOne` along a Rudin–Keisler equivalence map `π` between
ultrafilters. -/
theorem rudinKeislerEquiv_isGermFiniteToOne_iff {U : Ultrafilter α} {V : Ultrafilter β}
    {π : β → α} (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (hπ : (V : Filter β).IsInjMod π) (g : Filter.Germ (U : Filter α) γ) :
    IsGermFiniteToOne (g.compTendsto π hTendsto) ↔ IsGermFiniteToOne g := by
  refine ⟨fun hcomp ↦ ?_, fun hg ↦ hg.compTendsto hTendsto hπ.isAlmostInjMod⟩
  have hmap : Ultrafilter.map π V = U := ultrafilter_map_eq_of_tendsto hTendsto
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.coe_compTendsto, isGermFiniteToOne_coe, Filter.isAlmostInjMod_iff] at hcomp
    rw [isGermFiniteToOne_coe, Filter.isAlmostInjMod_iff]
    obtain ⟨Y, hYV, hfinY⟩ := hcomp
    have hmemU : π '' Y ∈ (U : Filter α) := by
      rw [← hmap, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.mem_of_superset hYV (Set.subset_preimage_image π Y)
    refine ⟨π '' Y, hmemU, fun z ↦ ((hfinY z).image π).subset ?_⟩
    rintro _ ⟨⟨y, hyY, rfl⟩, hfz⟩
    exact ⟨y, ⟨hyY, hfz⟩, rfl⟩

/-- Transport of `Filter.Germ.IsConstant` along any ultrafilter pushforward map `π`. -/
theorem rudinKeislerEquiv_isConstant_iff {U : Ultrafilter α} {V : Ultrafilter β} {π : β → α}
    (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (g : Filter.Germ (U : Filter α) γ) :
    (g.compTendsto π hTendsto).IsConstant ↔ g.IsConstant := by
  refine ⟨fun hcomp ↦ ?_, fun hg ↦ Filter.Germ.isConstant_compTendsto hg hTendsto⟩
  have hmap : Ultrafilter.map π V = U := ultrafilter_map_eq_of_tendsto hTendsto
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.coe_compTendsto, isConstant_germ_coe_iff] at hcomp
    rw [isConstant_germ_coe_iff]
    obtain ⟨c, hc⟩ := hcomp
    refine ⟨c, ?_⟩
    change {x : α | f x = c} ∈ (U : Filter α)
    rw [← hmap, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact hc

/-- Transport of `IsGermBounded` along any ultrafilter pushforward map `π`. -/
theorem rudinKeislerEquiv_isGermBounded_iff [LE γ] {U : Ultrafilter α} {V : Ultrafilter β}
    {π : β → α} (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α))
    (g : Filter.Germ (U : Filter α) γ) :
    IsGermBounded (g.compTendsto π hTendsto) ↔ IsGermBounded g := by
  refine ⟨fun hcomp ↦ ?_, fun hg ↦ hg.compTendsto hTendsto⟩
  have hmap : Ultrafilter.map π V = U := ultrafilter_map_eq_of_tendsto hTendsto
  induction g using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.coe_compTendsto, isGermBounded_coe] at hcomp
    rw [isGermBounded_coe]
    have hmapF : Filter.map π (V : Filter β) = (U : Filter α) := by
      rw [← Ultrafilter.coe_map, hmap]
    rw [← hmapF]
    exact Filter.isBoundedMod_map_iff.mpr hcomp

end GermDichotomies

section GermTransport

universe u

variable {α β : Type*}

/-- Existential germ-transport packaging of `Ultrafilter.RudinKeislerEquiv`: equivalent
ultrafilters admit a single pullback map preserving `IsGermInj`, `IsGermFiniteToOne`, and
`Filter.Germ.IsConstant` as exact equivalences across all target types `γ : Type u` and all
germs. -/
theorem rudinKeislerEquiv_exists_germTransport {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerEquiv V) :
    ∃ (π : β → α) (hTendsto : Filter.Tendsto π (V : Filter β) (U : Filter α)),
      ∀ {γ : Type u} (g : Filter.Germ (U : Filter α) γ),
        (IsGermInj (g.compTendsto π hTendsto) ↔ IsGermInj g) ∧
        (IsGermFiniteToOne (g.compTendsto π hTendsto) ↔ IsGermFiniteToOne g) ∧
        ((g.compTendsto π hTendsto).IsConstant ↔ g.IsConstant) := by
  obtain ⟨π, hπ, hmap⟩ := Ultrafilter.rudinKeislerEquiv_iff_exists_isInjMod.mp h
  exact ⟨π, tendsto_of_ultrafilter_map_eq hmap, fun g ↦
    ⟨rudinKeislerEquiv_isGermInj_iff (tendsto_of_ultrafilter_map_eq hmap) hπ g,
      rudinKeislerEquiv_isGermFiniteToOne_iff (tendsto_of_ultrafilter_map_eq hmap) hπ g,
      rudinKeislerEquiv_isConstant_iff (tendsto_of_ultrafilter_map_eq hmap) g⟩⟩

end GermTransport

/-! ### Section 5: Non-Vacuity, Finite-Partition, and Separation Witnesses -/

section Witnesses

/-- Positive witness for `IsGermInj`: doubling `n ↦ 2 * n` is germ-injective modulo
`Filter.cofinite`. -/
theorem isGermInj_cofinite_two_mul :
    IsGermInj (↑(fun n : ℕ ↦ 2 * n) : Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) :=
  (isGermInj_coe _).mpr Filter.isInjMod_cofinite_two_mul

/-- Negative witness for `IsGermInj`: halving `n ↦ n / 2` is not germ-injective modulo
`Filter.cofinite`. -/
theorem not_isGermInj_cofinite_div_two :
    ¬ IsGermInj (↑(fun n : ℕ ↦ n / 2) : Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) :=
  (isGermInj_coe _).not.mpr Filter.not_isInjMod_cofinite_div_two

/-- Positive witness for `IsGermFiniteToOne`: halving `n ↦ n / 2` is finite-to-one modulo
`Filter.cofinite`. -/
theorem isGermFiniteToOne_cofinite_div_two :
    IsGermFiniteToOne (↑(fun n : ℕ ↦ n / 2) : Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) :=
  (isGermFiniteToOne_coe _).mpr Filter.isAlmostInjMod_cofinite_div_two

/-- Negative witness for `IsGermFiniteToOne`: parity `n ↦ n % 2` is not finite-to-one modulo
`Filter.cofinite`. -/
theorem not_isGermFiniteToOne_cofinite_mod_two :
    ¬ IsGermFiniteToOne (↑(fun n : ℕ ↦ n % 2) : Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) :=
  (isGermFiniteToOne_coe _).not.mpr Filter.not_isAlmostInjMod_cofinite_mod_two

/-- Positive witness for `IsGermBounded`: parity `n ↦ n % 2` is germ-bounded modulo
`Filter.cofinite`. -/
theorem isGermBounded_cofinite_mod_two :
    IsGermBounded (↑(fun n : ℕ ↦ n % 2) : Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) :=
  (isGermBounded_coe _).mpr Filter.isBoundedMod_cofinite_mod_two

/-- Negative witness for `IsGermBounded`: the identity on `ℕ` is not germ-bounded modulo
`Filter.cofinite`. -/
theorem not_isGermBounded_cofinite_id :
    ¬ IsGermBounded (↑(id : ℕ → ℕ) : Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) :=
  (isGermBounded_coe _).not.mpr Filter.not_isBoundedMod_cofinite_id

/-- Concrete witness for `Filter.IsFiniteNatPartition`: the consecutive-pair partition
`n ↦ {2 * n, 2 * n + 1}` of `ℕ`. -/
theorem isFiniteNatPartition_pairs :
    Filter.IsFiniteNatPartition (fun n : ℕ ↦ ({2 * n, 2 * n + 1} : Set ℕ)) := by
  rw [Filter.isFiniteNatPartition_iff]
  refine ⟨fun n ↦ (Set.finite_singleton (2 * n + 1)).insert (2 * n), ?_, ?_⟩
  · intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm hxn
    omega
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x / 2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- The partition index of the consecutive-pair partition `n ↦ {2 * n, 2 * n + 1}` is `x / 2`. -/
theorem partitionIndex_pairs_eq_div_two (x : ℕ) :
    partitionIndex isFiniteNatPartition_pairs x = x / 2 := by
  rw [partitionIndex_eq_iff isFiniteNatPartition_pairs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- The consecutive-pair partition index is finite-to-one as a germ at every filter on `ℕ`. -/
theorem isGermFiniteToOne_partitionIndex_pairs (l : Filter ℕ) :
    IsGermFiniteToOne (partitionIndex isFiniteNatPartition_pairs : Filter.Germ l ℕ) :=
  isGermFiniteToOne_partitionIndex l isFiniteNatPartition_pairs

/-- The consecutive-pair partition index is not germ-injective at `Filter.cofinite`. -/
theorem not_isGermInj_partitionIndex_pairs_cofinite :
    ¬ IsGermInj
      (↑(partitionIndex isFiniteNatPartition_pairs) :
        Filter.Germ (Filter.cofinite : Filter ℕ) ℕ) := by
  have hfun : partitionIndex isFiniteNatPartition_pairs = fun x : ℕ ↦ x / 2 :=
    funext partitionIndex_pairs_eq_div_two
  rw [hfun]
  exact not_isGermInj_cofinite_div_two

/-- Separation witness for the P-point germ dichotomy: there exists a free ultrafilter on `ℕ`
admitting a germ that is neither constant nor finite-to-one. -/
theorem exists_free_ultrafilter_failing_pPoint_germDichotomy :
    ∃ U : Ultrafilter ℕ, U.IsFree ∧
      ∃ g : Filter.Germ (U : Filter ℕ) ℕ, ¬ g.IsConstant ∧ ¬ IsGermFiniteToOne g := by
  obtain ⟨U, hfree, hnp⟩ := Ultrafilter.exists_isFree_and_not_isPPoint
  have hnot : ¬ ∀ g : Filter.Germ (U : Filter ℕ) ℕ, g.IsConstant ∨ IsGermFiniteToOne g :=
    fun hall ↦ hnp ((isPPoint_iff_forall_germ_constOrFiniteToOne U).mpr ⟨hfree, hall⟩)
  push Not at hnot
  exact ⟨U, hfree, hnot⟩

/-- Separation witness for the Q-point germ theorem: there exists a free ultrafilter on `ℕ`
admitting a finite-to-one germ that is not germ-injective. -/
theorem exists_free_ultrafilter_failing_qPoint_germInjective :
    ∃ U : Ultrafilter ℕ, U.IsFree ∧
      ∃ g : Filter.Germ (U : Filter ℕ) ℕ, IsGermFiniteToOne g ∧ ¬ IsGermInj g := by
  obtain ⟨U, hfree, hnq⟩ := Ultrafilter.exists_isFree_and_not_isQPoint
  have hnot : ¬ ∀ g : Filter.Germ (U : Filter ℕ) ℕ, IsGermFiniteToOne g → IsGermInj g :=
    fun hall ↦ hnq ((isQPoint_iff_forall_germ_finiteToOne_imp_inj U).mpr ⟨hfree, hall⟩)
  push Not at hnot
  exact ⟨U, hfree, hnot⟩

/-- Continuum Hypothesis existence witness: assuming `𝔠 = ℵ₁`, there exists a selective
ultrafilter on `ℕ` satisfying the full constant-or-injective germ dichotomy. -/
theorem exists_selective_germDichotomy_of_continuum_eq_aleph_one
    (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsSelectiveOn ∧
      ∀ g : Filter.Germ (U : Filter ℕ) ℕ, g.IsConstant ∨ IsGermInj g := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_isSelectiveOn_of_continuum_eq_aleph_one hCH
  exact ⟨U, hU, selectiveUltrafilter_germConstOrInjective hU⟩

end Witnesses

end PaperLib.SetTheory.Ultrafilter
