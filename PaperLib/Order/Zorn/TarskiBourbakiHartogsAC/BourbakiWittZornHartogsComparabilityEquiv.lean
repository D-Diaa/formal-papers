/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.TeichmullerTukey
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Subsingleton
import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.InitialSeg
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.TFAE

/-!
# Bourbaki–Witt Towers, Hartogs's Theorem, and Choice Equivalences

This module develops three interconnected classical foundations of order theory and set theory
under standard Lean axioms, constructing choice-free inner engines wherever possible (parametrized
explicitly by excluded middle `∀ p : Prop, p ∨ ¬ p` without `Classical.choice`):

1. **Bourbaki–Witt Well-Ordered Tower Theorem**: Reusing `ChainCompletePartialOrder.IsAdmissible`,
   `ChainCompletePartialOrder.bot`, and `ChainCompletePartialOrder.IsExtremePt` from
   `Mathlib.Order.BourbakiWitt`, we prove choice-free admissibility (`bot_isAdmissible`),
   extreme-point characterization (`mem_bot_iff_isExtremePt_of_em`), well-ordering
   (`bot_isWellOrder_of_em`), and fixed-point existence (`bourbakiWitt_towerFixpoint_of_em`) above
   `a`, as well as the least fixed-point theorem for monotone inflationary endomaps
   (`bourbakiWitt_leastFixedPt_of_monotone_of_em`).
2. **Hartogs's Number and Friedrich Hartogs's Theorem**: The quotient `HartogsType α` of
   well-ordered subsets `WellOrderSubset α` modulo order isomorphism is a well-ordered type in
   the same universe `u` that does not embed into `α`, yielding `hartogsOrdinal α` as the least
   ordinal not injecting into `α` and proving that cardinal comparability implies Zermelo's
   well-ordering principle and the Axiom of Choice. While Hartogs's construction is choice-free in
   ZF, the Lean proofs of `instIsWellOrderHartogsType` and `principalSegOfWellOrderSubset` route
   through `HartogsType.toOrdinal` and Mathlib's `Ordinal` API.
3. **Seven-Principle Equivalence Circle**: Exact pairwise equivalences among Zorn's principle,
   Hausdorff's maximal chain principle, the Teichmüller–Tukey finite-character principle,
   Kuratowski's well-ordered chain principle, Zermelo's well-ordering principle, the Axiom of
   Choice, and cardinal comparability, including Kneser's proofs from Bourbaki–Witt.

## Main definitions

- `PaperLib.Order.Zorn.BourbakiWittHartogs.WellOrderSubset`: bundled `@[ext]` structure of a
  subset of `α` equipped with a strict well-order in universe `u`.
- `PaperLib.Order.Zorn.BourbakiWittHartogs.HartogsType`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.hartogsOrdinal`: Hartogs's equivalence-class type in
  universe `u` and its order type `ℵ(α) : Ordinal.{u}`.
- `PaperLib.Order.Zorn.BourbakiWittHartogs.ZornPrinciple`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.HausdorffMaximalPrinciple`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.TeichmullerTukeyPrinciple`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.KuratowskiWellOrderedChainPrinciple`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.ZermeloWellOrderingPrinciple`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.AxiomOfChoicePrinciple`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.CardinalComparabilityPrinciple`: universe-polymorphic
  statements of the seven classical choice-equivalent principles.

## Main results

- `PaperLib.Order.Zorn.BourbakiWittHartogs.bot_isAdmissible`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.bot_isWellOrder_of_em`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.bourbakiWitt_towerFixpoint_of_em`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.bourbakiWitt_leastFixedPt_of_monotone_of_em`:
  choice-free Bourbaki–Witt well-ordered tower and monotone least-fixed-point theorems.
- `PaperLib.Order.Zorn.BourbakiWittHartogs.principalSegOfWellOrderSubset`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.ordinal_type_lt_hartogsOrdinal`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.not_nonempty_embedding_hartogsType`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.lt_hartogsOrdinal_iff_nonempty_embedding`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.wellOrdering_of_cardinalComparability`:
  Hartogs's theorem and cardinal comparability implies well-ordering.
- `PaperLib.Order.Zorn.BourbakiWittHartogs.hartogsNumber_injectsNot_comparabilityEquivAC`,
  `PaperLib.Order.Zorn.BourbakiWittHartogs.zornHausdorffTukeyKuratowski_circleEquivalence`:
  three-way Hartogs equivalence and seven-way `TFAE` equivalence circle.

## References

- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer, Appendix 2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
- [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 6–7,
  ISBN 978-0-12-238440-0.
- F. Hartogs, *Über das Problem der Wohlordnung* (1915), Math. Ann. 76, 438–443.
- H. Kneser, *Eine direkte Ableitung des Zornschen Lemmas aus dem Auswahlaxiom* (1950),
  Math. Z. 53, 110–113.
-/

public section

universe u

namespace PaperLib.Order.Zorn.BourbakiWittHartogs

open ChainCompletePartialOrder Function Set
open scoped InitialSeg

/-! ### Part 1: Bourbaki–Witt Well-Ordered Tower Theorem -/

private theorem ici_isAdmissible {α : Type u} [ChainCompletePartialOrder α]
    (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) : IsAdmissible a f (Set.Ici a) where
  base_isLeast := ⟨le_rfl, fun _ h ↦ h⟩
  image_self_subset_self := by
    rintro _ ⟨y, hy, rfl⟩
    exact le_trans hy (le_map y)
  cSup_mem c hc :=
    let ⟨y, hy⟩ := c.Nonempty'
    le_trans (hc hy) (le_cSup c y hy)

private theorem bot_subset_of_isAdmissible {α : Type u} [ChainCompletePartialOrder α]
    {a : α} {f : α → α} {s : Set α} (hs : IsAdmissible a f s) : bot a f ⊆ s :=
  fun _ hx ↦ mem_sInter.mp hx s hs

/-- Choice-free proof that Mathlib's minimal tower `ChainCompletePartialOrder.bot a f` is
admissible for any base point `a` and inflationary map `f`. -/
theorem bot_isAdmissible {α : Type u} [ChainCompletePartialOrder α]
    (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) :
    IsAdmissible a f (bot a f) where
  base_isLeast :=
    ⟨fun _ hs ↦ hs.base_isLeast.1,
     fun _ hy ↦ mem_sInter.mp hy (Set.Ici a) (ici_isAdmissible a le_map)⟩
  image_self_subset_self := by
    rintro _ ⟨y, hy, rfl⟩ s hs
    exact hs.image_self_subset_self ⟨y, mem_sInter.mp hy s hs, rfl⟩
  cSup_mem c hc s hs := hs.cSup_mem c (Set.Subset.trans hc (bot_subset_of_isAdmissible hs))

private theorem mem_bot_self {α : Type u} [ChainCompletePartialOrder α]
    (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) : a ∈ bot a f :=
  (bot_isAdmissible a le_map).base_isLeast.1

private theorem le_of_mem_bot {α : Type u} [ChainCompletePartialOrder α]
    {a x : α} {f : α → α} (le_map : ∀ x, x ≤ f x) (hx : x ∈ bot a f) : a ≤ x :=
  (bot_isAdmissible a le_map).base_isLeast.2 hx

private theorem map_mem_bot_cf {α : Type u} [ChainCompletePartialOrder α]
    {a x : α} {f : α → α} (le_map : ∀ x, x ≤ f x) (hx : x ∈ bot a f) : f x ∈ bot a f :=
  (bot_isAdmissible a le_map).image_self_subset_self ⟨x, hx, rfl⟩

private theorem cSup_mem_bot {α : Type u} [ChainCompletePartialOrder α]
    {a : α} {f : α → α} (le_map : ∀ x, x ≤ f x) {c : NonemptyChain α}
    (hc : ↑c ⊆ bot a f) : cSup c ∈ bot a f :=
  (bot_isAdmissible a le_map).cSup_mem c hc

private theorem mem_bot_le_or_map_le_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) {a y : α} {f : α → α} (le_map : ∀ x, x ≤ f x)
    (hy : IsExtremePt a f y) : ∀ z ∈ bot a f, z ≤ y ∨ f y ≤ z := by
  let S : Set α := {z ∈ bot a f | z ≤ y ∨ f y ≤ z}
  have hS : IsAdmissible a f S := by
    refine ⟨⟨⟨mem_bot_self a le_map, Or.inl (le_of_mem_bot le_map hy.mem_bot)⟩,
      fun _ hz ↦ le_of_mem_bot le_map hz.1⟩, ?_, fun c hc ↦ ?_⟩
    · -- Step 1: Closure of `S` under `f`.
      rintro _ ⟨z, ⟨hzB, hzy | hyz⟩, rfl⟩
      · exact ⟨map_mem_bot_cf le_map hzB, (hEM (z = y)).elim
          (fun h ↦ Or.inr (h ▸ le_rfl))
          fun hne ↦ Or.inl (hy.map_le_of_mem_of_lt hzB (lt_of_le_of_ne hzy hne))⟩
      · exact ⟨map_mem_bot_cf le_map hzB, Or.inr (le_trans hyz (le_map z))⟩
    · -- Step 2: Closure of `S` under nonempty chain suprema.
      refine ⟨cSup_mem_bot le_map (Set.Subset.trans hc (sep_subset _ _)), ?_⟩
      rcases hEM (∃ z ∈ c, ¬ z ≤ y) with ⟨z, hz, hzy⟩ | hno
      · exact Or.inr (le_trans ((hc hz).2.elim (fun h ↦ False.elim (hzy h)) id)
          (le_cSup c z hz))
      · exact Or.inl (cSup_le c y fun z hz ↦
          (hEM (z ≤ y)).elim id fun h ↦ False.elim (hno ⟨z, hz, h⟩))
  exact fun _ hz ↦ (bot_subset_of_isAdmissible hS hz).2

private theorem setOf_isExtremePt_isAdmissible_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) :
    IsAdmissible a f {y | IsExtremePt a f y} := by
  refine ⟨⟨⟨mem_bot_self a le_map, fun {z} hz hza ↦
    False.elim (lt_irrefl a (lt_of_le_of_lt (le_of_mem_bot le_map hz) hza))⟩,
    fun _ h ↦ le_of_mem_bot le_map h.mem_bot⟩, ?_, fun c hc ↦ ?_⟩
  · -- Step 1: Closure of extreme points under `f`.
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨map_mem_bot_cf le_map hy.mem_bot, fun {z} hz hzy ↦ ?_⟩
    rcases mem_bot_le_or_map_le_of_em hEM le_map hy z hz with hle | hge
    · exact (hEM (z = y)).elim (fun h ↦ h ▸ le_rfl)
        fun hne ↦ le_trans (hy.map_le_of_mem_of_lt hz (lt_of_le_of_ne hle hne)) (le_map y)
    · exact False.elim (not_le_of_gt hzy hge)
  · -- Step 2: Closure of extreme points under nonempty chain suprema.
    have hsub : ↑c ⊆ bot a f := fun _ h ↦ (hc h).mem_bot
    refine ⟨cSup_mem_bot le_map hsub, fun {z} hz hzs ↦ ?_⟩
    rcases hEM (∃ w ∈ c, ¬ f w ≤ z) with ⟨w, hw, hnw⟩ | hno
    · have hwc := hc hw
      have hzw : z ≤ w := (mem_bot_le_or_map_le_of_em hEM le_map hwc z hz).elim id
        fun h ↦ False.elim (hnw h)
      rcases hEM (z = w) with rfl | hne
      · have hs_mem := cSup_mem_bot le_map hsub
        exact (mem_bot_le_or_map_le_of_em hEM le_map hwc _ hs_mem).elim
          (fun h ↦ False.elim (not_le_of_gt hzs h)) id
      · exact le_trans (hwc.map_le_of_mem_of_lt hz (lt_of_le_of_ne hzw hne)) (le_cSup c w hw)
    · have hle : cSup c ≤ z := cSup_le c z fun w hw ↦
        (hEM (f w ≤ z)).elim (le_trans (le_map w)) fun hn ↦ False.elim (hno ⟨w, hw, hn⟩)
      exact False.elim (not_le_of_gt hzs hle)

/-- Choice-free characterization of `ChainCompletePartialOrder.bot a f` as the set of extreme
points `ChainCompletePartialOrder.IsExtremePt a f`, parametrized by excluded middle `hEM`. -/
theorem mem_bot_iff_isExtremePt_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) {a y : α} {f : α → α} (le_map : ∀ x, x ≤ f x) :
    y ∈ bot a f ↔ IsExtremePt a f y :=
  ⟨fun hy ↦ bot_subset_of_isAdmissible (setOf_isExtremePt_isAdmissible_of_em hEM a le_map) hy,
   fun hy ↦ hy.mem_bot⟩

/-- Choice-free proof that `ChainCompletePartialOrder.bot a f` is a chain, parametrized by
excluded middle `hEM`. -/
theorem bot_isChain_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) :
    IsChain (· ≤ ·) (bot a f) := by
  intro y hy z hz _
  have hyE := (mem_bot_iff_isExtremePt_of_em hEM le_map).mp hy
  exact (mem_bot_le_or_map_le_of_em hEM le_map hyE z hz).elim Or.inr
    fun hyz ↦ Or.inl (le_trans (le_map y) hyz)

private theorem bot_wellFounded_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) :
    WellFounded (Subrel (· < ·) (· ∈ bot a f)) := by
  let R := Subrel (· < ·) (· ∈ bot a f)
  have hW : IsAdmissible a f {y : α | ∃ hy : y ∈ bot a f, Acc R ⟨y, hy⟩} := by
    refine ⟨⟨⟨mem_bot_self a le_map, Acc.intro _ fun ⟨z, hz⟩ hza ↦
      False.elim (not_le_of_gt hza (le_of_mem_bot le_map hz))⟩,
      fun _ ⟨hy, _⟩ ↦ le_of_mem_bot le_map hy⟩, ?_, fun c hc ↦ ?_⟩
    · -- Step 1: Closure of accessible elements under `f`.
      rintro _ ⟨y, ⟨hy, hacc⟩, rfl⟩
      refine ⟨map_mem_bot_cf le_map hy, Acc.intro _ fun ⟨z, hz⟩ hzy ↦ ?_⟩
      have hyE := (mem_bot_iff_isExtremePt_of_em hEM le_map).mp hy
      have hle : z ≤ y := (mem_bot_le_or_map_le_of_em hEM le_map hyE z hz).elim id
        fun h ↦ False.elim (not_le_of_gt hzy h)
      exact (hEM (z = y)).elim (fun h ↦ h ▸ hacc) fun hne ↦ hacc.inv (lt_of_le_of_ne hle hne)
    · -- Step 2: Closure of accessible elements under nonempty chain suprema.
      have hsub : ↑c ⊆ bot a f := fun _ h ↦ (hc h).1
      refine ⟨cSup_mem_bot le_map hsub, Acc.intro _ fun ⟨z, hz⟩ hzs ↦ ?_⟩
      rcases hEM (∃ u ∈ c, ¬ u ≤ z) with ⟨u, hu, hnu⟩ | hno
      · obtain ⟨hu_mem, hacc_u⟩ := hc hu
        have hle := (hEM (u = z)).elim (fun h ↦ Or.inl (h ▸ le_rfl))
          (bot_isChain_of_em hEM a le_map hu_mem hz)
        exact (hEM (z = u)).elim (fun h ↦ h ▸ hacc_u)
          fun hne ↦ hacc_u.inv (lt_of_le_of_ne (hle.elim (fun h ↦ False.elim (hnu h)) id) hne)
      · exact False.elim (not_le_of_gt hzs (cSup_le c z fun u hu ↦
          (hEM (u ≤ z)).elim id fun hn ↦ False.elim (hno ⟨u, hu, hn⟩)))
  exact ⟨fun ⟨_, hy⟩ ↦ (bot_subset_of_isAdmissible hW hy).2⟩

private theorem isWellOrder_of_isChain_wf_of_em {α : Type u} [PartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) {s : Set α} (hch : IsChain (· ≤ ·) s)
    (hwf : WellFounded (Subrel (· < ·) (· ∈ s))) : IsWellOrder s (Subrel (· < ·) (· ∈ s)) where
  trichotomous := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy hyx ↦ (hEM (x = y)).elim (fun h ↦ Subtype.ext h)
    fun hne ↦ (hch hx hy hne).elim (fun h ↦ False.elim (hxy (lt_of_le_of_ne h hne)))
      fun h ↦ False.elim (hyx (lt_of_le_of_ne h (fun he ↦ hne he.symm)))
  wf := hwf

/-- Choice-free proof that `ChainCompletePartialOrder.bot a f` is strictly well-ordered by `<`,
parametrized by excluded middle `hEM`. -/
theorem bot_isWellOrder_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) :
    IsWellOrder (bot a f) (Subrel (· < ·) (· ∈ bot a f)) :=
  isWellOrder_of_isChain_wf_of_em hEM (bot_isChain_of_em hEM a le_map)
    (bot_wellFounded_of_em hEM a le_map)

/-- `ChainCompletePartialOrder.bot a f` is strictly well-ordered by `<` for any inflationary map
`f`. -/
theorem bot_isWellOrder {α : Type u} [ChainCompletePartialOrder α] (a : α) {f : α → α}
    (le_map : ∀ x, x ≤ f x) : IsWellOrder (bot a f) (Subrel (· < ·) (· ∈ bot a f)) :=
  bot_isWellOrder_of_em Classical.em a le_map

/-- **Choice-free Bourbaki–Witt Well-Ordered Tower Theorem** parametrized by excluded middle
`hEM : ∀ p : Prop, p ∨ ¬ p`. -/
theorem bourbakiWitt_towerFixpoint_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x) :
    ∃ T : NonemptyChain α, (T : Set α) = bot a f ∧ a ∈ T ∧
      IsWellOrder T (Subrel (· < ·) (· ∈ (T : Set α))) ∧
      a ≤ cSup T ∧ Function.IsFixedPt f (cSup T) ∧ ∀ x ∈ T, x ≤ cSup T := by
  let T : NonemptyChain α :=
    ⟨bot a f, ⟨a, mem_bot_self a le_map⟩, bot_isChain_of_em hEM a le_map⟩
  have hsup : cSup T ∈ bot a f := cSup_mem_bot le_map (c := T) Set.Subset.rfl
  exact ⟨T, rfl, mem_bot_self a le_map, bot_isWellOrder_of_em hEM a le_map,
    le_cSup T a (mem_bot_self a le_map),
    le_antisymm (le_cSup T _ (map_mem_bot_cf le_map hsup)) (le_map (cSup T)),
    fun x hx ↦ le_cSup T x hx⟩

/-- **Bourbaki–Witt Well-Ordered Tower Theorem**: For any inflationary map `f` on a
chain-complete partial order `α` and base point `a : α`, `ChainCompletePartialOrder.bot a f` is a
well-ordered nonempty chain `T` containing `a` whose supremum `cSup T` is a fixed point of `f`. -/
theorem bourbakiWitt_towerFixpoint {α : Type u} [ChainCompletePartialOrder α] (a : α) {f : α → α}
    (le_map : ∀ x, x ≤ f x) :
    ∃ T : NonemptyChain α, (T : Set α) = bot a f ∧ a ∈ T ∧
      IsWellOrder T (Subrel (· < ·) (· ∈ (T : Set α))) ∧
      a ≤ cSup T ∧ Function.IsFixedPt f (cSup T) ∧ ∀ x ∈ T, x ≤ cSup T :=
  bourbakiWitt_towerFixpoint_of_em Classical.em a le_map

/-- Choice-free least-fixed-point corollary of the Bourbaki–Witt tower theorem for monotone
inflationary endomaps. -/
theorem bourbakiWitt_leastFixedPt_of_monotone_of_em {α : Type u} [ChainCompletePartialOrder α]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (a : α) {f : α → α} (le_map : ∀ x, x ≤ f x)
    (hmono : Monotone f) :
    ∃ T : NonemptyChain α, (T : Set α) = bot a f ∧
      IsWellOrder T (Subrel (· < ·) (· ∈ (T : Set α))) ∧
      IsLeast {y : α | a ≤ y ∧ Function.IsFixedPt f y} (cSup T) := by
  obtain ⟨T, hT, -, hwo, ha, hfix, _⟩ := bourbakiWitt_towerFixpoint_of_em hEM a le_map
  refine ⟨T, hT, hwo, ⟨⟨ha, hfix⟩, fun y ⟨hay, hyfix⟩ ↦ cSup_le T y fun z hz ↦ ?_⟩⟩
  have hS : IsAdmissible a f {z : α | a ≤ z ∧ z ≤ y} :=
    ⟨⟨⟨le_rfl, hay⟩, fun _ hz ↦ hz.1⟩,
      by rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact ⟨le_trans hz1 (le_map z), hyfix ▸ hmono hz2⟩,
      fun c hc ↦ let ⟨w, hw⟩ := c.Nonempty'
        ⟨le_trans (hc hw).1 (le_cSup c w hw), cSup_le c y fun z hz ↦ (hc hz).2⟩⟩
  exact (bot_subset_of_isAdmissible hS (hT ▸ hz)).2

/-- Monotone least-fixed-point corollary of Bourbaki–Witt: `cSup T` is the least fixed point
of `f` above `a`. -/
theorem bourbakiWitt_leastFixedPt_of_monotone {α : Type u} [ChainCompletePartialOrder α] (a : α)
    {f : α → α} (le_map : ∀ x, x ≤ f x) (hmono : Monotone f) :
    ∃ T : NonemptyChain α, (T : Set α) = bot a f ∧
      IsWellOrder T (Subrel (· < ·) (· ∈ (T : Set α))) ∧
      IsLeast {y : α | a ≤ y ∧ Function.IsFixedPt f y} (cSup T) :=
  bourbakiWitt_leastFixedPt_of_monotone_of_em Classical.em a le_map hmono

private def natShiftUp (S : Set ℕ) : Set ℕ := S ∪ {n + 1 | n ∈ S}

private theorem natShiftUp_inflationary (S : Set ℕ) : S ⊆ natShiftUp S := subset_union_left

private theorem natShiftUp_monotone : Monotone natShiftUp := fun _ _ h _ hx ↦ by
  rcases hx with h1 | ⟨n, hn, rfl⟩ <;> [exact Or.inl (h h1); exact Or.inr ⟨n, h hn, rfl⟩]

-- Non-vacuity check on `Set ℕ`: starting at `{3}`, the Bourbaki–Witt tower converges to the
-- intermediate fixed point `Set.Ici 3`, strictly between `{3}` and `Set.univ`.
example :
    ∃ T : NonemptyChain (Set ℕ), (T : Set (Set ℕ)) = bot ({3} : Set ℕ) natShiftUp ∧
      cSup T = Set.Ici 3 ∧
      IsLeast {S : Set ℕ | {3} ⊆ S ∧ Function.IsFixedPt natShiftUp S} (Set.Ici 3) ∧
      ({3} : Set ℕ) ⊂ Set.Ici 3 ∧ (Set.Ici 3 : Set ℕ) ⊂ Set.univ := by
  have hIci_least :
      IsLeast {S : Set ℕ | {3} ⊆ S ∧ Function.IsFixedPt natShiftUp S} (Set.Ici 3) := by
    refine ⟨⟨by simp, ?_⟩, fun S ⟨h3, hfix⟩ n hn ↦ ?_⟩
    · ext n; simp only [natShiftUp, mem_union, mem_ofPred_eq, mem_Ici]
      exact ⟨fun h ↦ by rcases h with h | ⟨_, hm, rfl⟩ <;> [exact h; omega], Or.inl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ici.mp hn)
      induction k with
      | zero => exact h3 (by simp)
      | succ k ih =>
        have hstep : (k + 3) + 1 ∈ natShiftUp S := Or.inr ⟨k + 3, ih (by simp), rfl⟩
        rwa [hfix] at hstep
  obtain ⟨T, hT, -, hleast⟩ :=
    bourbakiWitt_leastFixedPt_of_monotone ({3} : Set ℕ) natShiftUp_inflationary natShiftUp_monotone
  exact ⟨T, hT, hleast.unique hIci_least, hIci_least,
    ⟨by simp, fun h ↦ by have : (4 : ℕ) ∈ ({3} : Set ℕ) := h (by simp); simp at this⟩,
    ⟨subset_univ _, fun h ↦ by have : (0 : ℕ) ∈ Set.Ici 3 := h (mem_univ 0); simp at this⟩⟩

/-! ### Part 2: Hartogs's Number and Friedrich Hartogs's Theorem -/

/-- A subset of `α` equipped with a strict well-order on its subtype, in universe `u`. -/
@[ext]
structure WellOrderSubset (α : Type u) : Type u where
  /-- The underlying subset of `α`. -/
  carrier : Set α
  /-- The strict well-order relation represented as a set of ordered pairs in `carrier ×ˢ carrier`.
  -/
  relSet : Set (α × α)
  /-- Every ordered pair in `relSet` has both endpoints in `carrier`. -/
  subset_prod : relSet ⊆ carrier ×ˢ carrier
  /-- Witness that membership in `relSet` defines a strict well-order on `carrier`. -/
  isWellOrder : IsWellOrder carrier (fun x y ↦ (x.1, y.1) ∈ relSet)

/-- The strict well-order relation on `w.carrier` induced by `w.relSet`. -/
@[expose]
def WellOrderSubset.rel {α : Type u} (w : WellOrderSubset α) (x y : w.carrier) : Prop :=
  (x.1, y.1) ∈ w.relSet

/-- The relation `w.rel` is a strict well-order on `w.carrier`. -/
theorem WellOrderSubset.rel_isWellOrder {α : Type u} (w : WellOrderSubset α) :
    IsWellOrder w.carrier w.rel :=
  w.isWellOrder

instance instInhabitedWellOrderSubset (α : Type u) : Inhabited (WellOrderSubset α) :=
  ⟨⟨∅, ∅, Set.empty_subset _, Subsingleton.isWellOrder _⟩⟩

private theorem WellOrderSubset.ext_iff_rel {α : Type u} {w₁ w₂ : WellOrderSubset α}
    (hcarrier : w₁.carrier = w₂.carrier)
    (hrel : ∀ x y : w₁.carrier,
      w₁.rel x y ↔ w₂.rel ⟨x.1, hcarrier ▸ x.2⟩ ⟨y.1, hcarrier ▸ y.2⟩) : w₁ = w₂ := by
  refine WellOrderSubset.ext hcarrier ?_
  ext ⟨a, b⟩
  constructor
  · intro hab
    have hmem : a ∈ w₁.carrier ∧ b ∈ w₁.carrier := w₁.subset_prod hab
    exact (hrel ⟨a, hmem.1⟩ ⟨b, hmem.2⟩).mp hab
  · intro hab
    have hmem : a ∈ w₂.carrier ∧ b ∈ w₂.carrier := w₂.subset_prod hab
    have hmem1 : a ∈ w₁.carrier ∧ b ∈ w₁.carrier := ⟨hcarrier ▸ hmem.1, hcarrier ▸ hmem.2⟩
    exact (hrel ⟨a, hmem1.1⟩ ⟨b, hmem1.2⟩).mpr hab

/-- Equivalence of well-ordered subsets of `α` by order isomorphism. -/
@[expose]
def hartogsSetoid (α : Type u) : Setoid (WellOrderSubset α) where
  r w₁ w₂ := Nonempty (w₁.rel ≃r w₂.rel)
  iseqv := ⟨fun _ ↦ ⟨RelIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- **Hartogs's type** of `α`: equivalence classes of well-ordered subsets of `α` modulo order
isomorphism, living in the same universe `Type u` as `α`. -/
@[expose]
def HartogsType (α : Type u) : Type u := Quotient (hartogsSetoid α)

/-- Canonical quotient map from `WellOrderSubset α` into `HartogsType α`. -/
def HartogsType.mk {α : Type u} (w : WellOrderSubset α) : HartogsType α :=
  Quotient.mk (hartogsSetoid α) w

/-- Surjectivity of the quotient map `HartogsType.mk`. -/
theorem HartogsType.mk_surjective (α : Type u) : Function.Surjective (HartogsType.mk (α := α)) :=
  Quotient.exists_rep

instance instInhabitedHartogsType (α : Type u) : Inhabited (HartogsType α) :=
  ⟨HartogsType.mk default⟩

/-- Equality criterion in `HartogsType α` in terms of order isomorphism. -/
@[simp]
theorem HartogsType.mk_eq {α : Type u} {w₁ w₂ : WellOrderSubset α} :
    HartogsType.mk w₁ = HartogsType.mk w₂ ↔ Nonempty (w₁.rel ≃r w₂.rel) := Quotient.eq'

/-- Strict order on `HartogsType α`, defined via principal segment embeddings. -/
@[expose]
def HartogsType.lt {α : Type u} (x y : HartogsType α) : Prop :=
  Quotient.liftOn₂ x y (fun w₁ w₂ ↦ Nonempty (w₁.rel ≺i w₂.rel))
    fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ propext
      ⟨fun ⟨h⟩ ↦ ⟨PrincipalSeg.relIsoTrans e₁.symm (h.transRelIso e₂)⟩,
       fun ⟨h⟩ ↦ ⟨PrincipalSeg.relIsoTrans e₁ (h.transRelIso e₂.symm)⟩⟩

instance instLTHartogsType (α : Type u) : LT (HartogsType α) := ⟨HartogsType.lt⟩

/-- Order comparison on quotient representatives in `HartogsType α`. -/
@[simp]
theorem HartogsType.mk_lt_mk {α : Type u} (w₁ w₂ : WellOrderSubset α) :
    HartogsType.mk w₁ < HartogsType.mk w₂ ↔ Nonempty (w₁.rel ≺i w₂.rel) := Iff.rfl

/-- Canonical embedding of `HartogsType α` into `Ordinal.{u}`. -/
def HartogsType.toOrdinal {α : Type u} : HartogsType α → Ordinal.{u} :=
  Quotient.lift (fun w ↦ @Ordinal.type _ w.rel w.rel_isWellOrder) fun w₁ w₂ ⟨e⟩ ↦
    let _ := w₁.rel_isWellOrder; let _ := w₂.rel_isWellOrder; e.ordinalType_congr

/-- `HartogsType.toOrdinal` sends `HartogsType.mk w` to the ordinal type of `w`. -/
@[simp]
theorem HartogsType.toOrdinal_mk {α : Type u} (w : WellOrderSubset α) :
    (HartogsType.mk w).toOrdinal = @Ordinal.type _ w.rel w.rel_isWellOrder := by
  unfold HartogsType.toOrdinal HartogsType.mk; rfl

/-- Order comparison in `HartogsType α` agrees with ordinal comparison under `toOrdinal`. -/
theorem HartogsType.lt_iff_toOrdinal_lt {α : Type u} {x y : HartogsType α} :
    x < y ↔ x.toOrdinal < y.toOrdinal :=
  Quotient.inductionOn₂ x y fun w₁ w₂ ↦
    let _ := w₁.rel_isWellOrder; let _ := w₂.rel_isWellOrder
    (@Ordinal.type_lt_iff _ _ w₁.rel w₂.rel w₁.rel_isWellOrder w₂.rel_isWellOrder).symm

/-- `HartogsType.toOrdinal` is injective. -/
theorem HartogsType.toOrdinal_injective {α : Type u} :
    Function.Injective (HartogsType.toOrdinal (α := α)) := fun x y ↦
  Quotient.inductionOn₂ x y fun w₁ w₂ h ↦
    let _ := w₁.rel_isWellOrder; let _ := w₂.rel_isWellOrder; Quotient.sound (Ordinal.type_eq.mp h)

/-- Relation embedding of `(HartogsType α, <)` into `(Ordinal.{u}, <)`. -/
def HartogsType.toOrdinalEmbedding (α : Type u) :
    (· < · : HartogsType α → HartogsType α → Prop) ↪r
      (· < · : Ordinal.{u} → Ordinal.{u} → Prop) where
  toFun := HartogsType.toOrdinal
  inj' := HartogsType.toOrdinal_injective
  map_rel_iff' := HartogsType.lt_iff_toOrdinal_lt.symm

/-- Applying `HartogsType.toOrdinalEmbedding α` yields `HartogsType.toOrdinal`. -/
@[simp]
theorem HartogsType.toOrdinalEmbedding_apply (α : Type u) (x : HartogsType α) :
    HartogsType.toOrdinalEmbedding α x = x.toOrdinal := by
  unfold HartogsType.toOrdinalEmbedding; rfl

instance instIsWellOrderHartogsType (α : Type u) : IsWellOrder (HartogsType α) (· < ·) :=
  (HartogsType.toOrdinalEmbedding α).isWellOrder

/-- `(HartogsType α, <)` is a strict well-order. -/
theorem hartogsType_isWellOrder (α : Type u) : IsWellOrder (HartogsType α) (· < ·) :=
  instIsWellOrderHartogsType α

/-- **Hartogs's ordinal** `ℵ(α)`: the order type of `(HartogsType α, <)`. -/
@[expose]
def hartogsOrdinal (α : Type u) : Ordinal.{u} :=
  Ordinal.type (· < · : HartogsType α → HartogsType α → Prop)

/-- Strict initial segment `{a ∈ w.carrier | w.rel a b}` of a well-ordered subset `w` below
`b : w.carrier`. -/
@[expose]
def WellOrderSubset.initSeg {α : Type u} (w : WellOrderSubset α) (b : w.carrier) :
    WellOrderSubset α where
  carrier := {a : α | ∃ ha : a ∈ w.carrier, w.rel ⟨a, ha⟩ b}
  relSet := {p : α × α | p.1 ∈ {a : α | ∃ ha : a ∈ w.carrier, w.rel ⟨a, ha⟩ b} ∧
    p.2 ∈ {a : α | ∃ ha : a ∈ w.carrier, w.rel ⟨a, ha⟩ b} ∧ p ∈ w.relSet}
  subset_prod := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  isWellOrder :=
    let s : Set α := {a : α | ∃ ha : a ∈ w.carrier, w.rel ⟨a, ha⟩ b}
    let ι : ↥s → w.carrier := fun x ↦ ⟨x.1, x.2.1⟩
    have hι : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : w.carrier ↦ z.1) h)
    have hw_sub := @Function.Injective.isWellOrder _ _ w.rel ι hι w.rel_isWellOrder
    { trichotomous := fun x y hxy hyx ↦
        hw_sub.trichotomous x y (fun h ↦ hxy ⟨x.2, y.2, h⟩) (fun h ↦ hyx ⟨y.2, x.2, h⟩)
      wf := ⟨fun x ↦ by
        induction x using hw_sub.wf.induction with
        | h x ih => exact Acc.intro x fun y hy ↦ ih y hy.2.2⟩ }

private def initSegIso {α : Type u} (w : WellOrderSubset α) (b : w.carrier) :
    (w.initSeg b).rel ≃r Subrel w.rel (w.rel · b) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  map_rel_iff' := by
    intro x y
    exact ⟨fun h ↦ ⟨x.2, y.2, h⟩, fun h ↦ h.2.2⟩

private theorem toOrdinal_initSeg {α : Type u} (w : WellOrderSubset α) (b : w.carrier) :
    (HartogsType.mk (w.initSeg b)).toOrdinal = @Ordinal.typein _ w.rel w.rel_isWellOrder b := by
  have := w.rel_isWellOrder; have := (w.initSeg b).rel_isWellOrder
  exact (initSegIso w b).ordinalType_congr

/-- Every well-ordered subset `w` of `α` embeds as a principal segment of `HartogsType α`
with top `HartogsType.mk w`. -/
def principalSegOfWellOrderSubset {α : Type u} (w : WellOrderSubset α) :
    w.rel ≺i (· < · : HartogsType α → HartogsType α → Prop) := by
  have := w.rel_isWellOrder
  let f : w.carrier → HartogsType α := fun b ↦ HartogsType.mk (w.initSeg b)
  have hf_rel : ∀ {b₁ b₂ : w.carrier}, f b₁ < f b₂ ↔ w.rel b₁ b₂ := fun {b₁ b₂} ↦ by
    rw [HartogsType.lt_iff_toOrdinal_lt, toOrdinal_initSeg, toOrdinal_initSeg,
      Ordinal.typein_lt_typein]
  have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ Ordinal.typein_injective w.rel <| by
    simpa only [← toOrdinal_initSeg] using congrArg HartogsType.toOrdinal h
  refine ⟨⟨⟨f, hf_inj⟩, hf_rel⟩, HartogsType.mk w, fun u ↦ ?_⟩
  rw [HartogsType.lt_iff_toOrdinal_lt, HartogsType.toOrdinal_mk,
    ← Ordinal.mem_range_typein_iff w.rel]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ ⟨b, (toOrdinal_initSeg w b).symm⟩, fun ⟨b, hb⟩ ↦
    ⟨b, HartogsType.toOrdinal_injective
      (show (f b).toOrdinal = u.toOrdinal by rw [← hb, toOrdinal_initSeg])⟩⟩

/-- Evaluating `principalSegOfWellOrderSubset w` at `b` gives the equivalence class of the strict
initial segment `w.initSeg b`. -/
@[simp]
theorem principalSegOfWellOrderSubset_apply {α : Type u} (w : WellOrderSubset α)
    (b : w.carrier) :
    principalSegOfWellOrderSubset w b = HartogsType.mk (w.initSeg b) := by
  unfold principalSegOfWellOrderSubset; rfl

/-- The top element of `principalSegOfWellOrderSubset w` is `HartogsType.mk w`. -/
@[simp]
theorem principalSegOfWellOrderSubset_top {α : Type u} (w : WellOrderSubset α) :
    (principalSegOfWellOrderSubset w).top = HartogsType.mk w := by
  unfold principalSegOfWellOrderSubset; rfl

/-- Evaluating `principalSegOfWellOrderSubset w` at `b` has ordinal `Ordinal.typein w.rel b`. -/
theorem toOrdinal_principalSegOfWellOrderSubset {α : Type u} (w : WellOrderSubset α)
    (b : w.carrier) :
    (principalSegOfWellOrderSubset w b).toOrdinal =
      @Ordinal.typein _ w.rel w.rel_isWellOrder b := by
  unfold principalSegOfWellOrderSubset; exact toOrdinal_initSeg w b

/-- Minimality of Hartogs's ordinal: every well-order `(β, r)` in `Type u` injecting into `α`
has order type strictly below `hartogsOrdinal α`. -/
theorem ordinal_type_lt_hartogsOrdinal {α β : Type u} (r : β → β → Prop) [IsWellOrder β r]
    (hinj : Nonempty (β ↪ α)) : Ordinal.type r < hartogsOrdinal α := by
  obtain ⟨f⟩ := hinj
  let e : ↥(Set.range f) ≃ β := (Equiv.ofInjective f f.injective).symm
  let w : WellOrderSubset α :=
    { carrier := Set.range f
      relSet := {p : α × α | ∃ (h1 : p.1 ∈ Set.range f) (h2 : p.2 ∈ Set.range f),
        r (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩)}
      subset_prod := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
      isWellOrder := by
        have hw0 := e.injective.isWellOrder r
        refine { trichotomous := ?_, wf := ?_ }
        · intro x y hxy hyx
          exact hw0.trichotomous x y (fun h ↦ hxy ⟨x.2, y.2, h⟩) (fun h ↦ hyx ⟨y.2, x.2, h⟩)
        · refine ⟨fun x ↦ ?_⟩
          induction x using hw0.wf.induction with
          | h x ih => exact Acc.intro x fun y hy ↦ ih y hy.2.2 }
  have := w.rel_isWellOrder
  have hiso : r ≃r w.rel :=
    ⟨e.symm, fun {x y} ↦
      ⟨fun ⟨_, _, h⟩ ↦ by simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using h,
       fun h ↦ ⟨(e.symm x).2, (e.symm y).2, by
          simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using h⟩⟩⟩
  rw [hiso.ordinalType_congr]; exact (principalSegOfWellOrderSubset w).ordinal_type_lt

/-- **Hartogs's Diagonalization Theorem**: `HartogsType α` never injects into `α`. -/
theorem not_nonempty_embedding_hartogsType (α : Type u) : ¬ Nonempty (HartogsType α ↪ α) :=
  fun h ↦ lt_irrefl (hartogsOrdinal α) (ordinal_type_lt_hartogsOrdinal (· < ·) h)

/-- `hartogsOrdinal α` is the least ordinal in `Ordinal.{u}` that does not embed into `α`. -/
theorem lt_hartogsOrdinal_iff_nonempty_embedding {α : Type u} (o : Ordinal.{u}) :
    o < hartogsOrdinal α ↔ Nonempty (o.ToType ↪ α) := by
  refine ⟨fun ho ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Ordinal.typein_surj (· < · : HartogsType α → HartogsType α → Prop) ho
    refine Quotient.inductionOn x (fun w hx ↦ ?_) hx
    have := w.rel_isWellOrder
    have htype : o = Ordinal.type w.rel := by
      rw [← hx, ← (principalSegOfWellOrderSubset w).subrelIso.ordinalType_congr]; rfl
    obtain ⟨e⟩ := Ordinal.type_eq.mp ((Ordinal.type_toType o).trans htype)
    exact ⟨e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)⟩
  · simpa only [Ordinal.type_toType] using
      ordinal_type_lt_hartogsOrdinal (· < · : o.ToType → o.ToType → Prop) h

/-! ### Classical Choice-Equivalent Principles in Universe `u` -/

/-- **Zorn's Principle** in universe `u`. -/
@[expose]
def ZornPrinciple : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    (∀ C : Set P, IsChain (· ≤ ·) C → ∃ u : P, ∀ x ∈ C, x ≤ u) → ∃ m : P, IsMax m

/-- **Hausdorff's Maximal Chain Principle** in universe `u`. -/
@[expose]
def HausdorffMaximalPrinciple : Prop :=
  ∀ (P : Type u) [PartialOrder P] (C₀ : Set P),
    IsChain (· ≤ ·) C₀ → ∃ M : Set P, C₀ ⊆ M ∧ IsMaxChain (· ≤ ·) M

/-- **Teichmüller–Tukey Principle** in universe `u`. -/
@[expose]
def TeichmullerTukeyPrinciple : Prop :=
  ∀ (α : Type u) (F : Set (Set α)),
    Order.IsOfFiniteCharacter F → ∀ x ∈ F, ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m

/-- **Kuratowski's Well-Ordered Chain Principle** in universe `u`. -/
@[expose]
def KuratowskiWellOrderedChainPrinciple : Prop :=
  ∀ (P : Type u) [PartialOrder P], (∀ C : Set P, IsChain (· ≤ ·) C →
    IsWellOrder C (Subrel (· < ·) (· ∈ C)) → ∃ u : P, ∀ x ∈ C, x ≤ u) → ∃ m : P, IsMax m

/-- **Zermelo's Well-Ordering Principle** in universe `u`. -/
@[expose]
def ZermeloWellOrderingPrinciple : Prop := ∀ (α : Type u), ∃ r : α → α → Prop, IsWellOrder α r

/-- **Axiom of Choice** in universe `u`. -/
@[expose]
def AxiomOfChoicePrinciple : Prop :=
  ∀ (ι : Type u) (α : ι → Type u), (∀ i, Nonempty (α i)) → Nonempty (∀ i, α i)

/-- **Cardinal Comparability Principle** in universe `u`. -/
@[expose]
def CardinalComparabilityPrinciple : Prop :=
  ∀ (α β : Type u), Cardinal.mk α ≤ Cardinal.mk β ∨ Cardinal.mk β ≤ Cardinal.mk α

/-- Equivalence between `CardinalComparabilityPrinciple` and existence of an embedding in at
least one direction. -/
theorem cardinalComparabilityPrinciple_iff_embedding : CardinalComparabilityPrinciple.{u} ↔
    ∀ (α β : Type u), Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := Iff.rfl

/-- Equivalence between `AxiomOfChoicePrinciple` and set-family choice functions. -/
theorem axiomOfChoicePrinciple_iff_setChoice : AxiomOfChoicePrinciple.{u} ↔
    ∀ (ι α : Type u) (S : ι → Set α), (∀ i, (S i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ S i := by
  refine ⟨fun hAC ι α S hS ↦ ?_, fun hSet ι α hne ↦ ?_⟩
  · obtain ⟨f⟩ := hAC ι (fun i ↦ ↥(S i)) fun i ↦ let ⟨x, hx⟩ := hS i; ⟨⟨x, hx⟩⟩
    exact ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  · obtain ⟨f, hf⟩ := hSet ι (Σ i, α i) (fun i ↦ {p | p.1 = i})
      (fun i ↦ let ⟨x⟩ := hne i; ⟨⟨i, x⟩, rfl⟩)
    exact ⟨fun i ↦ Eq.mp (congrArg α (hf i)) (f i).2⟩

/-! ### Part 3: Choice-Free Inner Engines & Pairwise Equivalences -/

private theorem chain_total_of_em {α : Type u} {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (hEM : ∀ p : Prop, p ∨ ¬ p) {s : Set α} (hs : IsChain r s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : r x y ∨ r y x :=
  (hEM (x = y)).elim (fun h ↦ Or.inl (h ▸ hrefl x)) (hs hx hy)

private theorem isOfFiniteCharacter_pairwise {α : Type u} (R : α → α → Prop) :
    Order.IsOfFiniteCharacter {s : Set α | ∀ a ∈ s, ∀ b ∈ s, R a b} := fun _ ↦
  ⟨fun hs _ hts _ a ha b hb ↦ hs a (hts ha) b (hts hb),
   fun h a ha b hb ↦ (h {a, b} (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
     ((finite_singleton b).insert a)) a (mem_insert a {b}) b (mem_insert_of_mem a rfl)⟩

private theorem isOfFiniteCharacter_unary_and_pairwise {α : Type u}
    (Q : α → Prop) (R : α → α → Prop) :
    Order.IsOfFiniteCharacter {s : Set α | (∀ a ∈ s, Q a) ∧ ∀ a ∈ s, ∀ b ∈ s, R a b} :=
  fun _ ↦
    ⟨fun hs _ hts _ ↦ ⟨fun a ha ↦ hs.1 a (hts ha), fun a ha b hb ↦ hs.2 a (hts ha) b (hts hb)⟩,
     fun h ↦
      ⟨fun a ha ↦ (h {a} (singleton_subset_iff.mpr ha) (finite_singleton a)).1 a rfl,
       fun a ha b hb ↦ (h {a, b} (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
         ((finite_singleton b).insert a)).2 a (mem_insert a {b}) b (mem_insert_of_mem a rfl)⟩⟩

private structure ExtChain {P : Type u} [PartialOrder P] (C₀ : Set P) where
  carrier : Set P
  isChain' : IsChain (· ≤ ·) carrier
  superset' : C₀ ⊆ carrier

@[instance_reducible]
private def extChainPO {P : Type u} [PartialOrder P] (C₀ : Set P) :
    PartialOrder (ExtChain C₀) where
  le a b := a.carrier ⊆ b.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ := Set.Subset.trans h₁ h₂
  le_antisymm a b h₁ h₂ := by
    have hc := Set.Subset.antisymm h₁ h₂; cases a; cases b; dsimp only at hc; subst hc; rfl

/-- Choice-free proof of Hausdorff's Maximal Chain Principle from Zorn's Principle. -/
theorem hausdorffMaximal_of_zorn_of_em (hEM : ∀ p : Prop, p ∨ ¬ p)
    (hZorn : ZornPrinciple.{u}) : HausdorffMaximalPrinciple.{u} := by
  intro P _ C₀ hC₀; let := extChainPO C₀
  obtain ⟨M, hM⟩ := hZorn (ExtChain C₀) fun 𝒞 h𝒞 ↦ by
    refine ⟨⟨{x : P | x ∈ C₀ ∨ ∃ C ∈ 𝒞, x ∈ C.carrier}, fun x hx y hy hne ↦ ?_,
      fun _ ↦ Or.inl⟩, fun C hC _ hx ↦ Or.inr ⟨C, hC, hx⟩⟩
    rcases hx with hx0 | ⟨C₁, hC₁, hx1⟩ <;> rcases hy with hy0 | ⟨C₂, hC₂, hy2⟩
    · exact hC₀ hx0 hy0 hne
    · exact C₂.isChain' (C₂.superset' hx0) hy2 hne
    · exact C₁.isChain' hx1 (C₁.superset' hy0) hne
    · exact (chain_total_of_em le_refl hEM h𝒞 hC₁ hC₂).elim
        (fun h ↦ C₂.isChain' (h hx1) hy2 hne) fun h ↦ C₁.isChain' hx1 (h hy2) hne
  exact ⟨M.carrier, M.superset', M.isChain', fun T hT hMT ↦ Set.Subset.antisymm hMT
    (hM (show M ≤ ⟨T, hT, Set.Subset.trans M.superset' hMT⟩ from hMT))⟩

/-- Hausdorff's Maximal Chain Principle from Zorn's Principle. -/
theorem hausdorffMaximal_of_zorn (hZorn : ZornPrinciple.{u}) : HausdorffMaximalPrinciple.{u} :=
  hausdorffMaximal_of_zorn_of_em Classical.em hZorn

private theorem finite_subset_of_chain_union_of_em {α : Type u}
    (hEM : ∀ p : Prop, p ∨ ¬ p) {M : Set (Set α)} (hne : M.Nonempty)
    (hM : IsChain (· ⊆ ·) M) {s : Set α} (hs : s.Finite)
    (hsu : s ⊆ {a : α | ∃ t ∈ M, a ∈ t}) : ∃ t ∈ M, s ⊆ t := by
  have haux : ∀ (n : ℕ) (g : Fin n → α), (∀ i, ∃ t ∈ M, g i ∈ t) → ∃ t ∈ M, ∀ i, g i ∈ t := by
    intro n; induction n with
    | zero => exact fun _ _ ↦ let ⟨t₀, ht₀⟩ := hne; ⟨t₀, ht₀, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro g hg
      obtain ⟨t₁, ht₁, h1⟩ := ih (fun i ↦ g i.castSucc) fun i ↦ hg i.castSucc
      obtain ⟨t₂, ht₂, h2⟩ := hg (Fin.last n)
      exact (chain_total_of_em (fun _ ↦ Set.Subset.rfl) hEM hM ht₁ ht₂).elim
        (fun hsub ↦ ⟨t₂, ht₂, fun i ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt)).elim
          (fun h ↦ hsub (h1 ⟨i.1, h⟩)) fun he ↦ (Fin.ext he : i = Fin.last n) ▸ h2⟩)
        fun hsub ↦ ⟨t₁, ht₁, fun i ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt)).elim
          (fun h ↦ h1 ⟨i.1, h⟩) fun he ↦ (Fin.ext he : i = Fin.last n) ▸ hsub h2⟩
  rcases hs with ⟨e⟩
  obtain ⟨t, ht, hsub⟩ := haux _ (fun i ↦ (e.symm i).1) fun i ↦ hsu (e.symm i).2
  exact ⟨t, ht, fun a ha ↦ by
    have h := hsub (e ⟨a, ha⟩); rw [Equiv.symm_apply_apply] at h; exact h⟩

private structure FElem {α : Type u} (F : Set (Set α)) where
  val : Set α
  mem' : val ∈ F

@[instance_reducible]
private def fElemPO {α : Type u} (F : Set (Set α)) : PartialOrder (FElem F) where
  le a b := a.val ⊆ b.val
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ := Set.Subset.trans h₁ h₂
  le_antisymm a b h₁ h₂ := by
    have hv := Set.Subset.antisymm h₁ h₂; cases a; cases b; dsimp only at hv; subst hv; rfl

/-- Choice-free proof of the Teichmüller–Tukey Principle from Hausdorff's Maximal Chain
Principle. -/
theorem teichmullerTukey_of_hausdorffMaximal_of_em (hEM : ∀ p : Prop, p ∨ ¬ p)
    (hHM : HausdorffMaximalPrinciple.{u}) : TeichmullerTukeyPrinciple.{u} := by
  intro α F hF x hx; let := fElemPO F
  obtain ⟨M, hC₀M, hM⟩ := hHM (FElem F) {⟨x, hx⟩} IsChain.singleton
  have hxM : ⟨x, hx⟩ ∈ M := hC₀M rfl
  let m : Set α := {a : α | ∃ y ∈ M, a ∈ y.val}
  have hmF : m ∈ F := (hF m).mpr fun s hsm hs ↦ by
    let M' : Set (Set α) := {t : Set α | ∃ y ∈ M, y.val = t}
    have hM' : IsChain (· ⊆ ·) M' := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ _; exact chain_total_of_em le_refl hEM hM.1 hy₁ hy₂
    have hne' : M'.Nonempty := ⟨x, ⟨x, hx⟩, hxM, rfl⟩
    obtain ⟨_, ⟨y, _, rfl⟩, hst⟩ := finite_subset_of_chain_union_of_em hEM hne' hM' hs
      fun _ ha ↦ let ⟨y, hyM, hay⟩ := hsm ha; ⟨y.val, ⟨y, hyM, rfl⟩, hay⟩
    exact (hF y.val).mp y.mem' s hst hs
  refine ⟨m, fun _ ha ↦ ⟨⟨x, hx⟩, hxM, ha⟩, hmF, fun u hu hmu ↦ ?_⟩
  have hchain : IsChain (· ≤ ·) {y : FElem F | y = ⟨u, hu⟩ ∨ y ∈ M} := by
    intro y₁ hy₁ y₂ hy₂ hne
    rcases hy₁ with rfl | hy₁M <;> rcases hy₂ with rfl | hy₂M
    · exact False.elim (hne rfl)
    · exact Or.inr fun _ ha ↦ hmu ⟨y₂, hy₂M, ha⟩
    · exact Or.inl fun _ ha ↦ hmu ⟨y₁, hy₁M, ha⟩
    · exact hM.1 hy₁M hy₂M hne
  have huM : ⟨u, hu⟩ ∈ M := (hM.2 hchain (fun _ ↦ Or.inr)).symm ▸ Or.inl rfl
  exact fun _ ha ↦ ⟨⟨u, hu⟩, huM, ha⟩

/-- Teichmüller–Tukey Principle from Hausdorff's Maximal Chain Principle. -/
theorem teichmullerTukey_of_hausdorffMaximal (hHM : HausdorffMaximalPrinciple.{u}) :
    TeichmullerTukeyPrinciple.{u} :=
  teichmullerTukey_of_hausdorffMaximal_of_em Classical.em hHM

private theorem chainFamily_isOfFiniteCharacter {P : Type u} [PartialOrder P] :
    Order.IsOfFiniteCharacter {C : Set P | IsChain (· ≤ ·) C} := fun _ ↦
  ⟨fun hC _ hy _ ↦ hC.mono hy, fun h a ha b hb hne ↦
    h {a, b} (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
      ((finite_singleton b).insert a) (mem_insert a {b}) (mem_insert_of_mem a rfl) hne⟩

/-- Zorn's Principle from the Teichmüller–Tukey Principle. -/
theorem zorn_of_teichmullerTukey (hTT : TeichmullerTukeyPrinciple.{u}) : ZornPrinciple.{u} := by
  intro P _ hC
  obtain ⟨M, -, hM_mem, hM_max⟩ :=
    hTT P {C | IsChain (· ≤ ·) C} chainFamily_isOfFiniteCharacter ∅ IsChain.empty
  obtain ⟨u, hu⟩ := hC M hM_mem
  refine ⟨u, fun v huv ↦ ?_⟩
  have hins : IsChain (· ≤ ·) (insert v M) := fun x hx y hy hne ↦ by
    rcases Classical.em (v = x) with rfl | hxv
    · exact (Classical.em (v = y)).elim (fun h ↦ False.elim (hne h)) fun hyv ↦
        Or.inr (le_trans (hu y (hy.elim (fun h ↦ False.elim (hyv h.symm)) id)) huv)
    · have hxM := hx.elim (fun h ↦ False.elim (hxv h.symm)) id
      exact (Classical.em (v = y)).elim (fun h ↦ h ▸ Or.inl (le_trans (hu x hxM) huv)) fun hyv ↦
        hM_mem hxM (hy.elim (fun h ↦ False.elim (hyv h.symm)) id) hne
  exact hu v (hM_max hins (Set.subset_insert v M) (mem_insert v M))

private structure WOChain (P : Type u) [PartialOrder P] where
  carrier : Set P
  isChain' : IsChain (· ≤ ·) carrier
  isWellOrder' : IsWellOrder carrier (Subrel (· < ·) (· ∈ carrier))

private def woChainEndExt {P : Type u} [PartialOrder P] (W₁ W₂ : WOChain P) : Prop :=
  W₁.carrier ⊆ W₂.carrier ∧ ∀ x ∈ W₁.carrier, ∀ y ∈ W₂.carrier, y ∉ W₁.carrier → x < y

private theorem woChainEndExt_trans_of_em {P : Type u} [PartialOrder P]
    (hEM : ∀ p : Prop, p ∨ ¬ p) {W₁ W₂ W₃ : WOChain P}
    (h₁₂ : woChainEndExt W₁ W₂) (h₂₃ : woChainEndExt W₂ W₃) : woChainEndExt W₁ W₃ :=
  ⟨Set.Subset.trans h₁₂.1 h₂₃.1, fun x hx y hy hy₁ ↦ (hEM (y ∈ W₂.carrier)).elim
    (fun hy₂ ↦ h₁₂.2 x hx y hy₂ hy₁) (h₂₃.2 x (h₁₂.1 hx) y hy)⟩

@[instance_reducible]
private def woChainCCPO_of_em {P : Type u} [PartialOrder P] (hEM : ∀ p : Prop, p ∨ ¬ p) :
    ChainCompletePartialOrder (WOChain P) :=
  let po : PartialOrder (WOChain P) :=
    { le := woChainEndExt
      le_refl := fun _ ↦ ⟨Set.Subset.rfl, fun _ _ _ hy hny ↦ False.elim (hny hy)⟩
      le_trans := fun _ _ _ ↦ woChainEndExt_trans_of_em hEM
      le_antisymm := fun W₁ W₂ h₁₂ h₂₁ ↦ by
        have hc := Set.Subset.antisymm h₁₂.1 h₂₁.1
        cases W₁; cases W₂; dsimp only at hc; subst hc; rfl }
  { toPartialOrder := po
    cSup := fun 𝒞 ↦
      let U : Set P := {x : P | ∃ W ∈ (𝒞 : Set (WOChain P)), x ∈ W.carrier}
      have hU_chain : IsChain (· ≤ ·) U := by
        intro x hx y hy hne; obtain ⟨W₁, hW₁, hx₁⟩ := hx; obtain ⟨W₂, hW₂, hy₂⟩ := hy
        exact (chain_total_of_em le_refl hEM 𝒞.isChain' hW₁ hW₂).elim
          (fun h ↦ W₂.isChain' (h.1 hx₁) hy₂ hne) fun h ↦ W₁.isChain' hx₁ (h.1 hy₂) hne
      have hU_wf : WellFounded (Subrel (· < ·) (· ∈ U)) := ⟨fun ⟨x, hx⟩ ↦ by
        obtain ⟨W, hW, hxW⟩ := hx
        have hind : ∀ z : ↥W.carrier, ∀ hzU : z.1 ∈ U,
            Acc (Subrel (· < ·) (· ∈ U)) ⟨z.1, hzU⟩ := fun z ↦
          @WellFounded.induction _ _ W.isWellOrder'.wf
            (fun z ↦ ∀ hzU : z.1 ∈ U, Acc (Subrel (· < ·) (· ∈ U)) ⟨z.1, hzU⟩) z
            (fun z ih _ ↦ Acc.intro _ fun ⟨y, hyU⟩ hyz ↦ by
              obtain ⟨W', hW', hyW'⟩ := hyU
              exact (chain_total_of_em le_refl hEM 𝒞.isChain' hW hW').elim
                (fun hle ↦ (hEM (y ∈ W.carrier)).elim
                  (fun hyW ↦ ih ⟨y, hyW⟩ hyz ⟨W', hW', hyW'⟩)
                  fun hyW ↦ False.elim (lt_asymm hyz (hle.2 z.1 z.2 y hyW' hyW)))
                fun hle ↦ ih ⟨y, hle.1 hyW'⟩ hyz ⟨W', hW', hyW'⟩)
        exact hind ⟨x, hxW⟩ ⟨W, hW, hxW⟩⟩
      ⟨U, hU_chain, isWellOrder_of_isChain_wf_of_em hEM hU_chain hU_wf⟩
    le_cSup := fun 𝒞 W hW ↦ ⟨fun _ hx ↦ ⟨W, hW, hx⟩, fun x hx y hyU hyW ↦ by
      obtain ⟨W', hW', hyW'⟩ := hyU
      exact (chain_total_of_em le_refl hEM 𝒞.isChain' hW hW').elim
        (fun hle ↦ hle.2 x hx y hyW' hyW) fun hle ↦ False.elim (hyW (hle.1 hyW'))⟩
    cSup_le := fun _ _ hV ↦
      ⟨fun _ hxU ↦ by obtain ⟨W, hW, hxW⟩ := hxU; exact (hV W hW).1 hxW,
       fun _ hxU y hyV hyU ↦ by
        obtain ⟨W, hW, hxW⟩ := hxU; exact (hV W hW).2 _ hxW y hyV fun h ↦ hyU ⟨W, hW, h⟩⟩ }

private def woChainStep {P : Type u} [PartialOrder P]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (W : WOChain P) (S : Set P)
    (hStrict : ∀ x ∈ S, ∀ y ∈ W.carrier, y < x) (hSub : S.Subsingleton) : WOChain P :=
  let U : Set P := {x : P | x ∈ W.carrier ∨ x ∈ S}
  have hU_chain : IsChain (· ≤ ·) U := fun a ha b hb hne ↦
    ha.elim (fun haW ↦ hb.elim (fun hbW ↦ W.isChain' haW hbW hne)
      fun hbS ↦ Or.inl (le_of_lt (hStrict b hbS a haW))) fun haS ↦ hb.elim
      (fun hbW ↦ Or.inr (le_of_lt (hStrict a haS b hbW)))
      fun hbS ↦ False.elim (hne (hSub haS hbS))
  have hU_wf : WellFounded (Subrel (· < ·) (· ∈ U)) := by
    have haccW : ∀ (z : ↥W.carrier) (hzU : z.1 ∈ U),
        Acc (Subrel (· < ·) (· ∈ U)) ⟨z.1, hzU⟩ := fun z ↦
      @WellFounded.induction _ _ W.isWellOrder'.wf
        (fun z ↦ ∀ hzU : z.1 ∈ U, Acc (Subrel (· < ·) (· ∈ U)) ⟨z.1, hzU⟩) z
        (fun z ih _ ↦ Acc.intro _ fun ⟨y, hyU⟩ hyz ↦ hyU.elim
          (fun hyW ↦ ih ⟨y, hyW⟩ hyz (Or.inl hyW))
          fun hyS ↦ False.elim (lt_asymm hyz (hStrict y hyS z.1 z.2)))
    exact ⟨fun ⟨x, hxU⟩ ↦ hxU.elim (fun hxW ↦ haccW ⟨x, hxW⟩ (Or.inl hxW)) fun hxS ↦
      Acc.intro _ fun ⟨y, hyU⟩ hyx ↦ hyU.elim (fun hyW ↦ haccW ⟨y, hyW⟩ (Or.inl hyW))
        fun hyS ↦ False.elim (lt_irrefl x ((hSub hyS hxS) ▸ hyx))⟩
  ⟨U, hU_chain, isWellOrder_of_isChain_wf_of_em hEM hU_chain hU_wf⟩

private theorem woChainEndExt_step {P : Type u} [PartialOrder P]
    (hEM : ∀ p : Prop, p ∨ ¬ p) (W : WOChain P) (S : Set P)
    (hStrict : ∀ x ∈ S, ∀ y ∈ W.carrier, y < x) (hSub : S.Subsingleton) :
    woChainEndExt W (woChainStep hEM W S hStrict hSub) :=
  ⟨fun _ ↦ Or.inl, fun x hx _ hy hyW ↦ hy.elim (fun h ↦ False.elim (hyW h)) (hStrict _ · x hx)⟩

private theorem kuratowski_of_woChain_step_of_em {P : Type u} [PartialOrder P]
    (hEM : ∀ p : Prop, p ∨ ¬ p)
    (hK : ∀ C : Set P, IsChain (· ≤ ·) C →
      IsWellOrder C (Subrel (· < ·) (· ∈ C)) → ∃ u : P, ∀ x ∈ C, x ≤ u)
    (step : WOChain P → WOChain P)
    (hstep_infl : ∀ W, woChainEndExt W (step W))
    (hstep_strict : ∀ W : WOChain P, (∃ v : P, ∀ y ∈ W.carrier, y < v) →
      ∃ x ∈ (step W).carrier, ∀ y ∈ W.carrier, y < x) :
    ∃ m : P, IsMax m := by
  let ccpo := woChainCCPO_of_em (P := P) hEM
  obtain ⟨T, -, -, -, -, hTfix, _⟩ := @bourbakiWitt_towerFixpoint_of_em (WOChain P) ccpo hEM
    ⟨∅, IsChain.empty, Subsingleton.isWellOrder _⟩ step hstep_infl
  let Wstar : WOChain P := @cSup (WOChain P) ccpo T
  obtain ⟨u, hu⟩ := hK Wstar.carrier Wstar.isChain' Wstar.isWellOrder'
  refine ⟨u, fun v huv ↦ (hEM (u = v)).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ False.elim ?_⟩
  obtain ⟨x, hxstep, hxstrict⟩ :=
    hstep_strict Wstar ⟨v, fun y hy ↦ lt_of_le_of_lt (hu y hy) (lt_of_le_of_ne huv hne)⟩
  exact lt_irrefl x (hxstrict x ((congrArg WOChain.carrier hTfix) ▸ hxstep))

/-- Proof of Kuratowski's Well-Ordered Chain Principle from the Teichmüller–Tukey Principle,
constructing a maximal choice relation on well-ordered chains and iterating Bourbaki–Witt. -/
theorem kuratowski_of_teichmullerTukey (hTT : TeichmullerTukeyPrinciple.{u}) :
    KuratowskiWellOrderedChainPrinciple.{u} := by
  intro P _ hK
  let StrictUB (W : WOChain P) : Set P := {x : P | ∀ y ∈ W.carrier, y < x}
  let F : Set (Set (WOChain P × P)) :=
    {g | (∀ p ∈ g, p.2 ∈ StrictUB p.1) ∧ ∀ p ∈ g, ∀ q ∈ g, p.1 = q.1 → p.2 = q.2}
  have hF : Order.IsOfFiniteCharacter F :=
    isOfFiniteCharacter_unary_and_pairwise
      (fun (p : WOChain P × P) ↦ p.2 ∈ StrictUB p.1)
      (fun (p q : WOChain P × P) ↦ p.1 = q.1 → p.2 = q.2)
  obtain ⟨Γ, -, hΓF, hΓmax⟩ := hTT (WOChain P × P) F hF ∅
    ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  let step : WOChain P → WOChain P := fun W ↦ woChainStep Classical.em W {x : P | (W, x) ∈ Γ}
    (fun x hx y hy ↦ hΓF.1 (W, x) hx y hy) (fun _ hx _ hy ↦ hΓF.2 _ hx _ hy rfl)
  refine kuratowski_of_woChain_step_of_em Classical.em hK step
    (fun W ↦ woChainEndExt_step Classical.em W {x : P | (W, x) ∈ Γ} _ _) fun W ⟨x₀, hx₀⟩ ↦ ?_
  rcases Classical.em (∃ x, (W, x) ∈ Γ) with ⟨x, hxΓ⟩ | hno
  · exact ⟨x, Or.inr hxΓ, fun y hy ↦ hΓF.1 (W, x) hxΓ y hy⟩
  · have hinsF : insert (W, x₀) Γ ∈ F :=
      ⟨fun p hp ↦ hp.elim (fun h ↦ h ▸ hx₀) (hΓF.1 p), fun p hp q hq hpq ↦ by
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · rfl
        · rcases q with ⟨W', y⟩; dsimp only at hpq; subst hpq; exact False.elim (hno ⟨y, hq⟩)
        · rcases p with ⟨W', x⟩; dsimp only at hpq; subst hpq; exact False.elim (hno ⟨x, hp⟩)
        · exact hΓF.2 p hp q hq hpq⟩
    exact False.elim (hno ⟨x₀, hΓmax hinsF (Set.subset_insert _ _) (mem_insert _ _)⟩)

/-- Zorn's Principle from Kuratowski's Well-Ordered Chain Principle. -/
theorem zorn_of_kuratowski (hK : KuratowskiWellOrderedChainPrinciple.{u}) : ZornPrinciple.{u} :=
  fun P _ hC ↦ hK P fun C hC_ch _ ↦ hC C hC_ch

private def partialWOEndExt {α : Type u} (w₁ w₂ : WellOrderSubset α) : Prop :=
  ∃ h : w₁.carrier ⊆ w₂.carrier,
    (∀ x y : ↥w₁.carrier, w₁.rel x y ↔ w₂.rel ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩) ∧
    (∀ x : ↥w₁.carrier, ∀ y : ↥w₂.carrier, w₂.rel y ⟨x.1, h x.2⟩ → y.1 ∈ w₁.carrier)

@[instance_reducible]
private def partialWOOrder (α : Type u) : PartialOrder (WellOrderSubset α) where
  le := partialWOEndExt
  le_refl w := ⟨Set.Subset.rfl, fun _ _ ↦ Iff.rfl, fun _ y _ ↦ y.2⟩
  le_trans w₁ w₂ w₃ h₁₂ h₂₃ := by
    obtain ⟨hs₁₂, hr₁₂, hi₁₂⟩ := h₁₂; obtain ⟨hs₂₃, hr₂₃, hi₂₃⟩ := h₂₃
    refine ⟨Set.Subset.trans hs₁₂ hs₂₃, fun x y ↦ (hr₁₂ x y).trans (hr₂₃ _ _), fun x y hy ↦ ?_⟩
    have hy₂ := hi₂₃ ⟨x.1, hs₁₂ x.2⟩ y hy
    exact hi₁₂ x ⟨y.1, hy₂⟩ ((hr₂₃ ⟨y.1, hy₂⟩ ⟨x.1, hs₁₂ x.2⟩).mpr hy)
  le_antisymm w₁ w₂ h₁₂ h₂₁ := by
    obtain ⟨hs₁₂, hr₁₂, _⟩ := h₁₂; obtain ⟨hs₂₁, _, _⟩ := h₂₁
    exact WellOrderSubset.ext_iff_rel (Set.Subset.antisymm hs₁₂ hs₂₁) hr₁₂

private def woChainUnion {α : Type u}
    (𝒞 : Set (WellOrderSubset α))
    (h𝒞 : ∀ w₁ ∈ 𝒞, ∀ w₂ ∈ 𝒞, partialWOEndExt w₁ w₂ ∨ partialWOEndExt w₂ w₁) :
    WellOrderSubset α :=
  let U : Set α := {x : α | ∃ w ∈ 𝒞, x ∈ w.carrier}
  let R : ↥U → ↥U → Prop := fun ⟨x, _⟩ ⟨y, _⟩ ↦
    ∃ w ∈ 𝒞, ∃ (hx : x ∈ w.carrier) (hy : y ∈ w.carrier), w.rel ⟨x, hx⟩ ⟨y, hy⟩
  have hR_tri : Std.Trichotomous R := ⟨fun ⟨x, ⟨w₁, hw₁, hx₁⟩⟩ ⟨y, ⟨w₂, hw₂, hy₂⟩⟩ hxy hyx ↦ by
    rcases h𝒞 w₁ hw₁ w₂ hw₂ with ⟨hs, _, _⟩ | ⟨hs, _, _⟩
    · exact Subtype.ext (congrArg (fun z : ↥w₂.carrier ↦ z.1)
        (w₂.rel_isWellOrder.trichotomous ⟨x, hs hx₁⟩ ⟨y, hy₂⟩
          (fun h ↦ hxy ⟨w₂, hw₂, hs hx₁, hy₂, h⟩) (fun h ↦ hyx ⟨w₂, hw₂, hy₂, hs hx₁, h⟩)))
    · exact Subtype.ext (congrArg (fun z : ↥w₁.carrier ↦ z.1)
        (w₁.rel_isWellOrder.trichotomous ⟨x, hx₁⟩ ⟨y, hs hy₂⟩
          (fun h ↦ hxy ⟨w₁, hw₁, hx₁, hs hy₂, h⟩) (fun h ↦ hyx ⟨w₁, hw₁, hs hy₂, hx₁, h⟩)))⟩
  have hR_wf : WellFounded R := ⟨fun ⟨x, ⟨w, hw, hxw⟩⟩ ↦ by
    have hind : ∀ z : ↥w.carrier, ∀ hzU : z.1 ∈ U, Acc R ⟨z.1, hzU⟩ := fun z ↦
      @WellFounded.induction _ _ w.rel_isWellOrder.wf
        (fun z ↦ ∀ hzU : z.1 ∈ U, Acc R ⟨z.1, hzU⟩) z
        (fun z ih _ ↦ Acc.intro _ fun ⟨y, hyU⟩ ⟨w', hw', hyw', hzw', hyz⟩ ↦ by
          rcases h𝒞 w hw w' hw' with ⟨_, hr, hi⟩ | ⟨hs, hr, _⟩
          · have hyw := hi z ⟨y, hyw'⟩ hyz
            exact ih ⟨y, hyw⟩ ((hr ⟨y, hyw⟩ z).mpr hyz) hyU
          · exact ih ⟨y, hs hyw'⟩ ((hr ⟨y, hyw'⟩ ⟨z.1, hzw'⟩).mp hyz) hyU)
    exact hind ⟨x, hxw⟩ ⟨w, hw, hxw⟩⟩
  { carrier := U
    relSet := {p : α × α | ∃ (hx : p.1 ∈ U) (hy : p.2 ∈ U), R ⟨p.1, hx⟩ ⟨p.2, hy⟩}
    subset_prod := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    isWellOrder :=
      { trichotomous := fun x y hxy hyx ↦ hR_tri.trichotomous x y
          (fun h ↦ hxy ⟨x.2, y.2, h⟩) (fun h ↦ hyx ⟨y.2, x.2, h⟩)
        wf := ⟨fun x ↦ by
          induction x using hR_wf.induction with
          | h x ih => exact Acc.intro x fun y hy ↦ ih y hy.2.2⟩ } }

private def woAdjoinTop {α : Type u} (w : WellOrderSubset α) {a : α} (hna : a ∉ w.carrier) :
    WellOrderSubset α :=
  let s' : Set α := {x : α | x = a ∨ x ∈ w.carrier}
  let r' : ↥s' → ↥s' → Prop := fun ⟨x, _⟩ ⟨y, _⟩ ↦
    (∃ (hx : x ∈ w.carrier) (hy : y ∈ w.carrier), w.rel ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (x ∈ w.carrier ∧ y = a)
  have hr'_tri : Std.Trichotomous r' := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy hyx ↦ by
    rcases hx with rfl | hx <;> rcases hy with rfl | hy <;>
      first | rfl | exact False.elim (hyx (Or.inr ⟨hy, rfl⟩)) |
        exact False.elim (hxy (Or.inr ⟨hx, rfl⟩)) |
        exact Subtype.ext (congrArg (fun z : ↥w.carrier ↦ z.1)
          (w.rel_isWellOrder.trichotomous ⟨x, hx⟩ ⟨y, hy⟩
            (fun h ↦ hxy (Or.inl ⟨hx, hy, h⟩)) (fun h ↦ hyx (Or.inl ⟨hy, hx, h⟩))))⟩
  have hacc_w : ∀ (z : ↥w.carrier) (hz' : z.1 ∈ s'), Acc r' ⟨z.1, hz'⟩ := fun z ↦
    @WellFounded.induction _ _ w.rel_isWellOrder.wf
      (fun z ↦ ∀ hz' : z.1 ∈ s', Acc r' ⟨z.1, hz'⟩) z
      (fun z ih _ ↦ Acc.intro _ fun ⟨y, _⟩ h ↦ h.elim
        (fun ⟨hyw, _, hyz⟩ ↦ ih ⟨y, hyw⟩ hyz (Or.inr hyw))
        fun ⟨_, hza⟩ ↦ False.elim (hna (hza ▸ z.2)))
  have hr'_wf : WellFounded r' := ⟨fun ⟨x, hx'⟩ ↦ by
    rcases hx' with rfl | hx
    · exact Acc.intro _ fun ⟨y, _⟩ h ↦ h.elim (fun ⟨_, ha_mem, _⟩ ↦ False.elim (hna ha_mem))
        fun ⟨hy, _⟩ ↦ hacc_w ⟨y, hy⟩ (Or.inr hy)
    · exact hacc_w ⟨x, hx⟩ (Or.inr hx)⟩
  { carrier := s'
    relSet := {p : α × α | ∃ (hx : p.1 ∈ s') (hy : p.2 ∈ s'), r' ⟨p.1, hx⟩ ⟨p.2, hy⟩}
    subset_prod := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    isWellOrder :=
      { trichotomous := fun x y hxy hyx ↦ hr'_tri.trichotomous x y
          (fun h ↦ hxy ⟨x.2, y.2, h⟩) (fun h ↦ hyx ⟨y.2, x.2, h⟩)
        wf := ⟨fun x ↦ by
          induction x using hr'_wf.induction with
          | h x ih => exact Acc.intro x fun y hy ↦ ih y hy.2.2⟩ } }

/-- Choice-free proof of Zermelo's Well-Ordering Principle from Zorn's Principle. -/
theorem wellOrdering_of_zorn_of_em (hEM : ∀ p : Prop, p ∨ ¬ p)
    (hZorn : ZornPrinciple.{u}) : ZermeloWellOrderingPrinciple.{u} := by
  intro α; let := partialWOOrder α
  -- Step 1: Apply Zorn's principle to end-extensions of well-ordered subsets of `α`.
  obtain ⟨m, hm_max⟩ := hZorn (WellOrderSubset α) fun 𝒞 h𝒞 ↦ by
    have htot : ∀ w₁ ∈ 𝒞, ∀ w₂ ∈ 𝒞, partialWOEndExt w₁ w₂ ∨ partialWOEndExt w₂ w₁ :=
      fun w₁ hw₁ w₂ hw₂ ↦ chain_total_of_em (le_refl (α := WellOrderSubset α)) hEM h𝒞 hw₁ hw₂
    refine ⟨woChainUnion 𝒞 htot, fun w hw ↦
      ⟨fun _ hx ↦ ⟨w, hw, hx⟩, fun x y ↦ ⟨fun h ↦ ⟨⟨w, hw, x.2⟩, ⟨w, hw, y.2⟩, w, hw, x.2, y.2, h⟩,
        ?_⟩, ?_⟩⟩
    · rintro ⟨_, _, w', hw', hxw', hyw', h⟩
      rcases htot w hw w' hw' with hle | hle
      · exact (hle.2.1 x y).mpr h
      · exact (hle.2.1 ⟨x.1, hxw'⟩ ⟨y.1, hyw'⟩).mp h
    · rintro x ⟨y, _⟩ ⟨_, _, w', hw', hyw', _, hyx⟩
      rcases htot w hw w' hw' with hle | hle
      · exact hle.2.2 x ⟨y, hyw'⟩ hyx
      · exact hle.1 hyw'
  -- Step 2: By maximality, `m` must cover all of `α` (otherwise adjoin a missing top element).
  have hm_univ : ∀ a : α, a ∈ m.carrier := fun a ↦ (hEM (a ∈ m.carrier)).elim id fun hna ↦ by
    have hm_le : m ≤ woAdjoinTop m hna :=
      ⟨fun _ ↦ Or.inr,
       fun x y ↦ ⟨fun h ↦ ⟨Or.inr x.2, Or.inr y.2, Or.inl ⟨x.2, y.2, h⟩⟩, fun h ↦ h.2.2.elim
         (fun ⟨_, _, h1⟩ ↦ h1) fun ⟨_, hya⟩ ↦ False.elim (hna (hya ▸ y.2))⟩,
       fun _ ⟨_, _⟩ h ↦ h.2.2.elim (fun ⟨hy, _, _⟩ ↦ hy) fun ⟨hy, _⟩ ↦ hy⟩
    exact False.elim (hna ((hm_max hm_le).1 (Or.inl rfl)))
  let e : α ≃ ↥m.carrier := ⟨fun a ↦ ⟨a, hm_univ a⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have := m.rel_isWellOrder; exact ⟨m.rel.onFun e, e.injective.isWellOrder m.rel⟩

/-- Zermelo's Well-Ordering Principle from Zorn's Principle. -/
theorem wellOrdering_of_zorn (hZorn : ZornPrinciple.{u}) : ZermeloWellOrderingPrinciple.{u} :=
  wellOrdering_of_zorn_of_em Classical.em hZorn

/-- Axiom of Choice from the Teichmüller–Tukey Principle via maximal partial choice graphs. -/
theorem axiomOfChoice_of_teichmullerTukey (hTT : TeichmullerTukeyPrinciple.{u}) :
    AxiomOfChoicePrinciple.{u} := by
  intro ι α hne
  let F : Set (Set (Σ i : ι, α i)) := {g | ∀ p ∈ g, ∀ q ∈ g, p = q ∨ p.1 ≠ q.1}
  have hF : Order.IsOfFiniteCharacter F :=
    isOfFiniteCharacter_pairwise fun (p q : Σ i : ι, α i) ↦ p = q ∨ p.1 ≠ q.1
  obtain ⟨m, -, hmF, hm_max⟩ :=
    hTT (Σ i : ι, α i) F hF ∅ fun _ h ↦ False.elim h
  refine ⟨fun i ↦ Classical.choose (show ∃ x : α i, ⟨i, x⟩ ∈ m from by
    by_contra hno; obtain ⟨x₀⟩ := hne i
    have hins : insert ⟨i, x₀⟩ m ∈ F := fun p hp q hq ↦ by
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact Or.inl rfl
      · rcases q with ⟨j, y⟩
        exact Or.inr fun h ↦ by dsimp only at h; subst h; exact hno ⟨y, hq⟩
      · rcases p with ⟨j, x⟩
        exact Or.inr fun h ↦ by dsimp only at h; subst h; exact hno ⟨x, hp⟩
      · exact hmF p hp q hq
    exact hno ⟨x₀, hm_max hins (subset_insert _ _) (mem_insert _ _)⟩)⟩

/-- Axiom of Choice from Zermelo's Well-Ordering Principle by picking the least element of each
fiber under a well-order on `Σ i, α i`. -/
theorem axiomOfChoice_of_wellOrdering (hWO : ZermeloWellOrderingPrinciple.{u}) :
    AxiomOfChoicePrinciple.{u} := by
  intro ι α hne; obtain ⟨r, hr⟩ := hWO (Σ i : ι, α i)
  exact ⟨fun i ↦ Classical.choose (show ∃ x : α i, ∀ y : α i, ¬ r ⟨i, y⟩ ⟨i, x⟩ from by
    obtain ⟨x₀⟩ := hne i
    obtain ⟨⟨j, x⟩, hp, hmin⟩ := hr.wf.has_min {p : Σ k, α k | p.1 = i} ⟨⟨i, x₀⟩, rfl⟩
    cases hp; exact ⟨x, fun y hy ↦ hmin ⟨j, y⟩ rfl hy⟩)⟩

/-- Cardinal comparability from Zermelo's Well-Ordering Principle via initial-segment
trichotomy of well-orders. -/
theorem cardinalComparability_of_wellOrdering (hWO : ZermeloWellOrderingPrinciple.{u}) :
    CardinalComparabilityPrinciple.{u} := by
  intro α β; obtain ⟨r, _⟩ := hWO α; obtain ⟨s, _⟩ := hWO β
  exact (InitialSeg.total r s).elim (fun f ↦ Or.inl ⟨f.toRelEmbedding.toEmbedding⟩)
    fun g ↦ Or.inr ⟨g.toRelEmbedding.toEmbedding⟩

/-- **Friedrich Hartogs's Theorem**: Cardinal comparability implies Zermelo's Well-Ordering
Principle by comparing every `α : Type u` with its Hartogs type `HartogsType α`. -/
theorem wellOrdering_of_cardinalComparability (hCC : CardinalComparabilityPrinciple.{u}) :
    ZermeloWellOrderingPrinciple.{u} := fun α ↦
  (hCC α (HartogsType α)).elim
    (fun hle ↦ let ⟨f⟩ := (Cardinal.le_def α (HartogsType α)).mp hle
      ⟨(· < · : HartogsType α → HartogsType α → Prop).onFun f, f.injective.isWellOrder _⟩)
    fun hge ↦ False.elim (not_nonempty_embedding_hartogsType α
      ((Cardinal.le_def (HartogsType α) α).mp hge))

/-- **Kneser's Proof of Zorn's Lemma**: Applying the Bourbaki–Witt tower theorem directly to
the chain-complete partial order `{C : Set P // IsChain (· ≤ ·) C}` ordered by `⊆`. -/
theorem zorn_of_axiomOfChoice_via_bourbakiWitt (hAC : AxiomOfChoicePrinciple.{u}) :
    ZornPrinciple.{u} := by
  classical
  intro P _ hC
  let ChainPoset := {C : Set P // IsChain (· ≤ ·) C}
  let ccpo : ChainCompletePartialOrder ChainPoset :=
    { cSup := fun 𝒞 ↦ ⟨⋃ C ∈ (𝒞 : Set ChainPoset), C.1, fun x hx y hy hne ↦ by
        obtain ⟨C₁, hC₁, hx₁⟩ := mem_iUnion₂.mp hx; obtain ⟨C₂, hC₂, hy₂⟩ := mem_iUnion₂.mp hy
        exact (𝒞.isChain'.total hC₁ hC₂).elim (fun h ↦ C₂.2 (h hx₁) hy₂ hne)
          fun h ↦ C₁.2 hx₁ (h hy₂) hne⟩
      le_cSup := fun _ C hC _ ha ↦ mem_iUnion₂.mpr ⟨C, hC, ha⟩
      cSup_le := fun _ _ hD _ ha ↦ let ⟨C, hC, haC⟩ := mem_iUnion₂.mp ha; hD C hC haC }
  let StrictUB (C : ChainPoset) : Set P := {x : P | ∀ y ∈ C.1, y < x}
  obtain ⟨g⟩ := hAC {C : ChainPoset // (StrictUB C).Nonempty} (fun C ↦ ↥(StrictUB C.1))
    fun C ↦ let ⟨x, hx⟩ := C.2; ⟨⟨x, hx⟩⟩
  let step : ChainPoset → ChainPoset := fun C ↦ if h : (StrictUB C).Nonempty then
    ⟨insert (g ⟨C, h⟩).1 C.1, C.2.insert fun y hy _ ↦ Or.inr (le_of_lt ((g ⟨C, h⟩).2 y hy))⟩
    else C
  obtain ⟨T, -, -, -, -, hTfix, _⟩ :=
    @bourbakiWitt_towerFixpoint ChainPoset ccpo ⟨∅, IsChain.empty⟩ step
      fun C ↦ by dsimp only [step]; split_ifs <;> [exact subset_insert _ _; exact le_rfl]
  let M : ChainPoset := @cSup ChainPoset ccpo T
  obtain ⟨u, hu⟩ := hC M.1 M.2
  refine ⟨u, fun v huv ↦ by_contra fun hne ↦ ?_⟩
  let h : (StrictUB M).Nonempty := ⟨v, fun y hy ↦ lt_of_le_of_lt (hu y hy)
    (lt_of_le_of_ne huv fun h ↦ hne (le_of_eq h.symm))⟩
  exact lt_irrefl _ ((g ⟨M, h⟩).2 _ ((congrArg Subtype.val hTfix) ▸
    (by dsimp only [step]; split_ifs; exact mem_insert _ _ : (g ⟨M, h⟩).1 ∈ (step M).1)))

/-- Kneser-style proof of Kuratowski's Well-Ordered Chain Principle from the Axiom of Choice
via the Bourbaki–Witt tower theorem on well-ordered chains ordered by end-extension. -/
theorem kuratowski_of_axiomOfChoice_via_bourbakiWitt (hAC : AxiomOfChoicePrinciple.{u}) :
    KuratowskiWellOrderedChainPrinciple.{u} := by
  classical
  intro P _ hK
  let StrictUB (W : WOChain P) : Set P := {x : P | ∀ y ∈ W.carrier, y < x}
  obtain ⟨g⟩ := hAC {W : WOChain P // (StrictUB W).Nonempty} (fun W ↦ ↥(StrictUB W.1))
    fun W ↦ let ⟨x, hx⟩ := W.2; ⟨⟨x, hx⟩⟩
  let step : WOChain P → WOChain P := fun W ↦ if h : (StrictUB W).Nonempty then
    woChainStep Classical.em W {(g ⟨W, h⟩).1}
      (fun x hx y hy ↦ (eq_of_mem_singleton hx) ▸ (g ⟨W, h⟩).2 y hy) subsingleton_singleton else W
  refine kuratowski_of_woChain_step_of_em Classical.em hK step (fun W ↦ by
    dsimp only [step]; split_ifs with h
    · exact woChainEndExt_step Classical.em W {(g ⟨W, h⟩).1} _ _
    · exact ⟨Set.Subset.rfl, fun _ _ _ hy hny ↦ False.elim (hny hy)⟩) fun W h ↦ ?_
  have hne : (StrictUB W).Nonempty := h
  refine ⟨(g ⟨W, hne⟩).1, ?_, (g ⟨W, hne⟩).2⟩
  dsimp only [step]
  split_ifs
  exact Or.inr rfl

/-! ### Headline Equivalence Theorems and Concrete Witnesses -/

/-- **Hartogs's Theorem and Cardinal Comparability Equivalence**. -/
theorem hartogsNumber_injectsNot_comparabilityEquivAC :
    (∀ α : Type u, ¬ Nonempty (HartogsType α ↪ α) ∧
      ∀ {β : Type u} (r : β → β → Prop) [IsWellOrder β r],
        Nonempty (β ↪ α) → Ordinal.type r < hartogsOrdinal α) ∧
    List.TFAE [CardinalComparabilityPrinciple.{u},
      ZermeloWellOrderingPrinciple.{u}, AxiomOfChoicePrinciple.{u}] := by
  refine ⟨fun α ↦ ⟨not_nonempty_embedding_hartogsType α, fun {β} r _ h ↦
    ordinal_type_lt_hartogsOrdinal r h⟩, ?_⟩
  tfae_have 1 → 2 := wellOrdering_of_cardinalComparability
  tfae_have 2 → 3 := axiomOfChoice_of_wellOrdering
  tfae_have 3 → 2 := fun h ↦ wellOrdering_of_zorn (zorn_of_axiomOfChoice_via_bourbakiWitt h)
  tfae_have 2 → 1 := cardinalComparability_of_wellOrdering; tfae_finish

/-- **Equivalence Circle for Choice Principles**: all 7 principles are pairwise equivalent in
every universe `u`. -/
theorem zornHausdorffTukeyKuratowski_circleEquivalence :
    List.TFAE [ZornPrinciple.{u}, HausdorffMaximalPrinciple.{u}, TeichmullerTukeyPrinciple.{u},
      KuratowskiWellOrderedChainPrinciple.{u}, ZermeloWellOrderingPrinciple.{u},
      AxiomOfChoicePrinciple.{u}, CardinalComparabilityPrinciple.{u}] := by
  tfae_have 1 → 2 := hausdorffMaximal_of_zorn
  tfae_have 2 → 3 := teichmullerTukey_of_hausdorffMaximal
  tfae_have 3 → 4 := kuratowski_of_teichmullerTukey; tfae_have 4 → 1 := zorn_of_kuratowski
  tfae_have 1 → 5 := wellOrdering_of_zorn; tfae_have 5 → 6 := axiomOfChoice_of_wellOrdering
  tfae_have 6 → 1 := zorn_of_axiomOfChoice_via_bourbakiWitt
  tfae_have 5 → 7 := cardinalComparability_of_wellOrdering
  tfae_have 7 → 5 := wellOrdering_of_cardinalComparability
  tfae_finish

/-- Evaluation of Hartogs's ordinal on a unit type: `hartogsOrdinal PUnit = 2`. -/
theorem hartogsOrdinal_punit_eq_two : hartogsOrdinal PUnit.{u + 1} = 2 := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) ?_
  · obtain ⟨f⟩ := (lt_hartogsOrdinal_iff_nonempty_embedding (2 : Ordinal.{u})).mp h
    have hle : Cardinal.mk ((2 : Ordinal.{u}).ToType) ≤ Cardinal.mk PUnit.{u + 1} := ⟨f⟩
    rw [Cardinal.mk_toType, Ordinal.card_ofNat, Cardinal.mk_eq_one] at hle
    exact absurd hle (by simp)
  · simpa only [Order.succ_eq_add_one, one_add_one_eq_two] using Order.succ_le_of_lt
      (show (1 : Ordinal.{u}) < hartogsOrdinal PUnit.{u + 1} from by
        simpa [Ordinal.type_pUnit] using
          ordinal_type_lt_hartogsOrdinal (@emptyRelation PUnit.{u + 1})
            ⟨Function.Embedding.refl _⟩)

/-- Infinite lower bound on Hartogs's ordinal of `ℕ`: `ω < hartogsOrdinal ℕ`. -/
theorem omega0_lt_hartogsOrdinal_nat : (Ordinal.omega0 : Ordinal.{0}) < hartogsOrdinal ℕ := by
  simpa only [Ordinal.type_nat_lt] using
    ordinal_type_lt_hartogsOrdinal (· < · : ℕ → ℕ → Prop) ⟨Function.Embedding.refl ℕ⟩

-- Non-vacuity check for `Order.IsOfFiniteCharacter`: subsingletons of `ℕ` form a finite
-- character family with infinitely many maximal elements `{n}`.
example :
    Order.IsOfFiniteCharacter {s : Set ℕ | s.Subsingleton} ∧
      ∀ n : ℕ, Maximal (· ∈ {s : Set ℕ | s.Subsingleton}) {n} :=
  ⟨fun _ ↦ ⟨fun hs _ ht _ _ ha _ hb ↦ hs (ht ha) (ht hb), fun h x hx y hy ↦
    h {x, y} (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
      ((finite_singleton y).insert x) (mem_insert x {y}) (mem_insert_of_mem x rfl)⟩,
   fun _ ↦ ⟨subsingleton_singleton, fun _ ht hnt _ hx ↦ mem_singleton_iff.mpr (ht hx (hnt rfl))⟩⟩

-- Non-vacuity check for Zorn's principle and Hausdorff's maximal principle on proper subsets of
-- `Fin 3`.
example :
    let P := {s : Set (Fin 3) // s ≠ Set.univ}
    (∀ C : Set P, IsChain (· ≤ ·) C → ∃ u : P, ∀ x ∈ C, x ≤ u) ∧ ∃ M : Set P,
      ({(⟨{0}, fun h ↦ absurd (h ▸ mem_univ (1 : Fin 3)) (by decide)⟩ : P)} : Set P) ⊆ M ∧
      IsMaxChain (· ≤ ·) M := by
  intro P; let xbot : P := ⟨∅, empty_ne_univ⟩
  let x0 : P := ⟨{0}, fun h ↦ absurd (h ▸ mem_univ (1 : Fin 3)) (by decide)⟩
  let x1 : P := ⟨{0, 1}, fun h ↦ absurd (h ▸ mem_univ (2 : Fin 3)) (by decide)⟩
  refine ⟨fun C hC ↦ ?_, {xbot, x0, x1}, fun _ hy ↦
    (mem_singleton_iff.mp hy) ▸ Or.inr (Or.inl rfl), ?_,
    fun T hT hMT ↦ subset_antisymm hMT fun t htT ↦ ?_⟩
  · by_cases hne : C.Nonempty
    · have hch : IsChain (· ⊆ ·) (Subtype.val '' C) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _; exact hC.total hx hy
      obtain ⟨_, ⟨t, _, rfl⟩, hsu⟩ := finite_subset_of_chain_union_of_em Classical.em
        (hne.image Subtype.val) hch (Set.toFinite (⋃ x ∈ C, x.1))
        fun _ ha ↦ let ⟨x, hx, hax⟩ := mem_iUnion₂.mp ha; ⟨x.1, ⟨x, hx, rfl⟩, hax⟩
      exact ⟨t, fun x hx _ ha ↦ hsu (mem_iUnion₂.mpr ⟨x, hx, ha⟩)⟩
    · exact ⟨xbot, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;>
      first | exact False.elim (hab rfl) | exact Or.inl (empty_subset _) |
        exact Or.inr (empty_subset _) |
        exact Or.inl (fun _ hz ↦ (mem_singleton_iff.mp hz) ▸ Or.inl rfl) |
        exact Or.inr (fun _ hz ↦ (mem_singleton_iff.mp hz) ▸ Or.inl rfl)
  · rcases hT.total htT (hMT (Or.inr (Or.inl rfl))) with hle0 | hge0
    · by_cases h0 : (0 : Fin 3) ∈ t.1
      · exact Or.inr (Or.inl (Subtype.ext (subset_antisymm hle0 (singleton_subset_iff.mpr h0))))
      · exact Or.inl (Subtype.ext (eq_empty_iff_forall_notMem.mpr fun _ hz ↦
          h0 (mem_singleton_iff.mp (hle0 hz) ▸ hz)))
    · rcases hT.total htT (hMT (Or.inr (Or.inr rfl))) with hle1 | hge1
      · by_cases h1 : (1 : Fin 3) ∈ t.1
        · exact Or.inr (Or.inr (Subtype.ext (subset_antisymm hle1
            (insert_subset_iff.mpr ⟨hge0 rfl, singleton_subset_iff.mpr h1⟩))))
        · exact Or.inr (Or.inl (Subtype.ext (subset_antisymm (fun _ hz ↦ (hle1 hz).elim id
            fun hz1 ↦ False.elim (h1 (mem_singleton_iff.mp hz1 ▸ hz))) hge0)))
      · have h2 : (2 : Fin 3) ∉ t.1 := fun h2 ↦ t.2 (eq_univ_iff_forall.mpr fun
          | ⟨0, _⟩ => hge1 (Or.inl rfl) | ⟨1, _⟩ => hge1 (Or.inr rfl) | ⟨2, _⟩ => h2)
        exact Or.inr (Or.inr (Subtype.ext (subset_antisymm (fun
          | ⟨0, _⟩, _ => Or.inl rfl | ⟨1, _⟩, _ => Or.inr rfl
          | ⟨2, _⟩, hz => False.elim (h2 hz)) hge1)))

end PaperLib.Order.Zorn.BourbakiWittHartogs
