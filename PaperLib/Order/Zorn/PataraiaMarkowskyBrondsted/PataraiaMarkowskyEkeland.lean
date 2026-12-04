module

public import PaperLib.Order.FixedPoint.BourbakiWittPataraia
public import Mathlib.Order.TeichmullerTukey
public import TauCeti.Topology.MetricSpace.Ekeland

import PaperLib.Order.BrezisBrowder.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Teichmüller–Tukey, Constructive Pataraia, Iwamura–Markowsky, and Brøndsted–Ekeland Principles

This module unifies four pillars of order-theoretic and variational fixed-point theory:

1. **Teichmüller–Tukey Finite-Character Maximal Principle**: API (`isOfFiniteCharacter_def`,
   `isOfFiniteCharacter_iff`) and closure stability for `Order.IsOfFiniteCharacter` (arbitrary
   intersections, finite unions, nonempty directed and chain unions, `finiteCharacterClosure`, and
   `isOfFiniteCharacter_iff_isFiniteCharacterClosure`),
   equivalences linking finite-character families to chain completeness and directed completeness of
   `{s : Set α // s ∈ F}` plus an explicit `CompletePartialOrder` structure when `∅ ∈ F`,
   `teichmullerTukey_finiteCharacter_chainComplete`, and Hausdorff's maximality principle.
2. **Choice-Free Constructive Pataraia Theorem & Iwamura–Markowsky Bridges**: On any
   `[CompletePartialOrder P]`, we define the explicit choice-free greatest monotone inflationary
   endomap `pataraiaConstructiveGreatestInflationary P` and the explicit choice-free least
   fixed-point operator `pataraiaConstructiveLfp : (P →o P) →o P` without `Classical.choice` or
   `.choose`, proving `pataraia_constructiveDCPO_monotoneFixedPoint`, Pataraia fixed-point
   induction, the rolling rule, and agreement with
   `PaperLib.Order.FixedPoint.pataraiaLfp` and `OrderHom.lfp`.
   We also establish `markowsky_chainComplete_iff_directedComplete`, the
   chain-complete fixed-point criterion above `a ≤ f a`, countable finite-directed-set
   exhaustion, `iwamura_directedOn_decomposition`, and `exists_chainComplete_directed_lub`.
3. **Brøndsted Order Principle, Bishop–Phelps Order, Ekeland & Caristi**: We define
   `bishopPhelpsRel`, `bishopPhelpsPartialOrder`, and `BishopPhelpsPoint`, prove Brøndsted's
   general metric-order maximal element theorem `brondsted_order_maximalElement`, deduce
   `ekeland_variationalPrinciple_bishopPhelpsOrder`, `caristi_fixedPoint_of_bishopPhelpsOrder`, and
   the two-parameter rescaled Ekeland theorem, and bridge to
   `LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist`.
4. **Examples and Sharpness**: Choice-free Pataraia example on `Set ℕ`, divisibility chain
   example for Teichmüller–Tukey, positive Bishop–Phelps example `x ↦ x ^ 2` on `ℝ`, and
   counterexamples showing sharpness for `ε = 0` and incomplete `Set.Ioo (0 : ℝ) 1`.

All results use standard Lean axioms (and the `CompletePartialOrder` Pataraia operator and its
least fixed-point theorem are completely choice-free).
-/

public section

namespace Order.PataraiaAntimatroidSikorski

open Cardinal Function Set

universe u

/-! ### Section 1: Teichmüller–Tukey Finite-Character Maximal Principle -/

section TeichmullerTukey

/-- Definitional unfolding of `Order.IsOfFiniteCharacter`. -/
theorem isOfFiniteCharacter_def {α : Type*} (F : Set (Set α)) :
    Order.IsOfFiniteCharacter F = (∀ x, x ∈ F ↔ ∀ y ⊆ x, y.Finite → y ∈ F) := by rfl

/-- Characterization of `Order.IsOfFiniteCharacter`. -/
theorem isOfFiniteCharacter_iff {α : Type*} {F : Set (Set α)} :
    Order.IsOfFiniteCharacter F ↔ ∀ x, x ∈ F ↔ ∀ y ⊆ x, y.Finite → y ∈ F := by rfl

/-- A family of sets `F` satisfies `IsFiniteCharacterClosure F` if it is downward-closed under
subset inclusion and closed under unions of nonempty upward-directed subfamilies. -/
def IsFiniteCharacterClosure {α : Type*} (F : Set (Set α)) : Prop :=
  (∀ ⦃x y : Set α⦄, x ∈ F → y ⊆ x → y ∈ F) ∧
    (∀ ⦃C : Set (Set α)⦄, C ⊆ F → C.Nonempty → DirectedOn (· ⊆ ·) C → ⋃₀ C ∈ F)

/-- Definitional unfolding of `IsFiniteCharacterClosure`. -/
theorem isFiniteCharacterClosure_def {α : Type*} (F : Set (Set α)) :
    IsFiniteCharacterClosure F =
      ((∀ ⦃x y : Set α⦄, x ∈ F → y ⊆ x → y ∈ F) ∧
        (∀ ⦃C : Set (Set α)⦄, C ⊆ F → C.Nonempty → DirectedOn (· ⊆ ·) C → ⋃₀ C ∈ F)) := by rfl

/-- Characterization of `IsFiniteCharacterClosure`. -/
theorem isFiniteCharacterClosure_iff {α : Type*} {F : Set (Set α)} :
    IsFiniteCharacterClosure F ↔
      (∀ ⦃x y : Set α⦄, x ∈ F → y ⊆ x → y ∈ F) ∧
        (∀ ⦃C : Set (Set α)⦄, C ⊆ F → C.Nonempty → DirectedOn (· ⊆ ·) C → ⋃₀ C ∈ F) := by rfl

/-- Any family of finite character is downward-closed under subset inclusion. -/
theorem isOfFiniteCharacter_subset_mem {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) {x y : Set α} (hx : x ∈ F) (hy : y ⊆ x) : y ∈ F :=
  (hF y).mpr fun _ hzy hzfin ↦ (hF x).mp hx _ (hzy.trans hy) hzfin

/-- Any nonempty family of finite character contains the empty set. -/
theorem isOfFiniteCharacter_empty_mem {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) (hFne : F.Nonempty) : ∅ ∈ F :=
  let ⟨_, hx⟩ := hFne; isOfFiniteCharacter_subset_mem hF hx (empty_subset _)

/-- Every nonempty directed union of members of a finite-character family belongs to the family. -/
theorem isOfFiniteCharacter_directedOn_sUnion_mem {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) {C : Set (Set α)} (hCF : C ⊆ F) (hCne : C.Nonempty)
    (hCdir : DirectedOn (· ⊆ ·) C) : ⋃₀ C ∈ F :=
  (hF (⋃₀ C)).mpr fun _ hs sfin ↦
    let ⟨_, htC, hst⟩ := hCdir.exists_mem_subset_of_finite_of_subset_sUnion hCne sfin hs
    isOfFiniteCharacter_subset_mem hF (hCF htC) hst

/-- Every nonempty chain union of members of a finite-character family belongs to the family. -/
theorem isOfFiniteCharacter_chain_sUnion_mem {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) {C : Set (Set α)} (hCF : C ⊆ F) (hCne : C.Nonempty)
    (hCchain : IsChain (· ⊆ ·) C) : ⋃₀ C ∈ F :=
  isOfFiniteCharacter_directedOn_sUnion_mem hF hCF hCne hCchain.directedOn

/-- A family of sets is of finite character if and only if it is downward-closed and closed under
nonempty directed unions (`IsFiniteCharacterClosure`). -/
theorem isOfFiniteCharacter_iff_isFiniteCharacterClosure {α : Type*} {F : Set (Set α)} :
    Order.IsOfFiniteCharacter F ↔ IsFiniteCharacterClosure F := by
  refine ⟨fun hF ↦ ⟨fun _ _ hx hy ↦ isOfFiniteCharacter_subset_mem hF hx hy,
    fun _ hCF hCne hCdir ↦ isOfFiniteCharacter_directedOn_sUnion_mem hF hCF hCne hCdir⟩,
    fun ⟨hdown, hdir⟩ x ↦ ⟨fun hx y hy _ ↦ hdown hx hy, fun hfin ↦ ?_⟩⟩
  let C : Set (Set α) := {y : Set α | y ⊆ x ∧ y.Finite}
  have hEq : ⋃₀ C = x := Subset.antisymm (sUnion_subset fun _ hy ↦ hy.1)
    fun a ha ↦ mem_sUnion.mpr ⟨{a}, ⟨singleton_subset_iff.mpr ha, finite_singleton a⟩, rfl⟩
  rw [← hEq]
  exact hdir (fun y hy ↦ hfin y hy.1 hy.2) ⟨∅, empty_subset x, finite_empty⟩
    (fun y₁ hy₁ y₂ hy₂ ↦ ⟨y₁ ∪ y₂, ⟨union_subset hy₁.1 hy₂.1, hy₁.2.union hy₂.2⟩,
      subset_union_left, subset_union_right⟩)

/-- Arbitrary intersections of finite-character families have finite character. -/
theorem isOfFiniteCharacter_sInter {α : Type*} {ℱ : Set (Set (Set α))}
    (hℱ : ∀ F ∈ ℱ, Order.IsOfFiniteCharacter F) : Order.IsOfFiniteCharacter (⋂₀ ℱ) := fun x ↦
  ⟨fun hx _ hy _ F hF ↦ isOfFiniteCharacter_subset_mem (hℱ F hF) (hx F hF) hy,
    fun hfin F hF ↦ (hℱ F hF x).mpr fun y hy yfin ↦ hfin y hy yfin F hF⟩

/-- Indexed intersections of finite-character families have finite character. -/
theorem isOfFiniteCharacter_iInter {α ι : Type*} {F : ι → Set (Set α)}
    (hF : ∀ i, Order.IsOfFiniteCharacter (F i)) : Order.IsOfFiniteCharacter (⋂ i, F i) := by
  rw [← sInter_range]
  exact isOfFiniteCharacter_sInter (by rintro _ ⟨i, rfl⟩; exact hF i)

/-- Binary intersections of finite-character families have finite character. -/
theorem isOfFiniteCharacter_inter {α : Type*} {F G : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) (hG : Order.IsOfFiniteCharacter G) :
    Order.IsOfFiniteCharacter (F ∩ G) := fun x ↦
  ⟨fun hx _ hy _ ↦
      ⟨isOfFiniteCharacter_subset_mem hF hx.1 hy, isOfFiniteCharacter_subset_mem hG hx.2 hy⟩,
    fun hfin ↦ ⟨(hF x).mpr fun y hy yfin ↦ (hfin y hy yfin).1,
      (hG x).mpr fun y hy yfin ↦ (hfin y hy yfin).2⟩⟩

/-- Binary unions of finite-character families have finite character. -/
theorem isOfFiniteCharacter_union {α : Type*} {F G : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) (hG : Order.IsOfFiniteCharacter G) :
    Order.IsOfFiniteCharacter (F ∪ G) := by
  intro x
  refine ⟨fun hx _ hy _ ↦ hx.elim (fun h ↦ Or.inl (isOfFiniteCharacter_subset_mem hF h hy))
    (fun h ↦ Or.inr (isOfFiniteCharacter_subset_mem hG h hy)), fun hfin ↦ ?_⟩
  by_contra hnot; rw [mem_union, not_or] at hnot
  have h1 : ∃ y₁ ⊆ x, y₁.Finite ∧ y₁ ∉ F := by
    have := (hF x).not.mp hnot.1; push Not at this; exact this
  have h2 : ∃ y₂ ⊆ x, y₂.Finite ∧ y₂ ∉ G := by
    have := (hG x).not.mp hnot.2; push Not at this; exact this
  obtain ⟨y₁, hy₁x, hy₁fin, hy₁F⟩ := h1; obtain ⟨y₂, hy₂x, hy₂fin, hy₂G⟩ := h2
  rcases hfin (y₁ ∪ y₂) (union_subset hy₁x hy₂x) (hy₁fin.union hy₂fin) with hmemF | hmemG
  · exact hy₁F (isOfFiniteCharacter_subset_mem hF hmemF subset_union_left)
  · exact hy₂G (isOfFiniteCharacter_subset_mem hG hmemG subset_union_right)

/-- Finite unions of finite-character families have finite character. -/
theorem isOfFiniteCharacter_biUnion_finset {α ι : Type*} (s : Finset ι) {F : ι → Set (Set α)}
    (hF : ∀ i ∈ s, Order.IsOfFiniteCharacter (F i)) :
    Order.IsOfFiniteCharacter (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]
    exact fun x ↦ ⟨fun hx ↦ hx.elim, fun hfin ↦ hfin ∅ (empty_subset x) finite_empty⟩
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x; simp only [mem_iUnion, mem_union, Finset.mem_insert, exists_prop]
      constructor
      · rintro ⟨i, rfl | his, hxi⟩ <;> [exact Or.inl hxi; exact Or.inr ⟨i, his, hxi⟩]
      · rintro (hxa | ⟨i, his, hxi⟩) <;> [exact ⟨a, Or.inl rfl, hxa⟩; exact ⟨i, Or.inr his, hxi⟩]
    rw [hEq]
    exact isOfFiniteCharacter_union (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- The finite-character closure of `F`, consisting of all sets whose finite subsets are each
contained in some member of `F`. -/
def finiteCharacterClosure {α : Type*} (F : Set (Set α)) : Set (Set α) :=
  {s : Set α | ∀ y ⊆ s, y.Finite → ∃ t ∈ F, y ⊆ t}

/-- Definitional unfolding of `finiteCharacterClosure`. -/
theorem finiteCharacterClosure_def {α : Type*} (F : Set (Set α)) :
    finiteCharacterClosure F = {s : Set α | ∀ y ⊆ s, y.Finite → ∃ t ∈ F, y ⊆ t} := by rfl

/-- Membership characterization of `finiteCharacterClosure`. -/
theorem mem_finiteCharacterClosure_iff {α : Type*} {F : Set (Set α)} {s : Set α} :
    s ∈ finiteCharacterClosure F ↔ ∀ y ⊆ s, y.Finite → ∃ t ∈ F, y ⊆ t := by rfl

theorem subset_finiteCharacterClosure {α : Type*} (F : Set (Set α)) :
    F ⊆ finiteCharacterClosure F := fun s hs _ hy _ ↦ ⟨s, hs, hy⟩

theorem isOfFiniteCharacter_finiteCharacterClosure {α : Type*} (F : Set (Set α)) :
    Order.IsOfFiniteCharacter (finiteCharacterClosure F) := fun _ ↦
  ⟨fun hx _ hy _ z hz zfin ↦ hx z (hz.trans hy) zfin,
    fun hfin y hy yfin ↦ hfin y hy yfin y Subset.rfl yfin⟩

theorem finiteCharacterClosure_subset_of_isOfFiniteCharacter {α : Type*} {F G : Set (Set α)}
    (hFG : F ⊆ G) (hG : Order.IsOfFiniteCharacter G) : finiteCharacterClosure F ⊆ G :=
  fun s hs ↦ (hG s).mpr fun y hy yfin ↦
    let ⟨_, htF, hyt⟩ := hs y hy yfin; isOfFiniteCharacter_subset_mem hG (hFG htF) hyt

theorem finiteCharacterClosure_eq_sInter {α : Type*} (F : Set (Set α)) :
    finiteCharacterClosure F =
      ⋂₀ {G : Set (Set α) | F ⊆ G ∧ Order.IsOfFiniteCharacter G} :=
  Subset.antisymm (subset_sInter fun _ ⟨hFG, hG⟩ ↦
      finiteCharacterClosure_subset_of_isOfFiniteCharacter hFG hG)
    (sInter_subset_of_mem ⟨subset_finiteCharacterClosure F,
      isOfFiniteCharacter_finiteCharacterClosure F⟩)

theorem finiteCharacterClosure_eq_self {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) : finiteCharacterClosure F = F :=
  Subset.antisymm (finiteCharacterClosure_subset_of_isOfFiniteCharacter Subset.rfl hF)
    (subset_finiteCharacterClosure F)

theorem finiteCharacterClosure_idem {α : Type*} (F : Set (Set α)) :
    finiteCharacterClosure (finiteCharacterClosure F) = finiteCharacterClosure F :=
  finiteCharacterClosure_eq_self (isOfFiniteCharacter_finiteCharacterClosure F)

theorem finiteCharacterClosure_mono {α : Type*} {F₁ F₂ : Set (Set α)} (h : F₁ ⊆ F₂) :
    finiteCharacterClosure F₁ ⊆ finiteCharacterClosure F₂ :=
  fun _ hs y hy yfin ↦ let ⟨t, ht, hyt⟩ := hs y hy yfin; ⟨t, h ht, hyt⟩

/-- In any downward-closed family `F : Set (Set α)`, every least upper bound in
`{s : Set α // s ∈ F}` has underlying set equal to `⋃₀ (Subtype.val '' C)`. -/
theorem isLUB_val_eq_sUnion_of_downwardClosed {α : Type*} {F : Set (Set α)}
    (hdown : ∀ ⦃x y : Set α⦄, x ∈ F → y ⊆ x → y ∈ F) {C : Set {s : Set α // s ∈ F}}
    {u : {s : Set α // s ∈ F}} (hu : IsLUB C u) :
    u.1 = ⋃₀ (Subtype.val '' C) := by
  apply Subset.antisymm
  · intro a ha
    by_contra ha_not
    let v : {s : Set α // s ∈ F} := ⟨u.1 \ {a}, hdown u.2 sdiff_subset⟩
    have hv_ub : v ∈ upperBounds C := by
      intro c hc x hx
      refine ⟨hu.1 hc hx, fun hxa ↦ ha_not ?_⟩
      rw [mem_singleton_iff] at hxa; subst hxa
      exact mem_sUnion.mpr ⟨c.1, ⟨c, hc, rfl⟩, hx⟩
    exact (hu.2 hv_ub ha).2 rfl
  · exact sUnion_subset (by rintro _ ⟨c, hc, rfl⟩; exact hu.1 hc)

/-- The subtype `{s : Set α // s ∈ F}` of any finite-character family `F` is directed-complete. -/
theorem isDirectedComplete_subtype_of_isOfFiniteCharacter {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) : Order.IsDirectedComplete {s : Set α // s ∈ F} where
  exists_isLUB D hDne hDdir := by
    have hval_dir : DirectedOn (· ⊆ ·) (Subtype.val '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
    have hmem : ⋃₀ (Subtype.val '' D) ∈ F :=
      isOfFiniteCharacter_directedOn_sUnion_mem hF (by rintro _ ⟨a, _, rfl⟩; exact a.2)
        (hDne.image _) hval_dir
    exact ⟨⟨⋃₀ (Subtype.val '' D), hmem⟩, fun a ha ↦ subset_sUnion_of_mem ⟨a, ha, rfl⟩,
      fun b hb ↦ sUnion_subset (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩

/-- The subtype `{s : Set α // s ∈ F}` of any finite-character family `F` is chain-complete. -/
theorem isChainComplete_subtype_of_isOfFiniteCharacter {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) : Order.IsChainComplete {s : Set α // s ∈ F} where
  exists_isLUB _ hCne hCchain :=
    (isDirectedComplete_subtype_of_isOfFiniteCharacter hF).exists_isLUB hCne hCchain.directedOn

/-- Equivalence linking `Order.IsOfFiniteCharacter` and `Order.IsChainComplete` on
`{s : Set α // s ∈ F}` for downward-closed families `F`. -/
theorem isOfFiniteCharacter_iff_isChainComplete_subtype {α : Type*} {F : Set (Set α)}
    (hdown : ∀ ⦃x y : Set α⦄, x ∈ F → y ⊆ x → y ∈ F) :
    Order.IsOfFiniteCharacter F ↔ Order.IsChainComplete {s : Set α // s ∈ F} := by
  refine ⟨fun hF ↦ isChainComplete_subtype_of_isOfFiniteCharacter hF, fun hcc ↦ ?_⟩
  rw [isOfFiniteCharacter_iff_isFiniteCharacterClosure]
  refine ⟨hdown, fun C hCF hCne hCdir ↦ ?_⟩
  have hdc : Order.IsDirectedComplete {s : Set α // s ∈ F} :=
    @Order.isDirectedComplete_of_isChainComplete _ _ hcc
  let D : Set {s : Set α // s ∈ F} := Subtype.val ⁻¹' C
  have hDne : D.Nonempty := let ⟨c, hc⟩ := hCne; ⟨⟨c, hCF hc⟩, hc⟩
  have hDdir : DirectedOn (· ≤ ·) D := fun a ha b hb ↦
    let ⟨c, hcC, hac, hbc⟩ := hCdir a.1 ha b.1 hb; ⟨⟨c, hCF hcC⟩, hcC, hac, hbc⟩
  obtain ⟨u, hu⟩ := hdc.exists_isLUB hDne hDdir
  have hval : Subtype.val '' D = C := by
    ext s; exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hs ↦ ⟨⟨s, hCF hs⟩, hs, rfl⟩⟩
  have huEq : u.1 = ⋃₀ C := by rw [isLUB_val_eq_sUnion_of_downwardClosed hdown hu, hval]
  exact huEq ▸ u.2

/-- Equivalence linking `Order.IsOfFiniteCharacter` and `Order.IsDirectedComplete` on
`{s : Set α // s ∈ F}` for downward-closed families `F`. -/
theorem isOfFiniteCharacter_iff_isDirectedComplete_subtype {α : Type*} {F : Set (Set α)}
    (hdown : ∀ ⦃x y : Set α⦄, x ∈ F → y ⊆ x → y ∈ F) :
    Order.IsOfFiniteCharacter F ↔ Order.IsDirectedComplete {s : Set α // s ∈ F} := by
  rw [isOfFiniteCharacter_iff_isChainComplete_subtype hdown,
    Order.isDirectedComplete_iff_isChainComplete]

/-- Explicit `CompletePartialOrder` structure on `{s : Set α // s ∈ F}` when `F` has finite
character and contains `∅`. -/
@[instance_reducible]
noncomputable def finiteCharacterCompletePartialOrder {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) (h0 : ∅ ∈ F) :
    CompletePartialOrder {s : Set α // s ∈ F} where
  bot := ⟨∅, h0⟩
  bot_le x := empty_subset x.1
  sSup d :=
    @dite _ (d.Nonempty ∧ DirectedOn (· ≤ ·) d) (Classical.propDecidable _)
      (fun h ↦ ⟨⋃₀ (Subtype.val '' d), isOfFiniteCharacter_directedOn_sUnion_mem hF
        (by rintro _ ⟨a, _, rfl⟩; exact a.2) (h.1.image _) (by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          obtain ⟨c, hc, hac, hbc⟩ := h.2 a ha b hb
          exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩)⟩)
      (fun _ ↦ ⟨∅, h0⟩)
  lubOfDirected d hd := by
    split_ifs with hcond
    · refine ⟨fun a ha ↦ subset_sUnion_of_mem ⟨a, ha, rfl⟩, fun b hb ↦ sUnion_subset ?_⟩
      rintro _ ⟨a, ha, rfl⟩; exact hb ha
    · have hne : ¬ d.Nonempty := fun hne ↦ hcond ⟨hne, hd⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ h ↦ h.elim, fun b _ ↦ empty_subset b.1⟩

/-- Every nonempty finite-character family `F` induces a `CompletePartialOrder` structure on
`{s : Set α // s ∈ F}`. -/
@[instance_reducible]
noncomputable def finiteCharacterCompletePartialOrderOfNonempty {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) (hFne : F.Nonempty) :
    CompletePartialOrder {s : Set α // s ∈ F} :=
  finiteCharacterCompletePartialOrder hF (isOfFiniteCharacter_empty_mem hF hFne)

/-- **Teichmüller–Tukey Finite-Character Chain-Complete Maximal Principle**: for any family
`F : Set (Set α)` of finite character, `{s : Set α // s ∈ F}` is both chain-complete and
directed-complete, and every member `x ∈ F` extends to a maximal element `m` of `F`. -/
theorem teichmullerTukey_finiteCharacter_chainComplete {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) :
    Order.IsChainComplete {s : Set α // s ∈ F} ∧
      Order.IsDirectedComplete {s : Set α // s ∈ F} ∧
      ∀ x ∈ F, ∃ m : Set α, x ⊆ m ∧ Maximal (· ∈ F) m :=
  ⟨isChainComplete_subtype_of_isOfFiniteCharacter hF,
    isDirectedComplete_subtype_of_isOfFiniteCharacter hF,
    fun _ hx ↦ hF.exists_maximal hx⟩

/-- Subtype maximal-element corollary of the Teichmüller–Tukey principle: every element of
`{s : Set α // s ∈ F}` lies below an `IsMax` element in `{s : Set α // s ∈ F}`. -/
theorem teichmullerTukey_subtype_exists_isMax {α : Type*} {F : Set (Set α)}
    (hF : Order.IsOfFiniteCharacter F) (x : {s : Set α // s ∈ F}) :
    ∃ m : {s : Set α // s ∈ F}, x ≤ m ∧ IsMax m := by
  obtain ⟨m, hxm, -, hmax⟩ := zorn_le_nonempty₀ (Set.univ : Set {s : Set α // s ∈ F})
    (fun c _ hc x₀ hx₀ ↦ by
      obtain ⟨u, hu⟩ := (isChainComplete_subtype_of_isOfFiniteCharacter hF).exists_isLUB
        ⟨x₀, hx₀⟩ hc
      exact ⟨u, trivial, fun y hy ↦ hu.1 hy⟩) x trivial
  exact ⟨m, hxm, fun y hy ↦ hmax trivial hy⟩

/-- For any binary relation `r : α → α → Prop`, the family of `r`-chains has finite character. -/
theorem isOfFiniteCharacter_isChain {α : Type*} (r : α → α → Prop) :
    Order.IsOfFiniteCharacter {C : Set α | IsChain r C} := by
  intro C
  refine ⟨fun hC _ hy _ ↦ hC.mono hy, fun hfin a ha b hb hab ↦ ?_⟩
  have hsub : {a, b} ⊆ C := fun z hz ↦ by rcases hz with rfl | rfl <;> assumption
  exact (hfin {a, b} hsub ((finite_singleton b).insert a)) (by simp) (by simp) hab

/-- **Hausdorff's Maximality Principle** deduced from the finite-character principle for
`{C : Set α | IsChain r C}`. -/
theorem hausdorff_maximalChain_of_finiteCharacter {α : Type*} (r : α → α → Prop)
    {C : Set α} (hC : IsChain r C) :
    ∃ M : Set α, C ⊆ M ∧ Maximal (fun S : Set α ↦ IsChain r S) M :=
  (isOfFiniteCharacter_isChain r).exists_maximal hC

end TeichmullerTukey

/-! ### Section 2: Constructive Choice-Free Pataraia & Iwamura–Markowsky Bridges -/

section ConstructivePataraia

/-- The subset `Q₀(f) = {x : P | x ≤ f x ∧ ∀ z, f z ≤ z → x ≤ z}` used in Pataraia's constructive
fixed-point proof. -/
def pataraiaConstructivePrefixSet {P : Type*} [PartialOrder P] (f : P →o P) : Set P :=
  {x : P | x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z}

/-- Definitional unfolding of `pataraiaConstructivePrefixSet`. -/
theorem pataraiaConstructivePrefixSet_def {P : Type*} [PartialOrder P] (f : P →o P) :
    pataraiaConstructivePrefixSet f = {x : P | x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z} := by
  rfl

/-- Membership characterization of `pataraiaConstructivePrefixSet`. -/
theorem mem_pataraiaConstructivePrefixSet_iff {P : Type*} [PartialOrder P] {f : P →o P}
    {x : P} :
    x ∈ pataraiaConstructivePrefixSet f ↔ x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z := by
  rfl

/-- Explicit choice-free greatest monotone inflationary endomap on a `CompletePartialOrder`,
reusing `PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO`. -/
def pataraiaConstructiveGreatestInflationary (P : Type*) [CompletePartialOrder P] : P →o P :=
  PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO P

/-- Definitional unfolding of `pataraiaConstructiveGreatestInflationary`. -/
theorem pataraiaConstructiveGreatestInflationary_def (P : Type*) [CompletePartialOrder P] :
    pataraiaConstructiveGreatestInflationary P =
      PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO P := by
  rfl

theorem pataraiaConstructiveGreatestInflationary_apply {P : Type*} [CompletePartialOrder P]
    (x : P) :
    pataraiaConstructiveGreatestInflationary P x =
      sSup ((fun g : P →o P ↦ g x) ''
        PaperLib.Order.FixedPoint.monotoneInflationarySet P) :=
  PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO_apply x

theorem isInflationary_pataraiaConstructiveGreatestInflationary (P : Type*)
    [CompletePartialOrder P] :
    PaperLib.Order.FixedPoint.IsInflationary
      (pataraiaConstructiveGreatestInflationary P) :=
  PaperLib.Order.FixedPoint.isInflationary_pataraiaGreatestInflationaryCPO P

theorem le_pataraiaConstructiveGreatestInflationary {P : Type*} [CompletePartialOrder P]
    {g : P →o P} (hg : PaperLib.Order.FixedPoint.IsInflationary g) :
    g ≤ pataraiaConstructiveGreatestInflationary P :=
  PaperLib.Order.FixedPoint.le_pataraiaGreatestInflationaryCPO hg

theorem pataraiaConstructiveGreatestInflationary_common_fixedPoint {P : Type*}
    [CompletePartialOrder P] {g : P →o P}
    (hg : PaperLib.Order.FixedPoint.IsInflationary g) (x : P) :
    Function.IsFixedPt g (pataraiaConstructiveGreatestInflationary P x) :=
  PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO_common_fixedPoint hg x

theorem isGreatest_pataraiaConstructiveGreatestInflationary (P : Type*)
    [CompletePartialOrder P] :
    IsGreatest (PaperLib.Order.FixedPoint.monotoneInflationarySet P)
      (pataraiaConstructiveGreatestInflationary P) :=
  PaperLib.Order.FixedPoint.isGreatest_pataraiaGreatestInflationaryCPO P

theorem pataraiaConstructiveGreatestInflationary_eq_pataraiaGreatestInflationary
    (P : Type*) [CompletePartialOrder P] [Order.IsDirectedComplete P] :
    pataraiaConstructiveGreatestInflationary P =
      PaperLib.Order.FixedPoint.pataraiaGreatestInflationary P :=
  (isGreatest_pataraiaConstructiveGreatestInflationary P).unique
    (PaperLib.Order.FixedPoint.isGreatest_pataraiaGreatestInflationary P)

private theorem directedOn_eval_prefixSet {P : Type*} [CompletePartialOrder P] (f : P →o P)
    (x : pataraiaConstructivePrefixSet f) :
    DirectedOn (· ≤ ·)
      ((fun g : pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f ↦ (g x).1) ''
        PaperLib.Order.FixedPoint.monotoneInflationarySet
          (pataraiaConstructivePrefixSet f)) := by
  have hdir := PaperLib.Order.FixedPoint.monotoneInflationarySet_directedOn
    (pataraiaConstructivePrefixSet f)
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  obtain ⟨h, hh, hg₁h, hg₂h⟩ := hdir g₁ hg₁ g₂ hg₂
  exact ⟨(h x).1, ⟨h, hh, rfl⟩, hg₁h x, hg₂h x⟩

private theorem sSup_eval_prefixSet_mem {P : Type*} [CompletePartialOrder P] (f : P →o P)
    (x : pataraiaConstructivePrefixSet f) :
    sSup ((fun g : pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f ↦
      (g x).1) '' PaperLib.Order.FixedPoint.monotoneInflationarySet
        (pataraiaConstructivePrefixSet f)) ∈ pataraiaConstructivePrefixSet f := by
  have hdir := directedOn_eval_prefixSet f x
  refine ⟨hdir.sSup_le ?_, fun z hz ↦ hdir.sSup_le ?_⟩
  · rintro _ ⟨g, hg, rfl⟩; exact le_trans (g x).2.1 (f.monotone (hdir.le_sSup ⟨g, hg, rfl⟩))
  · rintro _ ⟨g, _, rfl⟩; exact (g x).2.2 z hz

private def pataraiaPrefixGreatest {P : Type*} [CompletePartialOrder P] (f : P →o P) :
    pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f where
  toFun x := ⟨sSup ((fun g : pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f ↦
    (g x).1) '' PaperLib.Order.FixedPoint.monotoneInflationarySet
      (pataraiaConstructivePrefixSet f)), sSup_eval_prefixSet_mem f x⟩
  monotone' x y hxy := (directedOn_eval_prefixSet f x).sSup_le <| by
    rintro _ ⟨g, hg, rfl⟩
    exact le_trans (g.monotone hxy) ((directedOn_eval_prefixSet f y).le_sSup ⟨g, hg, rfl⟩)

private theorem pataraiaConstructiveLfpVal_spec {P : Type*} [CompletePartialOrder P]
    (f : P →o P) :
    let botQ : pataraiaConstructivePrefixSet f := ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩
    let μ : pataraiaConstructivePrefixSet f := pataraiaPrefixGreatest f botQ
    Function.IsFixedPt f μ.1 ∧ ∀ z : P, f z ≤ z → μ.1 ≤ z := by
  intro botQ μ
  have hMax_infl : PaperLib.Order.FixedPoint.IsInflationary (pataraiaPrefixGreatest f) :=
    PaperLib.Order.FixedPoint.isInflationary_iff.mpr fun x ↦
      (directedOn_eval_prefixSet f x).le_sSup ⟨OrderHom.id,
        PaperLib.Order.FixedPoint.mem_monotoneInflationarySet_iff.mpr
          PaperLib.Order.FixedPoint.isInflationary_id, rfl⟩
  let fSub : pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1,
        fun z hz ↦ le_trans (f.monotone (x.2.2 z hz)) hz⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  have hcomp_mem : fSub.comp (pataraiaPrefixGreatest f) ∈
      PaperLib.Order.FixedPoint.monotoneInflationarySet
        (pataraiaConstructivePrefixSet f) :=
    PaperLib.Order.FixedPoint.mem_monotoneInflationarySet_iff.mpr
      (PaperLib.Order.FixedPoint.isInflationary_iff.mpr fun x ↦
        le_trans (hMax_infl.le_apply x) (pataraiaPrefixGreatest f x).2.1)
  have hfix : Function.IsFixedPt f μ.1 :=
    le_antisymm ((directedOn_eval_prefixSet f botQ).le_sSup
      ⟨fSub.comp (pataraiaPrefixGreatest f), hcomp_mem, rfl⟩) μ.2.1
  exact ⟨hfix, μ.2.2⟩

/-- `⊥` always belongs to `pataraiaConstructivePrefixSet f`. -/
theorem bot_mem_pataraiaConstructivePrefixSet {P : Type*} [PartialOrder P] [OrderBot P]
    (f : P →o P) : (⊥ : P) ∈ pataraiaConstructivePrefixSet f :=
  ⟨bot_le, fun _ _ ↦ bot_le⟩

/-- Explicit choice-free monotone least fixed-point operator `(P →o P) →o P` on any
`CompletePartialOrder P`, constructed without `Classical.choice` or `.choose`. -/
def pataraiaConstructiveLfp {P : Type*} [CompletePartialOrder P] : (P →o P) →o P where
  toFun f := (pataraiaPrefixGreatest f ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩).1
  monotone' f g hfg :=
    (pataraiaConstructiveLfpVal_spec f).2 _
      (le_trans (hfg _) (pataraiaConstructiveLfpVal_spec g).1.le)

/-- Definitional unfolding of `pataraiaConstructiveLfp`. -/
theorem pataraiaConstructiveLfp_def {P : Type*} [CompletePartialOrder P] :
    ⇑(pataraiaConstructiveLfp : (P →o P) →o P) = fun f ↦
      sSup ((fun g : pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f ↦
        (g ⟨⊥, bot_mem_pataraiaConstructivePrefixSet f⟩).1) ''
          PaperLib.Order.FixedPoint.monotoneInflationarySet
            (pataraiaConstructivePrefixSet f)) := by
  rfl

/-- Application formula for `pataraiaConstructiveLfp`. -/
theorem pataraiaConstructiveLfp_apply {P : Type*} [CompletePartialOrder P] (f : P →o P) :
    pataraiaConstructiveLfp f =
      sSup ((fun g : pataraiaConstructivePrefixSet f →o pataraiaConstructivePrefixSet f ↦
        (g ⟨⊥, bot_mem_pataraiaConstructivePrefixSet f⟩).1) ''
          PaperLib.Order.FixedPoint.monotoneInflationarySet
            (pataraiaConstructivePrefixSet f)) := by
  rfl

/-- **Choice-Free Constructive Pataraia Fixed-Point Theorem**: on any `[CompletePartialOrder P]`
and for every `f : P →o P`, `pataraiaConstructiveLfp f` is a fixed point, least pre-fixed point,
and least fixed point of `f`, proved without `Classical.choice`. -/
theorem pataraia_constructiveDCPO_monotoneFixedPoint {P : Type*} [CompletePartialOrder P]
    (f : P →o P) :
    Function.IsFixedPt f (pataraiaConstructiveLfp f) ∧
      IsLeast {x : P | f x ≤ x} (pataraiaConstructiveLfp f) ∧
      IsLeast (Function.fixedPoints f) (pataraiaConstructiveLfp f) := by
  obtain ⟨hfix, hle⟩ := pataraiaConstructiveLfpVal_spec f
  exact ⟨hfix, ⟨hfix.le, hle⟩, ⟨hfix, fun _ hy ↦ hle _ hy.le⟩⟩

theorem isFixedPt_pataraiaConstructiveLfp {P : Type*} [CompletePartialOrder P] (f : P →o P) :
    Function.IsFixedPt f (pataraiaConstructiveLfp f) :=
  (pataraia_constructiveDCPO_monotoneFixedPoint f).1

theorem map_pataraiaConstructiveLfp {P : Type*} [CompletePartialOrder P] (f : P →o P) :
    f (pataraiaConstructiveLfp f) = pataraiaConstructiveLfp f :=
  isFixedPt_pataraiaConstructiveLfp f

theorem pataraiaConstructiveLfp_le {P : Type*} [CompletePartialOrder P] {f : P →o P} {x : P}
    (hx : f x ≤ x) : pataraiaConstructiveLfp f ≤ x :=
  (pataraia_constructiveDCPO_monotoneFixedPoint f).2.1.2 hx

theorem pataraiaConstructiveLfp_le_fixed {P : Type*} [CompletePartialOrder P] {f : P →o P} {x : P}
    (hx : Function.IsFixedPt f x) : pataraiaConstructiveLfp f ≤ x :=
  pataraiaConstructiveLfp_le hx.le

theorem le_pataraiaConstructiveLfp {P : Type*} [CompletePartialOrder P] {f : P →o P} {x : P}
    (hx : ∀ y : P, f y ≤ y → x ≤ y) : x ≤ pataraiaConstructiveLfp f :=
  hx (pataraiaConstructiveLfp f) (map_pataraiaConstructiveLfp f).le

theorem pataraiaConstructiveLfp_mono {P : Type*} [CompletePartialOrder P] {f g : P →o P}
    (h : f ≤ g) : pataraiaConstructiveLfp f ≤ pataraiaConstructiveLfp g :=
  pataraiaConstructiveLfp.monotone h

private def pataraiaIndSet {P : Type*} [PartialOrder P] (f : P →o P) (p : P → Prop) : Set P :=
  {x : P | x ≤ f x ∧ (∀ z : P, f z ≤ z → x ≤ z) ∧ p x}

private theorem directedOn_eval_indSet {P : Type*} [CompletePartialOrder P] (f : P →o P)
    {p : P → Prop} (x : pataraiaIndSet f p) :
    DirectedOn (· ≤ ·)
      ((fun g : pataraiaIndSet f p →o pataraiaIndSet f p ↦ (g x).1) ''
        PaperLib.Order.FixedPoint.monotoneInflationarySet (pataraiaIndSet f p)) := by
  have hdir := PaperLib.Order.FixedPoint.monotoneInflationarySet_directedOn
    (pataraiaIndSet f p)
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  obtain ⟨h, hh, hg₁h, hg₂h⟩ := hdir g₁ hg₁ g₂ hg₂
  exact ⟨(h x).1, ⟨h, hh, rfl⟩, hg₁h x, hg₂h x⟩

/-- **Choice-Free Pataraia Fixed-Point Induction**: any predicate `p : P → Prop` containing `⊥`,
preserved by `f` on post-fixed points, and closed under directed suprema holds at
`pataraiaConstructiveLfp f` (proved without `Classical.choice`). -/
theorem pataraiaConstructiveLfp_induction {P : Type*} [CompletePartialOrder P] (f : P →o P)
    {p : P → Prop} (hbot : p ⊥) (hstep : ∀ x : P, p x → x ≤ f x → p (f x))
    (hsup : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ x ∈ D, p x) → ∀ ⦃u : P⦄, IsLUB D u → p u) :
    p (pataraiaConstructiveLfp f) := by
  let Q₁ := pataraiaIndSet f p
  let I₁ := PaperLib.Order.FixedPoint.monotoneInflationarySet Q₁
  have hid_mem : (OrderHom.id : Q₁ →o Q₁) ∈ I₁ :=
    PaperLib.Order.FixedPoint.mem_monotoneInflationarySet_iff.mpr
      PaperLib.Order.FixedPoint.isInflationary_id
  have hsup_mem : ∀ x : Q₁, sSup ((fun g : Q₁ →o Q₁ ↦ (g x).1) '' I₁) ∈ Q₁ := by
    intro x
    have hD_dir := directedOn_eval_indSet f x
    have hD_ne : ((fun g : Q₁ →o Q₁ ↦ (g x).1) '' I₁).Nonempty :=
      ⟨x.1, OrderHom.id, hid_mem, rfl⟩
    refine ⟨hD_dir.sSup_le ?_, fun z hz ↦ hD_dir.sSup_le ?_,
      hsup hD_ne hD_dir (by rintro _ ⟨g, _, rfl⟩; exact (g x).2.2.2) hD_dir.isLUB_sSup⟩
    · rintro _ ⟨g, hg, rfl⟩; exact le_trans (g x).2.1 (f.monotone (hD_dir.le_sSup ⟨g, hg, rfl⟩))
    · rintro _ ⟨g, _, rfl⟩; exact (g x).2.2.1 z hz
  let hMax : Q₁ →o Q₁ :=
    { toFun := fun x ↦ ⟨sSup ((fun g : Q₁ →o Q₁ ↦ (g x).1) '' I₁), hsup_mem x⟩
      monotone' := fun x y hxy ↦ (directedOn_eval_indSet f x).sSup_le <| by
        rintro _ ⟨g, hg, rfl⟩
        exact le_trans (g.monotone hxy) ((directedOn_eval_indSet f y).le_sSup ⟨g, hg, rfl⟩) }
  have hMax_infl : PaperLib.Order.FixedPoint.IsInflationary hMax :=
    PaperLib.Order.FixedPoint.isInflationary_iff.mpr fun x ↦
      (directedOn_eval_indSet f x).le_sSup ⟨OrderHom.id, hid_mem, rfl⟩
  let fSub : Q₁ →o Q₁ :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1,
        fun z hz ↦ le_trans (f.monotone (x.2.2.1 z hz)) hz, hstep x.1 x.2.2.2 x.2.1⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  let botQ : Q₁ := ⟨⊥, bot_le, fun _ _ ↦ bot_le, hbot⟩
  let μ : Q₁ := hMax botQ
  have hcomp_mem : fSub.comp hMax ∈ I₁ :=
    PaperLib.Order.FixedPoint.mem_monotoneInflationarySet_iff.mpr
      (PaperLib.Order.FixedPoint.isInflationary_iff.mpr fun x ↦
        le_trans (hMax_infl.le_apply x) (hMax x).2.1)
  have hμ_fix : Function.IsFixedPt f μ.1 :=
    le_antisymm ((directedOn_eval_indSet f botQ).le_sSup ⟨fSub.comp hMax, hcomp_mem, rfl⟩) μ.2.1
  have hμ_eq : μ.1 = pataraiaConstructiveLfp f :=
    le_antisymm (μ.2.2.1 _ (map_pataraiaConstructiveLfp f).le)
      (pataraiaConstructiveLfp_le_fixed hμ_fix)
  exact hμ_eq ▸ μ.2.2.2

/-- **Rolling rule** for `pataraiaConstructiveLfp`. -/
theorem pataraiaConstructiveLfp_comp {P Q : Type*} [CompletePartialOrder P]
    [CompletePartialOrder Q] (f : P →o Q) (g : Q →o P) :
    f (pataraiaConstructiveLfp (g.comp f)) = pataraiaConstructiveLfp (f.comp g) := by
  apply le_antisymm
  · have hg : (g.comp f) (g (pataraiaConstructiveLfp (f.comp g))) ≤
        g (pataraiaConstructiveLfp (f.comp g)) :=
      g.monotone (map_pataraiaConstructiveLfp (f.comp g)).le
    exact le_trans (f.monotone (pataraiaConstructiveLfp_le hg))
      (map_pataraiaConstructiveLfp (f.comp g)).le
  · exact pataraiaConstructiveLfp_le (f.monotone (map_pataraiaConstructiveLfp (g.comp f)).le)

/-- Agreement of `pataraiaConstructiveLfp` with
`PaperLib.Order.FixedPoint.pataraiaLfp`. -/
theorem pataraiaConstructiveLfp_eq_pataraiaLfp {P : Type*} [CompletePartialOrder P]
    [Order.IsDirectedComplete P] (f : P →o P) :
    pataraiaConstructiveLfp f = PaperLib.Order.FixedPoint.pataraiaLfp f :=
  (pataraia_constructiveDCPO_monotoneFixedPoint f).2.1.unique
    (PaperLib.Order.FixedPoint.isLeast_pataraiaLfp_preFixed f)

/-- Agreement of `pataraiaConstructiveLfp` with Mathlib's `OrderHom.lfp` on a
`CompleteLattice`. -/
theorem pataraiaConstructiveLfp_eq_orderHom_lfp {L : Type*} [CompleteLattice L] (f : L →o L) :
    pataraiaConstructiveLfp f = f.lfp :=
  le_antisymm (pataraiaConstructiveLfp_le f.map_lfp.le)
    (OrderHom.lfp_le _ (map_pataraiaConstructiveLfp f).le)

end ConstructivePataraia

/-! ### Iwamura–Markowsky Chain-Complete ↔ Directed-Complete Bridges -/

section IwamuraMarkowsky

/-- Every `ChainCompletePartialOrder` satisfies `Order.IsChainComplete`. -/
theorem isChainComplete_of_chainCompletePartialOrder {P : Type*}
    [ChainCompletePartialOrder P] : Order.IsChainComplete P where
  exists_isLUB C hCne hCchain :=
    ⟨ChainCompletePartialOrder.cSup ⟨C, hCne, hCchain⟩,
      fun _ hx ↦ ChainCompletePartialOrder.le_cSup ⟨C, hCne, hCchain⟩ _ hx,
      fun _ hb ↦ ChainCompletePartialOrder.cSup_le ⟨C, hCne, hCchain⟩ _ hb⟩

/-- Every `ChainCompletePartialOrder` satisfies `Order.IsDirectedComplete` (Markowsky). -/
theorem isDirectedComplete_of_chainCompletePartialOrder {P : Type*}
    [ChainCompletePartialOrder P] : Order.IsDirectedComplete P :=
  @Order.isDirectedComplete_of_isChainComplete P _ isChainComplete_of_chainCompletePartialOrder

/-- Explicit `CompletePartialOrder` structure on any bottom-pointed `ChainCompletePartialOrder`. -/
@[instance_reducible]
noncomputable def completePartialOrderOfChainComplete {P : Type*}
    [ChainCompletePartialOrder P] [OrderBot P] : CompletePartialOrder P where
  sSup d :=
    @dite _ (d.Nonempty ∧ DirectedOn (· ≤ ·) d) (Classical.propDecidable _)
      (fun h ↦ @Order.directedSup P _ isDirectedComplete_of_chainCompletePartialOrder d h.1 h.2)
      (fun _ ↦ ⊥)
  lubOfDirected d hd := by
    split_ifs with hcond
    · exact @Order.isLUB_directedSup P _
        isDirectedComplete_of_chainCompletePartialOrder d hcond.1 hd
    · have hne : ¬ d.Nonempty := fun hne ↦ hcond ⟨hne, hd⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isLUB_empty_iff.mpr fun _ ↦ bot_le

/-- Explicit `ChainCompletePartialOrder` structure extracted from any `CompletePartialOrder`. -/
@[instance_reducible]
def chainCompletePartialOrderOfCompletePartialOrder {P : Type*} [CompletePartialOrder P] :
    ChainCompletePartialOrder P where
  cSup c := sSup c.carrier
  le_cSup c _ hx := c.isChain'.directedOn.le_sSup hx
  cSup_le c _ hx := c.isChain'.directedOn.sSup_le hx

/-- Every `CompletePartialOrder` is directed-complete (`Order.IsDirectedComplete`). -/
theorem isDirectedComplete_of_completePartialOrder {P : Type*} [CompletePartialOrder P] :
    Order.IsDirectedComplete P where
  exists_isLUB d _ hdir := ⟨sSup d, hdir.isLUB_sSup⟩

/-- Every `CompletePartialOrder` is chain-complete (`Order.IsChainComplete`). -/
theorem isChainComplete_of_completePartialOrder {P : Type*} [CompletePartialOrder P] :
    Order.IsChainComplete P where
  exists_isLUB c _ hchain := ⟨sSup c, hchain.directedOn.isLUB_sSup⟩

/-- **Markowsky's Equivalence Theorem**: on any partial order `P`, `Order.IsChainComplete P`,
`Order.IsDirectedComplete P`, and admitting a compatible `ChainCompletePartialOrder P` structure
are pairwise equivalent. -/
theorem markowsky_chainComplete_iff_directedComplete (P : Type*) [instP : PartialOrder P] :
    (Order.IsChainComplete P ↔ Order.IsDirectedComplete P) ∧
      ((∃ C : ChainCompletePartialOrder P, C.toPartialOrder = instP) ↔
        Order.IsDirectedComplete P) := by
  refine ⟨Order.isDirectedComplete_iff_isChainComplete.symm, ⟨?_, fun _ ↦ ?_⟩⟩
  · rintro ⟨C, hP⟩
    have hdc := @isDirectedComplete_of_chainCompletePartialOrder P C
    exact hP ▸ hdc
  · let _ : Order.IsChainComplete P := inferInstance
    let C : ChainCompletePartialOrder P :=
      { cSup := fun c ↦ Order.chainSup c.carrier c.Nonempty' c.isChain'
        le_cSup := fun c _ hx ↦ (Order.isLUB_chainSup c.Nonempty' c.isChain').1 hx
        cSup_le := fun c _ hx ↦ (Order.isLUB_chainSup c.Nonempty' c.isChain').2 hx }
    exact ⟨C, rfl⟩

/-- Pointed form of Markowsky's equivalence unifying `[OrderBot P]` with
`CompletePartialOrder P`. -/
theorem markowsky_pointed_cpo_iff_chainComplete (P : Type*) [instP : PartialOrder P]
    [instBot : OrderBot P] :
    (∃ C : CompletePartialOrder P,
      C.toPartialOrder = instP ∧ @Bot.bot P C.toBot = (⊥ : P)) ↔
      Order.IsChainComplete P := by
  refine ⟨fun ⟨C, hP, _⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have hcc := @isChainComplete_of_completePartialOrder P C
    exact hP ▸ hcc
  · let Ccc : ChainCompletePartialOrder P :=
      { cSup := fun c ↦ Order.chainSup c.carrier c.Nonempty' c.isChain'
        le_cSup := fun c _ hx ↦ (Order.isLUB_chainSup c.Nonempty' c.isChain').1 hx
        cSup_le := fun c _ hx ↦ (Order.isLUB_chainSup c.Nonempty' c.isChain').2 hx }
    exact ⟨@completePartialOrderOfChainComplete P Ccc instBot, rfl, rfl⟩

/-- **Iwamura–Markowsky Chain-Fixed-Point Criterion**: on any chain-complete partial order `P`,
every monotone endomap `f : P →o P` with `a ≤ f a` has a unique least fixed point and least
pre-fixed point in `Set.Ici a`. -/
theorem markowsky_chainComplete_leastFixedPoint_above {P : Type*}
    [ChainCompletePartialOrder P] {f : P →o P} {a : P} (ha : a ≤ f a) :
    ∃ μ : P, a ≤ μ ∧ Function.IsFixedPt f μ ∧
      IsLeast {y : P | a ≤ y ∧ f y ≤ y} μ ∧
      IsLeast {y : P | a ≤ y ∧ Function.IsFixedPt f y} μ := by
  let _ : OrderBot (Set.Ici a) := { bot := ⟨a, le_rfl⟩, bot_le := fun x ↦ x.2 }
  let _ : ChainCompletePartialOrder (Set.Ici a) :=
    { cSup := fun c ↦
        ⟨ChainCompletePartialOrder.cSup
          ⟨Subtype.val '' c.carrier, c.Nonempty'.image _, by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
            exact c.isChain'.total hx hy⟩, by
          obtain ⟨x, hx⟩ := c.Nonempty'
          exact le_trans x.2 (ChainCompletePartialOrder.le_cSup _ x.1 ⟨x, hx, rfl⟩)⟩
      le_cSup := fun c x hx ↦ ChainCompletePartialOrder.le_cSup _ x.1 ⟨x, hx, rfl⟩
      cSup_le := fun c b hb ↦ ChainCompletePartialOrder.cSup_le _ b.1 (by
        rintro _ ⟨x, hx, rfl⟩; exact hb x hx) }
  let _ : CompletePartialOrder (Set.Ici a) := completePartialOrderOfChainComplete
  let fIci : Set.Ici a →o Set.Ici a :=
    { toFun := fun x ↦ ⟨f x.1, le_trans ha (f.monotone x.2)⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  let μ := pataraiaConstructiveLfp fIci
  obtain ⟨hfix, hleast_pre, hleast_fix⟩ := pataraia_constructiveDCPO_monotoneFixedPoint fIci
  refine ⟨μ.1, μ.2, congrArg Subtype.val hfix, ⟨⟨μ.2, hfix.le⟩, fun y hy ↦ ?_⟩,
    ⟨⟨μ.2, congrArg Subtype.val hfix⟩, fun y hy ↦ ?_⟩⟩
  · exact hleast_pre.2 (show fIci ⟨y, hy.1⟩ ≤ ⟨y, hy.1⟩ from hy.2)
  · exact hleast_fix.2 (show Function.IsFixedPt fIci ⟨y, hy.1⟩ from Subtype.ext hy.2)

/-- For a monotone inflationary map `f : P →o P` on a chain-complete partial order `P`, there
exists an element above `a` that is both the least pre-fixed point and the least fixed point of
`f` in `Set.Ici a`. -/
theorem markowsky_chainComplete_lfp_eq_bourbakiWitt {P : Type*}
    [ChainCompletePartialOrder P] {f : P →o P}
    (hf_infl : PaperLib.Order.FixedPoint.IsInflationary f) (a : P) :
    ∃ μ : P, IsLeast {y : P | a ≤ y ∧ f y ≤ y} μ ∧
      IsLeast {y : P | a ≤ y ∧ Function.IsFixedPt f y} μ :=
  let ⟨μ, _, _, hpre, hfix⟩ := markowsky_chainComplete_leastFixedPoint_above (hf_infl.le_apply a)
  ⟨μ, hpre, hfix⟩

/-- Any cofinal `ι`-indexed family inside `D` shares the exact same least upper bounds as `D`. -/
theorem isLUB_range_iff_isLUB_of_cofinal {P : Type*} {ι : Type*} [Preorder P] {D : Set P}
    {c : ι → P} (hcD : ∀ i, c i ∈ D) (hcof : ∀ d ∈ D, ∃ i, d ≤ c i) (u : P) :
    IsLUB (Set.range c) u ↔ IsLUB D u := by
  refine ⟨fun hu ↦ ⟨fun d hd ↦ ?_, fun b hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb (hcD i))⟩,
    fun hu ↦ ⟨by rintro _ ⟨i, rfl⟩; exact hu.1 (hcD i), fun b hb ↦ hu.2 fun d hd ↦ ?_⟩⟩
  · obtain ⟨i, hdi⟩ := hcof d hd; exact hdi.trans (hu.1 ⟨i, rfl⟩)
  · obtain ⟨i, hdi⟩ := hcof d hd; exact hdi.trans (hb ⟨i, rfl⟩)

/-- **Countable Directed Exhaustion Lemma**: every countable nonempty directed subset `D` of a
preorder is the increasing `ℕ`-union of finite nonempty directed subsets `F n` (each admitting a
maximum element in `D`) and admits a monotone cofinal sequence. -/
theorem exists_finset_directed_chain_of_countable_directedOn {P : Type*} [Preorder P]
    {D : Set P} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hcnt : D.Countable) :
    ∃ (F : ℕ → Finset P) (m : ℕ → P),
      Monotone F ∧ Monotone m ∧ (∀ n, (F n).Nonempty) ∧ (∀ n, (↑(F n) : Set P) ⊆ D) ∧
        (∀ n, m n ∈ F n ∧ ∀ x ∈ F n, x ≤ m n) ∧ (⋃ n, (↑(F n) : Set P)) = D := by
  classical
  have : Nonempty D := hne.to_subtype; have : Countable D := hcnt.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat D
  have hstep : ∀ x y : D, ∃ z : D, (x : P) ≤ z ∧ (y : P) ≤ z := fun x y ↦
    let ⟨z, hzD, hxz, hyz⟩ := hdir x.1 x.2 y.1 y.2; ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hstep
  let mD : ℕ → D := fun n ↦ Nat.rec (e 0) (fun k prev ↦ ub prev (e (k + 1))) n
  let F : ℕ → Finset P := fun n ↦
    Nat.rec {(e 0).1} (fun k prev ↦ insert (mD (k + 1)).1 (insert (e (k + 1)).1 prev)) n
  have hm_mem : ∀ n, (mD n).1 ∈ F n := fun n ↦ by
    cases n with
    | zero => exact Finset.mem_singleton_self _
    | succ => exact Finset.mem_insert_self _ _
  have hm_max : ∀ n, ∀ x ∈ F n, x ≤ (mD n).1 := fun n ↦ by
    induction n with
    | zero => intro x hx; rw [Finset.mem_singleton.mp hx]; exact le_rfl
    | succ k ih =>
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx' with rfl | hxk
        · exact hub₂ (mD k) (e (k + 1))
        · exact (ih x hxk).trans (hub₁ (mD k) (e (k + 1)))
  have hF_sub : ∀ n, ∀ x ∈ F n, x ∈ D := fun n ↦ by
    induction n with
    | zero =>
      intro x hx; change x ∈ ({(e 0).1} : Finset P) at hx
      rw [Finset.mem_singleton] at hx; exact hx ▸ (e 0).2
    | succ k ih =>
      intro x hx; change x ∈ insert (mD (k + 1)).1 (insert (e (k + 1)).1 (F k)) at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mD (k + 1)).2
      · rcases Finset.mem_insert.mp hx' with rfl | hxk
        · exact (e (k + 1)).2
        · exact ih x hxk
  have hU : (⋃ n, (SetLike.coe (F n) : Set P)) = D := by
    refine Subset.antisymm (iUnion_subset fun n x hx ↦ hF_sub n x (Finset.mem_coe.mp hx))
      fun d hd ↦ ?_
    obtain ⟨n, hn⟩ := he ⟨d, hd⟩; refine mem_iUnion.mpr ⟨n, ?_⟩
    cases n with
    | zero =>
      change d ∈ ({(e 0).1} : Finset P)
      have hval : d = (e 0).1 := (congrArg Subtype.val hn).symm
      rw [hval]; exact Finset.mem_singleton_self _
    | succ k =>
      change d ∈ insert (mD (k + 1)).1 (insert (e (k + 1)).1 (F k))
      have hval : d = (e (k + 1)).1 := (congrArg Subtype.val hn).symm
      rw [hval]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact ⟨F, fun n ↦ (mD n).1,
    monotone_nat_of_le_succ fun _ _ hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
    monotone_nat_of_le_succ fun k ↦ hub₁ (mD k) (e (k + 1)),
    fun n ↦ ⟨(mD n).1, hm_mem n⟩, fun n x hx ↦ hF_sub n x (Finset.mem_coe.mp hx),
    fun n ↦ ⟨hm_mem n, hm_max n⟩, hU⟩

private theorem exists_directedOn_closure_card_le {P : Type u} [Preorder P] {D S : Set P}
    (hSD : S ⊆ D) (hSne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ T : Set P, S ⊆ T ∧ T ⊆ D ∧ T.Nonempty ∧ DirectedOn (· ≤ ·) T ∧ #T ≤ max ℵ₀ #S := by
  classical
  have hpair : ∀ x y : D, ∃ z : D, (x : P) ≤ z ∧ (y : P) ≤ z := fun x y ↦
    let ⟨z, hzD, hxz, hyz⟩ := hdir x.1 x.2 y.1 y.2; ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hpair
  let step : Set D → Set D := fun A ↦ A ∪ (fun p : A × A ↦ ub p.1.1 p.2.1) '' Set.univ
  let F : ℕ → Set D := fun n ↦ Nat.rec ((↑) ⁻¹' S) (fun _ prev ↦ step prev) n
  have hF_le : ∀ {m n}, m ≤ n → F m ⊆ F n := fun hmn ↦ by
    induction hmn with | refl => exact Subset.rfl | step _ ih => exact ih.trans fun _ ↦ Or.inl
  let U : Set D := ⋃ n, F n
  let T : Set P := (↑) '' U
  have hST : S ⊆ T := fun x hxS ↦ ⟨⟨x, hSD hxS⟩, mem_iUnion.mpr ⟨0, hxS⟩, rfl⟩
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx; obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact ⟨(ub x y : P), ⟨ub x y, mem_iUnion.mpr ⟨max m n + 1, Or.inr
      ⟨(⟨x, hF_le (le_max_left m n) hm⟩, ⟨y, hF_le (le_max_right m n) hn⟩),
        mem_univ _, rfl⟩⟩, rfl⟩, hub₁ x y, hub₂ x y⟩
  let μ : Cardinal.{u} := max ℵ₀ #S
  have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
  have hF_card : ∀ n, #↥(F n) ≤ μ := fun n ↦ by
    induction n with
    | zero =>
      exact (Cardinal.mk_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hSD x.2⟩, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩).le.trans (le_max_right _ _)
    | succ n ihn =>
      have h1 : #↥(step (F n)) ≤ #↥(F n) + #↥(F n) * #↥(F n) := by
        refine (Cardinal.mk_union_le (F n) _).trans (add_le_add le_rfl ?_)
        let g : ↥(F n) × ↥(F n) → D := fun p ↦ ub p.1.1 p.2.1
        calc #↥(g '' Set.univ) ≤ #(↥(F n) × ↥(F n)) := by
              simpa using Cardinal.mk_image_le (f := g) (s := Set.univ)
          _ = #↥(F n) * #↥(F n) := by simp [Cardinal.mk_prod]
      calc #↥(step (F n)) ≤ #↥(F n) + #↥(F n) * #↥(F n) := h1
        _ ≤ μ + μ * μ := add_le_add ihn (mul_le_mul' ihn ihn)
        _ = μ := by rw [Cardinal.mul_eq_self hμ_inf, Cardinal.add_eq_self hμ_inf]
  have hU_card : #U ≤ μ := calc
    #U ≤ Cardinal.sum (fun n : ℕ ↦ #↥(F n)) := by
      simpa [U] using Cardinal.mk_iUnion_le_sum_mk_lift (f := F)
    _ ≤ Cardinal.sum (fun _ : ℕ ↦ μ) := Cardinal.sum_le_sum _ _ hF_card
    _ = ℵ₀ * μ := by simp [Cardinal.sum_const]
    _ = μ := Cardinal.mul_eq_right hμ_inf hμ_inf Cardinal.aleph0_ne_zero
  exact ⟨T, hST, by rintro _ ⟨x, _, rfl⟩; exact x.2, hSne.mono hST, hTdir,
    (Cardinal.mk_image_le (f := (Subtype.val : D → P)) (s := U)).trans hU_card⟩

/-- **Iwamura's Directed-Decomposition Theorem**: every uncountable directed subset `D` of a
preorder is the union of a monotone `(#D).ord.ToType`-indexed chain of nonempty directed subsets
`B α ⊆ D`, each of cardinality strictly smaller than `#D`. -/
theorem iwamura_directedOn_decomposition {P : Type u} [Preorder P] {D : Set P}
    (hdir : DirectedOn (· ≤ ·) D) (hunc : ¬ D.Countable) :
    ∃ B : (#D).ord.ToType → Set P, Monotone B ∧
      (∀ α, B α ⊆ D ∧ (B α).Nonempty ∧ DirectedOn (· ≤ ·) (B α) ∧ #(B α) < #D) ∧
      (⋃ α, B α) = D := by
  classical
  let κ : Cardinal.{u} := #D
  have hκ_gt : ℵ₀ < κ :=
    Cardinal.aleph0_lt_mk_iff.mpr (not_countable_iff.mp fun hc ↦ hunc (Set.countable_coe_iff.mp hc))
  obtain ⟨e⟩ := Cardinal.eq.mp (show #κ.ord.ToType =
    #D by rw [Cardinal.mk_toType, Cardinal.card_ord])
  have hIic_lt : ∀ α : κ.ord.ToType, #(Set.Iic α) < κ := fun α ↦ by
    have hsub : Set.Iic α = insert α (Set.Iio α) := by ext β; simp
    rw [hsub]
    exact (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt hκ_gt.le (Cardinal.card_Iio_ord_toType_lt α)
        (one_lt_aleph0.trans hκ_gt))
  let Good (α : κ.ord.ToType) (A : Set P) : Prop :=
    A ⊆ D ∧ A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧ (e α : P) ∈ A ∧ #A ≤ max ℵ₀ #(Set.Iic α)
  have hrec_step : ∀ (α : κ.ord.ToType) (f : ∀ β < α, {A : Set P // Good β A}),
      {A : Set P // Good α A ∧ ∀ β (h : β < α), (f β h).1 ⊆ A} := by
    intro α f
    let S : Set P := {(e α : P)} ∪ ⋃ (β : {β // β < α}), (f β.1 β.2).1
    have hSD : S ⊆ D := fun x hx ↦ hx.elim (fun h ↦ (mem_singleton_iff.mp h) ▸ (e α).2)
      (fun h ↦ let ⟨β, hxβ⟩ := mem_iUnion.mp h; (f β.1 β.2).2.1 hxβ)
    let μ : Cardinal.{u} := max ℵ₀ #(Set.Iic α)
    have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
    have hS_le : #S ≤ μ := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      have hsing : #({(e α : P)} : Set P) ≤ μ := by simpa using (one_le_aleph0.trans hμ_inf)
      have hU_le : #(⋃ (β : {β // β < α}), (f β.1 β.2).1) ≤ μ := calc
        #(⋃ (β : {β // β < α}), (f β.1 β.2).1)
            ≤ Cardinal.sum (fun β : {β // β < α} ↦ #((f β.1 β.2).1)) :=
              Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : {β // β < α} ↦ μ) := Cardinal.sum_le_sum _ _ fun β ↦
            (f β.1 β.2).2.2.2.2.2.trans
              (max_le_max_left _ (Cardinal.mk_le_mk_of_subset (Set.Iic_subset_Iic.mpr β.2.le)))
        _ = #{β : κ.ord.ToType // β < α} * μ := by simp [Cardinal.sum_const]
        _ ≤ μ * μ := mul_le_mul' ((Cardinal.mk_le_mk_of_subset (s := Set.Iio α) (t := Set.Iic α)
            Set.Iio_subset_Iic_self).trans (le_max_right _ _)) le_rfl
        _ = μ := Cardinal.mul_eq_self hμ_inf
      exact (add_le_add hsing hU_le).trans_eq (Cardinal.add_eq_self hμ_inf)
    have hcl := exists_directedOn_closure_card_le hSD ⟨(e α : P), Or.inl rfl⟩ hdir
    let T := hcl.choose; have hT := hcl.choose_spec
    exact ⟨T, ⟨hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.1 (Or.inl rfl),
      hT.2.2.2.2.trans (max_le hμ_inf hS_le)⟩,
      fun β hβα _ hx ↦ hT.1 (Or.inr (mem_iUnion.mpr ⟨⟨β, hβα⟩, hx⟩))⟩
  let B : κ.ord.ToType → Set P := WellFounded.fix wellFounded_lt fun α f ↦
    if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (f β hβ) then
      (hrec_step α fun β hβ ↦ ⟨f β hβ, h β hβ⟩).1
    else D
  have hB_good : ∀ α, Good α (B α) ∧ ∀ β < α, B β ⊆ B α := fun α ↦ by
    induction α using WellFoundedLT.induction with
    | ind α ihα =>
      have hfix : B α =
          (if h : ∀ β : κ.ord.ToType, β < α → Good β (B β) then
            (hrec_step α fun β hβ ↦ ⟨B β, h β hβ⟩).1
          else D) := WellFounded.fix_eq _ _ α
      have hBeq : B α = (hrec_step α fun β hβ ↦ ⟨B β, (ihα β hβ).1⟩).1 := by
        rw [hfix]
        split_ifs with hcond
        · rfl
        · exact False.elim (hcond fun β hβ ↦ (ihα β hβ).1)
      exact hBeq ▸ (hrec_step α fun β hβ ↦ ⟨B β, (ihα β hβ).1⟩).2
  refine ⟨B, fun _ _ hαβ ↦ hαβ.eq_or_lt.elim (fun h ↦ h ▸ Subset.rfl) (fun h ↦ (hB_good _).2 _ h),
    fun α ↦ ⟨(hB_good α).1.1, (hB_good α).1.2.1, (hB_good α).1.2.2.1,
      (hB_good α).1.2.2.2.2.trans_lt (max_lt hκ_gt (hIic_lt α))⟩, ?_⟩
  refine Subset.antisymm (iUnion_subset fun α ↦ (hB_good α).1.1) fun d hd ↦
    mem_iUnion.mpr ⟨e.symm ⟨d, hd⟩, ?_⟩
  simpa using (hB_good (e.symm ⟨d, hd⟩)).1.2.2.2.1

private theorem exists_chainComplete_directed_lub_aux :
    ∀ (κ : Cardinal.{u}) {P : Type u} [ChainCompletePartialOrder P] {D : Set P},
      #D = κ → D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro P _ D hcard hne hdir
    classical
    by_cases hcnt : D.Countable
    · obtain ⟨c, hmono, hcD, hcof⟩ :=
        Order.exists_monotone_cofinal_of_countable_directedOn hne hdir hcnt
      let ch : NonemptyChain P := ⟨Set.range c, ⟨c 0, 0, rfl⟩, hmono.isChain_range⟩
      exact ⟨ChainCompletePartialOrder.cSup ch, (isLUB_range_iff_isLUB_of_cofinal hcD hcof _).mp
        ⟨fun _ hx ↦ ChainCompletePartialOrder.le_cSup ch _ hx,
          fun _ hb ↦ ChainCompletePartialOrder.cSup_le ch _ hb⟩⟩
    · obtain ⟨B, hB_mono, hB_prop, hB_union⟩ := iwamura_directedOn_decomposition hdir hcnt
      choose u hu using fun α ↦
        ih #(B α) (hcard ▸ (hB_prop α).2.2.2) rfl (hB_prop α).2.1 (hB_prop α).2.2.1
      have hu_mono : Monotone u := fun α β hαβ ↦
        (hu α).2 fun x hx ↦ (hu β).1 (hB_mono hαβ hx)
      obtain ⟨d₀, hd₀⟩ := hne
      obtain ⟨α₀, _⟩ := mem_iUnion.mp (hB_union.symm ▸ hd₀)
      let ch : NonemptyChain P := ⟨Set.range u, ⟨u α₀, α₀, rfl⟩, hu_mono.isChain_range⟩
      let w := ChainCompletePartialOrder.cSup ch
      refine ⟨w, fun d hd ↦ ?_, fun b hb ↦ ChainCompletePartialOrder.cSup_le ch b ?_⟩
      · obtain ⟨α, hdα⟩ := mem_iUnion.mp (hB_union.symm ▸ hd)
        exact ((hu α).1 hdα).trans (ChainCompletePartialOrder.le_cSup ch _ ⟨α, rfl⟩)
      · rintro _ ⟨α, rfl⟩; exact (hu α).2 fun x hx ↦ hb ((hB_prop α).1 hx)

/-- **Iwamura–Markowsky Directed-Supremum Theorem**: on any `[ChainCompletePartialOrder P]`,
every nonempty upward-directed subset `D : Set P` admits a least upper bound, proved via Iwamura's
cardinal-size directed decomposition. -/
theorem exists_chainComplete_directed_lub {P : Type*} [ChainCompletePartialOrder P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) : ∃ u : P, IsLUB D u :=
  exists_chainComplete_directed_lub_aux _ rfl hne hdir

end IwamuraMarkowsky

/-! ### Section 3: Brøndsted Order Principle & Ekeland's Principle via Bishop–Phelps Order -/

section BrondstedBishopPhelps

/-- The Bishop–Phelps cone relation `φ y + ε * dist x y ≤ φ x` on a type with distance. -/
def bishopPhelpsRel {X : Type*} [Dist X] (φ : X → ℝ) (ε : ℝ) (x y : X) : Prop :=
  φ y + ε * dist x y ≤ φ x

/-- Definitional unfolding of `bishopPhelpsRel`. -/
theorem bishopPhelpsRel_def {X : Type*} [Dist X] (φ : X → ℝ) (ε : ℝ) (x y : X) :
    bishopPhelpsRel φ ε x y = (φ y + ε * dist x y ≤ φ x) := by rfl

/-- Characterization of `bishopPhelpsRel`. -/
@[simp, grind =]
theorem bishopPhelpsRel_iff {X : Type*} [Dist X] {φ : X → ℝ} {ε : ℝ} {x y : X} :
    bishopPhelpsRel φ ε x y ↔ φ y + ε * dist x y ≤ φ x := by rfl

theorem bishopPhelpsRel_refl {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) (ε : ℝ) (x : X) :
    bishopPhelpsRel φ ε x x := by simp [bishopPhelpsRel_iff]

theorem bishopPhelpsRel_trans {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {x y z : X} (hxy : bishopPhelpsRel φ ε x y) (hyz : bishopPhelpsRel φ ε y z) :
    bishopPhelpsRel φ ε x z := by
  rw [bishopPhelpsRel_iff] at hxy hyz ⊢
  linarith [mul_le_mul_of_nonneg_left (dist_triangle x y z) hε]

theorem bishopPhelpsRel_antisymm {X : Type*} [MetricSpace X] {φ : X → ℝ} {ε : ℝ}
    (hε : 0 < ε) {x y : X} (hxy : bishopPhelpsRel φ ε x y) (hyx : bishopPhelpsRel φ ε y x) :
    x = y := by
  rw [bishopPhelpsRel_iff] at hxy hyx; rw [dist_comm y x] at hyx
  have hle : 2 * ε * dist x y ≤ 0 := by linarith
  have hnonneg : 0 ≤ 2 * ε * dist x y := by positivity
  rcases mul_eq_zero.mp (le_antisymm hle hnonneg) with h2ε | hdist
  · linarith
  · exact dist_eq_zero.mp hdist

theorem isClosed_bishopPhelpsRel_upperCone {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (ε : ℝ) (x : X) :
    IsClosed {y : X | bishopPhelpsRel φ ε x y} :=
  (hφ.add (continuous_const.mul (continuous_const.dist continuous_id)).lowerSemicontinuous
    ).isClosed_preimage (φ x)

/-- The Bishop–Phelps partial order on `[MetricSpace X]` associated with `φ : X → ℝ` and `0 < ε`. -/
@[instance_reducible]
def bishopPhelpsPartialOrder {X : Type*} [MetricSpace X] (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    PartialOrder X where
  le := bishopPhelpsRel φ ε
  le_refl x := bishopPhelpsRel_refl φ ε x
  le_trans _ _ _ := bishopPhelpsRel_trans hε.le
  le_antisymm _ _ := bishopPhelpsRel_antisymm hε

@[simp]
theorem bishopPhelpsPartialOrder_le_iff {X : Type*} [MetricSpace X] {φ : X → ℝ} {ε : ℝ}
    (hε : 0 < ε) {x y : X} :
    (bishopPhelpsPartialOrder φ hε).le x y ↔ bishopPhelpsRel φ ε x y := by rfl

/-- Wrapper type carrying the Bishop–Phelps partial order on `X` induced by `φ : X → ℝ` and
`ε : ℝ`. -/
@[ext]
structure BishopPhelpsPoint (X : Type*) (φ : X → ℝ) (ε : ℝ) where
  /-- The underlying point of `X`. -/
  val : X

/-- Equivalence between `BishopPhelpsPoint X φ ε` and `X`. -/
def bishopPhelpsPointEquiv (X : Type*) (φ : X → ℝ) (ε : ℝ) :
    BishopPhelpsPoint X φ ε ≃ X where
  toFun := @BishopPhelpsPoint.val X φ ε
  invFun := @BishopPhelpsPoint.mk X φ ε
  left_inv _ := rfl
  right_inv _ := rfl

instance instPartialOrderBishopPhelpsPoint {X : Type*} [MetricSpace X] {φ : X → ℝ} {ε : ℝ}
    [hε : Fact (0 < ε)] : PartialOrder (BishopPhelpsPoint X φ ε) where
  le a b := bishopPhelpsRel φ ε a.val b.val
  le_refl a := bishopPhelpsRel_refl φ ε a.val
  le_trans _ _ _ := bishopPhelpsRel_trans hε.out.le
  le_antisymm _ _ hab hba := BishopPhelpsPoint.ext (bishopPhelpsRel_antisymm hε.out hab hba)

@[simp, grind =]
theorem bishopPhelpsPoint_le_iff {X : Type*} [MetricSpace X] {φ : X → ℝ} {ε : ℝ}
    [Fact (0 < ε)] {a b : BishopPhelpsPoint X φ ε} :
    a ≤ b ↔ bishopPhelpsRel φ ε a.val b.val := by rfl

/-- **Brøndsted's General Metric-Order Maximal Element Theorem**: on a complete metric space `X`,
let `P : PartialOrder X` be any partial order with closed upper cones `{y | P.le x y}` whose
ordering is controlled by a bounded-below function `φ : X → ℝ` via
`P.le x y → φ y + c * dist x y ≤ φ x` (`0 < c`). Then every `x₀ : X` lies below a `P`-maximal
element `y : X`. -/
theorem brondsted_order_maximalElement {X : Type*} [MetricSpace X] [CompleteSpace X]
    (P : PartialOrder X) {φ : X → ℝ} (hbdd : BddBelow (Set.range φ)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ ⦃x y : X⦄, P.le x y → φ y + c * dist x y ≤ φ x)
    (hclosed : ∀ x : X, IsClosed {y : X | P.le x y}) (x₀ : X) :
    ∃ y : X, P.le x₀ y ∧ @IsMax X P.toLE y ∧ ∀ z : X, P.le y z → z = y := by
  classical
  let S : X → Set X := fun a ↦ {b : X | P.le a b}
  have hS_self (a : X) : a ∈ S a := P.le_refl a
  have hS_trans {a b d : X} (hab : b ∈ S a) (hbd : d ∈ S b) : d ∈ S a := P.le_trans a b d hab hbd
  have hnext (a : X) {δ : ℝ} (hδ : 0 < δ) : ∃ b ∈ S a, ∀ d ∈ S b, c * dist b d ≤ δ := by
    have hne : (φ '' S a).Nonempty := ⟨φ a, a, hS_self a, rfl⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
    refine ⟨b, hb, fun d hd ↦ ?_⟩
    have hinf : sInf (φ '' S a) ≤ φ d :=
      csInf_le (hbdd.mono (image_subset_range _ _)) ⟨d, hS_trans hb hd, rfl⟩
    linarith [hle hd]
  choose next hnext_mem hnext_le using fun (a : X) (n : ℕ) ↦
    hnext a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let u : ℕ → X := fun n ↦ Nat.rec (next x₀ 0) (fun k a ↦ next a (k + 1)) n
  have hu_succ (n : ℕ) : u (n + 1) = next (u n) (n + 1) := rfl
  have hu_le (n : ℕ) : ∀ d ∈ S (u n), c * dist (u n) d ≤ 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero =>
      intro d hd
      change c * dist (next x₀ 0) d ≤ _
      simpa using hnext_le x₀ 0 d hd
    | succ k => simpa [hu_succ k] using hnext_le (u k) (k + 1)
  have hu_mono {m n : ℕ} (h : n ≤ m) : u m ∈ S (u n) := by
    induction h with
    | refl => exact hS_self _
    | step _ ih => exact hS_trans ih (hu_succ _ ▸ hnext_mem _ _)
  have hu_dist {m n : ℕ} (h : n ≤ m) : dist (u n) (u m) ≤ 1 / ((n : ℝ) + 1) / c := by
    rw [le_div_iff₀ hc, mul_comm]; exact hu_le n _ (hu_mono h)
  have hb : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) / c) Filter.atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const c
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ (fun _ _ h ↦ hu_dist h) hb)
  have hyS (n : ℕ) : y ∈ S (u n) :=
    (hclosed (u n)).mem_of_tendsto hy (Filter.eventually_atTop.mpr ⟨n, fun _ ↦ hu_mono⟩)
  have hmax : ∀ z : X, P.le y z → z = y := fun z hyz ↦ by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hb)) hy
    rw [le_div_iff₀ hc, mul_comm]; exact hu_le n z (hS_trans (hyS n) hyz)
  refine ⟨y, hS_trans (hnext_mem x₀ 0) (hyS 0), ?_, hmax⟩
  intro z hz; rw [hmax z hz]

/-- **Brøndsted's Order Principle via the Brézis–Browder Order Principle**: alternative proof
deriving `brondsted_order_maximalElement` from `Order.exists_le_and_isMax_of_strictAnti_bddBelow`
(`PaperLib.Order.BrezisBrowder.Basic`) and monotone convergence (`tendsto_atTop_ciInf`). -/
theorem brondsted_order_maximalElement_of_brezisBrowder {X : Type*} [MetricSpace X]
    [CompleteSpace X] (P : PartialOrder X) {φ : X → ℝ} (hbdd : BddBelow (Set.range φ)) {c : ℝ}
    (hc : 0 < c) (hle : ∀ ⦃x y : X⦄, P.le x y → φ y + c * dist x y ≤ φ x)
    (hclosed : ∀ x : X, IsClosed {y : X | P.le x y}) (x₀ : X) :
    ∃ y : X, P.le x₀ y ∧ @IsMax X P.toLE y ∧ ∀ z : X, P.le y z → z = y := by
  let _ : PartialOrder X := P
  have hanti : StrictAnti φ := fun x y hxy ↦ by
    obtain ⟨hle_xy, hnle_yx⟩ := lt_iff_le_not_ge.mp hxy
    have hne : x ≠ y := fun h ↦ hnle_yx (h ▸ P.le_refl x)
    have hpos : 0 < c * dist x y := mul_pos hc (dist_pos.mpr hne)
    linarith [hle hle_xy]
  have hchain : ∀ u : ℕ → X, Monotone u → ∃ z : X, ∀ n : ℕ, u n ≤ z := by
    intro u hu
    have hφ_anti : Antitone (φ ∘ u) := fun m n hmn ↦ by
      have hnonneg : 0 ≤ c * dist (u m) (u n) := mul_nonneg hc.le dist_nonneg
      have hstep : φ (u n) + c * dist (u m) (u n) ≤ φ (u m) := hle (hu hmn)
      change φ (u n) ≤ φ (u m)
      linarith
    have hcauchy_φ : CauchySeq (φ ∘ u) :=
      (tendsto_atTop_ciInf hφ_anti (hbdd.mono (range_comp_subset_range _ _))).cauchySeq
    have hcauchy_u : CauchySeq u := by
      rw [Metric.cauchySeq_iff] at hcauchy_φ ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_φ (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rcases le_total m n with hmn | hnm
      · have hdiff : c * dist (u m) (u n) ≤ φ (u m) - φ (u n) := by linarith [hle (hu hmn)]
        have hlt : φ (u m) - φ (u n) < c * ε :=
          (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)
        exact lt_of_mul_lt_mul_left (hdiff.trans_lt hlt) hc.le
      · have hdiff : c * dist (u m) (u n) ≤ φ (u n) - φ (u m) := by
          rw [dist_comm]; linarith [hle (hu hnm)]
        have hlt : φ (u n) - φ (u m) < c * ε :=
          (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn m hm)
        exact lt_of_mul_lt_mul_left (hdiff.trans_lt hlt) hc.le
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy_u
    exact ⟨y, fun n ↦ (hclosed (u n)).mem_of_tendsto hy (Filter.eventually_atTop.mpr ⟨n,
      fun _ h ↦ hu h⟩)⟩
  obtain ⟨y, hx₀y, hmax⟩ := Order.exists_le_and_isMax_of_strictAnti_bddBelow hanti hchain
    (hbdd.mono (image_subset_range φ (Set.Ici x₀)))
  exact ⟨y, hx₀y, hmax, fun z hz ↦ P.le_antisymm z y (hmax hz) hz⟩

/-- **Ekeland's Variational Principle via the Bishop–Phelps Order**: deduced directly by applying
`brondsted_order_maximalElement` to `bishopPhelpsPartialOrder φ hε`. -/
theorem ekeland_variationalPrinciple_bishopPhelpsOrder {X : Type*} [MetricSpace X]
    [CompleteSpace X] {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    {ε : ℝ} (hε : 0 < ε) (x₀ : X) :
    ∃ y : X, bishopPhelpsRel φ ε x₀ y ∧
      @IsMax X (bishopPhelpsPartialOrder φ hε).toLE y ∧
      (∀ z : X, bishopPhelpsRel φ ε y z → z = y) ∧
      ∀ z : X, z ≠ y → φ y < φ z + ε * dist y z := by
  obtain ⟨y, hx₀y, hmax, huniq⟩ := brondsted_order_maximalElement (bishopPhelpsPartialOrder φ hε)
    hbdd hε (fun _ _ h ↦ h) (fun x ↦ isClosed_bishopPhelpsRel_upperCone hφ ε x) x₀
  refine ⟨y, hx₀y, hmax, huniq, fun z hzy ↦ ?_⟩
  by_contra! hle
  exact hzy (huniq z hle)

/-- **Caristi's Fixed-Point Theorem** deduced in 3 lines from
`ekeland_variationalPrinciple_bishopPhelpsOrder`. -/
theorem caristi_fixedPoint_of_bishopPhelpsOrder {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ)) {ε : ℝ}
    (hε : 0 < ε) {T : X → X} (hT : ∀ x : X, bishopPhelpsRel φ ε x (T x)) (x₀ : X) :
    ∃ y : X, bishopPhelpsRel φ ε x₀ y ∧ T y = y := by
  obtain ⟨y, hy, _, huniq, _⟩ := ekeland_variationalPrinciple_bishopPhelpsOrder hφ hbdd hε x₀
  exact ⟨y, hy, huniq (T y) (hT y)⟩

/-- **Two-parameter rescaled Ekeland variational principle** via the Bishop–Phelps partial order
of slope `ε / lam`. -/
theorem ekeland_twoParam_bishopPhelpsOrder {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X} (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y : X, bishopPhelpsRel φ (ε / lam) x₀ y ∧ φ y ≤ φ x₀ ∧ dist x₀ y ≤ lam ∧
      ∀ z : X, z ≠ y → φ y < φ z + (ε / lam) * dist y z := by
  have hslope : 0 < ε / lam := div_pos hε hlam
  obtain ⟨y, hy, _, _, hstrict⟩ :=
    ekeland_variationalPrinciple_bishopPhelpsOrder hφ hbdd hslope x₀
  have hle_val : φ y + (ε / lam) * dist x₀ y ≤ φ x₀ := hy
  have hφy : φ y ≤ φ x₀ := by nlinarith [hslope.le, @dist_nonneg _ _ x₀ y]
  have hdist : dist x₀ y ≤ lam := by
    have hinf : ⨅ z, φ z ≤ φ y := ciInf_le hbdd y
    have hmul : (ε / lam) * dist x₀ y ≤ ε := by linarith
    have hdiv : dist x₀ y ≤ ε / (ε / lam) := (le_div_iff₀' hslope).mpr hmul
    simpa [div_div_eq_mul_div, mul_div_cancel_left₀ _ hε.ne'] using hdiv
  exact ⟨y, hy, hφy, hdist, hstrict⟩

/-- Equivalence bridge between the Bishop–Phelps order formulation and `TauCeti`'s Ekeland
variational conclusion (`LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist`). -/
theorem ekeland_bishopPhelpsOrder_iff_tauCeti {X : Type*} [MetricSpace X] (φ : X → ℝ)
    (ε : ℝ) (x₀ : X) :
    (∃ y : X, bishopPhelpsRel φ ε x₀ y ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist y z) ↔
      (∃ y : X, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y) := by
  constructor <;> rintro ⟨y, h₁, h₂⟩ <;> refine ⟨y, ?_, fun z hzy ↦ ?_⟩
  · simpa only [bishopPhelpsRel_iff, dist_comm y x₀] using h₁
  · simpa only [dist_comm z y] using h₂ z hzy
  · simpa only [bishopPhelpsRel_iff, dist_comm x₀ y] using h₁
  · simpa only [dist_comm y z] using h₂ z hzy

/-- Direct derivation of `TauCeti`'s Ekeland statement from
`ekeland_variationalPrinciple_bishopPhelpsOrder`. -/
theorem ekeland_tauCeti_of_bishopPhelpsOrder {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    {ε : ℝ} (hε : 0 < ε) (x₀ : X) :
    ∃ y : X, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y :=
  (ekeland_bishopPhelpsOrder_iff_tauCeti φ ε x₀).mp <|
    let ⟨y, hy, _, _, hstrict⟩ := ekeland_variationalPrinciple_bishopPhelpsOrder hφ hbdd hε x₀
    ⟨y, hy, hstrict⟩

/-- Derivation of `ekeland_variationalPrinciple_bishopPhelpsOrder` from `TauCeti`'s
`LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist`. -/
theorem ekeland_bishopPhelpsOrder_of_tauCeti {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    {ε : ℝ} (hε : 0 < ε) (x₀ : X) :
    ∃ y : X, bishopPhelpsRel φ ε x₀ y ∧
      (∀ z : X, bishopPhelpsRel φ ε y z → z = y) ∧
      ∀ z : X, z ≠ y → φ y < φ z + ε * dist y z := by
  obtain ⟨y, hle, hstrict⟩ := hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hε x₀
  refine ⟨y, by simpa only [bishopPhelpsRel_iff, dist_comm x₀ y] using hle, fun z hz ↦ ?_,
    fun z hzy ↦ by simpa only [dist_comm y z] using hstrict z hzy⟩
  by_contra hzy
  have := hstrict z hzy
  rw [bishopPhelpsRel_iff, dist_comm y z] at hz
  linarith

end BrondstedBishopPhelps

/-! ### Section 4: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/- Choice-free Pataraia non-vacuity witness on `Set ℕ`: `pataraiaConstructiveLfp` evaluates
the even-number generator `S ↦ insert 0 ((· + 2) '' S)` to `{n : ℕ | Even n}`. -/
example :
    let evenStep : Set ℕ →o Set ℕ :=
      ⟨fun S ↦ insert 0 ((· + 2) '' S), fun _ _ h ↦ insert_subset_insert (image_mono h)⟩
    pataraiaConstructiveLfp evenStep = {n : ℕ | Even n} ∧
      ({n : ℕ | Even n} : Set ℕ).Nonempty ∧ (1 : ℕ) ∉ ({n : ℕ | Even n} : Set ℕ) := by
  intro evenStep
  have hevenStep_apply : ∀ S : Set ℕ, evenStep S = insert 0 ((· + 2) '' S) := fun _ ↦ rfl
  have hlfp : pataraiaConstructiveLfp evenStep = {n : ℕ | Even n} := by
    apply le_antisymm
    · refine pataraiaConstructiveLfp_le fun k hk ↦ ?_
      rw [hevenStep_apply] at hk
      rcases hk with rfl | ⟨m, hm, rfl⟩
      · exact Even.zero
      · exact hm.add (by decide : Even 2)
    · intro n hn
      obtain ⟨k, rfl⟩ := hn
      induction k with
      | zero =>
        rw [← map_pataraiaConstructiveLfp evenStep, hevenStep_apply]
        exact Or.inl rfl
      | succ k ih =>
        rw [← map_pataraiaConstructiveLfp evenStep, hevenStep_apply]
        refine Or.inr ⟨k + k, ih, by dsimp only; omega⟩
  exact ⟨hlfp, ⟨0, Even.zero⟩, by decide⟩

/- Teichmüller–Tukey non-vacuity witness: divisibility chains `{C : Set ℕ | IsChain (· ∣ ·) C}`
form a family of finite character, so `{1, 2}` extends to a maximal divisibility chain `M`
strictly between `{1, 2}` and `Set.univ`. -/
example :
    Order.IsOfFiniteCharacter {C : Set ℕ | IsChain (· ∣ ·) C} ∧
      ∃ M : Set ℕ, ({1, 2} : Set ℕ) ⊆ M ∧ Maximal (IsChain (· ∣ ·)) M ∧
        ({1, 2} : Set ℕ) ⊂ M ∧ (3 : ℕ) ∉ M := by
  have hfin : Order.IsOfFiniteCharacter {C : Set ℕ | IsChain (· ∣ ·) C} :=
    isOfFiniteCharacter_isChain (· ∣ ·)
  have h12 : IsChain (· ∣ ·) ({1, 2} : Set ℕ) := by
    intro a ha b hb _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Or.inl dvd_rfl | exact Or.inl (one_dvd 2) | exact Or.inr (one_dvd 2)
  obtain ⟨M, hsub, hmax⟩ := (teichmullerTukey_finiteCharacter_chainComplete hfin).2.2 {1, 2} h12
  have h2M : (2 : ℕ) ∈ M := hsub (by simp)
  have h3not : (3 : ℕ) ∉ M := fun h3M ↦ by
    rcases hmax.1 h2M h3M (by decide : (2 : ℕ) ≠ 3) with h23 | h32 <;>
      exact absurd (by assumption) (by decide)
  have hne : M ≠ ({1, 2} : Set ℕ) := by
    intro hEq
    have hch124 : IsChain (· ∣ ·) ({1, 2, 4} : Set ℕ) := by
      intro a ha b hb _
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact Or.inl dvd_rfl | exact Or.inl (one_dvd _) | exact Or.inr (one_dvd _) |
          exact Or.inl (by decide) | exact Or.inr (by decide)
    have hsub124 : M ⊆ ({1, 2, 4} : Set ℕ) := fun x hx ↦ by
      rw [hEq] at hx; rcases hx with rfl | rfl <;> simp
    have h4_in : (4 : ℕ) ∈ ({1, 2} : Set ℕ) := hEq ▸ (hmax.2 hch124 hsub124) (by simp)
    simp at h4_in
  exact ⟨hfin, M, hsub, hmax, ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩, h3not⟩

/- Positive Bishop–Phelps / Brøndsted–Ekeland witness on `ℝ`: for `φ x = x ^ 2` and `ε = 1 / 2`,
`x₀ = 1` is not maximal whereas `y = 0` is maximal in `bishopPhelpsPartialOrder`. -/
example :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let hε : (0 : ℝ) < 1 / 2 := by norm_num
    bishopPhelpsRel φ (1 / 2) 1 0 ∧ (1 : ℝ) ≠ 0 ∧
      ¬ @IsMax ℝ (bishopPhelpsPartialOrder φ hε).toLE 1 ∧
      @IsMax ℝ (bishopPhelpsPartialOrder φ hε).toLE 0 ∧
      ∀ z : ℝ, bishopPhelpsRel φ (1 / 2) 0 z → z = 0 := by
  intro φ hε
  have h10 : bishopPhelpsRel φ (1 / 2) 1 0 := by
    rw [bishopPhelpsRel_iff, Real.dist_eq]; norm_num [φ]
  have hmax0 : ∀ z : ℝ, bishopPhelpsRel φ (1 / 2) 0 z → z = 0 := by
    intro z hz
    rw [bishopPhelpsRel_iff, Real.dist_eq] at hz
    have : z ^ 2 + (1 / 2 : ℝ) * |0 - z| ≤ 0 := by simpa [φ] using hz
    have h1 : 0 ≤ z ^ 2 := sq_nonneg z
    have h2 : 0 ≤ (1 / 2 : ℝ) * |0 - z| := by positivity
    exact sq_eq_zero_iff.mp (by linarith)
  refine ⟨h10, one_ne_zero, fun h1 ↦ one_ne_zero (hmax0 1 (h1 h10)), fun z hz ↦ ?_, hmax0⟩
  rw [hmax0 z hz]; exact bishopPhelpsRel_refl φ (1 / 2) 0

/- Negative sharpness witness (a): at `ε = 0`, `bishopPhelpsRel` for the constant function `0`
on `ℝ` fails antisymmetry. -/
example :
    bishopPhelpsRel (fun _ : ℝ ↦ (0 : ℝ)) 0 0 1 ∧
      bishopPhelpsRel (fun _ : ℝ ↦ (0 : ℝ)) 0 1 0 ∧ (0 : ℝ) ≠ 1 ∧
      ¬ (∀ a b : ℝ, bishopPhelpsRel (fun _ : ℝ ↦ (0 : ℝ)) 0 a b →
        bishopPhelpsRel (fun _ : ℝ ↦ (0 : ℝ)) 0 b a → a = b) := by
  have h01 : bishopPhelpsRel (fun _ : ℝ ↦ (0 : ℝ)) 0 0 1 := by simp [bishopPhelpsRel_iff]
  have h10 : bishopPhelpsRel (fun _ : ℝ ↦ (0 : ℝ)) 0 1 0 := by simp [bishopPhelpsRel_iff]
  exact ⟨h01, h10, zero_ne_one, fun h ↦ zero_ne_one (h 0 1 h01 h10)⟩

/- Negative sharpness witness (b): on the incomplete metric space `Set.Ioo (0 : ℝ) 1`, the
continuous bounded-below function `φ x = (x : ℝ)` with `ε = 1 / 2` admits no maximal element in
the Bishop–Phelps order. -/
example :
    let φ : Set.Ioo (0 : ℝ) 1 → ℝ := fun x ↦ (x : ℝ)
    let hε : (0 : ℝ) < 1 / 2 := by norm_num
    LowerSemicontinuous φ ∧ BddBelow (Set.range φ) ∧
      ∀ y : Set.Ioo (0 : ℝ) 1,
        (∃ z : Set.Ioo (0 : ℝ) 1, z ≠ y ∧ bishopPhelpsRel φ (1 / 2) y z) ∧
          ¬ @IsMax (Set.Ioo (0 : ℝ) 1) (bishopPhelpsPartialOrder φ hε).toLE y := by
  intro φ hε
  refine ⟨continuous_subtype_val.lowerSemicontinuous, ⟨0, ?_⟩, fun y ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩; exact y.2.1.le
  · have hy_pos : (0 : ℝ) < y.1 := y.2.1; have hy_lt : y.1 < 1 := y.2.2
    let z : Set.Ioo (0 : ℝ) 1 := ⟨y.1 / 2, by linarith, by linarith⟩
    have hzy : z ≠ y := fun h ↦ by have : y.1 / 2 = y.1 := congrArg Subtype.val h; linarith
    have hyz : bishopPhelpsRel φ (1 / 2) y z := by
      rw [bishopPhelpsRel_iff, Subtype.dist_eq, Real.dist_eq]
      have habs : |y.1 - y.1 / 2| = y.1 / 2 := by
        rw [show y.1 - y.1 / 2 = y.1 / 2 by ring, abs_of_pos (by linarith)]
      change y.1 / 2 + (1 / 2 : ℝ) * |y.1 - y.1 / 2| ≤ y.1
      rw [habs]; linarith
    exact ⟨⟨z, hzy, hyz⟩, fun hmax ↦ hzy (bishopPhelpsRel_antisymm hε (hmax hyz) hyz)⟩

end Witnesses

end Order.PataraiaAntimatroidSikorski
