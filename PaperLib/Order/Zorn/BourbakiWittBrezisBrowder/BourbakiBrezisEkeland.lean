/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.ChainComplete
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.TeichmullerTukey
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Bourbaki–Witt Fixed Points, Choice Equivalences, Brézis–Browder Ordering, and Ekeland

This module develops four interconnected pillars of order-theoretic fixed-point and variational
theory in a unified, universe-polymorphic setting under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bourbaki–Witt Fixed-Point Theorem via Extremal Towers**: Using `ChainCompletePartialOrder`
   and the minimal admissible tower `ChainCompletePartialOrder.bot a f`, we prove zero-axiom
   constructive admissibility (`tower_isAdmissible`), minimality (`tower_subset_of_admissible`),
   splitting (`tower_splitting_of_em`), extreme-point characterization
   (`tower_isExtremePt_of_em`, `mem_tower_iff_isExtremePt_of_em`), chain totality
   (`tower_isChain_of_em`), strict well-foundedness (`tower_wellFounded_of_em`), and fixed-point
   theorems parameterized explicitly by propositional excluded middle `(hEM : ∀ p : Prop, p ∨ ¬ p)`
   with zero Lean axioms, then instantiate them classically and transfer to
   `Order.IsChainComplete`.
2. **Choice Equivalence Web**: Universe-polymorphic formulations of Zorn's maximal principle,
   Hausdorff's chain principle, the Teichmüller–Tukey finite-character principle, and Kuratowski's
   union principle, together with direct cyclic implications, the Bourbaki–Witt plus choice
   derivation `bourbakiWitt_choice_to_hausdorff`, TFAE webs, and pairwise equivalences.
3. **Brézis–Browder Countable-Selection Ordering Principle**: Explicit `Nat.rec` greedy sequence
   selection (`brezisBrowder_monotoneEntropy_greedySeq`), sharp chain-bounded stabilization and
   maximal-element theorems for monotone and antitone real-valued functionals.
4. **Ekeland's Variational Principle via the Bishop–Phelps Partial Order**: Non-orphan reducible
   partial order `bishopPhelpsPartialOrder`, Cauchy and limit-upper-bound theory for
   `≤_{BP}`-monotone sequences under completeness and lower semicontinuity, and direct derivations
   of the local and two-parameter Ekeland principles from Brézis–Browder (reusing
   `TauCeti.Topology.MetricSpace.Ekeland` for the global principle).

## Main definitions

* `PaperLib.Order.Zorn.ZornMaximalPrinciple`: universe-polymorphic Zorn maximal principle.
* `PaperLib.Order.Zorn.HausdorffChainPrinciple`: universe-polymorphic Hausdorff chain principle.
* `PaperLib.Order.Zorn.TukeyFiniteCharacterPrinciple`: universe-polymorphic Teichmüller–Tukey
  finite-character principle.
* `PaperLib.Order.Zorn.KuratowskiUnionPrinciple`: universe-polymorphic Kuratowski union principle.
* `PaperLib.Order.Zorn.bishopPhelpsPartialOrder`: reducible Bishop–Phelps partial order on a
  metric space induced by `φ : X → ℝ` and slope `c > 0`.

## Main results

* `PaperLib.Order.Zorn.tower_isAdmissible`,
  `PaperLib.Order.Zorn.tower_subset_of_admissible`,
  `PaperLib.Order.Zorn.tower_mem_map_of_mem`,
  `PaperLib.Order.Zorn.tower_splitting_of_em`,
  `PaperLib.Order.Zorn.tower_isExtremePt_of_em`,
  `PaperLib.Order.Zorn.mem_tower_iff_isExtremePt_of_em`,
  `PaperLib.Order.Zorn.tower_isChain_of_em`,
  `PaperLib.Order.Zorn.tower_wellFounded_of_em`,
  `PaperLib.Order.Zorn.bourbakiWitt_inflationaryChainComplete_fix_above_of_em`,
  `PaperLib.Order.Zorn.bourbakiWitt_inflationaryChainComplete_fix_of_em`,
  `PaperLib.Order.Zorn.bourbakiWitt_monotone_leastFixedPoint_of_em`: zero-axiom Bourbaki–Witt
  tower and fixed-point theorems parameterized by explicit excluded middle `hEM`.
* `PaperLib.Order.Zorn.tower_wellFounded`,
  `PaperLib.Order.Zorn.bourbakiWitt_inflationaryChainComplete_fix_above`,
  `PaperLib.Order.Zorn.bourbakiWitt_monotone_leastFixedPoint`,
  `PaperLib.Order.Zorn.bourbakiWitt_isChainComplete_fix_above`,
  `PaperLib.Order.Zorn.bourbakiWitt_isChainComplete_fix`,
  `PaperLib.Order.Zorn.bourbakiWitt_isChainComplete_monotone_leastFixedPoint`: classical and
  `Order.IsChainComplete` Bourbaki–Witt fixed-point theorems.
* `PaperLib.Order.Zorn.isOfFiniteCharacter_isChain`,
  `PaperLib.Order.Zorn.hausdorff_to_zorn`, `PaperLib.Order.Zorn.zorn_to_tukey`,
  `PaperLib.Order.Zorn.tukey_to_hausdorff`,
  `PaperLib.Order.Zorn.bourbakiWitt_choice_to_hausdorff`,
  `PaperLib.Order.Zorn.hausdorff_to_kuratowski`,
  `PaperLib.Order.Zorn.kuratowski_to_hausdorff`,
  `PaperLib.Order.Zorn.zorn_hausdorff_tukey_tfae`,
  `PaperLib.Order.Zorn.zorn_hausdorff_tukey_kuratowski_tfae`: equivalence web of choice
  principles.
* `PaperLib.Order.Zorn.brezisBrowder_monotoneEntropy_greedySeq`,
  `PaperLib.Order.Zorn.brezisBrowder_monotoneEntropy_stabilizes_sharp`,
  `PaperLib.Order.Zorn.brezisBrowder_monotoneEntropy_stabilizes`,
  `PaperLib.Order.Zorn.brezisBrowder_antitoneEntropy_stabilizes_sharp`,
  `PaperLib.Order.Zorn.brezisBrowder_antitoneEntropy_stabilizes`,
  `PaperLib.Order.Zorn.brezisBrowder_monotoneEntropy_maximalElem_sharp`,
  `PaperLib.Order.Zorn.brezisBrowder_monotoneEntropy_maximalElem`,
  `PaperLib.Order.Zorn.brezisBrowder_monotoneEntropy_maximalElem_range`,
  `PaperLib.Order.Zorn.brezisBrowder_antitoneEntropy_maximalElem_sharp`,
  `PaperLib.Order.Zorn.brezisBrowder_antitoneEntropy_maximalElem`,
  `PaperLib.Order.Zorn.brezisBrowder_antitoneEntropy_maximalElem_range`: Brézis–Browder
  stabilization and maximal-element principles.
* `PaperLib.Order.Zorn.bishopPhelpsPartialOrder_le_iff`,
  `PaperLib.Order.Zorn.bishopPhelpsPartialOrder_lt_iff`,
  `PaperLib.Order.Zorn.bishopPhelps_neg_strictMono`,
  `PaperLib.Order.Zorn.bishopPhelps_monotone_cauchySeq`,
  `PaperLib.Order.Zorn.bishopPhelps_monotone_tendsto_and_le`,
  `PaperLib.Order.Zorn.ekelandVariational_of_brezisBrowder_local`,
  `PaperLib.Order.Zorn.ekelandTwoParam_of_brezisBrowder`: Bishop–Phelps order API and local and
  two-parameter Ekeland variational principles derived from Brézis–Browder.

## References

* [Serge Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics **211**,
  Springer, 2002, Appendix 2, §2 (Bourbaki–Witt fixed-point theorem via extremal towers),
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Ch. 5 (Zorn's
  lemma, Hausdorff's maximal principle, Teichmüller–Tukey, and Kuratowski equivalences),
  ISBN 978-3-540-44085-7.
* Haïm Brézis and Felix E. Browder, *A general principle on ordered sets in nonlinear functional
  analysis*, Adv. Math. **21** (1976), no. 3, 355–364.
* Ivar Ekeland, *On the variational principle*, J. Math. Anal. Appl. **47** (1974), 324–353.
* Robert R. Phelps, *Convex Functions, Monotone Operators and Differentiability*, 2nd ed.,
  Lecture Notes in Mathematics **1364**, Springer-Verlag, Berlin, 1993, Chapter 3.

## Tags

Bourbaki–Witt, Zorn's lemma, Hausdorff's maximal principle, Teichmüller–Tukey, Kuratowski,
Brézis–Browder, Bishop–Phelps, Ekeland variational principle
-/

public section

universe u

namespace PaperLib.Order.Zorn

open Set Filter
open scoped Topology

/-! ### 1. Bourbaki–Witt Fixed-Point Theorem via Extremal Tower (Zero Axioms from `hEM`) -/

/-- The minimal admissible set `ChainCompletePartialOrder.bot a f` is admissible for any
inflationary map `f`, proved with zero Lean axioms. -/
theorem tower_isAdmissible {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P}
    (hf : ∀ x : P, x ≤ f x) :
    ChainCompletePartialOrder.IsAdmissible a f (ChainCompletePartialOrder.bot a f) where
  base_isLeast :=
    ⟨fun _ hs ↦ hs.base_isLeast.1, fun _ hy ↦
      hy (Set.Ici a) (ChainCompletePartialOrder.ici_isAdmissible hf)⟩
  image_self_subset_self := by
    rintro _ ⟨y, hy, rfl⟩ s hs
    exact hs.image_self_subset_self ⟨y, hy s hs, rfl⟩
  cSup_mem := fun c hc s hs ↦ hs.cSup_mem c fun _ hz ↦ hc hz s hs

/-- Every admissible set containing `a` and closed under `f` and chain suprema contains the
minimal admissible tower `ChainCompletePartialOrder.bot a f`, with zero Lean axioms. -/
theorem tower_subset_of_admissible {P : Type*} [ChainCompletePartialOrder P] {a : P}
    {f : P → P} {s : Set P} (hs : ChainCompletePartialOrder.IsAdmissible a f s) :
    ChainCompletePartialOrder.bot a f ⊆ s :=
  fun _ hx ↦ hx s hs

/-- The minimal admissible tower is closed under `f`, with zero Lean axioms. -/
theorem tower_mem_map_of_mem {P : Type*} [ChainCompletePartialOrder P] {a : P} {f : P → P}
    (hf : ∀ x : P, x ≤ f x) {y : P} (hy : y ∈ ChainCompletePartialOrder.bot a f) :
    f y ∈ ChainCompletePartialOrder.bot a f :=
  (tower_isAdmissible a hf).image_self_subset_self ⟨y, hy, rfl⟩

/-- Splitting property for extreme points of the minimal admissible tower, proved directly from
explicit propositional excluded middle `hEM` with zero Lean axioms. -/
theorem tower_splitting_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] {a : P} {f : P → P} (hf : ∀ x : P, x ≤ f x) {y : P}
    (hy : ChainCompletePartialOrder.IsExtremePt a f y) :
    ∀ z ∈ ChainCompletePartialOrder.bot a f, z ≤ y ∨ f y ≤ z := by
  let S : Set P := {z ∈ ChainCompletePartialOrder.bot a f | z ≤ y ∨ f y ≤ z}
  have hS : ChainCompletePartialOrder.IsAdmissible a f S := by
    refine ChainCompletePartialOrder.IsAdmissible.mk ?_ ?_ ?_
    -- Step 1: `a` is the least element of `S`.
    · exact ⟨⟨(tower_isAdmissible a hf).base_isLeast.1,
        Or.inl ((tower_isAdmissible a hf).base_isLeast.2 hy.mem_bot)⟩,
        fun _ hz ↦ (tower_isAdmissible a hf).base_isLeast.2 hz.1⟩
    -- Step 2: `S` is closed under `f`.
    · rintro _ ⟨z, ⟨hz, hzy | hyz⟩, rfl⟩
      · refine ⟨tower_mem_map_of_mem hf hz, ?_⟩
        rcases hEM (y ≤ z) with hyz | hnyz
        · right
          have hzy_eq : z = y := le_antisymm hzy hyz
          exact Eq.ndrec (motive := fun w ↦ f y ≤ f w) (le_refl (f y)) hzy_eq.symm
        · left
          exact hy.map_le_of_mem_of_lt hz (lt_of_le_not_ge hzy hnyz)
      · exact ⟨tower_mem_map_of_mem hf hz, Or.inr (le_trans hyz (hf z))⟩
    -- Step 3: `S` is closed under nonempty chain suprema.
    · intro c hc
      refine ⟨(tower_isAdmissible a hf).cSup_mem c fun _ hz ↦ (hc hz).1, ?_⟩
      rcases hEM (∃ z ∈ c.carrier, ¬ z ≤ y) with ⟨z, hz, hnzy⟩ | hno
      · right
        have hfyz : f y ≤ z := (hc hz).2.elim (fun hle ↦ False.elim (hnzy hle)) id
        exact le_trans hfyz (ChainCompletePartialOrder.le_cSup c z hz)
      · left
        refine ChainCompletePartialOrder.cSup_le c y fun z hz ↦ ?_
        rcases hEM (z ≤ y) with hzy | hnzy
        · exact hzy
        · exact False.elim (hno ⟨z, hz, hnzy⟩)
  exact fun z hz ↦ (tower_subset_of_admissible hS hz).2

private lemma tower_isExtremePt_succ_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] {a : P} {f : P → P} (hf : ∀ x : P, x ≤ f x) {y : P}
    (hy : ChainCompletePartialOrder.IsExtremePt a f y) :
    ChainCompletePartialOrder.IsExtremePt a f (f y) := by
  refine ⟨tower_mem_map_of_mem hf hy.mem_bot, ?_⟩
  intro z hz hzy
  rcases tower_splitting_of_em hEM hf hy z hz with hle | hge
  · rcases hEM (y ≤ z) with hyz | hnyz
    · have heq : z = y := le_antisymm hle hyz
      exact Eq.ndrec (motive := fun w ↦ f w ≤ f y) (le_refl (f y)) heq.symm
    · exact le_trans (hy.map_le_of_mem_of_lt hz (lt_of_le_not_ge hle hnyz)) (hf y)
  · exact False.elim (not_lt_of_ge hge hzy)

private lemma tower_isExtremePt_cSup_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] {a : P} {f : P → P} (hf : ∀ x : P, x ≤ f x)
    (c : NonemptyChain P)
    (hc : ↑c ⊆ {y | ChainCompletePartialOrder.IsExtremePt a f y}) :
    ChainCompletePartialOrder.IsExtremePt a f (ChainCompletePartialOrder.cSup c) := by
  have hs_bot : ChainCompletePartialOrder.cSup c ∈ ChainCompletePartialOrder.bot a f :=
    (tower_isAdmissible a hf).cSup_mem c fun _ hz ↦ (hc hz).mem_bot
  refine ⟨hs_bot, ?_⟩
  intro y hy hys
  rcases hEM (∃ z ∈ c.carrier, ¬ f z ≤ y) with ⟨z, hz, hnf⟩ | hno
  · have hyz : y ≤ z :=
      (tower_splitting_of_em hEM hf (hc hz) y hy).elim id (fun h ↦ False.elim (hnf h))
    rcases hEM (z ≤ y) with hzy | hnzy
    · have heq : y = z := le_antisymm hyz hzy
      rcases tower_splitting_of_em hEM hf (hc hz)
          (ChainCompletePartialOrder.cSup c) hs_bot with hsz | hfzs
      · have hsy : ChainCompletePartialOrder.cSup c ≤ y :=
          Eq.ndrec (motive := fun w ↦ ChainCompletePartialOrder.cSup c ≤ w) hsz heq.symm
        exact False.elim (not_lt_of_ge hsy hys)
      · exact Eq.ndrec (motive := fun w ↦ f w ≤ ChainCompletePartialOrder.cSup c)
          hfzs heq.symm
    · exact le_trans ((hc hz).map_le_of_mem_of_lt hy (lt_of_le_not_ge hyz hnzy))
        (ChainCompletePartialOrder.le_cSup c z hz)
  · have hle_y : ChainCompletePartialOrder.cSup c ≤ y := by
      refine ChainCompletePartialOrder.cSup_le c y fun z hz ↦ ?_
      rcases hEM (f z ≤ y) with hfy | hnfy
      · exact le_trans (hf z) hfy
      · exact False.elim (hno ⟨z, hz, hnfy⟩)
    exact False.elim (not_lt_of_ge hle_y hys)

/-- Every element of `ChainCompletePartialOrder.bot a f` is an extreme point, proved from
explicit excluded middle `hEM` with zero Lean axioms. -/
theorem tower_isExtremePt_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∀ y ∈ ChainCompletePartialOrder.bot a f, ChainCompletePartialOrder.IsExtremePt a f y := by
  let S : Set P := {y | ChainCompletePartialOrder.IsExtremePt a f y}
  have hS : ChainCompletePartialOrder.IsAdmissible a f S := by
    refine ChainCompletePartialOrder.IsAdmissible.mk ?_ ?_ ?_
    · refine ⟨⟨(tower_isAdmissible a hf).base_isLeast.1, ?_⟩,
        fun _ hy ↦ (tower_isAdmissible a hf).base_isLeast.2 hy.mem_bot⟩
      intro z hz hza
      exact False.elim (not_lt_of_ge ((tower_isAdmissible a hf).base_isLeast.2 hz) hza)
    · rintro _ ⟨y, hy, rfl⟩
      exact tower_isExtremePt_succ_of_em hEM hf hy
    · exact tower_isExtremePt_cSup_of_em hEM hf
  exact fun y hy ↦ tower_subset_of_admissible hS hy

/-- Membership in `ChainCompletePartialOrder.bot a f` coincides with the extreme-point property,
with zero Lean axioms given `hEM`. -/
theorem mem_tower_iff_isExtremePt_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) {y : P} :
    y ∈ ChainCompletePartialOrder.bot a f ↔ ChainCompletePartialOrder.IsExtremePt a f y :=
  ⟨fun hy ↦ tower_isExtremePt_of_em hEM a hf y hy, fun hy ↦ hy.mem_bot⟩

/-- The minimal admissible tower `ChainCompletePartialOrder.bot a f` is totally ordered (`IsChain`),
proved from explicit excluded middle `hEM` with zero Lean axioms. -/
theorem tower_isChain_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    IsChain (· ≤ ·) (ChainCompletePartialOrder.bot a f) := by
  intro y hy z hz _
  have hy_ext := tower_isExtremePt_of_em hEM a hf y hy
  rcases tower_splitting_of_em hEM hf hy_ext z hz with hzy | hfyz
  · exact Or.inr hzy
  · exact Or.inl (le_trans (hf y) hfyz)

private lemma tower_acc_succ_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) {y : P}
    (hy : y ∈ ChainCompletePartialOrder.bot a f)
    (hacc : Acc (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) ⟨y, hy⟩) :
    ∃ hfy : f y ∈ ChainCompletePartialOrder.bot a f,
      Acc (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) ⟨f y, hfy⟩ := by
  let r : ChainCompletePartialOrder.bot a f → ChainCompletePartialOrder.bot a f → Prop :=
    fun u v ↦ (u : P) < v
  have hfy_bot : f y ∈ ChainCompletePartialOrder.bot a f := tower_mem_map_of_mem hf hy
  refine ⟨hfy_bot, Acc.intro (⟨f y, hfy_bot⟩ : ChainCompletePartialOrder.bot a f) fun u hu ↦ ?_⟩
  have hy_ext := tower_isExtremePt_of_em hEM a hf y hy
  rcases tower_splitting_of_em hEM hf hy_ext u.1 u.2 with huy | hfuy
  · rcases hEM (y ≤ u.1) with hyu | hnyu
    · have heq : (⟨u.1, u.2⟩ : ChainCompletePartialOrder.bot a f) = ⟨y, hy⟩ := by
        have huv : u.1 = y := le_antisymm huy hyu
        cases u with
        | mk val prop =>
          subst huv
          rfl
      exact Eq.ndrec (motive := fun w ↦ Acc r w) hacc heq.symm
    · exact Acc.inv hacc (lt_of_le_not_ge huy hnyu)
  · exact False.elim (not_lt_of_ge hfuy hu)

private lemma tower_acc_cSup_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x)
    (c : NonemptyChain P)
    (hc : ↑c ⊆ {y : P | ∃ hy : y ∈ ChainCompletePartialOrder.bot a f,
      Acc (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) ⟨y, hy⟩}) :
    ∃ hm : ChainCompletePartialOrder.cSup c ∈ ChainCompletePartialOrder.bot a f,
      Acc (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v)
        ⟨ChainCompletePartialOrder.cSup c, hm⟩ := by
  have hm_bot : ChainCompletePartialOrder.cSup c ∈ ChainCompletePartialOrder.bot a f :=
    (tower_isAdmissible a hf).cSup_mem c fun z hz ↦ (hc hz).1
  refine ⟨hm_bot,
    Acc.intro (⟨ChainCompletePartialOrder.cSup c, hm_bot⟩ :
      ChainCompletePartialOrder.bot a f) fun u hu ↦ ?_⟩
  rcases hEM (∃ z ∈ c.carrier, ¬ z ≤ u.1) with ⟨z, hz, hnzu⟩ | hno
  · obtain ⟨hz_bot, hacc_z⟩ := hc hz
    have hz_ext := tower_isExtremePt_of_em hEM a hf z hz_bot
    have huz : u.1 ≤ z :=
      (tower_splitting_of_em hEM hf hz_ext u.1 u.2).elim id
        (fun h ↦ False.elim (hnzu (le_trans (hf z) h)))
    exact Acc.inv hacc_z (lt_of_le_not_ge huz hnzu)
  · have hm_le_u : ChainCompletePartialOrder.cSup c ≤ u.1 := by
      refine ChainCompletePartialOrder.cSup_le c u.1 fun z hz ↦ ?_
      rcases hEM (z ≤ u.1) with hzu | hnzu
      · exact hzu
      · exact False.elim (hno ⟨z, hz, hnzu⟩)
    exact False.elim (not_lt_of_ge hm_le_u hu)

/-- Strict order `(u : P) < v` on the minimal admissible tower `ChainCompletePartialOrder.bot a f`
is well-founded, proved from explicit excluded middle `hEM` with zero Lean axioms. -/
theorem tower_wellFounded_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    WellFounded (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) := by
  let r : ChainCompletePartialOrder.bot a f → ChainCompletePartialOrder.bot a f → Prop :=
    fun u v ↦ (u : P) < v
  let S : Set P := {y : P | ∃ hy : y ∈ ChainCompletePartialOrder.bot a f, Acc r ⟨y, hy⟩}
  have ha_bot : a ∈ ChainCompletePartialOrder.bot a f :=
    (tower_isAdmissible a hf).base_isLeast.1
  have hS : ChainCompletePartialOrder.IsAdmissible a f S := by
    refine ChainCompletePartialOrder.IsAdmissible.mk ?_ ?_ ?_
    · refine ⟨⟨ha_bot,
        Acc.intro (⟨a, ha_bot⟩ : ChainCompletePartialOrder.bot a f) fun u hu ↦ ?_⟩, ?_⟩
      · exact False.elim
          (not_lt_of_ge ((tower_isAdmissible a hf).base_isLeast.2 u.2) hu)
      · rintro y ⟨hy, _⟩
        exact (tower_isAdmissible a hf).base_isLeast.2 hy
    · rintro _ ⟨y, ⟨hy, hacc⟩, rfl⟩
      exact tower_acc_succ_of_em hEM a hf hy hacc
    · exact tower_acc_cSup_of_em hEM a hf
  refine WellFounded.intro fun u ↦ ?_
  obtain ⟨_, hacc⟩ := tower_subset_of_admissible hS u.2
  exact hacc

/-- Bourbaki–Witt fixed-point theorem above a basepoint `a`, avoiding the Axiom of Choice
(zero Lean axioms given `hEM`). -/
theorem bourbakiWitt_inflationaryChainComplete_fix_above_of_em (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, a ≤ x ∧ f x = x := by
  let c : NonemptyChain P :=
    ⟨ChainCompletePartialOrder.bot a f, ⟨a, (tower_isAdmissible a hf).base_isLeast.1⟩,
      tower_isChain_of_em hEM a hf⟩
  let x : P := ChainCompletePartialOrder.cSup c
  have hx_bot : x ∈ ChainCompletePartialOrder.bot a f :=
    (tower_isAdmissible a hf).cSup_mem c fun _ h ↦ h
  have hfx_bot : f x ∈ ChainCompletePartialOrder.bot a f :=
    tower_mem_map_of_mem hf hx_bot
  exact ⟨x, ChainCompletePartialOrder.le_cSup c a (tower_isAdmissible a hf).base_isLeast.1,
    le_antisymm (ChainCompletePartialOrder.le_cSup c (f x) hfx_bot) (hf x)⟩

/-- Bourbaki–Witt fixed-point theorem on a nonempty chain-complete partial order, avoiding the
Axiom of Choice (zero Lean axioms given `hEM`). -/
theorem bourbakiWitt_inflationaryChainComplete_fix_of_em (hEM : ∀ p : Prop, p ∨ ¬ p)
    {P : Type*} [ChainCompletePartialOrder P] [Nonempty P] {f : P → P}
    (hf : ∀ x : P, x ≤ f x) : ∃ x : P, f x = x := by
  obtain ⟨a⟩ := ‹Nonempty P›
  obtain ⟨x, _, hx⟩ := bourbakiWitt_inflationaryChainComplete_fix_above_of_em hEM a hf
  exact ⟨x, hx⟩

/-- Least fixed-point and least pre-fixed-point refinement of Bourbaki–Witt above `a` for a
monotone inflationary map, with zero Lean axioms given `hEM`. -/
theorem bourbakiWitt_monotone_leastFixedPoint_of_em (hEM : ∀ p : Prop, p ∨ ¬ p) {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf_prog : ∀ x : P, x ≤ f x)
    (hf_mono : Monotone f) :
    ∃ x : P, a ≤ x ∧ f x = x ∧
      IsLeast {y : P | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : P | a ≤ y ∧ f y = y} x := by
  -- Step 1: Take `x = cSup (bot a f)` and verify `a ≤ x` and `f x = x`.
  let c : NonemptyChain P :=
    ⟨ChainCompletePartialOrder.bot a f, ⟨a, (tower_isAdmissible a hf_prog).base_isLeast.1⟩,
      tower_isChain_of_em hEM a hf_prog⟩
  let x : P := ChainCompletePartialOrder.cSup c
  have hx_bot : x ∈ ChainCompletePartialOrder.bot a f :=
    (tower_isAdmissible a hf_prog).cSup_mem c fun _ h ↦ h
  have hax : a ≤ x :=
    ChainCompletePartialOrder.le_cSup c a (tower_isAdmissible a hf_prog).base_isLeast.1
  have hfx : f x = x :=
    le_antisymm
      (ChainCompletePartialOrder.le_cSup c (f x) (tower_mem_map_of_mem hf_prog hx_bot))
      (hf_prog x)
  -- Step 2: Show `bot a f` lies below every pre-fixed point `y ≥ a` by admissibility of
  -- `{z ∈ bot a f | z ≤ y}`.
  have hleast_pre : ∀ y : P, a ≤ y → f y ≤ y → x ≤ y := by
    intro y hay hfy
    let T : Set P := {z : P | z ∈ ChainCompletePartialOrder.bot a f ∧ z ≤ y}
    have hT : ChainCompletePartialOrder.IsAdmissible a f T := by
      refine ChainCompletePartialOrder.IsAdmissible.mk ?_ ?_ ?_
      · exact ⟨⟨(tower_isAdmissible a hf_prog).base_isLeast.1, hay⟩,
          fun _ hz ↦ (tower_isAdmissible a hf_prog).base_isLeast.2 hz.1⟩
      · rintro _ ⟨z, ⟨hz, hzy⟩, rfl⟩
        exact ⟨tower_mem_map_of_mem hf_prog hz, le_trans (hf_mono hzy) hfy⟩
      · intro d hd
        exact ⟨(tower_isAdmissible a hf_prog).cSup_mem d fun _ hz ↦ (hd hz).1,
          ChainCompletePartialOrder.cSup_le d y fun _ hz ↦ (hd hz).2⟩
    exact (tower_subset_of_admissible hT hx_bot).2
  refine ⟨x, hax, hfx, ⟨⟨hax, le_of_eq hfx⟩, fun y hy ↦ hleast_pre y hy.1 hy.2⟩,
    ⟨⟨hax, hfx⟩, fun y hy ↦ hleast_pre y hy.1 (le_of_eq hy.2)⟩⟩

/-- Classical instantiation: strict order on `ChainCompletePartialOrder.bot a f` is well-founded. -/
theorem tower_wellFounded {P : Type*} [ChainCompletePartialOrder P] (a : P) {f : P → P}
    (hf : ∀ x : P, x ≤ f x) :
    WellFounded (fun u v : ChainCompletePartialOrder.bot a f ↦ (u : P) < v) :=
  tower_wellFounded_of_em Classical.em a hf

/-- Classical Bourbaki–Witt fixed-point theorem above a basepoint `a`. -/
theorem bourbakiWitt_inflationaryChainComplete_fix_above {P : Type*}
    [ChainCompletePartialOrder P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, a ≤ x ∧ f x = x :=
  bourbakiWitt_inflationaryChainComplete_fix_above_of_em Classical.em a hf

/-- Classical least fixed-point theorem above `a` for monotone inflationary maps on a
`ChainCompletePartialOrder`. -/
theorem bourbakiWitt_monotone_leastFixedPoint {P : Type*} [ChainCompletePartialOrder P] (a : P)
    {f : P → P} (hf_prog : ∀ x : P, x ≤ f x) (hf_mono : Monotone f) :
    ∃ x : P, a ≤ x ∧ f x = x ∧
      IsLeast {y : P | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : P | a ≤ y ∧ f y = y} x :=
  bourbakiWitt_monotone_leastFixedPoint_of_em Classical.em a hf_prog hf_mono

@[instance_reducible]
private noncomputable def chainCompletePartialOrderOfIsChainComplete {P : Type*} [PartialOrder P]
    [Order.IsChainComplete P] : ChainCompletePartialOrder P where
  cSup c := Order.chainSup c.carrier c.Nonempty' c.isChain'
  le_cSup c _ hx := (Order.isLUB_chainSup c.Nonempty' c.isChain').1 hx
  cSup_le c _ hx := (Order.isLUB_chainSup c.Nonempty' c.isChain').2 hx

/-- Bourbaki–Witt fixed-point theorem above `a` for `Order.IsChainComplete` partial orders. -/
theorem bourbakiWitt_isChainComplete_fix_above {P : Type*} [PartialOrder P]
    [Order.IsChainComplete P] (a : P) {f : P → P} (hf : ∀ x : P, x ≤ f x) :
    ∃ x : P, a ≤ x ∧ f x = x := by
  let _ := chainCompletePartialOrderOfIsChainComplete (P := P)
  exact bourbakiWitt_inflationaryChainComplete_fix_above a hf

/-- Bourbaki–Witt fixed-point theorem for nonempty `Order.IsChainComplete` partial orders. -/
theorem bourbakiWitt_isChainComplete_fix {P : Type*} [PartialOrder P] [Order.IsChainComplete P]
    [Nonempty P] {f : P → P} (hf : ∀ x : P, x ≤ f x) : ∃ x : P, f x = x := by
  let _ := chainCompletePartialOrderOfIsChainComplete (P := P)
  exact ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary hf

/-- Least fixed-point refinement of Bourbaki–Witt above `a` for monotone inflationary maps on
`Order.IsChainComplete` partial orders. -/
theorem bourbakiWitt_isChainComplete_monotone_leastFixedPoint {P : Type*} [PartialOrder P]
    [Order.IsChainComplete P] (a : P) {f : P → P} (hf_prog : ∀ x : P, x ≤ f x)
    (hf_mono : Monotone f) :
    ∃ x : P, a ≤ x ∧ f x = x ∧
      IsLeast {y : P | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : P | a ≤ y ∧ f y = y} x := by
  let _ := chainCompletePartialOrderOfIsChainComplete (P := P)
  exact bourbakiWitt_monotone_leastFixedPoint a hf_prog hf_mono

/-! ### 2. Choice Equivalence Web (Zorn, Hausdorff, Teichmüller–Tukey, Bourbaki–Witt + AC) -/

/-- Zorn's maximal principle at universe level `u`. -/
@[expose] def ZornMaximalPrinciple : Prop :=
  ∀ {α : Type u} [PartialOrder α],
    (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m

/-- Characterization of `ZornMaximalPrinciple`. -/
theorem zornMaximalPrinciple_iff :
    ZornMaximalPrinciple.{u} ↔
      ∀ {α : Type u} [PartialOrder α],
        (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m :=
  Iff.rfl

/-- Hausdorff's maximal chain principle at universe level `u`. -/
@[expose] def HausdorffChainPrinciple : Prop :=
  ∀ {α : Type u} [PartialOrder α] (c : Set α),
    IsChain (· ≤ ·) c → ∃ M : Set α, c ⊆ M ∧ IsMaxChain (· ≤ ·) M

/-- Characterization of `HausdorffChainPrinciple`. -/
theorem hausdorffChainPrinciple_iff :
    HausdorffChainPrinciple.{u} ↔
      ∀ {α : Type u} [PartialOrder α] (c : Set α),
        IsChain (· ≤ ·) c → ∃ M : Set α, c ⊆ M ∧ IsMaxChain (· ≤ ·) M :=
  Iff.rfl

/-- The Teichmüller–Tukey finite-character principle at universe level `u`. -/
@[expose] def TukeyFiniteCharacterPrinciple : Prop :=
  ∀ {α : Type u} (F : Set (Set α)),
    Order.IsOfFiniteCharacter F → ∀ x ∈ F, ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m

/-- Characterization of `TukeyFiniteCharacterPrinciple`. -/
theorem tukeyFiniteCharacterPrinciple_iff :
    TukeyFiniteCharacterPrinciple.{u} ↔
      ∀ {α : Type u} (F : Set (Set α)),
        Order.IsOfFiniteCharacter F → ∀ x ∈ F, ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m :=
  Iff.rfl

/-- Kuratowski's chain-union maximality principle at universe level `u`. -/
@[expose] def KuratowskiUnionPrinciple : Prop :=
  ∀ {α : Type u} (ℱ : Set (Set α)),
    ℱ.Nonempty →
      (∀ c ⊆ ℱ, c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ ℱ) →
        ∃ M, Maximal (· ∈ ℱ) M

/-- Characterization of `KuratowskiUnionPrinciple`. -/
theorem kuratowskiUnionPrinciple_iff :
    KuratowskiUnionPrinciple.{u} ↔
      ∀ {α : Type u} (ℱ : Set (Set α)),
        ℱ.Nonempty →
          (∀ c ⊆ ℱ, c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ ℱ) →
            ∃ M, Maximal (· ∈ ℱ) M :=
  Iff.rfl

/-- Being a chain is a property of finite character. -/
theorem isOfFiniteCharacter_isChain (α : Type*) [LE α] :
    Order.IsOfFiniteCharacter {c : Set α | IsChain (· ≤ ·) c} := by
  intro c
  refine ⟨fun hc y hy _ ↦ hc.mono hy, fun hfin x hx y hy hne ↦ ?_⟩
  have hpair : IsChain (· ≤ ·) ({x, y} : Set α) := by
    refine hfin {x, y} ?_ (Set.toFinite _)
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  exact hpair (Set.mem_insert x {y}) (Set.mem_insert_of_mem x rfl) hne

/-- Direct derivation of Zorn's maximal principle from Hausdorff's chain principle. -/
theorem hausdorff_to_zorn : HausdorffChainPrinciple.{u} → ZornMaximalPrinciple.{u} := by
  intro hH α _ hchains
  obtain ⟨M, _, hM⟩ := hH (∅ : Set α) IsChain.empty
  obtain ⟨m, hm⟩ := hchains M hM.isChain
  refine ⟨m, fun y hmy ↦ ?_⟩
  have hchain_ins : IsChain (· ≤ ·) (insert y M) :=
    hM.isChain.insert fun _ hb _ ↦ Or.inr (le_trans (hm hb) hmy)
  have heq : M = insert y M :=
    (maximal_isChain_iff.mpr hM).eq_of_subset hchain_ins (Set.subset_insert y M)
  have hyM : y ∈ M := by
    rw [heq]
    exact Set.mem_insert y M
  exact hm hyM

/-- Direct derivation of the Teichmüller–Tukey lemma from Zorn's maximal principle. -/
theorem zorn_to_tukey : ZornMaximalPrinciple.{u} → TukeyFiniteCharacterPrinciple.{u} := by
  intro hZ α F hF x hx
  let S : Type u := {s : Set α // x ⊆ s ∧ s ∈ F}
  let _ : PartialOrder S := PartialOrder.lift Subtype.val Subtype.coe_injective
  have hchains : ∀ c : Set S, IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨⟨s₀, hxs₀, hs₀F⟩, hs₀c⟩
    · exact ⟨⟨x, Subset.rfl, hx⟩, fun _ h ↦ h.elim⟩
    · let U : Set α := ⋃₀ (Subtype.val '' c)
      have hxU : x ⊆ U :=
        hxs₀.trans (Set.subset_sUnion_of_mem ⟨⟨s₀, hxs₀, hs₀F⟩, hs₀c, rfl⟩)
      have hc_chain : IsChain (· ⊆ ·) (Subtype.val '' c) :=
        hc.image_of_map_rel (· ≤ ·) (· ⊆ ·) Subtype.val fun _ _ h ↦ h
      have hUF : U ∈ F := by
        refine (hF U).mpr fun y hyU hyfin ↦ ?_
        have hne_img : (Subtype.val '' c).Nonempty :=
          ⟨s₀, ⟨⟨s₀, hxs₀, hs₀F⟩, hs₀c, rfl⟩⟩
        obtain ⟨t, htimg, hyt⟩ :=
          DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
            hne_img hc_chain.directedOn hyfin hyU
        obtain ⟨⟨t', _, ht'F⟩, _, rfl⟩ := htimg
        exact (hF t').mp ht'F y hyt hyfin
      refine ⟨⟨U, hxU, hUF⟩, fun z hzc ↦ Set.subset_sUnion_of_mem ⟨z, hzc, rfl⟩⟩
  obtain ⟨⟨m, hxm, hmF⟩, hmmax⟩ := hZ hchains
  refine ⟨m, hxm, hmF, fun y hyF hmy ↦ ?_⟩
  exact hmmax (b := ⟨y, hxm.trans hmy, hyF⟩) hmy

/-- Direct derivation of Hausdorff's chain principle from the Teichmüller–Tukey lemma. -/
theorem tukey_to_hausdorff :
    TukeyFiniteCharacterPrinciple.{u} → HausdorffChainPrinciple.{u} := by
  intro hT α _ c hc
  obtain ⟨M, hcM, hM⟩ :=
    hT {s : Set α | IsChain (· ≤ ·) s} (isOfFiniteCharacter_isChain α) c hc
  exact ⟨M, hcM, maximal_isChain_iff.mp hM⟩

/-- Direct derivation of Hausdorff's chain principle from Bourbaki–Witt plus the Axiom of
Choice. -/
theorem bourbakiWitt_choice_to_hausdorff : HausdorffChainPrinciple.{u} := by
  classical
  intro α _ c hc
  -- Step 1: Equip `{s | c ⊆ s ∧ IsChain (· ≤ ·) s}` with union suprema for chains.
  let 𝒞 : Type u := {s : Set α // c ⊆ s ∧ IsChain (· ≤ ·) s}
  let _ : PartialOrder 𝒞 := PartialOrder.lift Subtype.val Subtype.coe_injective
  let _ : ChainCompletePartialOrder 𝒞 :=
    { cSup := fun d ↦
        ⟨⋃₀ (Subtype.val '' d.carrier),
          by
            obtain ⟨⟨s₀, hcs₀, hs₀⟩, hs₀d⟩ := d.Nonempty'
            exact hcs₀.trans (Set.subset_sUnion_of_mem ⟨⟨s₀, hcs₀, hs₀⟩, hs₀d, rfl⟩),
          by
            rintro a ⟨s₁, ⟨⟨u₁, _, hu₁⟩, hu₁d, rfl⟩, has₁⟩
              b ⟨s₂, ⟨⟨u₂, _, hu₂⟩, hu₂d, rfl⟩, hbs₂⟩ hab
            rcases d.isChain'.total hu₁d hu₂d with h12 | h21
            · exact hu₂ (h12 has₁) hbs₂ hab
            · exact hu₁ has₁ (h21 hbs₂) hab⟩
      le_cSup := fun d x hx ↦ Set.subset_sUnion_of_mem ⟨x, hx, rfl⟩
      cSup_le := fun d x hx ↦ Set.sUnion_subset fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hx y hy }
  -- Step 2: Apply Bourbaki–Witt to a choice-based strictly inflationary step map `f`.
  let f : 𝒞 → 𝒞 := fun s ↦ if h : ∃ t : 𝒞, s < t then Classical.choose h else s
  have hf : ∀ s : 𝒞, s ≤ f s := by
    intro s
    by_cases h : ∃ t : 𝒞, s < t
    · simp only [f, dite_eq_left h]
      exact (Classical.choose_spec h).le
    · simp only [f, dite_eq_right h, le_rfl]
  obtain ⟨M, hcM, hfM⟩ :=
    bourbakiWitt_inflationaryChainComplete_fix_above (⟨c, Subset.rfl, hc⟩ : 𝒞) hf
  -- Step 3: Deduce maximality of the fixed chain `M`.
  refine ⟨M.1, hcM, maximal_isChain_iff.mp ⟨M.2.2, fun t ht hMt ↦ ?_⟩⟩
  by_contra hnt
  have hlt : M < (⟨t, M.2.1.trans hMt, ht⟩ : 𝒞) :=
    lt_of_le_not_ge hMt fun hsub ↦ hnt hsub
  have hex : ∃ t' : 𝒞, M < t' := ⟨⟨t, M.2.1.trans hMt, ht⟩, hlt⟩
  have hlt_f : M < f M := by
    dsimp only [f]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  rw [hfM] at hlt_f
  exact lt_irrefl M hlt_f

/-- Direct derivation of Kuratowski's union principle from Hausdorff's chain principle. -/
theorem hausdorff_to_kuratowski :
    HausdorffChainPrinciple.{u} → KuratowskiUnionPrinciple.{u} := by
  intro hH α ℱ ⟨x₀, hx₀⟩ hclosed
  let _ : PartialOrder ℱ := PartialOrder.lift Subtype.val Subtype.coe_injective
  obtain ⟨M, hx₀M, hM⟩ := hH ({⟨x₀, hx₀⟩} : Set ℱ) Set.subsingleton_singleton.isChain
  have hM_sub : Subtype.val '' M ⊆ ℱ := by
    rintro _ ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hM_ne : (Subtype.val '' M).Nonempty := ⟨x₀, ⟨x₀, hx₀⟩, hx₀M rfl, rfl⟩
  have hM_chain : IsChain (· ⊆ ·) (Subtype.val '' M) :=
    hM.isChain.image_of_map_rel (· ≤ ·) (· ⊆ ·) Subtype.val fun _ _ h ↦ h
  let U : Set α := ⋃₀ (Subtype.val '' M)
  have hUℱ : U ∈ ℱ := hclosed (Subtype.val '' M) hM_sub hM_ne hM_chain
  refine ⟨U, hUℱ, fun V hV hUV ↦ ?_⟩
  have hchain_ins : IsChain (· ≤ ·) (insert ⟨V, hV⟩ M) := by
    refine hM.isChain.insert fun ⟨W, hW⟩ hWM _ ↦ Or.inr ?_
    have hWU : W ⊆ U := Set.subset_sUnion_of_mem ⟨(⟨W, hW⟩ : ℱ), hWM, rfl⟩
    exact hWU.trans hUV
  have heq : M = insert ⟨V, hV⟩ M :=
    (maximal_isChain_iff.mpr hM).eq_of_subset hchain_ins (Set.subset_insert ⟨V, hV⟩ M)
  have hVM : (⟨V, hV⟩ : ℱ) ∈ M := by
    rw [heq]
    exact Set.mem_insert _ _
  exact Set.subset_sUnion_of_mem ⟨⟨V, hV⟩, hVM, rfl⟩

/-- Direct derivation of Hausdorff's chain principle from Kuratowski's union principle. -/
theorem kuratowski_to_hausdorff :
    KuratowskiUnionPrinciple.{u} → HausdorffChainPrinciple.{u} := by
  intro hK α _ c hc
  let ℱ : Set (Set α) := {s : Set α | c ⊆ s ∧ IsChain (· ≤ ·) s}
  have hclosed : ∀ d ⊆ ℱ, d.Nonempty → IsChain (· ⊆ ·) d → ⋃₀ d ∈ ℱ := by
    intro d hd ⟨s₀, hs₀⟩ hd_chain
    refine ⟨(hd hs₀).1.trans (Set.subset_sUnion_of_mem hs₀), ?_⟩
    rintro a ⟨s₁, hs₁, has₁⟩ b ⟨s₂, hs₂, hbs₂⟩ hab
    rcases hd_chain.total hs₁ hs₂ with h12 | h21
    · exact (hd hs₂).2 (h12 has₁) hbs₂ hab
    · exact (hd hs₁).2 has₁ (h21 hbs₂) hab
  obtain ⟨M, ⟨hcM, hMchain⟩, hMmax⟩ := hK ℱ ⟨c, Subset.rfl, hc⟩ hclosed
  exact ⟨M, hcM, maximal_isChain_iff.mp ⟨hMchain, fun t ht hMt ↦ hMmax ⟨hcM.trans hMt, ht⟩ hMt⟩⟩

/-- Equivalence web: Zorn's maximal principle, Hausdorff's chain principle, and the
Teichmüller–Tukey finite-character principle are pairwise equivalent. -/
theorem zorn_hausdorff_tukey_tfae :
    List.TFAE
      [ZornMaximalPrinciple.{u}, HausdorffChainPrinciple.{u},
        TukeyFiniteCharacterPrinciple.{u}] := by
  tfae_have 1 → 3 := zorn_to_tukey.{u}
  tfae_have 3 → 2 := tukey_to_hausdorff.{u}
  tfae_have 2 → 1 := hausdorff_to_zorn.{u}
  tfae_finish

/-- Equivalence web extended with Kuratowski's chain-union maximality principle. -/
theorem zorn_hausdorff_tukey_kuratowski_tfae :
    List.TFAE
      [ZornMaximalPrinciple.{u}, HausdorffChainPrinciple.{u},
       TukeyFiniteCharacterPrinciple.{u}, KuratowskiUnionPrinciple.{u}] := by
  tfae_have 1 → 3 := zorn_to_tukey.{u}
  tfae_have 3 → 2 := tukey_to_hausdorff.{u}
  tfae_have 2 → 1 := hausdorff_to_zorn.{u}
  tfae_have 2 → 4 := hausdorff_to_kuratowski.{u}
  tfae_have 4 → 2 := kuratowski_to_hausdorff.{u}
  tfae_finish

/-- Zorn's maximal principle is equivalent to Hausdorff's chain principle. -/
theorem zorn_iff_hausdorff : ZornMaximalPrinciple.{u} ↔ HausdorffChainPrinciple.{u} :=
  zorn_hausdorff_tukey_tfae.out 1 2

/-- Hausdorff's chain principle is equivalent to the Teichmüller–Tukey finite-character
principle. -/
theorem hausdorff_iff_tukey : HausdorffChainPrinciple.{u} ↔ TukeyFiniteCharacterPrinciple.{u} :=
  zorn_hausdorff_tukey_tfae.out 2 3

/-- The Teichmüller–Tukey finite-character principle is equivalent to Zorn's maximal
principle. -/
theorem tukey_iff_zorn : TukeyFiniteCharacterPrinciple.{u} ↔ ZornMaximalPrinciple.{u} :=
  zorn_hausdorff_tukey_tfae.out 3 1

/-! ### 3. Brézis–Browder (Adv. Math. 1976) Countable-Selection Ordering Principle -/

private lemma exists_brezisBrowder_step {P : Type*} [Preorder P] {φ : P → ℝ}
    {x₀ : P} (hbdd : BddAbove (φ '' Set.Ici x₀)) (x : P) (hx : x₀ ≤ x) :
    ∃ y : P, x ≤ y ∧ φ x + sSup (φ '' Set.Ici x) ≤ 2 * φ y := by
  have hne : (φ '' Set.Ici x).Nonempty := ⟨φ x, x, le_rfl, rfl⟩
  have hbddx : BddAbove (φ '' Set.Ici x) :=
    hbdd.mono (Set.image_mono (Set.Ici_subset_Ici.mpr hx))
  have hle : φ x ≤ sSup (φ '' Set.Ici x) := le_csSup hbddx ⟨x, le_rfl, rfl⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨x, le_rfl, by linarith⟩
  · have hmid : (φ x + sSup (φ '' Set.Ici x)) / 2 < sSup (φ '' Set.Ici x) := by linarith
    obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hmid
    exact ⟨y, hy, by linarith⟩

/-- Recursive `Nat.rec` construction of a Brézis–Browder greedy monotone sequence `u : ℕ → P`
starting at `x₀` and achieving at least the midpoint of `φ (u n)` and `sSup (φ '' Set.Ici (u n))`
at each step. -/
theorem brezisBrowder_monotoneEntropy_greedySeq {P : Type*} [Preorder P] {φ : P → ℝ}
    {x₀ : P} (hbdd : BddAbove (φ '' Set.Ici x₀)) :
    ∃ u : ℕ → P, u 0 = x₀ ∧ Monotone u ∧
      ∀ n : ℕ, φ (u n) + sSup (φ '' Set.Ici (u n)) ≤ 2 * φ (u (n + 1)) := by
  let step : {p : P // x₀ ≤ p} → {p : P // x₀ ≤ p} := fun cur ↦
    let h := exists_brezisBrowder_step hbdd cur.1 cur.2
    ⟨Classical.choose h, cur.2.trans (Classical.choose_spec h).1⟩
  let seq : ℕ → {p : P // x₀ ≤ p} :=
    Nat.rec ⟨x₀, le_rfl⟩ (fun _ cur ↦ step cur)
  let u : ℕ → P := fun n ↦ (seq n).1
  have hstep_le : ∀ n : ℕ, u n ≤ u (n + 1) := by
    intro n
    change (seq n).1 ≤ (step (seq n)).1
    exact (Classical.choose_spec (exists_brezisBrowder_step hbdd (seq n).1 (seq n).2)).1
  have hstep_ent : ∀ n : ℕ, φ (u n) + sSup (φ '' Set.Ici (u n)) ≤ 2 * φ (u (n + 1)) := by
    intro n
    change φ (seq n).1 + sSup (φ '' Set.Ici (seq n).1) ≤ 2 * φ (step (seq n)).1
    exact (Classical.choose_spec (exists_brezisBrowder_step hbdd (seq n).1 (seq n).2)).2
  exact ⟨u, rfl, monotone_nat_of_le_succ hstep_le, hstep_ent⟩

/-- Sharp Brézis–Browder stabilization principle for monotone bounded-above functionals under the
`φ`-bounded countable chain upper-bound condition. -/
theorem brezisBrowder_monotoneEntropy_stabilizes_sharp {P : Type*} [Preorder P] {φ : P → ℝ}
    (hφ : Monotone φ)
    (hchain : ∀ u : ℕ → P, Monotone u → BddAbove (Set.range (φ ∘ u)) → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddAbove (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ ∀ y : P, m ≤ y → φ m = φ y := by
  -- Step 1: Extract the greedy monotone sequence `u` and an upper bound `m`.
  obtain ⟨u, hu0, humono, huent⟩ := brezisBrowder_monotoneEntropy_greedySeq hbdd
  have hbu : BddAbove (Set.range (φ ∘ u)) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB ⟨u n, hu0 ▸ humono (Nat.zero_le n), rfl⟩
  obtain ⟨m, hm⟩ := hchain u humono hbu
  have hx₀m : x₀ ≤ m := hu0 ▸ hm 0
  refine ⟨m, hx₀m, fun y hmy ↦ ?_⟩
  apply le_antisymm (hφ hmy)
  -- Step 2: Suppose `φ m < φ y`; the greedy bound forces a uniform positive increment.
  by_contra hlt
  have hpos : 0 < φ y - φ m := sub_pos.mpr (lt_of_not_ge hlt)
  have hstep_diff : ∀ n : ℕ, φ y - φ m ≤ φ (u (n + 1)) - φ (u n) := by
    intro n
    have hbdd_n : BddAbove (φ '' Set.Ici (u n)) :=
      hbdd.mono (Set.image_mono (Set.Ici_subset_Ici.mpr (hu0 ▸ humono (Nat.zero_le n))))
    have hy_sup : φ y ≤ sSup (φ '' Set.Ici (u n)) :=
      le_csSup hbdd_n ⟨y, (hm n).trans hmy, rfl⟩
    have hnext_m : φ (u (n + 1)) ≤ φ m := hφ (hm (n + 1))
    linarith [huent n]
  -- Step 3: Telescope to contradict boundedness by `φ m` via the Archimedean property.
  have htel : ∀ N : ℕ, φ x₀ + (N : ℝ) * (φ y - φ m) ≤ φ (u N) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, hu0, le_rfl]
    | succ k ih =>
      have hk := hstep_diff k
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((φ m - φ x₀) / (φ y - φ m))
  have hN' : φ m - φ x₀ < (N : ℝ) * (φ y - φ m) := (div_lt_iff₀ hpos).mp hN
  have hNm : φ (u N) ≤ φ m := hφ (hm N)
  linarith [htel N]

/-- Brézis–Browder stabilization principle for monotone bounded-above functionals when every
monotone sequence in `P` admits an upper bound. -/
theorem brezisBrowder_monotoneEntropy_stabilizes {P : Type*} [Preorder P] {φ : P → ℝ}
    (hφ : Monotone φ) (hchain : ∀ u : ℕ → P, Monotone u → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddAbove (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ ∀ y : P, m ≤ y → φ m = φ y :=
  brezisBrowder_monotoneEntropy_stabilizes_sharp hφ (fun u hu _ ↦ hchain u hu) hbdd

/-- Sharp Brézis–Browder stabilization principle for antitone bounded-below functionals under the
`φ`-bounded countable chain upper-bound condition. -/
theorem brezisBrowder_antitoneEntropy_stabilizes_sharp {P : Type*} [Preorder P] {φ : P → ℝ}
    (hφ : Antitone φ)
    (hchain : ∀ u : ℕ → P, Monotone u → BddBelow (Set.range (φ ∘ u)) → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddBelow (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ ∀ y : P, m ≤ y → φ m = φ y := by
  have hmono : Monotone (fun x ↦ -φ x) := fun _ _ h ↦ neg_le_neg (hφ h)
  have hbdd' : BddAbove ((fun x ↦ -φ x) '' Set.Ici x₀) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨-b, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (hb ⟨y, hy, rfl⟩)
  have hchain' : ∀ u : ℕ → P, Monotone u → BddAbove (Set.range ((fun x ↦ -φ x) ∘ u)) →
      ∃ z : P, ∀ n : ℕ, u n ≤ z := by
    intro u hu ⟨B, hB⟩
    refine hchain u hu ⟨-B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle : -φ (u n) ≤ B := hB ⟨n, rfl⟩
    change -B ≤ φ (u n)
    linarith
  obtain ⟨m, hm, hstab⟩ := brezisBrowder_monotoneEntropy_stabilizes_sharp hmono hchain' hbdd'
  exact ⟨m, hm, fun y hmy ↦ neg_inj.mp (hstab y hmy)⟩

/-- Brézis–Browder stabilization principle for antitone bounded-below functionals. -/
theorem brezisBrowder_antitoneEntropy_stabilizes {P : Type*} [Preorder P] {φ : P → ℝ}
    (hφ : Antitone φ) (hchain : ∀ u : ℕ → P, Monotone u → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddBelow (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ ∀ y : P, m ≤ y → φ m = φ y :=
  brezisBrowder_antitoneEntropy_stabilizes_sharp hφ (fun u hu _ ↦ hchain u hu) hbdd

/-- Sharp Brézis–Browder maximal-element theorem for strictly monotone functionals under the
`φ`-bounded countable chain condition. -/
theorem brezisBrowder_monotoneEntropy_maximalElem_sharp {P : Type*} [PartialOrder P] {φ : P → ℝ}
    (hφ : StrictMono φ)
    (hchain : ∀ u : ℕ → P, Monotone u → BddAbove (Set.range (φ ∘ u)) → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddAbove (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ IsMax m := by
  obtain ⟨m, hm, hstab⟩ :=
    brezisBrowder_monotoneEntropy_stabilizes_sharp hφ.monotone hchain hbdd
  refine ⟨m, hm, fun y hmy ↦ ?_⟩
  by_contra hny
  have hlt : m < y := lt_of_le_not_ge hmy hny
  exact ne_of_lt (hφ hlt) (hstab y hmy)

/-- Brézis–Browder maximal-element theorem on a partial order: if `φ : P → ℝ` is strictly
monotone, every monotone sequence has an upper bound, and `φ '' Set.Ici x₀` is bounded above,
then there is a maximal element `m ≥ x₀`. -/
theorem brezisBrowder_monotoneEntropy_maximalElem {P : Type*} [PartialOrder P] {φ : P → ℝ}
    (hφ : StrictMono φ) (hchain : ∀ u : ℕ → P, Monotone u → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddAbove (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ IsMax m :=
  brezisBrowder_monotoneEntropy_maximalElem_sharp hφ (fun u hu _ ↦ hchain u hu) hbdd

/-- Global bounded-above version of `brezisBrowder_monotoneEntropy_maximalElem`. -/
theorem brezisBrowder_monotoneEntropy_maximalElem_range {P : Type*} [PartialOrder P] {φ : P → ℝ}
    (hφ : StrictMono φ) (hchain : ∀ u : ℕ → P, Monotone u → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    (hbdd : BddAbove (Set.range φ)) (x₀ : P) :
    ∃ m : P, x₀ ≤ m ∧ IsMax m :=
  brezisBrowder_monotoneEntropy_maximalElem hφ hchain
    (hbdd.mono (Set.image_subset_range φ (Set.Ici x₀)))

/-- Sharp Brézis–Browder maximal-element dual for strictly antitone functionals bounded below on
`Set.Ici x₀`. -/
theorem brezisBrowder_antitoneEntropy_maximalElem_sharp {P : Type*} [PartialOrder P] {φ : P → ℝ}
    (hφ : StrictAnti φ)
    (hchain : ∀ u : ℕ → P, Monotone u → BddBelow (Set.range (φ ∘ u)) → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddBelow (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ IsMax m := by
  obtain ⟨m, hm, hstab⟩ :=
    brezisBrowder_antitoneEntropy_stabilizes_sharp hφ.antitone hchain hbdd
  refine ⟨m, hm, fun y hmy ↦ ?_⟩
  by_contra hny
  have hlt : m < y := lt_of_le_not_ge hmy hny
  exact ne_of_gt (hφ hlt) (hstab y hmy)

/-- Brézis–Browder maximal-element dual for strictly antitone functionals bounded below on
`Set.Ici x₀`. -/
theorem brezisBrowder_antitoneEntropy_maximalElem {P : Type*} [PartialOrder P] {φ : P → ℝ}
    (hφ : StrictAnti φ) (hchain : ∀ u : ℕ → P, Monotone u → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    {x₀ : P} (hbdd : BddBelow (φ '' Set.Ici x₀)) :
    ∃ m : P, x₀ ≤ m ∧ IsMax m :=
  brezisBrowder_antitoneEntropy_maximalElem_sharp hφ (fun u hu _ ↦ hchain u hu) hbdd

/-- Global bounded-below dual of `brezisBrowder_antitoneEntropy_maximalElem`. -/
theorem brezisBrowder_antitoneEntropy_maximalElem_range {P : Type*} [PartialOrder P] {φ : P → ℝ}
    (hφ : StrictAnti φ) (hchain : ∀ u : ℕ → P, Monotone u → ∃ z : P, ∀ n : ℕ, u n ≤ z)
    (hbdd : BddBelow (Set.range φ)) (x₀ : P) :
    ∃ m : P, x₀ ≤ m ∧ IsMax m :=
  brezisBrowder_antitoneEntropy_maximalElem hφ hchain
    (hbdd.mono (Set.image_subset_range φ (Set.Ici x₀)))

/-! ### 4. Ekeland's Variational Principle via the Bishop–Phelps Partial Order -/

/-- The Bishop–Phelps partial order on a metric space `X` induced by `φ : X → ℝ` and slope
`c > 0`, defined by `x ≤_{BP} y ↔ φ y + c * dist x y ≤ φ x`. Defined as an
`@[instance_reducible] def` so it never pollutes global typeclass synthesis. -/
@[instance_reducible]
def bishopPhelpsPartialOrder (X : Type*) [MetricSpace X] (φ : X → ℝ) {c : ℝ}
    (hc : 0 < c) : PartialOrder X where
  le x y := φ y + c * dist x y ≤ φ x
  le_refl x := by simp only [dist_self, mul_zero, add_zero, le_rfl]
  le_trans x y z hxy hyz := by
    have htri := dist_triangle x y z
    have hmul : c * dist x z ≤ c * (dist x y + dist y z) :=
      mul_le_mul_of_nonneg_left htri hc.le
    linarith
  le_antisymm x y hxy hyx := by
    rw [dist_comm] at hyx
    have hcd : c * dist x y ≤ 0 := by linarith
    have hd : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hcd hc
    exact dist_le_zero.mp hd

/-- Unfolding equivalence for the Bishop–Phelps partial order relation `≤_{BP}`. -/
@[simp]
theorem bishopPhelpsPartialOrder_le_iff {X : Type*} [MetricSpace X] (φ : X → ℝ) {c : ℝ}
    (hc : 0 < c) (x y : X) :
    @LE.le X (bishopPhelpsPartialOrder X φ hc).toLE x y ↔ φ y + c * dist x y ≤ φ x :=
  Iff.rfl

/-- Strict order characterization for the Bishop–Phelps partial order `<_{BP}`. -/
theorem bishopPhelpsPartialOrder_lt_iff {X : Type*} [MetricSpace X] (φ : X → ℝ) {c : ℝ}
    (hc : 0 < c) (x y : X) :
    @LT.lt X (bishopPhelpsPartialOrder X φ hc).toLT x y ↔
      x ≠ y ∧ φ y + c * dist x y ≤ φ x := by
  let _ := bishopPhelpsPartialOrder X φ hc
  change (x ≤ y ∧ ¬ y ≤ x) ↔ (x ≠ y ∧ φ y + c * dist x y ≤ φ x)
  constructor
  · rintro ⟨hxy, hnyx⟩
    refine ⟨?_, (bishopPhelpsPartialOrder_le_iff φ hc x y).mp hxy⟩
    rintro rfl
    exact hnyx le_rfl
  · rintro ⟨hne, hle⟩
    refine ⟨(bishopPhelpsPartialOrder_le_iff φ hc x y).mpr hle, ?_⟩
    intro hyx
    have hle' : x ≤ y := (bishopPhelpsPartialOrder_le_iff φ hc x y).mpr hle
    exact hne (le_antisymm hle' hyx)

/-- On `(X, ≤_{BP})`, the negated functional `fun x ↦ -φ x` is strictly monotone. -/
theorem bishopPhelps_neg_strictMono {X : Type*} [MetricSpace X] (φ : X → ℝ) {c : ℝ}
    (hc : 0 < c) :
    @StrictMono X ℝ (bishopPhelpsPartialOrder X φ hc).toPreorder _ (fun x ↦ -φ x) := by
  intro x y hxy
  obtain ⟨hne, hle⟩ := (bishopPhelpsPartialOrder_lt_iff φ hc x y).mp hxy
  have hpos : 0 < c * dist x y := mul_pos hc (dist_pos.mpr hne)
  linarith

private lemma dist_lt_of_bishopPhelps_le {X : Type*} [MetricSpace X] {φ : X → ℝ} {c : ℝ}
    (hc : 0 < c) {u : ℕ → X}
    (hu : @Monotone ℕ X _ (bishopPhelpsPartialOrder X φ hc).toPreorder u)
    {ε : ℝ} {m n : ℕ} (hmn : m ≤ n) (hdiff : dist (φ (u m)) (φ (u n)) < c * ε) :
    dist (u m) (u n) < ε := by
  have hbp : φ (u n) + c * dist (u m) (u n) ≤ φ (u m) :=
    (bishopPhelpsPartialOrder_le_iff φ hc (u m) (u n)).mp (hu hmn)
  rw [Real.dist_eq] at hdiff
  have hle_abs : φ (u m) - φ (u n) ≤ |φ (u m) - φ (u n)| := le_abs_self _
  have hmul : c * dist (u m) (u n) < c * ε := by linarith
  exact (mul_lt_mul_iff_right₀ hc).mp hmul

/-- Every `≤_{BP}`-monotone sequence `u : ℕ → X` with `φ ∘ u` bounded below is Cauchy. -/
theorem bishopPhelps_monotone_cauchySeq {X : Type*} [MetricSpace X] {φ : X → ℝ} {c : ℝ}
    (hc : 0 < c) {u : ℕ → X}
    (hu : @Monotone ℕ X _ (bishopPhelpsPartialOrder X φ hc).toPreorder u)
    (hbdd : BddBelow (Set.range (φ ∘ u))) : CauchySeq u := by
  have hanti : Antitone (φ ∘ u) := by
    intro m n hmn
    have hle := (bishopPhelpsPartialOrder_le_iff φ hc (u m) (u n)).mp (hu hmn)
    have hnn : 0 ≤ c * dist (u m) (u n) := mul_nonneg hc.le dist_nonneg
    change φ (u n) ≤ φ (u m)
    linarith
  have hcauchy : CauchySeq (φ ∘ u) := (tendsto_atTop_ciInf hanti hbdd).cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (c * ε) (mul_pos hc hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact dist_lt_of_bishopPhelps_le hc hu hmn (hN m hm n hn)
  · rw [dist_comm]
    exact dist_lt_of_bishopPhelps_le hc hu hnm (hN n hn m hm)

/-- When `X` is complete and `φ` is lower semicontinuous, every `≤_{BP}`-monotone sequence with
`φ ∘ u` bounded below converges to a limit `z : X` that is a `≤_{BP}`-upper bound of `u`. -/
theorem bishopPhelps_monotone_tendsto_and_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) {c : ℝ} (hc : 0 < c) {u : ℕ → X}
    (hu : @Monotone ℕ X _ (bishopPhelpsPartialOrder X φ hc).toPreorder u)
    (hbdd : BddBelow (Set.range (φ ∘ u))) :
    ∃ z : X, Tendsto u atTop (𝓝 z) ∧
      ∀ n : ℕ, @LE.le X (bishopPhelpsPartialOrder X φ hc).toLE (u n) z := by
  have hcauchy : CauchySeq u := bishopPhelps_monotone_cauchySeq hc hu hbdd
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, hz, fun n ↦ (bishopPhelpsPartialOrder_le_iff φ hc (u n) z).mpr ?_⟩
  have hdist : Tendsto (fun k ↦ dist (u n) (u k)) atTop (𝓝 (dist (u n) z)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hz
  have hle_r : ∀ r : ℝ, r < φ z → r + c * dist (u n) z ≤ φ (u n) := by
    intro r hr
    have hev_lsc : ∀ᶠ k in atTop, r < φ (u k) := hz.eventually (hφ z r hr)
    have hev_ge : ∀ᶠ k in atTop, n ≤ k := eventually_ge_atTop n
    have hev_bound : ∀ᶠ k in atTop, r + c * dist (u n) (u k) ≤ φ (u n) := by
      filter_upwards [hev_lsc, hev_ge] with k hkr hnk
      have hbp : φ (u k) + c * dist (u n) (u k) ≤ φ (u n) :=
        (bishopPhelpsPartialOrder_le_iff φ hc (u n) (u k)).mp (hu hnk)
      linarith
    have hlim : Tendsto (fun k ↦ r + c * dist (u n) (u k)) atTop
        (𝓝 (r + c * dist (u n) z)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hdist)
    exact le_of_tendsto hlim hev_bound
  by_contra hgt
  have hlt : φ (u n) - c * dist (u n) z < φ z := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  linarith [hle_r r hr2]

/-- Local Ekeland variational principle derived directly by applying
`brezisBrowder_monotoneEntropy_maximalElem_sharp` to `(X, ≤_{BP})` and `fun x ↦ -φ x`. -/
theorem ekelandVariational_of_brezisBrowder_local {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) {c : ℝ} (hc : 0 < c) {x₀ : X}
    (hbdd : BddBelow (φ '' {x : X | φ x + c * dist x₀ x ≤ φ x₀})) :
    ∃ y : X, φ y + c * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + c * dist z y := by
  let _ := bishopPhelpsPartialOrder X φ hc
  -- Step 1: Verify strict monotonicity of `-φ` and upper-boundedness of chains in `(X, ≤_{BP})`.
  have hstrict : StrictMono (fun x ↦ -φ x) := bishopPhelps_neg_strictMono φ hc
  have hchain : ∀ u : ℕ → X, Monotone u → BddAbove (Set.range ((fun x ↦ -φ x) ∘ u)) →
      ∃ z : X, ∀ n : ℕ, u n ≤ z := by
    intro u hu ⟨B, hB⟩
    have hbdd_u : BddBelow (Set.range (φ ∘ u)) := by
      refine ⟨-B, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle : -φ (u n) ≤ B := hB ⟨n, rfl⟩
      change -B ≤ φ (u n)
      linarith
    obtain ⟨z, _, hz⟩ := bishopPhelps_monotone_tendsto_and_le hφ hc hu hbdd_u
    exact ⟨z, hz⟩
  -- Step 2: Apply Brézis–Browder on the sublevel set `[x₀, ∞)_{BP}` and unfold maximality.
  have hbdd_top : BddAbove ((fun x ↦ -φ x) '' Set.Ici x₀) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : φ x + c * dist x₀ x ≤ φ x₀ :=
      (bishopPhelpsPartialOrder_le_iff φ hc x₀ x).mp hx
    exact neg_le_neg (hb ⟨x, hx', rfl⟩)
  obtain ⟨y, hy0, hymax⟩ :=
    brezisBrowder_monotoneEntropy_maximalElem_sharp hstrict hchain hbdd_top
  refine ⟨y, ?_, fun z hzy ↦ ?_⟩
  · have hy0' := (bishopPhelpsPartialOrder_le_iff φ hc x₀ y).mp hy0
    rwa [dist_comm] at hy0'
  · by_contra hle
    have hyz : y ≤ z :=
      (bishopPhelpsPartialOrder_le_iff φ hc y z).mpr (by rw [dist_comm]; linarith)
    exact hzy.symm (le_antisymm hyz (hymax hyz))

/-- Two-parameter Ekeland variational principle derived from Brézis–Browder via the
Bishop–Phelps partial order. -/
theorem ekelandTwoParam_of_brezisBrowder {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X}
    (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y : X, φ y ≤ φ x₀ ∧ φ y + (ε / lam) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ lam ∧
      ∀ z : X, z ≠ y → φ y < φ z + (ε / lam) * dist z y := by
  have hc : 0 < ε / lam := div_pos hε hlam
  obtain ⟨y, hy1, hy2⟩ :=
    ekelandVariational_of_brezisBrowder_local hφ hc (hbdd.mono (Set.image_subset_range φ _))
  have hnn : 0 ≤ (ε / lam) * dist y x₀ := mul_nonneg hc.le dist_nonneg
  have hle_inf : ⨅ z, φ z ≤ φ y := ciInf_le hbdd y
  have hdist_mul : (ε / lam) * dist y x₀ ≤ ε := by linarith
  have hdist : dist y x₀ ≤ lam := by
    calc
      dist y x₀ = (ε / lam)⁻¹ * ((ε / lam) * dist y x₀) := by
        field_simp [hc.ne']
      _ ≤ (ε / lam)⁻¹ * ε :=
        mul_le_mul_of_nonneg_left hdist_mul (inv_nonneg.mpr hc.le)
      _ = lam := by
        field_simp [hε.ne', hlam.ne']
  exact ⟨y, by linarith, hy1, hdist, hy2⟩

/-! ### 5. Positive and Sharpness Sanity Examples -/

-- Positive Bourbaki–Witt example on `Set ℕ`: least fixed point above `{3}` for
-- `f S = S ∪ Nat.succ '' S` is `Set.Ici 3`, strictly between `{3}` and `Set.univ`.
example :
    let f : Set ℕ → Set ℕ := fun S ↦ S ∪ Nat.succ '' S
    IsLeast {S : Set ℕ | {3} ⊆ S ∧ f S = S} (Set.Ici 3) ∧
      ({3} : Set ℕ) ⊂ Set.Ici 3 ∧ (Set.Ici 3 : Set ℕ) ⊂ Set.univ := by
  intro f
  have hfix : f (Set.Ici 3) = Set.Ici 3 := by
    ext n
    simp only [f, Set.mem_union, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro (hn | ⟨k, hk, rfl⟩)
      · exact hn
      · omega
    · exact fun hn ↦ Or.inl hn
  have hleast : IsLeast {S : Set ℕ | {3} ⊆ S ∧ f S = S} (Set.Ici 3) := by
    refine ⟨⟨Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl), hfix⟩, ?_⟩
    rintro S ⟨h3S, hfS⟩ n hn
    have hrec : ∀ k : ℕ, 3 + k ∈ S := by
      intro k
      induction k with
      | zero => exact h3S rfl
      | succ k ih =>
        have hmem : Nat.succ (3 + k) ∈ f S := Or.inr ⟨3 + k, ih, rfl⟩
        rw [hfS] at hmem
        simpa [Nat.add_assoc] using hmem
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_comm]
    exact hrec k
  refine ⟨hleast, ⟨Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl), ?_⟩,
    ⟨Set.subset_univ _, ?_⟩⟩
  · intro h
    have h4 : (4 : ℕ) ∈ ({3} : Set ℕ) := h (Set.mem_Ici.mpr (by decide))
    simp at h4
  · intro h
    have h0 : (0 : ℕ) ∈ Set.Ici 3 := h (Set.mem_univ 0)
    simp at h0

-- Sharpness example for Bourbaki–Witt: `Nat.succ` is strictly inflationary on `ℕ` with no
-- fixed point, and `ℕ` is not chain-complete.
example :
    (∀ n : ℕ, n ≤ Nat.succ n) ∧ (∀ n : ℕ, Nat.succ n ≠ n) ∧ ¬ Order.IsChainComplete ℕ :=
  ⟨fun n ↦ Nat.le_succ n, fun n ↦ Nat.succ_ne_self n, Order.not_isChainComplete_nat⟩

-- Positive and sharpness examples for Brézis–Browder: `Set.Iic (1 : ℝ)` attains its maximal
-- element, whereas `ℕ` fails boundedness on `Set.Ici 0` and `Set.Ico (0 : ℝ) 1` fails
-- countable chain upper-boundedness.
example :
    (∃ m : Set.Iic (1 : ℝ), (⟨0, by norm_num⟩ : Set.Iic (1 : ℝ)) ≤ m ∧ IsMax m) ∧
      (¬ BddAbove ((Nat.cast : ℕ → ℝ) '' Set.Ici 0)) ∧
      (¬ ∀ u : ℕ → Set.Ico (0 : ℝ) 1, Monotone u → ∃ z : Set.Ico (0 : ℝ) 1, ∀ n : ℕ, u n ≤ z) := by
  refine ⟨⟨⟨1, by norm_num⟩, by norm_num, fun y _ ↦ y.2⟩, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have hmem : (n : ℝ) ∈ (Nat.cast : ℕ → ℝ) '' Set.Ici 0 := ⟨n, Nat.zero_le n, rfl⟩
    exact not_lt_of_ge (hB hmem) hn
  · intro hchain
    let u : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2), by
        constructor
        · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
            gcongr
            linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith⟩
    have humono : Monotone u := by
      intro m n hmn
      change (1 : ℝ) - 1 / ((m : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2)
      have hm_le : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
        gcongr
      linarith
    obtain ⟨⟨z, _, hz1⟩, hz⟩ := hchain u humono
    have hgap : 0 < 1 - z := sub_pos.mpr hz1
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgap
    have hNu := hz N
    change (1 : ℝ) - 1 / ((N : ℝ) + 2) ≤ z at hNu
    have h1 : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
      linarith
    linarith

-- Positive example for Bishop–Phelps ordering and Ekeland on `ℝ` with `φ x = x ^ 2` and
-- `c = 1 / 4`, plus global Ekeland specialization from `TauCeti.Topology.MetricSpace.Ekeland`.
example :
    let hc : (0 : ℝ) < 1 / 4 := by norm_num
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    @LE.le ℝ (bishopPhelpsPartialOrder ℝ φ hc).toLE 1 (1 / 4) ∧
      @LE.le ℝ (bishopPhelpsPartialOrder ℝ φ hc).toLE (1 / 4) 0 ∧
      @IsMax ℝ (bishopPhelpsPartialOrder ℝ φ hc).toLE 0 ∧
      (∀ z : ℝ, z ≠ 0 → φ 0 < φ z + (1 / 4) * dist z 0) ∧
      (∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {ψ : X → ℝ},
        LowerSemicontinuous ψ → BddBelow (Set.range ψ) → ∀ {c : ℝ}, 0 < c → ∀ x₀ : X,
          ∃ y : X, ψ y + c * dist y x₀ ≤ ψ x₀ ∧ ∀ z : X, z ≠ y → ψ y < ψ z + c * dist z y) := by
  intro hc φ
  refine ⟨?_, ?_, ?_, ?_, fun hψ hbdd _ hc' x₀ ↦
    hψ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hc' x₀⟩
  · rw [bishopPhelpsPartialOrder_le_iff, Real.dist_eq]
    norm_num [φ]
  · rw [bishopPhelpsPartialOrder_le_iff, Real.dist_eq]
    norm_num [φ]
  · intro z hz
    rw [bishopPhelpsPartialOrder_le_iff, Real.dist_eq] at hz ⊢
    norm_num [φ] at hz ⊢
    have hz0 : z = 0 := by
      by_contra hne
      have hpos : 0 < z ^ 2 + (1 / 4) * |z| := by positivity
      linarith
    subst hz0
    simp
  · intro z hz
    rw [Real.dist_eq]
    have hpos : 0 < z ^ 2 + (1 / 4) * |0 - z| := by positivity
    simpa [φ] using hpos

-- Sharpness example showing completeness cannot be dropped from Ekeland's principle: on
-- `Set.Ioo (0 : ℝ) 1`, `φ x = (x : ℝ)` is lower semicontinuous and bounded below, yet no point
-- satisfies the strict Ekeland variational inequality for `c = 1 / 2`.
example :
    let φ : Set.Ioo (0 : ℝ) 1 → ℝ := Subtype.val
    LowerSemicontinuous φ ∧ BddBelow (Set.range φ) ∧ ¬ CompleteSpace (Set.Ioo (0 : ℝ) 1) ∧
      ¬ ∃ y : Set.Ioo (0 : ℝ) 1,
        ∀ z : Set.Ioo (0 : ℝ) 1, z ≠ y → φ y < φ z + (1 / 2) * dist z y := by
  intro φ
  refine ⟨continuous_subtype_val.lowerSemicontinuous, ⟨0, by rintro _ ⟨x, rfl⟩; exact x.2.1.le⟩,
    ?_, ?_⟩
  · intro hcomp
    have his : IsComplete (Set.Ioo (0 : ℝ) 1) := completeSpace_coe_iff_isComplete.mp hcomp
    have hcl : IsClosed (Set.Ioo (0 : ℝ) 1) := his.isClosed
    have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      norm_num
    rw [hcl.closure_eq] at h0
    linarith [h0.1]
  · rintro ⟨y, hy⟩
    let z : Set.Ioo (0 : ℝ) 1 := ⟨(y : ℝ) / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
    have hne : z ≠ y := by
      intro h
      have hval : (z : ℝ) = y := congrArg Subtype.val h
      dsimp only [z] at hval
      linarith [y.2.1]
    have hstrict := hy z hne
    have hdist : dist z y = (y : ℝ) / 2 := by
      change |(y : ℝ) / 2 - (y : ℝ)| = (y : ℝ) / 2
      rw [abs_of_neg (by linarith [y.2.1])]
      ring
    change (y : ℝ) < (y : ℝ) / 2 + (1 / 2) * dist z y at hstrict
    rw [hdist] at hstrict
    linarith [y.2.1]

end PaperLib.Order.Zorn
