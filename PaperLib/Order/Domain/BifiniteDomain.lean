module

public import PaperLib.Order.Domain.ContinuousDomainTopology
public import PaperLib.Order.Domain.HofmannMislove
public import PaperLib.Topology.DomainTopology.SmythPower

import PaperLib.Order.Domain.Basis
import Mathlib.Basic.Nontrivial.Defs
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Directed
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.MinMax
import Mathlib.Order.ScottContinuity
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sober

/-!
# Algebraic Scott Domains, Plotkin Bifinite Domains, Bilimits, and Hofmann–Mislove Duality

This module formalizes four pillars of domain theory under standard Lean axioms:
1. Algebraic Scott domains (`PaperLib.Order.BifiniteDomain.IsAlgebraicScottDomain`),
   compact-element characterization, Plotkin bifinite / SFP domains
   (`PaperLib.Order.BifiniteDomain.IsBifiniteDomain`), and the 5-element pointed two-hats witness
   `PaperLib.Order.BifiniteDomain.TwoHats`.
2. Step functions (`PaperLib.Order.BifiniteDomain.stepHom`,
   `PaperLib.Order.BifiniteDomain.finStepSup`), density and compactness in
   `ScottContinuousHom D E`, and Cartesian closedness
   (`PaperLib.Order.BifiniteDomain.scottDomain_cartesianClosed_stepFunction`).
3. Embedding–projection pairs (`PaperLib.Order.BifiniteDomain.EmbeddingProjectionPair`), directed
   ep-diagrams (`PaperLib.Order.BifiniteDomain.EPDiagram`), bilimits
   (`PaperLib.Order.BifiniteDomain.EPBilimit`), Scott's limit–colimit coincidence, recursive domain
   equations via locally continuous ep-endofunctors, and Scott's nontrivial
   `D_∞ ≃o [D_∞ → D_∞]`.
4. Hofmann–Mislove duality (`PaperLib.Order.BifiniteDomain.hofmannMisloveProperOrderIso`,
   `PaperLib.Order.BifiniteDomain.hofmannMislove_scottOpenFilter_compactSat`,
   `PaperLib.Order.BifiniteDomain.hofmannMislove_continuousDomain`) over canonical
   `PaperLib.Order.HofmannMislove.ScottOpenFilter`, `TopologicalSpace.IsCompactSaturated`, and
   `TopologicalSpace.SmythPower`, with witnesses on `WithScott Bool` and `WithScott (Set ℕ)`.

## Main definitions

- `PaperLib.Order.BifiniteDomain.IsAlgebraicScottDomain`,
  `PaperLib.Order.BifiniteDomain.IsFiniteProjection`,
  `PaperLib.Order.BifiniteDomain.HasFiniteProjectionBasis`,
  `PaperLib.Order.BifiniteDomain.IsBifiniteDomain`,
  `PaperLib.Order.BifiniteDomain.TwoHats`: algebraic Scott domains, finite projection bases,
  Plotkin bifinite (SFP) domains, and the 5-element pointed two-hats witness.
- `PaperLib.Order.BifiniteDomain.stepFunction`, `PaperLib.Order.BifiniteDomain.stepHom`,
  `PaperLib.Order.BifiniteDomain.IsConsistentStepFinset`,
  `PaperLib.Order.BifiniteDomain.finStepSup`,
  `PaperLib.Order.BifiniteDomain.stepApproximants`: single-step homomorphisms and finite
  consistent step joins.
- `PaperLib.Order.BifiniteDomain.EmbeddingProjectionPair`,
  `PaperLib.Order.BifiniteDomain.EPDiagram`, `PaperLib.Order.BifiniteDomain.EPBilimit`,
  `PaperLib.Order.BifiniteDomain.PointedDcpo`,
  `PaperLib.Order.BifiniteDomain.LocallyContinuousEPFunctor`,
  `PaperLib.Order.BifiniteDomain.iterBilimit`,
  `PaperLib.Order.BifiniteDomain.lambekBilimitOrderIso`,
  `PaperLib.Order.BifiniteDomain.selfArrowEPFunctor`: embedding–projection pairs, bilimits,
  locally continuous ep-endofunctors, and Scott's reflexive domain construction.
- `PaperLib.Order.BifiniteDomain.hofmannMisloveProperOrderIso`: order isomorphism between proper
  canonical Scott-open filters on `Opens X` and `Specialization (SmythPower X)`.

## Main results

- `PaperLib.Order.BifiniteDomain.IsAlgebraicScottDomain.isBifiniteDomain`,
  `PaperLib.Order.BifiniteDomain.exists_isBifiniteDomain_not_isAlgebraicScottDomain`: every
  algebraic Scott domain is bifinite, strictly separated by `TwoHats`.
- `PaperLib.Order.BifiniteDomain.isLUB_stepApproximants`,
  `PaperLib.Order.BifiniteDomain.isCompactElement_scottContinuousHom_iff`,
  `PaperLib.Order.BifiniteDomain.scottDomain_cartesianClosed_stepFunction`: step-function density,
  compact-element characterization, and Cartesian closedness of algebraic Scott domains.
- `PaperLib.Order.BifiniteDomain.EPBilimit.isLUB_embed_comp_proj`,
  `PaperLib.Order.BifiniteDomain.EPBilimit.bilimit_colimit_universal`,
  `PaperLib.Order.BifiniteDomain.EPBilimit.isAlgebraicScottDomain_epBilimit`,
  `PaperLib.Order.BifiniteDomain.embeddingProjectionPair_bilimit_dcpo`,
  `PaperLib.Order.BifiniteDomain.nontrivial_scottDInfinity`: Scott's limit–colimit coincidence,
  Lambek bilimit isomorphism, and nontrivial reflexive domain `D_∞`.
- `PaperLib.Order.BifiniteDomain.hofmannMislove_scottOpenFilter_compactSat`,
  `PaperLib.Order.BifiniteDomain.hofmannMislove_continuousDomain`,
  `PaperLib.Order.BifiniteDomain.hofmannMislove_withScott_bool`,
  `PaperLib.Order.BifiniteDomain.hofmannMislove_withScott_set_nat`: Hofmann–Mislove duality for
  quasi-sober spaces and continuous domains.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *Continuous Lattices and Domains*, Encyclopedia of Mathematics and its Applications 93,
  Cambridge University Press, 2003, doi:10.1017/cbo9780511542725, ISBN 0-521-80338-1.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, 1980,
  doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X.
- S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum (eds.), *Handbook of Logic in Computer Science,
  Vol. 3: Semantic Structures*, Oxford University Press, 1994, ISBN 0-19-853762-X.
- D. S. Scott, *Continuous lattices*, in *Toposes, Algebraic Geometry and Logic*,
  Lecture Notes in Mathematics 274, Springer, 1972, pp. 97–136, doi:10.1007/bfb0073967.
- G. D. Plotkin, *A powerdomain construction*, SIAM J. Comput. 5 (1976), 452–487,
  doi:10.1137/0205035.
- K. H. Hofmann and M. W. Mislove, *Local compactness and continuous lattices*, in *Continuous
  Lattices*, Lecture Notes in Mathematics 871, Springer, 1981, doi:10.1007/bfb0089908.
-/

public section

namespace PaperLib.Order.BifiniteDomain

open _root_.Order _root_.Topology _root_.TopologicalSpace PaperLib.Order.ContinuousDomain
open scoped PaperLib.Order.ContinuousDomain

/-! ### Section 1: Algebraic Scott Domains and Plotkin Bifinite (SFP) Domains -/
section AlgebraicScottDomains

/-- An **algebraic Scott domain** is a bounded-complete, pointed, algebraic dcpo. -/
class IsAlgebraicScottDomain (D : Type*) [PartialOrder D] : Prop extends
    IsDirectedComplete D, IsAlgebraicPreorder D where
  exists_bot : ∃ b : D, IsBot b
  exists_isLUB_of_bddAbove : ∀ ⦃S : Set D⦄, S.Nonempty → BddAbove S → ∃ u : D, IsLUB S u

theorem isAlgebraicScottDomain_iff {D : Type*} [PartialOrder D] :
    IsAlgebraicScottDomain D ↔ IsDirectedComplete D ∧ IsAlgebraicPreorder D ∧
      (∃ b : D, IsBot b) ∧ ∀ ⦃S : Set D⦄, S.Nonempty → BddAbove S → ∃ u : D, IsLUB S u :=
  ⟨fun h ↦ ⟨h.1, h.2, h.exists_bot, h.exists_isLUB_of_bddAbove⟩, fun ⟨_, _, h3, h4⟩ ↦ ⟨h3, h4⟩⟩

namespace IsAlgebraicScottDomain
/-- The canonical least element of an algebraic Scott domain. -/
noncomputable def bot (D : Type*) [PartialOrder D] [IsAlgebraicScottDomain D] : D :=
  Classical.choose (exists_bot (D := D))

theorem isBot_bot (D : Type*) [PartialOrder D] [IsAlgebraicScottDomain D] : IsBot (bot D) :=
  Classical.choose_spec (exists_bot (D := D))
variable {D : Type*} [PartialOrder D] [IsAlgebraicScottDomain D]
@[simp] theorem bot_le (x : D) : bot D ≤ x := isBot_bot D x

/-- Least upper bound of a nonempty bounded-above subset of an algebraic Scott domain. -/
noncomputable def bddSup (S : Set D) (hne : S.Nonempty) (hbdd : BddAbove S) : D :=
  Classical.choose (exists_isLUB_of_bddAbove hne hbdd)

theorem isLUB_bddSup {S : Set D} (hne : S.Nonempty) (hbdd : BddAbove S) :
    IsLUB S (bddSup S hne hbdd) := Classical.choose_spec (exists_isLUB_of_bddAbove hne hbdd)

theorem le_bddSup {S : Set D} (hne : S.Nonempty) (hbdd : BddAbove S) {x : D} (hx : x ∈ S) :
    x ≤ bddSup S hne hbdd := (isLUB_bddSup hne hbdd).1 hx

theorem bddSup_le_iff {S : Set D} (hne : S.Nonempty) (hbdd : BddAbove S) {u : D} :
    bddSup S hne hbdd ≤ u ↔ ∀ x ∈ S, x ≤ u :=
  ⟨fun h _ hx ↦ (le_bddSup hne hbdd hx).trans h, fun h ↦ (isLUB_bddSup hne hbdd).2 h⟩

/-- Least upper bound of any bounded-above finite set `F` (returning `bot` for `∅`). -/
noncomputable def finsetBddSup (F : Finset D) (hbdd : BddAbove (F : Set D)) : D := by
  classical exact if hne : (F : Set D).Nonempty then bddSup (F : Set D) hne hbdd else bot D

theorem isLUB_finsetBddSup (F : Finset D) (hbdd : BddAbove (F : Set D)) :
    IsLUB (F : Set D) (finsetBddSup F hbdd) := by
  classical unfold finsetBddSup; split_ifs with hne
  · exact isLUB_bddSup hne hbdd
  · exact ⟨fun x hx ↦ False.elim (hne ⟨x, hx⟩), fun u _ ↦ bot_le u⟩

theorem finsetBddSup_le_iff {F : Finset D} (hbdd : BddAbove (F : Set D)) {u : D} :
    finsetBddSup F hbdd ≤ u ↔ ∀ x ∈ F, x ≤ u :=
  ⟨fun h _ hx ↦ ((isLUB_finsetBddSup F hbdd).1 hx).trans h, fun h ↦ (isLUB_finsetBddSup F hbdd).2 h⟩
end IsAlgebraicScottDomain

/-- An element of a preorder is compact iff it is way below itself. -/
theorem isCompactElement_iff_wayBelow_self {D : Type*} [Preorder D] {k : D} :
    IsCompactElement k ↔ WayBelow k k :=
  ⟨fun hk ↦ WayBelow.of_le_of_isCompactElement le_rfl hk,
    fun hkk _ u hne hdir hlub ↦ hkk u hne hdir hlub⟩

/-- The set of compact elements `K(D)` equals `{k : D | WayBelow k k}`. -/
theorem compactElements_eq_wayBelow_self (D : Type*) [Preorder D] :
    {k : D | IsCompactElement k} = {k : D | WayBelow k k} :=
  Set.ext fun _ ↦ isCompactElement_iff_wayBelow_self

theorem isCompactElement_bot (D : Type*) [PartialOrder D] [IsAlgebraicScottDomain D] :
    IsCompactElement (IsAlgebraicScottDomain.bot D) :=
  (IsAlgebraicScottDomain.isBot_bot D).isCompactElement

private lemma exists_upper_in_directed_finset {D : Type*} [Preorder D] {F : Finset D}
    {S : Set D} (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S)
    (hF : ∀ k ∈ F, ∃ s ∈ S, k ≤ s) : ∃ s ∈ S, ∀ k ∈ F, k ≤ s := by
  classical induction F using Finset.induction_on with
  | empty => obtain ⟨s, hs⟩ := hSne; exact ⟨s, hs, fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)⟩
  | @insert a t _ ih =>
    obtain ⟨s₁, hs₁, has₁⟩ := hF a (Finset.mem_insert_self a t)
    obtain ⟨s₂, hs₂, hts₂⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    obtain ⟨s, hsS, hs₁s, hs₂s⟩ := hSdir s₁ hs₁ s₂ hs₂
    exact ⟨s, hsS, fun k hk ↦ (Finset.mem_insert.mp hk).elim (· ▸ has₁.trans hs₁s)
      fun hkt ↦ (hts₂ k hkt).trans hs₂s⟩

/-- A least upper bound of a finite set of compact elements is compact. -/
theorem isCompactElement_of_isLUB_finset {D : Type*} [Preorder D] {F : Finset D} {u : D}
    (hF : ∀ k ∈ F, IsCompactElement k) (hu : IsLUB (F : Set D) u) : IsCompactElement u :=
  fun S v hSne hSdir hvlub huv ↦
    let ⟨s, hsS, hFs⟩ := exists_upper_in_directed_finset hSne hSdir fun k hk ↦
      (hF k hk) S v hSne hSdir hvlub ((hu.1 hk).trans huv)
    ⟨s, hsS, hu.2 hFs⟩

/-- Every bounded finite join of compact elements in an algebraic Scott domain is compact. -/
theorem isCompactElement_finsetBddSup {D : Type*} [PartialOrder D] [IsAlgebraicScottDomain D]
    {F : Finset D} (hF : ∀ k ∈ F, IsCompactElement k) (hbdd : BddAbove (F : Set D)) :
    IsCompactElement (IsAlgebraicScottDomain.finsetBddSup F hbdd) :=
  isCompactElement_of_isLUB_finset hF (IsAlgebraicScottDomain.isLUB_finsetBddSup F hbdd)

private lemma isLUB_of_orderIso {D E : Type*} [PartialOrder D] [PartialOrder E]
    (e : D ≃o E) {S : Set E} {u : D} (hu : IsLUB (e.symm '' S) u) : IsLUB S (e u) :=
  ⟨fun x hx ↦ by simpa using e.monotone (hu.1 ⟨x, hx, rfl⟩),
    fun y hy ↦ (e.monotone (hu.2 fun _ ⟨_, hx, hEq⟩ ↦
      hEq ▸ e.symm.monotone (hy hx))).trans_eq (e.apply_symm_apply y)⟩

/-- Order isomorphisms preserve algebraic Scott domains. -/
theorem IsAlgebraicScottDomain.of_orderIso {D E : Type*} [PartialOrder D] [PartialOrder E]
    [IsAlgebraicScottDomain D] (e : D ≃o E) : IsAlgebraicScottDomain E where
  exists_isLUB _ hSne hSdir :=
    let ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB (hSne.image e.symm)
      (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ e.symm.monotone h))
    ⟨e u, isLUB_of_orderIso e hu⟩
  toIsAlgebraicPreorder := IsAlgebraicPreorder.of_orderIso e
  exists_bot :=
    let ⟨b, hb⟩ := IsAlgebraicScottDomain.exists_bot (D := D)
    ⟨e b, fun y ↦ by simpa using e.monotone (hb (e.symm y))⟩
  exists_isLUB_of_bddAbove _ hSne hbdd :=
    let ⟨u, hu⟩ := IsAlgebraicScottDomain.exists_isLUB_of_bddAbove (hSne.image e.symm)
      ⟨e.symm hbdd.choose, fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ e.symm.monotone (hbdd.choose_spec hx)⟩
    ⟨e u, isLUB_of_orderIso e hu⟩

theorem isAlgebraicScottDomain_iff_of_orderIso {D E : Type*} [PartialOrder D] [PartialOrder E]
    (e : D ≃o E) : IsAlgebraicScottDomain D ↔ IsAlgebraicScottDomain E :=
  ⟨fun _ ↦ IsAlgebraicScottDomain.of_orderIso e, fun _ ↦ IsAlgebraicScottDomain.of_orderIso e.symm⟩

private lemma isCompactElement_prod_mk {D E : Type*} [Preorder D] [Preorder E]
    {k : D} {l : E} (hk : IsCompactElement k) (hl : IsCompactElement l) :
    IsCompactElement (k, l) := fun S ⟨u, v⟩ hSne hSdir hlub ⟨hku, hlv⟩ ↦
  let ⟨_, ⟨p₁, hp₁, rfl⟩, hkp₁⟩ := hk (Prod.fst '' S) u (hSne.image Prod.fst)
    (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.1)) (ScottContinuous.fst hSne hSdir hlub) hku
  let ⟨_, ⟨p₂, hp₂, rfl⟩, hlp₂⟩ := hl (Prod.snd '' S) v (hSne.image Prod.snd)
    (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.2)) (ScottContinuous.snd hSne hSdir hlub) hlv
  let ⟨p, hpS, hp₁p, hp₂p⟩ := hSdir p₁ hp₁ p₂ hp₂
  ⟨p, hpS, ⟨hkp₁.trans hp₁p.1, hlp₂.trans hp₂p.2⟩⟩

private lemma isLUB_prod_of_coords {D E : Type*} [PartialOrder D] [PartialOrder E]
    {S : Set (D × E)} {u : D} {v : E} (hu : IsLUB (Prod.fst '' S) u)
    (hv : IsLUB (Prod.snd '' S) v) : IsLUB S (u, v) :=
  ⟨fun p hp ↦ ⟨hu.1 ⟨p, hp, rfl⟩, hv.1 ⟨p, hp, rfl⟩⟩, fun _ hq ↦
    ⟨hu.2 fun _ ⟨_, hp, hEq⟩ ↦ hEq ▸ (hq hp).1, hv.2 fun _ ⟨_, hp, hEq⟩ ↦ hEq ▸ (hq hp).2⟩⟩

/-- The one-point poset `PUnit` is an algebraic Scott domain. -/
instance instIsAlgebraicScottDomainPUnit : IsAlgebraicScottDomain PUnit :=
  have hcomp : IsCompactElement PUnit.unit := fun _ _ ⟨s, hs⟩ _ _ _ ↦ ⟨s, hs, le_rfl⟩
  { toIsDirectedComplete := ⟨fun _ _ _ ↦ ⟨PUnit.unit, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩
    toIsAlgebraicPreorder := isAlgebraicPreorder_iff_compact_le.mpr
      ⟨fun _ ↦ ⟨PUnit.unit, hcomp, le_rfl⟩,
        fun _ _ _ _ _ ↦ ⟨PUnit.unit, ⟨hcomp, le_rfl⟩, le_rfl, le_rfl⟩,
        fun _ ↦ ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩
    exists_bot := ⟨PUnit.unit, fun _ ↦ le_rfl⟩
    exists_isLUB_of_bddAbove := fun _ _ _ ↦ ⟨PUnit.unit, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ }

theorem isAlgebraicScottDomain_punit : IsAlgebraicScottDomain PUnit := inferInstance

/-- The Cartesian product of two algebraic Scott domains is an algebraic Scott domain. -/
instance instIsAlgebraicScottDomainProd {D E : Type*} [PartialOrder D] [PartialOrder E]
    [IsAlgebraicScottDomain D] [IsAlgebraicScottDomain E] : IsAlgebraicScottDomain (D × E) := by
  classical
  have hbdd : ∀ ⦃S : Set (D × E)⦄, S.Nonempty → BddAbove S → ∃ u : D × E, IsLUB S u :=
    fun _ hSne ⟨m, hm⟩ ↦
      let ⟨u, hu⟩ := IsAlgebraicScottDomain.exists_isLUB_of_bddAbove (hSne.image Prod.fst)
        ⟨m.1, fun _ ⟨_, hp, hEq⟩ ↦ hEq ▸ (hm hp).1⟩
      let ⟨v, hv⟩ := IsAlgebraicScottDomain.exists_isLUB_of_bddAbove (hSne.image Prod.snd)
        ⟨m.2, fun _ ⟨_, hp, hEq⟩ ↦ hEq ▸ (hm hp).2⟩
      ⟨(u, v), isLUB_prod_of_coords hu hv⟩
  have hD := isAlgebraicPreorder_iff_compact_le.mp (inferInstance : IsAlgebraicPreorder D)
  have hE := isAlgebraicPreorder_iff_compact_le.mp (inferInstance : IsAlgebraicPreorder E)
  refine {
    toIsDirectedComplete := ⟨fun _ hSne hSdir ↦
      let ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB (hSne.image Prod.fst)
        (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.1))
      let ⟨v, hv⟩ := IsDirectedComplete.exists_isLUB (hSne.image Prod.snd)
        (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.2))
      ⟨(u, v), isLUB_prod_of_coords hu hv⟩⟩
    toIsAlgebraicPreorder := isAlgebraicPreorder_iff_compact_le.mpr
      ⟨fun ⟨a, b⟩ ↦ let ⟨k, hk, hka⟩ := hD.1 a; let ⟨l, hl, hlb⟩ := hE.1 b
        ⟨(k, l), isCompactElement_prod_mk hk hl, ⟨hka, hlb⟩⟩,
      fun ⟨a, b⟩ p₁ ⟨hp₁, h1⟩ p₂ ⟨hp₂, h2⟩ ↦ by
        have hub : (a, b) ∈ upperBounds (({p₁, p₂} : Finset (D × E)) : Set (D × E)) := fun q hq ↦
          (Finset.mem_insert.mp hq).elim (· ▸ h1) fun hq2 ↦ (Finset.mem_singleton.mp hq2) ▸ h2
        obtain ⟨u, hu⟩ := hbdd ⟨p₁, Finset.mem_insert_self _ _⟩ ⟨(a, b), hub⟩
        exact ⟨u, ⟨isCompactElement_of_isLUB_finset (F := {p₁, p₂}) (fun q hq ↦
            (Finset.mem_insert.mp hq).elim (· ▸ hp₁) fun h' ↦ (Finset.mem_singleton.mp h') ▸ hp₂)
            hu, hu.2 hub⟩, hu.1 (Finset.mem_insert_self _ _),
          hu.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
      fun ⟨a, b⟩ ↦ ⟨fun _ hp ↦ hp.2, fun ⟨_, _⟩ hcd ↦
        ⟨let ⟨l, hl, hlb⟩ := hE.1 b; (hD.2.2 a).2 fun k ⟨hk, hka⟩ ↦
            (hcd ⟨isCompactElement_prod_mk hk hl, ⟨hka, hlb⟩⟩).1,
          let ⟨k, hk, hka⟩ := hD.1 a; (hE.2.2 b).2 fun l ⟨hl, hlb⟩ ↦
            (hcd ⟨isCompactElement_prod_mk hk hl, ⟨hka, hlb⟩⟩).2⟩⟩⟩
    exists_bot := ⟨(IsAlgebraicScottDomain.bot D, IsAlgebraicScottDomain.bot E),
      fun ⟨_, _⟩ ↦ ⟨IsAlgebraicScottDomain.bot_le _, IsAlgebraicScottDomain.bot_le _⟩⟩
    exists_isLUB_of_bddAbove := hbdd }

theorem isAlgebraicScottDomain_prod {D E : Type*} [PartialOrder D] [PartialOrder E]
    [IsAlgebraicScottDomain D] [IsAlgebraicScottDomain E] : IsAlgebraicScottDomain (D × E) :=
  inferInstance

/-- The two-element Boolean lattice `Bool` is an algebraic Scott domain. -/
instance instIsAlgebraicScottDomainBool : IsAlgebraicScottDomain Bool where
  toIsDirectedComplete := isAlgebraicDcpo_bool.1; toIsAlgebraicPreorder := isAlgebraicDcpo_bool.2
  exists_bot := ⟨false, fun b ↦ Bool.false_le b⟩
  exists_isLUB_of_bddAbove S _ _ := ⟨sSup S, isLUB_sSup S⟩

theorem isAlgebraicScottDomain_bool : IsAlgebraicScottDomain Bool := inferInstance

/-- Every powerset `Set α` is an algebraic Scott domain. -/
instance instIsAlgebraicScottDomainSet (α : Type*) : IsAlgebraicScottDomain (Set α) := by
  classical
  have hsing : ∀ x : α, IsCompactElement ({x} : Set α) := fun x S U _ _ hUlub hxU ↦
    let ⟨A, hAS, hxA⟩ := (hUlub.unique (isLUB_sSup S)) ▸ hxU (Set.mem_singleton x)
    ⟨A, hAS, Set.singleton_subset_iff.mpr hxA⟩
  refine {
    toIsDirectedComplete := ⟨fun S _ _ ↦ ⟨sSup S, isLUB_sSup S⟩⟩
    toIsAlgebraicPreorder := isAlgebraicPreorder_iff_compact_le.mpr
      ⟨fun _ ↦ ⟨∅, (isBot_bot (α := Set α)).isCompactElement, Set.empty_subset _⟩,
      fun _ K₁ ⟨hK₁, h1A⟩ K₂ ⟨hK₂, h2A⟩ ↦ ⟨K₁ ∪ K₂, ⟨isCompactElement_of_isLUB_finset
        (F := {K₁, K₂}) (fun K hK ↦ (Finset.mem_insert.mp hK).elim (· ▸ hK₁)
          fun h2 ↦ (Finset.mem_singleton.mp h2) ▸ hK₂)
        ⟨fun _ hK ↦ (Finset.mem_insert.mp hK).elim (· ▸ Set.subset_union_left)
            fun h2 ↦ (Finset.mem_singleton.mp h2) ▸ Set.subset_union_right,
          fun _ hU ↦ Set.union_subset (hU (Finset.mem_insert_self _ _))
            (hU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩,
        Set.union_subset h1A h2A⟩, Set.subset_union_left, Set.subset_union_right⟩,
      fun _ ↦ ⟨fun _ hK ↦ hK.2, fun U hU _ hxA ↦
        hU ⟨hsing _, Set.singleton_subset_iff.mpr hxA⟩ (Set.mem_singleton _)⟩⟩
    exists_bot := ⟨∅, fun _ ↦ Set.empty_subset _⟩
    exists_isLUB_of_bddAbove := fun S _ _ ↦ ⟨sSup S, isLUB_sSup S⟩ }

theorem isAlgebraicScottDomain_set (α : Type*) : IsAlgebraicScottDomain (Set α) := inferInstance

/-- A **finite projection** is a deflationary, idempotent, Scott-continuous map with finite image.
-/
@[expose] def IsFiniteProjection {D : Type*} [PartialOrder D] (p : ScottContinuousHom D D) :
    Prop :=
  (∀ x : D, p x ≤ x) ∧ (∀ x : D, p (p x) = p x) ∧ (Set.range p).Finite

theorem isFiniteProjection_def {D : Type*} [PartialOrder D] (p : ScottContinuousHom D D) :
    IsFiniteProjection p =
      ((∀ x : D, p x ≤ x) ∧ (∀ x : D, p (p x) = p x) ∧ (Set.range p).Finite) := rfl

@[grind =] theorem isFiniteProjection_iff {D : Type*} [PartialOrder D]
    {p : ScottContinuousHom D D} :
    IsFiniteProjection p ↔
      (∀ x : D, p x ≤ x) ∧ (∀ x : D, p (p x) = p x) ∧ (Set.range p).Finite := Iff.rfl

/-- A **finite projection basis** is a nonempty directed family of finite projections with LUB `id`.
-/
@[expose] def HasFiniteProjectionBasis (D : Type*) [PartialOrder D]
    (P : Set (ScottContinuousHom D D)) : Prop :=
  P.Nonempty ∧ DirectedOn (· ≤ ·) P ∧ (∀ p ∈ P, IsFiniteProjection p) ∧
    IsLUB P (ScottContinuousHom.id D)

theorem hasFiniteProjectionBasis_def (D : Type*) [PartialOrder D]
    (P : Set (ScottContinuousHom D D)) :
    HasFiniteProjectionBasis D P =
      (P.Nonempty ∧ DirectedOn (· ≤ ·) P ∧ (∀ p ∈ P, IsFiniteProjection p) ∧
        IsLUB P (ScottContinuousHom.id D)) := rfl

@[grind =] theorem hasFiniteProjectionBasis_iff {D : Type*} [PartialOrder D]
    {P : Set (ScottContinuousHom D D)} :
    HasFiniteProjectionBasis D P ↔
      P.Nonempty ∧ DirectedOn (· ≤ ·) P ∧ (∀ p ∈ P, IsFiniteProjection p) ∧
        IsLUB P (ScottContinuousHom.id D) := Iff.rfl

/-- A **Plotkin bifinite (SFP) domain** is a pointed dcpo admitting a finite projection basis. -/
class IsBifiniteDomain (D : Type*) [PartialOrder D] : Prop extends IsDirectedComplete D where
  exists_bot : ∃ b : D, IsBot b
  exists_finiteProjectionBasis : ∃ P : Set (ScottContinuousHom D D), HasFiniteProjectionBasis D P

private noncomputable def compactFinsetProj {D : Type*} [PartialOrder D] [IsAlgebraicScottDomain D]
    (F : Finset D) (hF : ∀ k ∈ F, IsCompactElement k) : ScottContinuousHom D D := by
  classical
  exact
    { toFun := fun x ↦ IsAlgebraicScottDomain.finsetBddSup (F.filter (· ≤ x))
        ⟨x, fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
      scottContinuous' := fun S hSne hSdir u hSlub ↦
        ⟨fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ (IsAlgebraicScottDomain.finsetBddSup_le_iff _).mpr fun k hk ↦
            (IsAlgebraicScottDomain.isLUB_finsetBddSup _ _).1 (Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans (hSlub.1 hs)⟩),
          fun z hz ↦ (IsAlgebraicScottDomain.finsetBddSup_le_iff _).mpr fun k hk ↦
            let ⟨hkF, hku⟩ := Finset.mem_filter.mp hk
            let ⟨s, hsS, hks⟩ := (hF k hkF) S u hSne hSdir hSlub hku
            ((IsAlgebraicScottDomain.isLUB_finsetBddSup _ _).1
              (Finset.mem_filter.mpr ⟨hkF, hks⟩)).trans (hz ⟨s, hsS, rfl⟩)⟩ }

private lemma compactFinsetProj_isFiniteProjection {D : Type*} [PartialOrder D]
    [IsAlgebraicScottDomain D] (F : Finset D) (hF : ∀ k ∈ F, IsCompactElement k) :
    IsFiniteProjection (compactFinsetProj F hF) := by
  classical
  have hle : ∀ x : D, compactFinsetProj F hF x ≤ x := fun x ↦
    (IsAlgebraicScottDomain.finsetBddSup_le_iff _).mpr fun _ hk ↦ (Finset.mem_filter.mp hk).2
  refine ⟨hle, fun x ↦ le_antisymm (hle _) ((IsAlgebraicScottDomain.finsetBddSup_le_iff _).mpr
      fun k hk ↦ (IsAlgebraicScottDomain.isLUB_finsetBddSup _ _).1 (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk).1, (IsAlgebraicScottDomain.isLUB_finsetBddSup _ _).1 hk⟩)), ?_⟩
  let g : Finset D → D := fun G ↦ if h : BddAbove (G : Set D) then
    IsAlgebraicScottDomain.finsetBddSup G h else IsAlgebraicScottDomain.bot D
  refine ((F.powerset.finite_toSet).image g).subset fun _ ⟨x, hEq⟩ ↦
    ⟨F.filter (· ≤ x), Finset.mem_powerset.mpr (Finset.filter_subset _ F), ?_⟩
  have hbdd : BddAbove ((F.filter (· ≤ x) : Finset D) : Set D) :=
    ⟨x, fun _ hk ↦ (Finset.mem_filter.mp hk).2⟩
  have hg : g (F.filter (· ≤ x)) = compactFinsetProj F hF x := by dsimp only [g]; split_ifs; rfl
  exact hg.trans hEq

/-- Every algebraic Scott domain is a Plotkin bifinite (SFP) domain. -/
theorem IsAlgebraicScottDomain.isBifiniteDomain {D : Type*} [PartialOrder D]
    [IsAlgebraicScottDomain D] : IsBifiniteDomain D where
  toIsDirectedComplete := inferInstance; exists_bot := IsAlgebraicScottDomain.exists_bot
  exists_finiteProjectionBasis := by
    classical
    let P : Set (ScottContinuousHom D D) :=
      {p | ∃ (F : Finset D) (hF : ∀ k ∈ F, IsCompactElement k), p = compactFinsetProj F hF}
    refine ⟨P, ⟨compactFinsetProj ∅ fun _ hk ↦ False.elim (Finset.notMem_empty _ hk), ∅, _, rfl⟩,
      ?_, fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ compactFinsetProj_isFiniteProjection F hF, ?_⟩
    · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      have hF : ∀ k ∈ F₁ ∪ F₂, IsCompactElement k :=
        fun _ hk ↦ (Finset.mem_union.mp hk).elim (hF₁ _) (hF₂ _)
      refine ⟨compactFinsetProj (F₁ ∪ F₂) hF, ⟨F₁ ∪ F₂, hF, rfl⟩, ?_, ?_⟩ <;>
        exact fun _ ↦ (finsetBddSup_le_iff _).mpr fun _ hk ↦ (isLUB_finsetBddSup _ _).1
          (Finset.mem_filter.mpr ⟨by simp [(Finset.mem_filter.mp hk).1],
            (Finset.mem_filter.mp hk).2⟩)
    · refine ⟨fun _ ⟨F, hF, hEq⟩ x ↦ hEq ▸ (compactFinsetProj_isFiniteProjection F hF).1 x,
        fun g hg x ↦ ((isAlgebraicPreorder_iff_compact_le.mp
          (inferInstance : IsAlgebraicPreorder D)).2.2 x).2 fun k ⟨hk, hkx⟩ ↦
          ((isLUB_finsetBddSup _ _).1 (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self k,
            hkx⟩)).trans (hg ⟨{k}, fun _ ha ↦ (Finset.mem_singleton.mp ha) ▸ hk, rfl⟩ x)⟩

/-- The 5-element pointed "two-hats" poset `{⊥, loL, loR, hiL, hiR}`. -/
inductive TwoHats : Type | bot | loL | loR | hiL | hiR deriving DecidableEq

/-- The partial order relation on `TwoHats`. -/
@[expose] def TwoHats.le : TwoHats → TwoHats → Prop
  | .bot, _ | .loL, .loL | .loL, .hiL | .loL, .hiR | .loR, .loR | .loR, .hiL | .loR, .hiR
  | .hiL, .hiL | .hiR, .hiR => True
  | _, _ => False

instance : PartialOrder TwoHats where
  le := TwoHats.le; le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [TwoHats.le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [TwoHats.le]

theorem TwoHats.le_def (a b : TwoHats) : (a ≤ b) = TwoHats.le a b := rfl

instance : Finite TwoHats :=
  Finite.of_surjective (fun n : Fin 5 ↦
    match n.1 with | 0 => .bot | 1 => .loL | 2 => .loR | 3 => .hiL | _ => .hiR) fun
      | .bot => ⟨0, rfl⟩ | .loL => ⟨1, rfl⟩ | .loR => ⟨2, rfl⟩
      | .hiL => ⟨3, rfl⟩ | .hiR => ⟨4, rfl⟩

/-- `TwoHats` is a Plotkin bifinite (SFP) domain. -/
instance instIsBifiniteDomainTwoHats : IsBifiniteDomain TwoHats where
  toIsDirectedComplete := isDirectedComplete_of_wellFoundedGT
  exists_bot := ⟨TwoHats.bot, fun x ↦ by cases x <;> trivial⟩
  exists_finiteProjectionBasis :=
    ⟨{ScottContinuousHom.id TwoHats}, Set.singleton_nonempty _, directedOn_singleton _,
      fun _ hp ↦ hp ▸ ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, Set.toFinite _⟩, isLUB_singleton⟩

theorem isBifiniteDomain_twoHats : IsBifiniteDomain TwoHats := inferInstance

/-- `TwoHats` is not an algebraic Scott domain (`{loL, loR}` is bounded above with no LUB). -/
theorem not_isAlgebraicScottDomain_twoHats : ¬ IsAlgebraicScottDomain TwoHats := by
  intro h
  obtain ⟨u, hu⟩ := h.exists_isLUB_of_bddAbove (S := {TwoHats.loL, TwoHats.loR})
    ⟨TwoHats.loL, Or.inl rfl⟩ ⟨TwoHats.hiL, fun x hx ↦ by rcases hx with rfl | rfl <;> trivial⟩
  have hL : TwoHats.loL ≤ u := hu.1 (Or.inl rfl); have hR : TwoHats.loR ≤ u := hu.1 (Or.inr rfl)
  have huL : u ≤ TwoHats.hiL := hu.2 fun x hx ↦ by rcases hx with rfl | rfl <;> trivial
  have huR : u ≤ TwoHats.hiR := hu.2 fun x hx ↦ by rcases hx with rfl | rfl <;> trivial
  cases u <;> simp_all [LE.le, TwoHats.le]

/-- **Separation of Plotkin Bifinite Domains from Algebraic Scott Domains**. -/
theorem exists_isBifiniteDomain_not_isAlgebraicScottDomain :
    ∃ (D : Type) (_ : PartialOrder D),
      Nontrivial D ∧ IsBifiniteDomain D ∧ ¬ IsAlgebraicScottDomain D :=
  ⟨TwoHats, inferInstance, ⟨⟨TwoHats.bot, TwoHats.hiL, by decide⟩⟩,
    isBifiniteDomain_twoHats, not_isAlgebraicScottDomain_twoHats⟩
end AlgebraicScottDomains

/-! ### Section 2: Step Functions and Cartesian Closedness of Algebraic Scott Domains -/
section StepFunctionsAndCCC
variable {D E : Type*} [PartialOrder D] [PartialOrder E]

/-- The raw single-step function `(k ↘ l)(x) = if k ≤ x then l else ⊥`. -/
noncomputable def stepFunction [IsAlgebraicScottDomain E] (k : D) (l : E) (x : D) : E := by
  classical exact if k ≤ x then l else IsAlgebraicScottDomain.bot E

@[simp] theorem stepFunction_of_le [IsAlgebraicScottDomain E] {k x : D} (l : E) (hkx : k ≤ x) :
    stepFunction k l x = l := by classical simp [stepFunction, hkx]

@[simp] theorem stepFunction_of_not_le [IsAlgebraicScottDomain E] {k x : D} (l : E)
    (hkx : ¬ k ≤ x) : stepFunction k l x = IsAlgebraicScottDomain.bot E := by
  classical simp [stepFunction, hkx]

/-- A single-step function `k ↘ l` is Scott-continuous whenever `k` is compact. -/
theorem scottContinuous_stepFunction [IsAlgebraicScottDomain E] {k : D}
    (hk : IsCompactElement k) (l : E) : ScottContinuous (stepFunction k l) :=
  fun S hSne hSdir u hSlub ↦ ⟨fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ by
    by_cases hks : k ≤ s
    · rw [stepFunction_of_le l hks, stepFunction_of_le l (hks.trans (hSlub.1 hs))]
    · rw [stepFunction_of_not_le l hks]; exact IsAlgebraicScottDomain.bot_le _,
  fun z hz ↦ by
    by_cases hku : k ≤ u
    · rw [stepFunction_of_le l hku]
      obtain ⟨s, hsS, hks⟩ := hk S u hSne hSdir hSlub hku
      simpa [stepFunction_of_le l hks] using hz ⟨s, hsS, rfl⟩
    · rw [stepFunction_of_not_le l hku]; exact IsAlgebraicScottDomain.bot_le z⟩

/-- Single-step Scott-continuous homomorphism `k ↘ l : ScottContinuousHom D E`. -/
noncomputable def stepHom [IsAlgebraicScottDomain E] (k : D) (hk : IsCompactElement k) (l : E) :
    ScottContinuousHom D E := ⟨stepFunction k l, scottContinuous_stepFunction hk l⟩

@[simp] theorem stepHom_apply [IsAlgebraicScottDomain E] (k : D) (hk : IsCompactElement k) (l : E)
    (x : D) : stepHom k hk l x = stepFunction k l x := by rfl

/-- Fundamental adjunction property of step functions: `(k ↘ l) ≤ f ↔ l ≤ f k`. -/
theorem stepHom_le_iff [IsAlgebraicScottDomain E] {k : D} (hk : IsCompactElement k) (l : E)
    (f : ScottContinuousHom D E) : stepHom k hk l ≤ f ↔ l ≤ f k :=
  ⟨fun h ↦ by simpa [stepHom_apply] using h k, fun h x ↦ by
    by_cases hkx : k ≤ x
    · simp only [stepHom_apply, stepFunction_of_le l hkx]; exact h.trans (f.monotone hkx)
    · simp only [stepHom_apply, stepFunction_of_not_le l hkx]
      exact IsAlgebraicScottDomain.bot_le _⟩

/-- Every step function `k ↘ l` with `k` and `l` compact is compact in `ScottContinuousHom D E`. -/
theorem isCompactElement_stepHom [IsAlgebraicScottDomain E] {k : D} (hk : IsCompactElement k)
    {l : E} (hl : IsCompactElement l) : IsCompactElement (stepHom k hk l) :=
  fun ℱ g hℱne hℱdir hglub hle ↦
    let ⟨_, ⟨f, hfℱ, hEq⟩, hlfk⟩ := hl ((fun f : ScottContinuousHom D E ↦ f k) '' ℱ) (g k)
      (hℱne.image _) (directedOn_scottContinuousHom_eval_image hℱdir k)
      (scottContinuous_eval_at k hℱne hℱdir hglub) ((stepHom_le_iff hk l g).mp hle)
    ⟨f, hfℱ, (stepHom_le_iff hk l f).mpr (by dsimp only at hEq; exact hEq ▸ hlfk)⟩

private noncomputable def constBotHom [IsAlgebraicScottDomain E] : ScottContinuousHom D E :=
  ⟨fun _ ↦ IsAlgebraicScottDomain.bot E, ScottContinuous.const _⟩

private lemma isBot_constBotHom [IsAlgebraicScottDomain E] :
    IsBot (constBotHom (D := D) (E := E)) := fun _ _ ↦ IsAlgebraicScottDomain.bot_le _

private lemma exists_isLUB_of_bddAbove_scottContinuousHom [IsAlgebraicScottDomain E]
    {ℱ : Set (ScottContinuousHom D E)} (hℱne : ℱ.Nonempty) (hbdd : BddAbove ℱ) :
    ∃ u : ScottContinuousHom D E, IsLUB ℱ u :=
  let ⟨h, hh⟩ := hbdd
  have hbdd_at : ∀ x : D, BddAbove ((fun f : ScottContinuousHom D E ↦ f x) '' ℱ) :=
    fun x ↦ ⟨h x, fun _ ⟨_, hf, hEq⟩ ↦ hEq ▸ hh hf x⟩
  ⟨⟨fun x ↦ IsAlgebraicScottDomain.bddSup ((fun f : ScottContinuousHom D E ↦ f x) '' ℱ)
      (hℱne.image _) (hbdd_at x), fun _ hSne hSdir v hSlub ↦
    ⟨fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ (IsAlgebraicScottDomain.bddSup_le_iff (hℱne.image _)
        (hbdd_at s)).mpr fun _ ⟨f, hf, hEq'⟩ ↦ hEq' ▸ (f.monotone (hSlub.1 hs)).trans
          (IsAlgebraicScottDomain.le_bddSup (hℱne.image _) (hbdd_at v) ⟨f, hf, rfl⟩),
      fun _ hz ↦ (IsAlgebraicScottDomain.bddSup_le_iff (hℱne.image _) (hbdd_at v)).mpr
        fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (f.scottContinuous hSne hSdir hSlub).2 fun _ ⟨s, hs, hEq'⟩ ↦
          hEq' ▸ (IsAlgebraicScottDomain.le_bddSup (hℱne.image _) (hbdd_at s) ⟨f, hf, rfl⟩).trans
            (hz ⟨s, hs, rfl⟩)⟩⟩,
    fun _ hf x ↦ IsAlgebraicScottDomain.le_bddSup (hℱne.image _) (hbdd_at x) ⟨_, hf, rfl⟩,
    fun _ hg x ↦ (IsAlgebraicScottDomain.bddSup_le_iff (hℱne.image _) (hbdd_at x)).mpr
      fun _ ⟨_, hf, hEq⟩ ↦ hEq ▸ hg hf x⟩

/-- A finite set `F : Finset (D × E)` is a **consistent step specification** if all entries are
compact and some Scott-continuous map dominates every step `(k, l) ∈ F`. -/
@[expose] def IsConsistentStepFinset (F : Finset (D × E)) : Prop :=
  (∀ p ∈ F, IsCompactElement p.1 ∧ IsCompactElement p.2) ∧
    ∃ f : ScottContinuousHom D E, ∀ p ∈ F, p.2 ≤ f p.1

theorem isConsistentStepFinset_def (F : Finset (D × E)) :
    IsConsistentStepFinset F =
      ((∀ p ∈ F, IsCompactElement p.1 ∧ IsCompactElement p.2) ∧
        ∃ f : ScottContinuousHom D E, ∀ p ∈ F, p.2 ≤ f p.1) := rfl

@[grind =] theorem isConsistentStepFinset_iff {F : Finset (D × E)} :
    IsConsistentStepFinset F ↔
      (∀ p ∈ F, IsCompactElement p.1 ∧ IsCompactElement p.2) ∧
        ∃ f : ScottContinuousHom D E, ∀ p ∈ F, p.2 ≤ f p.1 := Iff.rfl

private def stepHomSet [IsAlgebraicScottDomain E] (F : Finset (D × E)) :
    Set (ScottContinuousHom D E) :=
  {g | ∃ p ∈ F, ∃ hk : IsCompactElement p.1, g = stepHom p.1 hk p.2}

private lemma stepHomSet_bddAbove [IsAlgebraicScottDomain E] {F : Finset (D × E)}
    (hF : IsConsistentStepFinset F) : BddAbove (stepHomSet F) :=
  let ⟨f, hf⟩ := hF.2; ⟨f, fun _ ⟨p, hp, hk, hEq⟩ ↦ hEq ▸ (stepHom_le_iff hk p.2 f).mpr (hf p hp)⟩

/-- The finite join of the step functions specified by a consistent finite set `F`. -/
noncomputable def finStepSup [IsAlgebraicScottDomain E] (F : Finset (D × E))
    (hF : IsConsistentStepFinset F) : ScottContinuousHom D E := by
  classical
  exact if hne : F.Nonempty then
    Classical.choose (exists_isLUB_of_bddAbove_scottContinuousHom (ℱ := stepHomSet F)
      ⟨stepHom hne.choose.1 (hF.1 _ hne.choose_spec).1 hne.choose.2,
        _, hne.choose_spec, (hF.1 _ hne.choose_spec).1, rfl⟩ (stepHomSet_bddAbove hF))
  else constBotHom

/-- Universal property of `finStepSup`: `finStepSup F hF ≤ g ↔ ∀ p ∈ F, p.2 ≤ g p.1`. -/
theorem finStepSup_le_iff [IsAlgebraicScottDomain E] {F : Finset (D × E)}
    (hF : IsConsistentStepFinset F) (g : ScottContinuousHom D E) :
    finStepSup F hF ≤ g ↔ ∀ p ∈ F, p.2 ≤ g p.1 := by
  classical
  unfold finStepSup; split_ifs with hne
  · have hlub := Classical.choose_spec (exists_isLUB_of_bddAbove_scottContinuousHom
      (ℱ := stepHomSet F) ⟨stepHom hne.choose.1 (hF.1 _ hne.choose_spec).1 hne.choose.2,
        _, hne.choose_spec, (hF.1 _ hne.choose_spec).1, rfl⟩ (stepHomSet_bddAbove hF))
    exact ⟨fun h p hp ↦ (stepHom_le_iff (hF.1 p hp).1 p.2 g).mp
        ((hlub.1 ⟨p, hp, (hF.1 p hp).1, rfl⟩).trans h),
      fun h ↦ hlub.2 fun _ ⟨p, hp, hk, hEq⟩ ↦ hEq ▸ (stepHom_le_iff hk p.2 g).mpr (h p hp)⟩
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨fun _ _ hp ↦ False.elim (Finset.notMem_empty _ hp), fun _ ↦ isBot_constBotHom g⟩

/-- Every finite join of compact step functions is compact in `ScottContinuousHom D E`. -/
theorem isCompactElement_finStepSup [IsAlgebraicScottDomain E] {F : Finset (D × E)}
    (hF : IsConsistentStepFinset F) : IsCompactElement (finStepSup F hF) := by
  classical
  intro ℱ g hℱne hℱdir hglub hle
  let S_F : Finset (ScottContinuousHom D E) :=
    F.attach.image fun p ↦ stepHom p.1.1 (hF.1 p.1 p.2).1 p.1.2
  obtain ⟨f, hfℱ, hFf⟩ := exists_upper_in_directed_finset (F := S_F) hℱne hℱdir fun s hs ↦ by
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hs
    exact isCompactElement_stepHom (hF.1 p hp).1 (hF.1 p hp).2 ℱ g hℱne hℱdir hglub
      ((stepHom_le_iff (hF.1 p hp).1 p.2 g).mpr ((finStepSup_le_iff hF g).mp hle p hp))
  exact ⟨f, hfℱ, (finStepSup_le_iff hF f).mpr fun p hp ↦ (stepHom_le_iff (hF.1 p hp).1 p.2 f).mp
    (hFf _ (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩))⟩

/-- The set of finite step-function joins below a given Scott-continuous homomorphism `f`. -/
@[expose] def stepApproximants [IsAlgebraicScottDomain E] (f : ScottContinuousHom D E) :
    Set (ScottContinuousHom D E) :=
  {g | ∃ (F : Finset (D × E)) (hF : IsConsistentStepFinset F), g = finStepSup F hF ∧ g ≤ f}

theorem stepApproximants_def [IsAlgebraicScottDomain E] (f : ScottContinuousHom D E) :
    stepApproximants f = {g | ∃ (F : Finset (D × E)) (hF : IsConsistentStepFinset F),
      g = finStepSup F hF ∧ g ≤ f} := rfl

@[grind =] theorem mem_stepApproximants_iff [IsAlgebraicScottDomain E]
    {f g : ScottContinuousHom D E} :
    g ∈ stepApproximants f ↔
      ∃ (F : Finset (D × E)) (hF : IsConsistentStepFinset F), g = finStepSup F hF ∧ g ≤ f :=
  Iff.rfl

/-- **Density of Finite Step Functions**: every `f` is the directed sup of `stepApproximants f`. -/
theorem isLUB_stepApproximants [IsAlgebraicScottDomain D] [IsAlgebraicScottDomain E]
    (f : ScottContinuousHom D E) :
    (stepApproximants f).Nonempty ∧ DirectedOn (· ≤ ·) (stepApproximants f) ∧
      IsLUB (stepApproximants f) f := by
  classical
  have h0 : IsConsistentStepFinset (∅ : Finset (D × E)) := ⟨by simp, ⟨f, by simp⟩⟩
  refine ⟨⟨finStepSup ∅ h0, ∅, h0, rfl, (finStepSup_le_iff h0 f).mpr (by simp)⟩, ?_, ?_⟩
  · rintro _ ⟨F₁, hF₁, rfl, h1f⟩ _ ⟨F₂, hF₂, rfl, h2f⟩
    have h1' := (finStepSup_le_iff hF₁ f).mp h1f; have h2' := (finStepSup_le_iff hF₂ f).mp h2f
    have hU : IsConsistentStepFinset (F₁ ∪ F₂) :=
      ⟨fun p hp ↦ (Finset.mem_union.mp hp).elim (hF₁.1 p) (hF₂.1 p),
        ⟨f, fun p hp ↦ (Finset.mem_union.mp hp).elim (h1' p) (h2' p)⟩⟩
    exact ⟨finStepSup (F₁ ∪ F₂) hU,
      ⟨F₁ ∪ F₂, hU, rfl, (finStepSup_le_iff hU f).mpr fun p hp ↦
        (Finset.mem_union.mp hp).elim (h1' p) (h2' p)⟩,
      (finStepSup_le_iff hF₁ _).mpr fun _ hp ↦ (finStepSup_le_iff hU _).mp le_rfl _
        (Finset.mem_union_left F₂ hp),
      (finStepSup_le_iff hF₂ _).mpr fun _ hp ↦ (finStepSup_le_iff hU _).mp le_rfl _
        (Finset.mem_union_right F₁ hp)⟩
  · refine ⟨fun _ ⟨_, _, _, hgf⟩ ↦ hgf, fun h hh x ↦ ?_⟩
    have halgD := isAlgebraicPreorder_iff_compact_le.mp (inferInstance : IsAlgebraicPreorder D)
    have halgE := isAlgebraicPreorder_iff_compact_le.mp (inferInstance : IsAlgebraicPreorder E)
    refine (f.scottContinuous (halgD.1 x) (halgD.2.1 x) (halgD.2.2 x)).2 fun _ ⟨k, ⟨hk, hkx⟩, hEq⟩ ↦
      hEq ▸ (halgE.2.2 (f k)).2 fun l ⟨hl, hlfk⟩ ↦ ?_
    have hF : IsConsistentStepFinset ({(k, l)} : Finset (D × E)) :=
      ⟨by simp [hk, hl], ⟨f, by simp [hlfk]⟩⟩
    exact ((finStepSup_le_iff hF h).mp (hh ⟨{(k, l)}, hF, rfl,
      (finStepSup_le_iff hF f).mpr (by simp [hlfk])⟩) (k, l) (by simp)).trans (h.monotone hkx)

/-- A homomorphism is compact iff it is a finite join of compact step functions. -/
theorem isCompactElement_scottContinuousHom_iff [IsAlgebraicScottDomain D]
    [IsAlgebraicScottDomain E] {f : ScottContinuousHom D E} :
    IsCompactElement f ↔
      ∃ (F : Finset (D × E)) (hF : IsConsistentStepFinset F), f = finStepSup F hF :=
  ⟨fun hf ↦ let ⟨hne, hdir, hlub⟩ := isLUB_stepApproximants f
    let ⟨_, ⟨F, hF, hEq, hgf⟩, hfg⟩ := hf (stepApproximants f) f hne hdir hlub le_rfl
    ⟨F, hF, le_antisymm (hEq ▸ hfg) (hEq ▸ hgf)⟩,
  fun ⟨_, hF, hEq⟩ ↦ hEq ▸ isCompactElement_finStepSup hF⟩

/-- The function space `ScottContinuousHom D E` of algebraic Scott domains is an algebraic Scott
domain. -/
instance instIsAlgebraicScottDomainScottContinuousHom [IsAlgebraicScottDomain D]
    [IsAlgebraicScottDomain E] : IsAlgebraicScottDomain (ScottContinuousHom D E) := by
  classical
  refine {
    toIsDirectedComplete := inferInstance
    toIsAlgebraicPreorder := isAlgebraicPreorder_iff_compact_le.mpr
      ⟨fun f ↦ ⟨constBotHom, isBot_constBotHom.isCompactElement, isBot_constBotHom f⟩,
      fun f g₁ ⟨hg₁, h1f⟩ g₂ ⟨hg₂, h2f⟩ ↦ by
        have hub : f ∈ upperBounds (({g₁, g₂} : Finset _) : Set _) := fun _ hg ↦
          (Finset.mem_insert.mp hg).elim (· ▸ h1f) fun h2 ↦ (Finset.mem_singleton.mp h2) ▸ h2f
        obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove_scottContinuousHom
          ⟨g₁, Finset.mem_insert_self _ _⟩ ⟨f, hub⟩
        exact ⟨u, ⟨isCompactElement_of_isLUB_finset (F := {g₁, g₂}) (fun _ hg ↦
            (Finset.mem_insert.mp hg).elim (· ▸ hg₁) fun h2 ↦ (Finset.mem_singleton.mp h2) ▸ hg₂)
            hu, hu.2 hub⟩, hu.1 (Finset.mem_insert_self _ _),
          hu.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
      fun f ↦ ⟨fun _ hg ↦ hg.2, fun _ hh ↦ (isLUB_stepApproximants f).2.2.2
        fun _ ⟨_, hF, hEq, hgf⟩ ↦ hEq ▸ hh ⟨isCompactElement_finStepSup hF, hEq ▸ hgf⟩⟩⟩
    exists_bot := ⟨constBotHom, isBot_constBotHom⟩
    exists_isLUB_of_bddAbove := fun _ hne hbdd ↦
      exists_isLUB_of_bddAbove_scottContinuousHom hne hbdd }

theorem isAlgebraicScottDomain_scottContinuousHom [IsAlgebraicScottDomain D]
    [IsAlgebraicScottDomain E] : IsAlgebraicScottDomain (ScottContinuousHom D E) := inferInstance
end StepFunctionsAndCCC

/-- **Cartesian Closedness of Algebraic Scott Domains via Step Functions**. -/
theorem scottDomain_cartesianClosed_stepFunction (D E F : Type*) [PartialOrder D] [PartialOrder E]
    [PartialOrder F] [IsAlgebraicScottDomain D] [IsAlgebraicScottDomain E]
    [IsAlgebraicScottDomain F] :
    IsAlgebraicScottDomain PUnit ∧ IsAlgebraicScottDomain (D × E) ∧
      IsAlgebraicScottDomain (ScottContinuousHom D E) ∧
      (∀ (f : ScottContinuousHom (D × E) F) (d : D) (e : E),
        scottEval (scottContinuousCurryOrderIso f d, e) = f (d, e)) ∧
      (∀ f : ScottContinuousHom D E, (stepApproximants f).Nonempty ∧
        DirectedOn (· ≤ ·) (stepApproximants f) ∧ IsLUB (stepApproximants f) f) ∧
      (∀ f : ScottContinuousHom D E, IsCompactElement f ↔
        ∃ (G : Finset (D × E)) (hG : IsConsistentStepFinset G), f = finStepSup G hG) :=
  ⟨isAlgebraicScottDomain_punit, isAlgebraicScottDomain_prod,
    isAlgebraicScottDomain_scottContinuousHom, fun _ _ _ ↦ by simp,
    fun f ↦ isLUB_stepApproximants f, fun _ ↦ isCompactElement_scottContinuousHom_iff⟩

/-! ### Section 3: Embedding–Projection Pairs, Bilimits, and Recursive Domain Equations -/
section EmbeddingProjectionBilimits
universe u

/-- An **embedding–projection pair** consists of Scott-continuous maps `e : D → E` and
`p : E → D` satisfying `p ∘ e = id` and `e ∘ p ≤ id`. -/
structure EmbeddingProjectionPair (D E : Type*) [Preorder D] [Preorder E] where
  /-- Embedding map. -/ e : ScottContinuousHom D E
  /-- Projection map. -/ p : ScottContinuousHom E D
  p_comp_e : ∀ x : D, p (e x) = x
  e_comp_p_le : ∀ y : E, e (p y) ≤ y

namespace EmbeddingProjectionPair
/-- Identity embedding–projection pair on `D`. -/
def id (D : Type*) [Preorder D] : EmbeddingProjectionPair D D :=
  ⟨ScottContinuousHom.id D, ScottContinuousHom.id D, fun _ ↦ rfl, fun _ ↦ le_rfl⟩

@[simp] theorem id_e (D : Type*) [Preorder D] : (id D).e = ScottContinuousHom.id D := by rfl

@[simp] theorem id_p (D : Type*) [Preorder D] : (id D).p = ScottContinuousHom.id D := by rfl

section PreorderAPI
variable {D E F G : Type*} [Preorder D] [Preorder E] [Preorder F] [Preorder G]
@[ext] theorem ext {ep₁ ep₂ : EmbeddingProjectionPair D E} (he : ep₁.e = ep₂.e)
    (hp : ep₁.p = ep₂.p) : ep₁ = ep₂ := by cases ep₁; cases ep₂; cases he; cases hp; rfl

@[simp] theorem p_e (ep : EmbeddingProjectionPair D E) (x : D) : ep.p (ep.e x) = x := ep.p_comp_e x

theorem e_p_le (ep : EmbeddingProjectionPair D E) (y : E) : ep.e (ep.p y) ≤ y := ep.e_comp_p_le y

/-- Every embedding–projection pair forms a Galois connection `e ⊣ p`. -/
theorem galoisConnection (ep : EmbeddingProjectionPair D E) : GaloisConnection ep.e ep.p :=
  fun x y ↦ ⟨fun h ↦ by simpa [ep.p_e x] using ep.p.monotone h,
    fun h ↦ (ep.e.monotone h).trans (ep.e_p_le y)⟩

theorem e_injective (ep : EmbeddingProjectionPair D E) : Function.Injective ep.e :=
  fun _ _ h ↦ by simpa [ep.p_e] using congrArg ep.p h

/-- Composition of embedding–projection pairs. -/
def comp (ep₂ : EmbeddingProjectionPair E F) (ep₁ : EmbeddingProjectionPair D E) :
    EmbeddingProjectionPair D F :=
  ⟨ep₂.e.comp ep₁.e, ep₁.p.comp ep₂.p, fun _ ↦ by simp [ScottContinuousHom.comp_apply],
    fun z ↦ (ep₂.e.monotone (ep₁.e_p_le (ep₂.p z))).trans (ep₂.e_p_le z)⟩

@[simp] theorem comp_e (ep₂ : EmbeddingProjectionPair E F) (ep₁ : EmbeddingProjectionPair D E) :
    (ep₂.comp ep₁).e = ep₂.e.comp ep₁.e := by rfl

@[simp] theorem comp_p (ep₂ : EmbeddingProjectionPair E F) (ep₁ : EmbeddingProjectionPair D E) :
    (ep₂.comp ep₁).p = ep₁.p.comp ep₂.p := by rfl

@[simp] theorem comp_id (ep : EmbeddingProjectionPair D E) : ep.comp (id D) = ep := by ext _ <;> rfl

@[simp] theorem id_comp (ep : EmbeddingProjectionPair D E) : (id E).comp ep = ep := by ext _ <;> rfl

theorem comp_assoc (ep₃ : EmbeddingProjectionPair F G) (ep₂ : EmbeddingProjectionPair E F)
    (ep₁ : EmbeddingProjectionPair D E) : (ep₃.comp ep₂).comp ep₁ = ep₃.comp (ep₂.comp ep₁) := by
  ext _ <;> rfl

/-- Embeddings preserve compact elements. -/
theorem e_preserves_isCompactElement (ep : EmbeddingProjectionPair D E) {k : D}
    (hk : IsCompactElement k) : IsCompactElement (ep.e k) := fun S v hSne hSdir hvlub hkv ↦
  let ⟨_, ⟨s, hsS, hEq⟩, hkps⟩ := hk (ep.p '' S) (ep.p v) (hSne.image ep.p)
    (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ ep.p.monotone h))
    (ep.p.scottContinuous hSne hSdir hvlub) ((ep.galoisConnection k v).mp hkv)
  ⟨s, hsS, (ep.galoisConnection k s).mpr (hEq ▸ hkps)⟩
end PreorderAPI

section PartialOrderAPI
variable {D E : Type*} [PartialOrder D] [PartialOrder E]
theorem ext_e {ep₁ ep₂ : EmbeddingProjectionPair D E} (he : ep₁.e = ep₂.e) : ep₁ = ep₂ :=
  ext he (DFunLike.ext _ _ fun y ↦ le_antisymm
    ((ep₂.galoisConnection _ _).mp (by rw [← he]; exact ep₁.e_p_le y))
    ((ep₁.galoisConnection _ _).mp (by rw [he]; exact ep₂.e_p_le y)))

theorem ext_p {ep₁ ep₂ : EmbeddingProjectionPair D E} (hp : ep₁.p = ep₂.p) : ep₁ = ep₂ :=
  ext (DFunLike.ext _ _ fun _ ↦ le_antisymm ((ep₁.galoisConnection _ _).mpr (by rw [hp, ep₂.p_e]))
    ((ep₂.galoisConnection _ _).mpr (by rw [← hp, ep₁.p_e]))) hp

theorem p_preserves_isBot (ep : EmbeddingProjectionPair D E) {b : E} (hb : IsBot b) :
    IsBot (ep.p b) := fun x ↦ by simpa [ep.p_e x] using ep.p.monotone (hb (ep.e x))
end PartialOrderAPI
end EmbeddingProjectionPair

/-- A functorial directed diagram of partial orders and embedding–projection pairs. -/
structure EPDiagram {I : Type*} [Preorder I] (D : I → Type*) [∀ i, PartialOrder (D i)] where
  /-- Transition ep-pair. -/ ep : ∀ ⦃i j : I⦄, i ≤ j → EmbeddingProjectionPair (D i) (D j)
  ep_refl : ∀ i : I, ep (le_refl i) = EmbeddingProjectionPair.id (D i)
  ep_trans : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k),
    ep (hij.trans hjk) = (ep hjk).comp (ep hij)

/-- The **bilimit** of an `EPDiagram`: compatible threads `{x : ∀ i, D i // ∀ i ≤ j, p(x j) = x i}`.
-/
structure EPBilimit {I : Type*} [Preorder I] {D : I → Type*} [∀ i, PartialOrder (D i)]
    (S : EPDiagram D) where
  /-- Thread coordinates. -/ val : ∀ i : I, D i
  compat : ∀ ⦃i j : I⦄ (h : i ≤ j), (S.ep h).p (val j) = val i

namespace EPBilimit
variable {I : Type*} [Preorder I] {D : I → Type*} [∀ i, PartialOrder (D i)] {S : EPDiagram D}
@[ext] theorem ext {x y : EPBilimit S} (h : ∀ i : I, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance : PartialOrder (EPBilimit S) where
  le x y := ∀ i : I, x.val i ≤ y.val i; le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 i := (h1 i).trans (h2 i)
  le_antisymm _ _ h1 h2 := ext fun i ↦ le_antisymm (h1 i) (h2 i)

private lemma ep_p_e_indep [IsDirected I (· ≤ ·)] (S : EPDiagram D) {i j k₁ k₂ : I}
    (hi₁ : i ≤ k₁) (hj₁ : j ≤ k₁) (hi₂ : i ≤ k₂) (hj₂ : j ≤ k₂) (a : D i) :
    (S.ep hj₁).p ((S.ep hi₁).e a) = (S.ep hj₂).p ((S.ep hi₂).e a) := by
  obtain ⟨m, hk₁m, hk₂m⟩ := directed_of (· ≤ ·) k₁ k₂
  have h : ∀ {k} (hi : i ≤ k) (hj : j ≤ k) (hkm : k ≤ m),
      (S.ep (hj.trans hkm)).p ((S.ep (hi.trans hkm)).e a) = (S.ep hj).p ((S.ep hi).e a) :=
    fun hi hj hkm ↦ by rw [S.ep_trans hj hkm, S.ep_trans hi hkm]; simp
  rw [← h hi₁ hj₁ hk₁m, ← h hi₂ hj₂ hk₂m]

section DirectedCompleteBilimit
variable [∀ i, IsDirectedComplete (D i)]

private noncomputable def dirSupBilimit {A : Set (EPBilimit S)}
    (hAne : A.Nonempty) (hAdir : DirectedOn (· ≤ ·) A) : EPBilimit S where
  val i := directedSup ((fun x : EPBilimit S ↦ x.val i) '' A) (hAne.image _)
    (directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h i))
  compat i j h := by
    have hset : (S.ep h).p '' ((fun x : EPBilimit S ↦ x.val j) '' A) =
        (fun x : EPBilimit S ↦ x.val i) '' A := by
      ext a; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨x, hx, by subst h1 h2; exact (x.compat h).symm⟩,
        fun ⟨x, hx, h1⟩ ↦ ⟨x.val j, ⟨x, hx, rfl⟩, by subst h1; exact x.compat h⟩⟩
    exact (hset ▸ (S.ep h).p.scottContinuous (hAne.image _)
      (directedOn_image.mpr (hAdir.mono fun _ _ hle ↦ hle j))
      (isLUB_directedSup (hAne.image _) _)).unique (isLUB_directedSup (hAne.image _) _)

private lemma isLUB_dirSupBilimit {A : Set (EPBilimit S)}
    (hAne : A.Nonempty) (hAdir : DirectedOn (· ≤ ·) A) :
    IsLUB A (dirSupBilimit (S := S) hAne hAdir) :=
  ⟨fun x hx i ↦ (isLUB_directedSup (hAne.image _)
      (directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h i))).1 ⟨x, hx, rfl⟩,
    fun _ hy i ↦ (isLUB_directedSup (hAne.image _)
      (directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h i))).2 fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hy hx i⟩

instance instIsDirectedComplete : IsDirectedComplete (EPBilimit S) where
  exists_isLUB _ hAne hAdir := ⟨dirSupBilimit hAne hAdir, isLUB_dirSupBilimit hAne hAdir⟩

theorem directedSup_val {A : Set (EPBilimit S)} (hAne : A.Nonempty) (hAdir : DirectedOn (· ≤ ·) A)
    (i : I) : (directedSup A hAne hAdir).val i = directedSup ((fun x : EPBilimit S ↦ x.val i) '' A)
      (hAne.image _) (directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h i)) := by
  rw [(isLUB_directedSup hAne hAdir).unique (isLUB_dirSupBilimit hAne hAdir)]; rfl

/-- Canonical projection `proj S i : EPBilimit S → D i`. -/
def proj (S : EPDiagram D) (i : I) : ScottContinuousHom (EPBilimit S) (D i) where
  toFun x := x.val i
  scottContinuous' A hAne hAdir _ hAlub := by
    dsimp only; rw [hAlub.unique (isLUB_directedSup hAne hAdir), directedSup_val hAne hAdir i]
    exact isLUB_directedSup (hAne.image _) (directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h i))

@[simp] theorem proj_apply (S : EPDiagram D) (i : I) (x : EPBilimit S) : proj S i x = x.val i := by
  rfl

/-- **Limit Universal Property of `EPBilimit S` in `DCPO`**. -/
theorem bilimit_limit_universal (S : EPDiagram D) {E : Type*} [PartialOrder E]
    (g : ∀ i : I, ScottContinuousHom E (D i))
    (hg : ∀ ⦃i j : I⦄ (h : i ≤ j), (S.ep h).p.comp (g j) = g i) :
    ∃! G : ScottContinuousHom E (EPBilimit S), ∀ i : I, (proj S i).comp G = g i :=
  ⟨⟨fun y ↦ ⟨fun i ↦ g i y, fun _ _ h ↦ DFunLike.congr_fun (hg h) y⟩,
      fun _ hAne hAdir _ hAlub ↦ ⟨fun _ ⟨_, ha, hEq⟩ i ↦ hEq ▸ (g i).monotone (hAlub.1 ha),
        fun _ hz i ↦ ((g i).scottContinuous hAne hAdir hAlub).2 fun _ ⟨a, ha, hEq⟩ ↦
          hEq ▸ hz ⟨a, ha, rfl⟩ i⟩⟩,
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl,
    fun _ hG' ↦ DFunLike.ext _ _ fun y ↦ ext fun i ↦ DFunLike.congr_fun (hG' i) y⟩

variable [IsDirected I (· ≤ ·)]

/-- Canonical embedding `embed S i : D i → EPBilimit S` for a directed index preorder `I`. -/
noncomputable def embed (S : EPDiagram D) (i : I) : ScottContinuousHom (D i) (EPBilimit S) where
  toFun a :=
    { val := fun j ↦ let hk := Classical.choose_spec (directed_of (· ≤ ·) i j);
        (S.ep hk.2).p ((S.ep hk.1).e a)
      compat := fun j₁ j₂ hj ↦
        let hk₁ := Classical.choose_spec (directed_of (· ≤ ·) i j₁)
        let hk₂ := Classical.choose_spec (directed_of (· ≤ ·) i j₂)
        (show (S.ep hj).p ((S.ep hk₂.2).p ((S.ep hk₂.1).e a)) =
            (S.ep (hj.trans hk₂.2)).p ((S.ep hk₂.1).e a) by rw [S.ep_trans hj hk₂.2]; rfl).trans
          (ep_p_e_indep S hk₂.1 (hj.trans hk₂.2) hk₁.1 hk₁.2 a) }
  scottContinuous' A hAne hAdir u hAlub :=
    have hsc : ∀ j : I, ScottContinuous (fun a : D i ↦
        let hk := Classical.choose_spec (directed_of (· ≤ ·) i j);
        (S.ep hk.2).p ((S.ep hk.1).e a)) := fun j ↦
      ((S.ep (Classical.choose_spec (directed_of (· ≤ ·) i j)).1).e.scottContinuous).comp
        (S.ep (Classical.choose_spec (directed_of (· ≤ ·) i j)).2).p.scottContinuous
    ⟨fun _ ⟨_, ha, hEq⟩ j ↦ by subst hEq; exact (hsc j).monotone (hAlub.1 ha),
      fun _ hy j ↦ (hsc j hAne hAdir hAlub).2 fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ hy ⟨a, ha, rfl⟩ j⟩

omit [∀ i, IsDirectedComplete (D i)] in
theorem embed_val_eq (S : EPDiagram D) {i j k : I} (hik : i ≤ k) (hjk : j ≤ k) (a : D i) :
    (embed S i a).val j = (S.ep hjk).p ((S.ep hik).e a) :=
  ep_p_e_indep S (Classical.choose_spec (directed_of (· ≤ ·) i j)).1
    (Classical.choose_spec (directed_of (· ≤ ·) i j)).2 hik hjk a

/-- Canonical embedding–projection pair `embedProj S i : D i ⇄ EPBilimit S`. -/
noncomputable def embedProj (S : EPDiagram D) (i : I) :
    EmbeddingProjectionPair (D i) (EPBilimit S) where
  e := embed S i; p := proj S i
  p_comp_e a := by
    change (embed S i a).val i = a; rw [embed_val_eq S (le_refl i) (le_refl i) a, S.ep_refl i]; rfl
  e_comp_p_le x j := by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    rw [proj_apply, embed_val_eq S hik hjk (x.val i), ← x.compat hik, ← x.compat hjk]
    exact (S.ep hjk).p.monotone ((S.ep hik).e_p_le (x.val k))

@[simp] theorem embedProj_e (S : EPDiagram D) (i : I) : (embedProj S i).e = embed S i := by rfl

@[simp] theorem embedProj_p (S : EPDiagram D) (i : I) : (embedProj S i).p = proj S i := by rfl

theorem embedProj_comp_ep (S : EPDiagram D) {i j : I} (hij : i ≤ j) :
    (embedProj S j).comp (S.ep hij) = embedProj S i :=
  EmbeddingProjectionPair.ext_p (DFunLike.ext _ _ fun x ↦ x.compat hij)

theorem embed_comp_proj_mono (S : EPDiagram D) {i j : I} (hij : i ≤ j) :
    (embed S i).comp (proj S i) ≤ (embed S j).comp (proj S j) := fun x ↦ by
  have hcomp := embedProj_comp_ep S hij
  have he : embed S i = (embed S j).comp (S.ep hij).e := by
    simpa using (congrArg EmbeddingProjectionPair.e hcomp).symm
  have hp : proj S i = (S.ep hij).p.comp (proj S j) := by
    simpa using (congrArg EmbeddingProjectionPair.p hcomp).symm
  change embed S i (proj S i x) ≤ embed S j (proj S j x)
  rw [he, hp]; exact (embed S j).monotone ((S.ep hij).e_p_le (proj S j x))

/-- **Scott's Limit–Colimit Coincidence (Identity Approximation)**. -/
theorem isLUB_embed_comp_proj [Nonempty I] (S : EPDiagram D) :
    let ℱ : Set (ScottContinuousHom (EPBilimit S) (EPBilimit S)) :=
      Set.range fun i : I ↦ (embed S i).comp (proj S i)
    ℱ.Nonempty ∧ DirectedOn (· ≤ ·) ℱ ∧ IsLUB ℱ (ScottContinuousHom.id (EPBilimit S)) :=
  ⟨⟨_, Classical.arbitrary I, rfl⟩, fun _ ⟨i, h1⟩ _ ⟨j, h2⟩ ↦
    let ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    ⟨_, ⟨k, rfl⟩, h1 ▸ embed_comp_proj_mono S hik, h2 ▸ embed_comp_proj_mono S hjk⟩,
    fun _ ⟨i, hEq⟩ x ↦ hEq ▸ (embedProj S i).e_p_le x, fun _ hg x j ↦
      (show ((embed S j).comp (proj S j) x).val j = x.val j from (embedProj S j).p_e _) ▸
        hg ⟨j, rfl⟩ x j⟩

/-- **Colimit Universal Property of `EPBilimit S` in `DCPO`**. -/
theorem bilimit_colimit_universal [Nonempty I] (S : EPDiagram D) {E : Type*} [PartialOrder E]
    [IsDirectedComplete E] (f : ∀ i : I, ScottContinuousHom (D i) E)
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), (f j).comp (S.ep h).e = f i) :
    ∃! F : ScottContinuousHom (EPBilimit S) E, ∀ i : I, F.comp (embed S i) = f i := by
  let 𝒢 : Set (ScottContinuousHom (EPBilimit S) E) := Set.range fun i : I ↦ (f i).comp (proj S i)
  have hmono : ∀ ⦃i j : I⦄, i ≤ j → (f i).comp (proj S i) ≤ (f j).comp (proj S j) :=
    fun i j h x ↦ by
      change f i (x.val i) ≤ f j (x.val j)
      rw [← hf h, ScottContinuousHom.comp_apply, ← x.compat h]
      exact (f j).monotone ((S.ep h).e_p_le (x.val j))
  have h𝒢ne : 𝒢.Nonempty := ⟨_, Classical.arbitrary I, rfl⟩
  have h𝒢dir : DirectedOn (· ≤ ·) 𝒢 := fun _ ⟨i, h1⟩ _ ⟨j, h2⟩ ↦
    let ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j; ⟨_, ⟨k, rfl⟩, h1 ▸ hmono hik, h2 ▸ hmono hjk⟩
  let F : ScottContinuousHom (EPBilimit S) E := directedSup 𝒢 h𝒢ne h𝒢dir
  have hFlub : IsLUB 𝒢 F := isLUB_directedSup h𝒢ne h𝒢dir
  refine ⟨F, fun i ↦ DFunLike.ext _ _ fun a ↦ le_antisymm ?_ ?_, fun G hG ↦ ?_⟩
  · rw [ScottContinuousHom.comp_apply, directedSup_scottContinuousHom_apply h𝒢ne h𝒢dir]
    refine (isLUB_directedSup (h𝒢ne.image _) _).2 fun _ ⟨_, ⟨j, h1⟩, h2⟩ ↦ by
      subst h1 h2; obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      have h1 : f j ((embed S i a).val j) ≤ f k ((embed S i a).val k) := hmono hjk (embed S i a)
      rw [show (embed S i a).val k = (S.ep hik).e a by
        rw [embed_val_eq S hik (le_refl k) a, S.ep_refl k]; rfl] at h1
      exact h1.trans_eq
        (by simpa [ScottContinuousHom.comp_apply] using DFunLike.congr_fun (hf hik) a)
  · have hpe : (embed S i a).val i = a := (embedProj S i).p_e a
    simpa [ScottContinuousHom.comp_apply, hpe] using hFlub.1 ⟨i, rfl⟩ (embed S i a)
  · obtain ⟨hℱne, hℱdir, hℱlub⟩ := isLUB_embed_comp_proj S
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hGx := G.scottContinuous (hℱne.image _) (directedOn_scottContinuousHom_eval_image hℱdir x)
      (scottContinuous_eval_at x hℱne hℱdir hℱlub)
    have hset : G '' ((fun h : ScottContinuousHom (EPBilimit S) (EPBilimit S) ↦ h x) ''
        Set.range fun i : I ↦ (embed S i).comp (proj S i)) =
        (fun g : ScottContinuousHom (EPBilimit S) E ↦ g x) '' 𝒢 := by
      ext e; simp only [Set.mem_image, Set.mem_range, 𝒢]
      exact ⟨fun ⟨_, ⟨_, ⟨i, h1⟩, h2⟩, h3⟩ ↦ ⟨(f i).comp (proj S i), ⟨i, rfl⟩, by
          subst h1 h2 h3
          simpa [ScottContinuousHom.comp_apply] using (DFunLike.congr_fun (hG i) _).symm⟩,
        fun ⟨_, ⟨i, h1⟩, h2⟩ ↦ ⟨embed S i (x.val i), ⟨(embed S i).comp (proj S i), ⟨i, rfl⟩, rfl⟩,
          by
            subst h1 h2
            simpa [ScottContinuousHom.comp_apply] using DFunLike.congr_fun (hG i) _⟩⟩
    rw [hset] at hGx; exact hGx.unique (scottContinuous_eval_at x h𝒢ne h𝒢dir hFlub)

/-- The bilimit of a directed ep-diagram of algebraic dcpos is algebraic. -/
theorem isAlgebraicPreorder_epBilimit [Nonempty I] [∀ i, IsAlgebraicPreorder (D i)]
    (S : EPDiagram D) : IsAlgebraicPreorder (EPBilimit S) := by
  rw [isAlgebraicPreorder_iff_compact_le]
  have heq : ∀ ⦃a b : I⦄ (h : a ≤ b) (c : D a), embed S a c = embed S b ((S.ep h).e c) :=
    fun _ _ h c ↦ by simpa [ScottContinuousHom.comp_apply] using (DFunLike.congr_fun
      (congrArg EmbeddingProjectionPair.e (embedProj_comp_ep S h)) c).symm
  have hK : ∀ x : EPBilimit S,
      let K : Set (EPBilimit S) :=
        {c | ∃ (i : I) (k : D i), IsCompactElement k ∧ k ≤ x.val i ∧ c = embed S i k}
      K.Nonempty ∧ DirectedOn (· ≤ ·) K ∧ IsLUB K x := fun x ↦
    ⟨let i := Classical.arbitrary I; let ⟨k, hk, hkx⟩ := (isAlgebraicPreorder_iff_compact_le.mp
        (inferInstance : IsAlgebraicPreorder (D i))).1 (x.val i)
      ⟨embed S i k, i, k, hk, hkx, rfl⟩,
    fun _ ⟨i₁, k₁, hk₁, _, hEq1⟩ _ ⟨i₂, k₂, hk₂, _, hEq2⟩ ↦ by
      subst hEq1 hEq2; obtain ⟨m, h1m, h2m⟩ := directed_of (· ≤ ·) i₁ i₂
      obtain ⟨k, ⟨hk, hkx⟩, hk1, hk2⟩ := (isAlgebraicPreorder_iff_compact_le.mp
        (inferInstance : IsAlgebraicPreorder (D m))).2.1 (x.val m)
        _ ⟨(S.ep h1m).e_preserves_isCompactElement hk₁,
          ((S.ep h1m).galoisConnection _ _).mpr (by rwa [x.compat h1m])⟩
        _ ⟨(S.ep h2m).e_preserves_isCompactElement hk₂,
          ((S.ep h2m).galoisConnection _ _).mpr (by rwa [x.compat h2m])⟩
      exact ⟨embed S m k, ⟨m, k, hk, hkx, rfl⟩, (heq h1m k₁).symm ▸ (embed S m).monotone hk1,
        (heq h2m k₂).symm ▸ (embed S m).monotone hk2⟩,
    fun _ ⟨i, k, _, hkx, hEq⟩ ↦ hEq ▸ ((embedProj S i).galoisConnection k x).mpr hkx,
    fun y hy i ↦ ((isAlgebraicPreorder_iff_compact_le.mp
        (inferInstance : IsAlgebraicPreorder (D i))).2.2 (x.val i)).2 fun k ⟨hk, hkx⟩ ↦
      (show (embed S i k).val i = k from (embedProj S i).p_e k) ▸ hy ⟨i, k, hk, hkx, rfl⟩ i⟩
  refine ⟨fun x ↦ let ⟨⟨_, i, k, hk, hkx, rfl⟩, _, hlub⟩ := hK x;
      ⟨embed S i k, (embedProj S i).e_preserves_isCompactElement hk, hlub.1 ⟨i, k, hk, hkx, rfl⟩⟩,
    fun x c₁ ⟨hc₁, hc₁x⟩ c₂ ⟨hc₂, hc₂x⟩ ↦ let ⟨hne, hdir, hlub⟩ := hK x
      let ⟨u₁, hu₁, hc₁u₁⟩ := hc₁ _ x hne hdir hlub hc₁x
      let ⟨u₂, hu₂, hc₂u₂⟩ := hc₂ _ x hne hdir hlub hc₂x
      let ⟨_, ⟨i, k, hk, hkx, hEq⟩, hu₁u, hu₂u⟩ := hdir u₁ hu₁ u₂ hu₂
      ⟨embed S i k, ⟨(embedProj S i).e_preserves_isCompactElement hk,
        hlub.1 ⟨i, k, hk, hkx, rfl⟩⟩, hc₁u₁.trans (hEq ▸ hu₁u), hc₂u₂.trans (hEq ▸ hu₂u)⟩,
    fun x ↦ ⟨fun _ hc ↦ hc.2, fun _ hy ↦ (hK x).2.2.2 fun _ ⟨i, k, hk, hkx, hEq⟩ ↦
      hEq ▸ hy ⟨(embedProj S i).e_preserves_isCompactElement hk,
        ((embedProj S i).galoisConnection k x).mpr hkx⟩⟩⟩
end DirectedCompleteBilimit

/-- The bilimit of a directed ep-diagram of algebraic Scott domains is an algebraic Scott domain. -/
instance instIsAlgebraicScottDomain [Nonempty I] [IsDirected I (· ≤ ·)]
    [∀ i, IsAlgebraicScottDomain (D i)] : IsAlgebraicScottDomain (EPBilimit S) where
  toIsDirectedComplete := inferInstance; toIsAlgebraicPreorder := isAlgebraicPreorder_epBilimit S
  exists_bot := ⟨⟨fun i ↦ IsAlgebraicScottDomain.bot (D i), fun _ _ h ↦
      le_antisymm ((S.ep h).p_preserves_isBot (IsAlgebraicScottDomain.isBot_bot _) _)
        (IsAlgebraicScottDomain.bot_le _)⟩, fun x i ↦ IsAlgebraicScottDomain.bot_le (x.val i)⟩
  exists_isLUB_of_bddAbove A hAne hbdd := by
    obtain ⟨z, hz⟩ := hbdd
    let y : ∀ i : I, D i := fun i ↦ IsAlgebraicScottDomain.bddSup
      ((fun x : EPBilimit S ↦ x.val i) '' A) (hAne.image _)
      ⟨z.val i, fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hz hx i⟩
    have hymono : ∀ ⦃i j : I⦄, i ≤ j → embed S i (y i) ≤ embed S j (y j) := fun i j h ↦ by
      have hcomp : embed S i (y i) = embed S j ((S.ep h).e (y i)) := by
        simpa [ScottContinuousHom.comp_apply] using (DFunLike.congr_fun
          (congrArg EmbeddingProjectionPair.e (embedProj_comp_ep S h)) (y i)).symm
      rw [hcomp]
      refine (embed S j).monotone (((S.ep h).galoisConnection _ _).mpr
        ((IsAlgebraicScottDomain.bddSup_le_iff _ _).mpr fun _ ⟨x, hx, hEq⟩ ↦ by
          rw [← hEq]; dsimp only; rw [← x.compat h]; exact (S.ep h).p.monotone
            (IsAlgebraicScottDomain.le_bddSup (hAne.image _) _ ⟨x, hx, rfl⟩)))
    obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB (⟨_, Classical.arbitrary I, rfl⟩ :
      (Set.range fun i : I ↦ embed S i (y i)).Nonempty) fun _ ⟨i, h1⟩ _ ⟨j, h2⟩ ↦
        let ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
        ⟨_, ⟨k, rfl⟩, h1 ▸ hymono hik, h2 ▸ hymono hjk⟩
    refine ⟨u, fun x hx j ↦ ?_, fun w hw ↦ hu.2 fun _ ⟨i, hEq⟩ ↦ hEq ▸
      ((embedProj S i).galoisConnection (y i) w).mpr
        ((IsAlgebraicScottDomain.bddSup_le_iff _ _).mpr fun _ ⟨x, hx, hEq'⟩ ↦ hEq' ▸ hw hx i)⟩
    exact (show (embed S j (x.val j)).val j = x.val j from (embedProj S j).p_e (x.val j)) ▸
      (((embed S j).monotone (IsAlgebraicScottDomain.le_bddSup (hAne.image _) _
        ⟨x, hx, rfl⟩)).trans (hu.1 ⟨j, rfl⟩)) j

theorem isAlgebraicScottDomain_epBilimit [Nonempty I] [IsDirected I (· ≤ ·)]
    [∀ i, IsAlgebraicScottDomain (D i)] (S : EPDiagram D) :
    IsAlgebraicScottDomain (EPBilimit S) := inferInstance
end EPBilimit

/-- A pointed directed-complete partial order. -/
structure PointedDcpo.{v} where
  /-- Underlying type. -/ carrier : Type v
  [partialOrder : PartialOrder carrier]
  [directedComplete : IsDirectedComplete carrier]
  /-- Least element. -/ bot : carrier
  isBot_bot : IsBot bot
attribute [instance] PointedDcpo.partialOrder PointedDcpo.directedComplete
instance : CoeSort PointedDcpo.{u} (Type u) := ⟨PointedDcpo.carrier⟩

/-- The bilimit of an `ℕ`-indexed ep-diagram of pointed dcpos, packaged as a `PointedDcpo`. -/
@[expose] def bilimitPointedDcpo (D : ℕ → PointedDcpo.{u})
    (S : EPDiagram (fun n ↦ (D n : Type u))) : PointedDcpo.{u} where
  carrier := EPBilimit S
  bot := ⟨fun n ↦ (D n).bot, fun _ _ h ↦
    le_antisymm ((S.ep h).p_preserves_isBot (D _).isBot_bot _) ((D _).isBot_bot _)⟩
  isBot_bot x n := (D n).isBot_bot (x.val n)

/-- A **locally continuous ep-endofunctor** on pointed dcpos. -/
structure LocallyContinuousEPFunctor.{v} where
  /-- Action on objects. -/ obj : PointedDcpo.{v} → PointedDcpo.{v}
  /-- Action on ep-pairs. -/
  map : ∀ {D E : PointedDcpo.{v}},
    EmbeddingProjectionPair D E → EmbeddingProjectionPair (obj D) (obj E)
  map_id : ∀ D : PointedDcpo.{v},
    map (EmbeddingProjectionPair.id D) = EmbeddingProjectionPair.id (obj D)
  map_comp : ∀ {D E F : PointedDcpo.{v}}
    (ep₂ : EmbeddingProjectionPair E F) (ep₁ : EmbeddingProjectionPair D E),
    map (ep₂.comp ep₁) = (map ep₂).comp (map ep₁)
  locallyContinuous : ∀ (D : ℕ → PointedDcpo.{v}) (S : EPDiagram (fun n ↦ (D n : Type v))),
    IsLUB (Set.range fun n : ℕ ↦
      (map (EPBilimit.embedProj S n :
        EmbeddingProjectionPair (D n) (bilimitPointedDcpo D S))).e.comp
      (map (EPBilimit.embedProj S n :
        EmbeddingProjectionPair (D n) (bilimitPointedDcpo D S))).p)
      (ScottContinuousHom.id (obj (bilimitPointedDcpo D S)))

/-- Iterative objects `F^n(D₀)` of a locally continuous ep-endofunctor. -/
@[expose] def iterObj (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u}) :
    ℕ → PointedDcpo.{u}
  | 0 => D₀ | n + 1 => F.obj (iterObj F D₀ n)

/-- One-step ep-pair `F^n(ep₀) : F^n(D₀) ⇄ F^{n+1}(D₀)`. -/
def iterStep (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u})
    (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) :
    ∀ n : ℕ, EmbeddingProjectionPair (iterObj F D₀ n) (iterObj F D₀ (n + 1))
  | 0 => ep₀ | n + 1 => F.map (iterStep F D₀ ep₀ n)

private def iterEP (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u})
    (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) :
    ∀ {m n : ℕ}, m ≤ n → EmbeddingProjectionPair (iterObj F D₀ m) (iterObj F D₀ n)
  | m, n, h => if heq : m = n then heq ▸ EmbeddingProjectionPair.id (iterObj F D₀ m)
    else match n, h, heq with
      | 0, h, heq => False.elim (heq (Nat.le_zero.mp h))
      | n + 1, h, heq =>
        (iterStep F D₀ ep₀ n).comp (iterEP F D₀ ep₀ (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

/-- The `ω`-indexed ep-diagram `D₀ ⇄ F(D₀) ⇄ F²(D₀) ⇄ ...`. -/
def iterDiagram (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u})
    (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) :
    EPDiagram (fun n : ℕ ↦ (iterObj F D₀ n : Type u)) where
  ep _ _ h := iterEP F D₀ ep₀ h; ep_refl _ := by rw [iterEP]; simp
  ep_trans i j k hij hjk := by
    induction k with
    | zero => obtain rfl := Nat.le_zero.mp hjk; obtain rfl := Nat.le_zero.mp hij; rw [iterEP]; simp
    | succ k ih =>
      by_cases hjk_eq : j = k + 1
      · subst hjk_eq; (conv_rhs => lhs; rw [iterEP]); simp
      · have hjk' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjk hjk_eq)
        have hik_ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt hij (Nat.lt_succ_of_le hjk'))
        conv_lhs => unfold iterEP
        conv_rhs => lhs; unfold iterEP
        simp only [hik_ne, hjk_eq, dite_false]; rw [ih hjk', EmbeddingProjectionPair.comp_assoc]

private lemma iterDiagram_ep_succ (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u})
    (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) (n : ℕ) :
    (iterDiagram F D₀ ep₀).ep (Nat.le_succ n) = iterStep F D₀ ep₀ n := by
  change iterEP F D₀ ep₀ (Nat.le_succ n) = iterStep F D₀ ep₀ n; conv_lhs => unfold iterEP
  have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n); simp only [hne, dite_false]
  rw [show iterEP F D₀ ep₀ (le_refl n) = EmbeddingProjectionPair.id (iterObj F D₀ n) by
    rw [iterEP]; simp, EmbeddingProjectionPair.comp_id]

/-- The bilimit of `iterDiagram F D₀ ep₀` packaged as a `PointedDcpo`. -/
@[expose] def iterBilimit (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u})
    (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) : PointedDcpo.{u} :=
  bilimitPointedDcpo (iterObj F D₀) (iterDiagram F D₀ ep₀)

/-- **Lambek / Scott–Plotkin Recursive Domain Equation**: `iterBilimit ≃o F(iterBilimit)`. -/
noncomputable def lambekBilimitOrderIso (F : LocallyContinuousEPFunctor.{u})
    (D₀ : PointedDcpo.{u}) (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) :
    iterBilimit F D₀ ep₀ ≃o F.obj (iterBilimit F D₀ ep₀) :=
  let S := iterDiagram F D₀ ep₀
  let L := bilimitPointedDcpo (iterObj F D₀) S
  let embL : ∀ n : ℕ, EmbeddingProjectionPair (iterObj F D₀ n) L := fun n ↦ EPBilimit.embedProj S n
  let c : ∀ n : ℕ, EmbeddingProjectionPair (iterObj F D₀ n) (F.obj L) := fun n ↦
    (F.map (embL n)).comp (iterStep F D₀ ep₀ n)
  have hc_succ : ∀ n : ℕ, c (n + 1) = F.map (embL n) := fun n ↦ by
    change (F.map (embL (n + 1))).comp (F.map (iterStep F D₀ ep₀ n)) = F.map (embL n)
    rw [← F.map_comp, ← iterDiagram_ep_succ F D₀ ep₀ n]
    exact congrArg F.map (EPBilimit.embedProj_comp_ep S (Nat.le_succ n))
  have hc_compat : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), (c n).comp (S.ep h) = c m := by
    intro m n h; induction h with
    | refl => simp [S.ep_refl m]
    | @step n hmn ih => rw [S.ep_trans hmn (Nat.le_succ n), ← EmbeddingProjectionPair.comp_assoc,
        hc_succ n, iterDiagram_ep_succ F D₀ ep₀ n]; exact ih
  let hexE := EPBilimit.bilimit_colimit_universal S (fun n ↦ (c n).e)
    (fun _ _ h ↦ congrArg EmbeddingProjectionPair.e (hc_compat h))
  let Φe := Classical.choose hexE
  have hΦe : ∀ n, Φe.comp (EPBilimit.embed S n) = (c n).e := (Classical.choose_spec hexE).1
  let hexP := EPBilimit.bilimit_limit_universal S (fun n ↦ (c n).p)
    (fun _ _ h ↦ congrArg EmbeddingProjectionPair.p (hc_compat h))
  let Φp := Classical.choose hexP
  have hΦp : ∀ n, (EPBilimit.proj S n).comp Φp = (c n).p := (Classical.choose_spec hexP).1
  have hleft : ∀ x : L, Φp (Φe x) = x := by
    obtain ⟨_, _, huniq⟩ := EPBilimit.bilimit_colimit_universal S (fun n ↦ EPBilimit.embed S n)
      (fun _ _ h ↦ congrArg EmbeddingProjectionPair.e (EPBilimit.embedProj_comp_ep S h))
    refine fun x ↦ DFunLike.congr_fun ((huniq (Φp.comp Φe) fun n ↦ DFunLike.ext _ _ fun a ↦
      EPBilimit.ext fun m ↦ by
        have hp_m := DFunLike.congr_fun (hΦp m) (Φe (EPBilimit.embed S n a))
        have he_n := DFunLike.congr_fun (hΦe n) a
        simp only [ScottContinuousHom.comp_apply, EPBilimit.proj_apply] at hp_m he_n
        rw [show ((Φp.comp Φe).comp (EPBilimit.embed S n) a).val m = (c m).p ((c n).e a) by
          simpa [ScottContinuousHom.comp_apply, he_n] using hp_m]
        obtain ⟨k, hnk, hmk⟩ := directed_of (· ≤ ·) n m; rw [EPBilimit.embed_val_eq S hnk hmk a]
        have hn' := DFunLike.congr_fun (congrArg EmbeddingProjectionPair.e (hc_compat hnk)) a
        have hm' := DFunLike.congr_fun (congrArg EmbeddingProjectionPair.p (hc_compat hmk))
          ((c k).e ((S.ep hnk).e a))
        simp only [EmbeddingProjectionPair.comp_e, EmbeddingProjectionPair.comp_p,
          ScottContinuousHom.comp_apply] at hn' hm'; rw [← hn', ← hm', (c k).p_e]).trans
      (huniq (ScottContinuousHom.id L) fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl).symm) x
  have hle1 : Φe.comp Φp ≤ ScottContinuousHom.id (F.obj L) := fun y ↦ by
    obtain ⟨hℱne, hℱdir, hℱlub⟩ := EPBilimit.isLUB_embed_comp_proj S
    refine (Φe.scottContinuous (hℱne.image _) (directedOn_scottContinuousHom_eval_image hℱdir
      (Φp y)) (scottContinuous_eval_at (Φp y) hℱne hℱdir hℱlub)).2
        fun _ ⟨_, ⟨_, ⟨n, h1⟩, h2⟩, h3⟩ ↦ by
          subst h1 h2 h3
          have he_n := DFunLike.congr_fun (hΦe n) ((Φp y).val n)
          have hp_n := DFunLike.congr_fun (hΦp n) y
          simp only [ScottContinuousHom.comp_apply, EPBilimit.proj_apply] at he_n hp_n
          change Φe (EPBilimit.embed S n ((Φp y).val n)) ≤ y; rw [he_n, hp_n]; exact (c n).e_p_le y
  have hle2 : ScottContinuousHom.id (F.obj L) ≤ Φe.comp Φp :=
    (F.locallyContinuous (iterObj F D₀) S).2 fun _ ⟨n, hEq⟩ y ↦ by
      rw [← hEq]; dsimp only [ScottContinuousHom.comp_apply]
      have he := DFunLike.congr_fun (hΦe (n + 1)) ((Φp y).val (n + 1))
      have hp := DFunLike.congr_fun (hΦp (n + 1)) y
      simp only [ScottContinuousHom.comp_apply, EPBilimit.proj_apply] at he hp
      change (F.map (embL n)).e ((F.map (embL n)).p y) ≤ Φe (Φp y)
      rw [show (F.map (embL n)).e ((F.map (embL n)).p y) = (c (n + 1)).e ((c (n + 1)).p y) by
        rw [hc_succ n]; rfl, ← hp, ← he]
      exact Φe.monotone ((EPBilimit.embedProj S (n + 1)).e_p_le (Φp y))
  { toFun := Φe, invFun := Φp, left_inv := hleft
    right_inv := fun y ↦ DFunLike.congr_fun (le_antisymm hle1 hle2) y
    map_rel_iff' := fun {x₁ x₂} ↦ ⟨fun h ↦ by
      have h' : Φp (Φe x₁) ≤ Φp (Φe x₂) := Φp.monotone h; rwa [hleft x₁, hleft x₂] at h',
      fun h ↦ Φe.monotone h⟩ }

/-- Evaluation formula of `lambekBilimitOrderIso` on canonical embeddings `embed S n`. -/
theorem lambekBilimitOrderIso_apply_embed (F : LocallyContinuousEPFunctor.{u})
    (D₀ : PointedDcpo.{u}) (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)) (n : ℕ)
    (a : iterObj F D₀ n) :
    lambekBilimitOrderIso F D₀ ep₀ (EPBilimit.embed (iterDiagram F D₀ ep₀) n a) =
      (F.map (EPBilimit.embedProj (iterDiagram F D₀ ep₀) n)).e ((iterStep F D₀ ep₀ n).e a) := by
  let S := iterDiagram F D₀ ep₀
  let L := bilimitPointedDcpo (iterObj F D₀) S
  let embL : ∀ k : ℕ, EmbeddingProjectionPair (iterObj F D₀ k) L := fun k ↦ EPBilimit.embedProj S k
  have hc : ∀ ⦃m k : ℕ⦄ (h : m ≤ k),
      ((F.map (embL k)).comp (iterStep F D₀ ep₀ k)).comp (S.ep h) =
        (F.map (embL m)).comp (iterStep F D₀ ep₀ m) := by
    intro m k h; induction h with
    | refl => simp [S.ep_refl m]
    | @step k hmk ih =>
      have hc_succ : (F.map (embL (k + 1))).comp (iterStep F D₀ ep₀ (k + 1)) = F.map (embL k) := by
        change (F.map (embL (k + 1))).comp (F.map (iterStep F D₀ ep₀ k)) = F.map (embL k)
        rw [← F.map_comp, ← iterDiagram_ep_succ F D₀ ep₀ k]
        exact congrArg F.map (EPBilimit.embedProj_comp_ep S (Nat.le_succ k))
      rw [S.ep_trans hmk (Nat.le_succ k), ← EmbeddingProjectionPair.comp_assoc, hc_succ,
        iterDiagram_ep_succ F D₀ ep₀ k]; exact ih
  exact DFunLike.congr_fun ((Classical.choose_spec (EPBilimit.bilimit_colimit_universal S
    (fun k ↦ ((F.map (embL k)).comp (iterStep F D₀ ep₀ k)).e)
    (fun _ _ h ↦ congrArg EmbeddingProjectionPair.e (hc h)))).1 n) a

/-- Coordinate evaluation formula of `(lambekBilimitOrderIso F D₀ ep₀).symm`. -/
theorem lambekBilimitOrderIso_symm_val (F : LocallyContinuousEPFunctor.{u})
    (D₀ : PointedDcpo.{u}) (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀))
    (y : F.obj (iterBilimit F D₀ ep₀)) (n : ℕ) :
    ((lambekBilimitOrderIso F D₀ ep₀).symm y).val n =
      (iterStep F D₀ ep₀ n).p ((F.map (EPBilimit.embedProj (iterDiagram F D₀ ep₀) n)).p y) := by
  let S := iterDiagram F D₀ ep₀
  let L := bilimitPointedDcpo (iterObj F D₀) S
  let embL : ∀ k : ℕ, EmbeddingProjectionPair (iterObj F D₀ k) L := fun k ↦ EPBilimit.embedProj S k
  have hc : ∀ ⦃m k : ℕ⦄ (h : m ≤ k),
      ((F.map (embL k)).comp (iterStep F D₀ ep₀ k)).comp (S.ep h) =
        (F.map (embL m)).comp (iterStep F D₀ ep₀ m) := by
    intro m k h; induction h with
    | refl => simp [S.ep_refl m]
    | @step k hmk ih =>
      have hc_succ : (F.map (embL (k + 1))).comp (iterStep F D₀ ep₀ (k + 1)) = F.map (embL k) := by
        change (F.map (embL (k + 1))).comp (F.map (iterStep F D₀ ep₀ k)) = F.map (embL k)
        rw [← F.map_comp, ← iterDiagram_ep_succ F D₀ ep₀ k]
        exact congrArg F.map (EPBilimit.embedProj_comp_ep S (Nat.le_succ k))
      rw [S.ep_trans hmk (Nat.le_succ k), ← EmbeddingProjectionPair.comp_assoc, hc_succ,
        iterDiagram_ep_succ F D₀ ep₀ k]; exact ih
  exact DFunLike.congr_fun ((Classical.choose_spec (EPBilimit.bilimit_limit_universal S
    (fun k ↦ ((F.map (embL k)).comp (iterStep F D₀ ep₀ k)).p)
    (fun _ _ h ↦ congrArg EmbeddingProjectionPair.p (hc h)))).1 n) y

/-- **Scott's Reflexive Self-Arrow EP-Functor** `F(D) = [D → D]`. -/
@[expose] def selfArrowEPFunctor : LocallyContinuousEPFunctor.{u} where
  obj D := { carrier := ScottContinuousHom D D
             bot := ⟨fun _ ↦ D.bot, ScottContinuous.const D.bot⟩
             isBot_bot := fun _ _ ↦ D.isBot_bot _ }
  map ep :=
    { e := ⟨fun f ↦ ep.e.comp (f.comp ep.p), fun ℱ hℱne hℱdir _ hglub ↦
        ⟨fun _ ⟨_, hf, hEq⟩ c ↦ hEq ▸ ep.e.monotone (hglub.1 hf (ep.p c)), fun _ hh c ↦
          (ep.e.scottContinuous (hℱne.image _) (directedOn_scottContinuousHom_eval_image hℱdir _)
            (scottContinuous_eval_at (ep.p c) hℱne hℱdir hglub)).2
            fun _ ⟨_, ⟨f, hf, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ hh ⟨f, hf, rfl⟩ c⟩⟩
      p := ⟨fun g ↦ ep.p.comp (g.comp ep.e), fun ℱ hℱne hℱdir _ hglub ↦
        ⟨fun _ ⟨_, hf, hEq⟩ c ↦ hEq ▸ ep.p.monotone (hglub.1 hf (ep.e c)), fun _ hh c ↦
          (ep.p.scottContinuous (hℱne.image _) (directedOn_scottContinuousHom_eval_image hℱdir _)
            (scottContinuous_eval_at (ep.e c) hℱne hℱdir hglub)).2
            fun _ ⟨_, ⟨f, hf, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ hh ⟨f, hf, rfl⟩ c⟩⟩
      p_comp_e := fun f ↦ DFunLike.ext _ _ fun x ↦ by
        change ep.p (ep.e (f (ep.p (ep.e x)))) = f x; simp
      e_comp_p_le := fun g y ↦ (ep.e_p_le _).trans (g.monotone (ep.e_p_le y)) }
  map_id _ := by ext _ _ <;> rfl
  map_comp _ _ := by ext _ _ <;> rfl
  locallyContinuous D S := by
    obtain ⟨hℱne, hℱdir, hℱlub⟩ := EPBilimit.isLUB_embed_comp_proj S
    refine ⟨?_, fun H hH f x ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩ f x
      exact ((EPBilimit.embedProj S n).e_p_le _).trans
        (f.monotone ((EPBilimit.embedProj S n).e_p_le x))
    · refine (f.scottContinuous (hℱne.image _) (directedOn_scottContinuousHom_eval_image hℱdir x)
        (scottContinuous_eval_at x hℱne hℱdir hℱlub)).2 fun _ ⟨_, ⟨_, ⟨m, h1⟩, h2⟩, h3⟩ ↦ ?_
      subst h1 h2 h3
      refine (scottContinuous_eval_at
        (f ((EPBilimit.embed S m).comp (EPBilimit.proj S m) x)) hℱne hℱdir hℱlub).2
        fun _ ⟨_, ⟨k, h4⟩, h5⟩ ↦ ?_
      subst h4 h5
      exact ((EPBilimit.embed_comp_proj_mono S (le_max_right m k) _).trans
        (((EPBilimit.embed S (max m k)).comp (EPBilimit.proj S (max m k))).monotone
          (f.monotone (EPBilimit.embed_comp_proj_mono S (le_max_left m k) x)))).trans
        (hH ⟨max m k, rfl⟩ f x)

/-- Initial pointed dcpo `Bool` for constructing Scott's nontrivial reflexive domain `D_∞`. -/
@[expose] def boolPointedDcpo : PointedDcpo.{0} where
  carrier := Bool; partialOrder := inferInstance
  directedComplete := isAlgebraicDcpo_bool.1; bot := false; isBot_bot b := Bool.false_le b

/-- Initial ep-pair `Bool ⇄ [Bool → Bool]` via constant maps and evaluation at `false`. -/
@[expose] def boolToSelfArrowEP :
    EmbeddingProjectionPair boolPointedDcpo (selfArrowEPFunctor.obj boolPointedDcpo) where
  e := ⟨fun b ↦ ⟨fun _ ↦ b, ScottContinuous.const b⟩,
    fun _ _ _ _ hSlub ↦ ⟨fun _ ⟨_, hb, hEq⟩ _ ↦ hEq ▸ hSlub.1 hb,
      fun _ hg x ↦ hSlub.2 fun b hb ↦ hg ⟨b, hb, rfl⟩ x⟩⟩
  p := ⟨fun f ↦ (show ScottContinuousHom Bool Bool from f) false, scottContinuous_eval_at false⟩
  p_comp_e _ := rfl
  e_comp_p_le f b := f.monotone (Bool.false_le b)

@[simp] theorem boolToSelfArrowEP_e_apply (b x : Bool) :
    (show ScottContinuousHom Bool Bool from boolToSelfArrowEP.e b) x = b := by rfl

@[simp] theorem boolToSelfArrowEP_p_apply (f : ScottContinuousHom Bool Bool) :
    boolToSelfArrowEP.p f = f false := by rfl

/-- **Scott's Nontrivial Reflexive Domain `D_∞`**: nontrivial with `D_∞ ≃o [D_∞ → D_∞]`. -/
theorem nontrivial_scottDInfinity :
    let DInf := iterBilimit selfArrowEPFunctor boolPointedDcpo boolToSelfArrowEP
    Nontrivial DInf ∧ Nonempty (DInf ≃o ScottContinuousHom DInf DInf) :=
  ⟨⟨⟨EPBilimit.embed (iterDiagram selfArrowEPFunctor boolPointedDcpo boolToSelfArrowEP) 0 false,
    EPBilimit.embed (iterDiagram selfArrowEPFunctor boolPointedDcpo boolToSelfArrowEP) 0 true,
    fun h ↦ Bool.false_ne_true ((EPBilimit.embedProj _ 0).e_injective h)⟩⟩,
    ⟨lambekBilimitOrderIso selfArrowEPFunctor boolPointedDcpo boolToSelfArrowEP⟩⟩

/-- **Embedding–Projection Bilimit & Recursive Domain Equation Theorem**. -/
theorem embeddingProjectionPair_bilimit_dcpo {I : Type*} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {D : I → Type*} [∀ i, PartialOrder (D i)]
    [∀ i, IsAlgebraicScottDomain (D i)] (S : EPDiagram D) :
    IsDirectedComplete (EPBilimit S) ∧ IsAlgebraicScottDomain (EPBilimit S) ∧
      IsLUB (Set.range fun i : I ↦ (EPBilimit.embed S i).comp (EPBilimit.proj S i))
        (ScottContinuousHom.id (EPBilimit S)) ∧
      (∀ (E : Type*) [PartialOrder E] [IsDirectedComplete E]
        (f : ∀ i : I, ScottContinuousHom (D i) E),
        (∀ ⦃i j : I⦄ (h : i ≤ j), (f j).comp (S.ep h).e = f i) →
        ∃! F : ScottContinuousHom (EPBilimit S) E, ∀ i : I, F.comp (EPBilimit.embed S i) = f i) ∧
      (∀ (F : LocallyContinuousEPFunctor.{u}) (D₀ : PointedDcpo.{u})
        (ep₀ : EmbeddingProjectionPair D₀ (F.obj D₀)),
        Nonempty (iterBilimit F D₀ ep₀ ≃o F.obj (iterBilimit F D₀ ep₀))) :=
  ⟨inferInstance, EPBilimit.isAlgebraicScottDomain_epBilimit S,
    (EPBilimit.isLUB_embed_comp_proj S).2.2,
    fun _ _ _ f hf ↦ EPBilimit.bilimit_colimit_universal S f hf,
    fun F D₀ ep₀ ↦ ⟨lambekBilimitOrderIso F D₀ ep₀⟩⟩
end EmbeddingProjectionBilimits

/-! ### Section 4: Hofmann–Mislove Duality over Canonical Carriers -/

section HofmannMislove

/-- **Proper Hofmann–Mislove Order Isomorphism** between proper canonical Scott-open filters on
`Opens X` and `Specialization (SmythPower X)`. -/
@[expose] noncomputable def hofmannMisloveProperOrderIso (X : Type*) [TopologicalSpace X]
    [QuasiSober X] :
    {Φ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens X) // Φ.IsProper} ≃o
      Specialization (SmythPower X) :=
  PaperLib.Order.HofmannMislove.hofmannMisloveProperOrderIso.trans
    { toFun := fun Q ↦ Specialization.toEquiv
        ⟨Q.ofDual.1, SmythPower.mem_nonemptyCompactSaturateds_iff.mpr Q.ofDual.2⟩
      invFun := fun Q ↦ OrderDual.toDual
        ⟨(Specialization.ofEquiv Q).carrier, (Specialization.ofEquiv Q).carrier_nonempty,
          (Specialization.ofEquiv Q).isCompactSaturated_carrier⟩
      left_inv _ := rfl
      right_inv Q := Specialization.ofEquiv.injective (UpperVietorisSpace.ext rfl)
      map_rel_iff' {Q₁ Q₂} := by
        change Specialization.toEquiv
            (⟨Q₁.ofDual.1, SmythPower.mem_nonemptyCompactSaturateds_iff.mpr Q₁.ofDual.2⟩ :
              SmythPower X) ≤
          Specialization.toEquiv
            (⟨Q₂.ofDual.1, SmythPower.mem_nonemptyCompactSaturateds_iff.mpr Q₂.ofDual.2⟩ :
              SmythPower X) ↔ Q₁ ≤ Q₂
        rw [SmythPower.specialization_le_iff_subset]; rfl }

@[simp, grind =] theorem coe_hofmannMisloveProperOrderIso_apply {X : Type*}
    [TopologicalSpace X] [QuasiSober X]
    (Φ : {Φ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens X) // Φ.IsProper}) :
    (Specialization.ofEquiv (hofmannMisloveProperOrderIso X Φ) : SmythPower X).carrier =
      PaperLib.Order.HofmannMislove.compactSaturatedKernel Φ.1 :=
  PaperLib.Order.HofmannMislove.coe_hofmannMisloveProperOrderIso_apply Φ

@[simp, grind =] theorem coe_hofmannMisloveProperOrderIso_symm_val {X : Type*}
    [TopologicalSpace X] [QuasiSober X] (Q : Specialization (SmythPower X)) :
    ((hofmannMisloveProperOrderIso X).symm Q).1 =
      PaperLib.Order.HofmannMislove.scottOpenFilterOfCompactSaturated
        ⟨(Specialization.ofEquiv Q).carrier,
          (Specialization.ofEquiv Q).isCompactSaturated_carrier⟩ :=
  PaperLib.Order.HofmannMislove.coe_hofmannMisloveProperOrderIso_symm_val _

/-- **Hofmann–Mislove Theorem** for quasi-sober spaces on canonical carriers. -/
theorem hofmannMislove_scottOpenFilter_compactSat (X : Type*) [TopologicalSpace X] [QuasiSober X] :
    Nonempty (PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens X) ≃o
      ({K : Set X // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) ∧
      Nonempty ({Φ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens X) //
        Φ.IsProper} ≃o Specialization (SmythPower X)) ∧
      ∀ (Φ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens X)) (U : Opens X),
        ((OrderDual.ofDual
          (PaperLib.Order.HofmannMislove.hofmannMisloveOrderIso Φ) :
            {K : Set X // TopologicalSpace.IsCompactSaturated K}) : Set X) ⊆ (U : Set X) ↔
          U ∈ Φ :=
  ⟨⟨PaperLib.Order.HofmannMislove.hofmannMisloveOrderIso⟩, ⟨hofmannMisloveProperOrderIso X⟩,
    fun Φ U ↦
      (PaperLib.Order.HofmannMislove.mem_filter_iff_compactSaturatedKernel_subset Φ U).symm⟩

/-- **Hofmann–Mislove Theorem for Continuous Domains** equipped with the Scott topology. -/
theorem hofmannMislove_continuousDomain (D : Type*) [PartialOrder D]
    [IsDirectedComplete D] [IsContinuousPreorder D] [TopologicalSpace D]
    [Topology.IsScott D Set.univ] :
    Nonempty (PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens D) ≃o
      ({K : Set D // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) ∧
      Nonempty ({Φ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens D) //
        Φ.IsProper} ≃o Specialization (SmythPower D)) :=
  have _ : QuasiSober D := Topology.IsScott.quasiSober D
  ⟨⟨PaperLib.Order.HofmannMislove.hofmannMisloveOrderIso⟩, ⟨hofmannMisloveProperOrderIso D⟩⟩

/-- Concrete Hofmann–Mislove witness on `Topology.WithScott Bool`. -/
theorem hofmannMislove_withScott_bool :
    Nonempty (PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens (Topology.WithScott Bool)) ≃o
      ({K : Set (Topology.WithScott Bool) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) :=
  have _ : IsDirectedComplete Bool := isAlgebraicDcpo_bool.1
  have _ : IsContinuousPreorder Bool := isContinuousDcpo_bool.2
  (hofmannMislove_continuousDomain (Topology.WithScott Bool)).1

/-- Concrete Hofmann–Mislove witness on `Topology.WithScott (Set ℕ)`. -/
theorem hofmannMislove_withScott_set_nat :
    Nonempty (PaperLib.Order.HofmannMislove.ScottOpenFilter
      (Opens (Topology.WithScott (Set ℕ))) ≃o
      ({K : Set (Topology.WithScott (Set ℕ)) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) :=
  have _ : IsDirectedComplete (Set ℕ) := isAlgebraicDcpo_set_nat.1
  have _ : IsContinuousPreorder (Set ℕ) := isContinuousDcpo_set_nat.2
  (hofmannMislove_continuousDomain (Topology.WithScott (Set ℕ))).1

end HofmannMislove

end PaperLib.Order.BifiniteDomain
