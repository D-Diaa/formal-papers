/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PermutationTriple.Morphism
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.SubgroupClassification

import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Regular

/-!
# Finiteness, Subgroup Bridge, and Hurwitz Enumeration of Degree-`n` Cover Classes

This module equips all five degree-`n` isomorphism-class quotients over the thrice-punctured sphere
(fiber-numbered covers, pointed covers, bare covers, topological branched covers, and analytic Belyi
pairs) with scoped `Fintype` instances and explicit cardinality transports to monodromy
permutation-triple classes. It also establishes the pointed cover subgroup classification, freeness
of pointed relabeling actions, the rooted Hurwitz identity, and the orbit-stabilizer and
pointed-fiber deck-group identities. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.ConnectedFiberNumberedCoverClass.instFintype`,
  `PaperLib.ConnectedPointedCoverClass.instFintype`, `PaperLib.ConnectedCoverClass.instFintype`,
  `PaperLib.TopBranchedCover.IsoClass.instFintype`,
  `PaperLib.AnalyticBelyiPair.instFintypeQuotientIsoSetoid`: scoped finiteness of degree-`n` cover,
  branched-cover, and analytic Belyi-pair isomorphism classes.
* `PaperLib.TopBranchedCover.IsoClass.restrictEquiv`: equivalence between topological branched-cover
  classes and bare connected cover classes of the thrice-punctured sphere.
* `PaperLib.ConnectedPointedCoverClass.subgroupEquiv`: bijection between pointed connected
  degree-`n` cover classes and index-`n` subgroups of `π₁(U, basePt)`.
* `PaperLib.ConnectedPointedCoverClass.factorial_pred_mul_card`: rooted Hurwitz identity
  `(n - 1)! * |M_n| = |C_n|`.
* `PaperLib.ConnectedFiberNumberedCover.forgetNumberingFiberEquivOrbitFinset`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_forgetNumbering_fiber_mul_card_deck`,
  `PaperLib.ConnectedFiberNumberedCover.ncard_preimage_forgetNumbering_mul_card_deck`:
  orbit-stabilizer deck-group weight identities for `forgetNumbering` fibers.
* `PaperLib.ConnectedFiberNumberedCover.forgetPointFiberEquiv`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_forgetPoint_fiber_mul_card_deck`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_forgetPoint_fiber_eq_one_iff_isRegular`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_forgetPoint_fiber_eq_iff_subsingleton_deck`:
  pointed forgetful fiber-size identity and regularity / trivial-deck characterizations.

## References

* A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten* (1891), Mathematische
  Annalen 39, DOI 10.1007/bf01199469.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  Springer-Verlag, DOI 10.1007/978-3-540-38361-1.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 1, §1.3, ISBN 0-521-79540-0.
-/

public section
noncomputable section

open CategoryTheory Equiv MulAction
open TauCeti TauCeti.RiemannSurface TauCeti.ThricePuncturedSphere

namespace PaperLib

namespace ConnectedFiberNumberedCoverClass

/-- Fiber-numbered connected cover classes of degree `n` form a finite type. -/
scoped instance instFintype (n : ℕ) :
    Fintype
      (TauCeti.ConnectedFiberNumberedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :=
  Fintype.ofEquiv (ConnectedTriple n) TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv.symm

/-- Number of fiber-numbered connected cover classes of degree `n` equals
`Fintype.card (ConnectedTriple n)`. -/
@[simp] theorem card_eq (n : ℕ) :
    Fintype.card
        (TauCeti.ConnectedFiberNumberedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n) =
      Fintype.card (ConnectedTriple n) :=
  Fintype.card_congr TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv

end ConnectedFiberNumberedCoverClass

namespace ConnectedPointedCoverClass

/-- Pointed connected cover classes of degree `n` form a finite type. -/
scoped instance instFintype (n : ℕ) :
    Fintype (TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :=
  Fintype.ofEquiv (MarkedIsoClass n) TauCeti.ConnectedPointedCoverClass.markedClassEquiv.symm

/-- Number of pointed connected cover classes of degree `n` equals
`Fintype.card (MarkedIsoClass n)`. -/
@[simp] theorem card_eq (n : ℕ) :
    Fintype.card
        (TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) =
      Fintype.card (MarkedIsoClass n) :=
  Fintype.card_congr TauCeti.ConnectedPointedCoverClass.markedClassEquiv

/-- **Pointed cover subgroup classification.** For `n ≠ 0`, pointed connected degree-`n` cover
classes of `(U, basePt)` correspond bijectively to index-`n` subgroups of `π₁(U, basePt)`. -/
def subgroupEquiv (n : ℕ) [NeZero n] :
    TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n ≃
      {H : Subgroup (FundamentalGroup ThricePuncturedSphere basePt) // H.index = n} :=
  TauCeti.ConnectedPointedCoverClass.markedClassEquiv.trans MarkedIsoClass.subgroupEquiv

/-- Defining equation for `PaperLib.ConnectedPointedCoverClass.subgroupEquiv`. -/
theorem subgroupEquiv_def (n : ℕ) [NeZero n] :
    subgroupEquiv n =
      TauCeti.ConnectedPointedCoverClass.markedClassEquiv.trans MarkedIsoClass.subgroupEquiv :=
  (rfl)

/-- Underlying subgroup attached to `C` by `PaperLib.ConnectedPointedCoverClass.subgroupEquiv`. -/
@[simp] theorem coe_subgroupEquiv_apply {n : ℕ} [NeZero n]
    (C : TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :
    (subgroupEquiv n C).1 = C.markedClass.subgroup := by
  rw [subgroupEquiv, Equiv.trans_apply, MarkedIsoClass.coe_subgroupEquiv_apply,
    TauCeti.ConnectedPointedCoverClass.markedClassEquiv_apply]

/-- Marked monodromy class of `(PaperLib.ConnectedPointedCoverClass.subgroupEquiv n).symm H`. -/
@[simp] theorem markedClass_subgroupEquiv_symm {n : ℕ} [NeZero n]
    (H : {H : Subgroup (FundamentalGroup ThricePuncturedSphere basePt) // H.index = n}) :
    ((subgroupEquiv n).symm H).markedClass = MarkedIsoClass.subgroupEquiv.symm H := by
  rw [subgroupEquiv_def, Equiv.symm_trans_apply,
    TauCeti.ConnectedPointedCoverClass.markedClass_markedClassEquiv_symm]

end ConnectedPointedCoverClass

namespace ConnectedCoverClass

/-- Bare connected cover classes of degree `n` form a finite type. -/
scoped instance instFintype (n : ℕ) :
    Fintype (TauCeti.ConnectedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :=
  Fintype.ofEquiv (ConnectedIsoClass n) TauCeti.ConnectedCoverClass.isoClassEquiv.symm

/-- Number of bare connected cover classes of degree `n` equals
`Fintype.card (ConnectedIsoClass n)`. -/
@[simp] theorem card_eq (n : ℕ) :
    Fintype.card (TauCeti.ConnectedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) =
      Fintype.card (ConnectedIsoClass n) :=
  Fintype.card_congr TauCeti.ConnectedCoverClass.isoClassEquiv

end ConnectedCoverClass

namespace TopBranchedCover.IsoClass

open scoped PaperLib.ConnectedCoverClass

/-- Restricting topological branched covers of degree `n` and filling punctures form an
equivalence of isomorphism-class types. -/
@[expose] def restrictEquiv (n : ℕ) :
    TauCeti.TopBranchedCover.IsoClass.{0} n ≃
      TauCeti.ConnectedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n :=
  ⟨TauCeti.TopBranchedCover.IsoClass.restrict, TauCeti.ConnectedCoverClass.toTopBranchedCover,
    fun c ↦ TauCeti.TopBranchedCover.IsoClass.restrict_injective
      (TauCeti.ConnectedCoverClass.restrict_toTopBranchedCover c.restrict),
    TauCeti.ConnectedCoverClass.restrict_toTopBranchedCover⟩

/-- Forward map of `PaperLib.TopBranchedCover.IsoClass.restrictEquiv` restricts over
`ℂ \ {0, 1}`. -/
@[simp] theorem restrictEquiv_apply {n : ℕ}
    (c : TauCeti.TopBranchedCover.IsoClass.{0} n) :
    restrictEquiv n c = c.restrict := rfl

/-- Inverse map of `PaperLib.TopBranchedCover.IsoClass.restrictEquiv` fills punctures via
`toTopBranchedCover`. -/
@[simp] theorem restrictEquiv_symm_apply {n : ℕ}
    (c : TauCeti.ConnectedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :
    (restrictEquiv n).symm c = c.toTopBranchedCover := rfl

/-- Isomorphism classes of degree-`n` topological branched covers form a finite type. -/
scoped instance instFintype (n : ℕ) :
    Fintype (TauCeti.TopBranchedCover.IsoClass.{0} n) :=
  Fintype.ofEquiv _ (restrictEquiv n).symm

/-- Number of degree-`n` topological branched-cover isomorphism classes equals
`Fintype.card (ConnectedIsoClass n)`. -/
@[simp] theorem card_eq (n : ℕ) :
    Fintype.card (TauCeti.TopBranchedCover.IsoClass.{0} n) = Fintype.card (ConnectedIsoClass n) :=
  (Fintype.card_congr (restrictEquiv n)).trans (PaperLib.ConnectedCoverClass.card_eq n)

end TopBranchedCover.IsoClass

namespace AnalyticBelyiPair

/-- Isomorphism classes of degree-`n` analytic Belyi pairs in `Type 0` form a finite type. -/
scoped instance instFintypeQuotientIsoSetoid (n : ℕ) :
    Fintype (Quotient (TauCeti.AnalyticBelyiPair.isoSetoid.{0} n)) :=
  Fintype.ofEquiv (ConnectedIsoClass n)
    (TauCeti.AnalyticBelyiPair.isoClassEquivConnectedIsoClass n).symm

/-- Number of degree-`n` analytic Belyi-pair isomorphism classes in `Type 0` equals
`Fintype.card (ConnectedIsoClass n)`. -/
@[simp] theorem card_quotient_isoSetoid (n : ℕ) :
    Fintype.card (Quotient (TauCeti.AnalyticBelyiPair.isoSetoid.{0} n)) =
      Fintype.card (ConnectedIsoClass n) :=
  Fintype.card_congr (TauCeti.AnalyticBelyiPair.isoClassEquivConnectedIsoClass n)

end AnalyticBelyiPair

/-- Pointed relabeling acts freely on pairs of numbered cover classes and marked sheet labels. -/
@[scoped instance] theorem isCancelSMul_connectedFiberNumberedCoverClass_prod {n : ℕ} :
    IsCancelSMul (Perm (Fin n))
      (TauCeti.ConnectedFiberNumberedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n ×
        Fin n) := by
  refine isCancelSMul_iff_stabilizer_eq_bot.mpr fun p ↦
    (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ ↦ ?_
  rw [mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq] at hτ
  have hT := (TauCeti.ConnectedFiberNumberedCoverClass.triple_smul τ p.1).symm.trans
    (congrArg _ hτ.1)
  exact IsCancelSMul.eq_one_of_smul (x := (p.1.triple, p.2)) (Prod.ext hT hτ.2)

/-- Every point stabilizer `stabilizer (Perm (Fin n)) i` acts freely on numbered cover classes. -/
@[scoped instance] theorem isCancelSMul_stabilizer_connectedFiberNumberedCoverClass {n : ℕ}
    (i : Fin n) :
    IsCancelSMul (stabilizer (Perm (Fin n)) i)
      (TauCeti.ConnectedFiberNumberedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :=
  isCancelSMul_iff_stabilizer_eq_bot.mpr fun C ↦ (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ ↦
    Subtype.ext <| IsCancelSMul.eq_one_of_smul (x := (C, i))
      (Prod.ext hτ (mem_stabilizer_iff.mp τ.2))

section RootedHurwitz

open scoped PaperLib.ConnectedFiberNumberedCoverClass PaperLib.ConnectedPointedCoverClass

/-- **Rooted Hurwitz identity for cover classes.** `(n - 1)! * |M_n| = |C_n|` for all `n : ℕ`. -/
theorem ConnectedPointedCoverClass.factorial_pred_mul_card (n : ℕ) :
    (n - 1).factorial *
        Fintype.card
          (TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) =
      Fintype.card
        (TauCeti.ConnectedFiberNumberedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n) := by
  rw [PaperLib.ConnectedPointedCoverClass.card_eq,
    PaperLib.ConnectedFiberNumberedCoverClass.card_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (ConnectedTriple 0) := ⟨fun t ↦ t.2.ne_zero rfl⟩
    have : IsEmpty (MarkedIsoClass 0) :=
      ⟨fun c ↦ by obtain ⟨t, _, _⟩ := MarkedIsoClass.mk_surjective c; exact t.2.ne_zero rfl⟩
    simp
  · exact MarkedIsoClass.factorial_pred_mul_card hn

end RootedHurwitz

namespace ConnectedFiberNumberedCover

section FiberEnumeration

variable {n : ℕ}
  (c : TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)

/-- The fiber of `forgetNumbering` over `c.forgetNumbering` corresponds bijectively to
`(ConnectedIsoClass.mk c.connectedTriple).orbitFinset`. -/
def forgetNumberingFiberEquivOrbitFinset :
    {N : TauCeti.ConnectedFiberNumberedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n //
        N.forgetNumbering = TauCeti.ConnectedCoverClass.mk c.forgetNumbering} ≃
      (ConnectedIsoClass.mk c.connectedTriple).orbitFinset :=
  ⟨fun N ↦ ⟨TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv N.1, by
      rw [TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv_apply,
        ConnectedIsoClass.mem_orbitFinset, ← N.1.isoClass_forgetNumbering, N.2,
        ← TauCeti.ConnectedFiberNumberedCoverClass.forgetNumbering_mk,
        TauCeti.ConnectedFiberNumberedCoverClass.isoClass_forgetNumbering,
        TauCeti.ConnectedFiberNumberedCoverClass.triple_mk]⟩,
    fun t ↦ ⟨TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv.symm t.1,
      TauCeti.ConnectedCoverClass.isoClass_injective <| by
        rw [TauCeti.ConnectedFiberNumberedCoverClass.isoClass_forgetNumbering,
          TauCeti.ConnectedFiberNumberedCoverClass.triple_tripleEquiv_symm,
          ConnectedIsoClass.mem_orbitFinset.mp t.2,
          ← TauCeti.ConnectedFiberNumberedCoverClass.forgetNumbering_mk,
          TauCeti.ConnectedFiberNumberedCoverClass.isoClass_forgetNumbering,
          TauCeti.ConnectedFiberNumberedCoverClass.triple_mk]⟩,
    fun N ↦ Subtype.ext
      (TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv.symm_apply_apply N.1),
    fun t ↦ Subtype.ext
      (TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv.apply_symm_apply t.1)⟩

/-- Underlying connected triple of `forgetNumberingFiberEquivOrbitFinset c N` is `N.1.triple`. -/
@[simp] theorem coe_forgetNumberingFiberEquivOrbitFinset_apply
    (N : {N : TauCeti.ConnectedFiberNumberedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n //
      N.forgetNumbering = TauCeti.ConnectedCoverClass.mk c.forgetNumbering}) :
    (forgetNumberingFiberEquivOrbitFinset c N : ConnectedTriple n) = N.1.triple :=
  TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv_apply N.1

/-- Underlying numbered cover class of `(forgetNumberingFiberEquivOrbitFinset c).symm t` is
`tripleEquiv.symm t.1`. -/
@[simp] theorem coe_forgetNumberingFiberEquivOrbitFinset_symm_apply
    (t : (ConnectedIsoClass.mk c.connectedTriple).orbitFinset) :
    ((forgetNumberingFiberEquivOrbitFinset c).symm t :
      TauCeti.ConnectedFiberNumberedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) =
      TauCeti.ConnectedFiberNumberedCoverClass.tripleEquiv.symm t.1 := (rfl)

/-- **Orbit-stabilizer / Burnside deck-group weight identity.** -/
theorem natCard_forgetNumbering_fiber_mul_card_deck :
    Nat.card {N : TauCeti.ConnectedFiberNumberedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n //
        N.forgetNumbering = TauCeti.ConnectedCoverClass.mk c.forgetNumbering} *
      Nat.card (deck ⇑c.cover.proj) = n.factorial := by
  rw [Nat.card_congr (forgetNumberingFiberEquivOrbitFinset c), Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_congr c.deckMulEquiv.toEquiv]
  exact ConnectedIsoClass.card_orbitFinset_mul_card_automorphismGroup c.connectedTriple

/-- Set-preimage `ncard` form of the orbit-stabilizer deck-group weight identity. -/
theorem ncard_preimage_forgetNumbering_mul_card_deck :
    (TauCeti.ConnectedFiberNumberedCoverClass.forgetNumbering ⁻¹'
        {TauCeti.ConnectedCoverClass.mk c.forgetNumbering}).ncard *
      Nat.card (deck ⇑c.cover.proj) = n.factorial := by
  rw [← Nat.card_coe_set_eq]; exact natCard_forgetNumbering_fiber_mul_card_deck c

/-- The fiber of `ConnectedPointedCoverClass.forgetPoint` over `c.forgetNumbering` corresponds
bijectively to `{μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk c.connectedTriple}`. -/
def forgetPointFiberEquiv :
    {P : TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n //
        P.forgetPoint = TauCeti.ConnectedCoverClass.mk c.forgetNumbering} ≃
      {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk c.connectedTriple} :=
  ⟨fun P ↦ ⟨TauCeti.ConnectedPointedCoverClass.markedClassEquiv P.1, by
      rw [TauCeti.ConnectedPointedCoverClass.markedClassEquiv_apply, ← P.1.isoClass_forgetPoint,
        P.2, ← TauCeti.ConnectedFiberNumberedCoverClass.forgetNumbering_mk,
        TauCeti.ConnectedFiberNumberedCoverClass.isoClass_forgetNumbering,
        TauCeti.ConnectedFiberNumberedCoverClass.triple_mk]⟩,
    fun μ ↦ ⟨TauCeti.ConnectedPointedCoverClass.markedClassEquiv.symm μ.1,
      TauCeti.ConnectedCoverClass.isoClass_injective <| by
        rw [TauCeti.ConnectedPointedCoverClass.isoClass_forgetPoint,
          TauCeti.ConnectedPointedCoverClass.markedClass_markedClassEquiv_symm, μ.2,
          ← TauCeti.ConnectedFiberNumberedCoverClass.forgetNumbering_mk,
          TauCeti.ConnectedFiberNumberedCoverClass.isoClass_forgetNumbering,
          TauCeti.ConnectedFiberNumberedCoverClass.triple_mk]⟩,
    fun P ↦ Subtype.ext
      (TauCeti.ConnectedPointedCoverClass.markedClassEquiv.symm_apply_apply P.1),
    fun μ ↦ Subtype.ext
      (TauCeti.ConnectedPointedCoverClass.markedClassEquiv.apply_symm_apply μ.1)⟩

/-- Underlying marked monodromy class of `forgetPointFiberEquiv c P` is `P.1.markedClass`. -/
@[simp] theorem coe_forgetPointFiberEquiv_apply
    (P : {P : TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n //
      P.forgetPoint = TauCeti.ConnectedCoverClass.mk c.forgetNumbering}) :
    (forgetPointFiberEquiv c P : MarkedIsoClass n) = P.1.markedClass :=
  TauCeti.ConnectedPointedCoverClass.markedClassEquiv_apply P.1

/-- Underlying pointed cover class of `(forgetPointFiberEquiv c).symm μ` is
`markedClassEquiv.symm μ.1`. -/
@[simp] theorem coe_forgetPointFiberEquiv_symm_apply
    (μ : {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk c.connectedTriple}) :
    ((forgetPointFiberEquiv c).symm μ :
      TauCeti.ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) =
      TauCeti.ConnectedPointedCoverClass.markedClassEquiv.symm μ.1 := (rfl)

/-- **Pointed forgetful fiber-size identity.** `|Fiber(forgetPoint)| * |Deck(c)| = n`. -/
theorem natCard_forgetPoint_fiber_mul_card_deck :
    Nat.card {P : TauCeti.ConnectedPointedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n //
        P.forgetPoint = TauCeti.ConnectedCoverClass.mk c.forgetNumbering} *
      Nat.card (deck ⇑c.cover.proj) = n := by
  rw [Nat.card_congr (forgetPointFiberEquiv c), Nat.card_eq_fintype_card,
    Nat.card_congr c.deckMulEquiv.toEquiv]
  exact MarkedIsoClass.card_forgetFiber_mul_card_automorphismGroup c.connectedTriple

/-- A connected cover `c` is regular iff its bare class lifts to a unique pointed class. -/
theorem natCard_forgetPoint_fiber_eq_one_iff_isRegular :
    Nat.card {P : TauCeti.ConnectedPointedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n //
        P.forgetPoint = TauCeti.ConnectedCoverClass.mk c.forgetNumbering} = 1 ↔
      Deck.IsRegular ⇑c.cover.proj := by
  rw [Nat.card_congr (forgetPointFiberEquiv c), Nat.card_eq_fintype_card,
    MarkedIsoClass.card_forgetFiber_eq_one_iff_isRegular, c.isRegular_proj_iff]

/-- A connected degree-`n` cover `c` has trivial deck group iff it lifts to `n` pointed classes. -/
theorem natCard_forgetPoint_fiber_eq_iff_subsingleton_deck :
    Nat.card {P : TauCeti.ConnectedPointedCoverClass
          (X := TopCat.of ThricePuncturedSphere) basePt n //
        P.forgetPoint = TauCeti.ConnectedCoverClass.mk c.forgetNumbering} = n ↔
      Subsingleton (deck ⇑c.cover.proj) := by
  rw [Nat.card_congr (forgetPointFiberEquiv c), Nat.card_eq_fintype_card,
    MarkedIsoClass.card_forgetFiber_eq_iff_automorphismGroup_eq_bot,
    c.deckMulEquiv.toEquiv.subsingleton_congr]
  exact ⟨fun h ↦ ⟨fun a b ↦ Subtype.ext
      ((Subgroup.mem_bot.mp (h ▸ a.2)).trans (Subgroup.mem_bot.mp (h ▸ b.2)).symm)⟩,
    fun h ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ congrArg Subtype.val (h.elim ⟨g, hg⟩ 1)⟩

end FiberEnumeration

end ConnectedFiberNumberedCover

end PaperLib
