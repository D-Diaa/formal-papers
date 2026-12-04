module

public import PaperLib.GroupTheory.Monoid.Rewriting.SignedMonoid

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Defs
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Dehn Presentations, Greendlinger–Dehn Shortening, and Dehn's Algorithm for the Word Problem

Combinatorial small-cancellation / hyperbolic string rewriting on signed words over arbitrary
alphabets: sound shortening rule sets, Dehn string rewriting systems, half-relator shortening rules,
Dehn relator sets, termination and group-evaluation soundness, Dehn's linear-length reduction
characterization of the word problem (`List.TFAE`), normal-closure agreement, positive free-group
and cyclic-$2$ witnesses, unsymmetrized negative witness, and the sharp non-hyperbolic
$\mathbb{Z}^2$ obstruction proving that the commutator presentation of $\mathbb{Z}^2$ admits no
finite Dehn relator set.

## Main declarations

* `PaperLib.FreeMonoid.IsSoundShorteningRuleSet`: binary relations `D` on `FreeMonoid (α × Bool)`
  strictly decreasing word length and preserving evaluation in `PresentedGroup S`.
* `PaperLib.FreeMonoid.dehnRel`: Dehn string rewriting system adjoining `D` to
  `freeGroupCancelRel α`.
* `PaperLib.FreeMonoid.dehnHalfRules`: half-relator shortening rule set
  `u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length` attached to `R_D`.
* `PaperLib.FreeMonoid.IsDehnRelatorSet`: Dehn relator sets satisfying relator soundness in
  `PresentedGroup S` and the Greendlinger–Dehn shortening property on nonempty freely reduced
  identity words.
* `PaperLib.FreeMonoid.IsSoundShorteningRuleSet.isLengthReducing_dehnRel`,
  `PaperLib.FreeMonoid.IsSoundShorteningRuleSet.isTerminatingSystem_dehnRel`,
  `PaperLib.FreeMonoid.IsSoundShorteningRuleSet.presentedGroup_mk_eq_of_rewritesTo_dehnRel`:
  termination and group-evaluation soundness for arbitrary sound shortening rule sets.
* `PaperLib.FreeMonoid.IsDehnRelatorSet.normalClosure_toFreeGroup_eq`,
  `PaperLib.FreeMonoid.IsDehnRelatorSet.word_problem_one_tfae`,
  `PaperLib.FreeMonoid.IsDehnRelatorSet.presentedGroup_mk_toFreeGroup_eq_iff`: **Dehn's
  Algorithm** for the word problem in `PresentedGroup S`.
* `PaperLib.FreeMonoid.isDehnRelatorSet_empty`, `PaperLib.FreeMonoid.unitSqRelators`,
  `PaperLib.FreeMonoid.symmSqDehnWords`, `PaperLib.FreeMonoid.isDehnRelatorSet_symmSqDehnWords`,
  `PaperLib.FreeMonoid.posSqDehnWords`, `PaperLib.FreeMonoid.not_isDehnRelatorSet_posSqDehnWords`:
  positive free-group and cyclic-$2$ witnesses and unsymmetrized separation witness.
* `PaperLib.FreeMonoid.commutatorRelatorSetBool`,
  `PaperLib.FreeMonoid.not_isDehnRelatorSet_commutatorRelatorSetBool_of_finite`: **Abelian
  $\mathbb{Z}^2$ obstruction** ruling out finite Dehn relator sets for $\langle x, y \mid x y
  x^{-1} y^{-1} \rangle_{\mathrm{grp}}$.

## References

* W. W. Boone, *The Word Problem*, Annals of Mathematics, 1959, doi:10.2307/1970103.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer-Verlag, Berlin, 1999,
  doi:10.1007/978-3-662-12494-9, ISBN 978-3-540-64324-1.
* J. L. Britton, *The Word Problem*, Annals of Mathematics, 1963, doi:10.2307/1970200.
* M. Greendlinger, *Dehn's algorithm for the word problem*, Communications on Pure and Applied
  Mathematics, 1960, doi:10.1002/cpa.3160130108.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 89, Springer-Verlag, Berlin, 1977, ISBN 3-540-07642-5.
-/

public section

namespace PaperLib.FreeMonoid

open _root_.FreeMonoid

section Definitions
variable {α : Type*}

/-- A binary relation `D` on signed words `FreeMonoid (α × Bool)` is a sound shortening rule set
for a group relator set `S : Set (FreeGroup α)` if every rule `(u, v)` in `D` strictly decreases
word length and preserves evaluation in `PresentedGroup S` along `toFreeGroup`. -/
@[expose] def IsSoundShorteningRuleSet (S : Set (FreeGroup α))
    (D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop) : Prop :=
  ∀ ⦃u v : FreeMonoid (α × Bool)⦄, D u v →
    v.toList.length < u.toList.length ∧
      PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v)

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsSoundShorteningRuleSet`. -/
theorem isSoundShorteningRuleSet_def (S : Set (FreeGroup α))
    (D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop) :
    IsSoundShorteningRuleSet S D = ∀ ⦃u v : FreeMonoid (α × Bool)⦄, D u v →
      v.toList.length < u.toList.length ∧
        PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsSoundShorteningRuleSet`. -/
@[grind =] theorem isSoundShorteningRuleSet_iff {S : Set (FreeGroup α)}
    {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop} :
    IsSoundShorteningRuleSet S D ↔ ∀ ⦃u v : FreeMonoid (α × Bool)⦄, D u v →
      v.toList.length < u.toList.length ∧
        PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) := Iff.rfl

/-- The Dehn string rewriting relation `R_Dehn(α, D)` on `FreeMonoid (α × Bool)` adjoining a
binary rule relation `D` to free-group cancellation `freeGroupCancelRel α`. -/
@[expose] def dehnRel (α : Type*) (D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop)
    (l r : FreeMonoid (α × Bool)) : Prop :=
  freeGroupCancelRel α l r ∨ D l r

/-- Definitional unfolding of `PaperLib.FreeMonoid.dehnRel`. -/
theorem dehnRel_def (α : Type*) (D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop)
    (l r : FreeMonoid (α × Bool)) :
    dehnRel α D l r = (freeGroupCancelRel α l r ∨ D l r) := rfl

/-- Characterization of the Dehn rewriting relation `PaperLib.FreeMonoid.dehnRel`. -/
@[simp, grind =] theorem dehnRel_iff
    {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    {l r : FreeMonoid (α × Bool)} :
    dehnRel α D l r ↔ freeGroupCancelRel α l r ∨ D l r := Iff.rfl

/-- Every one-step free-group cancellation is a one-step rewrite in `dehnRel α D`. -/
theorem RewriteStep.of_freeGroupCancel_dehnRel
    {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    {u v : FreeMonoid (α × Bool)} (h : RewriteStep (freeGroupCancelRel α) u v) :
    RewriteStep (dehnRel α D) u v :=
  h.mono fun _ _ hlr ↦ Or.inl hlr

/-- Every shortening rule `D l r` embeds as a one-step rewrite in `dehnRel α D`. -/
theorem RewriteStep.of_rule_dehnRel
    {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}
    {l r : FreeMonoid (α × Bool)} (h : D l r) :
    RewriteStep (dehnRel α D) l r :=
  .of_rule (Or.inr h)

/-- Half-relator shortening rule set `D(R_D)` attached to a signed relator word set
`R_D : Set (FreeMonoid (α × Bool))`, consisting of pairs `(u, v)` with `u * wordInv v ∈ R_D` and
`v.toList.length < u.toList.length`. -/
@[expose] def dehnHalfRules (R_D : Set (FreeMonoid (α × Bool)))
    (u v : FreeMonoid (α × Bool)) : Prop :=
  u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length

/-- Definitional unfolding of `PaperLib.FreeMonoid.dehnHalfRules`. -/
theorem dehnHalfRules_def (R_D : Set (FreeMonoid (α × Bool))) (u v : FreeMonoid (α × Bool)) :
    dehnHalfRules R_D u v = (u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length) := rfl

/-- Characterization of the half-relator shortening relation `PaperLib.FreeMonoid.dehnHalfRules`. -/
@[simp, grind =] theorem dehnHalfRules_iff {R_D : Set (FreeMonoid (α × Bool))}
    {u v : FreeMonoid (α × Bool)} :
    dehnHalfRules R_D u v ↔ u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length := Iff.rfl

/-- A set `R_D` of signed words is a Dehn relator set for `S : Set (FreeGroup α)` if every
`r ∈ R_D` projects to `1` in `PresentedGroup S` and every nonempty freely reduced signed word
projecting to `1` in `PresentedGroup S` contains a factor `u` admitting a shorter replacement `v`
with `u * wordInv v ∈ R_D` (the Greendlinger–Dehn shortening property). -/
@[expose] def IsDehnRelatorSet (S : Set (FreeGroup α))
    (R_D : Set (FreeMonoid (α × Bool))) : Prop :=
  (∀ r ∈ R_D, PresentedGroup.mk S (toFreeGroup r) = 1) ∧
    ∀ w : FreeMonoid (α × Bool), IsRewriteIrreducible (freeGroupCancelRel α) w → w ≠ 1 →
      PresentedGroup.mk S (toFreeGroup w) = 1 →
      ∃ p u q v : FreeMonoid (α × Bool),
        w = p * u * q ∧ u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsDehnRelatorSet`. -/
theorem isDehnRelatorSet_def (S : Set (FreeGroup α)) (R_D : Set (FreeMonoid (α × Bool))) :
    IsDehnRelatorSet S R_D = ((∀ r ∈ R_D, PresentedGroup.mk S (toFreeGroup r) = 1) ∧
      ∀ w : FreeMonoid (α × Bool),
        IsRewriteIrreducible (freeGroupCancelRel α) w → w ≠ 1 →
        PresentedGroup.mk S (toFreeGroup w) = 1 →
        ∃ p u q v : FreeMonoid (α × Bool),
          w = p * u * q ∧ u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length) := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsDehnRelatorSet`. -/
@[grind =] theorem isDehnRelatorSet_iff {S : Set (FreeGroup α)}
    {R_D : Set (FreeMonoid (α × Bool))} :
    IsDehnRelatorSet S R_D ↔ (∀ r ∈ R_D, PresentedGroup.mk S (toFreeGroup r) = 1) ∧
      ∀ w : FreeMonoid (α × Bool),
        IsRewriteIrreducible (freeGroupCancelRel α) w → w ≠ 1 →
        PresentedGroup.mk S (toFreeGroup w) = 1 →
        ∃ p u q v : FreeMonoid (α × Bool),
          w = p * u * q ∧ u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length := Iff.rfl

/-- Relator soundness for `IsDehnRelatorSet`: every `r ∈ R_D` evaluates to `1` in
`PresentedGroup S`. -/
theorem IsDehnRelatorSet.mk_toFreeGroup_eq_one {S : Set (FreeGroup α)}
    {R_D : Set (FreeMonoid (α × Bool))} (hD : IsDehnRelatorSet S R_D)
    {r : FreeMonoid (α × Bool)} (hr : r ∈ R_D) :
    PresentedGroup.mk S (toFreeGroup r) = 1 :=
  hD.1 r hr

/-- Greendlinger–Dehn shortening property for `IsDehnRelatorSet`: every nonempty freely reduced
identity word in `PresentedGroup S` contains more than half of a relator in `R_D`. -/
theorem IsDehnRelatorSet.exists_shortening {S : Set (FreeGroup α)}
    {R_D : Set (FreeMonoid (α × Bool))} (hD : IsDehnRelatorSet S R_D)
    {w : FreeMonoid (α × Bool)} (hred : IsRewriteIrreducible (freeGroupCancelRel α) w)
    (hne : w ≠ 1) (hw : PresentedGroup.mk S (toFreeGroup w) = 1) :
    ∃ p u q v : FreeMonoid (α × Bool),
      w = p * u * q ∧ u * wordInv v ∈ R_D ∧ v.toList.length < u.toList.length :=
  hD.2 w hred hne hw

end Definitions

section SoundShortening
variable {α : Type*} {S : Set (FreeGroup α)}
  {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop}

/-- For any sound shortening rule set `D`, the Dehn rewriting system `dehnRel α D` is
length-reducing. -/
theorem IsSoundShorteningRuleSet.isLengthReducing_dehnRel (hD : IsSoundShorteningRuleSet S D) :
    IsLengthReducing (dehnRel α D) := by
  rw [isLengthReducing_iff]
  rintro l r (hinv | hrule)
  · exact isLengthReducing_iff.mp (isLengthReducing_freeGroupCancelRel α) hinv
  · exact (hD hrule).1

/-- For any sound shortening rule set `D`, the Dehn rewriting system `dehnRel α D` is
terminating on `FreeMonoid (α × Bool)`. -/
theorem IsSoundShorteningRuleSet.isTerminatingSystem_dehnRel (hD : IsSoundShorteningRuleSet S D) :
    IsTerminatingSystem (dehnRel α D) :=
  hD.isLengthReducing_dehnRel.isTerminatingSystem

/-- For any sound shortening rule set `D`, the empty word `1` is irreducible under
`dehnRel α D`. -/
theorem IsSoundShorteningRuleSet.isRewriteIrreducible_dehnRel_one
    (hD : IsSoundShorteningRuleSet S D) :
    IsRewriteIrreducible (dehnRel α D) 1 :=
  hD.isLengthReducing_dehnRel.isRewriteIrreducible_one

/-- Every single-step reduction in `dehnRel α D` strictly decreases signed-word length when `D` is
a sound shortening rule set. -/
theorem IsSoundShorteningRuleSet.length_lt_of_rewriteStep_dehnRel
    (hD : IsSoundShorteningRuleSet S D) {u v : FreeMonoid (α × Bool)}
    (h : RewriteStep (dehnRel α D) u v) :
    v.toList.length < u.toList.length :=
  hD.isLengthReducing_dehnRel.length_lt_of_rewriteStep h

/-- Multi-step derivations in `dehnRel α D` do not increase signed-word length when `D` is a sound
shortening rule set. -/
theorem IsSoundShorteningRuleSet.length_le_of_rewritesTo_dehnRel
    (hD : IsSoundShorteningRuleSet S D) {u v : FreeMonoid (α × Bool)}
    (h : RewritesTo (dehnRel α D) u v) :
    v.toList.length ≤ u.toList.length :=
  hD.isLengthReducing_dehnRel.length_le_of_rewritesTo h

private lemma presentedGroup_mk_rule_dehnRel (hD : IsSoundShorteningRuleSet S D)
    {l r : FreeMonoid (α × Bool)} (hlr : dehnRel α D l r) :
    PresentedGroup.mk S (toFreeGroup l) = PresentedGroup.mk S (toFreeGroup r) := by
  rcases hlr with hinv | hrule
  · exact congrArg (PresentedGroup.mk S)
      (toFreeGroup_eq_of_rewriteStep_freeGroupCancelRel (.of_rule hinv))
  · exact (hD hrule).2

/-- Single-step rewriting in `dehnRel α D` preserves evaluation in `PresentedGroup S` when `D` is
a sound shortening rule set for `S`. -/
theorem IsSoundShorteningRuleSet.presentedGroup_mk_eq_of_rewriteStep_dehnRel
    (hD : IsSoundShorteningRuleSet S D) {u v : FreeMonoid (α × Bool)}
    (h : RewriteStep (dehnRel α D) u v) :
    PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) :=
  (forall_rewriteStep_apply_eq_iff (dehnRel α D) ((PresentedGroup.mk S).comp toFreeGroup)).mpr
    (fun _ _ hlr ↦ presentedGroup_mk_rule_dehnRel hD hlr) u v h

/-- Multi-step derivation in `dehnRel α D` preserves evaluation in `PresentedGroup S` when `D` is
a sound shortening rule set for `S`. -/
theorem IsSoundShorteningRuleSet.presentedGroup_mk_eq_of_rewritesTo_dehnRel
    (hD : IsSoundShorteningRuleSet S D) {u v : FreeMonoid (α × Bool)}
    (h : RewritesTo (dehnRel α D) u v) :
    PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) :=
  (forall_rewritesTo_apply_eq_iff (dehnRel α D) ((PresentedGroup.mk S).comp toFreeGroup)).mpr
    (fun _ _ hlr ↦ presentedGroup_mk_rule_dehnRel hD hlr) u v h

/-- Symmetric Thue conversion in `dehnRel α D` preserves evaluation in `PresentedGroup S` when `D`
is a sound shortening rule set for `S`. -/
theorem IsSoundShorteningRuleSet.presentedGroup_mk_eq_of_thueEquiv_dehnRel
    (hD : IsSoundShorteningRuleSet S D) {u v : FreeMonoid (α × Bool)}
    (h : ThueEquiv (dehnRel α D) u v) :
    PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) :=
  (forall_thueEquiv_apply_eq_iff (dehnRel α D) ((PresentedGroup.mk S).comp toFreeGroup)).mpr
    (fun _ _ hlr ↦ presentedGroup_mk_rule_dehnRel hD hlr) u v h

end SoundShortening

section DehnAlgorithm
variable {α : Type*} {S : Set (FreeGroup α)} {R_D : Set (FreeMonoid (α × Bool))}

/-- Every word irreducible under `dehnRel α D` is irreducible under free-group cancellation
`freeGroupCancelRel α`, unconditionally in `D`. -/
theorem IsRewriteIrreducible.freeGroupCancelRel_of_dehnRel
    {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop} {w : FreeMonoid (α × Bool)}
    (h : IsRewriteIrreducible (dehnRel α D) w) :
    IsRewriteIrreducible (freeGroupCancelRel α) w :=
  h.anti fun _ _ hlr ↦ Or.inl hlr

/-- Every word irreducible under `dehnRel α D` has freely reduced underlying signed-letter list
`FreeGroup.IsReduced w.toList`, unconditionally in `D`. -/
theorem isReduced_of_isRewriteIrreducible_dehnRel
    {D : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop} {w : FreeMonoid (α × Bool)}
    (h : IsRewriteIrreducible (dehnRel α D) w) :
    FreeGroup.IsReduced w.toList :=
  isRewriteIrreducible_freeGroupCancelRel_iff.mp h.freeGroupCancelRel_of_dehnRel

/-- For any Dehn relator set `R_D` for `S`, the attached half-relator shortening rule set
`dehnHalfRules R_D` is a sound shortening rule set for `S`. -/
theorem IsDehnRelatorSet.isSoundShorteningRuleSet (hD : IsDehnRelatorSet S R_D) :
    IsSoundShorteningRuleSet S (dehnHalfRules R_D) := by
  rintro u v ⟨hmem, hlt⟩
  refine ⟨hlt, eq_of_mul_inv_eq_one ?_⟩
  have h1 := hD.mk_toFreeGroup_eq_one hmem
  rwa [map_mul, toFreeGroup_wordInv, map_mul, map_inv] at h1

/-- Under `IsDehnRelatorSet S R_D`, every `dehnRel α (dehnHalfRules R_D)`-irreducible normal form
of an identity word in `PresentedGroup S` equals `1`. -/
theorem IsDehnRelatorSet.eq_one_of_rewritesTo_of_isRewriteIrreducible
    (hD : IsDehnRelatorSet S R_D) {w w' : FreeMonoid (α × Bool)}
    (hw : PresentedGroup.mk S (toFreeGroup w) = 1)
    (hww' : RewritesTo (dehnRel α (dehnHalfRules R_D)) w w')
    (hirr : IsRewriteIrreducible (dehnRel α (dehnHalfRules R_D)) w') :
    w' = 1 := by
  by_contra hne
  have hw' : PresentedGroup.mk S (toFreeGroup w') = 1 :=
    (hD.isSoundShorteningRuleSet.presentedGroup_mk_eq_of_rewritesTo_dehnRel hww').symm.trans hw
  rcases hD.exists_shortening hirr.freeGroupCancelRel_of_dehnRel hne hw' with
    ⟨p, u, q, v, rfl, hmem, hlt⟩
  exact isRewriteIrreducible_iff.mp hirr (p * v * q)
    ((RewriteStep.of_rule_dehnRel ⟨hmem, hlt⟩).mul_context p q)

/-- **Dehn's Algorithm (identity word criterion)**: under `IsDehnRelatorSet S R_D`, a signed word
`w` represents `1` in `PresentedGroup S` if and only if `w` rewrites to `1` under
`dehnRel α (dehnHalfRules R_D)`. -/
theorem IsDehnRelatorSet.presentedGroup_mk_toFreeGroup_eq_one_iff_rewritesTo_one
    (hD : IsDehnRelatorSet S R_D) {w : FreeMonoid (α × Bool)} :
    PresentedGroup.mk S (toFreeGroup w) = 1 ↔
      RewritesTo (dehnRel α (dehnHalfRules R_D)) w 1 := by
  constructor
  · intro hw
    rcases Relation.exists_hasNormalForm_of_isTerminating
        hD.isSoundShorteningRuleSet.isTerminatingSystem_dehnRel w with ⟨w', hww', hirr⟩
    have h1 : w' = 1 :=
      hD.eq_one_of_rewritesTo_of_isRewriteIrreducible hw hww' hirr
    exact h1 ▸ hww'
  · intro hrew
    have heq := hD.isSoundShorteningRuleSet.presentedGroup_mk_eq_of_rewritesTo_dehnRel hrew
    simpa only [map_one] using heq

/-- **Dehn's Algorithm for the word problem (`List.TFAE`)**: for a Dehn relator set `R_D` for `S`
and any signed word `w : FreeMonoid (α × Bool)`, identity evaluation in `PresentedGroup S`,
rewriting to `1`, vanishing of all Dehn normal forms, and existence of a Dehn normal form equal to
`1` are equivalent. -/
theorem IsDehnRelatorSet.word_problem_one_tfae (hD : IsDehnRelatorSet S R_D)
    (w : FreeMonoid (α × Bool)) :
    List.TFAE [
      PresentedGroup.mk S (toFreeGroup w) = 1,
      RewritesTo (dehnRel α (dehnHalfRules R_D)) w 1,
      ∀ w', RewritesTo (dehnRel α (dehnHalfRules R_D)) w w' →
        IsRewriteIrreducible (dehnRel α (dehnHalfRules R_D)) w' → w' = 1,
      ∃ w', RewritesTo (dehnRel α (dehnHalfRules R_D)) w w' ∧
        IsRewriteIrreducible (dehnRel α (dehnHalfRules R_D)) w' ∧ w' = 1] := by
  tfae_have 1 → 3 := fun hw w' hww' hirr ↦
    hD.eq_one_of_rewritesTo_of_isRewriteIrreducible hw hww' hirr
  tfae_have 3 → 4 := by
    intro hall
    rcases Relation.exists_hasNormalForm_of_isTerminating
        hD.isSoundShorteningRuleSet.isTerminatingSystem_dehnRel w with ⟨w', hww', hirr⟩
    exact ⟨w', hww', hirr, hall w' hww' hirr⟩
  tfae_have 4 → 2 := by
    rintro ⟨w', hww', -, rfl⟩
    exact hww'
  tfae_have 2 → 1 := hD.presentedGroup_mk_toFreeGroup_eq_one_iff_rewritesTo_one.mpr
  tfae_finish

/-- **Two-word equality criterion in Dehn's Algorithm**: under `IsDehnRelatorSet S R_D`, two signed
words `u, v` represent the same group element in `PresentedGroup S` if and only if `u * wordInv v`
rewrites to `1` under `dehnRel α (dehnHalfRules R_D)`. -/
theorem IsDehnRelatorSet.presentedGroup_mk_toFreeGroup_eq_iff (hD : IsDehnRelatorSet S R_D)
    {u v : FreeMonoid (α × Bool)} :
    PresentedGroup.mk S (toFreeGroup u) = PresentedGroup.mk S (toFreeGroup v) ↔
      RewritesTo (dehnRel α (dehnHalfRules R_D)) (u * wordInv v) 1 := by
  rw [← mul_inv_eq_one, ← map_inv, ← toFreeGroup_wordInv, ← map_mul, ← map_mul,
    hD.presentedGroup_mk_toFreeGroup_eq_one_iff_rewritesTo_one]

/-- Every Dehn relator set `R_D` for `S` generates the exact same normal closure in `FreeGroup α`
as `S` (`Subgroup.normalClosure (toFreeGroup '' R_D) = Subgroup.normalClosure S`). -/
theorem IsDehnRelatorSet.normalClosure_toFreeGroup_eq (hD : IsDehnRelatorSet S R_D) :
    Subgroup.normalClosure (toFreeGroup '' R_D) = Subgroup.normalClosure S := by
  refine le_antisymm ?_ ?_
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨r, hr, rfl⟩
    exact PresentedGroup.mk_eq_one_iff.mp (hD.mk_toFreeGroup_eq_one hr)
  · have hpres : ∀ u v : FreeMonoid (α × Bool),
        RewritesTo (dehnRel α (dehnHalfRules R_D)) u v →
          PresentedGroup.mk (toFreeGroup '' R_D) (toFreeGroup u) =
            PresentedGroup.mk (toFreeGroup '' R_D) (toFreeGroup v) := by
      refine (forall_rewritesTo_apply_eq_iff (dehnRel α (dehnHalfRules R_D))
        ((PresentedGroup.mk (toFreeGroup '' R_D)).comp toFreeGroup)).mpr ?_
      rintro l r (hinv | ⟨hmem, _⟩)
      · exact congrArg (PresentedGroup.mk (toFreeGroup '' R_D))
          (toFreeGroup_eq_of_rewriteStep_freeGroupCancelRel (.of_rule hinv))
      · refine eq_of_mul_inv_eq_one ?_
        have h1 : PresentedGroup.mk (toFreeGroup '' R_D) (toFreeGroup (l * wordInv r)) = 1 :=
          PresentedGroup.one_of_mem ⟨l * wordInv r, hmem, rfl⟩
        rwa [map_mul, toFreeGroup_wordInv, map_mul, map_inv] at h1
    intro g hg
    rcases toFreeGroup_surjective g with ⟨w, rfl⟩
    have hw : PresentedGroup.mk S (toFreeGroup w) = 1 := PresentedGroup.mk_eq_one_iff.mpr hg
    have hrew := hD.presentedGroup_mk_toFreeGroup_eq_one_iff_rewritesTo_one.mp hw
    have heq := hpres w 1 hrew
    rw [map_one] at heq
    exact PresentedGroup.mk_eq_one_iff.mp heq

end DehnAlgorithm

section Witnesses

/-- Positive free-group witness: for any alphabet `α`, the empty signed relator set `∅` is a Dehn
relator set for `∅ : Set (FreeGroup α)` presenting `FreeGroup α`. -/
theorem isDehnRelatorSet_empty (α : Type*) :
    IsDehnRelatorSet (∅ : Set (FreeGroup α)) ∅ := by
  refine ⟨by rintro _ ⟨⟩, fun w hred hne hmk ↦ False.elim (hne ?_)⟩
  have hfg : toFreeGroup w = 1 := by
    rwa [PresentedGroup.mk_eq_one_iff, Subgroup.normalClosure_empty, Subgroup.mem_bot] at hmk
  have hmk_eq : FreeGroup.mk w.toList = FreeGroup.mk [] := by
    rw [← toFreeGroup_ofList, ofList_toList, hfg]
    rfl
  exact FreeMonoid.ext
    ((isRewriteIrreducible_freeGroupCancelRel_iff.mp hred).eq_of_mk_eq
      FreeGroup.IsReduced.nil hmk_eq)

/-- Single-relator set `{of () ^ 2}` on `Unit` presenting the cyclic group of order `2`. -/
@[expose] def unitSqRelators : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}

/-- Definitional unfolding of `PaperLib.FreeMonoid.unitSqRelators`. -/
theorem unitSqRelators_def : unitSqRelators = {FreeGroup.of () ^ 2} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.unitSqRelators`. -/
@[simp, grind =] theorem mem_unitSqRelators_iff {r : FreeGroup Unit} :
    r ∈ unitSqRelators ↔ r = FreeGroup.of () ^ 2 := Iff.rfl

/-- Symmetrized two-word Dehn relator set `{of ((), true) ^ 2, of ((), false) ^ 2}` for
`unitSqRelators`. -/
@[expose] def symmSqDehnWords : Set (FreeMonoid (Unit × Bool)) :=
  {of ((), true) ^ 2, of ((), false) ^ 2}

/-- Definitional unfolding of `PaperLib.FreeMonoid.symmSqDehnWords`. -/
theorem symmSqDehnWords_def :
    symmSqDehnWords = {of ((), true) ^ 2, of ((), false) ^ 2} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.symmSqDehnWords`. -/
@[simp, grind =] theorem mem_symmSqDehnWords_iff {w : FreeMonoid (Unit × Bool)} :
    w ∈ symmSqDehnWords ↔ w = of ((), true) ^ 2 ∨ w = of ((), false) ^ 2 := Iff.rfl

/-- Unsymmetrized singleton relator word set `{of ((), true) ^ 2}` on `Unit × Bool`. -/
@[expose] def posSqDehnWords : Set (FreeMonoid (Unit × Bool)) := {of ((), true) ^ 2}

/-- Definitional unfolding of `PaperLib.FreeMonoid.posSqDehnWords`. -/
theorem posSqDehnWords_def : posSqDehnWords = {of ((), true) ^ 2} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.posSqDehnWords`. -/
@[simp, grind =] theorem mem_posSqDehnWords_iff {w : FreeMonoid (Unit × Bool)} :
    w ∈ posSqDehnWords ↔ w = of ((), true) ^ 2 := Iff.rfl

private def unitParityHom : PresentedGroup unitSqRelators →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) (by
    rintro _ rfl
    rw [map_pow, FreeGroup.lift_apply_of]
    decide)

private lemma toList_of_pow {α : Type*} (a : α) (n : ℕ) :
    (of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, toList_mul, ih, toList_of, List.replicate_succ']

private lemma isReduced_unit_eq_replicate {L : List (Unit × Bool)} (h : FreeGroup.IsReduced L) :
    L = [] ∨ ∃ b : Bool, ∃ k : ℕ, L = List.replicate (k + 1) ((), b) := by
  induction L with
  | nil => exact Or.inl rfl
  | cons a tl ih =>
    rcases a with ⟨⟨⟩, b⟩
    rcases ih (h.infix ⟨[((), b)], [], by simp⟩) with rfl | ⟨b', k, htl⟩
    · exact Or.inr ⟨b, 0, rfl⟩
    · subst htl
      have hb : b = b' := (FreeGroup.isReduced_cons_cons.mp h).1 rfl
      subst hb
      exact Or.inr ⟨b, k + 1, rfl⟩

/-- Active shortening rule witness: `(of ((), true) ^ 2, 1)` belongs to
`dehnHalfRules symmSqDehnWords`. -/
theorem dehnHalfRules_symmSqDehnWords_sq_one :
    dehnHalfRules symmSqDehnWords (of ((), true) ^ 2) 1 := by
  rw [dehnHalfRules_iff, wordInv_one, mul_one, mem_symmSqDehnWords_iff, toList_of_pow]
  exact ⟨Or.inl rfl, by simp⟩

/-- Concrete `[Nontrivial]` witness: `PresentedGroup unitSqRelators` is nontrivial. -/
theorem nontrivial_presentedGroup_unitSqRelators :
    Nontrivial (PresentedGroup unitSqRelators) := by
  refine ⟨1, PresentedGroup.of (), fun h ↦ ?_⟩
  have hp := congrArg unitParityHom h
  rw [map_one, unitParityHom, PresentedGroup.toGroup.of] at hp
  exact absurd hp (by decide)

/-- **Positive cyclic-$2$ Dehn presentation witness**: `symmSqDehnWords` is a Dehn relator set for
`unitSqRelators`. -/
theorem isDehnRelatorSet_symmSqDehnWords :
    IsDehnRelatorSet unitSqRelators symmSqDehnWords := by
  have hpos : PresentedGroup.mk unitSqRelators (toFreeGroup (of ((), true) ^ 2)) = 1 := by
    rw [map_pow, toFreeGroup_of_true]
    exact PresentedGroup.one_of_mem rfl
  refine ⟨?_, ?_⟩
  · rintro r (rfl | rfl)
    · exact hpos
    · have hfalse : toFreeGroup (of ((), false) ^ 2) = (toFreeGroup (of ((), true) ^ 2))⁻¹ := by
        rw [map_pow, map_pow, toFreeGroup_of_false, toFreeGroup_of_true, inv_pow]
      rw [hfalse, map_inv, hpos, inv_one]
  · intro w hred hne hmk
    rcases isReduced_unit_eq_replicate (isRewriteIrreducible_freeGroupCancelRel_iff.mp hred) with
      hL | ⟨b, k, hL⟩
    · exact False.elim (hne (FreeMonoid.ext hL))
    · have hw : w = of ((), b) ^ (k + 1) :=
        FreeMonoid.ext (hL.trans (toList_of_pow ((), b) (k + 1)).symm)
      cases k with
      | zero =>
        exfalso
        rw [hw, pow_one] at hmk
        have hp := congrArg unitParityHom hmk
        rw [map_one] at hp
        have hof : unitParityHom (PresentedGroup.mk unitSqRelators (FreeGroup.of ())) =
            Multiplicative.ofAdd (1 : ZMod 2) := rfl
        cases b
        · rw [toFreeGroup_of_false, map_inv, map_inv, hof] at hp
          exact absurd hp (by decide)
        · rw [toFreeGroup_of_true, hof] at hp
          exact absurd hp (by decide)
      | succ m =>
        refine ⟨1, of ((), b) ^ 2, of ((), b) ^ m, 1, ?_, ?_, ?_⟩
        · rw [hw, one_mul, ← pow_add, Nat.add_comm 2 m]
        · rw [wordInv_one, mul_one, mem_symmSqDehnWords_iff]
          cases b <;> simp
        · rw [toList_of_pow]
          simp

/-- Soundness of the unsymmetrized singleton `posSqDehnWords` in `PresentedGroup unitSqRelators`. -/
theorem mk_toFreeGroup_eq_one_of_mem_posSqDehnWords {r : FreeMonoid (Unit × Bool)}
    (hr : r ∈ posSqDehnWords) :
    PresentedGroup.mk unitSqRelators (toFreeGroup r) = 1 := by
  rw [mem_posSqDehnWords_iff.mp hr, map_pow, toFreeGroup_of_true]
  exact PresentedGroup.one_of_mem rfl

/-- **Negative separation witness**: the unsymmetrized singleton `posSqDehnWords` is sound for
`unitSqRelators` but is *not* a Dehn relator set (failing shortening on `of ((), false) ^ 2`). -/
theorem not_isDehnRelatorSet_posSqDehnWords :
    ¬ IsDehnRelatorSet unitSqRelators posSqDehnWords := by
  intro hD
  have hw_red : IsRewriteIrreducible (freeGroupCancelRel Unit) (of ((), false) ^ 2) := by
    rw [isRewriteIrreducible_freeGroupCancelRel_iff, toList_of_pow]
    exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, FreeGroup.IsReduced.singleton⟩
  have hw_ne : (of ((), false) ^ 2 : FreeMonoid (Unit × Bool)) ≠ 1 := by
    intro h
    have hlen := congrArg (fun x : FreeMonoid (Unit × Bool) ↦ x.toList.length) h
    rw [toList_of_pow] at hlen
    simp at hlen
  have hw_one : PresentedGroup.mk unitSqRelators (toFreeGroup (of ((), false) ^ 2)) = 1 :=
    isDehnRelatorSet_symmSqDehnWords.mk_toFreeGroup_eq_one (Or.inr rfl)
  rcases hD.exists_shortening hw_red hw_ne hw_one with ⟨p, u, q, v, heq, hmem, hlt⟩
  rw [mem_posSqDehnWords_iff] at hmem
  have hlen_uv := congrArg (fun x : FreeMonoid (Unit × Bool) ↦ x.toList.length) hmem
  rw [toList_mul, List.length_append, length_toList_wordInv, toList_of_pow,
    List.length_replicate] at hlen_uv
  have hulen : u.toList.length = 2 := by omega
  have hvlen : v.toList.length = 0 := by omega
  have hv1 : v = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hvlen)
  rw [hv1, wordInv_one, mul_one] at hmem
  subst hmem
  have hmem_true : ((), true) ∈ (of ((), false) ^ 2 : FreeMonoid (Unit × Bool)).toList := by
    rw [heq, toList_mul, toList_mul, toList_of_pow]
    simp
  rw [toList_of_pow] at hmem_true
  simp at hmem_true

/-- Commutator relator set `{x * y * x⁻¹ * y⁻¹}` on `Bool` presenting the free abelian group
$\mathbb{Z}^2$ of rank $2$. -/
@[expose] def commutatorRelatorSetBool : Set (FreeGroup Bool) :=
  {FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹}

/-- Definitional unfolding of `PaperLib.FreeMonoid.commutatorRelatorSetBool`. -/
theorem commutatorRelatorSetBool_def :
    commutatorRelatorSetBool =
      {FreeGroup.of true * FreeGroup.of false *
        (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.commutatorRelatorSetBool`. -/
@[simp, grind =] theorem mem_commutatorRelatorSetBool_iff {r : FreeGroup Bool} :
    r ∈ commutatorRelatorSetBool ↔
      r = FreeGroup.of true * FreeGroup.of false *
        (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹ := Iff.rfl

private def boolAbelianizationHom :
    PresentedGroup commutatorRelatorSetBool →* Multiplicative (ℤ × ℤ) :=
  PresentedGroup.toGroup
    (f := fun b ↦ Multiplicative.ofAdd (if b then ((1, 0) : ℤ × ℤ) else (0, 1)))
    (by
      rintro _ rfl
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ite_true, Bool.false_eq_true,
        ite_false]
      decide)

/-- Concrete `[Nontrivial]` witness: `PresentedGroup commutatorRelatorSetBool` is nontrivial. -/
theorem nontrivial_presentedGroup_commutatorRelatorSetBool :
    Nontrivial (PresentedGroup commutatorRelatorSetBool) := by
  refine ⟨1, PresentedGroup.of true, fun h ↦ ?_⟩
  have hab := congrArg boolAbelianizationHom h
  rw [map_one, boolAbelianizationHom, PresentedGroup.toGroup.of] at hab
  exact absurd hab (by decide)

private def wordExpPair (w : FreeMonoid (Bool × Bool)) : ℤ × ℤ :=
  Multiplicative.toAdd
    (boolAbelianizationHom (PresentedGroup.mk commutatorRelatorSetBool (toFreeGroup w)))

private lemma wordExpPair_eq_counts (w : FreeMonoid (Bool × Bool)) :
    wordExpPair w =
      ((w.toList.count (true, true) : ℤ) - (w.toList.count (true, false) : ℤ),
       (w.toList.count (false, true) : ℤ) - (w.toList.count (false, false) : ℤ)) := by
  rw [← ofList_toList w]
  induction w.toList with
  | nil => rfl
  | cons a tl ih =>
    have hmul : wordExpPair (of a * ofList tl) = wordExpPair (of a) + wordExpPair (ofList tl) := by
      simp only [wordExpPair, map_mul, toAdd_mul]
    change wordExpPair (of a * ofList tl) = _
    rw [hmul, ih]
    rcases a with ⟨b, s⟩
    cases b <;> cases s
    · have h0 : wordExpPair (of (false, false)) = (0, -1) := by
        simp only [wordExpPair, toFreeGroup_of_false, map_inv, toAdd_inv]; rfl
      rw [h0]
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, and_self, and_false, false_and,
        Bool.false_eq_true, ite_true, ite_false, Prod.mk_add_mk]
      omega
    · have h0 : wordExpPair (of (false, true)) = (0, 1) := rfl
      rw [h0]
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, and_self, and_false, false_and,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, Prod.mk_add_mk]
      omega
    · have h0 : wordExpPair (of (true, false)) = (-1, 0) := by
        simp only [wordExpPair, toFreeGroup_of_false, map_inv, toAdd_inv]; rfl
      rw [h0]
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, and_self, and_false, false_and,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, Prod.mk_add_mk]
      omega
    · have h0 : wordExpPair (of (true, true)) = (1, 0) := rfl
      rw [h0]
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, and_self, and_false, false_and,
        Bool.true_eq_false, ite_true, ite_false, Prod.mk_add_mk]
      omega

private lemma count_all_four_bool : ∀ L : List (Bool × Bool),
    L.count (true, true) + L.count (true, false) +
      L.count (false, true) + L.count (false, false) = L.length
  | [] => rfl
  | (b, s) :: tl => by
    have ih := count_all_four_bool tl
    cases b <;> cases s <;>
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, and_self, and_false, false_and,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, List.length_cons] <;> omega

private lemma isReduced_replicate {α : Type*} (n : ℕ) (a : α × Bool) :
    FreeGroup.IsReduced (List.replicate n a) := by
  induction n with
  | zero => exact FreeGroup.IsReduced.nil
  | succ n ih =>
    cases n with
    | zero => exact FreeGroup.IsReduced.singleton
    | succ m =>
      rw [List.replicate_succ, List.replicate_succ, FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ ↦ rfl, ih⟩

private lemma isReduced_append_of_fst_ne {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hne : ∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, a.1 ≠ b.1) :
    FreeGroup.IsReduced (L₁ ++ L₂) :=
  List.isChain_append.mpr ⟨h₁, h₂, fun x hx y hy hfst ↦ absurd hfst (hne x hx y hy)⟩

private lemma not_mem_both_across_gap {α : Type*} {x y : α} {A B C : List α}
    {p u q : List α} (hw : p ++ u ++ q = A ++ B ++ C)
    (hxB : x ∉ B) (hxC : x ∉ C) (hyA : y ∉ A) (hyB : y ∉ B)
    (hlen : u.length ≤ B.length) (hx : x ∈ u) (hy : y ∈ u) : False := by
  rcases List.getElem_of_mem hx with ⟨i, hi, hui⟩
  rcases List.getElem_of_mem hy with ⟨j, hj, huj⟩
  have hWi : p.length + i < (p ++ u ++ q).length := by simp only [List.length_append]; omega
  have hWj : p.length + j < (p ++ u ++ q).length := by simp only [List.length_append]; omega
  have h1W : (p ++ u ++ q)[p.length + i]? = some x := by
    rw [List.getElem?_eq_getElem hWi]
    congr 1
    simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left hi, hui]
  have h2W : (p ++ u ++ q)[p.length + j]? = some y := by
    rw [List.getElem?_eq_getElem hWj]
    congr 1
    simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left hj, huj]
  rw [hw] at h1W h2W
  have hiA : p.length + i < A.length := by
    by_contra hge
    rw [List.append_assoc, List.getElem?_append_right (Nat.not_lt.mp hge)] at h1W
    exact (List.mem_append.mp (List.mem_of_getElem? h1W)).elim hxB hxC
  have hjAB : A.length + B.length ≤ p.length + j := by
    by_contra hlt
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at h2W
    exact (List.mem_append.mp (List.mem_of_getElem? h2W)).elim hyA hyB
  omega

private lemma mul_comm_of_commutator_eq_one {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : a * b = b * a := by
  have h1 : a * b * a⁻¹ = b := mul_inv_eq_one.mp h
  have h2 : a * b = b * a := mul_inv_eq_iff_eq_mul.mp h1
  exact h2

private lemma commutator_eq_one_of_commute {G : Type*} [Group G] {a b : G}
    (h : Commute a b) : a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]

private lemma mk_commutatorRelatorSetBool_comm :
    Commute (PresentedGroup.mk commutatorRelatorSetBool (FreeGroup.of true))
      (PresentedGroup.mk commutatorRelatorSetBool (FreeGroup.of false)) := by
  rw [commute_iff_eq]
  refine mul_comm_of_commutator_eq_one ?_
  have hrel : PresentedGroup.mk commutatorRelatorSetBool
      (FreeGroup.of true * FreeGroup.of false *
        (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹) = 1 :=
    PresentedGroup.one_of_mem rfl
  simpa only [map_mul, map_inv] using hrel

/-- **Abelian $\mathbb{Z}^2$ obstruction to Dehn's Algorithm**: the standard commutator
presentation `commutatorRelatorSetBool` of $\mathbb{Z}^2$ on two generators `Bool` admits no finite
Dehn relator set `R_D`. -/
theorem not_isDehnRelatorSet_commutatorRelatorSetBool_of_finite
    {R_D : Set (FreeMonoid (Bool × Bool))} (hfin : R_D.Finite) :
    ¬ IsDehnRelatorSet commutatorRelatorSetBool R_D := by
  classical
  intro hD
  let M : ℕ := 1 + hfin.toFinset.sup fun r ↦ r.toList.length
  have hM_pos : 0 < M := Nat.succ_le_iff.mp (Nat.le_add_right 1 _)
  have hrep_ne : ∀ a : Bool × Bool, List.replicate M a ≠ [] :=
    fun a ↦ List.ne_nil_of_length_pos (by simp [hM_pos])
  let w : FreeMonoid (Bool × Bool) :=
    of (true, true) ^ M * of (false, true) ^ M * of (true, false) ^ M * of (false, false) ^ M
  have hw_list : w.toList =
      List.replicate M (true, true) ++ List.replicate M (false, true) ++
        List.replicate M (true, false) ++ List.replicate M (false, false) := by
    simp only [w, toList_mul, toList_of_pow]
  have hw_red : IsRewriteIrreducible (freeGroupCancelRel Bool) w := by
    rw [isRewriteIrreducible_freeGroupCancelRel_iff, hw_list]
    have h34 : FreeGroup.IsReduced
        (List.replicate M (true, false) ++ List.replicate M (false, false)) :=
      isReduced_append_of_fst_ne (isReduced_replicate M _) (isReduced_replicate M _)
        (fun a ha b hb ↦ by
          rw [List.eq_of_mem_replicate (List.mem_of_mem_getLast? ha),
            List.eq_of_mem_replicate (List.mem_of_mem_head? hb)]
          decide)
    have h234 : FreeGroup.IsReduced
        (List.replicate M (false, true) ++
          (List.replicate M (true, false) ++ List.replicate M (false, false))) :=
      isReduced_append_of_fst_ne (isReduced_replicate M _) h34
        (fun a ha b hb ↦ by
          rw [List.head?_append_of_ne_nil _ (hrep_ne _)] at hb
          rw [List.eq_of_mem_replicate (List.mem_of_mem_getLast? ha),
            List.eq_of_mem_replicate (List.mem_of_mem_head? hb)]
          decide)
    have h1234 : FreeGroup.IsReduced
        (List.replicate M (true, true) ++
          (List.replicate M (false, true) ++
            (List.replicate M (true, false) ++ List.replicate M (false, false)))) :=
      isReduced_append_of_fst_ne (isReduced_replicate M _) h234
        (fun a ha b hb ↦ by
          rw [List.head?_append_of_ne_nil _ (hrep_ne _)] at hb
          rw [List.eq_of_mem_replicate (List.mem_of_mem_getLast? ha),
            List.eq_of_mem_replicate (List.mem_of_mem_head? hb)]
          decide)
    simpa only [List.append_assoc] using h1234
  have hw_ne : w ≠ 1 := by
    intro h1
    have hlen := congrArg (fun x : FreeMonoid (Bool × Bool) ↦ x.toList.length) h1
    rw [hw_list] at hlen
    simp only [toList_one, List.length_nil, List.length_append, List.length_replicate] at hlen
    omega
  have hw_one : PresentedGroup.mk commutatorRelatorSetBool (toFreeGroup w) = 1 := by
    simp only [w, map_mul, map_pow, toFreeGroup_of_true, toFreeGroup_of_false, map_inv, inv_pow]
    exact commutator_eq_one_of_commute (mk_commutatorRelatorSetBool_comm.pow_pow M M)
  rcases hD.exists_shortening hw_red hw_ne hw_one with ⟨p, u, q, v, heq, hmem, hlt⟩
  have huv_le : (u * wordInv v).toList.length ≤ hfin.toFinset.sup fun r ↦ r.toList.length :=
    Finset.le_sup (f := fun r : FreeMonoid (Bool × Bool) ↦ r.toList.length)
      (hfin.mem_toFinset.mpr hmem)
  have hu_lt_M : u.toList.length < M := by
    rw [toList_mul, List.length_append, length_toList_wordInv] at huv_le
    dsimp only [M]
    omega
  have hw_eq_puq : p.toList ++ u.toList ++ q.toList =
      List.replicate M (true, true) ++ List.replicate M (false, true) ++
        List.replicate M (true, false) ++ List.replicate M (false, false) := by
    rw [← toList_mul, ← toList_mul, ← heq, hw_list]
  have hno_true : u.toList.count (true, true) = 0 ∨ u.toList.count (true, false) = 0 := by
    by_contra hboth
    push Not at hboth
    have h1 : (true, true) ∈ u.toList := List.count_pos_iff.mp (Nat.pos_of_ne_zero hboth.1)
    have h2 : (true, false) ∈ u.toList := List.count_pos_iff.mp (Nat.pos_of_ne_zero hboth.2)
    have hw1 : p.toList ++ u.toList ++ q.toList =
        List.replicate M (true, true) ++ List.replicate M (false, true) ++
          (List.replicate M (true, false) ++ List.replicate M (false, false)) := by
      simpa only [List.append_assoc] using hw_eq_puq
    exact not_mem_both_across_gap hw1
      (by simp) (by simp) (by simp) (by simp)
      (by rw [List.length_replicate]; exact hu_lt_M.le) h1 h2
  have hno_false : u.toList.count (false, true) = 0 ∨ u.toList.count (false, false) = 0 := by
    by_contra hboth
    push Not at hboth
    have h1 : (false, true) ∈ u.toList := List.count_pos_iff.mp (Nat.pos_of_ne_zero hboth.1)
    have h2 : (false, false) ∈ u.toList := List.count_pos_iff.mp (Nat.pos_of_ne_zero hboth.2)
    exact not_mem_both_across_gap hw_eq_puq
      (by simp) (by simp) (by simp) (by simp)
      (by rw [List.length_replicate]; exact hu_lt_M.le) h1 h2
  have hexp_eq : wordExpPair u = wordExpPair v := by
    have hmk_eq : PresentedGroup.mk commutatorRelatorSetBool (toFreeGroup u) =
        PresentedGroup.mk commutatorRelatorSetBool (toFreeGroup v) :=
      (hD.isSoundShorteningRuleSet ⟨hmem, hlt⟩).2
    simp only [wordExpPair, hmk_eq]
  rw [wordExpPair_eq_counts, wordExpPair_eq_counts, Prod.mk.injEq] at hexp_eq
  have hu_sum := count_all_four_bool u.toList
  have hv_sum := count_all_four_bool v.toList
  rcases hno_true with ht0 | ht0 <;> rcases hno_false with hf0 | hf0 <;> omega

end Witnesses

end PaperLib.FreeMonoid
