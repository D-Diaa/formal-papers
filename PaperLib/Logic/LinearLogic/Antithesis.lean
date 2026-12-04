/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.LinearLogic.AffineAlgebra

/-!
# Antithesis Translation and Complemented Subsets

This module formalizes Shulman's antithesis translation from affine linear logic into
intuitionistic/constructive logic, together with the corresponding calculus of complemented subsets.

An antithesis proposition `PaperLib.LinearLogic.AntithesisProp` is a pair `(pos, neg)` of
propositions satisfying the disjointness condition `pos → ¬ neg`. Under the order
`(p.pos → q.pos) ∧ (q.neg → p.neg)`, `AntithesisProp` forms a constructive complete lattice and a
complete affine algebra (`LinearLogic.AffineAlgebra`), validating all axioms of classical affine
logic without requiring excluded middle or choice. Complemented subsets
`PaperLib.LinearLogic.ComplementedSet X` carry the equivalent `X → AntithesisProp` predicate
calculus (`equivFun`) together with explicit positive/negative formulas for inclusion, complement,
multiplicative/additive operations, and finite multiplicative unions.

All results are proved constructively under standard Lean axioms (`propext`, `Quot.sound`).

## Main definitions

- `PaperLib.LinearLogic.AntithesisProp`: pairs `(pos, neg)` with `pos → ¬ neg`, with `ofProp`,
  `CompleteLattice`, and `AffineAlgebra` instances.
- `PaperLib.LinearLogic.ComplementedSet`: pairs `(pos, neg)` of subsets of `X` with `∀ x, x ∈ pos →
  x ∉ neg`, equipped with `subset`, `compl`, `mcap`, `mcup`, `acap`, `acup`, `bang`, `whynotSet`,
  `univ`, `empty`, `iInterFam`, `iUnionFam`, `bigMcap`, `bigMcup`, and the equivalence
  `equivFun : ComplementedSet X ≃ (X → AntithesisProp)`.

## Main results

- `PaperLib.LinearLogic.AntithesisProp.instCompleteLattice`,
  `PaperLib.LinearLogic.AntithesisProp.instAffineAlgebra`: constructive complete lattice and affine
  algebra instances on `AntithesisProp`.
- `PaperLib.LinearLogic.AntithesisProp.valid_iff`,
  `PaperLib.LinearLogic.AntithesisProp.valid_linimp_iff`,
  `PaperLib.LinearLogic.AntithesisProp.valid_linimp_whynot_iff`, coordinate `@[simp]` lemmas
  (`pos_*`, `neg_*`), and non-Boolean separation witnesses `exists_not_boolean` and
  `exists_ofCourse_lt`.
- `PaperLib.LinearLogic.ComplementedSet.subset_iff_valid_affineSet`, `equivFun_*`, `neg_bigMcup`,
  `valid_subset_whynot_iff`, and `valid_subset_whynot_complemented_iff`: transport of all
  complemented-subset operations into `LinearLogic.AffineSet`.

## References

- Michael Shulman, *Affine logic for constructive mathematics*, Bulletin of Symbolic Logic 28(3),
  2022, `doi:10.1017/bsl.2022.28`, `arXiv:1805.07518`.
- Andreas Blass, *A game semantics for linear logic*, Annals of Pure and Applied Logic 56(1--3),
  1992, pp. 183--220, `doi:10.1016/0168-0072(92)90073-9`.
-/

public section

open LinearLogic

namespace PaperLib.LinearLogic

universe u

/-! ### Antithesis propositions -/

/-- A proposition under Shulman's antithesis translation: a pair `(pos, neg)` of affirmative and
refutation truth values satisfying `pos → ¬ neg`. -/
inductive AntithesisProp : Type where
  /-- Construct an antithesis proposition from affirmative and refutation components satisfying
  `pos → ¬ neg`. -/
  | mk (pos : Prop) (neg : Prop) (disjoint : pos → ¬ neg)

namespace AntithesisProp

/-- Affirmative (positive) component. -/
@[expose] def pos : AntithesisProp → Prop
  | mk p _ _ => p

/-- Refutation (negative) component. -/
@[expose] def neg : AntithesisProp → Prop
  | mk _ n _ => n

/-- Positive component of `AntithesisProp.mk p q h`. -/
@[simp, grind =]
theorem pos_mk (p q : Prop) (h : p → ¬ q) : (mk p q h).pos = p := rfl

/-- Negative component of `AntithesisProp.mk p q h`. -/
@[simp, grind =]
theorem neg_mk (p q : Prop) (h : p → ¬ q) : (mk p q h).neg = q := rfl

/-- Mutual incompatibility of positive and negative components. -/
theorem disjoint : ∀ p : AntithesisProp, p.pos → ¬ p.neg
  | mk _ _ h => h

/-- Extensionality for `AntithesisProp`: two antithesis propositions are equal iff their positive
and negative components agree. -/
@[ext]
theorem ext {p q : AntithesisProp} (pos : p.pos = q.pos) (neg : p.neg = q.neg) : p = q := by
  cases p
  cases q
  simp only [AntithesisProp.pos, AntithesisProp.neg] at pos neg
  subst pos
  subst neg
  rfl

/-- Embed an intuitionistic proposition `P` into `AntithesisProp` as `(P, ¬ P)`. -/
def ofProp (P : Prop) : AntithesisProp := ⟨P, ¬ P, fun hp hnp ↦ hnp hp⟩

/-- Positive component of `ofProp P`. -/
@[simp, grind =]
theorem pos_ofProp (P : Prop) : (ofProp P).pos = P := by rfl

/-- Negative component of `ofProp P`. -/
@[simp, grind =]
theorem neg_ofProp (P : Prop) : (ofProp P).neg = ¬ P := by rfl

/-- Constructive `CompleteLattice` instance on `AntithesisProp`. -/
instance instCompleteLattice : CompleteLattice AntithesisProp where
  le p q := (p.pos → q.pos) ∧ (q.neg → p.neg)
  le_refl _ := ⟨fun h ↦ h, fun h ↦ h⟩
  le_trans _ _ _ hpq hqr := ⟨fun hp ↦ hqr.1 (hpq.1 hp), fun hr ↦ hpq.2 (hqr.2 hr)⟩
  le_antisymm p q hpq hqp := by
    ext
    · exact ⟨hpq.1, hqp.1⟩
    · exact ⟨hqp.2, hpq.2⟩
  top := ⟨True, False, fun _ h ↦ h⟩
  le_top _ := ⟨fun _ ↦ trivial, False.elim⟩
  bot := ⟨False, True, fun h _ ↦ h⟩
  bot_le _ := ⟨False.elim, fun _ ↦ trivial⟩
  inf p q := ⟨p.pos ∧ q.pos, p.neg ∨ q.neg, by
    rintro ⟨hp, hq⟩ (hnp | hnq)
    · exact p.disjoint hp hnp
    · exact q.disjoint hq hnq⟩
  inf_le_left _ _ := ⟨And.left, Or.inl⟩
  inf_le_right _ _ := ⟨And.right, Or.inr⟩
  le_inf _ _ _ h1 h2 := ⟨fun h ↦ ⟨h1.1 h, h2.1 h⟩, fun h ↦ h.elim h1.2 h2.2⟩
  sup p q := ⟨p.pos ∨ q.pos, p.neg ∧ q.neg, by
    rintro (hp | hq) ⟨hnp, hnq⟩
    · exact p.disjoint hp hnp
    · exact q.disjoint hq hnq⟩
  le_sup_left _ _ := ⟨Or.inl, And.left⟩
  le_sup_right _ _ := ⟨Or.inr, And.right⟩
  sup_le _ _ _ h1 h2 := ⟨fun h ↦ h.elim h1.1 h2.1, fun h ↦ ⟨h1.2 h, h2.2 h⟩⟩
  sSup S := ⟨∃ p ∈ S, p.pos, ∀ p ∈ S, p.neg, by
    rintro ⟨p, hpS, hppos⟩ hneg
    exact p.disjoint hppos (hneg p hpS)⟩
  isLUB_sSup S :=
    ⟨fun p hp ↦ ⟨fun h ↦ ⟨p, hp, h⟩, fun h ↦ h p hp⟩,
      fun _ h ↦ ⟨fun ⟨p, hp, hppos⟩ ↦ (h hp).1 hppos, fun hc p hp ↦ (h hp).2 hc⟩⟩
  sInf S := ⟨∀ p ∈ S, p.pos, ∃ p ∈ S, p.neg, by
    rintro hpos ⟨p, hpS, hpneg⟩
    exact p.disjoint (hpos p hpS) hpneg⟩
  isGLB_sInf S :=
    ⟨fun p hp ↦ ⟨fun h ↦ h p hp, fun h ↦ ⟨p, hp, h⟩⟩,
      fun _ h ↦ ⟨fun ha p hp ↦ (h hp).1 ha, fun ⟨p, hp, hnp⟩ ↦ (h hp).2 hnp⟩⟩

/-- Characterization of the order `p ≤ q` on `AntithesisProp`. -/
theorem le_iff {p q : AntithesisProp} : p ≤ q ↔ (p.pos → q.pos) ∧ (q.neg → p.neg) := by rfl

/-- Positive component of `⊤ : AntithesisProp`. -/
@[simp, grind =]
theorem pos_top : (⊤ : AntithesisProp).pos = True := by rfl

/-- Negative component of `⊤ : AntithesisProp`. -/
@[simp, grind =]
theorem neg_top : (⊤ : AntithesisProp).neg = False := by rfl

/-- Positive component of `⊥ : AntithesisProp`. -/
@[simp, grind =]
theorem pos_bot : (⊥ : AntithesisProp).pos = False := by rfl

/-- Negative component of `⊥ : AntithesisProp`. -/
@[simp, grind =]
theorem neg_bot : (⊥ : AntithesisProp).neg = True := by rfl

/-- Positive component of `p ⊓ q` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_inf (p q : AntithesisProp) : (p ⊓ q).pos = (p.pos ∧ q.pos) := by rfl

/-- Negative component of `p ⊓ q` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_inf (p q : AntithesisProp) : (p ⊓ q).neg = (p.neg ∨ q.neg) := by rfl

/-- Positive component of `p ⊔ q` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_sup (p q : AntithesisProp) : (p ⊔ q).pos = (p.pos ∨ q.pos) := by rfl

/-- Negative component of `p ⊔ q` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_sup (p q : AntithesisProp) : (p ⊔ q).neg = (p.neg ∧ q.neg) := by rfl

/-- Positive component of `sInf S` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_sInf (S : Set AntithesisProp) : (sInf S).pos = ∀ p ∈ S, p.pos := by rfl

/-- Negative component of `sInf S` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_sInf (S : Set AntithesisProp) : (sInf S).neg = ∃ p ∈ S, p.neg := by rfl

/-- Positive component of `sSup S` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_sSup (S : Set AntithesisProp) : (sSup S).pos = ∃ p ∈ S, p.pos := by rfl

/-- Negative component of `sSup S` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_sSup (S : Set AntithesisProp) : (sSup S).neg = ∀ p ∈ S, p.neg := by rfl

/-- Positive component of an indexed infimum `⨅ i, f i` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_iInf {ι : Sort*} (f : ι → AntithesisProp) :
    (⨅ i, f i).pos ↔ ∀ i, (f i).pos := by
  rw [iInf, pos_sInf]
  exact Set.forall_mem_range

/-- Negative component of an indexed infimum `⨅ i, f i` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_iInf {ι : Sort*} (f : ι → AntithesisProp) :
    (⨅ i, f i).neg ↔ ∃ i, (f i).neg := by
  rw [iInf, neg_sInf]
  exact Set.exists_range_iff

/-- Positive component of an indexed supremum `⨆ i, f i` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_iSup {ι : Sort*} (f : ι → AntithesisProp) :
    (⨆ i, f i).pos ↔ ∃ i, (f i).pos := by
  rw [iSup, pos_sSup]
  exact Set.exists_range_iff

/-- Negative component of an indexed supremum `⨆ i, f i` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_iSup {ι : Sort*} (f : ι → AntithesisProp) :
    (⨆ i, f i).neg ↔ ∀ i, (f i).neg := by
  rw [iSup, neg_sSup]
  exact Set.forall_mem_range

/-- Constructive complete affine algebra instance on `AntithesisProp`. -/
instance instAffineAlgebra : AffineAlgebra AntithesisProp where
  neg p := ⟨p.neg, p.pos, fun hn hp ↦ p.disjoint hp hn⟩
  mand p q :=
    ⟨p.pos ∧ q.pos, (p.pos → q.neg) ∧ (q.pos → p.neg), fun ⟨hp, hq⟩ ⟨h1, _⟩ ↦ q.disjoint hq (h1 hp)⟩
  linimp p q :=
    ⟨(p.pos → q.pos) ∧ (q.neg → p.neg), p.pos ∧ q.neg,
      fun ⟨hpq, _⟩ ⟨hp, hqn⟩ ↦ q.disjoint (hpq hp) hqn⟩
  ofCourse p := ⟨p.pos, ¬ p.pos, fun h hn ↦ hn h⟩
  neg_neg p := by ext <;> rfl
  neg_le_neg_iff p q := by
    change ((p.neg → q.neg) ∧ (q.pos → p.pos)) ↔ ((q.pos → p.pos) ∧ (p.neg → q.neg))
    exact and_comm
  mand_comm p q := by
    ext
    · exact and_comm
    · exact and_comm
  mand_assoc p q r := by
    ext
    · exact and_assoc
    · refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hp ↦ ⟨fun hq ↦ h1 ⟨hp, hq⟩, fun hr ↦ ?_⟩, ?_⟩, ?_⟩
      · exact (h2 hr).1 hp
      · exact fun ⟨hq, hr⟩ ↦ (h2 hr).2 hq
      · rintro ⟨h1, h2⟩
        refine ⟨fun ⟨hp, hq⟩ ↦ (h1 hp).1 hq,
          fun hr ↦ ⟨fun hp ↦ (h1 hp).2 hr, fun hq ↦ h2 ⟨hq, hr⟩⟩⟩
  top_mand p := by
    ext
    · exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
    · exact ⟨fun h ↦ h.1 trivial, fun hn ↦ ⟨fun _ ↦ hn, fun hp ↦ p.disjoint hp hn⟩⟩
  mand_le_iff_le_linimp p q r := by
    constructor
    · intro ⟨hpos, hneg⟩
      refine ⟨fun hq ↦ ⟨fun hp ↦ hpos ⟨hp, hq⟩, fun hrn ↦ (hneg hrn).2 hq⟩,
        fun ⟨hp, hrn⟩ ↦ (hneg hrn).1 hp⟩
    · intro ⟨hpos, hneg⟩
      refine ⟨fun ⟨hp, hq⟩ ↦ (hpos hq).1 hp,
        fun hrn ↦ ⟨fun hp ↦ hneg ⟨hp, hrn⟩, fun hq ↦ (hpos hq).2 hrn⟩⟩
  linimp_eq_neg_mand_neg _ _ := by rfl
  ofCourse_le p := ⟨fun h ↦ h, fun hn hp ↦ p.disjoint hp hn⟩
  ofCourse_le_idem _ := ⟨fun h ↦ h, fun h ↦ h⟩
  ofCourse_le_mand_self _ := ⟨fun h ↦ ⟨h, h⟩, fun h hpos ↦ h.1 hpos hpos⟩
  ofCourse_top := ⟨fun h ↦ h, fun hn ↦ False.elim (hn trivial)⟩
  mand_ofCourse_le _ _ := ⟨fun h ↦ h, fun h ↦ ⟨fun ha hb ↦ h ⟨ha, hb⟩, fun hb ha ↦ h ⟨ha, hb⟩⟩⟩
  ofCourse_mono {_ _} h := ⟨h.1, fun hbn ha ↦ hbn (h.1 ha)⟩

/-- Positive component of `AffineAlgebra.neg p` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_neg (p : AntithesisProp) : (AffineAlgebra.neg p).pos = p.neg := by rfl

/-- Negative component of `AffineAlgebra.neg p` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_neg_eq (p : AntithesisProp) : (AffineAlgebra.neg p).neg = p.pos := by rfl

/-- Positive component of `AffineAlgebra.mand p q` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_mand (p q : AntithesisProp) : (AffineAlgebra.mand p q).pos = (p.pos ∧ q.pos) := by rfl

/-- Negative component of `AffineAlgebra.mand p q` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_mand (p q : AntithesisProp) :
    (AffineAlgebra.mand p q).neg = ((p.pos → q.neg) ∧ (q.pos → p.neg)) := by rfl

/-- Positive component of `AffineAlgebra.linimp p q` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_linimp (p q : AntithesisProp) :
    (AffineAlgebra.linimp p q).pos = ((p.pos → q.pos) ∧ (q.neg → p.neg)) := by rfl

/-- Negative component of `AffineAlgebra.linimp p q` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_linimp (p q : AntithesisProp) :
    (AffineAlgebra.linimp p q).neg = (p.pos ∧ q.neg) := by rfl

/-- Positive component of `AffineAlgebra.ofCourse p` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_ofCourse (p : AntithesisProp) : (AffineAlgebra.ofCourse p).pos = p.pos := by rfl

/-- Negative component of `AffineAlgebra.ofCourse p` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_ofCourse (p : AntithesisProp) : (AffineAlgebra.ofCourse p).neg = ¬ p.pos := by rfl

/-- Positive component of `AffineAlgebra.mor p q` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_mor (p q : AntithesisProp) :
    (AffineAlgebra.mor p q).pos = ((p.neg → q.pos) ∧ (q.neg → p.pos)) := by
  rw [AffineAlgebra.mor_def, pos_neg, neg_mand, pos_neg, pos_neg, neg_neg_eq, neg_neg_eq]

/-- Negative component of `AffineAlgebra.mor p q` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_mor (p q : AntithesisProp) :
    (AffineAlgebra.mor p q).neg = (p.neg ∧ q.neg) := by
  rw [AffineAlgebra.mor_def, neg_neg_eq, pos_mand, pos_neg, pos_neg]

/-- Positive component of `AffineAlgebra.whynot p` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_whynot (p : AntithesisProp) :
    (AffineAlgebra.whynot p).pos = ¬ p.neg := by
  rw [AffineAlgebra.whynot_def, pos_neg, neg_ofCourse, pos_neg]

/-- Negative component of `AffineAlgebra.whynot p` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_whynot (p : AntithesisProp) :
    (AffineAlgebra.whynot p).neg = p.neg := by
  rw [AffineAlgebra.whynot_def, neg_neg_eq, pos_ofCourse, pos_neg]

/-- Positive component of `AffineAlgebra.ofBool b` in `AntithesisProp`. -/
@[simp, grind =]
theorem pos_ofBool (b : Bool) : (AffineAlgebra.ofBool b : AntithesisProp).pos ↔ b = true := by
  cases b <;> simp

/-- Negative component of `AffineAlgebra.ofBool b` in `AntithesisProp`. -/
@[simp, grind =]
theorem neg_ofBool (b : Bool) : (AffineAlgebra.ofBool b : AntithesisProp).neg ↔ b = false := by
  cases b <;> simp

/-- Positive component of `AffineAlgebra.bigMand P` in `AntithesisProp`. -/
@[simp]
theorem pos_bigMand : ∀ {n : ℕ} (P : Fin n → AntithesisProp),
    (AffineAlgebra.bigMand P).pos ↔ ∀ i : Fin n, (P i).pos
  | 0, _ => by
    rw [AffineAlgebra.bigMand_zero, pos_top]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | _ + 1, P => by
    rw [AffineAlgebra.bigMand_succ, pos_mand, pos_bigMand (P ∘ Fin.succ)]
    exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩

/-- Negative component of `AffineAlgebra.bigMor P` in `AntithesisProp`. -/
@[simp]
theorem neg_bigMor : ∀ {n : ℕ} (P : Fin n → AntithesisProp),
    (AffineAlgebra.bigMor P).neg ↔ ∀ i : Fin n, (P i).neg
  | 0, _ => by
    rw [AffineAlgebra.bigMor_zero, neg_bot]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | _ + 1, P => by
    rw [AffineAlgebra.bigMor_succ, neg_mor, neg_bigMor (P ∘ Fin.succ)]
    exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩

/-- Validity in `AntithesisProp` holds if and only if the positive component holds. -/
@[simp]
theorem valid_iff {p : AntithesisProp} : AffineAlgebra.Valid p ↔ p.pos := by
  rw [AffineAlgebra.valid_def]
  exact ⟨fun h ↦ h.1 trivial, fun hp ↦ ⟨fun _ ↦ hp, fun hnp ↦ p.disjoint hp hnp⟩⟩

/-- Validity of `linimp p q` in `AntithesisProp`. -/
theorem valid_linimp_iff {p q : AntithesisProp} :
    AffineAlgebra.Valid (AffineAlgebra.linimp p q) ↔ (p.pos → q.pos) ∧ (q.neg → p.neg) := by
  rw [valid_iff, pos_linimp]

/-- Validity of `linimp p (whynot q)` in `AntithesisProp` simplifies to `q.neg → p.neg`. -/
theorem valid_linimp_whynot_iff {p q : AntithesisProp} :
    AffineAlgebra.Valid (AffineAlgebra.linimp p (AffineAlgebra.whynot q)) ↔
      (q.neg → p.neg) := by
  rw [valid_linimp_iff, pos_whynot, neg_whynot]
  exact ⟨And.right, fun h ↦ ⟨fun hp hqn ↦ p.disjoint hp (h hqn), h⟩⟩

/-- `AntithesisProp` is genuinely non-Boolean: the middle element `⟨False, False, False.elim⟩`
fails additive excluded middle and satisfies `!p < p`. -/
theorem exists_not_boolean :
    ∃ p : AntithesisProp, p ⊔ AffineAlgebra.neg p ≠ ⊤ ∧ AffineAlgebra.ofCourse p < p := by
  let p : AntithesisProp := ⟨False, False, False.elim⟩
  refine ⟨p, ?_, ?_⟩
  · intro h
    have hp : (p ⊔ AffineAlgebra.neg p).pos := by
      rw [h]; exact trivial
    exact hp.elim id id
  · refine ⟨AffineAlgebra.ofCourse_le p, fun hle ↦ ?_⟩
    exact (le_iff.mp hle).2 False.elim

/-- Witness of strict failure of `!p < p` in `AntithesisProp`. -/
theorem exists_ofCourse_lt : ∃ p : AntithesisProp, AffineAlgebra.ofCourse p < p :=
  let ⟨p, _, h⟩ := exists_not_boolean; ⟨p, h⟩

end AntithesisProp

/-! ### Complemented subsets -/

/-- A complemented subset `U = (pos, neg)` of a type `X`: a pair of subsets satisfying
`x ∈ pos → x ∉ neg` for all `x : X`, corresponding to `X → AntithesisProp`. -/
@[ext]
structure ComplementedSet (X : Type u) : Type u where
  /-- Positive (affirmative) part `U⁺`. -/
  pos : Set X
  /-- Negative (refutation) part `U⁻`. -/
  neg : Set X
  /-- Pointwise disjointness `x ∈ pos → x ∉ neg`. -/
  disjoint : ∀ x : X, x ∈ pos → x ∉ neg

namespace ComplementedSet

section Operations

variable {X : Type u}

/-- Inclusion of complemented subsets: `U.pos ⊆ V.pos ∧ V.neg ⊆ U.neg`. -/
def subset (U V : ComplementedSet X) : Prop :=
  U.pos ⊆ V.pos ∧ V.neg ⊆ U.neg

/-- Definitional expansion of `ComplementedSet.subset`. -/
theorem subset_def (U V : ComplementedSet X) :
    subset U V = (U.pos ⊆ V.pos ∧ V.neg ⊆ U.neg) := by rfl

/-- Characterization of `ComplementedSet.subset`. -/
theorem subset_iff {U V : ComplementedSet X} :
    subset U V ↔ U.pos ⊆ V.pos ∧ V.neg ⊆ U.neg := by rfl

/-- Complement `Uᶜ := (U.neg, U.pos)`. -/
def compl (U : ComplementedSet X) : ComplementedSet X :=
  ⟨U.neg, U.pos, fun x hn hp ↦ U.disjoint x hp hn⟩

/-- Positive part of `compl U`. -/
@[simp, grind =]
theorem pos_compl (U : ComplementedSet X) : (compl U).pos = U.neg := by rfl

/-- Negative part of `compl U`. -/
@[simp, grind =]
theorem neg_compl (U : ComplementedSet X) : (compl U).neg = U.pos := by rfl

/-- Multiplicative intersection of two complemented subsets. -/
def mcap (U V : ComplementedSet X) : ComplementedSet X :=
  ⟨U.pos ∩ V.pos, { x : X | (x ∈ U.pos → x ∈ V.neg) ∧ (x ∈ V.pos → x ∈ U.neg) },
    fun x ⟨hu, hv⟩ ⟨h1, _⟩ ↦ V.disjoint x hv (h1 hu)⟩

/-- Positive part of `mcap U V`. -/
@[simp, grind =]
theorem pos_mcap (U V : ComplementedSet X) : (mcap U V).pos = U.pos ∩ V.pos := by rfl

/-- Membership in `(mcap U V).neg`. -/
@[simp, grind =]
theorem mem_neg_mcap_iff {U V : ComplementedSet X} {x : X} :
    x ∈ (mcap U V).neg ↔ (x ∈ U.pos → x ∈ V.neg) ∧ (x ∈ V.pos → x ∈ U.neg) := by rfl

/-- Multiplicative union of two complemented subsets. -/
def mcup (U V : ComplementedSet X) : ComplementedSet X :=
  ⟨{ x : X | (x ∈ U.neg → x ∈ V.pos) ∧ (x ∈ V.neg → x ∈ U.pos) }, U.neg ∩ V.neg,
    fun x ⟨h1, _⟩ ⟨hu, hv⟩ ↦ V.disjoint x (h1 hu) hv⟩

/-- Membership in `(mcup U V).pos`. -/
@[simp, grind =]
theorem mem_pos_mcup_iff {U V : ComplementedSet X} {x : X} :
    x ∈ (mcup U V).pos ↔ (x ∈ U.neg → x ∈ V.pos) ∧ (x ∈ V.neg → x ∈ U.pos) := by rfl

/-- Negative part of `mcup U V`. -/
@[simp, grind =]
theorem neg_mcup (U V : ComplementedSet X) : (mcup U V).neg = U.neg ∩ V.neg := by rfl

/-- Additive intersection of two complemented subsets. -/
def acap (U V : ComplementedSet X) : ComplementedSet X :=
  ⟨U.pos ∩ V.pos, U.neg ∪ V.neg, by
    rintro x ⟨hu, hv⟩ (hnu | hnv)
    · exact U.disjoint x hu hnu
    · exact V.disjoint x hv hnv⟩

/-- Positive part of `acap U V`. -/
@[simp, grind =]
theorem pos_acap (U V : ComplementedSet X) : (acap U V).pos = U.pos ∩ V.pos := by rfl

/-- Negative part of `acap U V`. -/
@[simp, grind =]
theorem neg_acap (U V : ComplementedSet X) : (acap U V).neg = U.neg ∪ V.neg := by rfl

/-- Additive union of two complemented subsets. -/
def acup (U V : ComplementedSet X) : ComplementedSet X :=
  ⟨U.pos ∪ V.pos, U.neg ∩ V.neg, by
    rintro x (hu | hv) ⟨hnu, hnv⟩
    · exact U.disjoint x hu hnu
    · exact V.disjoint x hv hnv⟩

/-- Positive part of `acup U V`. -/
@[simp, grind =]
theorem pos_acup (U V : ComplementedSet X) : (acup U V).pos = U.pos ∪ V.pos := by rfl

/-- Negative part of `acup U V`. -/
@[simp, grind =]
theorem neg_acup (U V : ComplementedSet X) : (acup U V).neg = U.neg ∩ V.neg := by rfl

/-- Pointwise exponential `!U` of a complemented subset. -/
def bang (U : ComplementedSet X) : ComplementedSet X :=
  ⟨U.pos, { x : X | x ∉ U.pos }, fun _ h hn ↦ hn h⟩

/-- Positive part of `bang U`. -/
@[simp, grind =]
theorem pos_bang (U : ComplementedSet X) : (bang U).pos = U.pos := by rfl

/-- Membership in `(bang U).neg`. -/
@[simp, grind =]
theorem mem_neg_bang_iff {U : ComplementedSet X} {x : X} : x ∈ (bang U).neg ↔ x ∉ U.pos := by rfl

/-- Pointwise dual exponential `?U` of a complemented subset. -/
def whynotSet (U : ComplementedSet X) : ComplementedSet X :=
  ⟨{ x : X | x ∉ U.neg }, U.neg, fun _ hn h ↦ hn h⟩

/-- Membership in `(whynotSet U).pos`. -/
@[simp, grind =]
theorem mem_pos_whynotSet_iff {U : ComplementedSet X} {x : X} :
    x ∈ (whynotSet U).pos ↔ x ∉ U.neg := by rfl

/-- Negative part of `whynotSet U`. -/
@[simp, grind =]
theorem neg_whynotSet (U : ComplementedSet X) : (whynotSet U).neg = U.neg := by rfl

/-- Universal complemented subset `(Set.univ, ∅)`. -/
def univ : ComplementedSet X :=
  ⟨Set.univ, ∅, fun _ _ h ↦ h⟩

/-- Positive part of `univ`. -/
@[simp, grind =]
theorem pos_univ : (univ : ComplementedSet X).pos = Set.univ := by rfl

/-- Negative part of `univ`. -/
@[simp, grind =]
theorem neg_univ : (univ : ComplementedSet X).neg = ∅ := by rfl

/-- Empty complemented subset `(∅, Set.univ)`. -/
def empty : ComplementedSet X :=
  ⟨∅, Set.univ, fun _ h _ ↦ h⟩

/-- Positive part of `empty`. -/
@[simp, grind =]
theorem pos_empty : (empty : ComplementedSet X).pos = ∅ := by rfl

/-- Negative part of `empty`. -/
@[simp, grind =]
theorem neg_empty : (empty : ComplementedSet X).neg = Set.univ := by rfl

/-- Indexed additive intersection of complemented subsets. -/
def iInterFam {ι : Sort*} (f : ι → ComplementedSet X) : ComplementedSet X :=
  ⟨⋂ i, (f i).pos, ⋃ i, (f i).neg, by
    intro x hpos hneg
    rw [Set.mem_iInter] at hpos
    rw [Set.mem_iUnion] at hneg
    obtain ⟨i, hi⟩ := hneg
    exact (f i).disjoint x (hpos i) hi⟩

/-- Membership in `(iInterFam f).pos`. -/
@[grind =]
theorem mem_pos_iInterFam_iff {ι : Sort*} (f : ι → ComplementedSet X) {x : X} :
    x ∈ (iInterFam f).pos ↔ ∀ i, x ∈ (f i).pos :=
  Set.mem_iInter

/-- Membership in `(iInterFam f).neg`. -/
@[grind =]
theorem mem_neg_iInterFam_iff {ι : Sort*} (f : ι → ComplementedSet X) {x : X} :
    x ∈ (iInterFam f).neg ↔ ∃ i, x ∈ (f i).neg :=
  Set.mem_iUnion

/-- Indexed additive union of complemented subsets. -/
def iUnionFam {ι : Sort*} (f : ι → ComplementedSet X) : ComplementedSet X :=
  ⟨⋃ i, (f i).pos, ⋂ i, (f i).neg, by
    intro x hpos hneg
    rw [Set.mem_iUnion] at hpos
    rw [Set.mem_iInter] at hneg
    obtain ⟨i, hi⟩ := hpos
    exact (f i).disjoint x hi (hneg i)⟩

/-- Membership in `(iUnionFam f).pos`. -/
@[grind =]
theorem mem_pos_iUnionFam_iff {ι : Sort*} (f : ι → ComplementedSet X) {x : X} :
    x ∈ (iUnionFam f).pos ↔ ∃ i, x ∈ (f i).pos :=
  Set.mem_iUnion

/-- Membership in `(iUnionFam f).neg`. -/
@[grind =]
theorem mem_neg_iUnionFam_iff {ι : Sort*} (f : ι → ComplementedSet X) {x : X} :
    x ∈ (iUnionFam f).neg ↔ ∀ i, x ∈ (f i).neg :=
  Set.mem_iInter

/-- Finite iterated multiplicative intersection of complemented subsets. -/
def bigMcap : {n : ℕ} → (Fin n → ComplementedSet X) → ComplementedSet X
  | 0, _ => univ
  | _ + 1, f => mcap (f 0) (bigMcap (f ∘ Fin.succ))

/-- Empty `bigMcap` equals `univ`. -/
@[simp, grind =]
theorem bigMcap_zero (f : Fin 0 → ComplementedSet X) : bigMcap f = univ := by rfl

/-- Step equation for `bigMcap` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem bigMcap_succ {n : ℕ} (f : Fin (n + 1) → ComplementedSet X) :
    bigMcap f = mcap (f 0) (bigMcap (f ∘ Fin.succ)) := by rfl

/-- Membership in `(bigMcap f).pos`. -/
theorem mem_pos_bigMcap_iff : ∀ {n : ℕ} (f : Fin n → ComplementedSet X) {x : X},
    x ∈ (bigMcap f).pos ↔ ∀ i : Fin n, x ∈ (f i).pos
  | 0, _, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | _ + 1, f, x => by
    rw [bigMcap_succ, pos_mcap, Set.mem_inter_iff, mem_pos_bigMcap_iff (f ∘ Fin.succ)]
    exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩

/-- Finite iterated multiplicative union of complemented subsets. -/
def bigMcup : {n : ℕ} → (Fin n → ComplementedSet X) → ComplementedSet X
  | 0, _ => empty
  | _ + 1, f => mcup (f 0) (bigMcup (f ∘ Fin.succ))

/-- Empty `bigMcup` equals `empty`. -/
@[simp, grind =]
theorem bigMcup_zero (f : Fin 0 → ComplementedSet X) : bigMcup f = empty := by rfl

/-- Step equation for `bigMcup` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem bigMcup_succ {n : ℕ} (f : Fin (n + 1) → ComplementedSet X) :
    bigMcup f = mcup (f 0) (bigMcup (f ∘ Fin.succ)) := by rfl

/-- Membership in `(bigMcup f).neg` equals pointwise intersection of negative parts. -/
theorem mem_neg_bigMcup_iff : ∀ {n : ℕ} (f : Fin n → ComplementedSet X) {x : X},
    x ∈ (bigMcup f).neg ↔ ∀ i : Fin n, x ∈ (f i).neg
  | 0, _, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | _ + 1, f, x => by
    rw [bigMcup_succ, neg_mcup, Set.mem_inter_iff, mem_neg_bigMcup_iff (f ∘ Fin.succ)]
    exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩

/-- Negative part of `bigMcup f` is the indexed intersection of the negative parts. -/
theorem neg_bigMcup {n : ℕ} (f : Fin n → ComplementedSet X) :
    (bigMcup f).neg = ⋂ i : Fin n, (f i).neg := by
  ext x
  simp [mem_neg_bigMcup_iff]

end Operations

section Equivalence

variable (X : Type u)

/-- Canonical bijection `ComplementedSet X ≃ (X → AntithesisProp)` identifying complemented
subsets of `X` with `AntithesisProp`-valued predicates on `X`. -/
def equivFun : ComplementedSet X ≃ (X → AntithesisProp) where
  toFun U x := ⟨x ∈ U.pos, x ∈ U.neg, U.disjoint x⟩
  invFun s := ⟨{ x : X | (s x).pos }, { x : X | (s x).neg }, fun x ↦ (s x).disjoint⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext x <;> rfl

variable {X}

/-- Positive component of `equivFun X U x`. -/
@[simp, grind =]
theorem equivFun_apply_pos (U : ComplementedSet X) (x : X) :
    (equivFun X U x).pos ↔ x ∈ U.pos := by rfl

/-- Negative component of `equivFun X U x`. -/
@[simp, grind =]
theorem equivFun_apply_neg (U : ComplementedSet X) (x : X) :
    (equivFun X U x).neg ↔ x ∈ U.neg := by rfl

/-- Positive component of `(equivFun X).symm s`. -/
@[simp, grind =]
theorem equivFun_symm_apply_pos (s : X → AntithesisProp) (x : X) :
    x ∈ ((equivFun X).symm s).pos ↔ (s x).pos := by rfl

/-- Negative component of `(equivFun X).symm s`. -/
@[simp, grind =]
theorem equivFun_symm_apply_neg (s : X → AntithesisProp) (x : X) :
    x ∈ ((equivFun X).symm s).neg ↔ (s x).neg := by rfl

/-- Inclusion of complemented subsets matches validity of `AffineSet.subset`. -/
theorem subset_iff_valid_affineSet (U V : ComplementedSet X) :
    subset U V ↔ AffineAlgebra.Valid (AffineSet.subset (equivFun X U) (equivFun X V)) := by
  rw [AffineSet.valid_subset_iff, Pi.le_def, subset_iff]
  simp only [AntithesisProp.le_iff, equivFun_apply_pos, equivFun_apply_neg]
  constructor
  · intro ⟨hp, hn⟩ x
    exact ⟨fun hx ↦ hp hx, fun hx ↦ hn hx⟩
  · intro h
    exact ⟨fun _ hx ↦ (h _).1 hx, fun _ hx ↦ (h _).2 hx⟩

/-- `equivFun X` preserves `compl`. -/
@[simp]
theorem equivFun_compl (U : ComplementedSet X) :
    equivFun X (compl U) = AffineSet.compl (equivFun X U) := by
  ext x <;> simp

/-- `equivFun X` preserves `mcap`. -/
@[simp]
theorem equivFun_mcap (U V : ComplementedSet X) :
    equivFun X (mcap U V) = AffineSet.mcap (equivFun X U) (equivFun X V) := by
  ext x <;> simp

/-- `equivFun X` preserves `mcup`. -/
@[simp]
theorem equivFun_mcup (U V : ComplementedSet X) :
    equivFun X (mcup U V) = AffineSet.mcup (equivFun X U) (equivFun X V) := by
  ext x <;> simp

/-- `equivFun X` preserves `acap`. -/
@[simp]
theorem equivFun_acap (U V : ComplementedSet X) :
    equivFun X (acap U V) = AffineSet.acap (equivFun X U) (equivFun X V) := by
  ext x <;> simp

/-- `equivFun X` preserves `acup`. -/
@[simp]
theorem equivFun_acup (U V : ComplementedSet X) :
    equivFun X (acup U V) = AffineSet.acup (equivFun X U) (equivFun X V) := by
  ext x <;> simp

/-- `equivFun X` preserves `bang`. -/
@[simp]
theorem equivFun_bang (U : ComplementedSet X) :
    equivFun X (bang U) = AffineSet.bang (equivFun X U) := by
  ext x <;> simp

/-- `equivFun X` preserves `whynotSet`. -/
@[simp]
theorem equivFun_whynotSet (U : ComplementedSet X) :
    equivFun X (whynotSet U) = AffineSet.whynotSet (equivFun X U) := by
  ext x <;> simp

/-- `equivFun X` preserves `univ`. -/
@[simp]
theorem equivFun_univ :
    equivFun X (univ : ComplementedSet X) = AffineSet.univ := by
  ext x <;> simp

/-- `equivFun X` preserves `empty`. -/
@[simp]
theorem equivFun_empty :
    equivFun X (empty : ComplementedSet X) = AffineSet.empty := by
  ext x <;> simp

/-- `equivFun X` preserves `iInterFam`. -/
@[simp]
theorem equivFun_iInterFam {ι : Sort*} (f : ι → ComplementedSet X) :
    equivFun X (iInterFam f) = AffineSet.iInterFam (fun i ↦ equivFun X (f i)) := by
  ext x <;> simp [mem_pos_iInterFam_iff, mem_neg_iInterFam_iff]

/-- `equivFun X` preserves `iUnionFam`. -/
@[simp]
theorem equivFun_iUnionFam {ι : Sort*} (f : ι → ComplementedSet X) :
    equivFun X (iUnionFam f) = AffineSet.iUnionFam (fun i ↦ equivFun X (f i)) := by
  ext x <;> simp [mem_pos_iUnionFam_iff, mem_neg_iUnionFam_iff]

/-- `equivFun X` preserves `bigMcap`. -/
@[simp]
theorem equivFun_bigMcap : ∀ {n : ℕ} (f : Fin n → ComplementedSet X),
    equivFun X (bigMcap f) = AffineSet.bigMcap (fun i ↦ equivFun X (f i))
  | 0, _ => by
    ext x <;> simp
  | _ + 1, f => by
    rw [bigMcap_succ, equivFun_mcap, equivFun_bigMcap (f ∘ Fin.succ), AffineSet.bigMcap_succ]
    rfl

/-- `equivFun X` preserves `bigMcup`. -/
@[simp]
theorem equivFun_bigMcup : ∀ {n : ℕ} (f : Fin n → ComplementedSet X),
    equivFun X (bigMcup f) = AffineSet.bigMcup (fun i ↦ equivFun X (f i))
  | 0, _ => by
    ext x <;> simp
  | _ + 1, f => by
    rw [bigMcup_succ, equivFun_mcup, equivFun_bigMcup (f ∘ Fin.succ), AffineSet.bigMcup_succ]
    rfl

/-- Validity of `s ⊆ ?t` for `AntithesisProp`-valued subsets simplifies to `∀ x, (t x).neg →
(s x).neg`. -/
theorem valid_subset_whynot_iff (s t : X → AntithesisProp) :
    AffineAlgebra.Valid (AffineSet.subset s (AffineSet.whynotSet t)) ↔
      ∀ x : X, (t x).neg → (s x).neg := by
  simp only [AffineSet.valid_subset_iff, Pi.le_def, AntithesisProp.le_iff,
    AffineSet.whynotSet_apply, AntithesisProp.pos_whynot, AntithesisProp.neg_whynot]
  constructor
  · intro h x hx
    exact (h x).2 hx
  · intro h x
    exact ⟨fun hspos htneg ↦ (s x).disjoint hspos (h x htneg), h x⟩

/-- Specialization of `valid_subset_whynot_iff` to complemented subsets. -/
theorem valid_subset_whynot_complemented_iff (U V : ComplementedSet X) :
    AffineAlgebra.Valid
      (AffineSet.subset (equivFun X U) (AffineSet.whynotSet (equivFun X V))) ↔
      V.neg ⊆ U.neg :=
  valid_subset_whynot_iff (equivFun X U) (equivFun X V)

end Equivalence

end ComplementedSet

end PaperLib.LinearLogic
