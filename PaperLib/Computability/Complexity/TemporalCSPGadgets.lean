module

public import PaperLib.Computability.Complexity.DisjointCSPCombination
public import PaperLib.Logic.Temporal.Operations
public import PaperLib.Logic.Temporal.EndomorphismClassification
public import PaperLib.Logic.Temporal.BetwDichotomy
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness Gadgets for Temporal Constraint Satisfaction Problems

This module proves unconditionally under standard Lean axioms polynomial-time NP-hardness whenever
a finite-signature temporal structure on `ℚ` primitively positively defines `relBetw`, `relSep`,
`relCycl`, `relT3`, or `dualRel relT3`.

## Main results

* `PaperLib.CSP.npHard_of_ppDef_relBetw`: NP-hardness from pp-defining `relBetw`.
* `PaperLib.CSP.npHard_of_ppDef_relSep`: NP-hardness from pp-defining `relSep`.
* `PaperLib.CSP.npHard_of_ppDef_relCycl`: NP-hardness from pp-defining `relCycl`.
* `PaperLib.CSP.npHard_of_ppDef_relT3`: NP-hardness from pp-defining `relT3`.
* `PaperLib.CSP.npHard_of_ppDef_dualRel_relT3`: NP-hardness from pp-defining `dualRel relT3`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section SharedHelpers

/-- Encode a literal `(v, pol)` as an even variable index `≥ 4`: `4 * v + 4` for positive,
`4 * v + 6` for negative. -/
private def litIdx (l : Literal ℕ) : ℕ :=
  if l.2 then 4 * l.1 + 4 else 4 * l.1 + 6

private theorem computableInPolyTime_litIdx {α : Type} {encIn : α ↪ List Bool}
    {f : α → Literal ℕ} (hf : ComputableInPolyTime f encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => litIdx (f x)) encIn encNat := by
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hf
  have hp := (ComputableInPolyTime.snd encNat encBool).comp hf
  have h4v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hv
  exact ComputableInPolyTime.ite hp
    (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 6))

private theorem computableInPolyTime_list3 {α : Type} {encIn : α ↪ List Bool}
    {a b c : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x, c x]) encIn (encList encNat) :=
  ComputableInPolyTime.cons' ha
    (ComputableInPolyTime.cons' hb
      (ComputableInPolyTime.cons' hc (ComputableInPolyTime.const (encOut := encList encNat) [])))

private theorem computableInPolyTime_list4 {α : Type} {encIn : α ↪ List Bool}
    {a b c d : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x, c x, d x]) encIn (encList encNat) :=
  ComputableInPolyTime.cons' ha (computableInPolyTime_list3 hb hc hd)

private theorem computableInPolyTime_mkC {α Rel : Type} {encIn : α ↪ List Bool}
    (encRel : Rel ↪ List Bool) (r : Rel) {sc : α → List ℕ}
    (hsc : ComputableInPolyTime sc encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨r, sc x⟩ : Constraint Rel ℕ)) encIn
      (encConstraint encRel encNat) :=
  encConstraint_mk_polyTime (ComputableInPolyTime.const (encOut := encRel) r) hsc

private theorem evalNAE_exactThree_iff (σ : ℕ → Bool) (φ : CNF ℕ)
    (hex : φ.IsExactThreeDistinct) :
    φ.evalNAE σ = true ↔
      ∀ c ∈ φ,
        let l0 := c.getD 0 (0, false)
        let l1 := c.getD 1 (0, false)
        let l2 := c.getD 2 (0, false)
        ¬(l0.eval σ = l1.eval σ ∧ l1.eval σ = l2.eval σ) := by
  simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩ c hc
    obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
    have ha := h1 _ hc
    have hb := h2 _ hc
    simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Literal.eval_complement] at ha hb ⊢
    cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;>
      simp_all
  · intro hall
    constructor <;> intro c hc
    · obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
      have h := hall _ hc
      simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at h ⊢
      cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all
    · obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
      have h := hall _ hc
      simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Literal.eval_complement] at h ⊢
      cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all

/-- Cyclic fractional shift `cycShift W x` sending `(W, +∞)` strictly increasingly to `(-∞, 0)`
and `(-∞, W)` strictly increasingly to `(0, +∞)`. -/
private def cycShift (W x : ℚ) : ℚ :=
  if W < x then -(1 / (x - W)) else 1 / (W - x)

private theorem cycShift_lt_iff {W x y : ℚ} (hx : x ≠ W) (hy : y ≠ W) :
    cycShift W x < cycShift W y ↔
      (W < x ∧ x < y) ∨ (x < y ∧ y < W) ∨ (y < W ∧ W < x) := by
  have hlt_eq : ∀ z : ℚ, z < W → cycShift W z = 1 / (W - z) := fun z hz => by
    unfold cycShift; simp [hz.not_gt]
  have hgt_eq : ∀ z : ℚ, W < z → cycShift W z = -(1 / (z - W)) := fun z hz => by
    unfold cycShift; simp [hz]
  rcases lt_or_gt_of_ne hx with hxl | hxg <;> rcases lt_or_gt_of_ne hy with hyl | hyg
  · rw [hlt_eq x hxl, hlt_eq y hyl]
    have hpos1 : (0 : ℚ) < W - x := sub_pos.mpr hxl
    have hpos2 : (0 : ℚ) < W - y := sub_pos.mpr hyl
    rw [one_div_lt_one_div hpos1 hpos2]
    constructor
    · intro h; right; left; exact ⟨by linarith, hyl⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> linarith
  · rw [hlt_eq x hxl, hgt_eq y hyg]
    have hpos1 : (0 : ℚ) < 1 / (W - x) := one_div_pos.mpr (sub_pos.mpr hxl)
    have hneg2 : -(1 / (y - W)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hyg))
    exact iff_of_false (by linarith) (by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> linarith)
  · rw [hgt_eq x hxg, hlt_eq y hyl]
    have hneg1 : -(1 / (x - W)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hxg))
    have hpos2 : (0 : ℚ) < 1 / (W - y) := one_div_pos.mpr (sub_pos.mpr hyl)
    exact iff_of_true (by linarith) (Or.inr (Or.inr ⟨hyl, hxg⟩))
  · rw [hgt_eq x hxg, hgt_eq y hyg]
    have hpos1 : (0 : ℚ) < x - W := sub_pos.mpr hxg
    have hpos2 : (0 : ℚ) < y - W := sub_pos.mpr hyg
    rw [neg_lt_neg_iff, one_div_lt_one_div hpos2 hpos1]
    constructor
    · intro h; left; exact ⟨hxg, by linarith⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> linarith

private theorem cycShift_relCycl_of_lt_lt {W a b c : ℚ}
    (ha : a ≠ W) (hb : b ≠ W) (hc : c ≠ W) (hab : a < b) (hbc : b < c) :
    ![cycShift W a, cycShift W b, cycShift W c] ∈ relCycl := by
  simp only [mem_relCycl_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cycShift_lt_iff ha hb,
    cycShift_lt_iff hb hc, cycShift_lt_iff hc ha]
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · rcases lt_or_gt_of_ne hb with hb' | hb'
    · rcases lt_or_gt_of_ne hc with hc' | hc'
      · left; exact ⟨Or.inr (Or.inl ⟨hab, hb'⟩), Or.inr (Or.inl ⟨hbc, hc'⟩)⟩
      · right; right; exact ⟨Or.inr (Or.inr ⟨ha', hc'⟩), Or.inr (Or.inl ⟨hab, hb'⟩)⟩
    · right; left; exact ⟨Or.inl ⟨hb', hbc⟩, Or.inr (Or.inr ⟨ha', hb'.trans hbc⟩)⟩
  · left; exact ⟨Or.inl ⟨ha', hab⟩, Or.inl ⟨ha'.trans hab, hbc⟩⟩

private theorem cycShift_preserves_relCycl {W a b c : ℚ} (ha : a ≠ W) (hb : b ≠ W) (hc : c ≠ W) :
    ![cycShift W a, cycShift W b, cycShift W c] ∈ relCycl ↔ ![a, b, c] ∈ relCycl := by
  constructor
  · intro h
    simp only [mem_relCycl_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cycShift_lt_iff ha hb,
      cycShift_lt_iff hb hc, cycShift_lt_iff hc ha] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | (left; constructor <;> linarith) | (right; left; constructor <;> linarith) |
          (right; right; constructor <;> linarith)
    · rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | (left; constructor <;> linarith) | (right; left; constructor <;> linarith) |
          (right; right; constructor <;> linarith)
    · rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | (left; constructor <;> linarith) | (right; left; constructor <;> linarith) |
          (right; right; constructor <;> linarith)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact cycShift_relCycl_of_lt_lt ha hb hc h1 h2
    · have h := cycShift_relCycl_of_lt_lt hb hc ha h1 h2
      rcases h with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
    · have h := cycShift_relCycl_of_lt_lt hc ha hb h1 h2
      rcases h with h' | h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')

private theorem cycShift_relBetw_of_relSep {W a b c : ℚ}
    (hsep : ![a, c, b, W] ∈ relSep) :
    ![cycShift W a, cycShift W b, cycShift W c] ∈ relBetw := by
  simp only [mem_relSep_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hsep
  have hne : a ≠ W ∧ b ≠ W ∧ c ≠ W := by
    rcases hsep with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  simp only [mem_relBetw_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    cycShift_lt_iff hne.1 hne.2.1, cycShift_lt_iff hne.2.1 hne.2.2,
    cycShift_lt_iff hne.2.2 hne.2.1, cycShift_lt_iff hne.2.1 hne.1]
  rcases hsep with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; exact ⟨Or.inr (Or.inl ⟨h1, by linarith⟩), Or.inr (Or.inl ⟨h2, h3⟩)⟩
  · right; exact ⟨Or.inr (Or.inl ⟨h1, by linarith⟩), Or.inr (Or.inl ⟨h2, h3⟩)⟩
  · right; exact ⟨Or.inl ⟨h2, h3⟩, Or.inr (Or.inr ⟨h1, by linarith⟩)⟩
  · left; exact ⟨Or.inl ⟨h2, h3⟩, Or.inr (Or.inr ⟨h1, by linarith⟩)⟩
  · right; exact ⟨Or.inr (Or.inr ⟨by linarith, h3⟩), Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · left; exact ⟨Or.inr (Or.inr ⟨by linarith, h3⟩), Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · left; exact ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨by linarith, h3⟩⟩
  · right; exact ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨by linarith, h3⟩⟩

end SharedHelpers

section TemporalBaseHardness

private inductive BetwRel : ℕ → Type where
  | betw : BetwRel 3
  deriving DecidableEq

private abbrev BetwLang : Language.{0, 0} :=
  ⟨fun _ => Empty, BetwRel⟩

private instance : BetwLang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym BetwLang) := by
  let f : AtomSym BetwLang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .betw => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum => cases b with | falsum => rfl | eq => simp [f] at h | rel _ r => cases r; simp [f] at h
  | eq => cases b with | falsum => simp [f] at h | eq => rfl | rel _ r => cases r; simp [f] at h
  | rel _ r1 =>
    cases r1
    cases b with | falsum => simp [f] at h | eq => simp [f] at h | rel _ r2 => cases r2; rfl

private noncomputable instance betwStruct : BetwLang.Structure ℚ where
  funMap fn := isEmptyElim fn
  RelMap | .betw, x => x ∈ relBetw

private noncomputable def encBetwAtom : AtomSym BetwLang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true] | .rel _ .betw => [false, false], fun a b h => by
    cases a with
    | falsum => cases b with | falsum => rfl | eq => simp at h | rel _ r => cases r; simp at h
    | eq => cases b with | falsum => simp at h | eq => rfl | rel _ r => cases r; simp at h
    | rel _ r1 =>
      cases r1
      cases b with | falsum => simp at h | eq => simp at h | rel _ r2 => cases r2; rfl⟩

private def betwClauseU (x0 x1 x2 : ℚ) : ℚ :=
  if (0 < x0 ∧ 0 < x1) ∨ (x0 < 0 ∧ x1 < 0) then (x0 + x1) / 2
  else if 0 < x2 then (if x0 < 0 then x0 / 2 else x1 / 2)
  else (if 0 < x0 then x0 / 2 else x1 / 2)

private theorem betwClauseU_ok {x0 x1 x2 : ℚ} (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h01 : x0 ≠ x1) (hnae : ¬((0 < x0 ↔ 0 < x1) ∧ (0 < x1 ↔ 0 < x2))) :
    ((x0 < betwClauseU x0 x1 x2 ∧ betwClauseU x0 x1 x2 < x1) ∨
      (x1 < betwClauseU x0 x1 x2 ∧ betwClauseU x0 x1 x2 < x0)) ∧
    ((betwClauseU x0 x1 x2 < 0 ∧ 0 < x2) ∨ (x2 < 0 ∧ 0 < betwClauseU x0 x1 x2)) := by
  rcases lt_or_gt_of_ne hx0 with h0 | h0 <;> rcases lt_or_gt_of_ne hx1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hx2 with h2 | h2
  · exact absurd ⟨iff_of_false h0.not_gt h1.not_gt, iff_of_false h1.not_gt h2.not_gt⟩ hnae
  · have hu : betwClauseU x0 x1 x2 = (x0 + x1) / 2 := by
      unfold betwClauseU
      have hc : (0 < x0 ∧ 0 < x1) ∨ (x0 < 0 ∧ x1 < 0) := Or.inr ⟨h0, h1⟩
      simp [hc]
    rw [hu]
    refine ⟨?_, Or.inl ⟨by linarith, h2⟩⟩
    rcases lt_or_gt_of_ne h01 with hlt | hgt
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · have hu : betwClauseU x0 x1 x2 = x1 / 2 := by
      simp [betwClauseU, h0.not_gt, h1.not_gt, h2.not_gt]
    rw [hu]
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨h2, by linarith⟩⟩
  · have hu : betwClauseU x0 x1 x2 = x0 / 2 := by
      simp [betwClauseU, h0, h0.not_gt, h1.not_gt, h2]
    rw [hu]
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, h2⟩⟩
  · have hu : betwClauseU x0 x1 x2 = x0 / 2 := by
      simp [betwClauseU, h0, h0.not_gt, h1.not_gt, h2.not_gt]
    rw [hu]
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨h2, by linarith⟩⟩
  · have hu : betwClauseU x0 x1 x2 = x1 / 2 := by
      simp [betwClauseU, h0.not_gt, h1.not_gt, h2]
    rw [hu]
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, h2⟩⟩
  · have hu : betwClauseU x0 x1 x2 = (x0 + x1) / 2 := by
      unfold betwClauseU
      have hc : (0 < x0 ∧ 0 < x1) ∨ (x0 < 0 ∧ x1 < 0) := Or.inl ⟨h0, h1⟩
      simp [hc]
    rw [hu]
    refine ⟨?_, Or.inr ⟨h2, by linarith⟩⟩
    rcases lt_or_gt_of_ne h01 with hlt | hgt
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · exact absurd ⟨iff_of_true h0 h1, iff_of_true h1 h2⟩ hnae

private theorem npHard_betwLang :
    NPHard (encCSP encBetwAtom encNat) (StructureCSP BetwLang ℚ) := by
  let compile (φ : CNF ℕ) : CSP (AtomSym BetwLang) ℕ :=
    (φ.vars.map fun v => ⟨.rel 3 .betw, [4 * v + 4, 0, 4 * v + 6]⟩) ++
    (φ.zipIdx.flatMap fun cj =>
      let u := 2 * cj.2 + 3
      [⟨.rel 3 .betw, [litIdx (cj.1.getD 0 (0, false)), u, litIdx (cj.1.getD 1 (0, false))]⟩,
       ⟨.rel 3 .betw, [u, 0, litIdx (cj.1.getD 2 (0, false))]⟩])
  have hcomp_poly : ComputableInPolyTime compile encCNF (encCSP encBetwAtom encNat) := by
    unfold encCSP
    have hvars_part : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          φ.vars.map fun v => (⟨.rel 3 .betw, [4 * v + 4, 0, 4 * v + 6]⟩ :
            Constraint (AtomSym BetwLang) ℕ))
        encCNF (encList (encConstraint encBetwAtom encNat)) := by
      refine ComputableInPolyTime.mapWithInput SAT.computableInPolyTime_vars ?_
      have hv := ComputableInPolyTime.snd encCNF encNat
      have h4v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hv
      exact computableInPolyTime_mkC encBetwAtom (.rel 3 .betw)
        (computableInPolyTime_list3
          (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 4))
          (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 6)))
    have hcls_part : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          φ.zipIdx.flatMap fun cj =>
            ([⟨.rel 3 .betw, [litIdx (cj.1.getD 0 (0, false)), 2 * cj.2 + 3,
                litIdx (cj.1.getD 1 (0, false))]⟩,
              ⟨.rel 3 .betw, [2 * cj.2 + 3, 0, litIdx (cj.1.getD 2 (0, false))]⟩] :
              CSP (AtomSym BetwLang) ℕ))
        encCNF (encList (encConstraint encBetwAtom encNat)) := by
      let encC := encList (encPair encNat encBool)
      let encZ := encPair encC encUnary
      have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx) encCNF (encList encZ) :=
        ComputableInPolyTime.zipIdx encC
      refine ComputableInPolyTime.flatMapWithInput hzip ?_
      have hcj := ComputableInPolyTime.snd encCNF encZ
      have hcl := (ComputableInPolyTime.fst encC encUnary).comp hcj
      have hj := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encC encUnary).comp hcj)
      have hu := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hj)
        (ComputableInPolyTime.const 3)
      have hl (i : ℕ) := computableInPolyTime_litIdx
        ((EUThreeSAT.computableInPolyTime_literalAt i).comp hcl)
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_mkC encBetwAtom (.rel 3 .betw)
          (computableInPolyTime_list3 (hl 0) hu (hl 1)))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkC encBetwAtom (.rel 3 .betw)
            (computableInPolyTime_list3 hu (ComputableInPolyTime.const 0) (hl 2)))
          (ComputableInPolyTime.const (encOut := encList (encConstraint encBetwAtom encNat)) []))
    exact ComputableInPolyTime.listAppend' hvars_part hcls_part
  let reject : CSP (AtomSym BetwLang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP BetwLang ℚ := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  refine NAEEUThreeSAT_npHard.trans (PolyTimeReducible.of_guard reject
    EUThreeSAT.computableInPolyTime_syntaxCheck hcomp_poly hrej fun φ => ?_)
  rw [EUThreeSAT.syntaxCheck_iff]
  constructor
  · rintro ⟨hex, τ, hτ⟩
    refine ⟨hex, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
      · obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp h2
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rfl
        · rw [List.mem_singleton.mp hmem']; rfl
    · let valLit (l : Literal ℕ) : ℚ :=
        if l.eval τ then ((l.1 + 1 : ℕ) : ℚ) else -((l.1 + 1 : ℕ) : ℚ)
      let uVal (j : ℕ) : ℚ :=
        match φ[j]? with
        | none => 0
        | some cl =>
          betwClauseU (valLit (cl.getD 0 (0, false))) (valLit (cl.getD 1 (0, false)))
            (valLit (cl.getD 2 (0, false)))
      let σ : ℕ → ℚ := fun n =>
        if n = 0 then 0
        else if n % 2 = 1 then uVal ((n - 3) / 2)
        else if n % 4 = 0 then
          let v := (n - 4) / 4; if τ v then ((v + 1 : ℕ) : ℚ) else -((v + 1 : ℕ) : ℚ)
        else
          let v := (n - 6) / 4; if τ v then -((v + 1 : ℕ) : ℚ) else ((v + 1 : ℕ) : ℚ)
      have hσ0 : σ 0 = 0 := rfl
      have hσpos : ∀ v, σ (4 * v + 4) =
          if τ v then ((v + 1 : ℕ) : ℚ) else -((v + 1 : ℕ) : ℚ) := fun v => by
        have h2 : (4 * v + 4) % 2 ≠ 1 := by omega
        have h3 : (4 * v + 4) % 4 = 0 := by omega
        simp [σ, h2, h3]
      have hσneg : ∀ v, σ (4 * v + 6) =
          if τ v then -((v + 1 : ℕ) : ℚ) else ((v + 1 : ℕ) : ℚ) := fun v => by
        have h2 : (4 * v + 6) % 2 ≠ 1 := by omega
        simp [σ, h2]
      have hσu : ∀ j, σ (2 * j + 3) = uVal j := fun j => by
        have h2 : (2 * j + 3) % 2 = 1 := by omega
        simp [σ, h2]
      have hσlit : ∀ l : Literal ℕ, σ (litIdx l) = valLit l := fun ⟨v, b⟩ => by
        cases b <;> cases htv : τ v <;> simp [litIdx, valLit, Literal.eval, hσpos, hσneg, htv]
      refine ⟨σ, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
        refine ⟨rfl, ?_⟩
        change (σ (4 * v + 4) < σ 0 ∧ σ 0 < σ (4 * v + 6)) ∨
          (σ (4 * v + 6) < σ 0 ∧ σ 0 < σ (4 * v + 4))
        have hpos : (0 : ℚ) < ((v + 1 : ℕ) : ℚ) := by positivity
        rw [hσ0, hσpos, hσneg]
        cases τ v
        · left; exact ⟨neg_lt_zero.mpr hpos, hpos⟩
        · right; exact ⟨neg_lt_zero.mpr hpos, hpos⟩
      · obtain ⟨⟨cl, j⟩, hcj, hmem⟩ := List.mem_flatMap.mp h2
        have hget : φ[j]? = some cl := (List.mem_zipIdx_iff_getElem? (l := φ)).mp hcj
        have hcl : cl ∈ φ := List.mem_of_getElem? hget
        obtain ⟨a, b, d, rfl, hab, _, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex cl hcl)
        have hnae := (evalNAE_exactThree_iff τ φ hex).mp hτ [a, b, d] hcl
        simp only [List.getD] at hnae
        have hval_ne0 : ∀ l : Literal ℕ, valLit l ≠ 0 := fun l => by
          have hp : (0 : ℚ) < ((l.1 + 1 : ℕ) : ℚ) := by positivity
          dsimp only [valLit]; split_ifs <;> linarith
        have hval_pos_iff : ∀ l : Literal ℕ, (0 < valLit l ↔ l.eval τ = true) := fun l => by
          have hp : (0 : ℚ) < ((l.1 + 1 : ℕ) : ℚ) := by positivity
          dsimp only [valLit]
          cases hl : l.eval τ
          · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; linarith
          · simp only [↓reduceIte, iff_true]; exact hp
        have hval_ab : valLit a ≠ valLit b := by
          have ha_pos : (0 : ℚ) < ((a.1 + 1 : ℕ) : ℚ) := by positivity
          have hb_pos : (0 : ℚ) < ((b.1 + 1 : ℕ) : ℚ) := by positivity
          have hq : ((a.1 + 1 : ℕ) : ℚ) ≠ ((b.1 + 1 : ℕ) : ℚ) := by
            intro heq; exact hab (by exact_mod_cast Nat.succ.inj (by exact_mod_cast heq))
          dsimp only [valLit]
          split_ifs <;> intro h <;> first | exact hq h | exact hq (neg_inj.mp h) | linarith
        have hnae' : ¬((0 < valLit a ↔ 0 < valLit b) ∧ (0 < valLit b ↔ 0 < valLit d)) := by
          rw [hval_pos_iff, hval_pos_iff, hval_pos_iff]
          rintro ⟨h1, h2⟩
          exact hnae ⟨Bool.eq_iff_iff.mpr h1, Bool.eq_iff_iff.mpr h2⟩
        have hok := betwClauseU_ok (hval_ne0 a) (hval_ne0 b) (hval_ne0 d) hval_ab hnae'
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · refine ⟨rfl, ?_⟩
          change (σ (litIdx a) < σ (2 * j + 3) ∧ σ (2 * j + 3) < σ (litIdx b)) ∨
            (σ (litIdx b) < σ (2 * j + 3) ∧ σ (2 * j + 3) < σ (litIdx a))
          rw [hσlit, hσlit, hσu]; dsimp only [uVal]; rw [hget]; exact hok.1
        · rw [List.mem_singleton.mp hmem']
          refine ⟨rfl, ?_⟩
          change (σ (2 * j + 3) < σ 0 ∧ σ 0 < σ (litIdx d)) ∨
            (σ (litIdx d) < σ 0 ∧ σ 0 < σ (2 * j + 3))
          rw [hσ0, hσlit, hσu]; dsimp only [uVal]; rw [hget]; exact hok.2
  · rintro ⟨hex, _, σ, hσ⟩
    refine ⟨hex, ?_⟩
    let τ : ℕ → Bool := fun v => decide (σ 0 < σ (4 * v + 4))
    have hlit_pos : ∀ l : Literal ℕ, l.1 ∈ φ.vars →
        (l.eval τ = true → σ 0 < σ (litIdx l)) ∧ (l.eval τ = false → σ (litIdx l) < σ 0) := by
      intro ⟨v, pol⟩ hv
      have hc := hσ ⟨.rel 3 .betw, [4 * v + 4, 0, 4 * v + 6]⟩
        (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
      obtain ⟨_, hbetw⟩ := hc
      change (σ (4 * v + 4) < σ 0 ∧ σ 0 < σ (4 * v + 6)) ∨
        (σ (4 * v + 6) < σ 0 ∧ σ 0 < σ (4 * v + 4)) at hbetw
      rcases hbetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have htv : τ v = false := by simp [τ, h1.not_gt]
        cases pol <;> simp [litIdx, Literal.eval, htv, h1, h2]
      · have htv : τ v = true := by simp [τ, h2]
        cases pol <;> simp [litIdx, Literal.eval, htv, h1, h2]
    refine ⟨τ, (evalNAE_exactThree_iff τ φ hex).mpr fun cl hcl => ?_⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hcl
    have hcj : (cl, j) ∈ φ.zipIdx :=
      (List.mem_zipIdx_iff_getElem? (l := φ)).mpr (by rw [List.getElem?_eq_getElem hj, hget])
    have hc1 := hσ ⟨.rel 3 .betw,
        [litIdx (cl.getD 0 (0, false)), 2 * j + 3, litIdx (cl.getD 1 (0, false))]⟩
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(cl, j), hcj, List.mem_cons_self⟩))
    have hc2 := hσ ⟨.rel 3 .betw, [2 * j + 3, 0, litIdx (cl.getD 2 (0, false))]⟩
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(cl, j), hcj, by simp⟩))
    obtain ⟨_, hb1⟩ := hc1
    obtain ⟨_, hb2⟩ := hc2
    obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex cl hcl)
    have haV : a.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, a.2, by simp⟩
    have hbV : b.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, b.2, by simp⟩
    have hdV : d.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, d.2, by simp⟩
    change (σ (litIdx a) < σ (2 * j + 3) ∧ σ (2 * j + 3) < σ (litIdx b)) ∨
      (σ (litIdx b) < σ (2 * j + 3) ∧ σ (2 * j + 3) < σ (litIdx a)) at hb1
    change (σ (2 * j + 3) < σ 0 ∧ σ 0 < σ (litIdx d)) ∨
      (σ (litIdx d) < σ 0 ∧ σ 0 < σ (2 * j + 3)) at hb2
    simp only [List.getD]
    rintro ⟨h01, h12⟩
    cases ha' : a.eval τ
    · have ha_lt := (hlit_pos a haV).2 ha'
      have hb_lt := (hlit_pos b hbV).2 (h01.symm.trans ha')
      have hd_lt := (hlit_pos d hdV).2 (h12.symm.trans (h01.symm.trans ha'))
      rcases hb1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have ha_gt := (hlit_pos a haV).1 ha'
      have hb_gt := (hlit_pos b hbV).1 (h01.symm.trans ha')
      have hd_gt := (hlit_pos d hdV).1 (h12.symm.trans (h01.symm.trans ha'))
      rcases hb1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Any finite-signature structure on `ℚ` that pp-defines `relBetw` has an `NPHard` CSP. -/
theorem npHard_of_ppDef_relBetw {L : Language.{0, 0}} [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool) (hdef : IsPPDefinable L ℚ relBetw) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) :=
  npHard_betwLang.trans (polyTimeReducible_of_ppDef encBetwAtom enc fun k r => by
    cases r
    obtain ⟨φ, hφ⟩ := hdef
    exact ⟨φ, fun x => by change x ∈ relBetw ↔ _; rw [hφ]; rfl⟩)

private inductive SepRel : ℕ → Type where
  | sep : SepRel 4
  deriving DecidableEq

private abbrev SepLang : Language.{0, 0} :=
  ⟨fun _ => Empty, SepRel⟩

private instance : SepLang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym SepLang) := by
  let f : AtomSym SepLang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .sep => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum => cases b with | falsum => rfl | eq => simp [f] at h | rel _ r => cases r; simp [f] at h
  | eq => cases b with | falsum => simp [f] at h | eq => rfl | rel _ r => cases r; simp [f] at h
  | rel _ r1 =>
    cases r1
    cases b with | falsum => simp [f] at h | eq => simp [f] at h | rel _ r2 => cases r2; rfl

private noncomputable instance sepStruct : SepLang.Structure ℚ where
  funMap fn := isEmptyElim fn
  RelMap | .sep, x => x ∈ relSep

private noncomputable def encSepAtom : AtomSym SepLang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true] | .rel _ .sep => [false, false], fun a b h => by
    cases a with
    | falsum => cases b with | falsum => rfl | eq => simp at h | rel _ r => cases r; simp at h
    | eq => cases b with | falsum => simp at h | eq => rfl | rel _ r => cases r; simp at h
    | rel _ r1 =>
      cases r1
      cases b with | falsum => simp at h | eq => simp at h | rel _ r2 => cases r2; rfl⟩

/-- Any finite-signature structure on `ℚ` that pp-defines `relSep` has an `NPHard` CSP. -/
theorem npHard_of_ppDef_relSep {L : Language.{0, 0}} [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool) (hdef : IsPPDefinable L ℚ relSep) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
  let compile (F : CSP (AtomSym BetwLang) ℕ) : CSP (AtomSym SepLang) ℕ :=
    let w := maxVar F + 1
    F.map fun c =>
      match c.rel with
      | .falsum => ⟨.falsum, []⟩
      | .eq => ⟨.eq, c.scope⟩
      | .rel _ .betw =>
        ⟨.rel 4 .sep, [c.scope.getD 0 0, c.scope.getD 2 0, c.scope.getD 1 0, w]⟩
  have hcomp_poly : ComputableInPolyTime compile (encCSP encBetwAtom encNat)
      (encCSP encSepAtom encNat) := by
    let encB := encCSP encBetwAtom encNat
    let encC := encConstraint encBetwAtom encNat
    unfold encCSP
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encList encC)) ?_
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encB encC)
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encB encC)
    have hw := ComputableInPolyTime.binary_add'
      ((computableInPolyTime_maxVar encBetwAtom).comp (ComputableInPolyTime.fst encB encC))
      (ComputableInPolyTime.const 1)
    have hget (i : ℕ) := ComputableInPolyTime.listGetDWithInput hsc
      (ComputableInPolyTime.const i) 0
    have hfin := ComputableInPolyTime.finite_cases (output := encConstraint encSepAtom encNat) htag
      (branch := fun (s : AtomSym BetwLang)
        (p : CSP (AtomSym BetwLang) ℕ × Constraint (AtomSym BetwLang) ℕ) =>
        (match s with
        | .falsum => ⟨.falsum, []⟩
        | .eq => ⟨.eq, p.2.scope⟩
        | .rel _ .betw => ⟨.rel 4 .sep, [p.2.scope.getD 0 0, p.2.scope.getD 2 0,
            p.2.scope.getD 1 0, maxVar p.1 + 1]⟩ : Constraint (AtomSym SepLang) ℕ))
      (fun s => by
        cases s with
        | falsum =>
          exact ComputableInPolyTime.const (encOut := encConstraint encSepAtom encNat)
            ⟨.falsum, []⟩
        | eq => exact computableInPolyTime_mkC encSepAtom .eq hsc
        | rel _ r =>
          cases r
          exact computableInPolyTime_mkC encSepAtom (.rel 4 .sep)
            (computableInPolyTime_list4 (hget 0) (hget 2) (hget 1) hw))
    exact hfin.of_enc_eq fun _ => rfl
  let reject : CSP (AtomSym SepLang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP SepLang ℚ := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hred : PolyTimeReducible (encCSP encBetwAtom encNat) (encCSP encSepAtom encNat)
      (StructureCSP BetwLang ℚ) (StructureCSP SepLang ℚ) := by
    refine PolyTimeReducible.of_guard reject
      (CSP.computableInPolyTime_validArity encBetwAtom atomArity) hcomp_poly hrej fun F => ?_
    rw [CSP.validArity_eq_true_iff]
    constructor
    · rintro ⟨hWF, σ, hσ⟩
      refine ⟨hWF, ?_, ?_⟩
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        cases hr : c₀.rel with
        | falsum => rfl
        | eq => simpa [hr] using hWF c₀ hc₀
        | rel _ r => cases r; rfl
      · let S : Finset ℚ := F.vars.toFinset.image σ
        let W : ℚ := if h : S.Nonempty then S.max' h + 1 else 1
        have hltW : ∀ v ∈ F.vars, σ v < W := fun v hv => by
          have hmem : σ v ∈ S := Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hv)
          have hne : S.Nonempty := ⟨σ v, hmem⟩
          simp only [W, hne, ↓reduceDIte]
          linarith [Finset.le_max' S (σ v) hmem]
        let σ' : ℕ → ℚ := fun v => if v = maxVar F + 1 then W else σ v
        refine ⟨σ', fun c hc => ?_⟩
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hsat := hσ c₀ hc₀
        cases hr : c₀.rel with
        | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
        | eq =>
          obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
          refine ⟨hlen, ?_⟩
          have h0 : c₀.scope[0]'(by omega) ≠ maxVar F + 1 :=
            ne_of_lt (lt_maxVar_add_one hc₀ (List.getElem_mem _))
          have h1 : c₀.scope[1]'(by omega) ≠ maxVar F + 1 :=
            ne_of_lt (lt_maxVar_add_one hc₀ (List.getElem_mem _))
          simp [σ', h0, h1, heq]
        | rel _ r =>
          cases r
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          refine ⟨rfl, ?_⟩
          have h0 : 0 < c₀.scope.length := by omega
          have h1 : 1 < c₀.scope.length := by omega
          have h2 : 2 < c₀.scope.length := by omega
          have hv0 : c₀.scope[0]'h0 ∈ F.vars :=
            List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem h0⟩
          have hv1 : c₀.scope[1]'h1 ∈ F.vars :=
            List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem h1⟩
          have hv2 : c₀.scope[2]'h2 ∈ F.vars :=
            List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem h2⟩
          have hn0 := ne_of_lt (lt_maxVar_add_one hc₀ (List.getElem_mem h0))
          have hn1 := ne_of_lt (lt_maxVar_add_one hc₀ (List.getElem_mem h1))
          have hn2 := ne_of_lt (lt_maxVar_add_one hc₀ (List.getElem_mem h2))
          have hget0 : c₀.scope.getD 0 0 = c₀.scope[0]'h0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
          have hget1 : c₀.scope.getD 1 0 = c₀.scope[1]'h1 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
          have hget2 : c₀.scope.getD 2 0 = c₀.scope[2]'h2 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
          have hvec : (fun i : Fin 4 =>
              σ' ([c₀.scope.getD 0 0, c₀.scope.getD 2 0, c₀.scope.getD 1 0,
                maxVar F + 1][i.1]'i.2)) =
              ![σ (c₀.scope[0]'h0), σ (c₀.scope[2]'h2), σ (c₀.scope[1]'h1), W] := by
            ext i
            fin_cases i
            · dsimp; rw [hget0]; simp [σ', hn0]
            · dsimp; rw [hget2]; simp [σ', hn2]
            · dsimp; rw [hget1]; simp [σ', hn1]
            · simp [σ']
          change _ ∈ relSep
          rw [hvec]
          rcases hrel with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hb, hltW _ hv2⟩
          · exact Or.inr (Or.inl ⟨ha, hb, hltW _ hv0⟩)
    · rintro ⟨hWF, _, σ, hσ⟩
      refine ⟨hWF, fun v => cycShift (σ (maxVar F + 1)) (σ v), fun c hc => ?_⟩
      have hc' := hσ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      cases hr : c.rel with
      | falsum =>
        simp only [hr] at hc'; exact False.elim hc'
      | eq =>
        simp only [hr] at hc'
        obtain ⟨hlen, heq⟩ := hc'
        rw [constraintHolds_of_rel_eq hr]
        exact ⟨hlen, congrArg _ heq⟩
      | rel _ r =>
        cases r
        simp only [hr] at hc'
        obtain ⟨_, hsep⟩ := hc'
        have hlen : c.scope.length = 3 := by simpa [hr] using hWF c hc
        have h0 : 0 < c.scope.length := by omega
        have h1 : 1 < c.scope.length := by omega
        have h2 : 2 < c.scope.length := by omega
        have hget0 : c.scope.getD 0 0 = c.scope[0]'h0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
        have hget1 : c.scope.getD 1 0 = c.scope[1]'h1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        have hget2 : c.scope.getD 2 0 = c.scope[2]'h2 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rw [constraintHolds_of_rel_rel hr]
        refine ⟨hlen, ?_⟩
        have hsep' : ![σ (c.scope[0]'h0), σ (c.scope[2]'h2), σ (c.scope[1]'h1),
            σ (maxVar F + 1)] ∈ relSep := by
          have heq : (fun i : Fin 4 => σ ([c.scope.getD 0 0, c.scope.getD 2 0, c.scope.getD 1 0,
              maxVar F + 1][i.1]'i.2)) = ![σ (c.scope[0]'h0), σ (c.scope[2]'h2), σ (c.scope[1]'h1),
              σ (maxVar F + 1)] := by
            ext i
            fin_cases i
            · dsimp; rw [hget0]
            · dsimp; rw [hget2]
            · dsimp; rw [hget1]
            · rfl
          exact (congrArg (· ∈ relSep) heq).mp hsep
        have hbetw := cycShift_relBetw_of_relSep hsep'
        have heq2 : ![cycShift (σ (maxVar F + 1)) (σ (c.scope[0]'h0)),
            cycShift (σ (maxVar F + 1)) (σ (c.scope[1]'h1)),
            cycShift (σ (maxVar F + 1)) (σ (c.scope[2]'h2))] =
            (fun i : Fin 3 => cycShift (σ (maxVar F + 1)) (σ (c.scope[i.1]'(by omega)))) := by
          ext i; fin_cases i <;> rfl
        change _ ∈ relBetw
        exact (congrArg (· ∈ relBetw) heq2).mp hbetw
  exact npHard_betwLang.trans (hred.trans (polyTimeReducible_of_ppDef encSepAtom enc fun k r => by
    cases r
    obtain ⟨φ, hφ⟩ := hdef
    exact ⟨φ, fun x => by change x ∈ relSep ↔ _; rw [hφ]; rfl⟩))

private inductive CyclRel : ℕ → Type where
  | cycl : CyclRel 3
  deriving DecidableEq

private abbrev CyclLang : Language.{0, 0} :=
  ⟨fun _ => Empty, CyclRel⟩

private instance : CyclLang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym CyclLang) := by
  let f : AtomSym CyclLang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .cycl => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum => cases b with | falsum => rfl | eq => simp [f] at h | rel _ r => cases r; simp [f] at h
  | eq => cases b with | falsum => simp [f] at h | eq => rfl | rel _ r => cases r; simp [f] at h
  | rel _ r1 =>
    cases r1
    cases b with | falsum => simp [f] at h | eq => simp [f] at h | rel _ r2 => cases r2; rfl

private noncomputable instance cyclStruct : CyclLang.Structure ℚ where
  funMap fn := isEmptyElim fn
  RelMap | .cycl, x => x ∈ relCycl

private noncomputable def encCyclAtom : AtomSym CyclLang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true] | .rel _ .cycl => [false, false], fun a b h => by
    cases a with
    | falsum => cases b with | falsum => rfl | eq => simp at h | rel _ r => cases r; simp at h
    | eq => cases b with | falsum => simp at h | eq => rfl | rel _ r => cases r; simp at h
    | rel _ r1 =>
      cases r1
      cases b with | falsum => simp at h | eq => simp at h | rel _ r2 => cases r2; rfl⟩

private inductive LtCyclRel : ℕ → Type where
  | lt : LtCyclRel 2
  | cycl : LtCyclRel 3
  deriving DecidableEq

private abbrev LtCyclLang : Language.{0, 0} :=
  ⟨fun _ => Empty, LtCyclRel⟩

private instance : LtCyclLang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym LtCyclLang) := by
  let f : AtomSym LtCyclLang → Fin 4
    | .falsum => 0 | .eq => 1 | .rel _ .lt => 2 | .rel _ .cycl => 3
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl | eq => simp [f] at h | rel _ r => cases r <;> simp [f] at h
  | eq =>
    cases b with
    | falsum => simp [f] at h | eq => rfl | rel _ r => cases r <;> simp [f] at h
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at h
    | eq => simp [f] at h
    | rel _ r2 => cases r2 <;> first | rfl | simp [f] at h

private noncomputable instance ltCyclStruct : LtCyclLang.Structure ℚ where
  funMap fn := isEmptyElim fn
  RelMap
    | .lt, x => x ∈ relLt
    | .cycl, x => x ∈ relCycl

private noncomputable def encLtCyclAtom : AtomSym LtCyclLang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true]
    | .rel _ .lt => [false, false] | .rel _ .cycl => [false, true], fun a b h => by
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl | eq => simp at h | rel _ r => cases r <;> simp at h
    | eq =>
      cases b with
      | falsum => simp at h | eq => rfl | rel _ r => cases r <;> simp at h
    | rel _ r1 =>
      cases r1 <;> cases b with
      | falsum => simp at h
      | eq => simp at h
      | rel _ r2 => cases r2 <;> first | rfl | simp at h⟩

private theorem not_isPolymorphism_relCycl_four :
    ¬IsPolymorphism opPp relCycl ∧ ¬IsPolymorphism (dualOp opPp) relCycl ∧
    ¬IsPolymorphism opLl relCycl ∧ ¬IsPolymorphism (dualOp opLl) relCycl := by
  have h1 : (![-2, 1, 2] : Fin 3 → ℚ) ∈ relCycl := by left; norm_num
  have h2 : (![-1, 0, -2] : Fin 3 → ℚ) ∈ relCycl := by right; right; norm_num
  have h3 : (![-2, -1, 0] : Fin 3 → ℚ) ∈ relCycl := by left; norm_num
  have h4 : (![0, -2, -1] : Fin 3 → ℚ) ∈ relCycl := by right; left; norm_num
  have hcol10 : (fun j : Fin 2 => ![ ![(-2 : ℚ), 1, 2], ![-1, 0, -2] ] j 0) = ![-2, -1] := by
    ext j; fin_cases j <;> rfl
  have hcol11 : (fun j : Fin 2 => ![ ![(-2 : ℚ), 1, 2], ![-1, 0, -2] ] j 1) = ![1, 0] := by
    ext j; fin_cases j <;> rfl
  have hcol12 : (fun j : Fin 2 => ![ ![(-2 : ℚ), 1, 2], ![-1, 0, -2] ] j 2) = ![2, -2] := by
    ext j; fin_cases j <;> rfl
  have hcol20 : (fun j : Fin 2 => ![ ![(-2 : ℚ), -1, 0], ![0, -2, -1] ] j 0) = ![-2, 0] := by
    ext j; fin_cases j <;> rfl
  have hcol21 : (fun j : Fin 2 => ![ ![(-2 : ℚ), -1, 0], ![0, -2, -1] ] j 1) = ![-1, -2] := by
    ext j; fin_cases j <;> rfl
  have hcol22 : (fun j : Fin 2 => ![ ![(-2 : ℚ), -1, 0], ![0, -2, -1] ] j 2) = ![0, -1] := by
    ext j; fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hr := h ![ ![-2, 1, 2], ![-1, 0, -2] ] (fun j => by fin_cases j <;> assumption)
    have hvec : (fun i : Fin 3 => opPp (fun j => ![ ![-2, 1, 2], ![-1, 0, -2] ] j i)) =
        ![opPp ![-2, -1], opPp ![1, 0], opPp ![2, -2] ] := by
      ext i; fin_cases i
      · exact congrArg opPp hcol10
      · exact congrArg opPp hcol11
      · exact congrArg opPp hcol12
    rw [hvec] at hr
    have hlt01 : opPp ![-2, -1] < opPp ![1, 0] := by rw [opPp_lt_iff]; left; norm_num
    have hlt21 : opPp ![2, -2] < opPp ![1, 0] := by rw [opPp_lt_iff]; right; norm_num
    have hlt02 : opPp ![-2, -1] < opPp ![2, -2] := by rw [opPp_lt_iff]; left; norm_num
    rcases hr with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h' h'' <;>
      linarith
  · intro h
    have hr := h ![ ![-2, -1, 0], ![0, -2, -1] ] (fun j => by fin_cases j <;> assumption)
    have hvec : (fun i : Fin 3 => dualOp opPp (fun j => ![ ![-2, -1, 0], ![0, -2, -1] ] j i)) =
        ![dualOp opPp ![-2, 0], dualOp opPp ![-1, -2], dualOp opPp ![0, -1] ] := by
      ext i; fin_cases i
      · exact congrArg (dualOp opPp) hcol20
      · exact congrArg (dualOp opPp) hcol21
      · exact congrArg (dualOp opPp) hcol22
    rw [hvec] at hr
    have hlt01 : opPp ![0, 1] < opPp ![2, 0] := by rw [opPp_lt_iff]; left; norm_num
    have hlt20 : opPp ![2, 0] < opPp ![1, 2] := by rw [opPp_lt_iff]; right; norm_num
    have d0 : dualOp opPp ![-2, 0] = -opPp ![2, 0] := by
      simp only [dualOp_eq]; congr 2; ext j; fin_cases j <;> norm_num
    have d1 : dualOp opPp ![-1, -2] = -opPp ![1, 2] := by
      simp only [dualOp_eq]; congr 2; ext j; fin_cases j <;> norm_num
    have d2 : dualOp opPp ![0, -1] = -opPp ![0, 1] := by
      simp only [dualOp_eq]; congr 2; ext j; fin_cases j <;> norm_num
    rw [d0, d1, d2] at hr
    rcases hr with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h' h'' <;>
      linarith
  · intro h
    have hr := h ![ ![-2, 1, 2], ![-1, 0, -2] ] (fun j => by fin_cases j <;> assumption)
    have hvec : (fun i : Fin 3 => opLl (fun j => ![ ![-2, 1, 2], ![-1, 0, -2] ] j i)) =
        ![opLl ![-2, -1], opLl ![1, 0], opLl ![2, -2] ] := by
      ext i; fin_cases i
      · exact congrArg opLl hcol10
      · exact congrArg opLl hcol11
      · exact congrArg opLl hcol12
    rw [hvec] at hr
    have hlt02 : opLl ![-2, -1] < opLl ![2, -2] := by
      rw [opLl_lt_iff, llStrictOrder_iff]; left; norm_num
    have hlt21 : opLl ![2, -2] < opLl ![1, 0] := by
      rw [opLl_lt_iff, llStrictOrder_iff]; right; right; left; norm_num
    rcases hr with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h' h'' <;>
      linarith
  · intro h
    have hr := h ![ ![-2, -1, 0], ![0, -2, -1] ] (fun j => by fin_cases j <;> assumption)
    have hvec : (fun i : Fin 3 => dualOp opLl (fun j => ![ ![-2, -1, 0], ![0, -2, -1] ] j i)) =
        ![dualOp opLl ![-2, 0], dualOp opLl ![-1, -2], dualOp opLl ![0, -1] ] := by
      ext i; fin_cases i
      · exact congrArg (dualOp opLl) hcol20
      · exact congrArg (dualOp opLl) hcol21
      · exact congrArg (dualOp opLl) hcol22
    rw [hvec] at hr
    have hlt02 : opLl ![0, 1] < opLl ![2, 0] := by
      rw [opLl_lt_iff, llStrictOrder_iff]; left; norm_num
    have hlt21 : opLl ![2, 0] < opLl ![1, 2] := by
      rw [opLl_lt_iff, llStrictOrder_iff]; right; right; left; norm_num
    have d0 : dualOp opLl ![-2, 0] = -opLl ![2, 0] := by
      simp only [dualOp_eq]; congr 2; ext j; fin_cases j <;> norm_num
    have d1 : dualOp opLl ![-1, -2] = -opLl ![1, 2] := by
      simp only [dualOp_eq]; congr 2; ext j; fin_cases j <;> norm_num
    have d2 : dualOp opLl ![0, -1] = -opLl ![0, 1] := by
      simp only [dualOp_eq]; congr 2; ext j; fin_cases j <;> norm_num
    rw [d0, d1, d2] at hr
    rcases hr with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h' h'' <;>
      linarith

/-- Any finite-signature structure on `ℚ` that pp-defines `relCycl` has an `NPHard` CSP. -/
theorem npHard_of_ppDef_relCycl {L : Language.{0, 0}} [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool) (hdef : IsPPDefinable L ℚ relCycl) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
  have htempLC : IsTemporalStructure LtCyclLang :=
    ⟨fun {k} r => by
      cases r with
      | lt => exact isTemporalRelation_relLt
      | cycl => exact isTemporalRelation_relCycl⟩
  have hlt_pp : IsPPDefinable LtCyclLang ℚ relLt :=
    ⟨⟨0, [PPAtom.rel LtCyclRel.lt (fun i => Sum.inl i)]⟩, by
      ext x
      constructor
      · intro hx; exact ⟨Fin.elim0, fun a ha => by rw [List.mem_singleton.mp ha]; exact hx⟩
      · rintro ⟨_, h⟩; exact h _ List.mem_cons_self⟩
  have hfour := not_isPolymorphism_relCycl_four
  have hbetw_pp : IsPPDefinable LtCyclLang ℚ relBetw :=
    lt_not_pp_not_ll_implies_ppDef_betw LtCyclLang hlt_pp
      (fun h => hfour.1 ((isStructurePolymorphism_iff_forall_rel.mp h) LtCyclRel.cycl))
      (fun h => hfour.2.1 ((isStructurePolymorphism_iff_forall_rel.mp h) LtCyclRel.cycl))
      (fun h => hfour.2.2.1 ((isStructurePolymorphism_iff_forall_rel.mp h) LtCyclRel.cycl))
      (fun h => hfour.2.2.2 ((isStructurePolymorphism_iff_forall_rel.mp h) LtCyclRel.cycl))
  have hLC_hard : NPHard (encCSP encLtCyclAtom encNat) (StructureCSP LtCyclLang ℚ) :=
    npHard_of_ppDef_relBetw encLtCyclAtom hbetw_pp
  let compile (F : CSP (AtomSym LtCyclLang) ℕ) : CSP (AtomSym CyclLang) ℕ :=
    let c0 := maxVar F + 1
    let ctop := maxVar F + 2
    (F.map fun c =>
      match c.rel with
      | .falsum => ⟨.falsum, []⟩
      | .eq => ⟨.eq, c.scope⟩
      | .rel _ .lt => ⟨.rel 3 .cycl, [c0, c.scope.getD 0 0, c.scope.getD 1 0]⟩
      | .rel _ .cycl => ⟨.rel 3 .cycl, c.scope⟩) ++
    (F.vars.map fun v => ⟨.rel 3 .cycl, [c0, v, ctop]⟩)
  have hcomp_poly : ComputableInPolyTime compile (encCSP encLtCyclAtom encNat)
      (encCSP encCyclAtom encNat) := by
    let encLC := encCSP encLtCyclAtom encNat
    let encC := encConstraint encLtCyclAtom encNat
    unfold encCSP
    have hpart1 : ComputableInPolyTime
        (fun F : CSP (AtomSym LtCyclLang) ℕ =>
          F.map fun c =>
            (match c.rel with
            | .falsum => ⟨.falsum, []⟩
            | .eq => ⟨.eq, c.scope⟩
            | .rel _ .lt => ⟨.rel 3 .cycl, [maxVar F + 1, c.scope.getD 0 0, c.scope.getD 1 0]⟩
            | .rel _ .cycl => ⟨.rel 3 .cycl, c.scope⟩ : Constraint (AtomSym CyclLang) ℕ))
        encLC (encList (encConstraint encCyclAtom encNat)) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encList encC)) ?_
      have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encLC encC)
      have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encLC encC)
      have hc0 := ComputableInPolyTime.binary_add'
        ((computableInPolyTime_maxVar encLtCyclAtom).comp (ComputableInPolyTime.fst encLC encC))
        (ComputableInPolyTime.const 1)
      have hget (i : ℕ) := ComputableInPolyTime.listGetDWithInput hsc
        (ComputableInPolyTime.const i) 0
      have hfin := ComputableInPolyTime.finite_cases (output := encConstraint encCyclAtom encNat)
        htag (branch := fun (s : AtomSym LtCyclLang)
          (p : CSP (AtomSym LtCyclLang) ℕ × Constraint (AtomSym LtCyclLang) ℕ) =>
          (match s with
          | .falsum => ⟨.falsum, []⟩
          | .eq => ⟨.eq, p.2.scope⟩
          | .rel _ .lt => ⟨.rel 3 .cycl, [maxVar p.1 + 1, p.2.scope.getD 0 0,
              p.2.scope.getD 1 0]⟩
          | .rel _ .cycl => ⟨.rel 3 .cycl, p.2.scope⟩ : Constraint (AtomSym CyclLang) ℕ))
        (fun s => by
          cases s with
          | falsum =>
            exact ComputableInPolyTime.const (encOut := encConstraint encCyclAtom encNat)
              ⟨.falsum, []⟩
          | eq => exact computableInPolyTime_mkC encCyclAtom .eq hsc
          | rel _ r =>
            cases r with
            | lt =>
              exact computableInPolyTime_mkC encCyclAtom (.rel 3 .cycl)
                (computableInPolyTime_list3 hc0 (hget 0) (hget 1))
            | cycl => exact computableInPolyTime_mkC encCyclAtom (.rel 3 .cycl) hsc)
      exact hfin.of_enc_eq fun _ => rfl
    have hpart2 : ComputableInPolyTime
        (fun F : CSP (AtomSym LtCyclLang) ℕ =>
          F.vars.map fun v =>
            (⟨.rel 3 .cycl, [maxVar F + 1, v, maxVar F + 2]⟩ : Constraint (AtomSym CyclLang) ℕ))
        encLC (encList (encConstraint encCyclAtom encNat)) := by
      refine ComputableInPolyTime.mapWithInput (computableInPolyTime_cspVars encLtCyclAtom) ?_
      have hmv := (computableInPolyTime_maxVar encLtCyclAtom).comp
        (ComputableInPolyTime.fst encLC encNat)
      have hv := ComputableInPolyTime.snd encLC encNat
      exact computableInPolyTime_mkC encCyclAtom (.rel 3 .cycl)
        (computableInPolyTime_list3
          (ComputableInPolyTime.binary_add' hmv (ComputableInPolyTime.const 1))
          hv
          (ComputableInPolyTime.binary_add' hmv (ComputableInPolyTime.const 2)))
    exact ComputableInPolyTime.listAppend' hpart1 hpart2
  let reject : CSP (AtomSym CyclLang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP CyclLang ℚ := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hred : PolyTimeReducible (encCSP encLtCyclAtom encNat) (encCSP encCyclAtom encNat)
      (StructureCSP LtCyclLang ℚ) (StructureCSP CyclLang ℚ) := by
    refine PolyTimeReducible.of_guard reject
      (CSP.computableInPolyTime_validArity encLtCyclAtom atomArity) hcomp_poly hrej fun F => ?_
    rw [CSP.validArity_eq_true_iff]
    constructor
    · rintro ⟨hWF, σ, hσ⟩
      refine ⟨hWF, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
          cases hr : c₀.rel with
          | falsum => rfl
          | eq => simpa [hr] using hWF c₀ hc₀
          | rel _ r =>
            cases r with
            | lt => rfl
            | cycl =>
              have h3 : c₀.scope.length = 3 := by simpa [hr] using hWF c₀ hc₀
              exact h3
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
      · let S : Finset ℚ := F.vars.toFinset.image σ
        let lo : ℚ := if h : S.Nonempty then S.min' h - 1 else -1
        let hi : ℚ := if h : S.Nonempty then S.max' h + 1 else 1
        have hbounds : ∀ v ∈ F.vars, lo < σ v ∧ σ v < hi := fun v hv => by
          have hmem : σ v ∈ S := Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hv)
          have hne : S.Nonempty := ⟨σ v, hmem⟩
          simp only [lo, hi, hne, ↓reduceDIte]
          exact ⟨by linarith [Finset.min'_le S (σ v) hmem],
            by linarith [Finset.le_max' S (σ v) hmem]⟩
        let σ' : ℕ → ℚ := fun v =>
          if v = maxVar F + 1 then lo else if v = maxVar F + 2 then hi else σ v
        have hσ'_var : ∀ v ∈ F.vars, σ' v = σ v := fun v hv => by
          obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
          have hlt := lt_maxVar_add_one hc hvc
          have h1 : v ≠ maxVar F + 1 := by omega
          have h2 : v ≠ maxVar F + 2 := by omega
          simp [σ', h1, h2]
        refine ⟨σ', fun c hc => ?_⟩
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
          have hsat := hσ c₀ hc₀
          cases hr : c₀.rel with
          | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
          | eq =>
            obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
            refine ⟨hlen, ?_⟩
            have hv0 : c₀.scope[0]'(by omega) ∈ F.vars :=
              List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem _⟩
            have hv1 : c₀.scope[1]'(by omega) ∈ F.vars :=
              List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem _⟩
            rw [hσ'_var _ hv0, hσ'_var _ hv1]; exact heq
          | rel _ r =>
            cases r with
            | lt =>
              obtain ⟨hlen, hlt⟩ := (constraintHolds_of_rel_rel hr).mp hsat
              refine ⟨rfl, ?_⟩
              have h0 : 0 < c₀.scope.length := by omega
              have h1 : 1 < c₀.scope.length := by omega
              have hv0 : c₀.scope[0]'h0 ∈ F.vars :=
                List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem h0⟩
              have hv1 : c₀.scope[1]'h1 ∈ F.vars :=
                List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem h1⟩
              have hget0 : c₀.scope.getD 0 0 = c₀.scope[0]'h0 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
              have hget1 : c₀.scope.getD 1 0 = c₀.scope[1]'h1 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
              have hvec : (fun i : Fin 3 =>
                  σ' ([maxVar F + 1, c₀.scope.getD 0 0, c₀.scope.getD 1 0][i.1]'i.2)) =
                  ![lo, σ (c₀.scope[0]'h0), σ (c₀.scope[1]'h1)] := by
                ext i
                fin_cases i
                · simp [σ']
                · dsimp; rw [hget0, hσ'_var _ hv0]
                · dsimp; rw [hget1, hσ'_var _ hv1]
              change _ ∈ relCycl
              rw [hvec]
              left
              exact ⟨(hbounds _ hv0).1, hlt⟩
            | cycl =>
              obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
              refine ⟨hlen, ?_⟩
              have heq : (fun i : Fin 3 => σ (c₀.scope[i.1]'(by omega))) =
                  (fun i : Fin 3 => σ' (c₀.scope[i.1]'(by omega))) := by
                ext i
                exact (hσ'_var _ (List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem _⟩)).symm
              change _ ∈ relCycl
              exact (congrArg (· ∈ relCycl) heq).mp hrel
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
          refine ⟨rfl, ?_⟩
          have hvec : (fun i : Fin 3 => σ' ([maxVar F + 1, v, maxVar F + 2][i.1]'i.2)) =
              ![lo, σ v, hi] := by
            ext i
            fin_cases i
            · simp [σ']
            · simp [hσ'_var v hv]
            · simp [σ']
          change _ ∈ relCycl
          rw [hvec]
          left
          exact ⟨(hbounds v hv).1, (hbounds v hv).2⟩
    · rintro ⟨hWF, _, σ, hσ⟩
      have hne_c0 : ∀ v ∈ F.vars, σ v ≠ σ (maxVar F + 1) := fun v hv => by
        have hc := hσ _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
        obtain ⟨_, hcyc⟩ := hc
        change (σ (maxVar F + 1) < σ v ∧ σ v < σ (maxVar F + 2)) ∨
          (σ v < σ (maxVar F + 2) ∧ σ (maxVar F + 2) < σ (maxVar F + 1)) ∨
          (σ (maxVar F + 2) < σ (maxVar F + 1) ∧ σ (maxVar F + 1) < σ v) at hcyc
        rcases hcyc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      refine ⟨hWF, fun v => cycShift (σ (maxVar F + 1)) (σ v), fun c hc => ?_⟩
      have hc' := hσ _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      cases hr : c.rel with
      | falsum => simp only [hr] at hc'; exact False.elim hc'
      | eq =>
        simp only [hr] at hc'
        obtain ⟨hlen, heq⟩ := hc'
        rw [constraintHolds_of_rel_eq hr]
        exact ⟨hlen, congrArg _ heq⟩
      | rel _ r =>
        cases r with
        | lt =>
          simp only [hr] at hc'
          obtain ⟨_, hcyc⟩ := hc'
          have hlen : c.scope.length = 2 := by simpa [hr] using hWF c hc
          have h0 : 0 < c.scope.length := by omega
          have h1 : 1 < c.scope.length := by omega
          have hv0 : c.scope[0]'h0 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h0⟩
          have hv1 : c.scope[1]'h1 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h1⟩
          have hget0 : c.scope.getD 0 0 = c.scope[0]'h0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
          have hget1 : c.scope.getD 1 0 = c.scope[1]'h1 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
          rw [constraintHolds_of_rel_rel hr]
          refine ⟨hlen, ?_⟩
          change cycShift (σ (maxVar F + 1)) (σ (c.scope[0]'h0)) <
            cycShift (σ (maxVar F + 1)) (σ (c.scope[1]'h1))
          rw [cycShift_lt_iff (hne_c0 _ hv0) (hne_c0 _ hv1)]
          change (σ (maxVar F + 1) < σ (c.scope.getD 0 0) ∧
              σ (c.scope.getD 0 0) < σ (c.scope.getD 1 0)) ∨
            (σ (c.scope.getD 0 0) < σ (c.scope.getD 1 0) ∧
              σ (c.scope.getD 1 0) < σ (maxVar F + 1)) ∨
            (σ (c.scope.getD 1 0) < σ (maxVar F + 1) ∧
              σ (maxVar F + 1) < σ (c.scope.getD 0 0)) at hcyc
          rwa [hget0, hget1] at hcyc
        | cycl =>
          simp only [hr] at hc'
          obtain ⟨hlen, hcyc⟩ := hc'
          have hlen3 : c.scope.length = 3 := hlen
          have h0 : 0 < c.scope.length := by omega
          have h1 : 1 < c.scope.length := by omega
          have h2 : 2 < c.scope.length := by omega
          have hv0 : c.scope[0]'h0 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h0⟩
          have hv1 : c.scope[1]'h1 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h1⟩
          have hv2 : c.scope[2]'h2 ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h2⟩
          rw [constraintHolds_of_rel_rel hr]
          refine ⟨hlen3, ?_⟩
          have hcyc' : ![σ (c.scope[0]'h0), σ (c.scope[1]'h1), σ (c.scope[2]'h2)] ∈ relCycl := by
            have heq : (fun i : Fin 3 => σ (c.scope[i.1]'(by omega))) =
                ![σ (c.scope[0]'h0), σ (c.scope[1]'h1), σ (c.scope[2]'h2)] := by
              ext i; fin_cases i <;> rfl
            exact (congrArg (· ∈ relCycl) heq).mp hcyc
          have hsh := (cycShift_preserves_relCycl (hne_c0 _ hv0) (hne_c0 _ hv1) (hne_c0 _ hv2)).mpr
            hcyc'
          have heq2 : ![cycShift (σ (maxVar F + 1)) (σ (c.scope[0]'h0)),
              cycShift (σ (maxVar F + 1)) (σ (c.scope[1]'h1)),
              cycShift (σ (maxVar F + 1)) (σ (c.scope[2]'h2))] =
              (fun i : Fin 3 => cycShift (σ (maxVar F + 1)) (σ (c.scope[i.1]'(by omega)))) := by
            ext i; fin_cases i <;> rfl
          change _ ∈ relCycl
          exact (congrArg (· ∈ relCycl) heq2).mp hsh
  exact hLC_hard.trans (hred.trans (polyTimeReducible_of_ppDef encCyclAtom enc fun k r => by
    cases r
    obtain ⟨φ, hφ⟩ := hdef
    exact ⟨φ, fun x => by change x ∈ relCycl ↔ _; rw [hφ]; rfl⟩))

private inductive T3Rel : ℕ → Type where
  | t3 : T3Rel 3
  deriving DecidableEq

private abbrev T3Lang : Language.{0, 0} :=
  ⟨fun _ => Empty, T3Rel⟩

private instance : T3Lang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym T3Lang) := by
  let f : AtomSym T3Lang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .t3 => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum => cases b with | falsum => rfl | eq => simp [f] at h | rel _ r => cases r; simp [f] at h
  | eq => cases b with | falsum => simp [f] at h | eq => rfl | rel _ r => cases r; simp [f] at h
  | rel _ r1 =>
    cases r1
    cases b with | falsum => simp [f] at h | eq => simp [f] at h | rel _ r2 => cases r2; rfl

private noncomputable instance t3Struct : T3Lang.Structure ℚ where
  funMap fn := isEmptyElim fn
  RelMap | .t3, x => x ∈ relT3

private noncomputable def encT3Atom : AtomSym T3Lang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true] | .rel _ .t3 => [false, false], fun a b h => by
    cases a with
    | falsum => cases b with | falsum => rfl | eq => simp at h | rel _ r => cases r; simp at h
    | eq => cases b with | falsum => simp at h | eq => rfl | rel _ r => cases r; simp at h
    | rel _ r1 =>
      cases r1
      cases b with | falsum => simp at h | eq => simp at h | rel _ r2 => cases r2; rfl⟩

private theorem npHard_t3Lang :
    NPHard (encCSP encT3Atom encNat) (StructureCSP T3Lang ℚ) := by
  let compile (φ : CNF ℕ) : CSP (AtomSym T3Lang) ℕ :=
    φ.zipIdx.flatMap fun cj =>
      let w := 2 * cj.2 + 1
      let v0 := 2 * (cj.1.getD 0 (0, false)).1 + 2
      let v1 := 2 * (cj.1.getD 1 (0, false)).1 + 2
      let v2 := 2 * (cj.1.getD 2 (0, false)).1 + 2
      [⟨.rel 3 .t3, [0, v0, w]⟩, ⟨.rel 3 .t3, [w, v1, v2]⟩]
  have hcomp_poly : ComputableInPolyTime compile encCNF (encCSP encT3Atom encNat) := by
    let encC := encList (encPair encNat encBool)
    let encZ := encPair encC encUnary
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx) encCNF (encList encZ) :=
      ComputableInPolyTime.zipIdx encC
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hcj := ComputableInPolyTime.snd encCNF encZ
    have hcl := (ComputableInPolyTime.fst encC encUnary).comp hcj
    have hj := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encC encUnary).comp hcj)
    have hw := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hj)
      (ComputableInPolyTime.const 1)
    have hv (i : ℕ) := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.fst encNat encBool).comp
          ((EUThreeSAT.computableInPolyTime_literalAt i).comp hcl)))
      (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.cons'
      (computableInPolyTime_mkC encT3Atom (.rel 3 .t3)
        (computableInPolyTime_list3 (ComputableInPolyTime.const 0) (hv 0) hw))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_mkC encT3Atom (.rel 3 .t3)
          (computableInPolyTime_list3 hw (hv 1) (hv 2)))
        (ComputableInPolyTime.const (encOut := encCSP encT3Atom encNat) []))
  let reject : CSP (AtomSym T3Lang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP T3Lang ℚ := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  refine PositiveOneInExactThreeSAT_npHard.trans (PolyTimeReducible.of_guard reject
    PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck hcomp_poly hrej fun φ => ?_)
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck, PositiveOneInExactThreeSAT.syntaxCheck_iff,
    OneSAT.positiveCheck_iff]
  constructor
  · rintro ⟨⟨hex, hpos⟩, τ, hτ⟩
    refine ⟨⟨hex, hpos⟩, ?_, ?_⟩
    · intro c hc
      obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp hc
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rfl
      · rw [List.mem_singleton.mp hmem']; rfl
    · let valV (v : ℕ) : ℚ := if τ v then 0 else ((v + 1 : ℕ) : ℚ)
      let wVal (j : ℕ) : ℚ :=
        match φ[j]? with
        | none => 0
        | some cl =>
          if τ (cl.getD 0 (0, false)).1 then
            min (valV (cl.getD 1 (0, false)).1) (valV (cl.getD 2 (0, false)).1)
          else 0
      let σ : ℕ → ℚ := fun n =>
        if n = 0 then 0
        else if n % 2 = 1 then wVal ((n - 1) / 2)
        else valV ((n - 2) / 2)
      have hσ0 : σ 0 = 0 := rfl
      have hσw : ∀ j, σ (2 * j + 1) = wVal j := fun j => by
        have h2 : (2 * j + 1) % 2 = 1 := by omega
        simp [σ, h2]
      have hσv : ∀ v, σ (2 * v + 2) = valV v := fun v => by
        simp [σ]
      refine ⟨σ, fun c hc => ?_⟩
      obtain ⟨⟨cl, j⟩, hcj, hmem⟩ := List.mem_flatMap.mp hc
      have hget : φ[j]? = some cl := (List.mem_zipIdx_iff_getElem? (l := φ)).mp hcj
      have hcl : cl ∈ φ := List.mem_of_getElem? hget
      have hex_cl : cl.IsExactThreeDistinct := hex cl hcl
      obtain ⟨a, b, d, rfl, _, _, hbd⟩ := Clause.isExactThreeDistinct_iff.mp hex_cl
      have ha_t : a.2 = true := hpos _ hcl a (by simp)
      have hb_t : b.2 = true := hpos _ hcl b (by simp)
      have hd_t : d.2 = true := hpos _ hcl d (by simp)
      have hone := (Clause.evalOne_eq_true_iff τ _).mp ((CNF.evalOne_eq_true_iff τ φ).mp hτ _ hcl)
      have ha_ev : a.eval τ = τ a.1 := by unfold Literal.eval; simp [ha_t]
      have hb_ev : b.eval τ = τ b.1 := by unfold Literal.eval; simp [hb_t]
      have hd_ev : d.eval τ = τ d.1 := by unfold Literal.eval; simp [hd_t]
      simp only [List.countP_cons, List.countP_nil, ha_ev, hb_ev, hd_ev] at hone
      have hbd_q : ((b.1 + 1 : ℕ) : ℚ) ≠ ((d.1 + 1 : ℕ) : ℚ) := by
        intro heq; exact hbd (by exact_mod_cast Nat.succ.inj (by exact_mod_cast heq))
      have ha_pos : (0 : ℚ) < ((a.1 + 1 : ℕ) : ℚ) := by positivity
      have hb_pos : (0 : ℚ) < ((b.1 + 1 : ℕ) : ℚ) := by positivity
      have hd_pos : (0 : ℚ) < ((d.1 + 1 : ℕ) : ℚ) := by positivity
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · refine ⟨rfl, ?_⟩
        change (σ 0 = σ (2 * a.1 + 2) ∧ σ (2 * a.1 + 2) < σ (2 * j + 1)) ∨
          (σ 0 = σ (2 * j + 1) ∧ σ (2 * j + 1) < σ (2 * a.1 + 2))
        rw [hσ0, hσv, hσw]; dsimp only [wVal]; rw [hget]; dsimp only [List.getD, valV]
        cases hta : τ a.1 <;> cases htb : τ b.1 <;> cases htd : τ d.1 <;> simp_all
      · rw [List.mem_singleton.mp hmem']
        refine ⟨rfl, ?_⟩
        change (σ (2 * j + 1) = σ (2 * b.1 + 2) ∧ σ (2 * b.1 + 2) < σ (2 * d.1 + 2)) ∨
          (σ (2 * j + 1) = σ (2 * d.1 + 2) ∧ σ (2 * d.1 + 2) < σ (2 * b.1 + 2))
        rw [hσw, hσv, hσv]; dsimp only [wVal]; rw [hget]
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          valV]
        rcases Bool.eq_false_or_eq_true (τ a.1) with hta | hta <;>
          rcases Bool.eq_false_or_eq_true (τ b.1) with htb | htb <;>
          rcases Bool.eq_false_or_eq_true (τ d.1) with htd | htd <;>
          simp only [hta, htb, htd, Bool.false_eq_true, ↓reduceIte] at hone ⊢ <;>
          first
          | omega
          | exact Or.inl ⟨by simp, hd_pos⟩
          | exact Or.inr ⟨by simp, hb_pos⟩
          | (rcases lt_or_gt_of_ne hbd_q with hlt | hgt
             · exact Or.inl ⟨min_eq_left hlt.le, hlt⟩
             · exact Or.inr ⟨min_eq_right hgt.le, hgt⟩)
  · rintro ⟨⟨hex, hpos⟩, _, σ, hσ⟩
    refine ⟨⟨hex, hpos⟩, ?_⟩
    let τ : ℕ → Bool := fun v => decide (σ (2 * v + 2) = σ 0)
    refine ⟨τ, (CNF.evalOne_eq_true_iff τ φ).mpr fun cl hcl => ?_⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hcl
    have hcj : (cl, j) ∈ φ.zipIdx :=
      (List.mem_zipIdx_iff_getElem? (l := φ)).mpr (by rw [List.getElem?_eq_getElem hj, hget])
    have hc1 := hσ ⟨.rel 3 .t3, [0, 2 * (cl.getD 0 (0, false)).1 + 2, 2 * j + 1]⟩
      (List.mem_flatMap.mpr ⟨(cl, j), hcj, List.mem_cons_self⟩)
    have hc2 := hσ ⟨.rel 3 .t3, [2 * j + 1, 2 * (cl.getD 1 (0, false)).1 + 2,
        2 * (cl.getD 2 (0, false)).1 + 2]⟩
      (List.mem_flatMap.mpr ⟨(cl, j), hcj, by simp⟩)
    obtain ⟨_, ht1⟩ := hc1
    obtain ⟨_, ht2⟩ := hc2
    have hex_cl : cl.IsExactThreeDistinct := hex cl hcl
    obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp hex_cl
    have ha_t : a.2 = true := hpos _ hcl a (by simp)
    have hb_t : b.2 = true := hpos _ hcl b (by simp)
    have hd_t : d.2 = true := hpos _ hcl d (by simp)
    have ha_ev : a.eval τ = τ a.1 := by unfold Literal.eval; simp [ha_t]
    have hb_ev : b.eval τ = τ b.1 := by unfold Literal.eval; simp [hb_t]
    have hd_ev : d.eval τ = τ d.1 := by unfold Literal.eval; simp [hd_t]
    change (σ 0 = σ (2 * a.1 + 2) ∧ σ (2 * a.1 + 2) < σ (2 * j + 1)) ∨
      (σ 0 = σ (2 * j + 1) ∧ σ (2 * j + 1) < σ (2 * a.1 + 2)) at ht1
    change (σ (2 * j + 1) = σ (2 * b.1 + 2) ∧ σ (2 * b.1 + 2) < σ (2 * d.1 + 2)) ∨
      (σ (2 * j + 1) = σ (2 * d.1 + 2) ∧ σ (2 * d.1 + 2) < σ (2 * b.1 + 2)) at ht2
    rw [Clause.evalOne_eq_true_iff]
    simp only [List.countP_cons, List.countP_nil, ha_ev, hb_ev, hd_ev]
    rcases ht1 with ⟨h0a, haw⟩ | ⟨h0w, hwa⟩ <;> rcases ht2 with ⟨hwb, hbd⟩ | ⟨hwd, hdb⟩
    · have hta : τ a.1 = true := by simp [τ, h0a.symm]
      have htb : τ b.1 = false := by simp [τ]; linarith
      have htd : τ d.1 = false := by simp [τ]; linarith
      simp [hta, htb, htd]
    · have hta : τ a.1 = true := by simp [τ, h0a.symm]
      have htb : τ b.1 = false := by simp [τ]; linarith
      have htd : τ d.1 = false := by simp [τ]; linarith
      simp [hta, htb, htd]
    · have hta : τ a.1 = false := by simp [τ]; linarith
      have htb : τ b.1 = true := by simp [τ, (h0w.trans hwb).symm]
      have htd : τ d.1 = false := by simp [τ]; linarith
      simp [hta, htb, htd]
    · have hta : τ a.1 = false := by simp [τ]; linarith
      have htb : τ b.1 = false := by simp [τ]; linarith
      have htd : τ d.1 = true := by simp [τ, (h0w.trans hwd).symm]
      simp [hta, htb, htd]

/-- Any finite-signature structure on `ℚ` that pp-defines `relT3` has an `NPHard` CSP. -/
theorem npHard_of_ppDef_relT3 {L : Language.{0, 0}} [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool) (hdef : IsPPDefinable L ℚ relT3) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) :=
  npHard_t3Lang.trans (polyTimeReducible_of_ppDef encT3Atom enc fun k r => by
    cases r
    obtain ⟨φ, hφ⟩ := hdef
    exact ⟨φ, fun x => by change x ∈ relT3 ↔ _; rw [hφ]; rfl⟩)

/-- Any finite-signature structure on `ℚ` that pp-defines `dualRel relT3` has an `NPHard` CSP. -/
theorem npHard_of_ppDef_dualRel_relT3 {L : Language.{0, 0}} [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool) (hdef : IsPPDefinable L ℚ (dualRel relT3)) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
  let stDual : T3Lang.Structure ℚ :=
    { funMap := fun fn => isEmptyElim fn
      RelMap := fun | .t3, x => x ∈ dualRel relT3 }
  have hsame : @StructureCSP T3Lang ℚ t3Struct = @StructureCSP T3Lang ℚ stDual := by
    ext F
    simp only [mem_structureCSP_iff]
    constructor <;> rintro ⟨hWF, σ, hσ⟩ <;> refine ⟨hWF, fun v => -σ v, fun c hc => ?_⟩
    · have hs := hσ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((@constraintHolds_of_rel_falsum T3Lang ℚ t3Struct _ _ hr).mp hs)
      | eq =>
        obtain ⟨hl, he⟩ := (@constraintHolds_of_rel_eq T3Lang ℚ t3Struct _ _ hr).mp hs
        rw [@constraintHolds_of_rel_eq T3Lang ℚ stDual _ _ hr]
        exact ⟨hl, by simp [he]⟩
      | rel _ r =>
        cases r
        obtain ⟨hl, hrel⟩ := (@constraintHolds_of_rel_rel T3Lang ℚ t3Struct _ _ _ _ hr).mp hs
        rw [@constraintHolds_of_rel_rel T3Lang ℚ stDual _ _ _ _ hr]
        refine ⟨hl, ?_⟩
        have heq : (fun i : Fin 3 => σ (c.scope[i.1]'(by omega))) =
            (fun i : Fin 3 => -(-σ (c.scope[i.1]'(by omega)))) :=
          funext fun _ => (neg_neg _).symm
        change (fun i : Fin 3 => -(-σ (c.scope[i.1]'(by omega)))) ∈ relT3
        exact (congrArg (· ∈ relT3) heq).mp hrel
    · have hs := hσ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((@constraintHolds_of_rel_falsum T3Lang ℚ stDual _ _ hr).mp hs)
      | eq =>
        obtain ⟨hl, he⟩ := (@constraintHolds_of_rel_eq T3Lang ℚ stDual _ _ hr).mp hs
        rw [@constraintHolds_of_rel_eq T3Lang ℚ t3Struct _ _ hr]
        exact ⟨hl, by simp [he]⟩
      | rel _ r =>
        cases r
        obtain ⟨hl, hrel⟩ := (@constraintHolds_of_rel_rel T3Lang ℚ stDual _ _ _ _ hr).mp hs
        rw [@constraintHolds_of_rel_rel T3Lang ℚ t3Struct _ _ _ _ hr]
        exact ⟨hl, hrel⟩
  have hhardD : NPHard (encCSP encT3Atom encNat) (@StructureCSP T3Lang ℚ stDual) :=
    hsame ▸ npHard_t3Lang
  exact hhardD.trans (@polyTimeReducible_of_ppDef T3Lang L _ encT3Atom enc ℚ _ stDual _
    fun k r => by
      cases r
      obtain ⟨φ, hφ⟩ := hdef
      exact ⟨φ, fun x => by change x ∈ dualRel relT3 ↔ _; rw [hφ]; rfl⟩)

end TemporalBaseHardness

end PaperLib.CSP
