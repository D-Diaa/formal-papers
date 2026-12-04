module

public import PaperLib.ModelTheory.Arithmetic.TermEvaluation
public import PaperLib.ModelTheory.BackAndForth.QuantifierRank

import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.ModelTheory.Arithmetic.SubstNumVec

/-!
# Bounded-Rank Formula Recognition and Partial Truth in $\mathsf{PA}$

This module constructs primitive-recursive bounded-rank formula recognition and bounded-depth
partial truth predicates for first-order Peano arithmetic (`FirstOrder.Arithmetic.peanoTheory`):

- **Bounded-rank formula recognition (`FirstOrder.Arithmetic.IsRankLeFormulaCode`,
  `FirstOrder.Arithmetic.isRankLeFormula`)**: for any fixed rank bound `k` and variable arity `m`,
  the predicate `IsRankLeFormulaCode k m c` recognizing Gödel codes `c = encodeBoundedFormula φ`
  with `φ.quantifierRank ≤ k` is primitive recursive and strongly represented in `peanoTheory` by an
  `IsOrderSigma1` formula `isRankLeFormula k m`.
- **Bounded-depth partial truth (`FirstOrder.Arithmetic.satDepth`)**: a family of
  `Language.arithmetic` formulas `satDepth k` (`&0 = c`, `&1 = m`, `&2 = s`) defining satisfaction
  for bounded formulas of quantifier rank `≤ k` relative to a $\beta$-coded assignment `s` across
  every compatible model `M ⊨ peanoTheory`.

## Main declarations

- `FirstOrder.Arithmetic.IsRankLeFormulaCode`, `FirstOrder.Arithmetic.isRankLeFormulaCode_def`,
  `FirstOrder.Arithmetic.isRankLeFormulaCode_iff`,
  `FirstOrder.Arithmetic.primrecPred_isRankLeFormulaCode`, `FirstOrder.Arithmetic.isRankLeFormula`,
  `FirstOrder.Arithmetic.isOrderSigma1_isRankLeFormula`,
  `FirstOrder.Arithmetic.isRankLeFormula_natCast_iff`.
- `FirstOrder.Arithmetic.satDepthBody`, `FirstOrder.Arithmetic.satDepth`,
  `FirstOrder.Arithmetic.satDepth_zero`, `FirstOrder.Arithmetic.satDepth_succ`,
  `FirstOrder.Arithmetic.satDepth_realize_iff`, `FirstOrder.Arithmetic.satDepth_realize_nat_iff`,
  `FirstOrder.Arithmetic.not_satDepth_zero_all_self_eq`.

## Formalization notes

None.
-/

public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. Primitive-Recursive Bounded-Rank Formula Codes and Strong Representation -/

section BoundedRankCodes

/-- Predicate asserting that `c` is the Gödel code of a `Language.arithmetic` bounded formula in
`m` bound variables of quantifier rank (`BoundedFormula.quantifierRank`) at most `k`. -/
def IsRankLeFormulaCode (k m c : ℕ) : Prop :=
  ∃ φ : Language.arithmetic.BoundedFormula Empty m,
    encodeBoundedFormula φ = c ∧ φ.quantifierRank ≤ k

/-- Definitional equation unfolding `IsRankLeFormulaCode`. -/
theorem isRankLeFormulaCode_def (k m c : ℕ) :
    IsRankLeFormulaCode k m c =
      ∃ φ : Language.arithmetic.BoundedFormula Empty m,
        encodeBoundedFormula φ = c ∧ φ.quantifierRank ≤ k := by
  rfl

/-- Unfolding equivalence for `IsRankLeFormulaCode`. -/
@[simp] theorem isRankLeFormulaCode_iff (k m c : ℕ) :
    IsRankLeFormulaCode k m c ↔
      ∃ φ : Language.arithmetic.BoundedFormula Empty m,
        encodeBoundedFormula φ = c ∧ φ.quantifierRank ≤ k :=
  Iff.rfl

private lemma nat_unpair_right_add_one_lt_of_eq_four' {n : ℕ} (h : n.unpair.1 = 4) :
    n.unpair.2 + 1 < n := by
  have hp := Nat.pair_unpair n; rw [h] at hp
  set b := n.unpair.2; rw [← hp, Nat.pair]; split_ifs <;> nlinarith

private noncomputable def formulaRankStep (M c : ℕ) (tbl : List (List ℕ)) : List ℕ :=
  (List.range M).map fun j ↦
    if j + c < M then
      if c.unpair.1 = 0 then if c.unpair.2 = 0 then 1 else 0
      else if c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
        if @decide (IsTermCode j c.unpair.2.unpair.1) (Classical.propDecidable _) &&
            @decide (IsTermCode j c.unpair.2.unpair.2) (Classical.propDecidable _) then 1 else 0
      else if c.unpair.1 = 3 then
        let x := (tbl.getD c.unpair.2.unpair.1 []).getD j 0
        let y := (tbl.getD c.unpair.2.unpair.2 []).getD j 0
        if x ≠ 0 ∧ y ≠ 0 then (if x ≤ y then y else x) else 0
      else if c.unpair.1 = 4 then
        let x := (tbl.getD c.unpair.2 []).getD (j + 1) 0
        if x ≠ 0 then x + 1 else 0
      else 0
    else 0

private lemma isFormulaCode_zero_iff (j c : ℕ) (h0 : c.unpair.1 = 0) :
    IsFormulaCode j c ↔ c.unpair.2 = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    cases φ with
    | falsum => change (Nat.pair 0 0).unpair.2 = 0; simp
    | equal => change (Nat.pair 1 _).unpair.1 = 0 at h0; simp at h0
    | rel R _ =>
      rcases R with r | r; · exact r.elim
      cases r; change (Nat.pair 2 _).unpair.1 = 0 at h0; simp at h0
    | imp => change (Nat.pair 3 _).unpair.1 = 0 at h0; simp at h0
    | all => change (Nat.pair 4 _).unpair.1 = 0 at h0; simp at h0
  · intro hc2
    refine ⟨⊥, ?_⟩
    rw [encodeBoundedFormula_bot]
    have hp := Nat.pair_unpair c; rw [h0, hc2] at hp; exact hp

private lemma isFormulaCode_atom_iff (j c : ℕ) (h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2) :
    IsFormulaCode j c ↔ IsTermCode j c.unpair.2.unpair.1 ∧ IsTermCode j c.unpair.2.unpair.2 := by
  constructor
  · rintro ⟨φ, rfl⟩
    cases φ with
    | falsum =>
      rcases h12 with h | h <;> exact absurd h (by change (Nat.pair 0 0).unpair.1 ≠ _; simp)
    | equal t₁ t₂ =>
      exact ⟨⟨t₁, by change encodeTerm t₁ = (Nat.pair 1 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
        ⟨t₂, by change encodeTerm t₂ = (Nat.pair 1 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩
    | rel R ts =>
      rcases R with r | r; · exact r.elim
      cases r
      have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      have henc : encodeBoundedFormula
          (BoundedFormula.rel (Sum.inr (.le : Language.order.Relations 2)) ts :
            Language.arithmetic.BoundedFormula Empty j) =
          Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1))) := by
        rw [hts]; exact encodeBoundedFormula_le (ts 0) (ts 1)
      refine ⟨⟨ts 0, ?_⟩, ⟨ts 1, ?_⟩⟩
      · rw [henc]; simp
      · rw [henc]; simp
    | imp =>
      rcases h12 with h | h <;> exact absurd h (by change (Nat.pair 3 _).unpair.1 ≠ _; simp)
    | all =>
      rcases h12 with h | h <;> exact absurd h (by change (Nat.pair 4 _).unpair.1 ≠ _; simp)
  · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    rcases h12 with h1 | h2
    · exact ⟨t₁ =' t₂, by
        rw [encodeBoundedFormula_equal, ht₁, ht₂, Nat.pair_unpair, ← h1, Nat.pair_unpair]⟩
    · refine ⟨Term.le (L := Language.arithmetic) t₁ t₂, ?_⟩
      rw [encodeBoundedFormula_le, ht₁, ht₂, Nat.pair_unpair, ← h2, Nat.pair_unpair]

private lemma isFormulaCode_imp_iff (j c : ℕ) (h3 : c.unpair.1 = 3) :
    IsFormulaCode j c ↔
      IsFormulaCode j c.unpair.2.unpair.1 ∧ IsFormulaCode j c.unpair.2.unpair.2 := by
  constructor
  · rintro ⟨φ, rfl⟩
    cases φ with
    | falsum => change (Nat.pair 0 0).unpair.1 = 3 at h3; simp at h3
    | equal => change (Nat.pair 1 _).unpair.1 = 3 at h3; simp at h3
    | rel R _ =>
      rcases R with r | r; · exact r.elim
      cases r; change (Nat.pair 2 _).unpair.1 = 3 at h3; simp at h3
    | imp φ₁ φ₂ =>
      exact ⟨⟨φ₁, by change encodeBoundedFormula φ₁ =
          (Nat.pair 3 (Nat.pair _ _)).unpair.2.unpair.1; simp⟩,
        ⟨φ₂, by change encodeBoundedFormula φ₂ =
          (Nat.pair 3 (Nat.pair _ _)).unpair.2.unpair.2; simp⟩⟩
    | all => change (Nat.pair 4 _).unpair.1 = 3 at h3; simp at h3
  · rintro ⟨⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩⟩
    exact ⟨φ₁ ⟹ φ₂, by
      rw [encodeBoundedFormula_imp, hφ₁, hφ₂, Nat.pair_unpair, ← h3, Nat.pair_unpair]⟩

private lemma isFormulaCode_all_iff (j c : ℕ) (h4 : c.unpair.1 = 4) :
    IsFormulaCode j c ↔ IsFormulaCode (j + 1) c.unpair.2 := by
  constructor
  · rintro ⟨φ, rfl⟩
    cases φ with
    | falsum => change (Nat.pair 0 0).unpair.1 = 4 at h4; simp at h4
    | equal => change (Nat.pair 1 _).unpair.1 = 4 at h4; simp at h4
    | rel R _ =>
      rcases R with r | r; · exact r.elim
      cases r; change (Nat.pair 2 _).unpair.1 = 4 at h4; simp at h4
    | imp => change (Nat.pair 3 _).unpair.1 = 4 at h4; simp at h4
    | all φ => exact ⟨φ, by change encodeBoundedFormula φ = (Nat.pair 4 _).unpair.2; simp⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨∀' φ, by rw [encodeBoundedFormula_all, hφ, ← h4, Nat.pair_unpair]⟩

private lemma not_isFormulaCode_of_tag_gt_four (j c : ℕ)
    (h0 : c.unpair.1 ≠ 0) (h12 : ¬ (c.unpair.1 = 1 ∨ c.unpair.1 = 2))
    (h3 : c.unpair.1 ≠ 3) (h4 : c.unpair.1 ≠ 4) : ¬ IsFormulaCode j c := by
  rintro ⟨φ, rfl⟩
  cases φ with
  | falsum => apply h0; change (Nat.pair 0 0).unpair.1 = 0; simp
  | equal => apply h12; left; change (Nat.pair 1 _).unpair.1 = 1; simp
  | rel R _ =>
    rcases R with r | r; · exact r.elim
    cases r; apply h12; right; change (Nat.pair 2 _).unpair.1 = 2; simp
  | imp => apply h3; change (Nat.pair 3 _).unpair.1 = 3; simp
  | all => apply h4; change (Nat.pair 4 _).unpair.1 = 4; simp

/-- For any fixed `k, m : ℕ`, `IsRankLeFormulaCode k m` is a primitive recursive predicate. -/
theorem primrecPred_isRankLeFormulaCode (k m : ℕ) :
    PrimrecPred (IsRankLeFormulaCode k m) := by
  classical
  have hisTermB : Primrec₂ (fun j t ↦ decide (IsTermCode j t)) := primrecRel_isTermCode.decide
  have hgetD_list : Primrec₂ (fun (tbl : List (List ℕ)) (i : ℕ) ↦ tbl.getD i []) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const [])).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hgetD_nat : Primrec₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)).to₂.of_eq fun l i ↦ by simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec (fun x : ℕ × (ℕ × List (List ℕ)) ↦ formulaRankStep x.1 x.2.1 x.2.2) := by
    have hcell : Primrec₂ (fun (x : ℕ × (ℕ × List (List ℕ))) (j : ℕ) ↦
        if j + x.2.1 < x.1 then
          if x.2.1.unpair.1 = 0 then if x.2.1.unpair.2 = 0 then 1 else 0
          else if x.2.1.unpair.1 = 1 ∨ x.2.1.unpair.1 = 2 then
            if decide (IsTermCode j x.2.1.unpair.2.unpair.1) &&
                decide (IsTermCode j x.2.1.unpair.2.unpair.2) then 1 else 0
          else if x.2.1.unpair.1 = 3 then
            let xv := (x.2.2.getD x.2.1.unpair.2.unpair.1 []).getD j 0
            let yv := (x.2.2.getD x.2.1.unpair.2.unpair.2 []).getD j 0
            if xv ≠ 0 ∧ yv ≠ 0 then (if xv ≤ yv then yv else xv) else 0
          else if x.2.1.unpair.1 = 4 then
            let xv := (x.2.2.getD x.2.1.unpair.2 []).getD (j + 1) 0
            if xv ≠ 0 then xv + 1 else 0
          else 0
        else 0) := by
      have hM : Primrec (fun p : (ℕ × (ℕ × List (List ℕ))) × ℕ ↦ p.1.1) :=
        Primrec.fst.comp Primrec.fst
      have hc : Primrec (fun p : (ℕ × (ℕ × List (List ℕ))) × ℕ ↦ p.1.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      have htbl : Primrec (fun p : (ℕ × (ℕ × List (List ℕ))) × ℕ ↦ p.1.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have hj : Primrec (fun p : (ℕ × (ℕ × List (List ℕ))) × ℕ ↦ p.2) := Primrec.snd
      have hp1 := Primrec.fst.comp (Primrec.unpair.comp hc)
      have hp2 := Primrec.snd.comp (Primrec.unpair.comp hc)
      have hq1 := Primrec.fst.comp (Primrec.unpair.comp hp2)
      have hq2 := Primrec.snd.comp (Primrec.unpair.comp hp2)
      have hxv := hgetD_nat.comp (hgetD_list.comp htbl hq1) hj
      have hyv := hgetD_nat.comp (hgetD_list.comp htbl hq2) hj
      have hx4 := hgetD_nat.comp (hgetD_list.comp htbl hp2) (Primrec.succ.comp hj)
      exact (Primrec.ite (PrimrecRel.comp Primrec.nat_lt (Primrec.nat_add.comp hj hc) hM)
        (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 0))
          (Primrec.ite (PrimrecRel.comp Primrec.eq hp2 (Primrec.const 0))
            (Primrec.const 1) (Primrec.const 0))
          (Primrec.ite
            (PrimrecPred.or (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 1))
              (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 2)))
            (Primrec.ite
              (PrimrecRel.comp Primrec.eq
                (Primrec.and.comp (hisTermB.comp hj hq1) (hisTermB.comp hj hq2))
                (Primrec.const true))
              (Primrec.const 1) (Primrec.const 0))
            (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 3))
              (Primrec.ite
                (PrimrecPred.and
                  (PrimrecPred.not (PrimrecRel.comp Primrec.eq hxv (Primrec.const 0)))
                  (PrimrecPred.not (PrimrecRel.comp Primrec.eq hyv (Primrec.const 0))))
                (Primrec.ite (PrimrecRel.comp Primrec.nat_le hxv hyv) hyv hxv)
                (Primrec.const 0))
              (Primrec.ite (PrimrecRel.comp Primrec.eq hp1 (Primrec.const 4))
                (Primrec.ite
                  (PrimrecPred.not (PrimrecRel.comp Primrec.eq hx4 (Primrec.const 0)))
                  (Primrec.succ.comp hx4) (Primrec.const 0))
                (Primrec.const 0)))))
        (Primrec.const 0)).to₂
    exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) hcell
  have hloc : ∀ M c l₁ l₂, l₁.length = c → l₂.length = c →
      (∀ i < c, l₁.getD i [] = l₂.getD i []) →
      formulaRankStep M c l₁ = formulaRankStep M c l₂ := by
    intro M c l₁ l₂ _ _ h; simp only [formulaRankStep]; congr 1; funext j
    by_cases hM : j + c < M
    · simp only [hM, ↓reduceIte]
      by_cases h0 : c.unpair.1 = 0; · simp [h0]
      by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2; · simp [h0, h12]
      by_cases h3 : c.unpair.1 = 3
      · have h1lt : c.unpair.2.unpair.1 < c :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2lt : c.unpair.2.unpair.2 < c :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        simp only [h3, show (3 : ℕ) ≠ 0 by decide, show ¬ (3 = 1 ∨ 3 = 2) by decide,
          ↓reduceIte, h _ h1lt, h _ h2lt]
      by_cases h4 : c.unpair.1 = 4
      · simp only [h4, show (4 : ℕ) ≠ 0 by decide, show ¬ (4 = 1 ∨ 4 = 2) by decide,
          show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, h _ (nat_unpair_right_lt_of_pos_left (by omega))]
      · simp [h0, h12, h3, h4]
    · simp [hM]
  have hspec : ∀ M c j, j + c < M →
      let v := (covEval ([] : List ℕ) formulaRankStep M c).getD j 0
      (v = 0 ∧ ¬ IsFormulaCode j c) ∨
        (∃ φ : Language.arithmetic.BoundedFormula Empty j,
          encodeBoundedFormula φ = c ∧ v = φ.quantifierRank + 1) := by
    intro M c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro j hjc
      rw [covEval_eq [] formulaRankStep hloc M c]
      dsimp only [formulaRankStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show j < M by omega), Option.map_some, Option.getD_some,
        hjc, ↓reduceIte]
      by_cases h0 : c.unpair.1 = 0
      · simp only [h0, ↓reduceIte]
        by_cases h2 : c.unpair.2 = 0
        · simp only [h2, ↓reduceIte]
          right
          refine ⟨⊥, ?_, rfl⟩
          rw [encodeBoundedFormula_bot]
          have hp := Nat.pair_unpair c; rw [h0, h2] at hp; exact hp
        · simp only [h2, ↓reduceIte]
          left
          refine ⟨trivial, ?_⟩
          rw [isFormulaCode_zero_iff j c h0]; exact h2
      · by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2
        · simp only [h0, h12, ↓reduceIte]
          by_cases htm : IsTermCode j c.unpair.2.unpair.1 ∧ IsTermCode j c.unpair.2.unpair.2
          · simp only [decide_eq_true_eq, htm, Bool.and_self, ↓reduceIte]
            right
            obtain ⟨t₁, ht₁⟩ := htm.1
            obtain ⟨t₂, ht₂⟩ := htm.2
            rcases h12 with h1 | h2
            · refine ⟨t₁ =' t₂, ?_, rfl⟩
              rw [encodeBoundedFormula_equal, ht₁, ht₂, Nat.pair_unpair, ← h1, Nat.pair_unpair]
            · refine ⟨Term.le (L := Language.arithmetic) t₁ t₂, ?_, rfl⟩
              rw [encodeBoundedFormula_le, ht₁, ht₂, Nat.pair_unpair, ← h2, Nat.pair_unpair]
          · have hbool :
                (@decide (IsTermCode j c.unpair.2.unpair.1) (Classical.propDecidable _) &&
                 @decide (IsTermCode j c.unpair.2.unpair.2) (Classical.propDecidable _)) =
                false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              tauto
            simp only [hbool, Bool.false_eq_true, ↓reduceIte]
            left
            refine ⟨trivial, ?_⟩
            rw [isFormulaCode_atom_iff j c h12]; exact htm
        · by_cases h3 : c.unpair.1 = 3
          · have h1lt : c.unpair.2.unpair.1 < c :=
              lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
            have h2lt : c.unpair.2.unpair.2 < c :=
              lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
            simp only [h3, show (3 : ℕ) ≠ 0 by decide, show ¬ (3 = 1 ∨ 3 = 2) by decide,
              ↓reduceIte, List.getElem?_range h1lt, List.getElem?_range h2lt,
              Option.map_some, Option.getD_some, ← List.getD_eq_getElem?_getD]
            have ih1 := ih _ h1lt j (by omega)
            have ih2 := ih _ h2lt j (by omega)
            dsimp only at ih1 ih2 ⊢
            rcases ih1 with ⟨hx0, hnx⟩ | ⟨φ₁, hφ₁, hx⟩ <;>
            rcases ih2 with ⟨hy0, hny⟩ | ⟨φ₂, hφ₂, hy⟩
            · simp only [hx0, hy0, ne_eq, not_true_eq_false, and_self, ↓reduceIte]
              left; refine ⟨trivial, ?_⟩; rw [isFormulaCode_imp_iff j c h3]; tauto
            · simp only [hx0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
              left; refine ⟨trivial, ?_⟩; rw [isFormulaCode_imp_iff j c h3]; tauto
            · simp only [hy0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
              left; refine ⟨trivial, ?_⟩; rw [isFormulaCode_imp_iff j c h3]; tauto
            · simp only [hx, hy, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                not_false_eq_true, and_self, ↓reduceIte]
              right
              refine ⟨φ₁ ⟹ φ₂, ?_, by
                simp only [BoundedFormula.quantifierRank_imp]
                split_ifs <;> omega⟩
              rw [encodeBoundedFormula_imp, hφ₁, hφ₂, Nat.pair_unpair, ← h3, Nat.pair_unpair]
          · by_cases h4 : c.unpair.1 = 4
            · have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
              have hge2 := nat_unpair_right_add_one_lt_of_eq_four' h4
              simp only [h4, show (4 : ℕ) ≠ 0 by decide, show ¬ (4 = 1 ∨ 4 = 2) by decide,
                show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, List.getElem?_range hlt,
                Option.map_some, Option.getD_some, ← List.getD_eq_getElem?_getD]
              have ih0 := ih _ hlt (j + 1) (by omega)
              dsimp only at ih0 ⊢
              rcases ih0 with ⟨hx0, hnx⟩ | ⟨φ₀, hφ₀, hx⟩
              · simp only [hx0, ne_eq, not_true_eq_false, ↓reduceIte]
                left; refine ⟨trivial, ?_⟩; rw [isFormulaCode_all_iff j c h4]; exact hnx
              · simp only [hx, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  not_false_eq_true, ↓reduceIte]
                right
                refine ⟨∀' φ₀, ?_, by simp only [BoundedFormula.quantifierRank_all]⟩
                rw [encodeBoundedFormula_all, hφ₀, ← h4, Nat.pair_unpair]
            · simp only [h0, h12, h3, h4, ↓reduceIte]
              left
              exact ⟨trivial, not_isFormulaCode_of_tag_gt_four j c h0 h12 h3 h4⟩
  let valFn : ℕ → ℕ := fun c ↦
    (covEval ([] : List ℕ) formulaRankStep (m + c + 1) c).getD m 0
  have hval : Primrec valFn :=
    hgetD_nat.comp ((primrec₂_covEval [] formulaRankStep hstep).comp
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const m) Primrec.id)) Primrec.id)
      (Primrec.const m)
  refine (PrimrecPred.and (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) hval)
    (PrimrecRel.comp Primrec.nat_le hval (Primrec.const (k + 1)))).of_eq fun c ↦ ?_
  have hs := hspec (m + c + 1) c m (by omega)
  dsimp only [valFn] at hs ⊢
  rcases hs with ⟨hv0, hnot⟩ | ⟨φ, hφ, hv⟩
  · constructor
    · rintro ⟨hpos, _⟩; omega
    · rintro ⟨φ, hφ, _⟩; exact absurd ⟨φ, hφ⟩ hnot
  · constructor
    · rintro ⟨_, hle⟩; exact ⟨φ, hφ, by omega⟩
    · rintro ⟨φ', hφ', hle⟩
      have heq : φ' = φ := encodeBoundedFormula_injective (hφ'.trans hφ.symm)
      subst heq; omega

/-- Canonical `IsOrderSigma1` unary arithmetic formula representing `IsRankLeFormulaCode k m c`
strongly inside `peanoTheory`. -/
noncomputable def isRankLeFormula (k m : ℕ) : Language.arithmetic.BoundedFormula Empty 1 :=
  (exists_isOrderSigma1_strong_of_primrecPred (primrecPred_isRankLeFormulaCode k m)).choose

/-- `isRankLeFormula k m` is `IsOrderSigma1`. -/
theorem isOrderSigma1_isRankLeFormula (k m : ℕ) : (isRankLeFormula k m).IsOrderSigma1 := by
  obtain ⟨_, h1, _⟩ :=
    (exists_isOrderSigma1_strong_of_primrecPred (primrecPred_isRankLeFormulaCode k m)).choose_spec
  exact h1

/-- In every compatible model `M ⊨ peanoTheory`, `isRankLeFormula k m` decides
`IsRankLeFormulaCode k m` exactly on all standard numerals `(c : M)`. -/
theorem isRankLeFormula_natCast_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (k m c : ℕ) :
    (isRankLeFormula k m).Realize Empty.elim ![(c : M)] ↔ IsRankLeFormulaCode k m c := by
  obtain ⟨_, _, _, _, hpos, hneg, -⟩ :=
    (exists_isOrderSigma1_strong_of_primrecPred (primrecPred_isRankLeFormulaCode k m)).choose_spec
  constructor
  · intro hM
    by_contra hnot
    have hnot_sent : M ⊨ ∼(substNumeral (isRankLeFormula k m) c) :=
      (hneg c hnot).realize_sentence M
    rw [Sentence.realize_not, realize_substNumeral_iff] at hnot_sent
    exact hnot_sent hM
  · intro hyes
    have hyes_sent : M ⊨ substNumeral (isRankLeFormula k m) c :=
      (hpos c hyes).realize_sentence M
    rwa [realize_substNumeral_iff] at hyes_sent

end BoundedRankCodes

/-! ### 2. Bounded-Depth Partial Truth Predicate `satDepth` -/

section PartialTruthPredicate

/-- Outer $\beta$-table wrapper for bounded-depth satisfaction (`&0 = c`, `&1 = m`, `&2 = s`),
parameterized by the recursive quantifier clause `tag4Formula` over context
`![c, m, s, seq, e, tag, pay]`. -/
def satDepthBody (tag4Formula : Language.arithmetic.BoundedFormula Empty 7) :
    Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (betaFormula.substBound ![&3, &0, 1] ⊓
    bdAllLe (&0) (∃' ∃' (pairFormula.substBound ![&5, &6, &4] ⊓
      (((&5 =' 0 ⊔ Term.lt (1 + 1 + 1 + 1) (&5)) ⟹ ∼(betaFormula.substBound ![&3, &4, 1])) ⊓
       ((&5 =' 1 ⊔ &5 =' (1 + 1)) ⟹ ∃' ∃' ∃' ∃'
          (pairFormula.substBound ![&7, &8, &6] ⊓
           termEvalFormula.substBound ![&7, &2, &9] ⊓
           termEvalFormula.substBound ![&8, &2, &10] ⊓
           ((&5 =' 1 ⟹ (betaFormula.substBound ![&3, &4, 1] ⇔ (&9 =' &10))) ⊓
            (&5 =' (1 + 1) ⟹ (betaFormula.substBound ![&3, &4, 1] ⇔ Term.le (&9) (&10)))))) ⊓
       ((&5 =' (1 + 1 + 1)) ⟹ ∃' ∃'
          (pairFormula.substBound ![&7, &8, &6] ⊓
           (betaFormula.substBound ![&3, &4, 1] ⇔
             (betaFormula.substBound ![&3, &7, 1] ⟹
              betaFormula.substBound ![&3, &8, 1])))) ⊓
       ((&5 =' (1 + 1 + 1 + 1)) ⟹ tag4Formula)))))

/-- Family of bounded-depth partial truth formulas `satDepth k` (`&0 = c`, `&1 = m`, `&2 = s`)
in `Language.arithmetic` for formulas of quantifier rank at most `k`. -/
def satDepth : ℕ → Language.arithmetic.BoundedFormula Empty 3
  | 0 => satDepthBody (∼(betaFormula.substBound ![&3, &4, 1]))
  | k + 1 => satDepthBody
      (betaFormula.substBound ![&3, &4, 1] ⇔
        ∀' (∃' (extendsBetaFormula.substBound ![&2, &1, &7, &8] ⊓
          (satDepth k).substBound ![&6, &1 + 1, &8])))

/-- Base equation unfolding `satDepth 0`. -/
theorem satDepth_zero :
    satDepth 0 = satDepthBody (∼(betaFormula.substBound ![&3, &4, 1])) := by rfl

/-- Step equation unfolding `satDepth (k + 1)` in terms of `satDepth k`. -/
theorem satDepth_succ (k : ℕ) :
    satDepth (k + 1) = satDepthBody
      (betaFormula.substBound ![&3, &4, 1] ⇔
        ∀' (∃' (extendsBetaFormula.substBound ![&2, &1, &7, &8] ⊓
          (satDepth k).substBound ![&6, &1 + 1, &8]))) := by rfl

private lemma fin_snoc_empty''' {α : Type*} (x : α) : Fin.snoc (![] : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_cons''' {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (x : α) :
    Fin.snoc (Matrix.vecCons a v) x = Matrix.vecCons a (Fin.snoc v x) := by
  ext i; refine Fin.lastCases (by simp [Fin.last]) (fun j ↦ ?_) i
  refine Fin.cases (by simp) (fun k ↦ by simp) j

private lemma realize_bvar''' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma realize_subst3''' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst4''' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_satDepthBody_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (tag4Formula : Language.arithmetic.BoundedFormula Empty 7)
    (c m s : M) :
    (satDepthBody tag4Formula).Realize Empty.elim ![c, m, s] ↔
      ∃ seq : M, betaFormula.Realize Empty.elim ![seq, c, 1] ∧
        ∀ e ≤ c, ∃ tag pay : M, pairFormula.Realize Empty.elim ![tag, pay, e] ∧
          ((tag = 0 ∨ 1 + 1 + 1 + 1 < tag) → ¬ betaFormula.Realize Empty.elim ![seq, e, 1]) ∧
          ((tag = 1 ∨ tag = 1 + 1) →
            ∃ a₁ a₂ b₁ b₂ : M,
              pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
              termEvalFormula.Realize Empty.elim ![a₁, s, b₁] ∧
              termEvalFormula.Realize Empty.elim ![a₂, s, b₂] ∧
              (tag = 1 → (betaFormula.Realize Empty.elim ![seq, e, 1] ↔ b₁ = b₂)) ∧
              (tag = 1 + 1 → (betaFormula.Realize Empty.elim ![seq, e, 1] ↔ b₁ ≤ b₂))) ∧
          (tag = 1 + 1 + 1 →
            ∃ e₁ e₂ : M, pairFormula.Realize Empty.elim ![e₁, e₂, pay] ∧
              (betaFormula.Realize Empty.elim ![seq, e, 1] ↔
                (betaFormula.Realize Empty.elim ![seq, e₁, 1] →
                 betaFormula.Realize Empty.elim ![seq, e₂, 1]))) ∧
          (tag = 1 + 1 + 1 + 1 →
            tag4Formula.Realize Empty.elim ![c, m, s, seq, e, tag, pay]) := by
  simp only [satDepthBody, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    Term.realize_lt, Term.realize_le, realize_subst3''', realize_zero, realize_one, realize_add,
    realize_bvar''', fin_snoc_cons''', fin_snoc_empty''', Matrix.cons_val_zero,
    Matrix.cons_val_two, and_assoc]
  rfl

private lemma uniq_eq''' {α : Type*} {P : α → Prop} (h : ∃! x, P x) {a b : α}
    (ha : P a) (hb : P b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

private lemma unpair_eq''' {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {a₁ a₂ b₁ b₂ p : M}
    (h1 : pairFormula.Realize Empty.elim ![a₁, a₂, p])
    (h2 : pairFormula.Realize Empty.elim ![b₁, b₂, p]) : a₁ = b₁ ∧ a₂ = b₂ :=
  Prod.mk.inj <| uniq_eq''' (existsUnique_unpair_of_models_peanoTheory p)
    ⟨h1, pairFormula_le_of_models_peanoTheory h1⟩ ⟨h2, pairFormula_le_of_models_peanoTheory h2⟩

private noncomputable def termValM {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (s : M) (a : ℕ) : M :=
  Classical.choose (existsUnique_termEvalFormula_of_models_peanoTheory (a : M) s)

private lemma termValM_spec {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] (s : M) (a : ℕ) :
    termEvalFormula.Realize Empty.elim ![(a : M), s, termValM s a] :=
  (Classical.choose_spec (existsUnique_termEvalFormula_of_models_peanoTheory (a : M) s)).1

private lemma termValM_eq_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (s : M) (a : ℕ) (b : M) :
    termEvalFormula.Realize Empty.elim ![(a : M), s, b] ↔ b = termValM s a :=
  ⟨fun hb ↦ uniq_eq''' (existsUnique_termEvalFormula_of_models_peanoTheory (a : M) s) hb
      (termValM_spec s a),
    fun hb ↦ hb ▸ termValM_spec s a⟩

private noncomputable def seqTruth {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] : ℕ → ℕ → M → ℕ → Prop
  | k, m, s, e₀ =>
    if e₀.unpair.1 = 1 then
      termValM s e₀.unpair.2.unpair.1 = termValM s e₀.unpair.2.unpair.2
    else if e₀.unpair.1 = 2 then
      termValM s e₀.unpair.2.unpair.1 ≤ termValM s e₀.unpair.2.unpair.2
    else if h3 : e₀.unpair.1 = 3 then
      have _h1 : e₀.unpair.2.unpair.1 < e₀ :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      have _h2 : e₀.unpair.2.unpair.2 < e₀ :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
      seqTruth k m s e₀.unpair.2.unpair.1 → seqTruth k m s e₀.unpair.2.unpair.2
    else if e₀.unpair.1 = 4 then
      match k with
      | 0 => False
      | k' + 1 =>
        ∀ y : M, ∃ s' : M,
          extendsBetaFormula.Realize Empty.elim ![s, (m : M), y, s'] ∧
          (satDepth k').Realize Empty.elim ![(e₀.unpair.2 : M), ((m + 1 : ℕ) : M), s']
    else False
  termination_by _ _ _ e₀ => e₀

private lemma natCast_lt_of_models {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b : ℕ} (h : a < b) : (a : M) < (b : M) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact Nat.cast_lt.mpr h

private lemma le_natCast_exists {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n : ℕ} {e : M} (he : e ≤ (n : M)) :
    ∃ e₀ ≤ n, e = (e₀ : M) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have he' : e ≤ standardEmbedding M n := by simpa [standardEmbedding_apply] using he
  obtain ⟨e₀, rfl⟩ := isEndExtension_standardEmbedding M he'
  rw [standardEmbedding_apply] at he ⊢
  exact ⟨e₀, Nat.cast_le.mp he, rfl⟩

private lemma realize_tag4Formula_zero {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c m s seq e tag pay : M) :
    (∼(betaFormula.substBound ![&3, &4, 1]) : Language.arithmetic.BoundedFormula Empty 7).Realize
        Empty.elim ![c, m, s, seq, e, tag, pay] ↔
      ¬ betaFormula.Realize Empty.elim ![seq, e, 1] := by
  simp only [BoundedFormula.realize_not, realize_subst3''', realize_one, realize_bvar''']
  rfl

private lemma realize_tag4Formula_succ {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k : ℕ) (c m s seq e tag pay : M) :
    (betaFormula.substBound ![&3, &4, 1] ⇔
        ∀' (∃' (extendsBetaFormula.substBound ![&2, &1, &7, &8] ⊓
          (satDepth k).substBound ![&6, &1 + 1, &8])) :
        Language.arithmetic.BoundedFormula Empty 7).Realize
        Empty.elim ![c, m, s, seq, e, tag, pay] ↔
      (betaFormula.Realize Empty.elim ![seq, e, 1] ↔
        ∀ y : M, ∃ s' : M,
          extendsBetaFormula.Realize Empty.elim ![s, m, y, s'] ∧
          (satDepth k).Realize Empty.elim ![pay, m + 1, s']) := by
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_subst3''', realize_subst4''', realize_one, realize_add,
    realize_bvar''', fin_snoc_cons''', fin_snoc_empty''', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  rfl

private lemma satDepth_natCast_iff_seqTruth {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (k m N : ℕ) (s : M) :
    (satDepth k).Realize Empty.elim ![(N : M), (m : M), s] ↔ seqTruth k m s N := by
  classical
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have h01 : (0 : M) < 1 := zero_lt_one
  have h12 : (1 : M) < 1 + 1 := lt_add_of_pos_right _ zero_lt_one
  have h23 : (1 : M) + 1 < 1 + 1 + 1 := lt_add_of_pos_right _ zero_lt_one
  have h34 : (1 : M) + 1 + 1 < 1 + 1 + 1 + 1 := lt_add_of_pos_right _ zero_lt_one
  have hcast_two : ((2 : ℕ) : M) = 1 + 1 := (Nat.cast_two (R := M)).trans one_add_one_eq_two.symm
  have hcast_three : ((3 : ℕ) : M) = 1 + 1 + 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, hcast_two, Nat.cast_one]
  have hcast_four : ((4 : ℕ) : M) = 1 + 1 + 1 + 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.cast_add, hcast_three, Nat.cast_one]
  constructor
  · intro hsat
    have hseq : ∀ seq : M,
        (∀ e ≤ (N : M), ∃ tag pay : M, pairFormula.Realize Empty.elim ![tag, pay, e] ∧
          ((tag = 0 ∨ 1 + 1 + 1 + 1 < tag) → ¬ betaFormula.Realize Empty.elim ![seq, e, 1]) ∧
          ((tag = 1 ∨ tag = 1 + 1) →
            ∃ a₁ a₂ b₁ b₂ : M,
              pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
              termEvalFormula.Realize Empty.elim ![a₁, s, b₁] ∧
              termEvalFormula.Realize Empty.elim ![a₂, s, b₂] ∧
              (tag = 1 → (betaFormula.Realize Empty.elim ![seq, e, 1] ↔ b₁ = b₂)) ∧
              (tag = 1 + 1 → (betaFormula.Realize Empty.elim ![seq, e, 1] ↔ b₁ ≤ b₂))) ∧
          (tag = 1 + 1 + 1 →
            ∃ e₁ e₂ : M, pairFormula.Realize Empty.elim ![e₁, e₂, pay] ∧
              (betaFormula.Realize Empty.elim ![seq, e, 1] ↔
                (betaFormula.Realize Empty.elim ![seq, e₁, 1] →
                 betaFormula.Realize Empty.elim ![seq, e₂, 1]))) ∧
          (tag = 1 + 1 + 1 + 1 →
            (match k with
             | 0 => ¬ betaFormula.Realize Empty.elim ![seq, e, 1]
             | k' + 1 => betaFormula.Realize Empty.elim ![seq, e, 1] ↔
               ∀ y : M, ∃ s' : M,
                 extendsBetaFormula.Realize Empty.elim ![s, (m : M), y, s'] ∧
                 (satDepth k').Realize Empty.elim ![pay, (m : M) + 1, s']))) →
        ∀ e₀ ≤ N, betaFormula.Realize Empty.elim ![seq, (e₀ : M), 1] ↔ seqTruth k m s e₀ := by
      intro seq hclauses e₀
      induction e₀ using Nat.strong_induction_on with
      | ind e₀ ih =>
        intro he₀
        obtain ⟨tag, pay, hp, h0g, h12c, h3c, h4c⟩ := hclauses (e₀ : M) (Nat.cast_le.mpr he₀)
        have hp_nat : pairFormula.Realize Empty.elim
            ![(e₀.unpair.1 : M), (e₀.unpair.2 : M), (e₀ : M)] := by
          simpa [Nat.pair_unpair] using pairFormula_natCast_M (M := M) e₀.unpair.1 e₀.unpair.2
        obtain ⟨rfl, rfl⟩ := unpair_eq''' hp hp_nat
        rw [seqTruth.eq_def]
        by_cases h1 : e₀.unpair.1 = 1
        · simp only [h1, ↓reduceIte, Nat.cast_one] at h12c ⊢
          obtain ⟨a₁, a₂, b₁, b₂, hpa, ht₁, ht₂, hiff1, _⟩ := h12c (Or.inl trivial)
          have hpa_nat := pairFormula_natCast_M (M := M)
            e₀.unpair.2.unpair.1 e₀.unpair.2.unpair.2
          rw [Nat.pair_unpair] at hpa_nat
          obtain ⟨rfl, rfl⟩ := unpair_eq''' hpa hpa_nat
          rw [termValM_eq_iff] at ht₁ ht₂
          rw [hiff1 trivial, ht₁, ht₂]
        · by_cases h2 : e₀.unpair.1 = 2
          · simp only [h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hcast_two] at h12c ⊢
            obtain ⟨a₁, a₂, b₁, b₂, hpa, ht₁, ht₂, _, hiff2⟩ := h12c (Or.inr trivial)
            have hpa_nat := pairFormula_natCast_M (M := M)
              e₀.unpair.2.unpair.1 e₀.unpair.2.unpair.2
            rw [Nat.pair_unpair] at hpa_nat
            obtain ⟨rfl, rfl⟩ := unpair_eq''' hpa hpa_nat
            rw [termValM_eq_iff] at ht₁ ht₂
            rw [hiff2 trivial, ht₁, ht₂]
          · by_cases h3 : e₀.unpair.1 = 3
            · have h1lt : e₀.unpair.2.unpair.1 < e₀ :=
                lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
              have h2lt : e₀.unpair.2.unpair.2 < e₀ :=
                lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
              simp only [h3, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
                ↓reduceIte, dite_true, hcast_three] at h3c ⊢
              obtain ⟨e₁, e₂, hpa, hiff3⟩ := h3c trivial
              have hpa_nat := pairFormula_natCast_M (M := M)
                e₀.unpair.2.unpair.1 e₀.unpair.2.unpair.2
              rw [Nat.pair_unpair] at hpa_nat
              obtain ⟨rfl, rfl⟩ := unpair_eq''' hpa hpa_nat
              rw [hiff3, ih _ h1lt (h1lt.le.trans he₀), ih _ h2lt (h2lt.le.trans he₀)]
            · by_cases h4 : e₀.unpair.1 = 4
              · simp only [h4, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
                  show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, dite_false,
                  hcast_four] at h4c ⊢
                cases k with
                | zero => exact iff_of_false (h4c trivial) id
                | succ k' =>
                  simpa only [Nat.cast_add, Nat.cast_one] using h4c trivial
              · have h0gt : e₀.unpair.1 = 0 ∨ 4 < e₀.unpair.1 := by omega
                have h0gtM : ((e₀.unpair.1 : M) = 0 ∨ 1 + 1 + 1 + 1 < (e₀.unpair.1 : M)) := by
                  rcases h0gt with h0 | hgt
                  · left; simp [h0]
                  · right; rw [← hcast_four]; exact natCast_lt_of_models hgt
                simp only [h1, h2, h3, h4, ↓reduceIte, dite_false]
                exact iff_of_false (h0g h0gtM) id
    cases k with
    | zero =>
      rw [satDepth_zero, realize_satDepthBody_M] at hsat
      obtain ⟨seq, hseqN, hclauses⟩ := hsat
      refine (hseq seq (fun e he ↦ ?_) N le_rfl).mp hseqN
      obtain ⟨tag, pay, hp, h0, h12, h3, h4⟩ := hclauses e he
      exact ⟨tag, pay, hp, h0, h12, h3,
        fun ht ↦ (realize_tag4Formula_zero _ _ _ _ _ _ _).mp (h4 ht)⟩
    | succ k' =>
      rw [satDepth_succ, realize_satDepthBody_M] at hsat
      obtain ⟨seq, hseqN, hclauses⟩ := hsat
      refine (hseq seq (fun e he ↦ ?_) N le_rfl).mp hseqN
      obtain ⟨tag, pay, hp, h0, h12, h3, h4⟩ := hclauses e he
      exact ⟨tag, pay, hp, h0, h12, h3, fun ht ↦
        (realize_tag4Formula_succ k' _ _ _ _ _ _ _).mp (h4 ht)⟩
  · intro htruth
    let f : Fin (N + 1) → M := fun i ↦ if seqTruth k m s i.val then 1 else 0
    obtain ⟨seq, hseq_f⟩ := exists_encodesVec f
    rw [encodesVec_def] at hseq_f
    have hseq_iff : ∀ e₀ ≤ N, betaFormula.Realize Empty.elim ![seq, (e₀ : M), 1] ↔
        seqTruth k m s e₀ := by
      intro e₀ he₀
      have hlt : e₀ < N + 1 := Nat.lt_succ_of_le he₀
      have hβ := hseq_f ⟨e₀, hlt⟩
      dsimp only [f] at hβ
      split_ifs at hβ with hs'
      · exact iff_of_true hβ hs'
      · exact iff_of_false (fun h1 ↦ (zero_ne_one : (0 : M) ≠ 1)
          (uniq_eq''' (existsUnique_betaFormula_of_models_peanoTheory seq (e₀ : M)) hβ h1)) hs'
    have hN : betaFormula.Realize Empty.elim ![seq, (N : M), 1] := (hseq_iff N le_rfl).mpr htruth
    have hclauses_base : ∀ e ≤ (N : M), ∃ tag pay : M,
        pairFormula.Realize Empty.elim ![tag, pay, e] ∧
        ((tag = 0 ∨ 1 + 1 + 1 + 1 < tag) → ¬ betaFormula.Realize Empty.elim ![seq, e, 1]) ∧
        ((tag = 1 ∨ tag = 1 + 1) →
          ∃ a₁ a₂ b₁ b₂ : M,
            pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
            termEvalFormula.Realize Empty.elim ![a₁, s, b₁] ∧
            termEvalFormula.Realize Empty.elim ![a₂, s, b₂] ∧
            (tag = 1 → (betaFormula.Realize Empty.elim ![seq, e, 1] ↔ b₁ = b₂)) ∧
            (tag = 1 + 1 → (betaFormula.Realize Empty.elim ![seq, e, 1] ↔ b₁ ≤ b₂))) ∧
        (tag = 1 + 1 + 1 →
          ∃ e₁ e₂ : M, pairFormula.Realize Empty.elim ![e₁, e₂, pay] ∧
            (betaFormula.Realize Empty.elim ![seq, e, 1] ↔
              (betaFormula.Realize Empty.elim ![seq, e₁, 1] →
               betaFormula.Realize Empty.elim ![seq, e₂, 1]))) := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := le_natCast_exists he
      have hp_nat : pairFormula.Realize Empty.elim
          ![(e₀.unpair.1 : M), (e₀.unpair.2 : M), (e₀ : M)] := by
        simpa [Nat.pair_unpair] using pairFormula_natCast_M (M := M) e₀.unpair.1 e₀.unpair.2
      refine ⟨(e₀.unpair.1 : M), (e₀.unpair.2 : M), hp_nat, ?_, ?_, ?_⟩
      · rintro (h0 | hgt)
        · have hu1 : e₀.unpair.1 = 0 :=
            (Nat.cast_inj (R := M)).mp (by simpa [Nat.cast_zero] using h0)
          rw [hseq_iff e₀ he₀, seqTruth.eq_def]
          simp [hu1]
        · have hu1 : 4 < e₀.unpair.1 := by
            rw [← hcast_four] at hgt
            exact Nat.cast_lt.mp hgt
          rw [hseq_iff e₀ he₀, seqTruth.eq_def]
          have hn1 : e₀.unpair.1 ≠ 1 := by omega
          have hn2 : e₀.unpair.1 ≠ 2 := by omega
          have hn3 : e₀.unpair.1 ≠ 3 := by omega
          have hn4 : e₀.unpair.1 ≠ 4 := by omega
          simp [hn1, hn2, hn3, hn4]
      · rintro (h1 | h2)
        · have hu1 : e₀.unpair.1 = 1 :=
            (Nat.cast_inj (R := M)).mp (by simpa [Nat.cast_one] using h1)
          have hpa := pairFormula_natCast_M (M := M) e₀.unpair.2.unpair.1 e₀.unpair.2.unpair.2
          rw [Nat.pair_unpair] at hpa
          refine ⟨(e₀.unpair.2.unpair.1 : M), (e₀.unpair.2.unpair.2 : M),
            termValM s e₀.unpair.2.unpair.1, termValM s e₀.unpair.2.unpair.2,
            hpa, termValM_spec s _, termValM_spec s _, fun _ ↦ ?_,
            fun h12' ↦ absurd (h1.symm.trans h12') (ne_of_lt h12)⟩
          rw [hseq_iff e₀ he₀, seqTruth.eq_def]; simp [hu1]
        · have hu1 : e₀.unpair.1 = 2 :=
            (Nat.cast_inj (R := M)).mp (by rwa [← hcast_two] at h2)
          have hpa := pairFormula_natCast_M (M := M) e₀.unpair.2.unpair.1 e₀.unpair.2.unpair.2
          rw [Nat.pair_unpair] at hpa
          refine ⟨(e₀.unpair.2.unpair.1 : M), (e₀.unpair.2.unpair.2 : M),
            termValM s e₀.unpair.2.unpair.1, termValM s e₀.unpair.2.unpair.2,
            hpa, termValM_spec s _, termValM_spec s _,
            fun h12' ↦ absurd (h2.symm.trans h12') (ne_of_gt h12), fun _ ↦ ?_⟩
          rw [hseq_iff e₀ he₀, seqTruth.eq_def]; simp [hu1]
      · intro h3
        have hu1 : e₀.unpair.1 = 3 :=
          (Nat.cast_inj (R := M)).mp (by rwa [← hcast_three] at h3)
        have h1lt : e₀.unpair.2.unpair.1 < e₀ :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2lt : e₀.unpair.2.unpair.2 < e₀ :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have hpa := pairFormula_natCast_M (M := M) e₀.unpair.2.unpair.1 e₀.unpair.2.unpair.2
        rw [Nat.pair_unpair] at hpa
        refine ⟨(e₀.unpair.2.unpair.1 : M), (e₀.unpair.2.unpair.2 : M), hpa, ?_⟩
        rw [hseq_iff e₀ he₀, hseq_iff _ (h1lt.le.trans he₀), hseq_iff _ (h2lt.le.trans he₀),
          seqTruth.eq_def]
        simp [hu1]
    cases k with
    | zero =>
      rw [satDepth_zero, realize_satDepthBody_M]
      refine ⟨seq, hN, fun e he ↦ ?_⟩
      obtain ⟨e₀, he₀, rfl⟩ := le_natCast_exists he
      obtain ⟨tag, pay, hp, h0g, h12c, h3c⟩ := hclauses_base (e₀ : M) (Nat.cast_le.mpr he₀)
      have hp_nat : pairFormula.Realize Empty.elim
          ![(e₀.unpair.1 : M), (e₀.unpair.2 : M), (e₀ : M)] := by
        simpa [Nat.pair_unpair] using pairFormula_natCast_M (M := M) e₀.unpair.1 e₀.unpair.2
      obtain ⟨rfl, rfl⟩ := unpair_eq''' hp hp_nat
      refine ⟨(e₀.unpair.1 : M), (e₀.unpair.2 : M), hp_nat, h0g, h12c, h3c, fun h4 ↦ ?_⟩
      have hu1 : e₀.unpair.1 = 4 := (Nat.cast_inj (R := M)).mp (by rwa [← hcast_four] at h4)
      rw [realize_tag4Formula_zero, hseq_iff e₀ he₀, seqTruth.eq_def]
      simp [hu1]
    | succ k' =>
      rw [satDepth_succ, realize_satDepthBody_M]
      refine ⟨seq, hN, fun e he ↦ ?_⟩
      obtain ⟨e₀, he₀, rfl⟩ := le_natCast_exists he
      obtain ⟨tag, pay, hp, h0g, h12c, h3c⟩ := hclauses_base (e₀ : M) (Nat.cast_le.mpr he₀)
      have hp_nat : pairFormula.Realize Empty.elim
          ![(e₀.unpair.1 : M), (e₀.unpair.2 : M), (e₀ : M)] := by
        simpa [Nat.pair_unpair] using pairFormula_natCast_M (M := M) e₀.unpair.1 e₀.unpair.2
      obtain ⟨rfl, rfl⟩ := unpair_eq''' hp hp_nat
      refine ⟨(e₀.unpair.1 : M), (e₀.unpair.2 : M), hp_nat, h0g, h12c, h3c, fun h4 ↦ ?_⟩
      have hu1 : e₀.unpair.1 = 4 := (Nat.cast_inj (R := M)).mp (by rwa [← hcast_four] at h4)
      rw [realize_tag4Formula_succ, hseq_iff e₀ he₀]
      have hiff_sub : seqTruth (k' + 1) m s e₀ ↔ ∀ y : M, ∃ s' : M,
            extendsBetaFormula.Realize Empty.elim ![s, (m : M), y, s'] ∧
            (satDepth k').Realize Empty.elim ![(e₀.unpair.2 : M), (m : M) + 1, s'] := by
        rw [seqTruth.eq_def]
        simp only [hu1, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, dite_false,
          Nat.cast_add, Nat.cast_one]
      exact hiff_sub

/-- **Correctness of Bounded-Depth Partial Truth**: in every compatible model `M ⊨ peanoTheory`,
whenever `k m : ℕ`, `φ : Language.arithmetic.BoundedFormula Empty m` has quantifier rank `≤ k`, and
`s : M` encodes `xs : Fin m → M` via `EncodesVec m s xs`, `satDepth k` holds on
`![(encodeBoundedFormula φ : M), (m : M), s]` if and only if `φ.Realize Empty.elim xs`. -/
theorem satDepth_realize_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    ∀ (k m : ℕ) (φ : Language.arithmetic.BoundedFormula Empty m)
      (_ : φ.quantifierRank ≤ k) {s : M} {xs : Fin m → M} (_ : EncodesVec m s xs),
      (satDepth k).Realize Empty.elim ![(encodeBoundedFormula φ : M), (m : M), s] ↔
        φ.Realize Empty.elim xs := by
  intro k
  induction k with
  | zero =>
    intro m φ hdepth s xs hs
    rw [satDepth_natCast_iff_seqTruth]
    induction φ with
    | falsum =>
      rw [show (BoundedFormula.falsum : Language.arithmetic.BoundedFormula Empty _) = ⊥ from rfl,
        encodeBoundedFormula_bot, seqTruth.eq_def]
      change (if (Nat.pair 0 0).unpair.1 = 1 then _ else
        if (Nat.pair 0 0).unpair.1 = 2 then _ else
        if h3 : (Nat.pair 0 0).unpair.1 = 3 then _ else
        if (Nat.pair 0 0).unpair.1 = 4 then False else False) ↔ False
      simp
    | equal t₁ t₂ =>
      rw [show BoundedFormula.equal t₁ t₂ = t₁.bdEqual t₂ from rfl,
        encodeBoundedFormula_equal, seqTruth.eq_def]
      have h1 : (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.1 = 1 := by simp
      have h21 : (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.1 =
          encodeTerm t₁ := by simp
      have h22 : (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.2 =
          encodeTerm t₂ := by simp
      simp only [h1, ↓reduceIte, h21, h22]
      rw [(realize_termEvalFormula_encodeTerm_iff hs t₁ (termValM s (encodeTerm t₁))).mp
          (termValM_spec s _),
        (realize_termEvalFormula_encodeTerm_iff hs t₂ (termValM s (encodeTerm t₂))).mp
          (termValM_spec s _)]
      rfl
    | @rel n l R ts =>
      rcases R with r | r; · exact r.elim
      cases r
      have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [hts]
      change seqTruth 0 n s (encodeBoundedFormula (Term.le (ts 0) (ts 1))) ↔
        (Term.le (ts 0) (ts 1)).Realize Empty.elim xs
      rw [encodeBoundedFormula_le, seqTruth.eq_def]
      have h2 : (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.1 = 2 := by
        simp
      have h21 :
          (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.2.unpair.1 =
          encodeTerm (ts 0) := by simp
      have h22 :
          (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.2.unpair.2 =
          encodeTerm (ts 1) := by simp
      simp only [h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h21, h22]
      rw [(realize_termEvalFormula_encodeTerm_iff hs (ts 0)
            (termValM s (encodeTerm (ts 0)))).mp (termValM_spec s _),
        (realize_termEvalFormula_encodeTerm_iff hs (ts 1)
            (termValM s (encodeTerm (ts 1)))).mp (termValM_spec s _),
        Term.realize_le]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.quantifierRank_imp, Nat.max_le] at hdepth
      rw [encodeBoundedFormula_imp, seqTruth.eq_def]
      have h3 : (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).unpair.1 = 3 := by simp
      have h21 : (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).unpair.2.unpair.1 = encodeBoundedFormula φ₁ := by simp
      have h22 : (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).unpair.2.unpair.2 = encodeBoundedFormula φ₂ := by simp
      simp only [h3, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        dite_true, h21, h22]
      exact imp_congr (ih₁ hdepth.1 hs) (ih₂ hdepth.2 hs)
    | all φ₀ _ =>
      simp only [BoundedFormula.quantifierRank_all] at hdepth
      omega
  | succ k ih_outer =>
    intro m φ hdepth s xs hs
    rw [satDepth_natCast_iff_seqTruth]
    induction φ with
    | falsum =>
      rw [show (BoundedFormula.falsum : Language.arithmetic.BoundedFormula Empty _) = ⊥ from rfl,
        encodeBoundedFormula_bot, seqTruth.eq_def]
      change (if (Nat.pair 0 0).unpair.1 = 1 then _ else
        if (Nat.pair 0 0).unpair.1 = 2 then _ else
        if h3 : (Nat.pair 0 0).unpair.1 = 3 then _ else
        if (Nat.pair 0 0).unpair.1 = 4 then _ else False) ↔ False
      simp
    | equal t₁ t₂ =>
      rw [show BoundedFormula.equal t₁ t₂ = t₁.bdEqual t₂ from rfl,
        encodeBoundedFormula_equal, seqTruth.eq_def]
      have h1 : (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.1 = 1 := by simp
      have h21 : (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.1 =
          encodeTerm t₁ := by simp
      have h22 : (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.2 =
          encodeTerm t₂ := by simp
      simp only [h1, ↓reduceIte, h21, h22]
      rw [(realize_termEvalFormula_encodeTerm_iff hs t₁ (termValM s (encodeTerm t₁))).mp
          (termValM_spec s _),
        (realize_termEvalFormula_encodeTerm_iff hs t₂ (termValM s (encodeTerm t₂))).mp
          (termValM_spec s _)]
      rfl
    | @rel n l R ts =>
      rcases R with r | r; · exact r.elim
      cases r
      have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [hts]
      change seqTruth (k + 1) n s (encodeBoundedFormula (Term.le (ts 0) (ts 1))) ↔
        (Term.le (ts 0) (ts 1)).Realize Empty.elim xs
      rw [encodeBoundedFormula_le, seqTruth.eq_def]
      have h2 : (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.1 = 2 := by
        simp
      have h21 :
          (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.2.unpair.1 =
          encodeTerm (ts 0) := by simp
      have h22 :
          (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.2.unpair.2 =
          encodeTerm (ts 1) := by simp
      simp only [h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h21, h22]
      rw [(realize_termEvalFormula_encodeTerm_iff hs (ts 0)
            (termValM s (encodeTerm (ts 0)))).mp (termValM_spec s _),
        (realize_termEvalFormula_encodeTerm_iff hs (ts 1)
            (termValM s (encodeTerm (ts 1)))).mp (termValM_spec s _),
        Term.realize_le]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.quantifierRank_imp, Nat.max_le] at hdepth
      rw [encodeBoundedFormula_imp, seqTruth.eq_def]
      have h3 : (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).unpair.1 = 3 := by simp
      have h21 : (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).unpair.2.unpair.1 = encodeBoundedFormula φ₁ := by simp
      have h22 : (Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁)
          (encodeBoundedFormula φ₂))).unpair.2.unpair.2 = encodeBoundedFormula φ₂ := by simp
      simp only [h3, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        dite_true, h21, h22]
      exact imp_congr (ih₁ hdepth.1 hs) (ih₂ hdepth.2 hs)
    | @all m φ₀ _ =>
      simp only [BoundedFormula.quantifierRank_all, Nat.add_le_add_iff_right] at hdepth
      rw [encodeBoundedFormula_all, seqTruth.eq_def]
      have h4 : (Nat.pair 4 (encodeBoundedFormula φ₀)).unpair.1 = 4 := by simp
      have h2 : (Nat.pair 4 (encodeBoundedFormula φ₀)).unpair.2 = encodeBoundedFormula φ₀ := by
        simp
      simp only [h4, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, dite_false,
        h2, BoundedFormula.realize_all]
      constructor
      · intro hall y
        obtain ⟨s', hext, hsat'⟩ := hall y
        exact (ih_outer (m + 1) φ₀ hdepth (hs.snoc_of_extendsBetaFormula hext)).mp hsat'
      · intro hall y
        obtain ⟨s', hext⟩ := exists_extendsBetaFormula s (m : M) y
        exact ⟨s', hext, (ih_outer (m + 1) φ₀ hdepth (hs.snoc_of_extendsBetaFormula hext)).mpr
          (hall y)⟩

/-- Specialization of `satDepth_realize_iff` on the standard model `ℕ`. -/
theorem satDepth_realize_nat_iff {k m : ℕ} (φ : Language.arithmetic.BoundedFormula Empty m)
    (hdepth : φ.quantifierRank ≤ k) {s : ℕ} {xs : Fin m → ℕ} (hs : EncodesVec m s xs) :
    (satDepth k).Realize Empty.elim ![encodeBoundedFormula φ, m, s] ↔ φ.Realize Empty.elim xs :=
  satDepth_realize_iff k m φ hdepth hs

/-- Sharpness witness on `ℕ`: `satDepth 0` evaluates the rank-`1` tautology `∀' (&0 =' &0)` to
`False` rather than `True`, demonstrating that the `quantifierRank ≤ k` bound in
`satDepth_realize_iff` is essential. -/
theorem not_satDepth_zero_all_self_eq :
    ¬ (satDepth 0).Realize Empty.elim
      ![encodeBoundedFormula (∀' (&0 =' &0) : Language.arithmetic.Sentence), 0, 0] := by
  have hiff := satDepth_natCast_iff_seqTruth (M := ℕ) 0 0
    (encodeBoundedFormula (∀' (&0 =' &0) : Language.arithmetic.Sentence)) 0
  simp only [Nat.cast_id] at hiff
  rw [hiff, encodeBoundedFormula_all, seqTruth.eq_def]
  change ¬ (if (Nat.pair 4 _).unpair.1 = 1 then _ else
    if (Nat.pair 4 _).unpair.1 = 2 then _ else
    if h3 : (Nat.pair 4 _).unpair.1 = 3 then _ else
    if (Nat.pair 4 _).unpair.1 = 4 then False else False)
  simp

end PartialTruthPredicate

end FirstOrder.Arithmetic
