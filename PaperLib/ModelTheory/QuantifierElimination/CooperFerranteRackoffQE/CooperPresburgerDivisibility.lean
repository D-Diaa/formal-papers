module

public import PaperLib.ModelTheory.Algebra.ModelCompleteness
public import PaperLib.ModelTheory.QuantifierElimination.CooperPresburger
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic

import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cooper's Presburger Divisibility QE, Modulus Growth Bounds, and Ginsburg–Spanier Periodicity

This module formalizes D. C. Cooper's explicit minus-infinity and modular-LCM test-set quantifier
elimination for signed Presburger arithmetic with divisibility predicates over canonical
`PaperLib.FirstOrder.Presburger.LinTerm` and `PaperLib.FirstOrder.Presburger.CooperFormula`
carriers, together with the exact single-quantifier modulus growth bound and the Ginsburg–Spanier
characterization of unary Presburger-definable subsets of `ℕ`:

1. **Signed Presburger Divisibility Language & Effective QE**:
   `presburgerDivLang` (`(0, 1, +, -, <, (D_m)_{m ≥ 2})`) and direct Cooper elimination on
   `PaperLib.FirstOrder.Presburger.LinTerm` and `PaperLib.FirstOrder.Presburger.CooperFormula`
   implement negation elimination (`cooperToNegFree`), variable scaling (`cooperScaleLast`),
   minus-infinity projection (`cooperMinusInf`), lower-bound test points (`cooperLowerTestPoints`),
   and single-variable elimination (`cooperElimExistsZ`, agreeing with
   `PaperLib.FirstOrder.Presburger.elimExistsZ`).
   We prove the exact divisibility and numeric modulus growth bound
   `cooperModuliLcm (cooperElimExistsZ φ) ∣ cooperLastCoeffLcm φ * cooperModuliLcm φ`,
   sound `EffectiveQE`, completeness of `Th(ℤ, 0, 1, +, -, <, (D_m)_{m ≥ 2})`, decidability
   (`decidePresburgerDiv`), and witnesses in `cooperElimination_presburgerDivisibility_qe`.
2. **Ginsburg–Spanier Ultimate Periodicity**:
   `presburgerUnarySubset_ultimatelyPeriodic_iff` establishes the four-way equivalence between
   `Language.presburger`-definability in `ℕ`, `presburgerDivLang`-definability of `(Nat.cast) '' S`
   in `ℤ`, ultimate periodicity `∃ k p, 0 < p ∧ ∀ x ≥ k, x ∈ S ↔ x + p ∈ S`, and explicit
   finite-prefix plus residue-class decomposition modulo `p`, instantiated on even, square, and
   `Nat.Prime` sets.

## Main declarations

- `PaperLib.ModelTheory.ScottKPTCooper.presburgerDivLang`,
  `PaperLib.ModelTheory.ScottKPTCooper.presburgerDivTheory`,
  `PaperLib.ModelTheory.ScottKPTCooper.cooperModuliLcm`,
  `PaperLib.ModelTheory.ScottKPTCooper.cooperLastCoeffLcm`,
  `PaperLib.ModelTheory.ScottKPTCooper.cooperElimExistsZ`,
  `PaperLib.ModelTheory.ScottKPTCooper.cooperModuliLcm_elimExistsZ_dvd`,
  `PaperLib.ModelTheory.ScottKPTCooper.presburgerDivEffectiveQE`,
  `PaperLib.ModelTheory.ScottKPTCooper.cooperElimination_presburgerDivisibility_qe`,
  `PaperLib.ModelTheory.ScottKPTCooper.presburgerUnarySubset_ultimatelyPeriodic_iff`.
-/

public section

namespace PaperLib.ModelTheory.ScottKPTCooper

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open PaperLib.FirstOrder.Presburger BoundedFormula

/-! ### 1. Cooper's Quantifier Elimination and Modulus Growth Bound over `ℤ` -/

/-- Function symbols `(0, 1, +, -)` for signed Presburger divisibility arithmetic over `ℤ`. -/
inductive PresburgerDivFunc : ℕ → Type
  | zero : PresburgerDivFunc 0
  | one : PresburgerDivFunc 0
  | add : PresburgerDivFunc 2
  | neg : PresburgerDivFunc 1
  deriving DecidableEq

/-- Relation symbols `<` and `(D_m)_{m ≥ 2}` (indexed by `m : ℕ` for `m + 2`) over `ℤ`. -/
inductive PresburgerDivRel : ℕ → Type
  | lt : PresburgerDivRel 2
  | dvd (m : ℕ) : PresburgerDivRel 1
  deriving DecidableEq

/-- The signed Presburger divisibility language `(0, 1, +, -, <, (D_m)_{m ≥ 2})`. -/
@[expose] def presburgerDivLang : Language.{0, 0} := ⟨PresburgerDivFunc, PresburgerDivRel⟩

/-- Definitional unfolding of `presburgerDivLang`. -/
theorem presburgerDivLang_def : presburgerDivLang = ⟨PresburgerDivFunc, PresburgerDivRel⟩ := rfl

/-- Canonical `presburgerDivLang`-structure on `ℤ`. -/
@[instance_reducible, expose] def presburgerDivIntStructure : presburgerDivLang.Structure ℤ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .neg, x => -x 0
  RelMap
    | .lt, x => x 0 < x 1
    | .dvd m, x => ((m + 2 : ℕ) : ℤ) ∣ x 0

/-- Scoped `presburgerDivLang`-structure instance on `ℤ`. -/
scoped instance instPresburgerDivInt : presburgerDivLang.Structure ℤ := presburgerDivIntStructure

/-- The complete theory `Th(ℤ, 0, 1, +, -, <, (D_m)_{m ≥ 2})`. -/
def presburgerDivTheory : presburgerDivLang.Theory := presburgerDivLang.completeTheory ℤ

/-- Definitional unfolding of `presburgerDivTheory`. -/
theorem presburgerDivTheory_def :
    presburgerDivTheory = presburgerDivLang.completeTheory ℤ := by
  unfold presburgerDivTheory; rfl

/-- Constant term `0` in `presburgerDivLang`. -/
@[expose] def pdivZero {β : Type*} : presburgerDivLang.Term β :=
  Constants.term (PresburgerDivFunc.zero : presburgerDivLang.Functions 0)

/-- Constant term `1` in `presburgerDivLang`. -/
@[expose] def pdivOne {β : Type*} : presburgerDivLang.Term β :=
  Constants.term (PresburgerDivFunc.one : presburgerDivLang.Functions 0)

/-- Addition term `s + t` in `presburgerDivLang`. -/
@[expose] def pdivAdd {β : Type*} (s t : presburgerDivLang.Term β) : presburgerDivLang.Term β :=
  Functions.apply₂ (L := presburgerDivLang) PresburgerDivFunc.add s t

/-- Negation term `-t` in `presburgerDivLang`. -/
@[expose] def pdivNeg {β : Type*} (t : presburgerDivLang.Term β) : presburgerDivLang.Term β :=
  Functions.apply₁ (L := presburgerDivLang) PresburgerDivFunc.neg t

/-- Strict inequality formula `s < t` in `presburgerDivLang`. -/
@[expose] def pdivLt {α : Type*} {n : ℕ} (s t : presburgerDivLang.Term (α ⊕ Fin n)) :
    presburgerDivLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := presburgerDivLang) PresburgerDivRel.lt s t

/-- Divisibility formula `(m + 2) ∣ t` in `presburgerDivLang`. -/
@[expose] def pdivDvd {α : Type*} {n : ℕ} (m : ℕ) (t : presburgerDivLang.Term (α ⊕ Fin n)) :
    presburgerDivLang.BoundedFormula α n :=
  Relations.boundedFormula₁ (L := presburgerDivLang) (PresburgerDivRel.dvd m) t

/-- Realization of `pdivZero` in `ℤ` is `0`. -/
@[simp, grind =] theorem realize_pdivZero {β : Type*} (v : β → ℤ) :
    (pdivZero : presburgerDivLang.Term β).realize v = 0 := rfl

/-- Realization of `pdivOne` in `ℤ` is `1`. -/
@[simp, grind =] theorem realize_pdivOne {β : Type*} (v : β → ℤ) :
    (pdivOne : presburgerDivLang.Term β).realize v = 1 := rfl

/-- Realization of `pdivAdd s t` in `ℤ` is `s.realize v + t.realize v`. -/
@[simp, grind =] theorem realize_pdivAdd {β : Type*} (s t : presburgerDivLang.Term β)
    (v : β → ℤ) : (pdivAdd s t).realize v = s.realize v + t.realize v := rfl

/-- Realization of `pdivNeg t` in `ℤ` is `-t.realize v`. -/
@[simp, grind =] theorem realize_pdivNeg {β : Type*} (t : presburgerDivLang.Term β) (v : β → ℤ) :
    (pdivNeg t).realize v = -t.realize v := rfl

/-- Realization of `pdivLt s t` in `ℤ` is strict inequality. -/
@[simp, grind =] theorem realize_pdivLt {α : Type*} {n : ℕ}
    (s t : presburgerDivLang.Term (α ⊕ Fin n)) (v : α → ℤ) (xs : Fin n → ℤ) :
    (pdivLt s t).Realize v xs ↔ s.realize (Sum.elim v xs) < t.realize (Sum.elim v xs) := Iff.rfl

/-- Realization of `pdivDvd m t` in `ℤ` is divisibility by `m + 2`. -/
@[simp, grind =] theorem realize_pdivDvd {α : Type*} {n : ℕ} (m : ℕ)
    (t : presburgerDivLang.Term (α ⊕ Fin n)) (v : α → ℤ) (xs : Fin n → ℤ) :
    (pdivDvd m t).Realize v xs ↔ ((m + 2 : ℕ) : ℤ) ∣ t.realize (Sum.elim v xs) := Iff.rfl

private lemma lastCoeff_addConst {n : ℕ} (c : ℤ) (t : LinTerm (n + 1)) :
    (t.addConst c).lastCoeff = t.lastCoeff := by
  have h1 := LinTerm.eval_snoc (t.addConst c) (fun _ ↦ 0) 1
  have h0 := LinTerm.eval_snoc (t.addConst c) (fun _ ↦ 0) 0
  have k1 := LinTerm.eval_snoc t (fun _ ↦ 0) 1
  have k0 := LinTerm.eval_snoc t (fun _ ↦ 0) 0
  simp only [LinTerm.eval_addConst] at h1 h0
  linarith

private lemma lastCoeff_neg {n : ℕ} (t : LinTerm (n + 1)) :
    t.neg.lastCoeff = -t.lastCoeff := by
  have h1 := LinTerm.eval_snoc t.neg (fun _ ↦ 0) 1
  have h0 := LinTerm.eval_snoc t.neg (fun _ ↦ 0) 0
  have k1 := LinTerm.eval_snoc t (fun _ ↦ 0) 1
  have k0 := LinTerm.eval_snoc t (fun _ ↦ 0) 0
  simp only [LinTerm.eval_neg] at h1 h0
  linarith

private lemma lastCoeff_var_last {n : ℕ} :
    (LinTerm.var (Fin.last n) : LinTerm (n + 1)).lastCoeff = 1 := by
  have h1 := LinTerm.eval_snoc (LinTerm.var (Fin.last n) : LinTerm (n + 1)) (fun _ ↦ 0) 1
  have h0 := LinTerm.eval_snoc (LinTerm.var (Fin.last n) : LinTerm (n + 1)) (fun _ ↦ 0) 0
  simp only [LinTerm.eval_var, Fin.snoc_last] at h1 h0
  linarith

private def smulNatTerm {β : Type*} (t : presburgerDivLang.Term β) :
    ℕ → presburgerDivLang.Term β
  | 0 => pdivZero
  | k + 1 => pdivAdd (smulNatTerm t k) t

private lemma realize_smulNatTerm {β : Type*} (t : presburgerDivLang.Term β) (k : ℕ) (v : β → ℤ) :
    (smulNatTerm t k).realize v = (k : ℤ) * t.realize v := by
  induction k with
  | zero => simp [smulNatTerm]
  | succ _ ih => simp [smulNatTerm, ih]; ring

private def smulIntTerm {β : Type*} (c : ℤ) (t : presburgerDivLang.Term β) :
    presburgerDivLang.Term β :=
  if 0 ≤ c then smulNatTerm t c.toNat else pdivNeg (smulNatTerm t (-c).toNat)

private lemma realize_smulIntTerm {β : Type*} (c : ℤ) (t : presburgerDivLang.Term β) (v : β → ℤ) :
    (smulIntTerm c t).realize v = c * t.realize v := by
  by_cases hc : 0 ≤ c
  · simp [smulIntTerm, hc, realize_smulNatTerm, Int.toNat_of_nonneg hc]
  · simp [smulIntTerm, hc, realize_smulNatTerm, Int.toNat_of_nonneg (show 0 ≤ -c by omega)]

/-- Converts a linear form `LinTerm (k + n)` into a `presburgerDivLang.Term (Fin k ⊕ Fin n)`. -/
def linTermToSplitTerm (k n : ℕ) (t : LinTerm (k + n)) :
    presburgerDivLang.Term (Fin k ⊕ Fin n) :=
  pdivAdd (smulIntTerm t.const pdivOne) ((List.finRange (k + n)).foldr (fun i acc ↦
    pdivAdd (smulIntTerm (t.coeff i) (Term.var (Fin.addCases Sum.inl Sum.inr i))) acc) pdivZero)

private lemma realize_linTermToSplitTerm_list {k n : ℕ} (f : Fin (k + n) → ℤ) (w : Fin k → ℤ)
    (xs : Fin n → ℤ) : ∀ l : List (Fin (k + n)),
      (l.foldr (fun i acc ↦ pdivAdd (smulIntTerm (f i)
        (Term.var (Fin.addCases Sum.inl Sum.inr i))) acc) pdivZero).realize (Sum.elim w xs) =
        (l.map fun i ↦ f i * Fin.append w xs i).sum
  | [] => by simp
  | i :: l => by
    have hvar : (Sum.elim w xs) (Fin.addCases Sum.inl Sum.inr i) = Fin.append w xs i :=
      Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
    simp [realize_smulIntTerm, hvar, realize_linTermToSplitTerm_list f w xs l]

/-- Realization of `linTermToSplitTerm` agrees with `LinTerm.eval` over `ℤ`. -/
@[simp, grind =] theorem realize_linTermToSplitTerm (k n : ℕ) (t : LinTerm (k + n))
    (w : Fin k → ℤ) (xs : Fin n → ℤ) :
    (linTermToSplitTerm k n t).realize (Sum.elim w xs) = t.eval (Fin.append w xs) := by
  simp [linTermToSplitTerm, realize_smulIntTerm, realize_linTermToSplitTerm_list,
    LinTerm.eval_def, Fin.sum_univ_def]

/-- Parses a `presburgerDivLang.Term (Fin k ⊕ Fin n)` into an affine `LinTerm (k + n)`. -/
def ofSplitTerm (k n : ℕ) : presburgerDivLang.Term (Fin k ⊕ Fin n) → LinTerm (k + n)
  | .var (.inl i) => LinTerm.var (Fin.castAdd n i)
  | .var (.inr j) => LinTerm.var (Fin.natAdd k j)
  | .func .zero _ => LinTerm.zero
  | .func .one _ => LinTerm.constTerm 1
  | .func .add ts => (ofSplitTerm k n (ts 0)).add (ofSplitTerm k n (ts 1))
  | .func .neg ts => (ofSplitTerm k n (ts 0)).neg

/-- Evaluation of the parsed `LinTerm` agrees with term realization in `ℤ`. -/
@[simp, grind =] theorem eval_ofSplitTerm {k n : ℕ}
    (t : presburgerDivLang.Term (Fin k ⊕ Fin n)) (w : Fin k → ℤ) (xs : Fin n → ℤ) :
    (ofSplitTerm k n t).eval (Fin.append w xs) = t.realize (Sum.elim w xs) := by
  induction t with
  | var x => cases x <;> simp [ofSplitTerm]
  | func fn _ ih =>
    cases fn with
    | zero => exact LinTerm.eval_zero _
    | one => exact LinTerm.eval_constTerm 1 _
    | add => rw [ofSplitTerm, LinTerm.eval_add, ih 0, ih 1]; rfl
    | neg => rw [ofSplitTerm, LinTerm.eval_neg, ih 0]; rfl

private def scaleLastAtom {n : ℕ} (D : ℕ) (t : LinTerm (n + 1)) : LinTerm (n + 1) :=
  if t.lastCoeff = 0 then t
  else ⟨((D : ℤ) / t.lastCoeff.natAbs) * t.const,
    Fin.snoc (fun i ↦ ((D : ℤ) / t.lastCoeff.natAbs) * t.coeff i.castSucc)
      (if 0 < t.lastCoeff then 1 else -1)⟩

private lemma lastCoeff_scaleLastAtom_unit {n : ℕ} (D : ℕ) (t : LinTerm (n + 1)) :
    (scaleLastAtom D t).lastCoeff = 0 ∨
      (scaleLastAtom D t).lastCoeff = 1 ∨ (scaleLastAtom D t).lastCoeff = -1 := by
  by_cases h0 : t.lastCoeff = 0
  · simp [scaleLastAtom, h0]
  · have hns : scaleLastAtom D t = ⟨((D : ℤ) / t.lastCoeff.natAbs) * t.const,
        Fin.snoc (fun i ↦ ((D : ℤ) / t.lastCoeff.natAbs) * t.coeff i.castSucc)
          (if 0 < t.lastCoeff then 1 else -1)⟩ :=
      ite_eq_right_iff.mpr fun h ↦ (h0 h).elim
    by_cases hpos : 0 < t.lastCoeff
    · simp only [LinTerm.lastCoeff_def] at hpos; right; left; simp [hns, LinTerm.lastCoeff_def,
      hpos]
    · simp only [LinTerm.lastCoeff_def] at hpos; right; right; simp [hns, LinTerm.lastCoeff_def,
      hpos]

private lemma eval_scaleLastAtom_eq {n : ℕ} (D : ℕ) (t : LinTerm (n + 1))
    (hdvd : t.lastCoeff ≠ 0 → t.lastCoeff.natAbs ∣ D) (xs : Fin n → ℤ) (z : ℤ) :
    (scaleLastAtom D t).eval (Fin.snoc xs ((D : ℤ) * z)) =
      (if t.lastCoeff = 0 then 1 else (D : ℤ) / t.lastCoeff.natAbs) * t.eval (Fin.snoc xs z) := by
  by_cases ha : t.lastCoeff = 0
  · simp [scaleLastAtom, ha]
  · set k : ℤ := (D : ℤ) / t.lastCoeff.natAbs
    have hmul : k * t.lastCoeff.natAbs = D := Int.ediv_mul_cancel (Int.ofNat_dvd.mpr (hdvd ha))
    have hsum : (∑ i : Fin n, k * t.coeff i.castSucc * xs i) =
        k * ∑ i : Fin n, t.coeff i.castSucc * xs i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsl : scaleLastAtom D t = ⟨k * t.const,
        Fin.snoc (fun i ↦ k * t.coeff i.castSucc) (if 0 < t.lastCoeff then 1 else -1)⟩ :=
      ite_eq_right_iff.mpr fun h ↦ (ha h).elim
    have hrhs : (if t.lastCoeff = 0 then (1 : ℤ) else k) = k :=
      ite_eq_right_iff.mpr fun h ↦ (ha h).elim
    have hevS : (scaleLastAtom D t).eval (Fin.snoc xs ((D : ℤ) * z)) =
        k * t.const + (∑ i : Fin n, k * t.coeff i.castSucc * xs i) +
          (if 0 < t.lastCoeff then 1 else -1) * ((D : ℤ) * z) := by
      rw [hsl, LinTerm.eval_def, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hevT : t.eval (Fin.snoc xs z) =
        t.const + (∑ i : Fin n, t.coeff i.castSucc * xs i) + t.lastCoeff * z := by
      rw [LinTerm.eval_def, Fin.sum_univ_castSucc, LinTerm.lastCoeff_def]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    rw [hevS, hrhs, hevT, hsum]
    split_ifs with hpos
    · have hm : k * t.lastCoeff = D := by rw [← Int.natAbs_of_nonneg (le_of_lt hpos)]; exact hmul
      rw [← hm]; ring
    · have hm : -k * t.lastCoeff = D := by
        rw [show -k * t.lastCoeff = k * (-t.lastCoeff) by ring,
          ← Int.ofNat_natAbs_of_nonpos (le_of_lt (lt_of_le_of_ne (not_lt.mp hpos) ha))]; exact hmul
      rw [← hm]; ring

/-- Finite disjunction of a list of `CooperFormula n` formulas. -/
def cooperDisjList {n : ℕ} (ls : List (CooperFormula n)) : CooperFormula n :=
  ls.foldr CooperFormula.or CooperFormula.ff

/-- Satisfaction of `cooperDisjList ls` iff some member formula holds. -/
theorem eval_cooperDisjList {n : ℕ} (xs : Fin n → ℤ) :
    ∀ ls : List (CooperFormula n), (cooperDisjList ls).eval xs ↔ ∃ φ ∈ ls, φ.eval xs
  | [] => by simp [cooperDisjList]
  | φ :: ls => by
    simp only [cooperDisjList, List.foldr_cons, CooperFormula.eval_or, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right (eval_cooperDisjList xs ls)

/-- Translates a `CooperFormula (k + n)` into a quantifier-free `presburgerDivLang` formula. -/
def cooperToSplitFormula (k n : ℕ) :
    CooperFormula (k + n) → presburgerDivLang.BoundedFormula (Fin k) n
  | .tt => ⊤
  | .ff => ⊥
  | .lt t => pdivLt (linTermToSplitTerm k n t) pdivZero
  | .dvd 0 t => (linTermToSplitTerm k n t).bdEqual pdivZero
  | .dvd 1 _ => ⊤
  | .dvd (m + 2) t => pdivDvd m (linTermToSplitTerm k n t)
  | .and φ ψ => cooperToSplitFormula k n φ ⊓ cooperToSplitFormula k n ψ
  | .or φ ψ => cooperToSplitFormula k n φ ⊔ cooperToSplitFormula k n ψ
  | .not φ => ∼(cooperToSplitFormula k n φ)

/-- Quantifier-freeness of `cooperToSplitFormula`. -/
theorem isQF_cooperToSplitFormula (k n : ℕ) (φ : CooperFormula (k + n)) :
    (cooperToSplitFormula k n φ).IsQF := by
  induction φ with
  | tt => exact IsQF.top
  | ff => exact isQF_bot
  | lt _ => simp only [cooperToSplitFormula, pdivLt]; exact (IsAtomic.rel _ _).isQF
  | dvd m _ =>
    match m with
    | 0 => exact (IsAtomic.equal _ _).isQF
    | 1 => exact IsQF.top
    | _ + 2 => simp only [cooperToSplitFormula, pdivDvd]; exact (IsAtomic.rel _ _).isQF
  | and _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | not _ ih => exact ih.not

/-- Realization of `cooperToSplitFormula` in `ℤ` agrees with `CooperFormula.eval`. -/
@[simp, grind =] theorem realize_cooperToSplitFormula (k n : ℕ) (φ : CooperFormula (k + n))
    (w : Fin k → ℤ) (xs : Fin n → ℤ) :
    (cooperToSplitFormula k n φ).Realize w xs ↔ φ.eval (Fin.append w xs) := by
  induction φ with
  | tt | ff | lt _ => simp [cooperToSplitFormula]
  | dvd m _ => match m with | 0 | 1 | _ + 2 => simp [cooperToSplitFormula]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [cooperToSplitFormula, ih₁, ih₂]
  | not _ ih => simp [cooperToSplitFormula, ih]

/-- Least common multiple of all positive divisibility moduli occurring in `φ`. -/
def cooperModuliLcm {n : ℕ} : CooperFormula n → ℕ
  | .tt | .ff | .lt _ => 1
  | .dvd m _ => if m = 0 then 1 else m
  | .and φ ψ | .or φ ψ => Nat.lcm (cooperModuliLcm φ) (cooperModuliLcm ψ)
  | .not φ => cooperModuliLcm φ

/-- Every Cooper formula has strictly positive `cooperModuliLcm`. -/
theorem cooperModuliLcm_pos {n : ℕ} (φ : CooperFormula n) : 0 < cooperModuliLcm φ := by
  induction φ with
  | tt | ff | lt _ => exact Nat.one_pos
  | dvd m _ => by_cases hm : m = 0 <;> simp [cooperModuliLcm, hm]; omega
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact Nat.lcm_pos ih₁ ih₂
  | not _ ih => exact ih

/-- Least common multiple of all nonzero coefficients of the last variable `x_n` in `φ`. -/
def cooperLastCoeffLcm {n : ℕ} : CooperFormula (n + 1) → ℕ
  | .tt | .ff => 1
  | .lt t | .dvd _ t => if t.lastCoeff = 0 then 1 else t.lastCoeff.natAbs
  | .and φ ψ | .or φ ψ => Nat.lcm (cooperLastCoeffLcm φ) (cooperLastCoeffLcm ψ)
  | .not φ => cooperLastCoeffLcm φ

/-- Every `(n + 1)`-ary Cooper formula has strictly positive `cooperLastCoeffLcm`. -/
theorem cooperLastCoeffLcm_pos {n : ℕ} (φ : CooperFormula (n + 1)) :
    0 < cooperLastCoeffLcm φ := by
  induction φ with
  | tt | ff => exact Nat.one_pos
  | lt t | dvd _ t => by_cases h : t.lastCoeff = 0 <;> simp [cooperLastCoeffLcm, h, Int.natAbs_pos]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact Nat.lcm_pos ih₁ ih₂
  | not _ ih => exact ih

private lemma int_not_dvd_iff_exists_add {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ¬ ((m : ℤ) ∣ x) ↔ ∃ r ∈ List.range (m - 1), (m : ℤ) ∣ (x + ((r + 1 : ℕ) : ℤ)) := by
  have hmZ : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro hndvd
    have h0 : x % (m : ℤ) ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
    have hnn := Int.emod_nonneg x (ne_of_gt hmZ); have hlt := Int.emod_lt_of_pos x hmZ
    let r : ℕ := ((m : ℤ) - x % (m : ℤ) - 1).toNat
    refine ⟨r, List.mem_range.mpr (by omega), ⟨x / (m : ℤ) + 1, ?_⟩⟩
    have := Int.mul_ediv_add_emod x (m : ℤ)
    have : ((r + 1 : ℕ) : ℤ) = (m : ℤ) - x % (m : ℤ) := by omega
    linarith
  · rintro ⟨r, hr, hd⟩ hx; rw [List.mem_range] at hr
    have := Nat.le_of_dvd (Nat.succ_pos r) (Int.ofNat_dvd.mp ((Int.dvd_add_right hx).mp hd)); omega

/-- Negation-normal-form conversion eliminating negations and `0 ∣ t` atoms on `CooperFormula`. -/
def cooperToNegFree {n : ℕ} : Bool → CooperFormula n → CooperFormula n
  | false, .tt => .tt | true, .tt => .ff | false, .ff => .ff | true, .ff => .tt
  | false, .lt t => .lt t | true, .lt t => .lt (t.neg.addConst (-1))
  | false, .dvd m t =>
    if 0 < m then .dvd m t else .and (.lt (t.addConst (-1))) (.lt (t.neg.addConst (-1)))
  | true, .dvd m t =>
    if 0 < m then
      cooperDisjList ((List.range (m - 1)).map fun r ↦ .dvd m (t.addConst ((r + 1 : ℕ) : ℤ)))
    else .or (.lt t) (.lt t.neg)
  | false, .and φ ψ => .and (cooperToNegFree false φ) (cooperToNegFree false ψ)
  | true, .and φ ψ => .or (cooperToNegFree true φ) (cooperToNegFree true ψ)
  | false, .or φ ψ => .or (cooperToNegFree false φ) (cooperToNegFree false ψ)
  | true, .or φ ψ => .and (cooperToNegFree true φ) (cooperToNegFree true ψ)
  | b, .not φ => cooperToNegFree (!b) φ

private def IsPosForm {n : ℕ} : CooperFormula n → Prop
  | .tt | .ff | .lt _ => True
  | .dvd m _ => 0 < m
  | .and φ ψ | .or φ ψ => IsPosForm φ ∧ IsPosForm ψ
  | .not _ => False

private lemma isPosForm_disjList {n : ℕ} (ls : List (CooperFormula n))
    (hls : ∀ φ ∈ ls, IsPosForm φ) : IsPosForm (cooperDisjList ls) := by
  induction ls with
  | nil => trivial
  | cons φ _ ih => exact ⟨hls φ List.mem_cons_self, ih fun ψ hψ ↦ hls ψ (.tail _ hψ)⟩

private lemma cooperModuliLcm_disjList_dvd {n M : ℕ} (ls : List (CooperFormula n))
    (hls : ∀ φ ∈ ls, cooperModuliLcm φ ∣ M) : cooperModuliLcm (cooperDisjList ls) ∣ M := by
  induction ls with
  | nil => exact one_dvd M
  | cons φ _ ih => exact Nat.lcm_dvd (hls φ List.mem_cons_self) (ih fun ψ hψ ↦ hls ψ (.tail _ hψ))

private lemma cooperLastCoeffLcm_disjList_dvd {n D : ℕ} (ls : List (CooperFormula (n + 1)))
    (hls : ∀ φ ∈ ls, cooperLastCoeffLcm φ ∣ D) :
    cooperLastCoeffLcm (cooperDisjList ls) ∣ D := by
  induction ls with
  | nil => exact one_dvd D
  | cons φ _ ih => exact Nat.lcm_dvd (hls φ List.mem_cons_self) (ih fun ψ hψ ↦ hls ψ (.tail _ hψ))

private lemma cooperToNegFree_spec {n : ℕ} (b : Bool) (φ : CooperFormula n) (xs : Fin n → ℤ) :
    IsPosForm (cooperToNegFree b φ) ∧
      ((cooperToNegFree b φ).eval xs ↔ (if b then ¬ φ.eval xs else φ.eval xs)) ∧
      cooperModuliLcm (cooperToNegFree b φ) ∣ cooperModuliLcm φ := by
  induction φ generalizing b with
  | tt | ff => cases b <;> simp [cooperToNegFree, IsPosForm, cooperModuliLcm]
  | lt _ => cases b <;> simp [cooperToNegFree, IsPosForm, cooperModuliLcm]; omega
  | dvd m _ =>
    cases b with
    | false =>
      by_cases hm : 0 < m
      · simp [cooperToNegFree, hm, IsPosForm, cooperModuliLcm]
      · obtain rfl := Nat.eq_zero_of_not_pos hm
        simp [cooperToNegFree, IsPosForm, cooperModuliLcm]; omega
    | true =>
      by_cases hm : 0 < m
      · simp only [cooperToNegFree, hm, ↓reduceIte]
        refine ⟨isPosForm_disjList _ fun _ h ↦ ?_, ?_, cooperModuliLcm_disjList_dvd _ fun _ h ↦ ?_⟩
        · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hm
        · simp only [eval_cooperDisjList, List.mem_map, CooperFormula.eval_dvd]
          rw [int_not_dvd_iff_exists_add hm]
          exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, h⟩ ↦ ⟨r, hr, by simpa using h⟩,
            fun ⟨r, hr, h⟩ ↦ ⟨_, ⟨r, hr, rfl⟩, by simpa using h⟩⟩
        · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; simp [cooperModuliLcm, Nat.ne_of_gt hm]
      · obtain rfl := Nat.eq_zero_of_not_pos hm
        simp [cooperToNegFree, IsPosForm, cooperModuliLcm]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    cases b <;> simp only [cooperToNegFree, IsPosForm, CooperFormula.eval_and,
      CooperFormula.eval_or, ↓reduceIte, not_and_or, not_or, cooperModuliLcm]
    all_goals refine ⟨⟨(ih₁ _).1, (ih₂ _).1⟩, ?_, Nat.lcm_dvd ((ih₁ _).2.2.trans
      (Nat.dvd_lcm_left _ _)) ((ih₂ _).2.2.trans (Nat.dvd_lcm_right _ _))⟩
    all_goals
      first | exact and_congr (ih₁ _).2.1 (ih₂ _).2.1 | exact or_congr (ih₁ _).2.1 (ih₂ _).2.1
  | not _ ih =>
    cases b
    · simpa [cooperToNegFree, cooperModuliLcm] using ih true
    · simpa [cooperToNegFree, cooperModuliLcm] using ih false

private lemma cooperLastCoeffLcm_toNegFree_dvd {n : ℕ} (b : Bool) (φ : CooperFormula (n + 1)) :
    cooperLastCoeffLcm (cooperToNegFree b φ) ∣ cooperLastCoeffLcm φ := by
  induction φ generalizing b with
  | tt | ff => cases b <;> simp [cooperToNegFree, cooperLastCoeffLcm]
  | lt t =>
    cases b with
    | false => exact dvd_rfl
    | true =>
      by_cases h0 : t.lastCoeff = 0 <;> simp [cooperToNegFree, cooperLastCoeffLcm,
        lastCoeff_addConst, lastCoeff_neg, h0]
  | dvd m t =>
    cases b with
    | false =>
      by_cases hm : 0 < m
      · simp [cooperToNegFree, hm]
      · by_cases h0 : t.lastCoeff = 0 <;> simp [cooperToNegFree, hm, cooperLastCoeffLcm,
          lastCoeff_addConst, lastCoeff_neg, h0]
    | true =>
      by_cases hm : 0 < m
      · simp only [cooperToNegFree, hm, ↓reduceIte]
        refine cooperLastCoeffLcm_disjList_dvd _ fun ψ hψ ↦ ?_
        rcases List.mem_map.mp hψ with ⟨_, _, rfl⟩
        simp [cooperLastCoeffLcm, lastCoeff_addConst]
      · by_cases h0 : t.lastCoeff = 0 <;> simp [cooperToNegFree, hm, cooperLastCoeffLcm,
          lastCoeff_neg, h0]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    cases b <;> exact Nat.lcm_dvd ((ih₁ _).trans (Nat.dvd_lcm_left _ _))
      ((ih₂ _).trans (Nat.dvd_lcm_right _ _))
  | not _ ih => cases b <;> exact ih _

/-- Scales all coefficients of `x_n` in `φ` to `0, 1, -1` via `D`. -/
def cooperScaleLast {n : ℕ} (D : ℕ) : CooperFormula (n + 1) → CooperFormula (n + 1)
  | .tt => .tt
  | .ff => .ff
  | .lt t => .lt (scaleLastAtom D t)
  | .dvd m t =>
    if t.lastCoeff = 0 then .dvd m t else .dvd ((D / t.lastCoeff.natAbs) * m) (scaleLastAtom D t)
  | .and φ ψ => .and (cooperScaleLast D φ) (cooperScaleLast D ψ)
  | .or φ ψ => .or (cooperScaleLast D φ) (cooperScaleLast D ψ)
  | .not φ => .not (cooperScaleLast D φ)

private def IsUnitLast {n : ℕ} : CooperFormula (n + 1) → Prop
  | .tt | .ff => True
  | .lt t | .dvd _ t => t.lastCoeff = 0 ∨ t.lastCoeff = 1 ∨ t.lastCoeff = -1
  | .and φ ψ | .or φ ψ => IsUnitLast φ ∧ IsUnitLast ψ
  | .not _ => False

private lemma cooperScaleLast_spec {n : ℕ} (D M : ℕ) (hDpos : 0 < D)
    {φ : CooperFormula (n + 1)} (hpos : IsPosForm φ) (hD : cooperLastCoeffLcm φ ∣ D)
    (hM : cooperModuliLcm φ ∣ M) (xs : Fin n → ℤ) (z : ℤ) :
    IsUnitLast (cooperScaleLast D φ) ∧ IsPosForm (cooperScaleLast D φ) ∧
      cooperModuliLcm (cooperScaleLast D φ) ∣ D * M ∧
      ((cooperScaleLast D φ).eval (Fin.snoc xs ((D : ℤ) * z)) ↔ φ.eval (Fin.snoc xs z)) := by
  induction φ with
  | tt | ff => exact ⟨trivial, trivial, one_dvd _, by simp [cooperScaleLast]⟩
  | lt t =>
    have hdvd : t.lastCoeff ≠ 0 → t.lastCoeff.natAbs ∣ D :=
      fun ha ↦ by simpa [cooperLastCoeffLcm, ha] using hD
    refine ⟨lastCoeff_scaleLastAtom_unit D t, trivial, one_dvd _, ?_⟩
    simp only [cooperScaleLast, CooperFormula.eval_lt, eval_scaleLastAtom_eq D t hdvd]
    split_ifs with ha
    · simp
    · have hkpos : (0 : ℤ) < (D : ℤ) / t.lastCoeff.natAbs := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hDpos (hdvd ha)) (Int.natAbs_pos.mpr ha)
      exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  | dvd m t =>
    have hm_dvd : m ∣ M := by simpa [cooperModuliLcm, Nat.ne_of_gt hpos] using hM
    by_cases ha : t.lastCoeff = 0
    · exact ⟨by simp [cooperScaleLast, ha, IsUnitLast],
        by simpa [cooperScaleLast, ha, IsPosForm] using hpos,
        by simpa [cooperScaleLast, ha, cooperModuliLcm, Nat.ne_of_gt hpos] using
          hm_dvd.trans (dvd_mul_left M D), by simp [cooperScaleLast, ha]⟩
    · have ha_dvd : t.lastCoeff.natAbs ∣ D := by simpa [cooperLastCoeffLcm, ha] using hD
      have hkPos := Nat.div_pos (Nat.le_of_dvd hDpos ha_dvd) (Int.natAbs_pos.mpr ha)
      have hkCast : ((D / t.lastCoeff.natAbs : ℕ) : ℤ) = (D : ℤ) / t.lastCoeff.natAbs :=
        (Int.natCast_ediv D t.lastCoeff.natAbs).symm
      have hkNe : ((D : ℤ) / t.lastCoeff.natAbs) ≠ 0 := by
        rw [← hkCast]; exact_mod_cast Nat.ne_of_gt hkPos
      refine ⟨by simp [cooperScaleLast, ha, IsUnitLast, lastCoeff_scaleLastAtom_unit],
        by simpa [cooperScaleLast, ha, IsPosForm] using Nat.mul_pos hkPos hpos, ?_, ?_⟩
      · simp only [cooperScaleLast, ha, ↓reduceIte, cooperModuliLcm]
        split_ifs <;> [exact one_dvd _; exact Nat.mul_dvd_mul (Nat.div_dvd_of_dvd ha_dvd) hm_dvd]
      · simp only [cooperScaleLast, ha, ↓reduceIte, CooperFormula.eval_dvd,
          eval_scaleLastAtom_eq D t (fun _ ↦ ha_dvd), Nat.cast_mul, hkCast]
        exact Int.mul_dvd_mul_iff_left hkNe
  | and _ _ ih₁ ih₂ =>
    obtain ⟨u1, p1, m1, e1⟩ :=
      ih₁ hpos.1 ((Nat.dvd_lcm_left _ _).trans hD) ((Nat.dvd_lcm_left _ _).trans hM)
    obtain ⟨u2, p2, m2, e2⟩ :=
      ih₂ hpos.2 ((Nat.dvd_lcm_right _ _).trans hD) ((Nat.dvd_lcm_right _ _).trans hM)
    exact ⟨⟨u1, u2⟩, ⟨p1, p2⟩, Nat.lcm_dvd m1 m2,
      by simp only [cooperScaleLast, CooperFormula.eval_and, e1, e2]⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨u1, p1, m1, e1⟩ :=
      ih₁ hpos.1 ((Nat.dvd_lcm_left _ _).trans hD) ((Nat.dvd_lcm_left _ _).trans hM)
    obtain ⟨u2, p2, m2, e2⟩ :=
      ih₂ hpos.2 ((Nat.dvd_lcm_right _ _).trans hD) ((Nat.dvd_lcm_right _ _).trans hM)
    exact ⟨⟨u1, u2⟩, ⟨p1, p2⟩, Nat.lcm_dvd m1 m2,
      by simp only [cooperScaleLast, CooperFormula.eval_or, e1, e2]⟩
  | not _ => exact hpos.elim

/-- Substitutes `s` for the last variable `x_n` in a `CooperFormula (n + 1)`. -/
def cooperSubstLast {n : ℕ} (s : LinTerm n) : CooperFormula (n + 1) → CooperFormula n
  | .tt => .tt
  | .ff => .ff
  | .lt t => .lt (t.substLast s)
  | .dvd m t => .dvd m (t.substLast s)
  | .and φ ψ => .and (cooperSubstLast s φ) (cooperSubstLast s ψ)
  | .or φ ψ => .or (cooperSubstLast s φ) (cooperSubstLast s ψ)
  | .not φ => .not (cooperSubstLast s φ)

/-- Semantic soundness of `cooperSubstLast` under `Fin.snoc`. -/
@[simp] theorem eval_cooperSubstLast {n : ℕ} (s : LinTerm n) (φ : CooperFormula (n + 1))
    (xs : Fin n → ℤ) : (cooperSubstLast s φ).eval xs ↔ φ.eval (Fin.snoc xs (s.eval xs)) := by
  induction φ with
  | tt | ff => simp [cooperSubstLast]
  | lt _ | dvd _ _ => simp [cooperSubstLast]
  | and _ _ ih₁ ih₂ => simp only [cooperSubstLast, CooperFormula.eval_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [cooperSubstLast, CooperFormula.eval_or, ih₁, ih₂]
  | not _ ih => simp only [cooperSubstLast, CooperFormula.eval_not, ih]

private lemma cooperModuliLcm_cooperSubstLast {n : ℕ} (s : LinTerm n) (φ : CooperFormula (n + 1)) :
    cooperModuliLcm (cooperSubstLast s φ) = cooperModuliLcm φ := by
  induction φ with
  | tt | ff | lt _ | dvd _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [cooperSubstLast, cooperModuliLcm, ih₁, ih₂]
  | not _ ih => simp [cooperSubstLast, cooperModuliLcm, ih]

/-- Cooper's `-∞` projection for unit-coefficient negation-free formulas. -/
def cooperMinusInf {n : ℕ} : CooperFormula (n + 1) → CooperFormula (n + 1)
  | .tt => .tt
  | .ff => .ff
  | .dvd m t => .dvd m t
  | .lt t => if t.lastCoeff = 1 then .tt else if t.lastCoeff = -1 then .ff else .lt t
  | .and φ ψ => .and (cooperMinusInf φ) (cooperMinusInf ψ)
  | .or φ ψ => .or (cooperMinusInf φ) (cooperMinusInf ψ)
  | .not φ => .not (cooperMinusInf φ)

private lemma cooperModuliLcm_cooperMinusInf_dvd {n : ℕ} (φ : CooperFormula (n + 1)) :
    cooperModuliLcm (cooperMinusInf φ) ∣ cooperModuliLcm φ := by
  induction φ with
  | tt | ff | dvd _ _ => exact dvd_rfl
  | lt t => by_cases h1 : t.lastCoeff = 1 <;> by_cases h2 : t.lastCoeff = -1 <;>
      simp [cooperMinusInf, h1, h2, cooperModuliLcm]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact Nat.lcm_dvd (ih₁.trans (Nat.dvd_lcm_left _ _)) (ih₂.trans (Nat.dvd_lcm_right _ _))
  | not _ ih => exact ih

/-- Cooper's lower-bound test points (`t.init` whenever `t.lastCoeff = -1`). -/
def cooperLowerTestPoints {n : ℕ} : CooperFormula (n + 1) → List (LinTerm n)
  | .lt t => if t.lastCoeff = -1 then [t.init] else []
  | .and φ ψ | .or φ ψ => cooperLowerTestPoints φ ++ cooperLowerTestPoints ψ
  | _ => []

private lemma dvd_shift_iff {m M : ℕ} (hmM : m ∣ M) (a c y j : ℤ) (hc : (M : ℤ) ∣ (y - j)) :
    (m : ℤ) ∣ (c + a * y) ↔ (m : ℤ) ∣ (c + a * j) := by
  rw [show c + a * y = (c + a * j) + a * (y - j) by ring,
    Int.dvd_add_left (dvd_mul_of_dvd_right ((Int.ofNat_dvd.mpr hmM).trans hc) a)]

private lemma int_sub_toNat_mul_le (a b : ℤ) {M : ℕ} (hM : 0 < M) :
    a - ((a - b).toNat : ℤ) * M ≤ b := by
  have := le_mul_of_one_le_right (Int.natCast_nonneg (a - b).toNat)
    (show (1 : ℤ) ≤ M by exact_mod_cast hM)
  omega

private lemma eval_of_eval_cooperMinusInf {n : ℕ} {φ : CooperFormula (n + 1)} (hU : IsUnitLast φ)
    {M : ℕ} (hM : cooperModuliLcm φ ∣ M) (hpos : IsPosForm φ) (xs : Fin n → ℤ) (j : ℤ) :
    ∃ Y : ℤ, ∀ y ≤ Y, (M : ℤ) ∣ (y - j) →
      (cooperMinusInf φ).eval (Fin.snoc xs j) → φ.eval (Fin.snoc xs y) := by
  induction φ with
  | tt => exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | ff => exact ⟨0, fun _ _ _ h ↦ by simp [cooperMinusInf] at h⟩
  | lt t =>
    rcases hU with h0 | h1 | hm1
    · exact ⟨0, fun _ _ _ h ↦ by simpa [cooperMinusInf, h0] using h⟩
    · exact ⟨-t.init.eval xs - 1, fun _ _ _ _ ↦ by
        simp [CooperFormula.eval_lt, LinTerm.eval_snoc, h1]; omega⟩
    · exact ⟨0, fun _ _ _ h ↦ by simp [cooperMinusInf, hm1] at h⟩
  | dvd m t =>
    have hmM : m ∣ M := by simpa [cooperModuliLcm, Nat.ne_of_gt hpos] using hM
    exact ⟨0, fun y _ hc h ↦ by
      simp only [cooperMinusInf, CooperFormula.eval_dvd, LinTerm.eval_snoc] at h ⊢
      exact (dvd_shift_iff hmM t.lastCoeff (t.init.eval xs) y j hc).mpr h⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨Y₁, hY₁⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hpos.1
    obtain ⟨Y₂, hY₂⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hpos.2
    refine ⟨min Y₁ Y₂, fun y hy hc h ↦ ?_⟩
    simp only [cooperMinusInf, CooperFormula.eval_and] at h ⊢
    exact ⟨hY₁ y (hy.trans (min_le_left _ _)) hc h.1,
      hY₂ y (hy.trans (min_le_right _ _)) hc h.2⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨Y₁, hY₁⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hpos.1
    obtain ⟨Y₂, hY₂⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hpos.2
    refine ⟨min Y₁ Y₂, fun y hy hc h ↦ ?_⟩
    simp only [cooperMinusInf, CooperFormula.eval_or] at h ⊢
    exact h.elim (fun h1 ↦ Or.inl (hY₁ y (hy.trans (min_le_left _ _)) hc h1))
      (fun h2 ↦ Or.inr (hY₂ y (hy.trans (min_le_right _ _)) hc h2))
  | not _ => exact hpos.elim

private lemma eval_cooperMinusInf_of_unbounded_below {n : ℕ} {φ : CooperFormula (n + 1)}
    (hU : IsUnitLast φ) {M : ℕ} (hM : cooperModuliLcm φ ∣ M) (hpos : IsPosForm φ)
    (xs : Fin n → ℤ) (j : ℤ)
    (hunb : ∀ B : ℤ, ∃ y ≤ B, (M : ℤ) ∣ (y - j) ∧ φ.eval (Fin.snoc xs y)) :
    (cooperMinusInf φ).eval (Fin.snoc xs j) := by
  induction φ with
  | tt => simp [cooperMinusInf]
  | ff =>
    have hff := (hunb 0).choose_spec.2.2
    simp only [CooperFormula.eval_ff] at hff
  | lt t =>
    rcases hU with h0 | h1 | hm1
    · obtain ⟨_, _, _, hy⟩ := hunb 0; simpa [cooperMinusInf, h0] using hy
    · simp [cooperMinusInf, h1]
    · obtain ⟨_, _, _, hy⟩ := hunb (t.init.eval xs)
      simp [CooperFormula.eval_lt, LinTerm.eval_snoc, hm1] at hy; omega
  | dvd m t =>
    have hmM : m ∣ M := by simpa [cooperModuliLcm, Nat.ne_of_gt hpos] using hM
    obtain ⟨y, _, hc, hy⟩ := hunb 0
    simp only [cooperMinusInf, CooperFormula.eval_dvd, LinTerm.eval_snoc] at hy ⊢
    exact (dvd_shift_iff hmM t.lastCoeff (t.init.eval xs) y j hc).mp hy
  | and _ _ ih₁ ih₂ =>
    simp only [cooperMinusInf, CooperFormula.eval_and]
    exact ⟨ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hpos.1 fun B ↦
        let ⟨y, hy, hc, h⟩ := hunb B; ⟨y, hy, hc, ((CooperFormula.eval_and _ _ _).mp h).1⟩,
      ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hpos.2 fun B ↦
        let ⟨y, hy, hc, h⟩ := hunb B; ⟨y, hy, hc, ((CooperFormula.eval_and _ _ _).mp h).2⟩⟩
  | or _ _ ih₁ ih₂ =>
    by_contra hnot; simp only [cooperMinusInf, CooperFormula.eval_or, not_or] at hnot
    have h1 : ¬ ∀ B : ℤ, ∃ y ≤ B, (M : ℤ) ∣ (y - j) ∧ _ :=
      fun h ↦ hnot.1 (ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hpos.1 h)
    have h2 : ¬ ∀ B : ℤ, ∃ y ≤ B, (M : ℤ) ∣ (y - j) ∧ _ :=
      fun h ↦ hnot.2 (ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hpos.2 h)
    push Not at h1 h2; obtain ⟨B₁, hB₁⟩ := h1; obtain ⟨B₂, hB₂⟩ := h2
    obtain ⟨y, hy, hc, hor⟩ := hunb (min B₁ B₂)
    simp only [CooperFormula.eval_or] at hor
    exact hor.elim (hB₁ y (hy.trans (min_le_left _ _)) hc) (hB₂ y (hy.trans (min_le_right _ _)) hc)
  | not _ => exact hpos.elim

private lemma exists_cooperLowerTestPoint_between {n : ℕ} {φ : CooperFormula (n + 1)}
    (hU : IsUnitLast φ) {M : ℕ} (hM : cooperModuliLcm φ ∣ M) (hMpos : 0 < M)
    (hpos : IsPosForm φ) (xs : Fin n → ℤ) (y : ℤ)
    (hy : φ.eval (Fin.snoc xs y)) (hym : ¬ φ.eval (Fin.snoc xs (y - M))) :
    ∃ b ∈ cooperLowerTestPoints φ, y - (M : ℤ) ≤ b.eval xs ∧ b.eval xs < y := by
  induction φ with
  | tt => simp only [CooperFormula.eval_tt, not_true_eq_false] at hym
  | ff => simp only [CooperFormula.eval_ff] at hy
  | lt t =>
    rcases hU with h0 | h1 | hm1
    · simp only [CooperFormula.eval_lt, LinTerm.eval_snoc, h0, zero_mul, add_zero] at hy hym
      exact (hym hy).elim
    · simp [CooperFormula.eval_lt, LinTerm.eval_snoc, h1] at hy hym; omega
    · simp [CooperFormula.eval_lt, LinTerm.eval_snoc, hm1] at hy hym
      exact ⟨t.init, by simp [cooperLowerTestPoints, hm1], by omega, by omega⟩
  | dvd m t =>
    have hmM : m ∣ M := by simpa [cooperModuliLcm, Nat.ne_of_gt hpos] using hM
    simp only [CooperFormula.eval_dvd, LinTerm.eval_snoc] at hy hym
    exact (hym ((dvd_shift_iff hmM t.lastCoeff (t.init.eval xs) y (y - M) ⟨1, by ring⟩).mp hy)).elim
  | and _ _ ih₁ ih₂ =>
    simp only [CooperFormula.eval_and, not_and_or] at hy hym; rcases hym with h1 | h2
    · obtain ⟨b, hb, h⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hpos.1 hy.1 h1
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · obtain ⟨b, hb, h⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hpos.2 hy.2 h2
      exact ⟨b, List.mem_append_right _ hb, h⟩
  | or _ _ ih₁ ih₂ =>
    simp only [CooperFormula.eval_or, not_or] at hy hym; rcases hy with h1 | h2
    · obtain ⟨b, hb, h⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hpos.1 h1 hym.1
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · obtain ⟨b, hb, h⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hpos.2 h2 hym.2
      exact ⟨b, List.mem_append_right _ hb, h⟩
  | not _ => exact hpos.elim

/-- Single-variable Cooper elimination for unit-coefficient negation-free formulas. -/
def cooperElimUnit {n : ℕ} (ψ : CooperFormula (n + 1)) : CooperFormula n :=
  let M := cooperModuliLcm ψ
  .or (cooperDisjList ((List.range M).map fun r ↦
      cooperSubstLast (LinTerm.constTerm ((r + 1 : ℕ) : ℤ)) (cooperMinusInf ψ)))
    (cooperDisjList ((cooperLowerTestPoints ψ).flatMap fun b ↦
      (List.range M).map fun r ↦ cooperSubstLast (b.addConst ((r + 1 : ℕ) : ℤ)) ψ))

private lemma eval_cooperElimUnit {n : ℕ} (ψ : CooperFormula (n + 1)) (hU : IsUnitLast ψ)
    (hpos : IsPosForm ψ) (xs : Fin n → ℤ) :
    (cooperElimUnit ψ).eval xs ↔ ∃ y : ℤ, ψ.eval (Fin.snoc xs y) := by
  classical
  set M := cooperModuliLcm ψ; have hMpos : 0 < M := cooperModuliLcm_pos ψ
  simp only [cooperElimUnit, CooperFormula.eval_or, eval_cooperDisjList, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro (⟨_, ⟨r, _, rfl⟩, hr⟩ | ⟨_, ⟨b, _, r, _, rfl⟩, hr⟩)
    · rw [eval_cooperSubstLast, LinTerm.eval_constTerm] at hr; let j : ℤ := ((r + 1 : ℕ) : ℤ)
      obtain ⟨Y, hY⟩ := eval_of_eval_cooperMinusInf hU dvd_rfl hpos xs j
      exact ⟨j - ((j - Y).toNat : ℤ) * M, hY _ (int_sub_toNat_mul_le j Y hMpos)
        ⟨-((j - Y).toNat : ℤ), by ring⟩ hr⟩
    · rw [eval_cooperSubstLast] at hr; exact ⟨_, hr⟩
  · rintro ⟨y, hy⟩
    by_cases hall : ∀ k : ℕ, ψ.eval (Fin.snoc xs (y - (k : ℤ) * M))
    · left; have hMZ : (0 : ℤ) < M := Nat.cast_pos.mpr hMpos
      have hrem_nn := Int.emod_nonneg (y - 1) (ne_of_gt hMZ)
      let r : ℕ := ((y - 1) % (M : ℤ)).toNat; let j : ℤ := ((r + 1 : ℕ) : ℤ)
      have hcong_yj : (M : ℤ) ∣ (y - j) := ⟨(y - 1) / (M : ℤ), by
        have := Int.mul_ediv_add_emod (y - 1) (M : ℤ)
        have : j = (y - 1) % (M : ℤ) + 1 := by
          dsimp only [j, r]; rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hrem_nn]
        linarith⟩
      refine ⟨_, ⟨r, List.mem_range.mpr ((Int.toNat_lt hrem_nn).mpr (Int.emod_lt_of_pos _ hMZ)),
        rfl⟩, ?_⟩
      rw [eval_cooperSubstLast, LinTerm.eval_constTerm]
      refine eval_cooperMinusInf_of_unbounded_below hU dvd_rfl hpos xs j fun B ↦
        ⟨_, int_sub_toNat_mul_le y B hMpos, ?_, hall (y - B).toNat⟩
      rw [show y - ((y - B).toNat : ℤ) * M - j = (y - j) - (M : ℤ) * (y - B).toNat by ring]
      exact dvd_sub hcong_yj (dvd_mul_right _ _)
    · right; push Not at hall; let k₀ : ℕ := Nat.find hall
      have hk₀_f : ¬ ψ.eval (Fin.snoc xs (y - (k₀ : ℤ) * M)) := Nat.find_spec hall
      have hk₀_pos : 0 < k₀ := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hk₀_f; exact hk₀_f (by simpa using hy)
      have hk₁_t : ψ.eval (Fin.snoc xs (y - ((k₀ - 1 : ℕ) : ℤ) * M)) :=
        not_not.mp (Nat.find_min hall (Nat.sub_lt hk₀_pos Nat.one_pos))
      set y₁ : ℤ := y - ((k₀ - 1 : ℕ) : ℤ) * M
      rw [← show y₁ - M = y - (k₀ : ℤ) * M by
        rw [(Nat.sub_add_cancel hk₀_pos).symm, Nat.cast_add, Nat.cast_one]; ring] at hk₀_f
      obtain ⟨b, hb, _, _⟩ :=
        exists_cooperLowerTestPoint_between hU dvd_rfl hMpos hpos xs y₁ hk₁_t hk₀_f
      have hd_nn : 0 ≤ y₁ - b.eval xs - 1 := by linarith
      let r : ℕ := (y₁ - b.eval xs - 1).toNat
      refine ⟨_, ⟨b, hb, r, List.mem_range.mpr ((Int.toNat_lt hd_nn).mpr (by linarith)), rfl⟩, ?_⟩
      rw [eval_cooperSubstLast, show (b.addConst ((r + 1 : ℕ) : ℤ)).eval xs = y₁ by
        rw [LinTerm.eval_addConst, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hd_nn]; ring]
      exact hk₁_t

/-- Cooper's single-variable existential quantifier elimination over `ℤ` with explicit modulus
tracking on `PaperLib.FirstOrder.Presburger.CooperFormula`. -/
def cooperElimExistsZ {n : ℕ} (φ : CooperFormula (n + 1)) : CooperFormula n :=
  let φPos := cooperToNegFree false φ
  let D := cooperLastCoeffLcm φPos
  cooperElimUnit (CooperFormula.and (cooperScaleLast D φPos)
    (.dvd D (LinTerm.var (Fin.last n))))

/-- Semantic soundness of `cooperElimExistsZ` over `ℤ`. -/
@[simp, grind =] theorem eval_cooperElimExistsZ {n : ℕ} (φ : CooperFormula (n + 1))
    (xs : Fin n → ℤ) : (cooperElimExistsZ φ).eval xs ↔ ∃ z : ℤ, φ.eval (Fin.snoc xs z) := by
  dsimp only [cooperElimExistsZ]
  set φPos := cooperToNegFree false φ; set D := cooperLastCoeffLcm φPos
  have hDpos := cooperLastCoeffLcm_pos φPos
  have hpos := (cooperToNegFree_spec false φ (Fin.snoc xs 0)).1
  set ψ := CooperFormula.and (cooperScaleLast D φPos) (.dvd D (LinTerm.var (Fin.last n)))
  have hsc0 := cooperScaleLast_spec D (cooperModuliLcm φPos) hDpos hpos dvd_rfl dvd_rfl xs 0
  rw [eval_cooperElimUnit ψ ⟨hsc0.1, by simp [IsUnitLast, lastCoeff_var_last]⟩
    ⟨hsc0.2.1, hDpos⟩ xs]
  simp only [ψ, CooperFormula.eval_and]
  refine ⟨fun ⟨y, hs, hd⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rw [CooperFormula.eval_dvd, LinTerm.eval_var, Fin.snoc_last] at hd; obtain ⟨z, rfl⟩ := hd
    exact ⟨z, (cooperToNegFree_spec false φ _).2.1.mp
      ((cooperScaleLast_spec D (cooperModuliLcm φPos) hDpos hpos dvd_rfl dvd_rfl xs
        z).2.2.2.mp hs)⟩
  · refine ⟨(D : ℤ) * z, (cooperScaleLast_spec D (cooperModuliLcm φPos) hDpos hpos dvd_rfl dvd_rfl
      xs z).2.2.2.mpr ((cooperToNegFree_spec false φ _).2.1.mpr hz), ?_⟩
    rw [CooperFormula.eval_dvd, LinTerm.eval_var, Fin.snoc_last]; exact dvd_mul_right _ _

/-- Equivalence of `cooperElimExistsZ` with
`PaperLib.FirstOrder.Presburger.elimExistsZ` over `ℤ`. -/
theorem eval_cooperElimExistsZ_iff_elimExistsZ {n : ℕ} (φ : CooperFormula (n + 1))
    (xs : Fin n → ℤ) : (cooperElimExistsZ φ).eval xs ↔ (elimExistsZ φ).eval xs :=
  (eval_cooperElimExistsZ φ xs).trans (eval_elimExistsZ φ xs).symm

/-- Exact divisibility modulus growth bound under one step of `cooperElimExistsZ`. -/
theorem cooperModuliLcm_elimExistsZ_dvd {n : ℕ} (φ : CooperFormula (n + 1)) :
    cooperModuliLcm (cooperElimExistsZ φ) ∣ cooperLastCoeffLcm φ * cooperModuliLcm φ := by
  dsimp only [cooperElimExistsZ]
  set φPos := cooperToNegFree false φ; set D := cooperLastCoeffLcm φPos
  set ψ := CooperFormula.and (cooperScaleLast D φPos) (.dvd D (LinTerm.var (Fin.last n)))
  have hsc := cooperScaleLast_spec D (cooperModuliLcm φPos) (cooperLastCoeffLcm_pos φPos)
    (cooperToNegFree_spec false φ fun _ ↦ 0).1 dvd_rfl dvd_rfl (fun _ ↦ 0) 0
  have hψ_dvd : cooperModuliLcm ψ ∣ D * cooperModuliLcm φPos :=
    Nat.lcm_dvd hsc.2.2.1 (by rw [cooperModuliLcm, ite_eq_right_iff.mpr fun h ↦
      absurd h (Nat.ne_of_gt (cooperLastCoeffLcm_pos φPos))]; exact dvd_mul_right _ _)
  have hunit_dvd : cooperModuliLcm (cooperElimUnit ψ) ∣ cooperModuliLcm ψ := by
    refine Nat.lcm_dvd (cooperModuliLcm_disjList_dvd _ fun θ hθ ↦ ?_)
      (cooperModuliLcm_disjList_dvd _ fun θ hθ ↦ ?_)
    · rcases List.mem_map.mp hθ with ⟨_, _, rfl⟩; rw [cooperModuliLcm_cooperSubstLast]
      exact cooperModuliLcm_cooperMinusInf_dvd ψ
    · rcases List.mem_flatMap.mp hθ with ⟨_, _, hθ'⟩; rcases List.mem_map.mp hθ' with ⟨_, _, rfl⟩
      rw [cooperModuliLcm_cooperSubstLast]
  exact hunit_dvd.trans (hψ_dvd.trans (Nat.mul_dvd_mul
    (cooperLastCoeffLcm_toNegFree_dvd false φ) (cooperToNegFree_spec false φ fun _ ↦ 0).2.2))

/-- Numeric modulus growth bound under one step of `cooperElimExistsZ`. -/
theorem cooperModuliLcm_elimExistsZ_le {n : ℕ} (φ : CooperFormula (n + 1)) :
    cooperModuliLcm (cooperElimExistsZ φ) ≤ cooperLastCoeffLcm φ * cooperModuliLcm φ :=
  Nat.le_of_dvd (Nat.mul_pos (cooperLastCoeffLcm_pos φ) (cooperModuliLcm_pos φ))
    (cooperModuliLcm_elimExistsZ_dvd φ)

private lemma append_snoc_eq {α : Type*} {k n : ℕ} (w : Fin k → α) (xs : Fin n → α) (z : α) :
    Fin.append w (Fin.snoc xs z) = Fin.snoc (Fin.append w xs) z := by
  ext i; refine Fin.lastCases ?_ (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) i
  · change Fin.append w (Fin.snoc xs z) (Fin.natAdd k (Fin.last n)) = _
    rw [Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  · change Fin.append w (Fin.snoc xs z) (Fin.castAdd (n + 1) a) = _
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
  · change Fin.append w (Fin.snoc xs z) (Fin.natAdd k b.castSucc) = _
    rw [Fin.snoc_castSucc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

/-- Compiles any `presburgerDivLang` formula into an equivalent quantifier-free
`CooperFormula`. -/
def presburgerDivToCooper (k : ℕ) :
    ∀ {n : ℕ}, presburgerDivLang.BoundedFormula (Fin k) n → CooperFormula (k + n)
  | _, .falsum => .ff
  | _, .equal t₁ t₂ =>
    let d := (ofSplitTerm k _ t₁).sub (ofSplitTerm k _ t₂)
    .and (.lt (d.addConst (-1))) (.lt (d.neg.addConst (-1)))
  | _, @BoundedFormula.rel _ _ _ l R ts => match l, R with
    | 2, .lt => .lt ((ofSplitTerm k _ (ts 0)).sub (ofSplitTerm k _ (ts 1)))
    | 1, .dvd m => .dvd (m + 2) (ofSplitTerm k _ (ts 0))
  | _, .imp φ₁ φ₂ => .or (.not (presburgerDivToCooper k φ₁)) (presburgerDivToCooper k φ₂)
  | _, .all φ => .not (cooperElimExistsZ (.not (presburgerDivToCooper k φ)))

/-- Semantic equivalence of `presburgerDivToCooper` over `ℤ`. -/
@[simp, grind =] theorem eval_presburgerDivToCooper (k : ℕ) :
    ∀ {n : ℕ} (φ : presburgerDivLang.BoundedFormula (Fin k) n) (w : Fin k → ℤ) (xs : Fin n → ℤ),
      (presburgerDivToCooper k φ).eval (Fin.append w xs) ↔ φ.Realize w xs
  | _, .falsum, _, _ => by simp [presburgerDivToCooper, BoundedFormula.Realize]
  | _, .equal _ _, _, _ => by
    simp only [presburgerDivToCooper, CooperFormula.eval_and, CooperFormula.eval_lt,
      LinTerm.eval_addConst, LinTerm.eval_neg, LinTerm.eval_sub,
      eval_ofSplitTerm, BoundedFormula.Realize]; omega
  | _, @BoundedFormula.rel _ _ _ l R ts, w, xs => by
    match l, R with
    | 2, .lt =>
      simp only [presburgerDivToCooper, CooperFormula.eval_lt, LinTerm.eval_sub,
        eval_ofSplitTerm, BoundedFormula.Realize]
      exact sub_lt_zero
    | 1, .dvd m =>
      simp only [presburgerDivToCooper, CooperFormula.eval_dvd,
        eval_ofSplitTerm, BoundedFormula.Realize]
      rfl
  | _, .imp _ _, _, _ => by
    simp only [presburgerDivToCooper, CooperFormula.eval_or, CooperFormula.eval_not,
      eval_presburgerDivToCooper k, realize_imp, imp_iff_not_or]
  | _, .all _, w, xs => by
    simp only [presburgerDivToCooper, CooperFormula.eval_not,
      eval_cooperElimExistsZ, realize_all, not_exists, not_not]
    exact forall_congr' fun z ↦ by rw [← append_snoc_eq, eval_presburgerDivToCooper k]

/-- Single existential quantifier elimination for `presburgerDivLang` bounded formulas. -/
noncomputable def presburgerDivElimEx {α : Type*} {n : ℕ}
    (ψ : presburgerDivLang.BoundedFormula α (n + 1)) : presburgerDivLang.BoundedFormula α n := by
  classical
  let s := ψ.freeVarFinset; let e : ↥s ≃ Fin s.card := s.equivFin
  exact BoundedFormula.mapFreeVar (fun k ↦ (e.symm k).1) (cooperToSplitFormula s.card n
    (cooperElimExistsZ (@presburgerDivToCooper s.card (n + 1) (ψ.restrictFreeVar e))))

/-- Quantifier-freeness of `presburgerDivElimEx ψ`. -/
theorem isQF_presburgerDivElimEx {α : Type*} {n : ℕ}
    (ψ : presburgerDivLang.BoundedFormula α (n + 1)) : (presburgerDivElimEx ψ).IsQF :=
  BoundedFormula.IsQF.mapFreeVar _ (isQF_cooperToSplitFormula _ _ _)

private def closedTermVal (t : presburgerDivLang.Term Empty) : ℤ :=
  (ofSplitTerm 0 0 (t.relabel Empty.elim)).const

private lemma realize_closedTermVal (t : presburgerDivLang.Term Empty) (v : Empty → ℤ) :
    t.realize v = closedTermVal t := by
  have he := eval_ofSplitTerm (k := 0) (n := 0)
    (t.relabel Empty.elim) Fin.elim0 Fin.elim0
  have hv : Sum.elim (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 ∘ Empty.elim = v :=
    funext fun e ↦ Empty.elim e
  simpa [closedTermVal, LinTerm.eval_zero_vars, Term.realize_relabel, hv] using he.symm

/-- Computable Boolean decision procedure for `presburgerDivLang` sentences over `ℤ`. -/
def decidePresburgerDiv (φ : presburgerDivLang.Sentence) : Bool :=
  (presburgerDivToCooper 0 (BoundedFormula.mapFreeVar Empty.elim φ)).evalClosed

/-- Definitional unfolding of `decidePresburgerDiv`. -/
theorem decidePresburgerDiv_def (φ : presburgerDivLang.Sentence) :
    decidePresburgerDiv φ =
      (presburgerDivToCooper 0 (BoundedFormula.mapFreeVar Empty.elim φ)).evalClosed := by
  unfold decidePresburgerDiv; rfl

/-- Soundness and completeness of the computable Boolean decider `decidePresburgerDiv` over `ℤ`. -/
@[simp, grind =] theorem decidePresburgerDiv_iff (φ : presburgerDivLang.Sentence) :
    decidePresburgerDiv φ = true ↔ ℤ ⊨ φ := by
  rw [decidePresburgerDiv_def, CooperFormula.evalClosed_eq_true_iff]
  have hev := eval_presburgerDivToCooper 0 (BoundedFormula.mapFreeVar Empty.elim φ)
    Fin.elim0 Fin.elim0
  rw [show Fin.append (Fin.elim0 : Fin 0 → ℤ) (Fin.elim0 : Fin 0 → ℤ) = Fin.elim0 from
    funext fun i ↦ Fin.elim0 i] at hev
  rw [hev, Sentence.Realize, Formula.Realize, BoundedFormula.realize_mapFreeVar]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (M := ℤ) φ)
    (funext fun e ↦ Empty.elim e) (funext fun i ↦ Fin.elim0 i))

/-- Computable `DecidablePred` instance for `presburgerDivLang` sentence satisfaction in `ℤ`. -/
@[instance_reducible] def decidableRealizePresburgerDiv :
    DecidablePred (fun φ : presburgerDivLang.Sentence ↦ ℤ ⊨ φ) :=
  fun φ ↦ decidable_of_iff (decidePresburgerDiv φ = true) (decidePresburgerDiv_iff φ)

private lemma completeTheory_sentence_iff {L : Language.{0, 0}} (M₀ : Type) [L.Structure M₀]
    (M : (L.completeTheory M₀).ModelType.{0, 0, 0}) (σ : L.Sentence) : (M : Type) ⊨ σ ↔ M₀ ⊨ σ := by
  by_cases h : M₀ ⊨ σ
  · exact iff_of_true (Theory.realize_sentence_of_mem (L.completeTheory M₀) h) h
  · exact iff_of_false ((Sentence.realize_not (M : Type)).mp
      (Theory.realize_sentence_of_mem (L.completeTheory M₀) ((Sentence.realize_not M₀).mpr h))) h

private lemma realize_alls_relabel_inr {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    {k n : ℕ} (θ : L.BoundedFormula (Fin k) n) :
    M ⊨ (θ.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls ↔
      ∀ (w : Fin k → M) (xs : Fin n → M), θ.Realize w xs := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_relabel,
    Sum.elim_comp_inr]
  refine ⟨fun h w xs ↦ ?_, fun h tup ↦ h (tup ∘ Fin.castAdd n) (tup ∘ Fin.natAdd k)⟩
  have hwx := h (Fin.append w xs)
  rwa [show Fin.append w xs ∘ Fin.castAdd n = w from funext (Fin.append_left w xs),
    show Fin.append w xs ∘ Fin.natAdd k = xs from funext (Fin.append_right w xs)] at hwx

/-- Effective quantifier elimination bundle for `presburgerDivTheory`. -/
noncomputable def presburgerDivEffectiveQE : presburgerDivTheory.EffectiveQE :=
  Theory.EffectiveQE.ofElimEx presburgerDivElimEx
    (fun t₁ t₂ ↦ decide (closedTermVal t₁ = closedTermVal t₂))
    (fun {_} R ts ↦ match R with
      | .lt => decide (closedTermVal (ts 0) < closedTermVal (ts 1))
      | .dvd m => decide (((m + 2 : ℕ) : ℤ) ∣ closedTermVal (ts 0)))

/-- Soundness of `presburgerDivEffectiveQE` on every model of `presburgerDivTheory`. -/
theorem isSound_presburgerDivEffectiveQE : presburgerDivEffectiveQE.IsSound := by
  refine Theory.EffectiveQE.IsSound.ofElimEx _ (fun _ _ ↦ isQF_presburgerDivElimEx _) ?_ _ _ ?_ ?_
  · intro α n ψ _ M v xs; classical
    let s := ψ.freeVarFinset; let e : ↥s ≃ Fin s.card := s.equivFin
    let ψ₀ := ψ.restrictFreeVar e; let g : Fin s.card → α := fun k ↦ (e.symm k).1
    let χ₀ := cooperToSplitFormula s.card n
      (cooperElimExistsZ (@presburgerDivToCooper s.card (n + 1) ψ₀))
    have hZ : ℤ ⊨ ((ψ₀.ex.iff χ₀).relabel (Sum.inr : Fin s.card → Empty ⊕ Fin s.card)).alls := by
      rw [realize_alls_relabel_inr]; intro w zs
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_ex, χ₀,
        realize_cooperToSplitFormula, eval_cooperElimExistsZ]
      exact exists_congr fun z ↦ by rw [← append_snoc_eq, eval_presburgerDivToCooper]
    have hM := (completeTheory_sentence_iff ℤ M _).mpr hZ
    rw [realize_alls_relabel_inr] at hM; have hMvg := hM (v ∘ g) xs
    have hrest : ψ₀.ex.Realize (v ∘ g) xs ↔ ψ.ex.Realize v xs := by
      simp only [BoundedFormula.realize_ex]
      exact exists_congr fun z ↦ BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])
    have helim : χ₀.Realize (v ∘ g) xs ↔ (presburgerDivElimEx ψ).Realize v xs := by
      dsimp only [presburgerDivElimEx, χ₀, s, e, g]
      exact (BoundedFormula.realize_mapFreeVar g χ₀ v xs).symm
    rw [BoundedFormula.realize_iff] at hMvg ⊢; exact hrest.symm.trans (hMvg.trans helim)
  · intro t₁ t₂ M
    have hσ := completeTheory_sentence_iff ℤ M (t₁.equal t₂)
    simp only [Sentence.Realize, Formula.realize_equal, realize_closedTermVal] at hσ
    rw [decide_eq_true_eq]; exact hσ
  · intro l R ts M
    have hσ := completeTheory_sentence_iff ℤ M (R.boundedFormula (fun i ↦ (ts i).relabel Sum.inl))
    have hd : ∀ {N : Type} (d : Empty → N) (z : Fin 0 → N), Sum.elim d z ∘ Sum.inl = d :=
      fun _ _ ↦ funext fun e ↦ Empty.elim e
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel,
      hd, realize_closedTermVal] at hσ
    cases R <;> rw [decide_eq_true_eq] <;> exact hσ

/-- **Cooper Quantifier Elimination for Signed Presburger Divisibility**: quantifier elimination,
completeness, effective QE, exact single-step modulus growth bound, and decidability witnesses for
`Th(ℤ, 0, 1, +, -, <, (D_m)_{m ≥ 2})`. -/
theorem cooperElimination_presburgerDivisibility_qe :
    presburgerDivTheory.HasQuantifierElimination ∧ presburgerDivTheory.IsComplete ∧
      Structure.HasQuantifierElimination presburgerDivLang ℤ ∧
      Nonempty presburgerDivTheory.EffectiveQE ∧
      (∀ (n : ℕ) (φ : CooperFormula (n + 1)),
        cooperModuliLcm (cooperElimExistsZ φ) ∣
          cooperLastCoeffLcm φ * cooperModuliLcm φ ∧
        cooperModuliLcm (cooperElimExistsZ φ) ≤
          cooperLastCoeffLcm φ * cooperModuliLcm φ) ∧
      (∃ φ : presburgerDivLang.Sentence, decidePresburgerDiv φ = true ∧ ℤ ⊨ φ) ∧
      (∃ ψ : presburgerDivLang.Sentence, decidePresburgerDiv ψ = false ∧ ¬ (ℤ ⊨ ψ)) := by
  have : ℤ ⊨ presburgerDivTheory := ⟨fun _ h ↦ h⟩
  have hQE := presburgerDivEffectiveQE.hasQuantifierElimination isSound_presburgerDivEffectiveQE
  refine ⟨hQE, presburgerDivEffectiveQE.isComplete isSound_presburgerDivEffectiveQE
    (Theory.Model.isSatisfiable ℤ), hQE.structure_of_model ℤ, ⟨presburgerDivEffectiveQE⟩,
    fun _ φ ↦ ⟨cooperModuliLcm_elimExistsZ_dvd φ,
      cooperModuliLcm_elimExistsZ_le φ⟩, ?_, ?_⟩
  · let t2 := pdivAdd (Term.var (Sum.inr 0 : Empty ⊕ Fin 1)) (Term.var (Sum.inr 0))
    let φ : presburgerDivLang.Sentence := ∃' (t2.bdEqual (pdivAdd (pdivAdd pdivOne pdivOne)
      (pdivAdd (pdivAdd pdivOne pdivOne) (pdivAdd pdivOne pdivOne))))
    have hZ : ℤ ⊨ φ := by
      simp only [φ, t2, Sentence.Realize, Formula.Realize, realize_ex, realize_bdEqual,
        realize_pdivAdd, Term.realize_var, realize_pdivOne]; exact ⟨3, rfl⟩
    exact ⟨φ, (decidePresburgerDiv_iff φ).mpr hZ, hZ⟩
  · let t2 := pdivAdd (Term.var (Sum.inr 0 : Empty ⊕ Fin 1)) (Term.var (Sum.inr 0))
    let ψ : presburgerDivLang.Sentence := ∃' (t2.bdEqual pdivOne)
    have hZ : ¬ (ℤ ⊨ ψ) := by
      simp only [ψ, t2, Sentence.Realize, Formula.Realize, realize_ex, realize_bdEqual,
        realize_pdivAdd, Term.realize_var, realize_pdivOne]; rintro ⟨x, hx⟩; omega
    exact ⟨ψ, Bool.eq_false_iff.mpr fun h ↦ hZ ((decidePresburgerDiv_iff ψ).mp h), hZ⟩

/-! ### 2. Ginsburg–Spanier Ultimate Periodicity for Presburger Subsets -/

private lemma cooperFormula1_ultimatelyPeriodic (φ : CooperFormula 1) :
    ∃ k : ℕ, ∀ p : ℕ, cooperModuliLcm φ ∣ p → ∀ x : ℕ, k ≤ x →
      (φ.eval ![(x : ℤ)] ↔ φ.eval ![(x + p : ℤ)]) := by
  induction φ with
  | tt | ff => exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | lt t =>
    refine ⟨t.const.natAbs + 1, fun p _ x hx ↦ ?_⟩
    have hxa : (t.const.natAbs : ℤ) + 1 ≤ x := by exact_mod_cast hx
    have hpZ : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    simp only [CooperFormula.eval_lt, LinTerm.eval_def, Fin.sum_univ_one, Matrix.cons_val_zero]
    rcases lt_trichotomy (t.coeff 0) 0 with ha | ha | ha
    · have : t.coeff 0 * (x : ℤ) ≤ -(x : ℤ) := by nlinarith
      have : t.coeff 0 * ((x : ℤ) + p) ≤ -(x : ℤ) := by nlinarith
      have : -t.const ≤ (t.const.natAbs : ℤ) := by rw [← Int.natAbs_neg]; exact Int.le_natAbs
      exact iff_of_true (by omega) (by omega)
    · simp [ha]
    · have : (x : ℤ) ≤ t.coeff 0 * (x : ℤ) := by nlinarith
      have : (x : ℤ) ≤ t.coeff 0 * ((x : ℤ) + p) := by nlinarith
      have : t.const ≤ (t.const.natAbs : ℤ) := Int.le_natAbs
      exact iff_of_false (by omega) (by omega)
  | dvd m t =>
    by_cases hm : m = 0
    · refine ⟨t.const.natAbs + 1, fun p _ x hx ↦ ?_⟩
      simp only [CooperFormula.eval_dvd, hm, Nat.cast_zero, zero_dvd_iff, LinTerm.eval_def,
        Fin.sum_univ_one, Matrix.cons_val_zero]
      by_cases ha : t.coeff 0 = 0
      · simp [ha]
      · have hne : ∀ y : ℕ, t.const.natAbs + 1 ≤ y → t.const + t.coeff 0 * (y : ℤ) ≠ 0 := by
          intro y hy h; have : 1 ≤ (t.coeff 0).natAbs := Int.natAbs_pos.mpr ha
          have : t.const.natAbs < (t.coeff 0 * (y : ℤ)).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]; nlinarith
          have h3 := congrArg Int.natAbs (eq_neg_of_add_eq_zero_right h)
          rw [Int.natAbs_neg] at h3; omega
        exact iff_of_false (hne x hx) (hne (x + p) (by omega))
    · refine ⟨0, fun p hp x _ ↦ ?_⟩
      have hmp : (m : ℤ) ∣ p :=
        Int.ofNat_dvd.mpr (by simpa [cooperModuliLcm, hm] using hp)
      simp only [CooperFormula.eval_dvd, LinTerm.eval_def, Fin.sum_univ_one, Matrix.cons_val_zero]
      rw [mul_add, ← add_assoc, Int.dvd_add_left (dvd_mul_of_dvd_right hmp _)]
  | and _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁; obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂, fun p hp x hx ↦ ?_⟩
    have e1 := h₁ p ((Nat.dvd_lcm_left _ _).trans hp) x ((le_max_left _ _).trans hx)
    have e2 := h₂ p ((Nat.dvd_lcm_right _ _).trans hp) x ((le_max_right _ _).trans hx)
    simp only [CooperFormula.eval_and, e1, e2]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁; obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂, fun p hp x hx ↦ ?_⟩
    have e1 := h₁ p ((Nat.dvd_lcm_left _ _).trans hp) x ((le_max_left _ _).trans hx)
    have e2 := h₂ p ((Nat.dvd_lcm_right _ _).trans hp) x ((le_max_right _ _).trans hx)
    simp only [CooperFormula.eval_or, e1, e2]
  | not _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k, fun p hp x hx ↦ by simp only [CooperFormula.eval_not, h p hp x hx]⟩

private def pdivNatTerm {β : Type*} : ℕ → presburgerDivLang.Term β
  | 0 => pdivZero
  | n + 1 => pdivAdd (pdivNatTerm n) pdivOne

private lemma realize_pdivNatTerm {β : Type*} (n : ℕ) (v : β → ℤ) :
    (pdivNatTerm n).realize v = (n : ℤ) := by
  induction n with
  | zero => simp [pdivNatTerm]
  | succ _ ih => simp [pdivNatTerm, ih]

/-- **Ginsburg–Spanier Ultimate Periodicity Theorem**: `Language.presburger` definability in `ℕ`,
`presburgerDivLang` definability of the `ℤ`-image `(Nat.cast : ℕ → ℤ) '' S`, ultimate periodicity,
and finite-prefix plus residue-class decomposition modulo `p > 0` are all equivalent. -/
theorem presburgerUnarySubset_ultimatelyPeriodic_iff (S : Set ℕ) :
    ((∅ : Set ℕ).Definable₁ Language.presburger S ↔
      (∅ : Set ℤ).Definable₁ presburgerDivLang ((Nat.cast : ℕ → ℤ) '' S)) ∧
    ((∅ : Set ℤ).Definable₁ presburgerDivLang ((Nat.cast : ℕ → ℤ) '' S) ↔
      ∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, x ∈ S ↔ x + p ∈ S) ∧
    ((∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, x ∈ S ↔ x + p ∈ S) ↔
      ∃ (k p : ℕ) (P R : Finset ℕ), 0 < p ∧ (∀ x ∈ P, x < k) ∧ (∀ r ∈ R, r < p) ∧
        ∀ x : ℕ, x ∈ S ↔ (x < k ∧ x ∈ P) ∨ (k ≤ x ∧ x % p ∈ R)) := by
  classical
  have hCD : (∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, x ∈ S ↔ x + p ∈ S) ↔
      ∃ (k p : ℕ) (P R : Finset ℕ), 0 < p ∧ (∀ x ∈ P, x < k) ∧ (∀ r ∈ R, r < p) ∧
        ∀ x : ℕ, x ∈ S ↔ (x < k ∧ x ∈ P) ∨ (k ≤ x ∧ x % p ∈ R) := by
    refine ⟨?_, fun ⟨k, p, _, _, hp, _, _, hdec⟩ ↦ ⟨k, p, hp, fun x hx ↦ by
      have hxp : k ≤ x + p := by omega
      simp [hdec x, hdec (x + p), not_lt.mpr hx, not_lt.mpr hxp, hx, hxp]⟩⟩
    rintro ⟨k, p, hp, hper⟩
    have hmul : ∀ q x, k ≤ x → (x ∈ S ↔ x + q * p ∈ S) := fun q ↦ by
      induction q with
      | zero => intro _ _; simp
      | succ q ih =>
        intro x hx
        exact (ih x hx).trans (by rw [add_mul, one_mul, ← add_assoc]; exact hper _ (by omega))
    refine ⟨k, p, (Finset.range k).filter (· ∈ S),
      (Finset.range p).filter (fun r ↦ ∃ m ∈ Finset.Ico k (k + p), m % p = r ∧ m ∈ S),
      hp, fun x hx ↦ Finset.mem_range.mp (Finset.mem_filter.mp hx).1,
      fun r hr ↦ Finset.mem_range.mp (Finset.mem_filter.mp hr).1, fun x ↦ ?_⟩
    by_cases hxk : x < k
    · simp [hxk, not_le.mpr hxk, Finset.mem_filter, Finset.mem_range]
    · have hkx : k ≤ x := not_lt.mp hxk; let q := (x - k) / p; let m := x - q * p
      have hqp := Nat.div_mul_le_self (x - k) p
      have hdm : x - k = q * p + (x - k) % p := by
        simpa [q, mul_comm] using (Nat.div_add_mod (x - k) p).symm
      have hm_lt : m < k + p := by have := Nat.mod_lt (x - k) hp; omega
      have hm_mod : m % p = x % p := by
        conv_rhs => rw [show x = m + q * p by omega, Nat.add_mul_mod_self_right]
      have hx_m : x ∈ S ↔ m ∈ S := (show x = m + q * p by omega) ▸ (hmul q m (by omega)).symm
      simp only [hxk, false_and, false_or, hkx, true_and, Finset.mem_filter, Finset.mem_range,
        Nat.mod_lt x hp, Finset.mem_Ico]
      refine hx_m.trans ⟨fun hmS ↦ ⟨m, ⟨by omega, hm_lt⟩, hm_mod, hmS⟩, ?_⟩
      rintro ⟨m', ⟨hm'1, hm'2⟩, hm'mod, hm'S⟩
      obtain ⟨q', hq'⟩ := Int.modEq_iff_dvd.mp (show (m' : ℤ) ≡ (m : ℤ) [ZMOD p] by
        simpa [Int.ModEq, Int.natCast_mod] using
          congrArg (Nat.cast : ℕ → ℤ) (hm'mod.trans hm_mod.symm)).symm
      have hpZ : (0 : ℤ) < p := Nat.cast_pos.mpr hp
      have hq0 : q' = 0 := by
        nlinarith [show -(p : ℤ) < (m' : ℤ) - m by omega, show (m' : ℤ) - m < p by omega]
      rw [show m = m' by rw [hq0, mul_zero] at hq'; omega]; exact hm'S
  have hDB : (∃ (k p : ℕ) (P R : Finset ℕ), 0 < p ∧ (∀ x ∈ P, x < k) ∧ (∀ r ∈ R, r < p) ∧
      ∀ x : ℕ, x ∈ S ↔ (x < k ∧ x ∈ P) ∨ (k ≤ x ∧ x % p ∈ R)) →
      (∅ : Set ℤ).Definable₁ presburgerDivLang ((Nat.cast : ℕ → ℤ) '' S) := by
    rintro ⟨k, p, P, R, hp, hPk, hRp, hdec⟩
    let v0 : presburgerDivLang.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
    let leF (a b : presburgerDivLang.Term (Fin 1 ⊕ Fin 0)) : presburgerDivLang.Formula (Fin 1) :=
      a.bdEqual b ⊔ pdivLt a b
    let modF (r : ℕ) : presburgerDivLang.Formula (Fin 1) :=
      if 2 ≤ p then pdivDvd (p - 2) (pdivAdd v0 (pdivNeg (pdivNatTerm r))) else ⊤
    let φ : presburgerDivLang.Formula (Fin 1) := leF pdivZero v0 ⊓
      (listSup (P.toList.map fun c ↦ v0.bdEqual (pdivNatTerm c)) ⊔
        (leF (pdivNatTerm k) v0 ⊓ listSup (R.toList.map modF)))
    refine Set.empty_definable_iff.mpr ⟨φ, ?_⟩; ext w
    have hle : ∀ (a b : presburgerDivLang.Term (Fin 1 ⊕ Fin 0)) (xs : Fin 0 → ℤ),
        BoundedFormula.Realize (leF a b) w xs ↔
          a.realize (Sum.elim w xs) ≤ b.realize (Sum.elim w xs) :=
      fun _ _ _ ↦ by simp [leF, le_iff_eq_or_lt]
    have hφ : φ.Realize w ↔ 0 ≤ w 0 ∧ ((∃ c ∈ P, w 0 = (c : ℤ)) ∨
        ((k : ℤ) ≤ w 0 ∧ ∃ r ∈ R, (modF r).Realize w)) := by
      simp only [φ, v0, Formula.Realize, realize_inf, realize_sup, hle, realize_pdivZero,
        Term.realize_var, Sum.elim_inl, realize_pdivNatTerm, BoundedFormula.realize_listSup,
        List.mem_map, Finset.mem_toList, exists_exists_and_eq_and, realize_bdEqual]
    change (w 0 ∈ (Nat.cast : ℕ → ℤ) '' S) ↔ φ.Realize w
    rw [show (w 0 ∈ (Nat.cast : ℕ → ℤ) '' S) ↔ ∃ n ∈ S, (n : ℤ) = w 0 from Iff.rfl, hφ]
    constructor
    · rintro ⟨n, hnS, hnw⟩; refine ⟨by omega, ?_⟩
      rcases (hdec n).mp hnS with ⟨_, hnP⟩ | ⟨_, hnR⟩
      · exact Or.inl ⟨n, hnP, by omega⟩
      · refine Or.inr ⟨by omega, n % p, hnR, ?_⟩
        by_cases hp2 : 2 ≤ p
        · simp only [modF, hp2, ↓reduceIte, Formula.Realize, realize_pdivDvd, realize_pdivAdd, v0,
            Term.realize_var, Sum.elim_inl, realize_pdivNeg, realize_pdivNatTerm]
          have hdiv : ((p - 2 + 2 : ℕ) : ℤ) = p := by omega
          have hmod : (n : ℤ) - ((n % p : ℕ) : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) := by
            have := Nat.div_add_mod n p; omega
          rw [hdiv, ← hnw, ← sub_eq_add_neg, hmod]; exact dvd_mul_right _ _
        · simp [modF, hp2]
    · rintro ⟨hw0, ⟨c, hcP, hwc⟩ | ⟨_, r, hrR, hmod⟩⟩
      · exact ⟨c, (hdec c).mpr (Or.inl ⟨hPk c hcP, hcP⟩), hwc.symm⟩
      · refine ⟨(w 0).toNat, (hdec _).mpr (Or.inr ⟨by omega, ?_⟩), Int.toNat_of_nonneg hw0⟩
        by_cases hp2 : 2 ≤ p
        · simp only [modF, hp2, ↓reduceIte, Formula.Realize, realize_pdivDvd, realize_pdivAdd, v0,
            Term.realize_var, Sum.elim_inl, realize_pdivNeg, realize_pdivNatTerm] at hmod
          have hdiv : ((p - 2 + 2 : ℕ) : ℤ) = p := by omega
          rw [hdiv] at hmod; obtain ⟨q, hq⟩ := hmod
          have hr_lt : (r : ℤ) < p := by exact_mod_cast hRp r hrR
          have hqnn : 0 ≤ q := by nlinarith
          have heq : (w 0).toNat = p * q.toNat + r := by
            zify; rw [Int.toNat_of_nonneg hw0, Int.toNat_of_nonneg hqnn]; linarith
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (hRp r hrR)]; exact hrR
        · have : p = 1 ∧ r = 0 := ⟨by omega, by have := hRp r hrR; omega⟩
          rw [this.1, Nat.mod_one, ← this.2]; exact hrR
  have hBC : (∅ : Set ℤ).Definable₁ presburgerDivLang ((Nat.cast : ℕ → ℤ) '' S) →
      ∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, x ∈ S ↔ x + p ∈ S := by
    intro hDef; obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp hDef
    let θ := presburgerDivToCooper 1 φ
    have hθ : ∀ n : ℕ, n ∈ S ↔ θ.eval ![(n : ℤ)] := fun n ↦ by
      have h2 := eval_presburgerDivToCooper 1 φ ![(n : ℤ)] (fun _ ↦ 0)
      rw [show Fin.append ![(n : ℤ)] (fun _ : Fin 0 ↦ (0 : ℤ)) = ![(n : ℤ)] from
        funext fun i ↦ by fin_cases i; rfl] at h2
      have hmem : φ.Realize ![(n : ℤ)] ↔ (n : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' S := by
        change ![(n : ℤ)] ∈ Set.ofPred φ.Realize ↔ _; rw [← hφ]; rfl
      exact ⟨fun hnS ↦ h2.mpr ((congrArg (BoundedFormula.Realize φ ![(n : ℤ)])
          (Subsingleton.elim _ _)).mp (hmem.mpr ⟨n, hnS, rfl⟩)),
        fun hθn ↦ by obtain ⟨m, hm, hmn⟩ := hmem.mp ((congrArg (BoundedFormula.Realize φ ![(n : ℤ)])
          (Subsingleton.elim _ _)).mpr (h2.mp hθn)); exact Int.ofNat.inj hmn ▸ hm⟩
    obtain ⟨k, hk⟩ := cooperFormula1_ultimatelyPeriodic θ
    exact ⟨k, cooperModuliLcm θ, cooperModuliLcm_pos θ, fun x hx ↦
      (hθ x).trans ((hk (cooperModuliLcm θ) dvd_rfl x hx).trans (hθ _).symm)⟩
  have hAC : (∅ : Set ℕ).Definable₁ Language.presburger S ↔
      ∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, x ∈ S ↔ x + p ∈ S :=
    FirstOrder.Language.presburger.definable₁_iff_ultimately_periodic
  have hBC_iff : (∅ : Set ℤ).Definable₁ presburgerDivLang ((Nat.cast : ℕ → ℤ) '' S) ↔
      ∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, x ∈ S ↔ x + p ∈ S := ⟨hBC, fun h ↦ hDB (hCD.mp h)⟩
  exact ⟨hAC.trans hBC_iff.symm, hBC_iff, hCD⟩

private lemma orderedPresburger_definable₁_iff (S : Set ℕ) :
    (∅ : Set ℕ).Definable₁ Language.orderedPresburger S ↔
      (∅ : Set ℕ).Definable₁ Language.presburger S :=
  FirstOrder.OrderedPresburger.definable₁_orderedPresburger_iff_definable₁_presburger

/-- Positive (`{n | 2 ∣ n}`) and negative (`{n | ∃ x, n = x * x}`, `{p | Nat.Prime p}`)
definability witnesses for Ginsburg–Spanier ultimate periodicity. -/
private theorem presburgerUnary_even_square_prime_witnesses :
    ((∅ : Set ℕ).Definable₁ Language.presburger {n : ℕ | 2 ∣ n} ∧
      (∅ : Set ℤ).Definable₁ presburgerDivLang ((Nat.cast : ℕ → ℤ) '' {n : ℕ | 2 ∣ n})) ∧
    ¬ (∅ : Set ℕ).Definable₁ Language.presburger {n : ℕ | ∃ x : ℕ, n = x * x} ∧
    ¬ (∅ : Set ℕ).Definable₁ Language.presburger {p : ℕ | Nat.Prime p} := by
  have heven : ∃ k : ℕ, ∃ p > 0, ∀ x ≥ k, (x ∈ {n : ℕ | 2 ∣ n} ↔ x + p ∈ {n : ℕ | 2 ∣ n}) :=
    ⟨0, 2, by omega, fun x _ ↦ by simp [Nat.dvd_add_self_right]⟩
  have hsq : ¬ (∅ : Set ℕ).Definable₁ Language.presburger {n : ℕ | ∃ x : ℕ, n = x * x} := by
    rw [← orderedPresburger_definable₁_iff]
    exact FirstOrder.OrderedPresburger.squares_not_definable₁_orderedPresburger
  have hpr : ¬ (∅ : Set ℕ).Definable₁ Language.presburger {p : ℕ | Nat.Prime p} := by
    rw [← orderedPresburger_definable₁_iff]
    exact FirstOrder.OrderedPresburger.primes_not_definable₁_orderedPresburger
  have hiff := presburgerUnarySubset_ultimatelyPeriodic_iff {n : ℕ | 2 ∣ n}
  exact ⟨⟨(hiff.1.trans hiff.2.1).mpr heven, hiff.2.1.mpr heven⟩, hsq, hpr⟩

end PaperLib.ModelTheory.ScottKPTCooper
