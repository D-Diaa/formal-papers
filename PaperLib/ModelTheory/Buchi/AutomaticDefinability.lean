module

public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.ModelTheory.Buchi.Decidability
public import PaperLib.ModelTheory.Buchi.Language
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import TauCeti.Computability.AutomaticSequence

import PaperLib.ModelTheory.Buchi.Definability
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Constructive Büchi Definability of $b$-Automatic Sequences

This module formalizes the constructive Bruyère–Hansel–Michaux–Villemaire correspondence between
effective finite automata with output (`FirstOrder.Buchi.FinDFAO`) and first-order formulas in
Büchi arithmetic $\langle \mathbb{N}, 0, S, +, V_b \rangle$ ($b \ge 2$) over
`FirstOrder.Language.buchi`:

1. **Effective `FinDFAO` wrapper (`FinDFAO`)**: thin wrapper pairing `FinDFA (Fin b)` with a state
   output map `Fin dfa.stateCount → Δ`, embedding into `TauCeti.DFAO`, characterizing
   `TauCeti.IsAutomatic b`, and inheriting a canonical `Primcodable` instance via
   `FinDFA.equivTableCode`.
2. **Power and run-encoding formulas (`isPowFormula`, `digitFormula`, `digitFormulaAt`)**:
   first-order definitions of base-$b$ powers and accepting automaton runs built from
   `FirstOrder.Buchi.digitEqFormula`, `FirstOrder.Buchi.ltUnivFormula`,
   `FirstOrder.Buchi.leFormula`, and `FirstOrder.Language.BoundedFormula.exsN`, with soundness
   and completeness theorems `realize_digitFormula_iff` and `realize_digitFormulaAt_iff`.
3. **Effective Gödel coding (`computable_encodeBoundedFormula_digitFormula`,
   `computable_encodeBoundedFormula_digitFormulaAt`)**: computable (primitive recursive) synthesis
   of Gödel codes of `digitFormula` and `digitFormulaAt` directly from `FinDFAO b ℕ` table codes.

All theorems in this module hold under standard Lean axioms.

## Main declarations

* `FirstOrder.Buchi.FinDFAO`, `FirstOrder.Buchi.FinDFAO.toDFAO`,
  `FirstOrder.Buchi.FinDFAO.toSeq`, `FirstOrder.Buchi.FinDFAO.equivFinDFAList`,
  `FirstOrder.Buchi.FinDFAO.instPrimcodable`, `FirstOrder.Buchi.FinDFAO.isAutomatic_toSeq`,
  `FirstOrder.Buchi.isAutomatic_iff_exists_finDFAO`.
* `FirstOrder.Buchi.isPowFormula`, `FirstOrder.Buchi.isPowFormula_def`,
  `FirstOrder.Buchi.realize_isPowFormula_iff`.
* `FirstOrder.Buchi.digitFormula`, `FirstOrder.Buchi.digitFormulaAt`,
  `FirstOrder.Buchi.digitFormulaAt_def`, `FirstOrder.Buchi.realize_digitFormula_iff`,
  `FirstOrder.Buchi.realize_digitFormulaAt_iff`.
* `FirstOrder.Buchi.computable_encodeBoundedFormula_digitFormula`,
  `FirstOrder.Buchi.computable_encodeBoundedFormula_digitFormulaAt`.
* Concrete witnesses: `FirstOrder.Buchi.realize_digitFormulaAt_const_one`,
  `FirstOrder.Buchi.not_realize_digitFormulaAt_const_zero`,
  `FirstOrder.Buchi.realize_digitFormulaAt_parity_three`.
-/

public section

namespace FirstOrder.Buchi

open FirstOrder FirstOrder.Language

/-! ### 1. Effective Finite Automata with Output (`FinDFAO`) -/

/-- A deterministic finite automaton with output over alphabet `Fin b` and output type `Δ`,
equipping a `FinDFA (Fin b)` with a state-output map `output : Fin dfa.stateCount → Δ`. -/
structure FinDFAO (b : ℕ) (Δ : Type*) where
  /-- Underlying `Fin`-indexed deterministic finite automaton over `Fin b`. -/
  dfa : FinDFA (Fin b)
  /-- Output value assigned to each automaton state. -/
  output : Fin dfa.stateCount → Δ

namespace FinDFAO

variable {b : ℕ} {Δ : Type*}

/-- Converts `M : FinDFAO b Δ` to a `TauCeti.DFAO (Fin b) (Fin M.dfa.stateCount) Δ`. -/
def toDFAO (M : FinDFAO b Δ) : TauCeti.DFAO (Fin b) (Fin M.dfa.stateCount) Δ where
  step := M.dfa.step; start := M.dfa.start; output := M.output

/-- Definitional unfolding of `FinDFAO.toDFAO`. -/
theorem toDFAO_def (M : FinDFAO b Δ) :
    M.toDFAO = ⟨M.dfa.step, M.dfa.start, M.output⟩ := by rfl

@[simp, grind =] theorem toDFAO_step (M : FinDFAO b Δ) (q : Fin M.dfa.stateCount) (c : Fin b) :
    M.toDFAO.step q c = M.dfa.step q c := by rfl

@[simp, grind =] theorem toDFAO_start (M : FinDFAO b Δ) :
    M.toDFAO.start = M.dfa.start := by rfl

@[simp, grind =] theorem toDFAO_output (M : FinDFAO b Δ) (q : Fin M.dfa.stateCount) :
    M.toDFAO.output q = M.output q := by rfl

@[simp, grind =] theorem evalFrom_toDFAO (M : FinDFAO b Δ) (q : Fin M.dfa.stateCount)
    (w : List (Fin b)) : M.toDFAO.evalFrom q w = M.dfa.evalFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp [ih]

@[simp, grind =] theorem eval_toDFAO (M : FinDFAO b Δ) (w : List (Fin b)) :
    M.toDFAO.eval w = M.dfa.eval w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, FinDFA.eval_def, evalFrom_toDFAO, toDFAO_start]

/-- The base-`b` sequence computed by `M : FinDFAO b Δ` on least-significant-digit-first words
`(Nat.digits b n).map (Fin.ofNat b)` (returning `M.output M.dfa.start` when `b = 0`). -/
def toSeq (M : FinDFAO b Δ) (n : ℕ) : Δ :=
  if hb : b = 0 then M.output M.dfa.start
  else have : NeZero b := ⟨hb⟩; M.output (M.dfa.eval ((Nat.digits b n).map (Fin.ofNat b)))

/-- Definitional unfolding of `FinDFAO.toSeq` for nonzero bases `b`. -/
theorem toSeq_def [NeZero b] (M : FinDFAO b Δ) (n : ℕ) :
    M.toSeq n = M.output (M.dfa.eval ((Nat.digits b n).map (Fin.ofNat b))) := by
  rw [toSeq]
  split_ifs with hb
  · exact absurd hb (NeZero.ne b)
  · rfl

/-- `M.toSeq n` coincides with evaluation via `M.toDFAO`. -/
theorem toSeq_eq_toDFAO [NeZero b] (M : FinDFAO b Δ) (n : ℕ) :
    M.toSeq n = M.toDFAO.output (M.toDFAO.eval ((Nat.digits b n).map (Fin.ofNat b))) := by
  rw [toSeq_def, eval_toDFAO, toDFAO_output]

/-- Equivalence between `FinDFAO b Δ` and pairs `(D, outs)` of a `FinDFA (Fin b)` and a
length-matched output list `outs : List Δ`. -/
def equivFinDFAList (b : ℕ) (Δ : Type*) :
    FinDFAO b Δ ≃ { p : FinDFA (Fin b) × List Δ // p.2.length = p.1.stateCount } where
  toFun M := ⟨(M.dfa, List.ofFn M.output), List.length_ofFn⟩
  invFun c := { dfa := c.1.1, output := fun q ↦ c.1.2[q.val]'(c.2.symm ▸ q.isLt) }
  left_inv M := by
    rcases M with ⟨d, out⟩; dsimp only; congr 1; funext q; simp [List.getElem_ofFn]
  right_inv c := by
    rcases c with ⟨⟨d, l⟩, hl⟩; apply Subtype.ext; dsimp only; ext1
    · rfl
    · refine List.ext_getElem (by simp [hl]) fun i _ _ ↦ ?_; simp [List.getElem_ofFn]

/-- Unfolding of `equivFinDFAList` on `M : FinDFAO b Δ`. -/
theorem equivFinDFAList_apply (b : ℕ) (Δ : Type*) (M : FinDFAO b Δ) :
    (equivFinDFAList b Δ M).1 = (M.dfa, List.ofFn M.output) := by rfl

private lemma primrecPred_finDFAList (b : ℕ) (Δ : Type*) [Primcodable Δ] :
    PrimrecPred fun p : FinDFA (Fin b) × List Δ ↦ p.2.length = p.1.stateCount := by
  have hstate : Primrec fun D : FinDFA (Fin b) ↦ D.stateCount :=
    Primrec.fst.comp (Primrec.subtype_val.comp (Primrec.of_equiv (e := FinDFA.equivTableCode)))
  exact Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (hstate.comp Primrec.fst)

/-- Canonical `Primcodable` encoding of `FinDFAO b Δ` induced by `equivFinDFAList`. -/
@[no_expose]
noncomputable instance instPrimcodable {b : ℕ} {Δ : Type*} [Primcodable Δ] :
    Primcodable (FinDFAO b Δ) :=
  @Primcodable.ofEquiv _ _ (Primcodable.subtype (primrecPred_finDFAList b Δ))
    (equivFinDFAList b Δ)

/-- Every `M : FinDFAO b Δ` computes a `b`-automatic sequence `M.toSeq`. -/
theorem isAutomatic_toSeq (b : ℕ) [NeZero b] (M : FinDFAO b Δ) :
    TauCeti.IsAutomatic b M.toSeq := by
  rw [TauCeti.isAutomatic_iff]
  exact ⟨Fin M.dfa.stateCount, inferInstance, M.toDFAO, fun n ↦ M.toSeq_eq_toDFAO n⟩

end FinDFAO

/-- A sequence `a : ℕ → Δ` is `b`-automatic if and only if it equals `M.toSeq` for some
`M : FinDFAO b Δ`. -/
theorem isAutomatic_iff_exists_finDFAO (b : ℕ) [NeZero b] {Δ : Type*} (a : ℕ → Δ) :
    TauCeti.IsAutomatic b a ↔ ∃ M : FinDFAO b Δ, M.toSeq = a := by
  refine ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦ hM ▸ M.isAutomatic_toSeq b⟩
  obtain ⟨σ, _, N, hN⟩ := (TauCeti.isAutomatic_iff).mp h
  let g : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let N' := TauCeti.DFAO.reindex g N
  let M : FinDFAO b Δ :=
    { dfa := ⟨Fintype.card σ, N'.step, N'.start, fun _ ↦ false⟩, output := N'.output }
  refine ⟨M, funext fun n ↦ ?_⟩
  rw [M.toSeq_eq_toDFAO, hN n]
  exact N.output_eval_reindex g _

/-! ### 2. Base-`b` Power Predicate and Constructive Automaton Formula Compiler -/

/-- First-order Büchi formula `1 ≤ p ∧ V_b(p) = p` characterizing powers `b ^ i` in
`buchiStructureNat b` (`2 ≤ b`). -/
def isPowFormula {α : Type*} {k : ℕ} (p : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  leFormula 1 p ⊓ (vpTerm p =' p)

/-- Definitional unfolding of `isPowFormula`. -/
theorem isPowFormula_def {α : Type*} {k : ℕ} (p : Language.buchi.Term (α ⊕ Fin k)) :
    isPowFormula p = (leFormula 1 p ⊓ (vpTerm p =' p)) := by rfl

/-- For `2 ≤ b`, `isPowFormula p` holds in `buchiStructureNat b` iff `p` evaluates to `b ^ i` for
some `i : ℕ`. -/
theorem realize_isPowFormula_iff {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ}
    (v : α → ℕ) (xs : Fin k → ℕ) (p : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat b) α k
        (isPowFormula p) v xs ↔
      ∃ i : ℕ, @Term.realize Language.buchi ℕ (buchiStructureNat b) _
        (Sum.elim v xs) p = b ^ i := by
  let _ := buchiStructureNat b
  rw [isPowFormula_def]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_leFormula_buchiStructureNat, realize_one, buchiSucc_buchiStructureNat,
    buchiZero_buchiStructureNat, realize_vpTerm, buchiVp_buchiStructureNat]
  exact ⟨fun ⟨h1, hvp⟩ ↦ (Nat.powVal_eq_self_iff hb h1).mp hvp,
    fun ⟨i, hi⟩ ↦ let hpos : 0 < _ := hi ▸ Nat.pow_pos (by omega)
      ⟨hpos, (Nat.powVal_eq_self_iff hb hpos).mpr ⟨i, hi⟩⟩⟩

private def foldInf {k : ℕ} (l : List (Language.buchi.BoundedFormula Empty k)) :
    Language.buchi.BoundedFormula Empty k := l.foldr (· ⊓ ·) ⊤

private def foldSup {k : ℕ} (l : List (Language.buchi.BoundedFormula Empty k)) :
    Language.buchi.BoundedFormula Empty k := l.foldr (· ⊔ ·) ⊥

private def isRunBody (b : ℕ) (M : FinDFAO b ℕ) (d : ℕ) :
    Language.buchi.BoundedFormula Empty (1 + (1 + M.dfa.stateCount)) :=
  let m := M.dfa.stateCount; let k := 1 + (1 + m)
  let nV : Fin k := ⟨0, by omega⟩; let pV : Fin k := ⟨1, by omega⟩
  let wV (q : Fin m) : Fin k := ⟨2 + q.val, by omega⟩
  let stopF : Language.buchi.BoundedFormula Empty k :=
    isPowFormula (&pV) ⊓ ltUnivFormula (&nV) (&pV) ⊓
    ∀' ((isPowFormula (&(Fin.last k)) ⊓ ltUnivFormula (&nV.castSucc) (&(Fin.last k))) ⟹
      leFormula (&pV.castSucc) (&(Fin.last k)))
  let initF : Language.buchi.BoundedFormula Empty k :=
    digitEqFormula b (&(wV M.dfa.start)) 1 1 ⊓
    foldInf (((List.finRange m).filter (· != M.dfa.start)).map
      fun q ↦ digitEqFormula b (&(wV q)) 1 0)
  let stepF : Language.buchi.BoundedFormula Empty k :=
    ∀' ((isPowFormula (&(Fin.last k)) ⊓ ltUnivFormula (&(Fin.last k)) (&pV.castSucc)) ⟹
      foldInf ((List.finRange m).flatMap fun q ↦ (List.finRange b).map fun c ↦
        (digitEqFormula b (&(wV q).castSucc) (&(Fin.last k)) 1 ⊓
          digitEqFormula b (&nV.castSucc) (&(Fin.last k)) c.val) ⟹
        (digitEqFormula b (&(wV (M.dfa.step q c)).castSucc) (b • (&(Fin.last k))) 1 ⊓
          foldInf (((List.finRange m).filter (· != M.dfa.step q c)).map
            fun r ↦ digitEqFormula b (&(wV r).castSucc) (b • (&(Fin.last k))) 0))))
  let outF : Language.buchi.BoundedFormula Empty k :=
    foldSup (((List.finRange m).filter fun q ↦ M.output q == d).map
      fun q ↦ digitEqFormula b (&(wV q)) (&pV) 1)
  stopF ⊓ initF ⊓ stepF ⊓ outF

/-- Constructive first-order Büchi formula `digitFormula b M d` with one bound variable
expressing `M.toSeq n = d` in `buchiStructureNat b` (`2 ≤ b`). -/
def digitFormula (b : ℕ) (M : FinDFAO b ℕ) (d : ℕ) : Language.buchi.BoundedFormula Empty 1 :=
  BoundedFormula.exsN (1 + M.dfa.stateCount) (isRunBody b M d)

/-- Closed Büchi sentence `digitFormulaAt b M d n` asserting `M.toSeq n = d` in
`buchiStructureNat b` (`2 ≤ b`). -/
def digitFormulaAt (b : ℕ) (M : FinDFAO b ℕ) (d n : ℕ) : Language.buchi.Sentence :=
  ∃' ((&(0 : Fin 1) =' (n : Language.buchi.Term _)) ⊓ digitFormula b M d)

/-- Definitional unfolding of `digitFormulaAt`. -/
theorem digitFormulaAt_def (b : ℕ) (M : FinDFAO b ℕ) (d n : ℕ) :
    digitFormulaAt b M d n =
      ∃' ((&(0 : Fin 1) =' (n : Language.buchi.Term _)) ⊓ digitFormula b M d) := by rfl

private lemma digits_length_pow_iff {b n P : ℕ} (hb : 2 ≤ b) :
    ((∃ i, P = b ^ i) ∧ n < P ∧ ∀ p, (∃ j, p = b ^ j) ∧ n < p → P ≤ p) ↔
      P = b ^ (Nat.digits b n).length := by
  have hlt : n < b ^ (Nat.digits b n).length := Nat.lt_base_pow_length_digits (by omega)
  refine ⟨fun ⟨⟨i, hi⟩, hnP, hmin⟩ ↦ ?_, fun hP ↦ ?_⟩
  · subst hi
    exact le_antisymm (hmin _ ⟨⟨_, rfl⟩, hlt⟩)
      (Nat.pow_le_pow_right (by omega) ((Nat.digits_length_le_iff (by omega) n).mpr hnP))
  · subst hP; refine ⟨⟨_, rfl⟩, hlt, fun p ⟨⟨j, hjp⟩, hnp⟩ ↦ ?_⟩
    subst hjp
    exact Nat.pow_le_pow_right (by omega) ((Nat.digits_length_le_iff (by omega) n).mpr hnp)

private lemma eval_digits_take {b : ℕ} (hb : 2 ≤ b) [NeZero b] (M : FinDFAO b ℕ) (n j : ℕ)
    (hj : j < (Nat.digits b n).length) :
    M.dfa.eval (((Nat.digits b n).map (Fin.ofNat b)).take (j + 1)) =
      M.dfa.step (M.dfa.eval (((Nat.digits b n).map (Fin.ofNat b)).take j))
        ⟨(n / b ^ j) % b, Nat.mod_lt _ (by omega)⟩ := by
  have hj' : j < ((Nat.digits b n).map (Fin.ofNat b)).length := by simpa using hj
  rw [List.take_succ_eq_append_getElem hj', FinDFA.eval_append_singleton]
  have hget : (Nat.digits b n)[j]'hj = (n / b ^ j) % b := by
    have h := Nat.ofDigits_div_pow_mod hb (Nat.digits b n)
      (fun x hx ↦ Nat.digits_lt_base (by omega) hx) j hj
    rw [Nat.ofDigits_digits] at h; exact h.symm
  have hdig : ((Nat.digits b n).map (Fin.ofNat b))[j]'hj' =
      ⟨(n / b ^ j) % b, Nat.mod_lt _ (by omega)⟩ := by
    ext; simp only [List.getElem_map, Fin.val_ofNat]
    rw [hget, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
  rw [hdig]

/-- **Bruyère–Hansel–Michaux–Villemaire Definability Theorem**: for `2 ≤ b`, `digitFormula b M d`
defines the predicate `M.toSeq n = d` in `buchiStructureNat b`. -/
theorem realize_digitFormula_iff {b : ℕ} (hb : 2 ≤ b) (M : FinDFAO b ℕ) (d n : ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat b) Empty 1
      (digitFormula b M d) Empty.elim ![n] ↔ M.toSeq n = d := by
  have : NeZero b := ⟨by omega⟩
  let _ : Language.buchi.Structure ℕ := buchiStructureNat b
  let m := M.dfa.stateCount; let L := (Nat.digits b n).length
  let state (j : ℕ) : Fin m := M.dfa.eval (((Nat.digits b n).map (Fin.ofNat b)).take j)
  have hstateL : state L = M.dfa.eval ((Nat.digits b n).map (Fin.ofNat b)) := by
    simp [state, L, List.take_of_length_le]
  have hone0 : ∀ {k : ℕ} (xs : Fin k → ℕ),
      @Term.realize Language.buchi ℕ (buchiStructureNat b) _ (Sum.elim Empty.elim xs) 1 =
        b ^ 0 := fun _ ↦ by
    rw [realize_one, buchiSucc_buchiStructureNat, buchiZero_buchiStructureNat, Nat.zero_add,
      pow_zero]
  rw [digitFormula, BoundedFormula.realize_exsN]
  refine ⟨fun ⟨ys, hrun⟩ ↦ ?_, fun hout ↦ ?_⟩
  · let v : Fin (1 + (1 + m)) → ℕ := Fin.append ![n] ys
    have hv_def : ∀ idx, v idx = Fin.append ![n] ys idx := fun _ ↦ rfl
    have hv0 : v 0 = n := by
      have hi : (0 : Fin (1 + (1 + m))) = Fin.castAdd (1 + m) 0 := Fin.ext rfl
      rw [hi, hv_def, Fin.append_left]; rfl
    let P := v ⟨1, by omega⟩; let w : Fin m → ℕ := fun q ↦ v ⟨2 + q.val, by omega⟩
    have hrun' : (isRunBody b M d).Realize Empty.elim v := hrun
    simp only [isRunBody, foldInf, foldSup, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_foldr_inf,
      BoundedFormula.realize_foldr_sup, realize_isPowFormula_iff hb,
      realize_ltUnivFormula_buchiStructureNat, realize_leFormula_buchiStructureNat,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.mem_flatMap,
      bne_iff_ne, beq_iff_eq] at hrun'
    obtain ⟨⟨⟨hstop, hinit⟩, hstep⟩, houtF⟩ := hrun'
    have hPL : P = b ^ L := (digits_length_pow_iff hb).mp
      ⟨hstop.1.1, by simpa [hv0, P] using hstop.1.2, by simpa [hv0, P] using hstop.2⟩
    have hinv : ∀ j ≤ L, ∀ q : Fin m, (w q / b ^ j) % b = if q = state j then 1 else 0 := by
      intro j hj; induction j with
      | zero =>
        intro q
        have h0 := (realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b)
          Empty.elim v (hone0 v)).mp hinit.1
        by_cases hq : q = M.dfa.start
        · subst hq; simpa [state, w] using h0
        · have hq0 := (realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 0 < b)
            Empty.elim v (hone0 v)).mp (hinit.2 _ ⟨q, hq, rfl⟩)
          simpa [state, w, hq] using hq0
      | succ j ih =>
        have hjL : j < L := Nat.lt_of_succ_le hj
        have hbj : b ^ j < P := hPL ▸ Nat.pow_lt_pow_right (by omega) hjL
        let c : Fin b := ⟨(n / b ^ j) % b, Nat.mod_lt _ (by omega)⟩
        have hst := hstep (b ^ j) ⟨⟨j, rfl⟩, hbj⟩ _ ⟨state j, c, rfl⟩
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, bne_iff_ne] at hst
        have hbj' : @Term.realize Language.buchi ℕ (buchiStructureNat b) _
            (Sum.elim Empty.elim (Fin.snoc v (b ^ j)))
            (&(Fin.last (1 + (1 + m))) : Language.buchi.Term _) = b ^ j := by
          rw [Function.comp_apply, Term.realize_var, Sum.elim_inr]
          exact Fin.snoc_last (α := fun _ ↦ ℕ) (b ^ j) v
        have hbj1 : @Term.realize Language.buchi ℕ (buchiStructureNat b) _
            (Sum.elim Empty.elim (Fin.snoc v (b ^ j)))
            (b • (&(Fin.last (1 + (1 + m))) : Language.buchi.Term _)) = b ^ (j + 1) := by
          rw [realize_nsmul_buchiStructureNat, hbj', pow_succ']
        have hpre1 : (digitEqFormula b (&(⟨2 + (state j).val, by omega⟩ :
            Fin (1 + (1 + m))).castSucc) (&(Fin.last (1 + (1 + m)))) 1).Realize Empty.elim
            (Fin.snoc v (b ^ j)) := by
          rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b) _ _ hbj']
          simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
          rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ)]; simpa using ih hjL.le (state j)
        have hpre2 : (digitEqFormula b (&(⟨0, by omega⟩ : Fin (1 + (1 + m))).castSucc)
            (&(Fin.last (1 + (1 + m)))) c.val).Realize Empty.elim (Fin.snoc v (b ^ j)) := by
          rw [realize_digitEqFormula_buchiStructureNat hb _ _ c.isLt _ _ hbj']
          simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
          rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ),
            show (⟨0, by omega⟩ : Fin (1 + (1 + m))) = 0 from rfl, hv0]
        obtain ⟨hnext1, hnext0⟩ := hst ⟨hpre1, hpre2⟩
        have hnext_st : state (j + 1) = M.dfa.step (state j) c := eval_digits_take hb M n j hjL
        intro q; rw [hnext_st]; by_cases hq : q = M.dfa.step (state j) c
        · subst hq
          have h1 := (realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b)
            _ _ (by simpa [Function.comp_apply] using hbj1)).mp hnext1
          rw [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc (α := fun _ ↦ ℕ)] at h1
          simpa [w] using h1
        · have h0 := (realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 0 < b)
            _ _ (by simpa [Function.comp_apply] using hbj1)).mp (hnext0 _ ⟨q, hq, rfl⟩)
          rw [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc (α := fun _ ↦ ℕ)] at h0
          simpa [w, hq] using h0
    obtain ⟨_, ⟨q, hqd, rfl⟩, hqL⟩ := houtF
    have hpL : @Term.realize Language.buchi ℕ (buchiStructureNat b) _ (Sum.elim Empty.elim v)
        (Term.var (Sum.inr ⟨1, by omega⟩)) = b ^ L := by simpa [P] using hPL
    have h1 := (realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b)
      _ _ hpL).mp hqL
    have h2 := hinv L le_rfl q
    have hqs : q = state L := by
      by_contra hne
      have h2' : w q / b ^ L % b = 0 := by simpa [hne] using h2
      rw [Term.realize_var, Sum.elim_inr] at h1
      change w q / b ^ L % b = 1 at h1; rw [h2'] at h1; exact absurd h1 (by decide)
    rw [FinDFAO.toSeq_def, ← hstateL, ← hqs]; exact hqd
  · let w (q : Fin m) : ℕ :=
      Nat.ofDigits b ((List.range (L + 1)).map fun j ↦ if q = state j then 1 else 0)
    have hw_dig : ∀ (q : Fin m) (j : ℕ), j ≤ L →
        (w q / b ^ j) % b = if q = state j then 1 else 0 := fun q j hj ↦ by
      have h := Nat.ofDigits_div_pow_mod hb
        ((List.range (L + 1)).map fun i ↦ if q = state i then 1 else 0)
        (fun x hx ↦ by rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> omega)
        j (by simp; omega)
      simpa [w] using h
    let ys : Fin (1 + m) → ℕ := fun idx ↦
      if h0 : idx.val = 0 then b ^ L else w ⟨idx.val - 1, by omega⟩
    refine ⟨ys, ?_⟩
    let v : Fin (1 + (1 + m)) → ℕ := Fin.append ![n] ys
    have hv_def : ∀ idx, v idx = Fin.append ![n] ys idx := fun _ ↦ rfl
    have hv0 : v 0 = n := by
      have hi : (0 : Fin (1 + (1 + m))) = Fin.castAdd (1 + m) 0 := Fin.ext rfl
      rw [hi, hv_def, Fin.append_left]; rfl
    have hv1 : v ⟨1, by omega⟩ = b ^ L := by
      have hi : (⟨1, by omega⟩ : Fin (1 + (1 + m))) = Fin.natAdd 1 ⟨0, by omega⟩ := Fin.ext rfl
      rw [hi, hv_def, Fin.append_right]; simp [ys]
    have hvw : ∀ q : Fin m, v ⟨2 + q.val, by omega⟩ = w q := fun q ↦ by
      have hi : (⟨2 + q.val, by omega⟩ : Fin (1 + (1 + m))) =
          Fin.natAdd 1 ⟨1 + q.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi, hv_def, Fin.append_right]; dsimp only [ys]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by simp)]
      exact congrArg w (Fin.ext (by simp))
    change (isRunBody b M d).Realize Empty.elim v
    simp only [isRunBody, foldInf, foldSup, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_foldr_inf,
      BoundedFormula.realize_foldr_sup, realize_isPowFormula_iff hb,
      realize_ltUnivFormula_buchiStructureNat, realize_leFormula_buchiStructureNat,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.mem_flatMap,
      bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simpa [hv0, hv1] using (digits_length_pow_iff (b := b) (n := n) (P := b ^ L) hb).mpr rfl
    · refine ⟨?_, ?_⟩
      · rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b) _ _ (hone0 v),
          Term.realize_var, Sum.elim_inr, hvw M.dfa.start]
        simpa [state] using hw_dig M.dfa.start 0 (Nat.zero_le L)
      · rintro _ ⟨q, hne, rfl⟩
        rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 0 < b) _ _ (hone0 v),
          Term.realize_var, Sum.elim_inr, hvw]
        simpa [state, hne] using hw_dig q 0 (Nat.zero_le L)
    · rintro p ⟨⟨j, rfl⟩, hbj⟩ _ ⟨q, c, rfl⟩
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, bne_iff_ne]
      rintro ⟨hqj, hnj⟩
      have hbj' : @Term.realize Language.buchi ℕ (buchiStructureNat b) _
          (Sum.elim Empty.elim (Fin.snoc v (b ^ j)))
          (Term.var (Sum.inr (Fin.last (1 + (1 + m))))) = b ^ j := by
        rw [Term.realize_var, Sum.elim_inr]; exact Fin.snoc_last (α := fun _ ↦ ℕ) (b ^ j) v
      have hbj1 : @Term.realize Language.buchi ℕ (buchiStructureNat b) _
          (Sum.elim Empty.elim (Fin.snoc v (b ^ j)))
          (b • Term.var (Sum.inr (Fin.last (1 + (1 + m))))) = b ^ (j + 1) := by
        rw [realize_nsmul_buchiStructureNat, hbj', pow_succ']
      rw [hv1] at hbj
      have hjL : j < L := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hbj
      rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b) _ _ hbj',
        Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc (α := fun _ ↦ ℕ), hvw] at hqj
      rw [realize_digitEqFormula_buchiStructureNat hb _ _ c.isLt _ _ hbj',
        Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc (α := fun _ ↦ ℕ),
        show (⟨0, by omega⟩ : Fin (1 + (1 + m))) = 0 from rfl, hv0] at hnj
      have hqeq : q = state j := by
        by_contra hne; simp [hw_dig q j hjL.le, hne] at hqj
      have hceq : c = ⟨(n / b ^ j) % b, Nat.mod_lt _ (by omega)⟩ := Fin.ext hnj.symm
      have hst : state (j + 1) = M.dfa.step q c := by
        rw [hqeq, hceq]; exact eval_digits_take hb M n j hjL
      refine ⟨?_, ?_⟩
      · rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b) _ _ hbj1,
          Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc (α := fun _ ↦ ℕ), hvw]
        simpa [hst] using hw_dig (M.dfa.step q c) (j + 1) hjL
      · rintro _ ⟨r, hrne, rfl⟩
        rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 0 < b) _ _ hbj1,
          Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc (α := fun _ ↦ ℕ), hvw]
        simpa [hst, hrne] using hw_dig r (j + 1) hjL
    · rw [FinDFAO.toSeq_def] at hout
      refine ⟨_, ⟨state L, by rwa [hstateL], rfl⟩, ?_⟩
      have hpL : @Term.realize Language.buchi ℕ (buchiStructureNat b) _ (Sum.elim Empty.elim v)
          (Term.var (Sum.inr ⟨1, by omega⟩)) = b ^ L := by simpa using hv1
      rw [realize_digitEqFormula_buchiStructureNat hb _ _ (by omega : 1 < b) _ _ hpL,
        Term.realize_var, Sum.elim_inr, hvw]
      simpa using hw_dig (state L) L le_rfl

/-- `digitFormulaAt b M d n` holds in `buchiStructureNat b` (`2 ≤ b`) iff `M.toSeq n = d`. -/
theorem realize_digitFormulaAt_iff {b : ℕ} (hb : 2 ≤ b) (M : FinDFAO b ℕ) (d n : ℕ) :
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat b) (digitFormulaAt b M d n) ↔
      M.toSeq n = d := by
  let _ : Language.buchi.Structure ℕ := buchiStructureNat b
  rw [digitFormulaAt_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, realize_natCast_buchiStructureNat]
  have heq : ∀ (f : Fin 0 → ℕ) (a : ℕ), Fin.snoc (α := fun _ ↦ ℕ) f a = ![a] := fun f a ↦
    funext fun i ↦ by fin_cases i; exact Fin.snoc_last (α := fun _ ↦ ℕ) a f
  have hd : ∀ (f g : Empty → ℕ) (v : Fin 1 → ℕ),
      (digitFormula b M d).Realize f v ↔ (digitFormula b M d).Realize g v :=
    fun f g v ↦ by rw [Subsingleton.elim f g]
  refine ⟨fun ⟨x, hxn, hdig⟩ ↦ ?_, fun h ↦ ⟨n, ?_, ?_⟩⟩
  · rw [heq _ x] at hxn hdig; have hxn' : x = n := hxn; subst hxn'
    exact (realize_digitFormula_iff hb M d x).mp ((hd _ Empty.elim ![x]).mp hdig)
  · rw [heq _ n]; rfl
  · rw [heq _ n]; exact (hd Empty.elim _ ![n]).mp ((realize_digitFormula_iff hb M d n).mpr h)

/-! ### 3. Effective Gödel-Code Construction for `digitFormula` and `digitFormulaAt` -/

private def rawStep (T : List (List ℕ)) (q u : ℕ) : ℕ := (T[q]?.getD [])[u]?.getD 0

private lemma primrec_rawStep :
    Primrec fun p : List (List ℕ) × ℕ × ℕ ↦ rawStep p.1 p.2.1 p.2.2 :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst
      (Primrec.fst.comp Primrec.snd)) (Primrec.const []))
    (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).filter (p a) :=
  (Primrec.list_foldr hf (Primrec.const [])
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    dsimp only; induction f a with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, List.filter_cons, ih]; cases p a x <;> rfl

private def zeroTermCode : ℕ := funcCode 0 0 (Encodable.encode ([] : List ℕ))

private def succTermCode (c : ℕ) : ℕ := funcCode 1 1 (Encodable.encode [c])

private def oneTermCode : ℕ := succTermCode zeroTermCode

private def addTermCode (c₁ c₂ : ℕ) : ℕ := funcCode 2 2 (Encodable.encode [c₁, c₂])

private def vpTermCode (c : ℕ) : ℕ := funcCode 1 3 (Encodable.encode [c])

private def nsmulTermCode : ℕ → ℕ → ℕ
  | 0, _ => zeroTermCode
  | n + 1, c => addTermCode (nsmulTermCode n c) c

private def natCastTermCode : ℕ → ℕ
  | 0 => zeroTermCode
  | n + 1 => addTermCode (natCastTermCode n) oneTermCode

private def leCode (k c₁ c₂ : ℕ) : ℕ :=
  exCode (equalCode (addTermCode c₁ (varCode (2 * k + 1))) c₂)

private def ltUnivCode (k c₁ c₂ : ℕ) : ℕ :=
  allCode (negCode (equalCode (addTermCode c₂ (varCode (2 * k + 1))) c₁))

private def isPowCode (k p : ℕ) : ℕ :=
  andCode (leCode k oneTermCode p) (equalCode (vpTermCode p) p)

private def digitEqCode (b d k xC uC : ℕ) : ℕ :=
  let zC := varCode (2 * k + 1); let w₁C := varCode (2 * (k + 1) + 1)
  let w₂C := varCode (2 * (k + 2) + 1); let w₃C := varCode (2 * (k + 3) + 1)
  let puC := nsmulTermCode b uC
  let lhs := andCode (equalCode (addTermCode zC (succTermCode w₁C)) uC)
    (orCode (equalCode (addTermCode xC zC) zeroTermCode)
      (equalCode (addTermCode uC w₂C) (vpTermCode (addTermCode xC zC))))
  let rhs1 := impCode (equalCode zC zeroTermCode) (negCode (equalCode
    (addTermCode (vpTermCode (addTermCode xC (nsmulTermCode (b - d) uC)))
      (succTermCode w₃C)) puC))
  let rhs2 := impCode (negCode (equalCode zC zeroTermCode)) (negCode (equalCode
    (addTermCode (vpTermCode (addTermCode (addTermCode xC zC) (nsmulTermCode (b - 1 - d) uC)))
      (succTermCode w₃C)) puC))
  allCode (allCode (allCode (allCode (impCode lhs (andCode rhs1 rhs2)))))

private lemma encodeTerm_var_inr {k : ℕ} (i : Fin k) :
    encodeTerm (Term.var (Sum.inr i) : Language.buchi.Term (Empty ⊕ Fin k)) =
      varCode (2 * i.val + 1) := by rw [encodeTerm_var]; rfl

private lemma encodeTerm_zeroTerm {α : Type*} [Encodable α] :
    encodeTerm (0 : Language.buchi.Term α) = zeroTermCode := by
  change encodeTerm (Term.func zeroFunc default : Language.buchi.Term α) = _
  rw [encodeTerm_func, encodeFunc_buchiZero]; rfl

private lemma encodeTerm_succTerm {α : Type*} [Encodable α] (t : Language.buchi.Term α) :
    encodeTerm (succTerm t) = succTermCode (encodeTerm t) := by
  change encodeTerm (Term.func succFunc ![t]) = _
  rw [encodeTerm_func, encodeFunc_buchiSucc]; rfl

private lemma encodeTerm_oneTerm {α : Type*} [Encodable α] :
    encodeTerm (1 : Language.buchi.Term α) = oneTermCode := by
  change encodeTerm (succTerm (0 : Language.buchi.Term α)) = _
  rw [encodeTerm_succTerm, encodeTerm_zeroTerm]; rfl

private lemma encodeTerm_addTerm {α : Type*} [Encodable α] (t₁ t₂ : Language.buchi.Term α) :
    encodeTerm (t₁ + t₂) = addTermCode (encodeTerm t₁) (encodeTerm t₂) := by
  change encodeTerm (Term.func addFunc ![t₁, t₂]) = _
  rw [encodeTerm_func, encodeFunc_buchiAdd]; rfl

private lemma encodeTerm_vpTerm {α : Type*} [Encodable α] (t : Language.buchi.Term α) :
    encodeTerm (vpTerm t) = vpTermCode (encodeTerm t) := by
  change encodeTerm (Term.func vpFunc ![t]) = _
  rw [encodeTerm_func, encodeFunc_buchiVp]; rfl

private lemma encodeTerm_nsmul {α : Type*} [Encodable α] (n : ℕ) (t : Language.buchi.Term α) :
    encodeTerm (n • t) = nsmulTermCode n (encodeTerm t) := by
  induction n with
  | zero => rw [zero_nsmul, encodeTerm_zeroTerm, nsmulTermCode]
  | succ n ih => rw [succ_nsmul, encodeTerm_addTerm, ih, nsmulTermCode]

private lemma encodeTerm_natCast {α : Type*} [Encodable α] (n : ℕ) :
    encodeTerm (n : Language.buchi.Term α) = natCastTermCode n := by
  induction n with
  | zero => rw [natCast_zero, encodeTerm_zeroTerm, natCastTermCode]
  | succ n ih => rw [natCast_succ, encodeTerm_addTerm, ih, encodeTerm_oneTerm, natCastTermCode]

private lemma encodeTerm_relabel_castSucc {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    encodeTerm (t.relabel (Sum.map id Fin.castSucc)) = encodeTerm t := by
  rw [show (Fin.castSucc : Fin k → Fin (k + 1)) = Fin.castLE (Nat.le_succ k) from
    funext fun _ ↦ Fin.ext rfl]
  exact encodeTerm_relabel_castLE (Nat.le_succ k) t

private lemma encodeTerm_relabel_lift4 {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    encodeTerm (t.relabel (Sum.map id fun i : Fin k ↦ i.castSucc.castSucc.castSucc.castSucc)) =
      encodeTerm t := by
  rw [show (fun i : Fin k ↦ i.castSucc.castSucc.castSucc.castSucc) =
      Fin.castLE (by omega : k ≤ k + 4) from funext fun _ ↦ Fin.ext rfl]
  exact encodeTerm_relabel_castLE (by omega : k ≤ k + 4) t

private lemma encodeBoundedFormula_le {k : ℕ} (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (leFormula t₁ t₂) = leCode k (encodeTerm t₁) (encodeTerm t₂) := by
  rw [leFormula_def, leCode, encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual,
    encodeTerm_addTerm, encodeTerm_relabel_castSucc, encodeTerm_relabel_castSucc,
    Function.comp_apply, encodeTerm_var_inr, Fin.val_last]

private lemma encodeBoundedFormula_ltUniv {k : ℕ} (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (ltUnivFormula t₁ t₂) =
      ltUnivCode k (encodeTerm t₁) (encodeTerm t₂) := by
  rw [ltUnivFormula_def, ltUnivCode, encodeBoundedFormula_all, encodeBoundedFormula_not,
    encodeBoundedFormula_bdEqual, encodeTerm_addTerm, encodeTerm_relabel_castSucc,
    encodeTerm_relabel_castSucc, Function.comp_apply, encodeTerm_var_inr, Fin.val_last]

private lemma encodeBoundedFormula_isPow {k : ℕ} (p : Language.buchi.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (isPowFormula p) = isPowCode k (encodeTerm p) := by
  rw [isPowFormula_def, isPowCode, encodeBoundedFormula_inf, encodeBoundedFormula_le,
    encodeBoundedFormula_bdEqual, encodeTerm_oneTerm, encodeTerm_vpTerm]

private lemma encodeBoundedFormula_digitEq {b d k : ℕ}
    (x u : Language.buchi.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (digitEqFormula b x u d) =
      digitEqCode b d k (encodeTerm x) (encodeTerm u) := by
  rw [digitEqFormula_def]; dsimp only
  simp only [encodeBoundedFormula_all, encodeBoundedFormula_imp, encodeBoundedFormula_inf,
    encodeBoundedFormula_sup, encodeBoundedFormula_not, encodeBoundedFormula_bdEqual,
    encodeTerm_addTerm, encodeTerm_succTerm, encodeTerm_vpTerm, encodeTerm_zeroTerm,
    encodeTerm_nsmul, encodeTerm_relabel_lift4, Function.comp_apply, encodeTerm_var_inr,
    Fin.val_castSucc, Fin.val_last]
  rfl

private lemma encodeBoundedFormula_exsN : ∀ {k : ℕ} (r : ℕ)
    (φ : Language.buchi.BoundedFormula Empty (k + r)),
    encodeBoundedFormula (BoundedFormula.exsN r φ) = exCode^[r] (encodeBoundedFormula φ)
  | _, 0, _ => rfl
  | _, r + 1, φ => by
    rw [BoundedFormula.exsN_succ, encodeBoundedFormula_exsN r φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeBoundedFormula_foldInf {k : ℕ}
    (l : List (Language.buchi.BoundedFormula Empty k)) :
    encodeBoundedFormula (foldInf l) = (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [foldInf, List.foldr_cons, List.map_cons, List.foldr_cons, encodeBoundedFormula_inf,
      ← foldInf, ih]

private lemma encodeBoundedFormula_foldSup {k : ℕ}
    (l : List (Language.buchi.BoundedFormula Empty k)) :
    encodeBoundedFormula (foldSup l) = (l.map encodeBoundedFormula).foldr orCode falsumCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [foldSup, List.foldr_cons, List.map_cons, List.foldr_cons, encodeBoundedFormula_sup,
      ← foldSup, ih]

private lemma primrec_varBound : Primrec fun i : ℕ ↦ varCode (2 * i + 1) :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private lemma primrec_succTermCode : Primrec succTermCode :=
  primrec_funcCode.comp ((Primrec.const (1, 1)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

private lemma primrec₂_addTermCode : Primrec₂ addTermCode :=
  (primrec_funcCode.comp ((Primrec.const (2, 2)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec_vpTermCode : Primrec vpTermCode :=
  primrec_funcCode.comp ((Primrec.const (1, 3)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

private lemma primrec₂_nsmulTermCode : Primrec₂ nsmulTermCode :=
  (Primrec.nat_iterate Primrec.fst (Primrec.const zeroTermCode)
    (primrec₂_addTermCode.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂.of_eq
    fun n c ↦ by
      induction n with
      | zero => rfl
      | succ n ih => dsimp only at ih ⊢; rw [Function.iterate_succ_apply', ih]; rfl

private lemma primrec_natCastTermCode : Primrec natCastTermCode :=
  (Primrec.nat_iterate Primrec.id (Primrec.const zeroTermCode)
    (primrec₂_addTermCode.comp Primrec.snd (Primrec.const oneTermCode)).to₂).of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => dsimp only [id_eq] at ih ⊢; rw [Function.iterate_succ_apply', ih]; rfl

private lemma primrec_leCode : Primrec fun x : ℕ × ℕ × ℕ ↦ leCode x.1 x.2.1 x.2.2 :=
  primrec_exCode.comp (primrec₂_equalCode.comp
    (primrec₂_addTermCode.comp (Primrec.fst.comp Primrec.snd) (primrec_varBound.comp Primrec.fst))
    (Primrec.snd.comp Primrec.snd))

private lemma primrec_ltUnivCode : Primrec fun x : ℕ × ℕ × ℕ ↦ ltUnivCode x.1 x.2.1 x.2.2 :=
  primrec_allCode.comp (primrec_negCode.comp (primrec₂_equalCode.comp
    (primrec₂_addTermCode.comp (Primrec.snd.comp Primrec.snd) (primrec_varBound.comp Primrec.fst))
    (Primrec.fst.comp Primrec.snd)))

private lemma primrec₂_isPowCode : Primrec₂ isPowCode :=
  (primrec₂_andCode.comp
    (primrec_leCode.comp (Primrec.fst.pair ((Primrec.const oneTermCode).pair Primrec.snd)))
    (primrec₂_equalCode.comp (primrec_vpTermCode.comp Primrec.snd) Primrec.snd)).to₂

private lemma primrec_digitEqCode (b : ℕ) :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ digitEqCode b x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hd : Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 := Primrec.fst
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu : Primrec fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hz := primrec_varBound.comp hk
  have hw1 := primrec_varBound.comp (Primrec.succ.comp hk)
  have hw2 := primrec_varBound.comp (Primrec.nat_add.comp hk (Primrec.const 2))
  have hw3 := primrec_varBound.comp (Primrec.nat_add.comp hk (Primrec.const 3))
  have hpu := primrec₂_nsmulTermCode.comp (Primrec.const b) hu
  have hxz := primrec₂_addTermCode.comp hx hz
  have hlhs := primrec₂_andCode.comp
    (primrec₂_equalCode.comp (primrec₂_addTermCode.comp hz (primrec_succTermCode.comp hw1)) hu)
    (primrec₂_orCode.comp (primrec₂_equalCode.comp hxz (Primrec.const zeroTermCode))
      (primrec₂_equalCode.comp (primrec₂_addTermCode.comp hu hw2) (primrec_vpTermCode.comp hxz)))
  have hz0 := primrec₂_equalCode.comp hz (Primrec.const zeroTermCode)
  have hmd1 := primrec₂_nsmulTermCode.comp (Primrec.nat_sub.comp (Primrec.const b) hd) hu
  have hmd2 := primrec₂_nsmulTermCode.comp (Primrec.nat_sub.comp (Primrec.const (b - 1)) hd) hu
  have hrhs1 := primrec₂_impCode.comp hz0 (primrec_negCode.comp (primrec₂_equalCode.comp
    (primrec₂_addTermCode.comp (primrec_vpTermCode.comp (primrec₂_addTermCode.comp hx hmd1))
      (primrec_succTermCode.comp hw3)) hpu))
  have hrhs2 := primrec₂_impCode.comp (primrec_negCode.comp hz0) (primrec_negCode.comp
    (primrec₂_equalCode.comp (primrec₂_addTermCode.comp
      (primrec_vpTermCode.comp (primrec₂_addTermCode.comp hxz hmd2))
      (primrec_succTermCode.comp hw3)) hpu))
  exact primrec_allCode.comp (primrec_allCode.comp (primrec_allCode.comp (primrec_allCode.comp
    (primrec₂_impCode.comp hlhs (primrec₂_andCode.comp hrhs1 hrhs2)))))

private def digitStepItem (b : ℕ) (perm : List ℕ) (tbl : List (List ℕ)) (m q c : ℕ) : ℕ :=
  let k := 1 + (1 + m); let nxt := rawStep tbl q ((perm[c]?).getD 0)
  let nC := varCode 1; let wC (r : ℕ) := varCode (2 * (2 + r) + 1)
  let pK := varCode (2 * k + 1); let bp := nsmulTermCode b pK
  impCode (andCode (digitEqCode b 1 (k + 1) (wC q) pK) (digitEqCode b c (k + 1) nC pK))
    (andCode (digitEqCode b 1 (k + 1) (wC nxt) bp)
      ((((List.range m).filter (· != nxt)).map fun r ↦
        digitEqCode b 0 (k + 1) (wC r) bp).foldr andCode topCode))

private def digitCodeOfTable (b : ℕ) (perm : List ℕ)
    (x : ((ℕ × List (List ℕ) × ℕ × List Bool) × List ℕ) × ℕ) : ℕ :=
  let m := x.1.1.1; let tbl := x.1.1.2.1; let s := x.1.1.2.2.1
  let outs := x.1.2; let d := x.2; let k := 1 + (1 + m)
  let nC := varCode 1; let pC := varCode 3
  let wC (q : ℕ) := varCode (2 * (2 + q) + 1); let pK := varCode (2 * k + 1)
  let stopC := andCode (andCode (isPowCode k pC) (ltUnivCode k nC pC))
    (allCode (impCode (andCode (isPowCode (k + 1) pK) (ltUnivCode (k + 1) nC pK))
      (leCode (k + 1) pC pK)))
  let initC := andCode (digitEqCode b 1 k (wC s) oneTermCode)
    ((((List.range m).filter (· != s)).map fun q ↦
      digitEqCode b 0 k (wC q) oneTermCode).foldr andCode topCode)
  let stepC := allCode (impCode
    (andCode (isPowCode (k + 1) pK) (ltUnivCode (k + 1) pK pC))
    (((List.range m).flatMap fun q ↦ (List.range b).map fun c ↦
      digitStepItem b perm tbl m q c).foldr andCode topCode))
  let outC := ((((List.range m).filter fun q ↦ outs[q]?.getD 0 == d).map fun q ↦
    digitEqCode b 1 k (wC q) pC).foldr orCode falsumCode)
  exCode^[1 + m] (andCode (andCode (andCode stopC initC) stepC) outC)

private lemma primrec_digitStepItem (b : ℕ) (perm : List ℕ) :
    Primrec fun y : (List (List ℕ) × ℕ) × ℕ × ℕ ↦
      digitStepItem b perm y.1.1 y.1.2 y.2.1 y.2.2 := by
  have hdigC := primrec_digitEqCode b
  let Y := (List (List ℕ) × ℕ) × ℕ × ℕ
  have htbl : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  have hm : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.2.1 := Primrec.fst.comp Primrec.snd
  have hc : Primrec fun y : Y ↦ y.2.2 := Primrec.snd.comp Primrec.snd
  have hk := Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp (Primrec.const 1) hm)
  have hk1 := Primrec.succ.comp hk
  have hpermC := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.const perm) hc) (Primrec.const 0)
  have hnxt := primrec_rawStep.comp (htbl.pair (hq.pair hpermC))
  have hpk := primrec_varBound.comp hk
  have hbp := primrec₂_nsmulTermCode.comp (Primrec.const b) hpk
  have hwC : Primrec fun q : ℕ ↦ varCode (2 * (2 + q) + 1) :=
    primrec_varBound.comp (Primrec.nat_add.comp (Primrec.const 2) Primrec.id)
  have hflt := primrec_list_filter (Primrec.list_range.comp hm)
    (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hnxt.comp Primrec.fst))).to₂
  refine (primrec₂_impCode.comp
    (primrec₂_andCode.comp
      (hdigC.comp ((Primrec.const 1).pair (hk1.pair ((hwC.comp hq).pair hpk))))
      (hdigC.comp (hc.pair (hk1.pair ((Primrec.const (varCode 1)).pair hpk)))))
    (primrec₂_andCode.comp
      (hdigC.comp ((Primrec.const 1).pair (hk1.pair ((hwC.comp hnxt).pair hbp))))
      (Primrec.list_foldr (Primrec.list_map hflt
        (hdigC.comp ((Primrec.const 0).pair ((hk1.comp Primrec.fst).pair
          ((hwC.comp Primrec.snd).pair (hbp.comp Primrec.fst))))).to₂) (Primrec.const topCode)
        (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).to₂))).of_eq fun y ↦ ?_
  dsimp only [digitStepItem, bne]

private lemma primrec_digitCodeOfTable (b : ℕ) (perm : List ℕ) :
    Primrec (digitCodeOfTable b perm) := by
  have hdigC := primrec_digitEqCode b
  let X := ((ℕ × List (List ℕ) × ℕ × List Bool) × List ℕ) × ℕ
  have hm : Primrec fun x : X ↦ x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec fun x : X ↦ x.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hs : Primrec fun x : X ↦ x.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have houts : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hd : Primrec fun x : X ↦ x.2 := Primrec.snd
  have hk := Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp (Primrec.const 1) hm)
  have hk1 := Primrec.succ.comp hk; have hpk := primrec_varBound.comp hk
  have hwC : Primrec fun q : ℕ ↦ varCode (2 * (2 + q) + 1) :=
    primrec_varBound.comp (Primrec.nat_add.comp (Primrec.const 2) Primrec.id)
  have hstop := primrec₂_andCode.comp
    (primrec₂_andCode.comp (primrec₂_isPowCode.comp hk (Primrec.const (varCode 3)))
      (primrec_ltUnivCode.comp (hk.pair
        ((Primrec.const (varCode 1)).pair (Primrec.const (varCode 3))))))
    (primrec_allCode.comp (primrec₂_impCode.comp
      (primrec₂_andCode.comp (primrec₂_isPowCode.comp hk1 hpk)
        (primrec_ltUnivCode.comp (hk1.pair ((Primrec.const (varCode 1)).pair hpk))))
      (primrec_leCode.comp (hk1.pair ((Primrec.const (varCode 3)).pair hpk)))))
  have hinit := primrec₂_andCode.comp
    (hdigC.comp ((Primrec.const 1).pair
      (hk.pair ((hwC.comp hs).pair (Primrec.const oneTermCode)))))
    (Primrec.list_foldr (Primrec.list_map (primrec_list_filter (Primrec.list_range.comp hm)
      (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hs.comp Primrec.fst))).to₂)
      (hdigC.comp ((Primrec.const 0).pair ((hk.comp Primrec.fst).pair
        ((hwC.comp Primrec.snd).pair (Primrec.const oneTermCode))))).to₂) (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  have hstep := primrec_allCode.comp (primrec₂_impCode.comp
    (primrec₂_andCode.comp (primrec₂_isPowCode.comp hk1 hpk)
      (primrec_ltUnivCode.comp (hk1.pair (hpk.pair (Primrec.const (varCode 3))))))
    (Primrec.list_foldr (Primrec.list_flatMap (Primrec.list_range.comp hm)
      (Primrec.list_map (Primrec.const (List.range b))
        ((primrec_digitStepItem b perm).comp
          (((htbl.pair hm).comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂)
      (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂))
  have hout := Primrec.list_foldr (Primrec.list_map (primrec_list_filter
    (Primrec.list_range.comp hm)
    (Primrec.beq.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (houts.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
      (hd.comp Primrec.fst)).to₂)
    (hdigC.comp ((Primrec.const 1).pair ((hk.comp Primrec.fst).pair
      ((hwC.comp Primrec.snd).pair (Primrec.const (varCode 3)))))).to₂)
    (Primrec.const falsumCode)
    (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_iterate (Primrec.nat_add.comp (Primrec.const 1) hm)
    (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp hstop hinit) hstep) hout)
    (primrec_exCode.comp Primrec.snd).to₂).of_eq fun x ↦ ?_
  dsimp only [digitCodeOfTable, bne]

/-- Constructing the Gödel code of `digitFormula b M d` from `(M, d) : FinDFAO b ℕ × ℕ` is
computable (in fact primitive recursive). -/
theorem computable_encodeBoundedFormula_digitFormula (b : ℕ) :
    Computable fun p : FinDFAO b ℕ × ℕ ↦ encodeBoundedFormula (digitFormula b p.1 p.2) := by
  classical
  let permList : List ℕ := (List.finRange b).map fun c : Fin b ↦ (Fintype.equivFin (Fin b) c).val
  let _ : Primcodable { p : FinDFA (Fin b) × List ℕ // p.2.length = p.1.stateCount } :=
    Primcodable.subtype (FinDFAO.primrecPred_finDFAList b ℕ)
  have hlist : Primrec fun M : FinDFAO b ℕ ↦ (FinDFAO.equivFinDFAList b ℕ M).1 :=
    Primrec.subtype_val.comp (Primrec.of_equiv (e := FinDFAO.equivFinDFAList b ℕ))
  have htbl_dfa : Primrec fun D : FinDFA (Fin b) ↦ (FinDFA.equivTableCode D).1 :=
    Primrec.subtype_val.comp (Primrec.of_equiv (e := FinDFA.equivTableCode))
  have htbl : Primrec fun p : FinDFAO b ℕ × ℕ ↦
      (((FinDFA.equivTableCode p.1.dfa).1, (FinDFAO.equivFinDFAList b ℕ p.1).1.2), p.2) :=
    ((htbl_dfa.comp (Primrec.fst.comp (hlist.comp Primrec.fst))).pair
      (Primrec.snd.comp (hlist.comp Primrec.fst))).pair Primrec.snd
  refine ((primrec_digitCodeOfTable b permList).comp htbl).to_comp.of_eq fun ⟨M, d⟩ ↦ ?_
  rw [digitFormula, encodeBoundedFormula_exsN]
  have hfin : ∀ n, List.range n = (List.finRange n).map Fin.val := fun n ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hstep_tbl : ∀ (q : Fin M.dfa.stateCount) (c : Fin b),
      rawStep (FinDFA.equivTableCode M.dfa).1.2.1 q.val ((permList[c.val]?).getD 0) =
        (M.dfa.step q c).val := fun q c ↦ by
    let e := Fintype.equivFin (Fin b)
    have hperm : (permList[c.val]?).getD 0 = (e c).val := by
      rw [List.getElem?_eq_getElem (by simp [permList])]; simp [permList, e]
    rw [hperm, rawStep]
    change (((List.ofFn fun q' : Fin M.dfa.stateCount ↦
      List.ofFn fun j : Fin (Fintype.card (Fin b)) ↦
        (M.dfa.step q' (e.symm j)).val)[q.val]?).getD [])[(e c).val]?.getD 0 =
      (M.dfa.step q c).val
    simp only [q.isLt, List.getElem?_eq_getElem, List.length_ofFn, Option.getD_some,
      List.getElem_ofFn, Fin.eta, (e c).isLt, e.symm_apply_apply]
  have hm_eq : (FinDFA.equivTableCode M.dfa).1.1 = M.dfa.stateCount := rfl
  have hs_eq : (FinDFA.equivTableCode M.dfa).1.2.2.1 = M.dfa.start.val := rfl
  have houts_eq : (FinDFAO.equivFinDFAList b ℕ M).1.2 = List.ofFn M.output := rfl
  dsimp only [digitCodeOfTable, digitStepItem, isRunBody]; rw [hm_eq, hs_eq, houts_eq]
  refine congrArg (exCode^[1 + M.dfa.stateCount]) ?_
  simp only [Function.comp_apply, encodeBoundedFormula_inf, encodeBoundedFormula_all,
    encodeBoundedFormula_imp, encodeBoundedFormula_foldInf, encodeBoundedFormula_foldSup,
    encodeBoundedFormula_digitEq, encodeBoundedFormula_isPow, encodeBoundedFormula_le,
    encodeBoundedFormula_ltUniv, encodeTerm_oneTerm, encodeTerm_var_inr,
    Fin.val_castSucc, Fin.val_last, List.map_map]
  refine congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode rfl ?_) ?_) ?_
  · refine congrArg₂ andCode rfl (congrArg (List.foldr andCode topCode) ?_)
    rw [hfin M.dfa.stateCount, List.filter_map, List.map_map]
    refine congrArg₂ List.map (funext fun q ↦ ?_) (List.filter_congr fun q _ ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [encodeBoundedFormula_digitEq, encodeTerm_oneTerm, encodeTerm_var_inr]
    · simp [bne, Fin.ext_iff]
  · refine congrArg allCode (congrArg₂ impCode rfl (congrArg (List.foldr andCode topCode) ?_))
    rw [hfin M.dfa.stateCount, List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun q _ ↦ ?_)
    rw [hfin b, List.map_map, List.map_map]
    refine List.map_congr_left fun c _ ↦ ?_
    simp only [Function.comp_apply, encodeBoundedFormula_imp, encodeBoundedFormula_inf,
      encodeBoundedFormula_foldInf, encodeBoundedFormula_digitEq, encodeTerm_nsmul,
      encodeTerm_var_inr, Fin.val_castSucc, hstep_tbl q c, List.map_map]
    refine congrArg₂ impCode rfl
      (congrArg₂ andCode rfl (congrArg (List.foldr andCode topCode) ?_))
    rw [List.filter_map, List.map_map]
    refine congrArg₂ List.map (funext fun r ↦ ?_) (List.filter_congr fun r _ ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [encodeBoundedFormula_digitEq, encodeTerm_nsmul, encodeTerm_var_inr,
        Fin.val_castSucc]
      rfl
    · simp only [bne]; rfl
  · refine congrArg (List.foldr orCode falsumCode) ?_
    rw [hfin M.dfa.stateCount, List.filter_map, List.map_map]
    refine congrArg₂ List.map (funext fun q ↦ ?_) (List.filter_congr fun q _ ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [encodeBoundedFormula_digitEq, encodeTerm_var_inr, encodeTerm_var_inr]; rfl
    · simp [q.isLt]

/-- Constructing the sentence code of `digitFormulaAt b M d n` from `(M, d, n)` is computable. -/
theorem computable_encodeBoundedFormula_digitFormulaAt (b : ℕ) :
    Computable fun p : FinDFAO b ℕ × ℕ × ℕ ↦
      encodeSentence (digitFormulaAt b p.1 p.2.1 p.2.2) := by
  have h1 : Computable fun p : FinDFAO b ℕ × ℕ × ℕ ↦ (p.1, p.2.1) :=
    Computable.fst.pair ((Computable.fst : Computable fun q : ℕ × ℕ ↦ q.1).comp Computable.snd)
  have hdig := (computable_encodeBoundedFormula_digitFormula b).comp h1
  have h2 : Computable fun p : FinDFAO b ℕ × ℕ × ℕ ↦ p.2.2 :=
    (Computable.snd : Computable fun q : ℕ × ℕ ↦ q.2).comp Computable.snd
  have hnat := primrec_natCastTermCode.to_comp.comp h2
  exact (primrec_exCode.to_comp.comp (primrec₂_andCode.to_comp.comp
    (primrec₂_equalCode.to_comp.comp (Computable.const (varCode 1)) hnat) hdig)).of_eq
    fun ⟨M, d, n⟩ ↦ by
    rw [digitFormulaAt_def, encodeSentence_def, encodeFormula_def, encodeBoundedFormula_ex,
      encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual]
    dsimp only [Function.comp_apply]; rw [encodeTerm_var_inr, encodeTerm_natCast]; rfl

/-! ### 4. Concrete Witnesses -/

/-- Concrete positive witness: `digitFormulaAt 2 M 1 5` holds in `buchiStructureNat 2` for the
one-state `FinDFAO` constantly outputting `1`. -/
theorem realize_digitFormulaAt_const_one :
    let M : FinDFAO 2 ℕ := ⟨⟨1, fun _ _ ↦ 0, 0, fun _ ↦ false⟩, fun _ ↦ 1⟩
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) (digitFormulaAt 2 M 1 5) := by
  dsimp only
  rw [realize_digitFormulaAt_iff (b := 2) (by decide), FinDFAO.toSeq_def]

/-- Concrete negative witness: `digitFormulaAt 2 M 0 5` does not hold in `buchiStructureNat 2`
for the one-state `FinDFAO` constantly outputting `1`. -/
theorem not_realize_digitFormulaAt_const_zero :
    let M : FinDFAO 2 ℕ := ⟨⟨1, fun _ _ ↦ 0, 0, fun _ ↦ false⟩, fun _ ↦ 1⟩
    ¬ @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) (digitFormulaAt 2 M 0 5) := by
  dsimp only
  rw [realize_digitFormulaAt_iff (b := 2) (by decide), FinDFAO.toSeq_def]
  decide

/-- Concrete two-state witness: `digitFormulaAt 2 M 0 3` holds in `buchiStructureNat 2` for the
Thue–Morse parity `FinDFAO` (reading base-2 digits of `3`, `[1, 1]`, and outputting `0`). -/
theorem realize_digitFormulaAt_parity_three :
    let M : FinDFAO 2 ℕ :=
      ⟨⟨2, fun q c ↦ if c.val = 1 then 1 - q else q, 0, fun _ ↦ false⟩, fun q ↦ q.val⟩
    @Sentence.Realize Language.buchi ℕ (buchiStructureNat 2) (digitFormulaAt 2 M 0 3) := by
  dsimp only
  rw [realize_digitFormulaAt_iff (b := 2) (by decide), FinDFAO.toSeq_def]
  decide

end FirstOrder.Buchi
