module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Imps
public import PaperLib.Computability.ProofComplexity.ExtendedFrege.SimulationSchemas
public import PaperLib.Computability.ProofComplexity.MergeResolution.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Chew–Slivovsky Simulation Base: Phase 0 Extensions and DAG Equivalence

This module defines the extension-variable layout (`mresExtBase`, `mresExtId`, `mergeNodeFormula`),
upfront Phase 0 extension definitions (`phase0Lines`, `findExtLineIdx`), strategy/clause
antecedents (`stratAntPairs`, `stratAnts`, `clauseAnts`, `lineAnts`, `lineFormula`), and the
sorted-pair DAG-equivalence chunk (`isoPairsSorted`, `chunkDagEquivStep`, `chunkDagEquiv`) for the
Chew–Slivovsky simulation of Merge Resolution by `QBF-eFrege`, all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.mresExtBase`, `PaperLib.PrenexQBF.mresExtId`,
  `PaperLib.PrenexQBF.mergeNodeFormula`: extension variable ID layout for merge-map nodes.
* `PaperLib.PrenexQBF.phase0Lines`, `PaperLib.PrenexQBF.findExtLineIdx`: Phase 0
  extension definitions and line-index lookup.
* `PaperLib.PrenexQBF.stratAntPairs`, `PaperLib.PrenexQBF.stratAnts`,
  `PaperLib.PrenexQBF.clauseAnts`, `PaperLib.PrenexQBF.lineAnts`,
  `PaperLib.PrenexQBF.lineFormula`: canonical `QBF-eFrege` line formulas.
* `PaperLib.PrenexQBF.isoPairsSorted`, `PaperLib.PrenexQBF.chunkDagEquiv`: executable
  merge-map DAG-equivalence proof chunk.

## Main results

* `PaperLib.PrenexQBF.isQBFeFregeDeriv_phase0Lines`: soundness of Phase 0.
* `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkDagEquiv`: soundness of `chunkDagEquiv`.

## References

* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
-/

public section

namespace PaperLib.PrenexQBF

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open PaperLib.Computability.ProofComplexity.ExtendedFrege

/-! ### Basic `imps` and `QBF-eFrege` prefix helpers -/

/-- Substituting atom `u` in `imps Δ φ` distributes over `Δ` and `φ`. -/
theorem substAtomBool_imps (Δ : List (Formula ℕ)) (φ : Formula ℕ) (u : ℕ) (b : Bool) :
    substAtomBool (imps Δ φ) u b =
      imps (Δ.map fun a ↦ substAtomBool a u b) (substAtomBool φ u b) := by
  induction Δ with | nil => rfl | cons a t ih =>
    simp only [imps_cons, List.map_cons, substAtomBool_imp, ih]

/-- Substituting an atom not in `formulaVars φ` leaves `φ` unchanged. -/
theorem substAtomBool_of_not_mem {φ : Formula ℕ} {u : ℕ} (hu : u ∉ formulaVars φ) (b : Bool) :
    substAtomBool φ u b = φ := by
  induction φ with
  | atom x => simp [show x ≠ u from fun heq ↦ hu (by simp [heq])] | falsum => rfl
  | and _ _ iha ihc | or _ _ iha ihc | imp _ _ iha ihc =>
    simp only [formulaVars_and, formulaVars_or, formulaVars_imp, List.mem_append, not_or] at hu
    simp [iha hu.1, ihc hu.2]

/-- Prefix preservation of `List.getD` under right-append. -/
theorem getD_append_left {ls ext : List (Formula ℕ × QBFeFregeStep)} {i : ℕ} (hi : i < ls.length) :
    ((ls ++ ext).getD i (.falsum, .hyp 0)).1 = (ls.getD i (.falsum, .hyp 0)).1 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
    ← List.getD_eq_getElem _ _ hi]

/-- Appending a tagged Frege axiom preserves `IsQBFeFregeDeriv`. -/
theorem isQBFeFregeDeriv_append_ax {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (h : IsQBFeFregeDeriv Φ ls) (t : FregeAxiomTag) :
    IsQBFeFregeDeriv Φ (ls ++ [(t.formula, QBFeFregeStep.ax t)]) ∧
      ((ls ++ [(t.formula, QBFeFregeStep.ax t)]).getD ls.length (.falsum, .hyp 0)).1 =
        t.formula := by
  refine ⟨h.append_step (by simp), ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

/-- Appending a valid modus ponens step preserves `IsQBFeFregeDeriv`. -/
theorem isQBFeFregeDeriv_append_mp {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (h : IsQBFeFregeDeriv Φ ls) {φ ψ : Formula ℕ} {i j : ℕ} (hi : i < ls.length)
    (hj : j < ls.length) (h1 : (ls.getD i (.falsum, .hyp 0)).1 = φ)
    (h2 : (ls.getD j (.falsum, .hyp 0)).1 = .imp φ ψ) :
    IsQBFeFregeDeriv Φ (ls ++ [(ψ, QBFeFregeStep.mp i j)]) ∧
      ((ls ++ [(ψ, QBFeFregeStep.mp i j)]).getD ls.length (.falsum, .hyp 0)).1 = ψ := by
  refine ⟨h.append_step ?_, ?_⟩
  · rw [checkQBFeFregeStepB_mp]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [getD_append_left hi, getD_append_left hj, h1, h2]; exact ⟨⟨hi, hj⟩, rfl⟩
  · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

/-- Helper chunk deriving `imps Γ ψ` from a constant-size schema proving `φ₁ → φ₂ → ψ`
and lifted antecedent proofs. -/
@[expose] def chunkApplySchema2 (Γ : List (Formula ℕ)) {k : ℕ}
    (sc : List (SchemaFormula k × SchemaStep k)) (env : Fin k → Formula ℕ)
    (a b c : Formula ℕ) (iA iB off : ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let c1 := instSchema sc env off
  let i1 := off + c1.length - 1
  let c2 := chunkImpsLift Γ (.imp a (.imp b c)) i1 (off + c1.length)
  let i2 := chunkImpsLiftIdx Γ i1 (off + c1.length)
  let c3 := chunkImpsMp Γ a (.imp b c) i2 iA (off + c1.length + c2.length)
  let i3 := off + c1.length + c2.length + c3.length - 1
  let c4 := chunkImpsMp Γ b c i3 iB (off + c1.length + c2.length + c3.length)
  c1 ++ c2 ++ c3 ++ c4

/-- Soundness of `chunkApplySchema2`. -/
theorem isQBFeFregeDeriv_append_chunkApplySchema2 {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (h : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)}
    {target : SchemaFormula k} (hsc : checkSchemaB sc target = true)
    (env : Fin k → Formula ℕ) (a b c : Formula ℕ)
    (htgt : target.inst env = .imp a (.imp b c)) {iA iB : ℕ}
    (hA : iA < ls.length) (hB : iB < ls.length)
    (hAeq : (ls.getD iA (.falsum, .hyp 0)).1 = imps Γ a)
    (hBeq : (ls.getD iB (.falsum, .hyp 0)).1 = imps Γ b) :
    IsQBFeFregeDeriv Φ (ls ++ chunkApplySchema2 Γ sc env a b c iA iB ls.length) ∧
      0 < (chunkApplySchema2 Γ sc env a b c iA iB ls.length).length ∧
      ((ls ++ chunkApplySchema2 Γ sc env a b c iA iB ls.length).getD
        ((ls ++ chunkApplySchema2 Γ sc env a b c iA iB ls.length).length - 1)
        (.falsum, .hyp 0)).1 = imps Γ c := by
  obtain ⟨hd1, hl1⟩ := isQBFeFregeDeriv_append_instSchema h hsc env
  set c1 := instSchema sc env ls.length
  have hc1Pos := length_pos_instSchema_of_checkSchemaB hsc env ls.length
  have hi1 : ls.length + c1.length - 1 < (ls ++ c1).length := by simp; omega
  have h1Eq : ((ls ++ c1).getD (ls.length + c1.length - 1) (.falsum, .hyp 0)).1 =
      .imp a (.imp b c) := by
    rw [← htgt, show ls.length + c1.length - 1 = (ls ++ c1).length - 1 by simp]; exact hl1
  obtain ⟨hd2, hlen2, hi2, h2Eq⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd1 Γ _ hi1 h1Eq
  set c2 := chunkImpsLift Γ (.imp a (.imp b c)) (ls.length + c1.length - 1) (ls ++ c1).length
  obtain ⟨hd3, hlen3, hl3⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd2 Γ a (.imp b c)
    (iArg := iA) hi2 (by simp only [List.length_append]; omega) h2Eq
    (by rw [getD_append_left (by simp only [List.length_append]; omega), getD_append_left hA, hAeq])
  set c3 := chunkImpsMp Γ a (.imp b c)
    (chunkImpsLiftIdx Γ (ls.length + c1.length - 1) (ls ++ c1).length) iA ((ls ++ c1) ++ c2).length
  obtain ⟨hd4, _, hl4⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd3 Γ b c
    (iImp := (((ls ++ c1) ++ c2) ++ c3).length - 1) (iArg := iB)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) hl3 (by
      rw [getD_append_left (by simp only [List.length_append]; omega),
        getD_append_left (by simp only [List.length_append]; omega), getD_append_left hB, hBeq])
  have hEq : ls ++ chunkApplySchema2 Γ sc env a b c iA iB ls.length =
      (((ls ++ c1) ++ c2) ++ c3) ++ chunkImpsMp Γ b c ((((ls ++ c1) ++ c2) ++ c3).length - 1)
        iB (((ls ++ c1) ++ c2) ++ c3).length := by
    unfold chunkApplySchema2; dsimp only [c1, c2, c3]
    simp only [List.length_append, List.append_assoc, Nat.add_assoc]
  rw [hEq]; refine ⟨hd4, ?_, hl4⟩
  unfold chunkApplySchema2
  simp only [List.length_append, length_instSchema, length_chunkImpsLift, length_chunkImpsMp]
  omega

/-- Helper chunk deriving `imps Γ (a ↔ c)` from `iAB : imps Γ (a ↔ b)` and
`iBC : imps Γ (b ↔ c)`. -/
@[expose] def chunkIffTransImps (Γ : List (Formula ℕ)) (a b c : Formula ℕ) (iAB iBC off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  chunkApplySchema2 Γ schemaIffTrans ![a, b, c]
    (formulaIff a b) (formulaIff b c) (formulaIff a c) iAB iBC off

/-- `chunkIffTransImps` is a special case of `chunkApplySchema2` on `schemaIffTrans`. -/
theorem chunkIffTransImps_eq_chunkApplySchema2 (Γ : List (Formula ℕ)) (a b c : Formula ℕ)
    (iAB iBC off : ℕ) :
    chunkIffTransImps Γ a b c iAB iBC off =
      chunkApplySchema2 Γ schemaIffTrans ![a, b, c]
        (formulaIff a b) (formulaIff b c) (formulaIff a c) iAB iBC off := rfl

/-- Soundness of `chunkIffTransImps`. -/
theorem isQBFeFregeDeriv_append_chunkIffTransImps {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (h : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) (a b c : Formula ℕ) {iAB iBC : ℕ}
    (hAB : iAB < ls.length) (hBC : iBC < ls.length)
    (hABeq : (ls.getD iAB (.falsum, .hyp 0)).1 = imps Γ (formulaIff a b))
    (hBCeq : (ls.getD iBC (.falsum, .hyp 0)).1 = imps Γ (formulaIff b c)) :
    IsQBFeFregeDeriv Φ (ls ++ chunkIffTransImps Γ a b c iAB iBC ls.length) ∧
      0 < (chunkIffTransImps Γ a b c iAB iBC ls.length).length ∧
      ((ls ++ chunkIffTransImps Γ a b c iAB iBC ls.length).getD
        ((ls ++ chunkIffTransImps Γ a b c iAB iBC ls.length).length - 1) (.falsum, .hyp 0)).1 =
        imps Γ (formulaIff a c) :=
  isQBFeFregeDeriv_append_chunkApplySchema2 h Γ checkSchemaB_schemaIffTrans ![a, b, c]
    _ _ _ rfl hAB hBC hABeq hBCeq

/-- Exact line count of `chunkApplySchema2`. -/
@[simp] theorem length_chunkApplySchema2 {k : ℕ} (Γ : List (Formula ℕ))
    (sc : List (SchemaFormula k × SchemaStep k)) (env : Fin k → Formula ℕ)
    (a b c : Formula ℕ) (iA iB off : ℕ) :
    (chunkApplySchema2 Γ sc env a b c iA iB off).length = sc.length + 22 * Γ.length + 14 := by
  unfold chunkApplySchema2
  simp only [List.length_append, length_instSchema, length_chunkImpsLift, length_chunkImpsMp]
  omega

/-- Exact line count of `chunkIffTransImps`. -/
@[simp] theorem length_chunkIffTransImps (Γ : List (Formula ℕ)) (a b c : Formula ℕ)
    (iAB iBC off : ℕ) :
    (chunkIffTransImps Γ a b c iAB iBC off).length =
      schemaIffTrans.length + 22 * Γ.length + 14 :=
  length_chunkApplySchema2 Γ schemaIffTrans ![a, b, c] _ _ _ iAB iBC off

/-! ### Phase 0: Extension variable ID scheme and upfront definitions -/

/-- Strict upper bound `1 + max Φ.vars` guaranteeing freshness of all extension variables. -/
@[expose] def mresExtBase (Φ : PCNF) : ℕ :=
  Φ.vars.foldl max 0 + 1

/-- Every variable in `Φ.vars` is strictly smaller than `mresExtBase Φ`. -/
theorem lt_mresExtBase {Φ : PCNF} {v : ℕ} (hv : v ∈ Φ.vars) : v < mresExtBase Φ := by
  have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l; induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons y t ih =>
      intro acc; simp only [List.foldl_cons]; have ⟨h1, h2⟩ := ih (max acc y)
      refine ⟨(le_max_left acc y).trans h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | ht
      · exact (le_max_right acc x).trans h1
      · exact h2 x ht
  have := (hle Φ.vars 0).2 v hv; unfold mresExtBase; omega

/-- Extension variable ID assigned to merge-map node `(i, j, id)` in an `M-Res` derivation. -/
@[expose] def mresExtId (base uLen idStride i j id : ℕ) : ℕ :=
  base + (i * uLen + j) * idStride + id

/-- Every `mresExtId` is at least `base`. -/
theorem le_mresExtId (base uLen idStride i j id : ℕ) :
    base ≤ mresExtId base uLen idStride i j id := by unfold mresExtId; omega

/-- Strict lexicographic monotonicity of `mresExtId` in `(i, j, id)`. -/
theorem mresExtId_lt_of_lex {base uLen idStride i₁ j₁ id₁ i₂ j₂ id₂ : ℕ}
    (hj₁ : j₁ < uLen) (hid₁ : id₁ < idStride)
    (hlex : i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂) ∨ (i₁ = i₂ ∧ j₁ = j₂ ∧ id₁ < id₂)) :
    mresExtId base uLen idStride i₁ j₁ id₁ < mresExtId base uLen idStride i₂ j₂ id₂ := by
  unfold mresExtId
  rcases hlex with hi | ⟨rfl, hj⟩ | ⟨rfl, rfl, hid⟩
  · have h1 : i₁ * uLen + j₁ < i₂ * uLen + j₂ := by
      have : (i₁ + 1) * uLen ≤ i₂ * uLen := Nat.mul_le_mul_right uLen hi
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : (i₁ * uLen + j₁ + 1) * idStride ≤ (i₂ * uLen + j₂) * idStride :=
      Nat.mul_le_mul_right idStride h1
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  · have h2 : (i₁ * uLen + j₁ + 1) * idStride ≤ (i₁ * uLen + j₂) * idStride :=
      Nat.mul_le_mul_right idStride (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  · omega

/-- Defining formula `θ` for a `MergeNode` at `(i, j)`. -/
@[expose] def mergeNodeFormula (base uLen idStride i j : ℕ) : MergeNode → Formula ℕ
  | .const b => formulaBool b
  | .branch x a b =>
    .or (.and (.atom x) (.atom (mresExtId base uLen idStride i j b)))
      (.and (Proposition.neg (.atom x)) (.atom (mresExtId base uLen idStride i j a)))

/-- `mergeNodeFormula` on `.const`. -/
@[simp] theorem mergeNodeFormula_const (base uLen idStride i j : ℕ) (b : Bool) :
    mergeNodeFormula base uLen idStride i j (.const b) = formulaBool b := rfl

/-- `mergeNodeFormula` on `.branch`. -/
@[simp] theorem mergeNodeFormula_branch (base uLen idStride i j x a b : ℕ) :
    mergeNodeFormula base uLen idStride i j (.branch x a b) =
      .or (.and (.atom x) (.atom (mresExtId base uLen idStride i j b)))
        (.and (Proposition.neg (.atom x)) (.atom (mresExtId base uLen idStride i j a))) := rfl

/-- Phase 0 of `mResToQBFeFrege`: emit `.ext` definitions for every node of every non-trivial
merge-map in `ls`, in strictly increasing order of `mresExtId`. -/
@[expose] def phase0Lines (Φ : PCNF) (ls : List (MResLine × MResStep)) :
    List (Formula ℕ × QBFeFregeStep) :=
  let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
  ls.zipIdx.flatMap fun (entry, i) ↦ entry.1.2.zipIdx.flatMap fun ((u, M), j) ↦
    match M with
    | .trivial => []
    | .dag _ ns => ns.map fun (id, nd) ↦
      let e := mresExtId base uLen idStride i j id
      let θ := mergeNodeFormula base uLen idStride i j nd
      (formulaIff (.atom e) θ, .ext e (pcnfVarLevel Φ u - 1) θ)

/-- Locate the Phase 0 line index declaring extension variable `e`. -/
@[expose] def findExtLineIdx (ls0 : List (Formula ℕ × QBFeFregeStep)) (e : ℕ) : ℕ :=
  ls0.findIdx fun p ↦ match p.2 with | .ext e' _ _ => e' == e | _ => false

/-- Prefix-order monotonicity of `pcnfVarLevel` along `Φ.univVars`. -/
theorem pcnfVarLevel_univVars_mono {Φ : PCNF} (hwf : Φ.WellFormed) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < Φ.univVars.length) (hj₂ : j₂ < Φ.univVars.length) (h : j₁ ≤ j₂) :
    pcnfVarLevel Φ (Φ.univVars[j₁]) ≤ pcnfVarLevel Φ (Φ.univVars[j₂]) := by
  have haux : ∀ (qs : List (Bool × List ℕ)) (off : ℕ),
      (qs.filter fun blk ↦ !blk.1).flatMap Prod.snd =
        (((qs.zipIdx off).filter fun p ↦ !p.1.1).flatMap fun p ↦
          p.1.2.map fun v ↦ (v, p.2)).map Prod.fst := by
    intro qs; induction qs with
    | nil => intro _; simp
    | cons b' t' ih' =>
      intro off; simp only [List.zipIdx_cons, List.filter_cons]
      cases b'.1 <;> simp [List.map_flatMap, List.map_map, Function.comp_def, ih' (off + 1)]
  let tagged := ((Φ.qprefix.zipIdx.filter fun p ↦ !p.1.1).flatMap fun p ↦
    p.1.2.map fun v ↦ (v, p.2))
  have hpw : tagged.Pairwise fun a b ↦ a.2 ≤ b.2 := by
    have hgen : ∀ (l : List (Bool × List ℕ)) (off : ℕ),
        (((l.zipIdx off).filter fun p ↦ !p.1.1).flatMap fun p ↦
          p.1.2.map fun v ↦ (v, p.2)).Pairwise fun a b ↦ a.2 ≤ b.2 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons blk t ih =>
        intro off; simp only [List.zipIdx_cons, List.filter_cons]; cases blk.1
        · simp only [Bool.not_false, ↓reduceIte, List.flatMap_cons, List.pairwise_append]
          refine ⟨by rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ ↦ le_rfl,
            ih (off + 1), fun a ha b hb ↦ ?_⟩
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
          obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.1 hb; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hbp
          obtain ⟨k, _, hpeq⟩ := List.getElem_of_mem (List.mem_filter.1 hp).1
          simp only [List.getElem_zipIdx] at hpeq; have : p.2 = off + 1 + k := by rw [← hpeq]
          omega
        · simpa using ih (off + 1)
    exact hgen Φ.qprefix 0
  have hlen : tagged.length = Φ.univVars.length := by
    rw [PCNF.univVars_of_qprefix_eq rfl, haux Φ.qprefix 0, List.length_map]
  have hget : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (tagged[j]'(hlen ▸ hj)).1 = Φ.univVars[j] ∧
      (tagged[j]'(hlen ▸ hj)).2 < Φ.qprefix.length ∧
      (tagged[j]'(hlen ▸ hj)).1 ∈ (Φ.qprefix[(tagged[j]'(hlen ▸ hj)).2]'(by
        obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.1 (List.getElem_mem (hlen ▸ hj : j < tagged.length))
        obtain ⟨_, _, hveq⟩ := List.mem_map.1 hbp
        rw [← hveq]
        exact (List.getElem?_eq_some_iff.1
          (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hp).1)).1)).2 := by
    intro j hj
    have h1 : (tagged.map Prod.fst)[j]'(by simp [hlen, hj]) = Φ.univVars[j] := by
      have heq := haux Φ.qprefix 0; change Φ.univVars = tagged.map Prod.fst at heq; simp [heq]
    obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.1 (List.getElem_mem (hlen ▸ hj : j < tagged.length))
    obtain ⟨v, hv, hveq⟩ := List.mem_map.1 hbp
    obtain ⟨hplt, hpeq⟩ := List.getElem?_eq_some_iff.1
      (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hp).1)
    exact ⟨by simpa using h1, by rw [← hveq]; exact hplt, by simp only [← hveq, hpeq]; exact hv⟩
  obtain ⟨h1a, h1b, h1c⟩ := hget j₁ hj₁; obtain ⟨h2a, h2b, h2c⟩ := hget j₂ hj₂
  rw [← h1a, ← h2a, pcnfVarLevel_eq_of_mem_block hwf h1b h1c,
    pcnfVarLevel_eq_of_mem_block hwf h2b h2c]
  rcases Nat.lt_or_eq_of_le h with hlt | rfl
  · have := (List.pairwise_iff_getElem.1 hpw) j₁ j₂ (hlen ▸ hj₁) (hlen ▸ hj₂) hlt; omega
  · exact le_rfl

/-- Phase 0 produces a valid `QBF-eFrege` derivation in which every declared extension variable has
the expected level and defining formula. -/
theorem isQBFeFregeDeriv_phase0Lines {Φ : PCNF} {ls : List (MResLine × MResStep)}
    (hwf : Φ.WellFormed) (hderiv : IsMResDeriv .bothWeak Φ ls) :
    IsQBFeFregeDeriv Φ (phase0Lines Φ ls) ∧
      (∀ p ∈ phase0Lines Φ ls, ∃ e lv θ, p = (formulaIff (.atom e) θ, .ext e lv θ) ∧
        mresExtBase Φ ≤ e) ∧
      (∀ (i : ℕ) (hi : i < ls.length) (j : ℕ) (hj : j < Φ.univVars.length)
          (r : ℕ) (ns : List (ℕ × MergeNode)) (id : ℕ) (nd : MergeNode),
        ((ls[i]).1.2.getD j (0, .trivial)) = (Φ.univVars[j], .dag r ns) →
        (id, nd) ∈ ns →
        let e := mresExtId (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i j id
        let θ := mergeNodeFormula (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i j nd
        let k := findExtLineIdx (phase0Lines Φ ls) e
        k < (phase0Lines Φ ls).length ∧
        ((phase0Lines Φ ls).getD k (.falsum, .hyp 0)).1 = formulaIff (.atom e) θ ∧
        (extVarsBefore (phase0Lines Φ ls) (phase0Lines Φ ls).length).find? (fun p ↦ p.1 == e) =
          some (e, pcnfVarLevel Φ (Φ.univVars[j]) - 1)) := by
  set base := mresExtBase Φ
  set uLen := Φ.univVars.length + 1
  set idStride := ls.length + 2
  let itemLine (q : (((ℕ × ℕ) × ℕ) × ℕ) × MergeNode) : Formula ℕ × QBFeFregeStep :=
    let e := mresExtId base uLen idStride q.1.1.1.1 q.1.1.1.2 q.1.1.2
    let θ := mergeNodeFormula base uLen idStride q.1.1.1.1 q.1.1.1.2 q.2
    (formulaIff (.atom e) θ, .ext e (pcnfVarLevel Φ q.1.2 - 1) θ)
  let items : List ((((ℕ × ℕ) × ℕ) × ℕ) × MergeNode) :=
    ls.zipIdx.flatMap fun (entry, i) ↦
      entry.1.2.zipIdx.flatMap fun ((u, M), j) ↦
        match M with
        | .trivial => []
        | .dag _ ns => ns.map fun (id, nd) ↦ ((((i, j), id), u), nd)
  have hphaseEq : phase0Lines Φ ls = items.map itemLine := by
    unfold phase0Lines items itemLine; simp only [List.map_flatMap]
    refine List.flatMap_congr fun ⟨_, _⟩ _ ↦ List.flatMap_congr fun ⟨⟨_, M⟩, _⟩ _ ↦ ?_
    cases M <;> simp [List.map_map, Function.comp_def, base, uLen, idStride]
  have hitemWf : ∀ q ∈ items,
      q.1.1.1.1 < ls.length ∧ q.1.1.1.2 < Φ.univVars.length ∧ q.1.1.2 < idStride ∧
      q.1.2 ∈ Φ.univVars ∧
      (match q.2 with
       | .const _ => True
       | .branch x a b => x ∈ Φ.existVars ∧ Φ.Precedes x q.1.2 ∧ a < q.1.1.2 ∧ b < q.1.1.2 ∧
           ∃ q₁ q₂, ((((q.1.1.1.1, q.1.1.1.2), a), q.1.2), q₁) ∈ items ∧
             ((((q.1.1.1.1, q.1.1.1.2), b), q.1.2), q₂) ∈ items) := by
    intro q hq
    obtain ⟨⟨entry, i⟩, hiMem, hq1⟩ := List.mem_flatMap.1 hq
    obtain ⟨hi, hEntry⟩ := List.getElem?_eq_some_iff.1
      (by simpa using List.mem_zipIdx_iff_getElem?.1 hiMem)
    obtain ⟨_, _, hkeys, hallM⟩ := mresLineWfB_eq_true_iff.1 (hderiv.lineWfB hi)
    rw [hEntry] at hkeys hallM
    obtain ⟨⟨⟨u, M⟩, j⟩, hjMem, hq2⟩ := List.mem_flatMap.1 hq1
    obtain ⟨hj, hUM⟩ := List.getElem?_eq_some_iff.1
      (by simpa using List.mem_zipIdx_iff_getElem?.1 hjMem)
    have hjU : j < Φ.univVars.length := by have := congrArg List.length hkeys; simp at this; omega
    have huEq : u = Φ.univVars[j] := Option.some.inj
      (by simpa [hj, hjU, hUM] using congrArg (fun l ↦ l[j]?) hkeys)
    have hMwf := hallM (u, M) (by rw [← hUM]; exact List.getElem_mem hj)
    cases M with
    | trivial => simp at hq2
    | dag r ns =>
      obtain ⟨⟨id, nd⟩, hndMem, rfl⟩ := List.mem_map.1 hq2; dsimp only
      obtain ⟨_, _, hallN⟩ := MergeMap.wfB_dag_iff.1 hMwf
      obtain ⟨hidLt, hndOk⟩ := hallN (id, nd) hndMem
      refine ⟨hi, hjU, by omega, huEq ▸ List.getElem_mem hjU, ?_⟩
      cases hnd : nd with
      | const _ => trivial
      | branch x a b =>
        rw [hnd] at hndOk; obtain ⟨hxE, hpr, ha, hb, ⟨nda, haM⟩, ⟨ndb, hbM⟩⟩ := hndOk
        exact ⟨hxE, hpr, ha, hb, nda, ndb,
          List.mem_flatMap.2 ⟨(entry, i), hiMem, List.mem_flatMap.2 ⟨((u, .dag r ns), j), hjMem,
            List.mem_map.2 ⟨(a, nda), haM, rfl⟩⟩⟩,
          List.mem_flatMap.2 ⟨(entry, i), hiMem, List.mem_flatMap.2 ⟨((u, .dag r ns), j), hjMem,
            List.mem_map.2 ⟨(b, ndb), hbM, rfl⟩⟩⟩⟩
  have hpwLex : items.Pairwise fun q₁ q₂ ↦
      mresExtId base uLen idStride q₁.1.1.1.1 q₁.1.1.1.2 q₁.1.1.2 <
      mresExtId base uLen idStride q₂.1.1.1.1 q₂.1.1.1.2 q₂.1.1.2 := by
    unfold items
    rw [List.pairwise_flatMap]
    refine ⟨fun ⟨entry, i⟩ hiMem ↦ ?_, ?_⟩
    · obtain ⟨hi, hEntry⟩ := List.getElem?_eq_some_iff.1
        (by simpa using List.mem_zipIdx_iff_getElem?.1 hiMem)
      obtain ⟨_, _, hkeys, hallM⟩ := mresLineWfB_eq_true_iff.1 (hderiv.lineWfB hi)
      rw [hEntry] at hkeys hallM
      rw [List.pairwise_flatMap]
      refine ⟨fun ⟨⟨u, M⟩, j⟩ hjMem ↦ ?_, ?_⟩
      · obtain ⟨hj, hUM⟩ := List.getElem?_eq_some_iff.1
          (by simpa using List.mem_zipIdx_iff_getElem?.1 hjMem)
        have hjU : j < Φ.univVars.length := by
          have := congrArg List.length hkeys; simp at this; omega
        have hMwf := hallM (u, M) (by rw [← hUM]; exact List.getElem_mem hj)
        cases M with
        | trivial => simp
        | dag r ns =>
          obtain ⟨hs, _, hallN⟩ := MergeMap.wfB_dag_iff.1 hMwf
          have hpwN := MergeMap.idsSortedB_eq_true_iff.1 hs
          rw [List.pairwise_map] at hpwN ⊢
          refine hpwN.imp_of_mem fun {p₁ p₂} hp₁ _ hlt ↦ ?_
          exact mresExtId_lt_of_lex (by dsimp only [uLen]; omega)
            (by have := (hallN p₁ hp₁).1; dsimp only [idStride]; omega)
            (Or.inr (Or.inr ⟨rfl, rfl, hlt⟩))
      · have hpwJ : entry.1.2.zipIdx.Pairwise fun a b ↦ a.2 < b.2 := by
          rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
        refine hpwJ.imp_of_mem fun {a b} ha _ hlt q₁ hq₁ q₂ hq₂ ↦ ?_
        obtain ⟨haLt, haEq⟩ := List.getElem?_eq_some_iff.1
          (by simpa using List.mem_zipIdx_iff_getElem?.1 ha)
        have hj1U : a.2 < Φ.univVars.length := by
          have := congrArg List.length hkeys; simp at this; omega
        have hMwf := hallM a.1 (by rw [← haEq]; exact List.getElem_mem haLt)
        rcases a with ⟨⟨u₁, M₁⟩, j₁⟩
        rcases b with ⟨⟨u₂, M₂⟩, j₂⟩
        dsimp only at hj1U hMwf hlt hq₁ hq₂
        have hid1 : q₁.1.1.2 < idStride := by
          cases M₁ with
          | trivial => simp at hq₁
          | dag r ns =>
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq₁
            have := ((MergeMap.wfB_dag_iff.1 hMwf).2.2 p hp).1
            dsimp only [idStride]; omega
        have h12 : q₁.1.1.1.1 = q₂.1.1.1.1 ∧ q₁.1.1.1.2 = j₁ ∧ q₂.1.1.1.2 = j₂ := by
          cases M₁ with
          | trivial => simp at hq₁
          | dag _ _ =>
            cases M₂ with
            | trivial => simp at hq₂
            | dag _ _ =>
              obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.1 hq₁
              obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.1 hq₂
              exact ⟨rfl, rfl, rfl⟩
        rw [h12.1, h12.2.1, h12.2.2]
        exact mresExtId_lt_of_lex (by dsimp only [uLen]; omega) hid1 (Or.inr (Or.inl ⟨rfl, hlt⟩))
    · have hpwI : ls.zipIdx.Pairwise fun a b ↦ a.2 < b.2 := by
        rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
      have hfst : ∀ {a : (MResLine × MResStep) × ℕ} {q}, q ∈ a.1.1.2.zipIdx.flatMap
          (fun ((u, M), j) ↦ match M with
            | .trivial => []
            | .dag _ ns => ns.map fun (id, nd) ↦ ((((a.2, j), id), u), nd)) →
          q.1.1.1.1 = a.2 := fun hq ↦ by
        obtain ⟨⟨⟨_, Mx⟩, _⟩, _, hx⟩ := List.mem_flatMap.1 hq
        cases Mx with
        | trivial => simp at hx
        | dag _ _ => obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.1 hx; rfl
      refine hpwI.imp_of_mem fun {a b} ha _ hlt q₁ hq₁ q₂ hq₂ ↦ ?_
      have hwf1 : q₁.1.1.1.2 < uLen ∧ q₁.1.1.2 < idStride := by
        have hm := hitemWf q₁ (List.mem_flatMap.2 ⟨a, ha, hq₁⟩); dsimp only [uLen]; omega
      rw [hfst hq₁, hfst hq₂]
      exact mresExtId_lt_of_lex hwf1.1 hwf1.2 (Or.inl hlt)
  have huniq : ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ < items.length) (hm₂ : m₂ < items.length),
      mresExtId base uLen idStride items[m₁].1.1.1.1 items[m₁].1.1.1.2 items[m₁].1.1.2 =
      mresExtId base uLen idStride items[m₂].1.1.1.1 items[m₂].1.1.1.2 items[m₂].1.1.2 →
      m₁ = m₂ := fun hm₁ hm₂ heq ↦ by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact absurd ((List.pairwise_iff_getElem.1 hpwLex) _ _ hm₁ hm₂ h1) (by omega)
    · exact absurd ((List.pairwise_iff_getElem.1 hpwLex) _ _ hm₂ hm₁ h2) (by omega)
  -- Prove `IsQBFeFregeDeriv Φ (items.map itemLine)` using `hpwLex` and `hitemWf`!
  have hderiv0 : IsQBFeFregeDeriv Φ (items.map itemLine) := by
    intro pair hpair
    obtain ⟨hkLt, hkEq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hpair)
    set k := pair.2
    have hkIt : k < items.length := by simpa using hkLt
    rw [show pair.1 = itemLine items[k] by rw [List.getElem_map] at hkEq; exact hkEq.symm]
    set q := items[k]
    set e := mresExtId base uLen idStride q.1.1.1.1 q.1.1.1.2 q.1.1.2
    set θ := mergeNodeFormula base uLen idStride q.1.1.1.1 q.1.1.1.2 q.2
    obtain ⟨hi, hj, hid, huU, hqNd⟩ := hitemWf q (List.getElem_mem hkIt)
    have hprevLt : ∀ (m : ℕ) (hm : m < k),
        mresExtId base uLen idStride items[m].1.1.1.1 items[m].1.1.1.2 items[m].1.1.2 < e :=
      fun m hm ↦ (List.pairwise_iff_getElem.1 hpwLex) m k (hm.trans hkIt) hkIt hm
    have hθv : ∀ qm ∈ items, ∀ w ∈ formulaVars (mergeNodeFormula base uLen idStride
        qm.1.1.1.1 qm.1.1.1.2 qm.2),
        w < mresExtId base uLen idStride qm.1.1.1.1 qm.1.1.1.2 qm.1.1.2 := by
      intro qm hqmMem w hw
      obtain ⟨_, hqmJ, hqmId, _, hqmNd⟩ := hitemWf qm hqmMem
      cases hqm : qm.2 with
      | const b => rw [hqm] at hw; simp [mergeNodeFormula_const] at hw
      | branch x a b =>
        rw [hqm] at hw hqmNd
        simp only [mergeNodeFormula_branch, formulaVars_or, formulaVars_and, formulaVars_neg,
          formulaVars_atom, List.mem_append, List.mem_singleton] at hw
        rcases hw with (rfl | rfl) | (rfl | rfl)
        · exact (lt_mresExtBase (PCNF.mem_vars_of_mem_existVars hqmNd.1)).trans_le
            (le_mresExtId _ _ _ _ _ _)
        · exact mresExtId_lt_of_lex (by dsimp only [uLen]; omega)
            (by have := hqmNd.2.2.2.1; omega) (Or.inr (Or.inr ⟨rfl, rfl, hqmNd.2.2.2.1⟩))
        · exact (lt_mresExtBase (PCNF.mem_vars_of_mem_existVars hqmNd.1)).trans_le
            (le_mresExtId _ _ _ _ _ _)
        · exact mresExtId_lt_of_lex (by dsimp only [uLen]; omega)
            (by have := hqmNd.2.2.1; omega) (Or.inr (Or.inr ⟨rfl, rfl, hqmNd.2.2.1⟩))
    have hvarLtPrev : ∀ (m : ℕ) (hm : m < k),
        ∀ v ∈ formulaVars (itemLine items[m]).1, v < e := fun m hm v hv ↦ by
      have hem := hprevLt m hm; dsimp only [itemLine] at hv
      simp only [formulaVars_formulaIff, formulaVars_atom, List.mem_append,
        List.mem_singleton] at hv
      rcases hv with (rfl | hv) | (hv | rfl)
      · exact hem
      · exact (hθv _ (List.getElem_mem (hm.trans hkIt)) v hv).trans hem
      · exact (hθv _ (List.getElem_mem (hm.trans hkIt)) v hv).trans hem
      · exact hem
    have hextsPrev : ∀ p ∈ extVarsBefore (items.map itemLine) k, p.1 < e := fun p hp ↦ by
      obtain ⟨line, hline, θ', hst⟩ := mem_extVarsBefore_iff.1 hp
      rw [← List.map_take] at hline; obtain ⟨qm, hqm, rfl⟩ := List.mem_map.1 hline
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hqm
      have hmLt : m < k := by rw [List.length_take] at hm; omega
      simp only [List.getElem_take] at hst; dsimp only [itemLine] at hst
      obtain ⟨heq, _, _⟩ := QBFeFregeStep.ext.inj hst
      exact heq ▸ hprevLt m hmLt
    rw [checkQBFeFregeStepB_ext]; dsimp only [itemLine]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by simp⟩
    · intro hv; refine absurd (lt_mresExtBase hv) ?_
      have := le_mresExtId base uLen idStride q.1.1.1.1 q.1.1.1.2 q.1.1.2; omega
    · intro p hp heq; exact absurd (beq_iff_eq.1 heq ▸ hextsPrev p hp) (Nat.lt_irrefl _)
    · intro line hline hv
      rw [← List.map_take] at hline; obtain ⟨qm, hqm, rfl⟩ := List.mem_map.1 hline
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hqm
      have hmLt : m < k := by rw [List.length_take] at hm; omega
      simp only [List.getElem_take] at hv
      exact absurd (hvarLtPrev m hmLt e hv) (Nat.lt_irrefl _)
    · exact fun hv ↦ absurd (hθv q (List.getElem_mem hkIt) e hv) (Nat.lt_irrefl _)
    · intro v hv
      cases hq2 : q.2 with
      | const b => rw [hq2] at hv; simp [mergeNodeFormula_const] at hv
      | branch x a b =>
        rw [hq2] at hv hqNd
        simp only [mergeNodeFormula_branch, formulaVars_or, formulaVars_and, formulaVars_neg,
          formulaVars_atom, List.mem_append, List.mem_singleton] at hv
        have hexOrig : v ∈ Φ.existVars → Φ.Precedes v q.1.2 →
            varDefinedWithExtB Φ (extVarsBefore (items.map itemLine) k) v = true ∧
            varLevelWithExt Φ (extVarsBefore (items.map itemLine) k) v ≤
              pcnfVarLevel Φ q.1.2 - 1 := fun hvE hpr ↦ by
          have hvV : v ∈ Φ.vars := PCNF.mem_vars_of_mem_existVars hvE
          have hnotExt : ∀ p ∈ extVarsBefore (items.map itemLine) k, p.1 ≠ v := fun p hp heq ↦ by
            obtain ⟨ln, hln, _, hst⟩ := mem_extVarsBefore_iff.1 hp
            rw [← List.map_take] at hln; obtain ⟨qm, _, rfl⟩ := List.mem_map.1 hln
            obtain ⟨hp1, _, _⟩ := QBFeFregeStep.ext.inj hst
            have := le_mresExtId base uLen idStride qm.1.1.1.1 qm.1.1.1.2 qm.1.1.2
            have := lt_mresExtBase hvV; omega
          refine ⟨varDefinedWithExtB_eq_true_iff.2 (Or.inl hvV), ?_⟩
          rw [varLevelWithExt_eq_of_not_mem hnotExt]
          have := pcnfVarLevel_lt_of_precedes hwf hpr; omega
        have hexExt : ∀ c, c < q.1.1.2 →
            (∃ qc, ((((q.1.1.1.1, q.1.1.1.2), c), q.1.2), qc) ∈ items) →
            varDefinedWithExtB Φ (extVarsBefore (items.map itemLine) k)
              (mresExtId base uLen idStride q.1.1.1.1 q.1.1.1.2 c) = true ∧
            varLevelWithExt Φ (extVarsBefore (items.map itemLine) k)
              (mresExtId base uLen idStride q.1.1.1.1 q.1.1.1.2 c) ≤ pcnfVarLevel Φ q.1.2 - 1 :=
          fun c hc ⟨qc, hqc⟩ ↦ by
            set ec := mresExtId base uLen idStride q.1.1.1.1 q.1.1.1.2 c
            obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hqc
            have hmLt : m < k := by
              by_contra hge
              rcases Nat.lt_or_eq_of_le (not_lt.1 hge) with hlt | rfl
              · have h1 := (List.pairwise_iff_getElem.1 hpwLex) k m hkIt hm hlt
                have h2 : ec < e := mresExtId_lt_of_lex (by dsimp only [uLen]; omega) (by omega)
                  (Or.inr (Or.inr ⟨rfl, rfl, hc⟩))
                rw [hmeq] at h1; dsimp only at h1; change e < ec at h1; omega
              · have hq3 : q.1.1.2 = c := congrArg (fun z ↦ z.1.1.2) hmeq; omega
            have hmemE : (ec, pcnfVarLevel Φ q.1.2 - 1) ∈
                extVarsBefore (items.map itemLine) k :=
              mem_extVarsBefore_iff.2 ⟨itemLine items[m], by
                rw [← List.map_take]
                exact List.mem_map.2 ⟨items[m], by
                  simpa [List.getElem_take] using List.getElem_mem (show m < (items.take k).length
                    by rw [List.length_take_of_le (le_of_lt hkIt)]; exact hmLt), rfl⟩,
                _, by rw [hmeq]⟩
            have hfind : ∃ p, (extVarsBefore (items.map itemLine) k).find? (fun p ↦ p.1 == ec) =
                some p := by
              cases hf : (extVarsBefore (items.map itemLine) k).find? (fun p ↦ p.1 == ec) with
              | some p => exact ⟨p, rfl⟩
              | none => have := (List.find?_eq_none.1 hf) _ hmemE; simp at this
            obtain ⟨p, hfp⟩ := hfind
            have hpMem := List.mem_of_find?_eq_some hfp
            have hp1 : p.1 = ec := beq_iff_eq.1 (by simpa using List.find?_some hfp)
            have hp2 : p.2 = pcnfVarLevel Φ q.1.2 - 1 := by
              obtain ⟨ln, hln, _, hst⟩ := mem_extVarsBefore_iff.1 hpMem
              rw [← List.map_take] at hln; obtain ⟨qm, hqm, rfl⟩ := List.mem_map.1 hln
              obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hqm
              have hm'Lt : m' < items.length := by rw [List.length_take] at hm'; omega
              simp only [List.getElem_take] at hst
              obtain ⟨hp1', hp2', _⟩ := QBFeFregeStep.ext.inj hst
              have hmm' : m' = m := huniq hm'Lt hm (by rw [hp1', hp1, hmeq])
              subst hmm'; rw [← hp2', hmeq]
            exact ⟨varDefinedWithExtB_eq_true_iff.2 (Or.inr ⟨_, hmemE, rfl⟩),
              by rw [varLevelWithExt_eq_of_find?_eq_some hfp, hp2]⟩
        obtain ⟨q₁, q₂, hq₁, hq₂⟩ := hqNd.2.2.2.2
        rcases hv with (rfl | rfl) | (rfl | rfl)
        · exact hexOrig hqNd.1 hqNd.2.1
        · exact hexExt b hqNd.2.2.2.1 ⟨q₂, hq₂⟩
        · exact hexOrig hqNd.1 hqNd.2.1
        · exact hexExt a hqNd.2.2.1 ⟨q₁, hq₁⟩
  rw [hphaseEq]
  refine ⟨hderiv0, fun p hp ↦ ?_, fun i hi j hj r ns id nd hget hnd ↦ ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact ⟨_, _, _, rfl, le_mresExtId _ _ _ _ _ _⟩
  · have hitemMem : ((((i, j), id), Φ.univVars[j]), nd) ∈ items := by
      have hwfL := mresLineWfB_eq_true_iff.1 (hderiv.lineWfB hi)
      have hjM : j < (ls[i]).1.2.length := by
        have := congrArg List.length hwfL.2.2.1; simp at this; omega
      rw [List.getD_eq_getElem _ _ hjM] at hget
      refine List.mem_flatMap.2 ⟨(ls[i], i), by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi],
        List.mem_flatMap.2 ⟨((ls[i]).1.2[j], j), by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hjM], ?_⟩⟩
      rw [hget]; exact List.mem_map.2 ⟨(id, nd), hnd, rfl⟩
    obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hitemMem
    set e := mresExtId base uLen idStride i j id
    set θ := mergeNodeFormula base uLen idStride i j nd
    have hfindIdx : findExtLineIdx (items.map itemLine) e = m := by
      unfold findExtLineIdx
      let pPred : Formula ℕ × QBFeFregeStep → Bool := fun p ↦
        match p.2 with | .ext e' _ _ => e' == e | _ => false
      have hlt : (items.map itemLine).findIdx pPred < (items.map itemLine).length :=
        List.findIdx_lt_length_of_exists ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hm, rfl⟩,
          by rw [hmeq]; simp [pPred, itemLine, e]⟩
      have hsat := List.findIdx_getElem (xs := items.map itemLine) (p := pPred) (w := hlt)
      rw [List.getElem_map] at hsat
      have hkIt : (items.map itemLine).findIdx pPred < items.length := by
        rw [List.length_map] at hlt; exact hlt
      have hke : mresExtId base uLen idStride (items[(items.map itemLine).findIdx pPred]).1.1.1.1
          (items[(items.map itemLine).findIdx pPred]).1.1.1.2
          (items[(items.map itemLine).findIdx pPred]).1.1.2 = e := beq_iff_eq.1 hsat
      have hme :
          mresExtId base uLen idStride items[m].1.1.1.1 items[m].1.1.1.2 items[m].1.1.2 = e :=
        by rw [hmeq]
      exact huniq hkIt hm (hke.trans hme.symm)
    refine ⟨by simp [hfindIdx, hm], ?_, ?_⟩
    · rw [hfindIdx, List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map, hmeq]
    · cases hf : (extVarsBefore (items.map itemLine) (items.map itemLine).length).find?
          (fun p ↦ p.1 == e) with
      | none =>
        have hmemE : (e, pcnfVarLevel Φ (Φ.univVars[j]) - 1) ∈
            extVarsBefore (items.map itemLine) (items.map itemLine).length :=
          mem_extVarsBefore_iff.2 ⟨itemLine items[m], by
            rw [List.take_length]; exact List.mem_map.2 ⟨items[m], List.getElem_mem hm, rfl⟩,
            _, by rw [hmeq]⟩
        have := (List.find?_eq_none.1 hf) _ hmemE; simp at this
      | some p =>
        have hp1 : p.1 = e := beq_iff_eq.1 (by simpa using List.find?_some hf)
        obtain ⟨ln, hln, _, hst⟩ := mem_extVarsBefore_iff.1 (List.mem_of_find?_eq_some hf)
        rw [List.take_length] at hln; obtain ⟨qm, hqm, rfl⟩ := List.mem_map.1 hln
        obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hqm
        obtain ⟨hp1', hp2', _⟩ := QBFeFregeStep.ext.inj hst
        have hmm' : m' = m := huniq hm' hm (by rw [hp1', hp1, hmeq])
        subst hmm'; exact congrArg some (Prod.ext hp1 (by rw [← hp2', hmeq]))

/-! ### Strategy and clause antecedents, sorted isomorphism pairs, and DAG equivalence -/

/-- Ordered `(u, s)` pairs for non-trivial merge-maps in `maps` at line `i`. -/
@[expose] def stratAntPairs (base uLen idStride i : ℕ) (maps : List (ℕ × MergeMap)) :
    List (ℕ × ℕ) :=
  maps.zipIdx.flatMap fun p ↦
    match p.1.2 with
    | .trivial => []
    | .dag r _ => [(p.1.1, mresExtId base uLen idStride i p.2 r)]

/-- `stratAntPairs` on an empty map list. -/
@[simp] theorem stratAntPairs_nil (base uLen idStride i : ℕ) :
    stratAntPairs base uLen idStride i [] = [] := rfl

/-- `stratAntPairs` step equation on `maps.take (t + 1)`. -/
theorem stratAntPairs_take_succ (base uLen idStride iSrc : ℕ)
    (maps : List (ℕ × MergeMap)) {t : ℕ} (ht : t < maps.length) :
    stratAntPairs base uLen idStride iSrc (maps.take (t + 1)) =
      stratAntPairs base uLen idStride iSrc (maps.take t) ++
      match (maps[t]).2 with
      | .trivial => []
      | .dag r _ => [((maps[t]).1, mresExtId base uLen idStride iSrc t r)] := by
  unfold stratAntPairs
  rw [List.take_succ_eq_append_getElem ht, List.zipIdx_append, List.flatMap_append,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_take_of_le (le_of_lt ht)]
  cases (maps[t]).2 <;> simp

/-- `stratAntPairs` length is bounded by the number of maps. -/
theorem length_stratAntPairs_le (base uLen idStride i : ℕ) (maps : List (ℕ × MergeMap)) :
    (stratAntPairs base uLen idStride i maps).length ≤ maps.length := by
  induction hn : maps.length generalizing maps with
  | zero => simp [List.eq_nil_of_length_eq_zero hn]
  | succ n ih =>
    have hlt : n < maps.length := by omega
    have h1 := stratAntPairs_take_succ base uLen idStride i maps hlt
    rw [show n + 1 = maps.length from hn.symm, List.take_length] at h1
    rw [h1, List.length_append]
    have h2 := ih (maps.take n) (List.length_take_of_le (le_of_lt hlt))
    cases (maps[n]).2 <;> simp <;> omega

/-- Strategy antecedents `u ↔ s_{i, j, r}` for line `i`. -/
@[expose] def stratAnts (base uLen idStride i : ℕ) (maps : List (ℕ × MergeMap)) :
    List (Formula ℕ) :=
  (stratAntPairs base uLen idStride i maps).map fun p ↦ formulaIff (.atom p.1) (.atom p.2)

/-- Length of `stratAnts` equals length of `stratAntPairs`. -/
@[simp] theorem length_stratAnts (base uLen idStride i : ℕ) (maps : List (ℕ × MergeMap)) :
    (stratAnts base uLen idStride i maps).length =
      (stratAntPairs base uLen idStride i maps).length :=
  List.length_map _

/-- `stratAnts` on an empty map list. -/
@[simp] theorem stratAnts_nil (base uLen idStride i : ℕ) :
    stratAnts base uLen idStride i [] = [] := rfl

/-- Element access for `stratAnts`. -/
theorem stratAnts_getElem {base uLen idStride i : ℕ} {maps : List (ℕ × MergeMap)} {k : ℕ}
    (hk : k < (stratAntPairs base uLen idStride i maps).length) :
    (stratAnts base uLen idStride i maps)[k]'(by simp [hk]) =
      formulaIff (.atom (stratAntPairs base uLen idStride i maps)[k].1)
        (.atom (stratAntPairs base uLen idStride i maps)[k].2) :=
  List.getElem_map _

/-- Clause antecedents `l.negFormula` for deduplicated `C`. -/
@[expose] def clauseAnts (C : Clause ℕ) : List (Formula ℕ) :=
  (C.eraseDupsBy (· == ·)).map Literal.negFormula

/-- Length of `clauseAnts C`. -/
@[simp] theorem length_clauseAnts (C : Clause ℕ) :
    (clauseAnts C).length = (C.eraseDupsBy (· == ·)).length := List.length_map _

/-- Element access for `clauseAnts`. -/
theorem clauseAnts_getElem {C : Clause ℕ} {k : ℕ} (hk : k < (C.eraseDupsBy (· == ·)).length) :
    (clauseAnts C)[k]'(by simp [hk]) = (C.eraseDupsBy (· == ·))[k].negFormula :=
  List.getElem_map _

/-- Length of `clauseAnts C` is bounded by `C.length`. -/
theorem length_clauseAnts_le (C : Clause ℕ) : (clauseAnts C).length ≤ C.length := by
  rw [length_clauseAnts]
  induction hn : C.length using Nat.strongRecOn generalizing C with
  | ind n ih =>
    cases C with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn; subst hn
      rw [List.eraseDupsBy_cons, List.length_cons]
      have hfl : (t.filter fun b ↦ decide ((b == a) = false)).length ≤ t.length :=
        List.length_filter_le _ t
      exact Nat.succ_le_succ ((ih _ (hfl.trans_lt (by omega)) _ rfl).trans hfl)

/-- `clauseToFormula C` equals `imps (clauseAnts C) ⊥`. -/
theorem clauseToFormula_eq_imps_clauseAnts (C : Clause ℕ) :
    clauseToFormula C = imps (clauseAnts C) ⊥ := rfl

/-- Combined antecedents `stratAnts ++ clauseAnts` for line `i`. -/
@[expose] def lineAnts (base uLen idStride i : ℕ) (L : MResLine) : List (Formula ℕ) :=
  stratAnts base uLen idStride i L.2 ++ clauseAnts L.1

/-- Length of `lineAnts`. -/
@[simp] theorem length_lineAnts (base uLen idStride i : ℕ) (L : MResLine) :
    (lineAnts base uLen idStride i L).length =
      (stratAnts base uLen idStride i L.2).length + (clauseAnts L.1).length :=
  List.length_append

/-- Left element access in `lineAnts`. -/
theorem lineAnts_getElem_left {base uLen idStride i : ℕ} {L : MResLine} {k : ℕ}
    (hk : k < (stratAnts base uLen idStride i L.2).length) :
    (lineAnts base uLen idStride i L)[k]'(by simp at hk ⊢; omega) =
      (stratAnts base uLen idStride i L.2)[k] :=
  List.getElem_append_left hk

/-- Right element access in `lineAnts`. -/
theorem lineAnts_getElem_right {base uLen idStride i : ℕ} {L : MResLine} {k : ℕ}
    (hk : k < (clauseAnts L.1).length) :
    (lineAnts base uLen idStride i L)[(stratAnts base uLen idStride i L.2).length + k]'(by
      simp at hk ⊢; omega) = (clauseAnts L.1)[k] := by
  simp only [lineAnts, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Canonical `QBF-eFrege` formula `F_i = imps (lineAnts i L_i) ⊥` for line `i`. -/
@[expose] def lineFormula (base uLen idStride i : ℕ) (L : MResLine) : Formula ℕ :=
  imps (lineAnts base uLen idStride i L) ⊥

/-- `lineFormula` equals `imps (stratAnts ...) (clauseToFormula L.1)`. -/
theorem lineFormula_eq (base uLen idStride i : ℕ) (L : MResLine) :
    lineFormula base uLen idStride i L = imps (stratAnts base uLen idStride i L.2)
      (clauseToFormula L.1) := by
  unfold lineFormula lineAnts
  exact imps_append _ _ _

/-- `lineFormula` equals `imps (lineAnts ...) ⊥`. -/
theorem lineFormula_eq_imps (base uLen idStride i : ℕ) (L : MResLine) :
    lineFormula base uLen idStride i L = imps (lineAnts base uLen idStride i L) ⊥ := rfl

/-- Node pairs of `MergeMap.isoRel r₁ r₂ ns₁ ns₂` sorted ascending by first coordinate using `ns₁`.
-/
@[expose] def isoPairsSorted (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) : List (ℕ × ℕ) :=
  let R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
  ns₁.filterMap fun p ↦ R.find? fun q ↦ q.1 == p.1

/-- Length of `isoPairsSorted` is bounded by `ns₁.length`. -/
theorem length_isoPairsSorted_le (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) :
    (isoPairsSorted r₁ r₂ ns₁ ns₂).length ≤ ns₁.length :=
  List.length_filterMap_le _ _

/-- Swapped node pairs of `MergeMap.isoRel r₁ r₂ ns₁ ns₂` sorted ascending by `ns₂` node ID. -/
@[expose] def isoPairsSortedSwap (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) : List (ℕ × ℕ) :=
  let R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
  ns₂.filterMap fun p ↦ (R.find? fun q ↦ q.2 == p.1).map Prod.swap

/-- Length of `isoPairsSortedSwap` is bounded by `ns₂.length`. -/
theorem length_isoPairsSortedSwap_le (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) :
    (isoPairsSortedSwap r₁ r₂ ns₁ ns₂).length ≤ ns₂.length :=
  List.length_filterMap_le _ _

private theorem sublist_filterMap_isSome_sb {α : Type*} (l : List (ℕ × α)) (p : ℕ → Bool) :
    (l.filterMap fun x ↦ if p x.1 then some x.1 else none).Sublist (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases p a.1
    · simpa using ih.trans (List.sublist_cons_self _ _)
    · simpa using ih.cons_cons a.1

private theorem nodup_find?_unique {α β : Type*}
    {R : List α} {f : α → β} (hnd : (R.map f).Nodup) {r q : α} (hr : r ∈ R) (hq : q ∈ R)
    (heq : f r = f q) : r = q := by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hq
  have hab : a = b := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
    (a₁ := ⟨a, by simp [ha]⟩) (a₂ := ⟨b, by simp [hb]⟩) (by simp [heq]))
  subst hab; rfl

/-- Membership in `isoPairsSorted` equals membership in `MergeMap.isoRel`. -/
theorem mem_isoPairsSorted_iff {r₁ r₂ : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hs1 : MergeMap.idsSortedB ns₁ = true)
    (hRmatch : ∀ p ∈ MergeMap.isoRel r₁ r₂ ns₁ ns₂, MergeMap.nodeMatchB ns₁ ns₂ p.1 p.2 = true)
    (hRnd1 : ((MergeMap.isoRel r₁ r₂ ns₁ ns₂).map Prod.fst).Nodup) (q : ℕ × ℕ) :
    q ∈ isoPairsSorted r₁ r₂ ns₁ ns₂ ↔ q ∈ MergeMap.isoRel r₁ r₂ ns₁ ns₂ := by
  set R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
  unfold isoPairsSorted; rw [List.mem_filterMap]; constructor
  · rintro ⟨_, _, hf⟩; exact List.mem_of_find?_eq_some hf
  · intro hqR
    have hm := hRmatch q hqR; rw [MergeMap.nodeMatchB_eq] at hm
    cases hl1 : MergeMap.nodeLookup ns₁ q.1 with
    | none => simp [hl1] at hm
    | some nd₁ =>
      refine ⟨(q.1, nd₁), (MergeMap.nodeLookup_eq_some_iff_of_sorted hs1).1 hl1, ?_⟩
      cases hf : R.find? (fun r ↦ r.1 == q.1) with
      | none => have := (List.find?_eq_none.1 hf) q hqR; simp at this
      | some r =>
        exact congrArg some (nodup_find?_unique hRnd1 (List.mem_of_find?_eq_some hf) hqR
          (by simpa using List.find?_some hf))

/-- First coordinates of `isoPairsSorted` are strictly ascending when `ns₁` is sorted. -/
theorem pairwise_map_fst_isoPairsSorted {r₁ r₂ : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hs1 : MergeMap.idsSortedB ns₁ = true) :
    ((isoPairsSorted r₁ r₂ ns₁ ns₂).map Prod.fst).Pairwise (· < ·) := by
  set R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
  have h : (isoPairsSorted r₁ r₂ ns₁ ns₂).map Prod.fst =
      ns₁.filterMap fun p ↦ if (R.find? fun q ↦ q.1 == p.1).isSome then some p.1 else none := by
    unfold isoPairsSorted; rw [List.map_filterMap]
    refine List.filterMap_congr fun p _ ↦ ?_
    cases hf : R.find? fun q ↦ q.1 == p.1 with
    | none => rfl | some q => simp [show q.1 = p.1 by simpa using List.find?_some hf]
  rw [h]; exact (MergeMap.idsSortedB_eq_true_iff.1 hs1).sublist
    (sublist_filterMap_isSome_sb ns₁ fun k ↦ (R.find? fun q ↦ q.1 == k).isSome)

/-- Membership in `isoPairsSortedSwap` equals swapped membership in `MergeMap.isoRel`. -/
theorem mem_isoPairsSortedSwap_iff {r₁ r₂ : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hs2 : MergeMap.idsSortedB ns₂ = true)
    (hRmatch : ∀ p ∈ MergeMap.isoRel r₁ r₂ ns₁ ns₂, MergeMap.nodeMatchB ns₁ ns₂ p.1 p.2 = true)
    (hRnd2 : ((MergeMap.isoRel r₁ r₂ ns₁ ns₂).map Prod.snd).Nodup) (q : ℕ × ℕ) :
    q ∈ isoPairsSortedSwap r₁ r₂ ns₁ ns₂ ↔ q.swap ∈ MergeMap.isoRel r₁ r₂ ns₁ ns₂ := by
  set R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
  unfold isoPairsSortedSwap; rw [List.mem_filterMap]; constructor
  · rintro ⟨_, _, hf⟩
    cases hfi : R.find? (fun r ↦ r.2 == _) with
    | none => dsimp only [R] at hfi; rw [hfi] at hf; simp at hf
    | some r =>
      dsimp only [R] at hfi; rw [hfi] at hf; simp only [Option.map_some, Option.some.injEq] at hf
      subst hf; simpa [Prod.swap] using List.mem_of_find?_eq_some hfi
  · intro hqR
    have hm := hRmatch q.swap hqR; rw [MergeMap.nodeMatchB_eq] at hm
    cases hl2 : MergeMap.nodeLookup ns₂ q.1 with
    | none => simp [hl2] at hm
    | some nd₂ =>
      refine ⟨(q.1, nd₂), (MergeMap.nodeLookup_eq_some_iff_of_sorted hs2).1 hl2, ?_⟩
      cases hf : R.find? (fun r ↦ r.2 == q.1) with
      | none => have := (List.find?_eq_none.1 hf) q.swap hqR; simp at this
      | some r =>
        have hEq := nodup_find?_unique hRnd2 (List.mem_of_find?_eq_some hf) hqR
          (by simpa using List.find?_some hf)
        simp [hEq, Prod.swap]

/-- First coordinates of `isoPairsSortedSwap` are strictly ascending when `ns₂` is sorted. -/
theorem pairwise_map_fst_isoPairsSortedSwap {r₁ r₂ : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hs2 : MergeMap.idsSortedB ns₂ = true) :
    ((isoPairsSortedSwap r₁ r₂ ns₁ ns₂).map Prod.fst).Pairwise (· < ·) := by
  set R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
  have h : (isoPairsSortedSwap r₁ r₂ ns₁ ns₂).map Prod.fst =
      ns₂.filterMap fun p ↦ if (R.find? fun q ↦ q.2 == p.1).isSome then some p.1 else none := by
    unfold isoPairsSortedSwap; rw [List.map_filterMap]
    refine List.filterMap_congr fun p _ ↦ ?_
    cases hf : R.find? fun q ↦ q.2 == p.1 with
    | none => rfl | some q => simp [show q.2 = p.1 by simpa using List.find?_some hf]
  rw [h]; exact (MergeMap.idsSortedB_eq_true_iff.1 hs2).sublist
    (sublist_filterMap_isSome_sb ns₂ fun k ↦ (R.find? fun q ↦ q.2 == k).isSome)

/-- Look up the line index of a proved node-pair equivalence in `done`. -/
@[expose] def findPairIdx (done : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) : ℕ :=
  ((done.find? fun q ↦ q.1 == p).map Prod.snd).getD 0

/-- Single-pair step of `chunkDagEquiv`: prove `e₁ ↔ e₂` given Phase 0 definitions `k₁, k₂` and
previously derived children in `done`. -/
@[expose]
def chunkDagEquivStep (ls0 : List (Formula ℕ × QBFeFregeStep)) (base uLen idStride i₁ i₂ j : ℕ)
    (ns₁ ns₂ : List (ℕ × MergeNode)) (done : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) (off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let e₁ := mresExtId base uLen idStride i₁ j p.1
  let e₂ := mresExtId base uLen idStride i₂ j p.2
  let k₁ := findExtLineIdx ls0 e₁
  let k₂ := findExtLineIdx ls0 e₂
  match MergeMap.nodeLookup ns₁ p.1, MergeMap.nodeLookup ns₂ p.2 with
  | some (.const b), some (.const _) =>
    let fb := formulaBool b
    let c1 := instSchema schemaIffSymm ![.atom e₂, fb] off
    let j1 := off + c1.length - 1
    let j2 := j1 + 1
    let c2 := instSchema schemaIffTrans ![.atom e₁, fb, .atom e₂] (j2 + 1)
    let j3 := j2 + c2.length
    c1 ++ [(formulaIff fb (.atom e₂), .mp k₂ j1)] ++ c2 ++
      [(.imp (formulaIff fb (.atom e₂)) (formulaIff (.atom e₁) (.atom e₂)), .mp k₁ j3),
       (formulaIff (.atom e₁) (.atom e₂), .mp j2 (j3 + 1))]
  | some (.branch x a₁ b₁), some (.branch _ a₂ b₂) =>
    let sa₁ : Formula ℕ := .atom (mresExtId base uLen idStride i₁ j a₁)
    let sb₁ : Formula ℕ := .atom (mresExtId base uLen idStride i₁ j b₁)
    let sa₂ : Formula ℕ := .atom (mresExtId base uLen idStride i₂ j a₂)
    let sb₂ : Formula ℕ := .atom (mresExtId base uLen idStride i₂ j b₂)
    let br₁ := mergeNodeFormula base uLen idStride i₁ j (.branch x a₁ b₁)
    let br₂ := mergeNodeFormula base uLen idStride i₂ j (.branch x a₂ b₂)
    let iA := findPairIdx done (a₁, a₂); let iB := findPairIdx done (b₁, b₂)
    let c1 := instSchema schemaIffMpL ![sa₁, sa₂] off; let l1 := off + c1.length
    let c2 := instSchema schemaIffMpR ![sa₁, sa₂] (l1 + 1); let l2 := l1 + 1 + c2.length
    let c3 := instSchema schemaIffMpL ![sb₁, sb₂] (l2 + 1); let l3 := l2 + 1 + c3.length
    let c4 := instSchema schemaIffMpR ![sb₁, sb₂] (l3 + 1); let l4 := l3 + 1 + c4.length
    let c5 := instSchema schemaBranchImp ![.atom x, sa₁, sb₁, sa₂, sb₂] (l4 + 1)
    let l5 := l4 + 1 + c5.length
    let c6 := instSchema schemaBranchImp ![.atom x, sa₂, sb₂, sa₁, sb₁] (l5 + 2)
    let l6 := l5 + 2 + c6.length; let l7 := l6 + 2
    let c7 := instSchema schemaIffSymm ![.atom e₂, br₂] (l7 + 3); let l8 := l7 + 3 + c7.length
    let c8 := instSchema schemaIffTrans ![.atom e₁, br₁, br₂] (l8 + 1); let l9 := l8 + 1 + c8.length
    let c9 := instSchema schemaIffTrans ![.atom e₁, br₂, .atom e₂] (l9 + 2)
    let l10 := l9 + 2 + c9.length
    c1 ++ [(.imp sa₁ sa₂, .mp iA (l1 - 1))] ++ c2 ++ [(.imp sa₂ sa₁, .mp iA (l2 - 1))] ++
    c3 ++ [(.imp sb₁ sb₂, .mp iB (l3 - 1))] ++ c4 ++ [(.imp sb₂ sb₁, .mp iB (l4 - 1))] ++
    c5 ++ [(.imp (.imp sb₁ sb₂) (.imp br₁ br₂), .mp l1 (l5 - 1)), (.imp br₁ br₂, .mp l3 l5)] ++
    c6 ++ [(.imp (.imp sb₂ sb₁) (.imp br₂ br₁), .mp l2 (l6 - 1)), (.imp br₂ br₁, .mp l4 l6)] ++
    [(.imp (.imp br₁ br₂) (.imp (.imp br₂ br₁) (formulaIff br₁ br₂)),
        .ax (.andIntro (.imp br₁ br₂) (.imp br₂ br₁))),
     (.imp (.imp br₂ br₁) (formulaIff br₁ br₂), .mp (l5 + 1) l7),
     (formulaIff br₁ br₂, .mp (l6 + 1) (l7 + 1))] ++
    c7 ++ [(formulaIff br₂ (.atom e₂), .mp k₂ (l8 - 1))] ++
    c8 ++ [(.imp (formulaIff br₁ br₂) (formulaIff (.atom e₁) br₂), .mp k₁ (l9 - 1)),
           (formulaIff (.atom e₁) br₂, .mp (l7 + 2) l9)] ++
    c9 ++ [(.imp (formulaIff br₂ (.atom e₂)) (formulaIff (.atom e₁) (.atom e₂)),
              .mp (l9 + 1) (l10 - 1)), (formulaIff (.atom e₁) (.atom e₂), .mp l8 l10)]
  | _, _ => []

/-- Executable DAG-equivalence proof chunk deriving `s_{i₁, j, id₁} ↔ s_{i₂, j, id₂}` for every
pair `(id₁, id₂) ∈ pairs`. -/
@[expose]
def chunkDagEquiv (ls0 : List (Formula ℕ × QBFeFregeStep)) (base uLen idStride i₁ i₂ j : ℕ)
    (ns₁ ns₂ : List (ℕ × MergeNode)) (pairs : List (ℕ × ℕ)) (off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ) :=
  pairs.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) ↦
    let c := chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ st.2 p (off + st.1.length)
    (st.1 ++ c, st.2 ++ [(p, off + st.1.length + c.length - 1)])) ([], [])

private theorem append_schema_mp1 {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)}
    {target : SchemaFormula k} (hsc : checkSchemaB sc target = true)
    (env : Fin k → Formula ℕ) (φ ψ : Formula ℕ) (htgt : target.inst env = .imp φ ψ)
    {off i : ℕ} (hoff : ls.length = off) (hi : i < off)
    (hφ : (ls.getD i (.falsum, .hyp 0)).1 = φ) :
    let c := instSchema sc env off; let l := off + c.length
    IsQBFeFregeDeriv Φ (ls ++ (c ++ [(ψ, QBFeFregeStep.mp i (l - 1))])) ∧
      (ls ++ (c ++ [(ψ, QBFeFregeStep.mp i (l - 1))])).length = l + 1 ∧
      ((ls ++ (c ++ [(ψ, QBFeFregeStep.mp i (l - 1))])).getD l (.falsum, .hyp 0)).1 = ψ := by
  subst hoff; obtain ⟨hd1, h1⟩ := isQBFeFregeDeriv_append_instSchema hd hsc env
  set c := instSchema sc env ls.length
  have hcPos : 0 < c.length := length_pos_instSchema_of_checkSchemaB hsc _ _
  have hl1 : ls.length + c.length - 1 < (ls ++ c).length := by simp; omega
  have h1' : ((ls ++ c).getD (ls.length + c.length - 1) (.falsum, .hyp 0)).1 = .imp φ ψ := by
    rw [show ls.length + c.length - 1 = (ls ++ c).length - 1 by simp, h1, htgt]
  obtain ⟨hd2, h2⟩ := isQBFeFregeDeriv_append_mp hd1 (by simp; omega : i < (ls ++ c).length) hl1
    (by rw [getD_append_left hi, hφ]) h1'
  rw [List.append_assoc] at hd2 h2; rw [List.length_append] at h2; exact ⟨hd2, by simp; omega, h2⟩

private theorem append_schema_mp2 {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) {k : ℕ} {sc : List (SchemaFormula k × SchemaStep k)}
    {target : SchemaFormula k} (hsc : checkSchemaB sc target = true)
    (env : Fin k → Formula ℕ) (φ₁ φ₂ ψ : Formula ℕ) (htgt : target.inst env = .imp φ₁ (.imp φ₂ ψ))
    {off i₁ i₂ : ℕ} (hoff : ls.length = off) (hi₁ : i₁ < off) (hi₂ : i₂ < off)
    (hφ₁ : (ls.getD i₁ (.falsum, .hyp 0)).1 = φ₁) (hφ₂ : (ls.getD i₂ (.falsum, .hyp 0)).1 = φ₂) :
    let c := instSchema sc env off; let l := off + c.length
    let ext : List (Formula ℕ × QBFeFregeStep) :=
      c ++ [(.imp φ₂ ψ, QBFeFregeStep.mp i₁ (l - 1)), (ψ, QBFeFregeStep.mp i₂ l)]
    IsQBFeFregeDeriv Φ (ls ++ ext) ∧ (ls ++ ext).length = l + 2 ∧
      ((ls ++ ext).getD (l + 1) (.falsum, .hyp 0)).1 = ψ := by
  subst hoff
  obtain ⟨hd1, hlen1, h1⟩ := append_schema_mp1 hd hsc env φ₁ (.imp φ₂ ψ) htgt rfl hi₁ hφ₁
  set c := instSchema sc env ls.length; set l := ls.length + c.length
  have hcPos := length_pos_instSchema_of_checkSchemaB hsc env ls.length
  obtain ⟨hd2, h2⟩ := isQBFeFregeDeriv_append_mp hd1 (by omega : i₂ < _) (by omega : l < _)
    (by rw [← List.append_assoc, getD_append_left (by simp; omega), getD_append_left hi₂, hφ₂]) h1
  have hEq : (ls ++ (c ++ [(Formula.imp φ₂ ψ, QBFeFregeStep.mp i₁ (l - 1))])) ++
      [(ψ, QBFeFregeStep.mp i₂ l)] =
      ls ++ (c ++ [(.imp φ₂ ψ, .mp i₁ (l - 1)), (ψ, .mp i₂ l)]) := by simp [List.append_assoc]
  rw [hlen1] at h2; rw [hEq] at hd2 h2; exact ⟨hd2, by simp; omega, h2⟩

private theorem append_andIntro_mp2 {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) (a b : Formula ℕ) {off i₁ i₂ : ℕ} (hoff : ls.length = off)
    (hi₁ : i₁ < off) (hi₂ : i₂ < off)
    (ha : (ls.getD i₁ (.falsum, .hyp 0)).1 = a) (hb : (ls.getD i₂ (.falsum, .hyp 0)).1 = b) :
    let ext : List (Formula ℕ × QBFeFregeStep) :=
      [(.imp a (.imp b (.and a b)), QBFeFregeStep.ax (.andIntro a b)),
       (.imp b (.and a b), QBFeFregeStep.mp i₁ off), (.and a b, QBFeFregeStep.mp i₂ (off + 1))]
    IsQBFeFregeDeriv Φ (ls ++ ext) ∧ (ls ++ ext).length = off + 3 ∧
      ((ls ++ ext).getD (off + 2) (.falsum, .hyp 0)).1 = .and a b := by
  subst hoff; obtain ⟨hd0, h0⟩ := isQBFeFregeDeriv_append_ax hd (.andIntro a b)
  rw [FregeAxiomTag.formula_andIntro] at hd0 h0
  obtain ⟨hd1, h1⟩ := isQBFeFregeDeriv_append_mp hd0 (by simp; omega : i₁ < _) (by simp)
    (by rw [getD_append_left hi₁, ha]) h0
  obtain ⟨hd2, h2⟩ := isQBFeFregeDeriv_append_mp hd1 (by simp; omega : i₂ < _) (by simp)
    (by rw [getD_append_left (by simp; omega), getD_append_left hi₂, hb]) h1
  set s0 : List (Formula ℕ × QBFeFregeStep) := [(.imp a (.imp b (.and a b)), .ax (.andIntro a b))]
  have hlen1 : (ls ++ s0).length = ls.length + 1 := by simp [s0]
  have hlen2 : ((ls ++ s0) ++ [(Formula.imp b (.and a b), QBFeFregeStep.mp i₁ ls.length)]).length =
      ls.length + 2 := by simp [s0]
  have hEq : ((ls ++ s0) ++ [(.imp b (.and a b), .mp i₁ ls.length)]) ++
      [(.and a b, .mp i₂ (ls.length + 1))] = ls ++ (s0 ++
        [(.imp b (.and a b), .mp i₁ ls.length), (.and a b, .mp i₂ (ls.length + 1))]) := by
    simp [List.append_assoc]
  rw [hlen1] at hd2 h2; rw [hlen2] at h2; rw [hEq] at hd2 h2; exact ⟨hd2, by simp, h2⟩

private theorem append_branch_part1 {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) {sa₁ sa₂ sb₁ sb₂ : Formula ℕ} {off iA iB : ℕ}
    (hoff : ls.length = off) (hiA : iA < off) (hiB : iB < off)
    (hiAeq : (ls.getD iA (.falsum, .hyp 0)).1 = formulaIff sa₁ sa₂)
    (hiBeq : (ls.getD iB (.falsum, .hyp 0)).1 = formulaIff sb₁ sb₂) :
    let c1 := instSchema schemaIffMpL ![sa₁, sa₂] off; let l1 := off + c1.length
    let c2 := instSchema schemaIffMpR ![sa₁, sa₂] (l1 + 1); let l2 := l1 + 1 + c2.length
    let c3 := instSchema schemaIffMpL ![sb₁, sb₂] (l2 + 1); let l3 := l2 + 1 + c3.length
    let c4 := instSchema schemaIffMpR ![sb₁, sb₂] (l3 + 1); let l4 := l3 + 1 + c4.length
    let ext : List (Formula ℕ × QBFeFregeStep) :=
      c1 ++ [(.imp sa₁ sa₂, .mp iA (l1 - 1))] ++ c2 ++ [(.imp sa₂ sa₁, .mp iA (l2 - 1))] ++
      c3 ++ [(.imp sb₁ sb₂, .mp iB (l3 - 1))] ++ c4 ++ [(.imp sb₂ sb₁, .mp iB (l4 - 1))]
    IsQBFeFregeDeriv Φ (ls ++ ext) ∧ (ls ++ ext).length = l4 + 1 ∧
      ((ls ++ ext).getD l1 (.falsum, .hyp 0)).1 = .imp sa₁ sa₂ ∧
      ((ls ++ ext).getD l2 (.falsum, .hyp 0)).1 = .imp sa₂ sa₁ ∧
      ((ls ++ ext).getD l3 (.falsum, .hyp 0)).1 = .imp sb₁ sb₂ ∧
      ((ls ++ ext).getD l4 (.falsum, .hyp 0)).1 = .imp sb₂ sb₁ := by
  intro c1 l1 c2 l2 c3 l3 c4 l4 ext
  have hl1e : l1 = off + c1.length := rfl; have hl2e : l2 = l1 + 1 + c2.length := rfl
  have hl3e : l3 = l2 + 1 + c3.length := rfl; have hl4e : l4 = l3 + 1 + c4.length := rfl
  let s1 : List (Formula ℕ × QBFeFregeStep) := c1 ++ [(.imp sa₁ sa₂, .mp iA (l1 - 1))]
  let s2 : List (Formula ℕ × QBFeFregeStep) := c2 ++ [(.imp sa₂ sa₁, .mp iA (l2 - 1))]
  let s3 : List (Formula ℕ × QBFeFregeStep) := c3 ++ [(.imp sb₁ sb₂, .mp iB (l3 - 1))]
  let s4 : List (Formula ℕ × QBFeFregeStep) := c4 ++ [(.imp sb₂ sb₁, .mp iB (l4 - 1))]
  obtain ⟨d1, hl1, g1⟩ := append_schema_mp1 hd checkSchemaB_schemaIffMpL
    ![sa₁, sa₂] (formulaIff sa₁ sa₂) (.imp sa₁ sa₂) rfl hoff hiA hiAeq
  have hs1 : (ls ++ s1).length = l1 + 1 := hl1; have h1 : ((ls ++ s1).getD l1 _).1 = _ := g1
  obtain ⟨d2, hl2, g2⟩ := append_schema_mp1 d1 checkSchemaB_schemaIffMpR
    ![sa₁, sa₂] (formulaIff sa₁ sa₂) (.imp sa₂ sa₁) rfl hs1 (i := iA)
    (by omega) (by rw [getD_append_left (by omega), hiAeq])
  have hs2 : ((ls ++ s1) ++ s2).length = l2 + 1 := hl2
  have h2 : (((ls ++ s1) ++ s2).getD l2 _).1 = _ := g2
  obtain ⟨d3, hl3, g3⟩ := append_schema_mp1 d2 checkSchemaB_schemaIffMpL
    ![sb₁, sb₂] (formulaIff sb₁ sb₂) (.imp sb₁ sb₂) rfl hs2 (i := iB) (by omega)
    (by rw [getD_append_left (by omega), getD_append_left (by omega), hiBeq])
  have hs3 : (((ls ++ s1) ++ s2) ++ s3).length = l3 + 1 := hl3
  have h3 : ((((ls ++ s1) ++ s2) ++ s3).getD l3 _).1 = _ := g3
  obtain ⟨d4, hl4, g4⟩ := append_schema_mp1 d3 checkSchemaB_schemaIffMpR
    ![sb₁, sb₂] (formulaIff sb₁ sb₂) (.imp sb₂ sb₁) rfl hs3 (i := iB) (by omega)
    (by rw [getD_append_left (by omega), getD_append_left (by omega),
      getD_append_left (by omega), hiBeq])
  refine ⟨by simpa only [s1, s2, s3, s4, ext, List.append_assoc] using d4,
    by simpa only [s1, s2, s3, s4, ext, List.append_assoc] using hl4, ?_, ?_, ?_,
    by simpa only [s1, s2, s3, s4, ext, List.append_assoc] using g4⟩
  · suffices (((((ls ++ s1) ++ s2) ++ s3) ++ s4).getD l1 (.falsum, .hyp 0)).1 = .imp sa₁ sa₂ by
      simpa only [s1, s2, s3, s4, ext, List.append_assoc] using this
    rw [getD_append_left (by omega), getD_append_left (by omega), getD_append_left (by omega)]
    exact h1
  · suffices (((((ls ++ s1) ++ s2) ++ s3) ++ s4).getD l2 (.falsum, .hyp 0)).1 = .imp sa₂ sa₁ by
      simpa only [s1, s2, s3, s4, ext, List.append_assoc] using this
    rw [getD_append_left (by omega), getD_append_left (by omega)]; exact h2
  · suffices (((((ls ++ s1) ++ s2) ++ s3) ++ s4).getD l3 (.falsum, .hyp 0)).1 = .imp sb₁ sb₂ by
      simpa only [s1, s2, s3, s4, ext, List.append_assoc] using this
    rw [getD_append_left (by omega)]; exact h3

private theorem append_branch_part2 {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) {x : ℕ} {sa₁ sa₂ sb₁ sb₂ br₁ br₂ : Formula ℕ}
    (hbr₁ : br₁ = .or (.and (.atom x) sb₁) (.and (Proposition.neg (.atom x)) sa₁))
    (hbr₂ : br₂ = .or (.and (.atom x) sb₂) (.and (Proposition.neg (.atom x)) sa₂))
    {off l1 l2 l3 l4 : ℕ} (hoff : ls.length = off)
    (hl1 : l1 < off) (hl2 : l2 < off) (hl3 : l3 < off) (hl4 : l4 < off)
    (g1 : (ls.getD l1 (.falsum, .hyp 0)).1 = .imp sa₁ sa₂)
    (g2 : (ls.getD l2 (.falsum, .hyp 0)).1 = .imp sa₂ sa₁)
    (g3 : (ls.getD l3 (.falsum, .hyp 0)).1 = .imp sb₁ sb₂)
    (g4 : (ls.getD l4 (.falsum, .hyp 0)).1 = .imp sb₂ sb₁) :
    let c5 := instSchema schemaBranchImp ![.atom x, sa₁, sb₁, sa₂, sb₂] off
    let l5 := off + c5.length
    let c6 := instSchema schemaBranchImp ![.atom x, sa₂, sb₂, sa₁, sb₁] (l5 + 2)
    let l6 := l5 + 2 + c6.length; let l7 := l6 + 2
    let ext : List (Formula ℕ × QBFeFregeStep) :=
      c5 ++ [(.imp (.imp sb₁ sb₂) (.imp br₁ br₂), .mp l1 (l5 - 1)), (.imp br₁ br₂, .mp l3 l5)] ++
      c6 ++ [(.imp (.imp sb₂ sb₁) (.imp br₂ br₁), .mp l2 (l6 - 1)), (.imp br₂ br₁, .mp l4 l6)] ++
      [(.imp (.imp br₁ br₂) (.imp (.imp br₂ br₁) (formulaIff br₁ br₂)),
          .ax (.andIntro (.imp br₁ br₂) (.imp br₂ br₁))),
       (.imp (.imp br₂ br₁) (formulaIff br₁ br₂), .mp (l5 + 1) l7),
       (formulaIff br₁ br₂, .mp (l6 + 1) (l7 + 1))]
    IsQBFeFregeDeriv Φ (ls ++ ext) ∧ (ls ++ ext).length = l7 + 3 ∧
      ((ls ++ ext).getD (l7 + 2) (.falsum, .hyp 0)).1 = formulaIff br₁ br₂ := by
  subst hbr₁; subst hbr₂
  set b₁ : Formula ℕ := .or (.and (.atom x) sb₁) (.and (Proposition.neg (.atom x)) sa₁)
  set b₂ : Formula ℕ := .or (.and (.atom x) sb₂) (.and (Proposition.neg (.atom x)) sa₂)
  intro c5 l5 c6 l6 l7 ext
  have hl5e : l5 = off + c5.length := rfl; have hl6e : l6 = l5 + 2 + c6.length := rfl
  have hl7e : l7 = l6 + 2 := rfl
  let s5 : List (Formula ℕ × QBFeFregeStep) :=
    c5 ++ [(.imp (.imp sb₁ sb₂) (.imp b₁ b₂), .mp l1 (l5 - 1)), (.imp b₁ b₂, .mp l3 l5)]
  let s6 : List (Formula ℕ × QBFeFregeStep) :=
    c6 ++ [(.imp (.imp sb₂ sb₁) (.imp b₂ b₁), .mp l2 (l6 - 1)), (.imp b₂ b₁, .mp l4 l6)]
  obtain ⟨d5, hl5, g5⟩ := append_schema_mp2 hd checkSchemaB_schemaBranchImp
    ![.atom x, sa₁, sb₁, sa₂, sb₂] (.imp sa₁ sa₂) (.imp sb₁ sb₂) (.imp b₁ b₂) rfl hoff hl1 hl3 g1 g3
  change IsQBFeFregeDeriv Φ (ls ++ s5) at d5
  have hs5 : (ls ++ s5).length = l5 + 2 := hl5; have hg5 : ((ls ++ s5).getD (l5 + 1) _).1 = _ := g5
  obtain ⟨d6, hl6, g6⟩ := append_schema_mp2 d5 checkSchemaB_schemaBranchImp
    ![.atom x, sa₂, sb₂, sa₁, sb₁] (.imp sa₂ sa₁) (.imp sb₂ sb₁) (.imp b₂ b₁) rfl hs5
    (i₁ := l2) (i₂ := l4) (by omega) (by omega)
    (by rw [getD_append_left (by omega), g2]) (by rw [getD_append_left (by omega), g4])
  change IsQBFeFregeDeriv Φ ((ls ++ s5) ++ s6) at d6
  have hs6 : ((ls ++ s5) ++ s6).length = l7 := hl6
  have hg6 : (((ls ++ s5) ++ s6).getD _ _).1 = _ := g6
  let s7 : List (Formula ℕ × QBFeFregeStep) :=
    [(.imp (.imp b₁ b₂) (.imp (.imp b₂ b₁) (formulaIff b₁ b₂)),
        .ax (.andIntro (.imp b₁ b₂) (.imp b₂ b₁))),
     (.imp (.imp b₂ b₁) (formulaIff b₁ b₂), .mp (l5 + 1) l7),
     (formulaIff b₁ b₂, .mp (l6 + 1) (l7 + 1))]
  obtain ⟨d7, hl7, g7⟩ := append_andIntro_mp2 d6 (.imp b₁ b₂) (.imp b₂ b₁) hs6
    (i₁ := l5 + 1) (i₂ := l6 + 1) (by omega) (by omega)
    (by rw [getD_append_left (by omega)]; exact hg5) hg6
  change IsQBFeFregeDeriv Φ (((ls ++ s5) ++ s6) ++ s7) at d7
  change (((ls ++ s5) ++ s6) ++ s7).length = l7 + 3 at hl7
  change ((((ls ++ s5) ++ s6) ++ s7).getD (l7 + 2) _).1 = formulaIff b₁ b₂ at g7
  exact ⟨by simpa only [b₁, b₂, s5, s6, s7, ext, List.append_assoc] using d7,
    by simpa only [b₁, b₂, s5, s6, s7, ext, List.append_assoc] using hl7,
    by simpa only [b₁, b₂, s5, s6, s7, ext, List.append_assoc] using g7⟩

private theorem append_branch_part3 {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (hd : IsQBFeFregeDeriv Φ ls) {e₁ e₂ : ℕ} {br₁ br₂ : Formula ℕ}
    {off k₁ k₂ jBr : ℕ} (hoff : ls.length = off)
    (hk1eq : (ls.getD k₁ (.falsum, .hyp 0)).1 = formulaIff (.atom e₁) br₁)
    (hk2eq : (ls.getD k₂ (.falsum, .hyp 0)).1 = formulaIff (.atom e₂) br₂)
    (hbrEq : (ls.getD jBr (.falsum, .hyp 0)).1 = formulaIff br₁ br₂)
    (hk1 : k₁ < off) (hk2 : k₂ < off) (hjBr : jBr < off) :
    let c7 := instSchema schemaIffSymm ![.atom e₂, br₂] off; let l8 := off + c7.length
    let c8 := instSchema schemaIffTrans ![.atom e₁, br₁, br₂] (l8 + 1); let l9 := l8 + 1 + c8.length
    let c9 := instSchema schemaIffTrans ![.atom e₁, br₂, .atom e₂] (l9 + 2)
    let l10 := l9 + 2 + c9.length
    let ext : List (Formula ℕ × QBFeFregeStep) :=
      c7 ++ [(formulaIff br₂ (.atom e₂), .mp k₂ (l8 - 1))] ++
      c8 ++ [(.imp (formulaIff br₁ br₂) (formulaIff (.atom e₁) br₂), .mp k₁ (l9 - 1)),
             (formulaIff (.atom e₁) br₂, .mp jBr l9)] ++
      c9 ++ [(.imp (formulaIff br₂ (.atom e₂)) (formulaIff (.atom e₁) (.atom e₂)),
                .mp (l9 + 1) (l10 - 1)), (formulaIff (.atom e₁) (.atom e₂), .mp l8 l10)]
    IsQBFeFregeDeriv Φ (ls ++ ext) ∧ (ls ++ ext).length = l10 + 2 ∧
      ((ls ++ ext).getD (l10 + 1) (.falsum, .hyp 0)).1 = formulaIff (.atom e₁) (.atom e₂) := by
  subst hoff; intro c7 l8 c8 l9 c9 l10 ext
  have hl8e : l8 = ls.length + c7.length := rfl; have hl9e : l9 = l8 + 1 + c8.length := rfl
  let s7 : List (Formula ℕ × QBFeFregeStep) := c7 ++ [(formulaIff br₂ (.atom e₂), .mp k₂ (l8 - 1))]
  let s8 : List (Formula ℕ × QBFeFregeStep) :=
    c8 ++ [(.imp (formulaIff br₁ br₂) (formulaIff (.atom e₁) br₂), .mp k₁ (l9 - 1)),
           (formulaIff (.atom e₁) br₂, .mp jBr l9)]
  obtain ⟨d8, hl8, g8⟩ := append_schema_mp1 hd checkSchemaB_schemaIffSymm
    ![.atom e₂, br₂] (formulaIff (.atom e₂) br₂) (formulaIff br₂ (.atom e₂)) rfl rfl hk2 hk2eq
  change IsQBFeFregeDeriv Φ (ls ++ s7) at d8
  have hs7 : (ls ++ s7).length = l8 + 1 := hl8; have hg8 : ((ls ++ s7).getD l8 _).1 = _ := g8
  obtain ⟨d9, hl9, g9⟩ := append_schema_mp2 d8 checkSchemaB_schemaIffTrans
    ![.atom e₁, br₁, br₂] (formulaIff (.atom e₁) br₁) (formulaIff br₁ br₂)
    (formulaIff (.atom e₁) br₂) rfl hs7 (i₁ := k₁) (i₂ := jBr) (by omega) (by omega)
    (by rw [getD_append_left hk1, hk1eq]) (by rw [getD_append_left hjBr, hbrEq])
  change IsQBFeFregeDeriv Φ ((ls ++ s7) ++ s8) at d9
  have hs8 : ((ls ++ s7) ++ s8).length = l9 + 2 := hl9
  have hg9 : (((ls ++ s7) ++ s8).getD _ _).1 = _ := g9
  obtain ⟨d10, hl10, g10⟩ := append_schema_mp2 d9 checkSchemaB_schemaIffTrans
    ![.atom e₁, br₂, .atom e₂] (formulaIff (.atom e₁) br₂) (formulaIff br₂ (.atom e₂))
    (formulaIff (.atom e₁) (.atom e₂)) rfl hs8 (i₁ := l9 + 1) (i₂ := l8)
    (by omega) (by omega) hg9 (by rw [getD_append_left (by omega)]; exact hg8)
  exact ⟨by simpa only [s7, s8, ext, List.append_assoc] using d10,
    by simpa only [s7, s8, ext, List.append_assoc] using hl10,
    by simpa only [s7, s8, ext, List.append_assoc] using g10⟩

/-- Soundness of `chunkDagEquivStep` on a matched node pair whose branch children are in `done`. -/
theorem isQBFeFregeDeriv_append_chunkDagEquivStep {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    {base uLen idStride i₁ i₂ j : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    {done : List ((ℕ × ℕ) × ℕ)} {p : ℕ × ℕ}
    (hmatch : MergeMap.nodeMatchB ns₁ ns₂ p.1 p.2 = true)
    (hExt1 : ∀ nd, MergeMap.nodeLookup ns₁ p.1 = some nd →
      let e := mresExtId base uLen idStride i₁ j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₁ j nd))
    (hExt2 : ∀ nd, MergeMap.nodeLookup ns₂ p.2 = some nd →
      let e := mresExtId base uLen idStride i₂ j p.2
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₂ j nd))
    (hDone : ∀ q ∈ done, q.2 < ls.length ∧
      (ls.getD q.2 (.falsum, .hyp 0)).1 =
        formulaIff (.atom (mresExtId base uLen idStride i₁ j q.1.1))
          (.atom (mresExtId base uLen idStride i₂ j q.1.2)))
    (hChild : ∀ x a₁ b₁ a₂ b₂,
      MergeMap.nodeLookup ns₁ p.1 = some (.branch x a₁ b₁) →
      MergeMap.nodeLookup ns₂ p.2 = some (.branch x a₂ b₂) →
      (∃ idx, ((a₁, a₂), idx) ∈ done) ∧ (∃ idx, ((b₁, b₂), idx) ∈ done)) :
    let c := chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ done p ls.length
    IsQBFeFregeDeriv Φ (ls ++ c) ∧ 0 < c.length ∧
      ((ls ++ c).getD ((ls ++ c).length - 1) (.falsum, .hyp 0)).1 =
        formulaIff (.atom (mresExtId base uLen idStride i₁ j p.1))
          (.atom (mresExtId base uLen idStride i₂ j p.2)) := by
  set e₁ := mresExtId base uLen idStride i₁ j p.1
  set e₂ := mresExtId base uLen idStride i₂ j p.2
  set k₁ := findExtLineIdx ls0 e₁
  set k₂ := findExtLineIdx ls0 e₂
  rw [MergeMap.nodeMatchB_eq] at hmatch
  cases hl1 : MergeMap.nodeLookup ns₁ p.1 with
  | none => simp [hl1] at hmatch
  | some nd₁ =>
    cases hl2 : MergeMap.nodeLookup ns₂ p.2 with
    | none => simp [hl1, hl2] at hmatch
    | some nd₂ =>
      rw [hl1, hl2] at hmatch
      obtain ⟨hk1Lt, hk1Eq⟩ := hExt1 nd₁ hl1
      obtain ⟨hk2Lt, hk2Eq⟩ := hExt2 nd₂ hl2
      change k₁ < ls.length at hk1Lt; change k₂ < ls.length at hk2Lt
      change (ls.getD k₁ (.falsum, .hyp 0)).1 = _ at hk1Eq
      change (ls.getD k₂ (.falsum, .hyp 0)).1 = _ at hk2Eq
      cases nd₁ with
      | const b₁ =>
        cases nd₂ with
        | branch _ _ _ => simp at hmatch
        | const b₂ =>
          have hb : b₁ = b₂ := beq_iff_eq.1 hmatch; subst hb
          dsimp only [chunkDagEquivStep]; rw [hl1, hl2]; set fb := formulaBool b₁
          obtain ⟨hd1, hlen1, h1⟩ := append_schema_mp1 hderiv checkSchemaB_schemaIffSymm
            ![.atom e₂, fb] (formulaIff (.atom e₂) fb) (formulaIff fb (.atom e₂)) rfl rfl hk2Lt
            hk2Eq
          set c1 := instSchema schemaIffSymm ![.atom e₂, fb] ls.length
          set j1 := ls.length + c1.length - 1; set j2 := j1 + 1
          have hc1Pos := length_pos_instSchema_of_checkSchemaB checkSchemaB_schemaIffSymm
            ![.atom e₂, fb] ls.length
          have hj2Eq : j2 = ls.length + c1.length := by simp [j2, j1]; omega
          have hlen1' : (ls ++ (c1 ++ [(formulaIff fb (.atom e₂), QBFeFregeStep.mp k₂
              (ls.length + c1.length - 1))])).length = j2 + 1 := by rw [hlen1, hj2Eq]
          obtain ⟨hd2, hlen2, h2⟩ := append_schema_mp2 hd1 checkSchemaB_schemaIffTrans
            ![.atom e₁, fb, .atom e₂] (formulaIff (.atom e₁) fb) (formulaIff fb (.atom e₂))
            (formulaIff (.atom e₁) (.atom e₂)) rfl hlen1' (i₁ := k₁) (i₂ := j2)
            (by omega) (by omega)
            (by rw [← List.append_assoc, getD_append_left (by simp; omega),
              getD_append_left hk1Lt, hk1Eq]; rfl) (by rw [hj2Eq]; exact h1)
          rw [List.append_assoc] at hd2 hlen2 h2
          set c2 := instSchema schemaIffTrans ![.atom e₁, fb, .atom e₂] (j2 + 1)
          have hPos2 := length_pos_instSchema_of_checkSchemaB checkSchemaB_schemaIffTrans
            ![.atom e₁, fb, .atom e₂] (j2 + 1)
          have hEq : (ls ++ (c1 ++ [(formulaIff fb (.atom e₂), QBFeFregeStep.mp k₂ j1)] ++ (c2 ++
              [(.imp (formulaIff fb (.atom e₂)) (formulaIff (.atom e₁) (.atom e₂)),
                QBFeFregeStep.mp k₁ (j2 + 1 + c2.length - 1)),
               (formulaIff (.atom e₁) (.atom e₂), QBFeFregeStep.mp j2 (j2 + 1 + c2.length))]))) =
              ls ++ (c1 ++ [(formulaIff fb (.atom e₂), QBFeFregeStep.mp k₂ j1)] ++ c2 ++
              [(.imp (formulaIff fb (.atom e₂)) (formulaIff (.atom e₁) (.atom e₂)),
                QBFeFregeStep.mp k₁ (j2 + c2.length)),
               (formulaIff (.atom e₁) (.atom e₂), QBFeFregeStep.mp j2 (j2 + c2.length + 1))]) := by
            rw [show j2 + 1 + c2.length - 1 = j2 + c2.length by omega,
              show j2 + 1 + c2.length = j2 + c2.length + 1 by omega]; simp [List.append_assoc]
          rw [hEq] at hd2; refine ⟨hd2, by simp, ?_⟩; rw [← hEq, hlen2]; exact h2
      | branch x₁ a₁ b₁ =>
        cases nd₂ with
        | const _ => simp at hmatch
        | branch x₂ a₂ b₂ =>
          have hx : x₁ = x₂ := beq_iff_eq.1 hmatch; subst hx
          obtain ⟨⟨idxA, hidxA⟩, ⟨idxB, hidxB⟩⟩ := hChild x₁ a₁ b₁ a₂ b₂ hl1 hl2
          have hFind : ∀ (q : ℕ × ℕ) (idx : ℕ), (q, idx) ∈ done →
              findPairIdx done q < ls.length ∧
              (ls.getD (findPairIdx done q) (.falsum, .hyp 0)).1 =
                formulaIff (.atom (mresExtId base uLen idStride i₁ j q.1))
                  (.atom (mresExtId base uLen idStride i₂ j q.2)) := fun q idx hq ↦ by
            unfold findPairIdx
            cases hf : done.find? (fun r ↦ r.1 == q) with
            | none => have := (List.find?_eq_none.1 hf) _ hq; simp at this
            | some r =>
              have hr1 : r.1 = q := beq_iff_eq.1 (by simpa using List.find?_some hf)
              simpa [hr1] using hDone r (List.mem_of_find?_eq_some hf)
          obtain ⟨hiA, hiAeq⟩ := hFind (a₁, a₂) idxA hidxA
          obtain ⟨hiB, hiBeq⟩ := hFind (b₁, b₂) idxB hidxB
          dsimp only at hiAeq hiBeq
          set br₁ := mergeNodeFormula base uLen idStride i₁ j (.branch x₁ a₁ b₁)
          set br₂ := mergeNodeFormula base uLen idStride i₂ j (.branch x₁ a₂ b₂)
          change (ls.getD k₁ (.falsum, .hyp 0)).1 = formulaIff (.atom e₁) br₁ at hk1Eq
          change (ls.getD k₂ (.falsum, .hyp 0)).1 = formulaIff (.atom e₂) br₂ at hk2Eq
          obtain ⟨dA, hlenA, g1, g2, g3, g4⟩ := append_branch_part1 hderiv rfl hiA hiB hiAeq hiBeq
          obtain ⟨dB, hlenB, gBr⟩ := append_branch_part2 dA (x := x₁) (br₁ := br₁) (br₂ := br₂)
            rfl rfl hlenA (by omega) (by omega) (by omega) (by omega) g1 g2 g3 g4
          obtain ⟨dC, hlenC, gC⟩ := append_branch_part3 dB hlenB (k₁ := k₁) (k₂ := k₂)
            (by rw [getD_append_left (by rw [hlenA]; omega), getD_append_left hk1Lt]; exact hk1Eq)
            (by rw [getD_append_left (by rw [hlenA]; omega), getD_append_left hk2Lt]; exact hk2Eq)
            gBr (by omega) (by omega) (by omega)
          have hlast : ∀ {L : List (Formula ℕ × QBFeFregeStep)} {m : ℕ}, L.length = m + 2 →
              (L.getD (L.length - 1) (.falsum, .hyp 0)).1 =
                (L.getD (m + 1) (.falsum, .hyp 0)).1 := fun h ↦ by rw [h]; rfl
          have gC' := (hlast hlenC).trans gC
          dsimp only [chunkDagEquivStep]; rw [hl1, hl2]
          exact ⟨by simpa only [br₁, br₂, e₁, e₂, k₁, k₂, List.append_assoc] using dC,
            by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simpa only [br₁, br₂, e₁, e₂, k₁, k₂, List.append_assoc] using gC'⟩

/-- Soundness of `chunkDagEquiv` on a sorted, child-closed list of matched node pairs. -/
theorem isQBFeFregeDeriv_append_chunkDagEquiv {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hderiv : IsQBFeFregeDeriv Φ ls)
    {base uLen idStride i₁ i₂ j : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    {pairs : List (ℕ × ℕ)}
    (hpw : (pairs.map Prod.fst).Pairwise (· < ·))
    (hmatch : ∀ p ∈ pairs, MergeMap.nodeMatchB ns₁ ns₂ p.1 p.2 = true)
    (hExt1 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns₁ p.1 = some nd →
      let e := mresExtId base uLen idStride i₁ j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₁ j nd))
    (hExt2 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns₂ p.2 = some nd →
      let e := mresExtId base uLen idStride i₂ j p.2
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₂ j nd))
    (hClosed : ∀ p ∈ pairs, ∀ x a₁ b₁ a₂ b₂,
      MergeMap.nodeLookup ns₁ p.1 = some (.branch x a₁ b₁) →
      MergeMap.nodeLookup ns₂ p.2 = some (.branch x a₂ b₂) →
      a₁ < p.1 ∧ b₁ < p.1 ∧ (a₁, a₂) ∈ pairs ∧ (b₁, b₂) ∈ pairs) :
    let res := chunkDagEquiv ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ pairs ls.length
    IsQBFeFregeDeriv Φ (ls ++ res.1) ∧
      ∀ p ∈ pairs,
        findPairIdx res.2 p < (ls ++ res.1).length ∧
        ((ls ++ res.1).getD (findPairIdx res.2 p) (.falsum, .hyp 0)).1 =
          formulaIff (.atom (mresExtId base uLen idStride i₁ j p.1))
            (.atom (mresExtId base uLen idStride i₂ j p.2)) := by
  let stepFn (st : List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) :=
    let c := chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ st.2 p (ls.length +
      st.1.length)
    (st.1 ++ c, st.2 ++ [(p, ls.length + st.1.length + c.length - 1)])
  have hinv : ∀ m, m ≤ pairs.length →
      let st := (pairs.take m).foldl stepFn ([], [])
      IsQBFeFregeDeriv Φ (ls ++ st.1) ∧
      (∀ q ∈ st.2, q.2 < (ls ++ st.1).length ∧
        ((ls ++ st.1).getD q.2 (.falsum, .hyp 0)).1 =
          formulaIff (.atom (mresExtId base uLen idStride i₁ j q.1.1))
            (.atom (mresExtId base uLen idStride i₂ j q.1.2))) ∧
      (∀ p ∈ pairs.take m, ∃ idx, (p, idx) ∈ st.2) := by
    intro m hm; induction m with
    | zero => exact ⟨by simpa using hderiv, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    | succ m ih =>
      obtain ⟨hd, hdone, hcov⟩ := ih (Nat.le_of_succ_le hm); have hmLt : m < pairs.length := hm
      simp only [List.take_succ_eq_append_getElem hmLt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      set st := (pairs.take m).foldl stepFn ([], []); set p := pairs[m]
      have hpMem : p ∈ pairs := List.getElem_mem hmLt
      have hExt' : ∀ {i₀ : ℕ} {ns₀ : List (ℕ × MergeNode)} {k₀ : ℕ},
          (∀ nd, MergeMap.nodeLookup ns₀ k₀ = some nd →
            let e := mresExtId base uLen idStride i₀ j k₀
            findExtLineIdx ls0 e < ls.length ∧ (ls.getD (findExtLineIdx ls0 e) _).1 =
              formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₀ j nd)) →
          ∀ nd, MergeMap.nodeLookup ns₀ k₀ = some nd →
            let e := mresExtId base uLen idStride i₀ j k₀
            findExtLineIdx ls0 e < (ls ++ st.1).length ∧
            ((ls ++ st.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
              formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₀ j nd) :=
        fun hE nd hnd ↦ by
          obtain ⟨h1, h2⟩ := hE nd hnd
          exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
      have hChild' : ∀ x a₁ b₁ a₂ b₂,
          MergeMap.nodeLookup ns₁ p.1 = some (.branch x a₁ b₁) →
          MergeMap.nodeLookup ns₂ p.2 = some (.branch x a₂ b₂) →
          (∃ idx, ((a₁, a₂), idx) ∈ st.2) ∧ (∃ idx, ((b₁, b₂), idx) ∈ st.2) :=
        fun x a₁ b₁ a₂ b₂ h1 h2 ↦ by
          obtain ⟨haLt, hbLt, haMem, hbMem⟩ := hClosed p hpMem x a₁ b₁ a₂ b₂ h1 h2
          have hmemTake : ∀ q ∈ pairs, q.1 < p.1 → q ∈ pairs.take m := fun q hq hqLt ↦ by
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
            have hrm : r < m := by
              by_contra hge; rcases Nat.lt_or_eq_of_le (not_lt.1 hge) with hlt | rfl
              · have := (List.pairwise_iff_getElem.1 (List.pairwise_map.1 hpw)) m r hmLt hr hlt
                dsimp only [p] at hqLt; omega
              · dsimp only [p] at hqLt; omega
            simpa [List.getElem_take] using List.getElem_mem (show r < (pairs.take m).length by
              rw [List.length_take_of_le (Nat.le_of_succ_le hm)]; exact hrm)
          exact ⟨hcov _ (hmemTake _ haMem haLt), hcov _ (hmemTake _ hbMem hbLt)⟩
      obtain ⟨hd', hcPos, hlast⟩ := isQBFeFregeDeriv_append_chunkDagEquivStep hd (hmatch p hpMem)
        (hExt' (hExt1 p hpMem)) (hExt' (hExt2 p hpMem)) hdone hChild'
      rw [List.length_append] at hd' hcPos hlast; rw [List.append_assoc] at hd' hlast
      dsimp only [stepFn]
      set c := chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ st.2 p
        (ls.length + st.1.length)
      refine ⟨hd', fun q hq ↦ ?_, fun r hr ↦ ?_⟩
      · rcases List.mem_append.1 hq with hOld | hNew
        · obtain ⟨h1, h2⟩ := hdone q hOld
          exact ⟨by simp only [List.length_append] at h1 ⊢; omega,
            by rw [← List.append_assoc, getD_append_left h1]; exact h2⟩
        · simp only [List.mem_singleton] at hNew; subst hNew
          refine ⟨by simp only [List.length_append]; omega, ?_⟩
          rw [show ls.length + st.1.length + c.length - 1 = (ls ++ (st.1 ++ c)).length - 1 by
            simp; omega]; exact hlast
      · rcases List.mem_append.1 hr with hOld | hNew
        · obtain ⟨idx, hidx⟩ := hcov r hOld; exact ⟨idx, List.mem_append_left _ hidx⟩
        · simp only [List.mem_singleton] at hNew; subst hNew
          exact ⟨ls.length + st.1.length + c.length - 1, List.mem_append_right _ (by simp)⟩
  have hfull := hinv pairs.length le_rfl; rw [List.take_length] at hfull
  obtain ⟨hd, hdone, hcov⟩ := hfull; refine ⟨hd, fun p hp ↦ ?_⟩
  obtain ⟨_, hidx⟩ := hcov p hp; unfold findPairIdx
  cases hf : (chunkDagEquiv ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ pairs ls.length).2.find?
      (fun r ↦ r.1 == p) with
  | none => have := (List.find?_eq_none.1 hf) _ hidx; simp at this
  | some r =>
    have hr1 : r.1 = p := beq_iff_eq.1 (by simpa using List.find?_some hf)
    unfold chunkDagEquiv at hf ⊢
    simpa [hr1] using hdone r (List.mem_of_find?_eq_some hf)

/-- Constant upper bound on the line count of `chunkDagEquivStep`. -/
abbrev dagEquivStepLenBound : ℕ :=
  schemaIffSymm.length + 2 * schemaIffTrans.length + 2 * schemaIffMpL.length +
  2 * schemaIffMpR.length + 2 * schemaBranchImp.length + 20

/-- Upper bound on the line count of `chunkDagEquivStep`. -/
theorem length_chunkDagEquivStep_le
    (ls0 : List (Formula ℕ × QBFeFregeStep)) (base uLen idStride i₁ i₂ j : ℕ)
    (ns₁ ns₂ : List (ℕ × MergeNode)) (done : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) (off : ℕ) :
    (chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ done p off).length ≤
      dagEquivStepLenBound := by
  unfold chunkDagEquivStep
  cases MergeMap.nodeLookup ns₁ p.1 with
  | none => simp
  | some nd₁ =>
    cases MergeMap.nodeLookup ns₂ p.2 with
    | none => cases nd₁ <;> simp
    | some nd₂ => cases nd₁ <;> cases nd₂ <;> simp [dagEquivStepLenBound] <;> omega

/-- Upper bound on the line count of `chunkDagEquiv`. -/
theorem length_chunkDagEquiv_le (ls0 : List (Formula ℕ × QBFeFregeStep))
    (base uLen idStride i₁ i₂ j : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode))
    (pairs : List (ℕ × ℕ)) (off : ℕ) :
    (chunkDagEquiv ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ pairs off).1.length ≤
      pairs.length * dagEquivStepLenBound := by
  unfold chunkDagEquiv
  have haux : ∀ (l : List (ℕ × ℕ)) (st : List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ)),
      (l.foldl (fun st p ↦
        let c := chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ st.2 p (off + st.1.length)
        (st.1 ++ c, st.2 ++ [(p, off + st.1.length + c.length - 1)])) st).1.length ≤
        st.1.length + l.length * dagEquivStepLenBound := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons p _ ih =>
      intro st; simp only [List.foldl_cons]
      set c := chunkDagEquivStep ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ st.2 p (off + st.1.length)
      have h1 := ih (st.1 ++ c, st.2 ++ [(p, off + st.1.length + c.length - 1)])
      have h2 : c.length ≤ dagEquivStepLenBound :=
        length_chunkDagEquivStep_le ls0 base uLen idStride i₁ i₂ j ns₁ ns₂ st.2 p
          (off + st.1.length)
      simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at h1 ⊢; omega
  simpa using haux pairs ([], [])

end PaperLib.PrenexQBF
