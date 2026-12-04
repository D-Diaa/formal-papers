module

public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.UGraph
public import PaperLib.Combinatorics.SimpleGraph.OddFactor

import CslibFrontier.Computability.Complexity.Problems.USTCON
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.USTCON.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded-Range Logspace Evaluation and Odd-Factor Complexity

This module proves that deterministic logarithmic space (`Turing.MultiTapeTM.ComputableInLogSpace`
and `Cslib.Complexity.L`) is closed under unbounded-range batch evaluation and parameterized list
mapping, and deduces from Reingold's theorem (`Cslib.USTCON.computableInLogSpace_decide`) and the
connected-component parity theorem (`PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph`) that both
the general undirected odd-factor problem and the sliced bipartite odd-factor language belong to
`Cslib.Complexity.L` under standard Lean axioms.

## Main definitions

- `PaperLib.Complexity.OddFactorUGraph`: undirected graph instances whose simple graph admits a
  spanning odd-degree subgraph.
- `PaperLib.Complexity.bipartiteMatrixGraph`: bipartite simple graph on `Fin n ⊕ Fin n` associated
  with a Boolean matrix `Fin n × Fin n → Bool`.
- `PaperLib.Complexity.bipartiteOddFactorSlice`, `PaperLib.Complexity.bipartiteOddFactorLanguage`:
  sliced Boolean function and language deciding existence of a spanning odd-degree subgraph on
  square input lengths $M = n^2$ (and `false` on non-square lengths).

## Main results

- `PaperLib.Complexity.computableInLogSpace_map_range`,
  `PaperLib.Complexity.computableInLogSpace_map_range'`,
  `PaperLib.Complexity.computableInLogSpace_mapToBits_range`,
  `PaperLib.Complexity.computableInLogSpace_listMap`: unbounded-range batch evaluation and
  parameterized list mapping in logarithmic space.
- `PaperLib.Complexity.oddFactorUGraph_mem_L`: `OddFactorUGraph ∈ Cslib.Complexity.L encUGraph`.
- `PaperLib.Complexity.bipartiteOddFactorSlice_sq`,
  `PaperLib.Complexity.monotone_bipartiteOddFactorSlice`,
  `PaperLib.Complexity.bipartiteOddFactorLanguage_mem_L`: square-length characterization,
  monotonicity, and `L`-membership of `bipartiteOddFactorLanguage`.

## References

- Omer Reingold, *Undirected connectivity in log-space*, Journal of the ACM **55** (2008), no. 4,
  Article 17, `doi:10.1145/1391289.1391291`.
- László Babai, Anna Gál, and Avi Wigderson, *Superpolynomial lower bounds for monotone span
  programs*, Combinatorica **19** (1999), no. 3, 301–319, `doi:10.1007/s004930050058`.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, ISBN 978-0-521-42426-4.
-/

public section

namespace PaperLib

namespace Complexity

open Turing Turing.MultiTapeTM

/-! ### 1. Unbounded-Range Batch Evaluation in Logarithmic Space -/

section RangeMap

private abbrev RSt := ℕ × ℕ × ℕ × ℕ × Universal.SCfg

private abbrev encRSt : RSt ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat Universal.eCfg)))

private def symOf (s : RSt) (b : Option Bool) : Option ℕ :=
  if s.2.2.2.2.inputPos = 0 ∨ s.2.1 + s.2.2.2.1 < s.2.2.2.2.inputPos then none
  else b.map Universal.eBit

private def emitSym (o : Option ℕ) : List Bool :=
  o.elim [] fun n ↦ [true, decide (n ≠ 0)]

private def rangeQM (d : Universal.Desc) : QueryMachine RSt where
  init := (0, 0, 0, 0, Universal.init d)
  query s :=
    if s.1 = 0 then s.2.1 + s.2.1
    else if s.1 = 1 then s.2.1 + s.2.2.1
    else s.2.2.2.2.inputPos - 1
  next p :=
    let s := p.1
    let b := p.2
    if s.1 = 0 then
      if b = some true then (0, s.2.1 + 1, 0, 0, Universal.init d)
      else (1, s.2.1 + s.2.1 + 1, 0, 0, Universal.init d)
    else if s.1 = 1 then
      if b = some true then (1, s.2.1, s.2.2.1 + 1, 0, Universal.init d)
      else if s.2.2.1 = 0 then (3, s.2.1, 0, 0, Universal.init d)
      else (2, s.2.1, s.2.2.1, 0, Universal.init d)
    else if s.1 = 2 then
      if s.2.2.2.2.state.isNone then
        if s.2.2.2.1 + 1 < s.2.2.1 then (2, s.2.1, s.2.2.1, s.2.2.2.1 + 1, Universal.init d)
        else (3, s.2.1, s.2.2.1, s.2.2.2.1 + 1, Universal.init d)
      else
        (2, s.2.1, s.2.2.1, s.2.2.2.1, (Universal.stepWith d s.2.2.2.2 (symOf s b)).1)
    else s
  emit p :=
    let s := p.1
    let b := p.2
    if s.1 = 2 then
      if s.2.2.2.2.state.isNone then [false]
      else emitSym (Universal.stepWith d s.2.2.2.2 (symOf s b)).2
    else []
  halted s := decide (s.1 = 3)
  finish _ := []

private lemma cfgInputPos_inSpace :
    ComputableInSpace Universal.SCfg.inputPos Universal.eCfg encNat
      fun c ↦ (Universal.eCfg c).length :=
  ComputableInSpace.fst' (ComputableInSpace.snd'
    ((ComputableInSpace.of_inO (ComputableInDegree.id' (enc := Universal.eCfg)).inO_one).of_enc_eq
      (encC := Universal.eCfgFields) (g := fun c ↦ (c.state, c.inputPos, c.workTapes))
      fun _ ↦ rfl))

private lemma inSpace_congr_fun {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {S : α → ℕ} {f g : α → β}
    (hf : ComputableInSpace f encA encB S) (h : ∀ x, g x = f x) :
    ComputableInSpace g encA encB S :=
  hf.of_enc_eq fun x ↦ congrArg encB (h x)

private lemma cfgHalted_inSpace :
    ComputableInSpace (fun c : Universal.SCfg ↦ c.state.isNone) Universal.eCfg encBool
      fun c ↦ (Universal.eCfg c).length := by
  have hst : ComputableInSpace Universal.SCfg.state Universal.eCfg Universal.eSym
      fun c ↦ (Universal.eCfg c).length :=
    ComputableInSpace.fst'
      ((ComputableInSpace.of_inO (ComputableInDegree.id' (enc := Universal.eCfg)).inO_one).of_enc_eq
        (encC := Universal.eCfgFields) (g := fun c ↦ (c.state, c.inputPos, c.workTapes))
        fun _ ↦ rfl)
  refine inSpace_congr_fun (ComputableInSpace.budget_comp_linear (encC := encBool)
    (ComputableInSpace.optionElim (encA := encUnary) (encE := encBool) true
      (ComputableInSpace.budget_const (encB := encBool) false))
    hst) fun c ↦ ?_
  cases c.state <;> rfl

private lemma optMapBit_inSpace :
    ComputableInSpace (fun b : Option Bool ↦ b.map Universal.eBit) (encOption encBool)
      Universal.eSym fun b ↦ (encOption encBool b).length := by
  have hsome : ComputableInSpace (fun bit : Bool ↦ (some (Universal.eBit bit) : Option ℕ))
      encBool Universal.eSym fun bit ↦ (encBool bit).length :=
    ComputableInSpace.budget_comp_linear
      (ComputableInSpace.of_inO
        (ComputableInDegree.optionSome (enc₁ := encUnary) (enc := Universal.eSym)).inO_one)
      (ComputableInSpace.of_finite Universal.eBit)
  refine inSpace_congr_fun (ComputableInSpace.optionElim none hsome) fun b ↦ ?_
  cases b <;> rfl

private lemma emitSym_inSpace :
    ComputableInSpace emitSym Universal.eSym encBits fun o ↦ (Universal.eSym o).length := by
  have hz : ComputableInSpace (fun n : ℕ ↦ [true, decide (n ≠ 0)]) encUnary encBits
      fun n ↦ (encUnary n).length :=
    inSpace_congr_fun (ComputableInSpace.budget_comp_linear (encC := encBits)
      (ComputableInSpace.of_finite (encB := encBits) fun z : Bool ↦ [true, !z])
      (ComputableInSpace.of_inO (.of_linear
        (.of_isEmpty (encIn := encUnary) (f := fun n ↦ decide (n = 0))
          fun n ↦ by cases n <;> simp))))
      fun n ↦ by cases n <;> simp
  exact ComputableInSpace.optionElim (encA := encUnary) [] hz

private lemma rangeQM_query_inSpace (d : Universal.Desc) :
    ComputableInSpace (rangeQM d).query encRSt encNat fun s ↦ (encRSt s).length := by
  open ComputableInSpace in
  have hph := fst encNat (encPair encNat (encPair encNat (encPair encNat Universal.eCfg)))
  have hs1 := snd encNat (encPair encNat (encPair encNat (encPair encNat Universal.eCfg)))
  have hk := fst' hs1; have hm := fst' (snd' hs1); have hcfg := snd' (snd' (snd' hs1))
  have hip := budget_comp_linear cfgInputPos_inSpace hcfg
  refine inSpace_congr_fun (budget_ite (budget_natEq hph (budget_const 0)) (budget_natAdd hk hk)
    (budget_ite (budget_natEq hph (budget_const 1)) (budget_natAdd hk hm)
      (budget_natPred hip))) fun s ↦ ?_
  simp only [rangeQM]; by_cases h0 : s.1 = 0 <;> by_cases h1 : s.1 = 1 <;> simp [h0, h1]

private lemma symOf_inSpace :
    ComputableInSpace (fun p : RSt × Option Bool ↦ symOf p.1 p.2)
      (QueryMachine.encStateRead encRSt) Universal.eSym
      fun p ↦ (QueryMachine.encStateRead encRSt p).length := by
  open ComputableInSpace in
  have hs := fst encRSt (encOption encBool); have hb := snd encRSt (encOption encBool)
  have hk := fst' (snd' hs); have hi := fst' (snd' (snd' (snd' hs)))
  have hcfg := snd' (snd' (snd' (snd' hs)))
  have hip := budget_comp_linear cfgInputPos_inSpace hcfg
  have hlt := budget_comp_lin natLt linear_succ (budget_prod (budget_natAdd hk hi) hip)
  have hcond := budget_finite (encC := encBool) (fun q : Bool × Bool ↦ q.1 || q.2)
    (budget_prod (budget_natIsZero hip) hlt)
  refine inSpace_congr_fun
    (budget_ite hcond (budget_const none) (budget_comp_linear optMapBit_inSpace hb)) fun p ↦ ?_
  simp only [symOf]
  by_cases hp0 : p.1.2.2.2.2.inputPos = 0 <;>
    by_cases hki : p.1.2.1 + p.1.2.2.2.1 < p.1.2.2.2.2.inputPos <;> simp [hp0, hki]

private lemma rangeQM_next_inSpace (d : Universal.Desc) :
    ComputableInSpace (rangeQM d).next (QueryMachine.encStateRead encRSt) encRSt
      fun p ↦ (QueryMachine.encStateRead encRSt p).length := by
  open ComputableInSpace in
  let bud (p : RSt × Option Bool) : ℕ := (QueryMachine.encStateRead encRSt p).length
  have hs := fst encRSt (encOption encBool)
  have hb := snd encRSt (encOption encBool)
  have hph := fst' hs; have hk := fst' (snd' hs); have hm := fst' (snd' (snd' hs))
  have hi := fst' (snd' (snd' (snd' hs))); have hcfg := snd' (snd' (snd' (snd' hs)))
  have hbTrue : ComputableInSpace (fun p : RSt × Option Bool ↦ decide (p.2 = some true))
      (QueryMachine.encStateRead encRSt) encBool bud :=
    budget_comp_linear (of_finite fun b : Option Bool ↦ decide (b = some true)) hb
  have hinit : ComputableInSpace (fun _ : RSt × Option Bool ↦ Universal.init d)
      (QueryMachine.encStateRead encRSt) Universal.eCfg bud :=
    budget_const (Universal.init d)
  let mkRSt {fph fk fm fi : RSt × Option Bool → ℕ} {fcfg : RSt × Option Bool → Universal.SCfg}
      (h1 : ComputableInSpace fph (QueryMachine.encStateRead encRSt) encNat bud)
      (h2 : ComputableInSpace fk (QueryMachine.encStateRead encRSt) encNat bud)
      (h3 : ComputableInSpace fm (QueryMachine.encStateRead encRSt) encNat bud)
      (h4 : ComputableInSpace fi (QueryMachine.encStateRead encRSt) encNat bud)
      (h5 : ComputableInSpace fcfg (QueryMachine.encStateRead encRSt) Universal.eCfg bud) :=
    budget_prod h1 (budget_prod h2 (budget_prod h3 (budget_prod h4 h5)))
  have hstep := fst' (budget_comp_linear (of_inO Universal.stepWith_inO)
    (budget_prod (budget_prod (budget_const (encB := Universal.eDesc) d) hcfg) symOf_inSpace))
  have hBr0 := budget_ite hbTrue
    (mkRSt (budget_const 0) (budget_natSucc hk) (budget_const 0) (budget_const 0) hinit)
    (mkRSt (budget_const 1) (budget_natSucc (budget_natAdd hk hk)) (budget_const 0)
      (budget_const 0) hinit)
  have hBr1 := budget_ite hbTrue
    (mkRSt (budget_const 1) hk (budget_natSucc hm) (budget_const 0) hinit)
    (budget_ite (budget_natIsZero hm)
      (mkRSt (budget_const 3) hk (budget_const 0) (budget_const 0) hinit)
      (mkRSt (budget_const 2) hk hm (budget_const 0) hinit))
  have hiSuccLt := budget_comp_lin natLt linear_succ (budget_prod (budget_natSucc hi) hm)
  have hBr2 := budget_ite (budget_comp_linear cfgHalted_inSpace hcfg)
    (budget_ite hiSuccLt
      (mkRSt (budget_const 2) hk hm (budget_natSucc hi) hinit)
      (mkRSt (budget_const 3) hk hm (budget_natSucc hi) hinit))
    (mkRSt (budget_const 2) hk hm hi hstep)
  refine inSpace_congr_fun (budget_ite (budget_natEq hph (budget_const 0)) hBr0
    (budget_ite (budget_natEq hph (budget_const 1)) hBr1
      (budget_ite (budget_natEq hph (budget_const 2)) hBr2 hs))) fun p ↦ ?_
  rcases p with ⟨⟨ph, k, m, i, cfg⟩, b⟩; simp only [rangeQM]
  by_cases h0 : ph = 0
  · subst h0; by_cases hb' : b = some true <;> simp [hb']
  · by_cases h1 : ph = 1
    · subst h1; by_cases hb' : b = some true
      · simp [hb']
      · by_cases hm0 : m = 0 <;> simp [hb', hm0]
    · by_cases h2 : ph = 2
      · subst h2; cases hnone : cfg.state.isNone
        · simp
        · by_cases hilt : i + 1 < m <;> simp [hilt]
      · simp [h0, h1, h2]

private lemma rangeQM_emit_inSpace (d : Universal.Desc) :
    ComputableInSpace (rangeQM d).emit (QueryMachine.encStateRead encRSt) encBits
      fun p ↦ (QueryMachine.encStateRead encRSt p).length := by
  open ComputableInSpace in
  have hs := fst encRSt (encOption encBool); have hph := fst' hs
  have hcfg := snd' (snd' (snd' (snd' hs)))
  have hout := snd' (budget_comp_linear (of_inO Universal.stepWith_inO)
    (budget_prod (budget_prod (budget_const (encB := Universal.eDesc) d) hcfg) symOf_inSpace))
  refine inSpace_congr_fun (budget_ite (budget_natEq hph (budget_const 2))
    (budget_ite (budget_comp_linear cfgHalted_inSpace hcfg) (budget_const (encB := encBits) [false])
      (budget_comp_linear emitSym_inSpace hout))
    (budget_const (encB := encBits) [])) fun p ↦ ?_
  rcases p with ⟨⟨ph, k, m, i, cfg⟩, b⟩; simp only [rangeQM]
  by_cases h2 : ph = 2
  · subst h2; cases cfg.state.isNone <;> simp
  · simp [h2]

private lemma rangeQM_halted_inSpace (d : Universal.Desc) :
    ComputableInSpace (rangeQM d).halted encRSt encBool fun s ↦ (encRSt s).length :=
  ComputableInSpace.budget_natEq
    (ComputableInSpace.fst encNat _) (ComputableInSpace.budget_const 3)

private lemma symOf_eq_inputSymbol (w : List Bool) (m i : ℕ) (hi : i ≤ m) (cfg : Universal.SCfg) :
    let W := frame w ++ List.replicate m true
    let L := 2 * w.length + 1
    let xi := frame w ++ List.replicate i true
    symOf (2, L, m, i, cfg) W[cfg.inputPos - 1]? =
      Universal.inputSymbol (xi.map Universal.eBit) cfg.inputPos := by
  intro W L xi
  have hL : (frame w).length = L := length_frame w
  have hxiLen : xi.length = L + i := by simp [xi, hL]
  have hTake : W.take (L + i) = xi := by simp [W, xi, List.take_append, hL, Nat.min_eq_left hi]
  unfold symOf Universal.inputSymbol; dsimp only
  rcases Nat.eq_zero_or_pos cfg.inputPos with hp0 | hpPos
  · simp [hp0]
  · simp only [hpPos.ne', false_or]
    by_cases hgt : L + i < cfg.inputPos
    · simp only [hgt, ↓reduceIte]; symm
      rw [List.head?_eq_none_iff, List.drop_eq_nil_iff, List.length_map, hxiLen]; omega
    · simp only [hgt, ↓reduceIte]; rw [List.head?_drop, List.getElem?_map]
      rw [← hTake, List.getElem?_take_of_lt (by omega : cfg.inputPos - 1 < L + i)]

private lemma runFrom_output_add {σ : Type} (M : QueryMachine σ) (W : List Bool)
    (s : σ) (T₁ T₂ : ℕ) :
    ((List.range (T₁ + T₂)).map fun t ↦
        M.emit (M.runFrom W s t, M.read W (M.runFrom W s t))).flatten =
      ((List.range T₁).map fun t ↦
          M.emit (M.runFrom W s t, M.read W (M.runFrom W s t))).flatten ++
        ((List.range T₂).map fun t ↦
          M.emit (M.runFrom W (M.runFrom W s T₁) t,
            M.read W (M.runFrom W (M.runFrom W s T₁) t))).flatten := by
  rw [List.range_add, List.map_append, List.flatten_append]; congr 1
  rw [List.map_map]; congr 1
  exact List.map_congr_left fun t _ ↦ by simp only [Function.comp_apply, QueryMachine.runFrom_add]

/-- **Unbounded-range batch evaluation in logarithmic space**: if `f : α × ℕ → β` is computable in
logarithmic space with unary second argument, then `(a, m) ↦ (List.range m).map (fun i ↦ f (a, i))`
is computable in logarithmic space. -/
theorem computableInLogSpace_map_range {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β}
    (hf : ComputableInLogSpace f (encPair encIn encUnary) encOut) :
    ComputableInLogSpace (fun p : α × ℕ ↦ (List.range p.2).map fun i ↦ f (p.1, i))
      (encPair encIn encUnary) (encList encOut) := by
  obtain ⟨tf, cf, kf, Sf, hfinSf, tmf, htmf⟩ := hf
  let _ : Fintype Sf := Fintype.ofFinite Sf
  obtain ⟨ef, hef⟩ := Countable.exists_injective_nat Sf
  set d : Universal.Desc := Universal.desc ⟨ef, hef⟩ Universal.eBit tmf
  let M := rangeQM d
  choose uf huf_le huf using fun p : α × ℕ ↦ exists_haltsAt_of_runsInTime (htmf p).2.1
  let W_of (p : α × ℕ) : List Bool := encPair encIn encUnary p
  let L_of (a : α) : ℕ := 2 * (encIn a).length + 1
  have hW_eq (a : α) (m : ℕ) : W_of (a, m) = frame (encIn a) ++ List.replicate m true := rfl
  have hW_len (a : α) (m : ℕ) : (W_of (a, m)).length = L_of a + m := by
    simp [W_of, L_of, length_frame]
  have hPhase0 (a : α) (m : ℕ) :
      ∀ j ≤ (encIn a).length,
        M.runFrom (W_of (a, m)) M.init j = (0, j, 0, 0, Universal.init d) ∧
        (∀ t < j, M.halted (M.runFrom (W_of (a, m)) M.init t) = false) ∧
        ((List.range j).map fun t ↦
          M.emit (M.runFrom (W_of (a, m)) M.init t,
            M.read (W_of (a, m)) (M.runFrom (W_of (a, m)) M.init t))).flatten = [] := by
    intro j hj; induction j with
    | zero => simp [M, rangeQM]
    | succ j ih =>
      obtain ⟨hrun, hnh, hout⟩ := ih (by omega)
      have hread : M.read (W_of (a, m)) (0, j, 0, 0, Universal.init d) = some true := by
        simp only [M, QueryMachine.read, rangeQM, ↓reduceIte, hW_eq]
        rw [List.getElem?_append_left (by rw [length_frame]; omega), show j + j = 2 * j by omega]
        exact getElem?_frame_two_mul (by omega)
      have hstep : M.step (W_of (a, m)) (0, j, 0, 0, Universal.init d) =
          (0, j + 1, 0, 0, Universal.init d) := by rw [QueryMachine.step, hread]; rfl
      refine ⟨by rw [QueryMachine.runFrom_succ, hrun, hstep], fun t ht ↦ ?_, ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact hnh t hlt
        · rw [hrun]; rfl
      · rw [List.range_succ, List.map_append, List.flatten_append, hout, List.map_singleton,
          List.flatten_singleton, hrun]; rfl
  have hPhase0End (a : α) (m : ℕ) :
      M.runFrom (W_of (a, m)) M.init ((encIn a).length + 1) =
        (1, L_of a, 0, 0, Universal.init d) ∧
      (∀ t < (encIn a).length + 1, M.halted (M.runFrom (W_of (a, m)) M.init t) = false) ∧
      ((List.range ((encIn a).length + 1)).map fun t ↦
        M.emit (M.runFrom (W_of (a, m)) M.init t,
          M.read (W_of (a, m)) (M.runFrom (W_of (a, m)) M.init t))).flatten = [] := by
    obtain ⟨hrun, hnh, hout⟩ := hPhase0 a m (encIn a).length le_rfl
    have hread : M.read (W_of (a, m)) (0, (encIn a).length, 0, 0, Universal.init d) =
        some false := by
      simp only [M, QueryMachine.read, rangeQM, ↓reduceIte, hW_eq]
      rw [List.getElem?_append_left (by rw [length_frame]; omega),
        show (encIn a).length + (encIn a).length = 2 * (encIn a).length by omega]
      exact getElem?_frame_two_mul_length (encIn a)
    have hstep : M.step (W_of (a, m)) (0, (encIn a).length, 0, 0, Universal.init d) =
        (1, L_of a, 0, 0, Universal.init d) := by
      rw [QueryMachine.step, hread]; simp [M, rangeQM, L_of, two_mul]
    refine ⟨by rw [QueryMachine.runFrom_succ, hrun, hstep], fun t ht ↦ ?_, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact hnh t hlt
      · rw [hrun]; rfl
    · rw [List.range_succ, List.map_append, List.flatten_append, hout, List.map_singleton,
        List.flatten_singleton, hrun]; rfl
  have hPhase1 (a : α) (m : ℕ) : ∀ j ≤ m,
      M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) j =
        (1, L_of a, j, 0, Universal.init d) ∧
      (∀ t < j,
        M.halted (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t) = false) ∧
      ((List.range j).map fun t ↦
        M.emit (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t,
          M.read (W_of (a, m))
            (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t))).flatten = [] := by
    intro j hj; induction j with
    | zero => simp [M, rangeQM]
    | succ j ih =>
      obtain ⟨hrun, hnh, hout⟩ := ih (by omega)
      have hread : M.read (W_of (a, m)) (1, L_of a, j, 0, Universal.init d) = some true := by
        simp only [M, QueryMachine.read, rangeQM, Nat.one_ne_zero, ↓reduceIte, hW_eq]
        rw [List.getElem?_append_right (by rw [length_frame]; dsimp [L_of]; omega)]
        simp [length_frame, L_of, show j < m by omega]
      have hstep : M.step (W_of (a, m)) (1, L_of a, j, 0, Universal.init d) =
          (1, L_of a, j + 1, 0, Universal.init d) := by rw [QueryMachine.step, hread]; rfl
      refine ⟨by rw [QueryMachine.runFrom_succ, hrun, hstep], fun t ht ↦ ?_, ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact hnh t hlt
        · rw [hrun]; rfl
      · rw [List.range_succ, List.map_append, List.flatten_append, hout, List.map_singleton,
          List.flatten_singleton, hrun]; rfl
  have hRound (a : α) (m i : ℕ) (hi : i < m) :
      let xi := W_of (a, i)
      let T := uf (a, i)
      (∀ r ≤ T,
        M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r =
          (2, L_of a, m, i, Universal.run d (xi.map Universal.eBit) r)) ∧
      M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) (T + 1) =
        (if i + 1 < m then 2 else 3, L_of a, m, i + 1, Universal.init d) ∧
      (∀ r < T + 1,
        M.halted (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r) = false) ∧
      ((List.range (T + 1)).map fun r ↦
        M.emit (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r,
          M.read (W_of (a, m))
            (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r))).flatten =
        frame (encOut (f (a, i))) := by
    intro xi T
    have hhalt_iff := Universal.run_desc_halted ⟨ef, hef⟩ tmf xi (huf (a, i))
    have hSimRun : ∀ r ≤ T,
        M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r =
          (2, L_of a, m, i, Universal.run d (xi.map Universal.eBit) r) := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ih =>
        rw [QueryMachine.runFrom_succ, ih (by omega)]
        have hnh : (Universal.run d (xi.map Universal.eBit) r).state.isNone = false := by
          rw [Bool.eq_false_iff, ne_eq, Option.isNone_iff_eq_none, hhalt_iff]; omega
        have hsym := symOf_eq_inputSymbol (encIn a) m i hi.le
          (Universal.run d (xi.map Universal.eBit) r)
        have hSt : M.step (W_of (a, m))
            (2, L_of a, m, i, Universal.run d (xi.map Universal.eBit) r) =
            (2, L_of a, m, i, (Universal.stepWith d (Universal.run d (xi.map Universal.eBit) r)
              (symOf (2, 2 * (encIn a).length + 1, m, i,
                Universal.run d (xi.map Universal.eBit) r)
                (frame (encIn a) ++ List.replicate m true)[
                  (Universal.run d (xi.map Universal.eBit) r).inputPos - 1]?)).1) := by
          change (if (Universal.run d (xi.map Universal.eBit) r).state.isNone = true then
            (if i + 1 < m then (2, L_of a, m, i + 1, Universal.init d)
             else (3, L_of a, m, i + 1, Universal.init d))
            else (2, L_of a, m, i, _)) = _; rw [hnh]; rfl
        have hxi_def : frame (encIn a) ++ List.replicate i true = xi := rfl
        rw [hSt, hsym, hxi_def, ← Universal.step_eq_stepWith, ← Universal.run_succ]
    have hEnd : M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) (T + 1) =
        (if i + 1 < m then 2 else 3, L_of a, m, i + 1, Universal.init d) := by
      rw [QueryMachine.runFrom_succ, hSimRun T le_rfl]
      have hh : (Universal.run d (xi.map Universal.eBit) T).state.isNone = true :=
        Option.isNone_iff_eq_none.mpr ((hhalt_iff T).mpr le_rfl)
      change (if (Universal.run d (xi.map Universal.eBit) T).state.isNone = true then
        (if i + 1 < m then (2, L_of a, m, i + 1, Universal.init d)
         else (3, L_of a, m, i + 1, Universal.init d))
        else (2, L_of a, m, i,
          (Universal.stepWith d (Universal.run d (xi.map Universal.eBit) T)
            (symOf (2, L_of a, m, i, Universal.run d (xi.map Universal.eBit) T)
              (M.read (W_of (a, m))
                (2, L_of a, m, i, Universal.run d (xi.map Universal.eBit) T)))).1)) = _
      rw [hh]; simp only [↓reduceIte]; split_ifs <;> rfl
    have hNotHalt : ∀ r < T + 1,
        M.halted (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r) = false := by
      intro r hr; rw [hSimRun r (Nat.lt_succ_iff.mp hr)]; rfl
    have hOut : ((List.range (T + 1)).map fun r ↦
        M.emit (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r,
          M.read (W_of (a, m))
            (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r))).flatten =
        frame (encOut (f (a, i))) := by
      rw [List.range_succ, List.map_append, List.flatten_append]
      have hLast : M.emit (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) T,
          M.read (W_of (a, m))
            (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) T)) = [false] := by
        rw [hSimRun T le_rfl]
        have hh : (Universal.run d (xi.map Universal.eBit) T).state.isNone = true :=
          Option.isNone_iff_eq_none.mpr ((hhalt_iff T).mpr le_rfl)
        change (if (Universal.run d (xi.map Universal.eBit) T).state.isNone = true then [false]
          else emitSym _) = [false]; rw [hh]; rfl
      have hBody : ((List.range T).map fun r ↦
          M.emit (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r,
            M.read (W_of (a, m))
              (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r))).flatten =
          doubled (encOut (f (a, i))) := by
        have hMapEq : ((List.range T).map fun r ↦
            M.emit (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r,
              M.read (W_of (a, m))
                (M.runFrom (W_of (a, m)) (2, L_of a, m, i, Universal.init d) r))) =
            (List.range T).map fun r ↦ emitSym (Universal.step d (xi.map Universal.eBit)
              (Universal.run d (xi.map Universal.eBit) r)).2 := by
          refine List.map_congr_left fun r hr ↦ ?_
          rw [hSimRun r (List.mem_range.mp hr).le]
          have hnh : (Universal.run d (xi.map Universal.eBit) r).state.isNone = false := by
            rw [Bool.eq_false_iff, ne_eq, Option.isNone_iff_eq_none, hhalt_iff]
            have := List.mem_range.mp hr; omega
          have hsym := symOf_eq_inputSymbol (encIn a) m i hi.le
            (Universal.run d (xi.map Universal.eBit) r)
          have hxi_def : frame (encIn a) ++ List.replicate i true = xi := rfl
          change (if (Universal.run d (xi.map Universal.eBit) r).state.isNone = true then [false]
            else emitSym (Universal.stepWith d (Universal.run d (xi.map Universal.eBit) r)
              (symOf (2, 2 * (encIn a).length + 1, m, i,
                Universal.run d (xi.map Universal.eBit) r)
                (frame (encIn a) ++ List.replicate m true)[
                  (Universal.run d (xi.map Universal.eBit) r).inputPos - 1]?)).2) = _
          rw [hnh]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hsym, hxi_def, ← Universal.step_eq_stepWith]
        rw [hMapEq]
        have hFlatSym : ∀ os : List (Option ℕ), (os.map emitSym).flatten =
            (os.map Option.toList).flatten.flatMap fun n ↦ [true, decide (n ≠ 0)] := fun os ↦ by
          induction os with | nil => rfl | cons o os ih => cases o <;> simp [emitSym, ih]
        have hCompMap : ((List.range T).map fun r ↦ emitSym (Universal.step d
            (xi.map Universal.eBit) (Universal.run d (xi.map Universal.eBit) r)).2) =
            ((List.range T).map fun r ↦ (Universal.step d (xi.map Universal.eBit)
              (Universal.run d (xi.map Universal.eBit) r)).2).map emitSym := by
          rw [List.map_map]; rfl
        rw [hCompMap, hFlatSym, List.map_map]
        have hSimEq : ((List.range T).map (Option.toList ∘ fun r ↦
            (Universal.step d (xi.map Universal.eBit)
              (Universal.run d (xi.map Universal.eBit) r)).2)).flatten =
            (encOut (f (a, i))).map Universal.eBit :=
          (congrArg Prod.fst (Universal.simulate_eq d (xi.map Universal.eBit) T)).symm.trans
            (Universal.simulate_desc_output ⟨ef, hef⟩ tmf xi (htmf (a, i)).1 (huf (a, i)))
        rw [hSimEq, List.flatMap_map]; unfold doubled
        exact List.flatMap_congr fun bit _ ↦ by cases bit <;> rfl
      rw [hBody, List.map_singleton, List.flatten_singleton, hLast, ← frame_eq_doubled]
    exact ⟨hSimRun, hEnd, hNotHalt, hOut⟩
  let initLen := (Universal.eCfg (Universal.init d)).length
  let K_cfg := (12 * Universal.descLen d + 40) * (2 * cf + 3) + initLen + 1
  have hCfgBound (a : α) (m i : ℕ) (hi : i ≤ m) (r : ℕ) :
      (Universal.eCfg (Universal.run d ((W_of (a, i)).map Universal.eBit) r)).length ≤
        K_cfg * (Nat.log2 (W_of (a, m)).length + 1) := by
    have hxiLen : (W_of (a, i)).length ≤ (W_of (a, m)).length := by
      rw [hW_len, hW_len]; omega
    have h1 := Universal.length_eCfg_le_cfgSpace d ((W_of (a, i)).map Universal.eBit) (le_refl r)
    have h2 := Universal.cfgSpace_desc_le ⟨ef, hef⟩ tmf (W_of (a, i)) (htmf (a, i)).2.2 r
    have hlog1 : (encNat ((W_of (a, i)).length + 1)).length ≤
        Nat.log2 (W_of (a, m)).length + 2 :=
      length_encNat_le_log2_add_two (Nat.add_le_add_right hxiLen 1)
    have hlog2 : Nat.log2 (W_of (a, i)).length + 1 ≤
        (encNat ((W_of (a, i)).length + 1)).length :=
      log2_succ_le_length_encNat _
    have h3 : cf * (Nat.log2 (W_of (a, i)).length + 1) +
        (encNat ((W_of (a, i)).length + 1)).length + 1 ≤
        (2 * cf + 3) * (Nat.log2 (W_of (a, m)).length + 1) := by nlinarith
    calc (Universal.eCfg (Universal.run d ((W_of (a, i)).map Universal.eBit) r)).length
        ≤ (12 * Universal.descLen d + 40) *
            (cf * (Nat.log2 (W_of (a, i)).length + 1) +
              (encNat ((W_of (a, i)).length + 1)).length + 1) := h1.trans h2
      _ ≤ (12 * Universal.descLen d + 40) *
            ((2 * cf + 3) * (Nat.log2 (W_of (a, m)).length + 1)) := Nat.mul_le_mul_left _ h3
      _ ≤ K_cfg * (Nat.log2 (W_of (a, m)).length + 1) := by dsimp [K_cfg]; nlinarith
  let stateBound (a : α) (m : ℕ) : ℕ :=
    (64 + 16 * K_cfg) * (Nat.log2 (W_of (a, m)).length + 1)
  have hEncRStBound (a : α) (m : ℕ) {ph k m' i : ℕ} {cfg : Universal.SCfg}
      (hph : ph ≤ 3) (hk : k ≤ (W_of (a, m)).length) (hm' : m' ≤ (W_of (a, m)).length)
      (hi : i ≤ (W_of (a, m)).length)
      (hcfg : (Universal.eCfg cfg).length ≤ K_cfg * (Nat.log2 (W_of (a, m)).length + 1)) :
      (encRSt (ph, k, m', i, cfg)).length ≤ stateBound a m := by
    have hphL := length_encNat_le_of_lt_two_pow (by omega : ph < 2 ^ 2)
    have hkL := length_encNat_le_log2 hk; have hmL := length_encNat_le_log2 hm'
    have hiL := length_encNat_le_log2 hi
    simp only [encRSt, length_encPair]
    change _ ≤ (64 + 16 * K_cfg) * (Nat.log2 (W_of (a, m)).length + 1); nlinarith
  have hInitCfgLe (a : α) (m : ℕ) :
      (Universal.eCfg (Universal.init d)).length ≤ K_cfg * (Nat.log2 (W_of (a, m)).length + 1) :=
    (Nat.le_add_left initLen _).trans
      ((Nat.le_add_right _ 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hAllRuns (p : α × ℕ) : ∃ T : ℕ, M.halted (M.run (W_of p) T) = true ∧
      (∀ t < T, M.halted (M.run (W_of p) t) = false) ∧
      encList encOut ((List.range p.2).map fun i ↦ f (p.1, i)) = M.output (W_of p) T ∧
      (∀ t ≤ T, (encRSt (M.run (W_of p) t)).length ≤ stateBound p.1 p.2) := by
    rcases p with ⟨a, m⟩
    obtain ⟨hP0Run, hP0NH, hP0Out⟩ := hPhase0End a m
    have hP0Space : ∀ t ≤ (encIn a).length + 1,
        (encRSt (M.runFrom (W_of (a, m)) M.init t)).length ≤ stateBound a m := fun t ht ↦ by
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [(hPhase0 a m t (Nat.lt_succ_iff.mp hlt)).1]
        exact hEncRStBound a m (by omega) (by rw [hW_len]; dsimp [L_of]; omega)
          (Nat.zero_le _) (Nat.zero_le _) (hInitCfgLe a m)
      · rw [hP0Run]
        exact hEncRStBound a m (by omega) (by rw [hW_len]; omega)
          (Nat.zero_le _) (Nat.zero_le _) (hInitCfgLe a m)
    rcases Nat.eq_zero_or_pos m with rfl | hmPos
    · have hread1 : M.read (W_of (a, 0)) (1, L_of a, 0, 0, Universal.init d) = none := by
        simp only [M, QueryMachine.read, rangeQM, Nat.one_ne_zero, ↓reduceIte]
        exact List.getElem?_eq_none (by rw [hW_len])
      let T := (encIn a).length + 1 + 1
      have hRunT : M.run (W_of (a, 0)) T = (3, L_of a, 0, 0, Universal.init d) := by
        change M.runFrom (W_of (a, 0)) M.init T = _
        rw [QueryMachine.runFrom_add, hP0Run, QueryMachine.runFrom_succ, QueryMachine.runFrom_zero,
          QueryMachine.step, hread1]; rfl
      have hNHT : ∀ t < T, M.halted (M.run (W_of (a, 0)) t) = false := fun t ht ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact hP0NH t hlt
        · change M.halted (M.runFrom (W_of (a, 0)) M.init ((encIn a).length + 1)) = false
          rw [hP0Run]; rfl
      refine ⟨T, by rw [hRunT]; rfl, hNHT, ?_, fun t ht ↦ ?_⟩
      · rw [M.output_eq_of_not_halted _ hNHT]
        change [] = ((List.range T).map fun i ↦ M.emit (M.runFrom (W_of (a, 0)) M.init i,
          M.read (W_of (a, 0)) (M.runFrom (W_of (a, 0)) M.init i))).flatten ++
          M.finish (M.run (W_of (a, 0)) T)
        rw [runFrom_output_add M (W_of (a, 0)) M.init ((encIn a).length + 1) 1, hP0Out, hP0Run]
        rfl
      · rcases lt_or_eq_of_le ht with hlt | rfl
        · exact hP0Space t (Nat.lt_succ_iff.mp hlt)
        · rw [hRunT]
          exact hEncRStBound a 0 le_rfl (by rw [hW_len]) (Nat.zero_le _) (Nat.zero_le _)
            (hInitCfgLe a 0)
    · obtain ⟨hP1Run, hP1NH, hP1Out⟩ := hPhase1 a m m le_rfl
      have hread1 : M.read (W_of (a, m)) (1, L_of a, m, 0, Universal.init d) = none := by
        simp only [M, QueryMachine.read, rangeQM, Nat.one_ne_zero, ↓reduceIte]
        exact List.getElem?_eq_none (by rw [hW_len])
      have hP1EndRun : M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) (m + 1) =
          (2, L_of a, m, 0, Universal.init d) := by
        rw [QueryMachine.runFrom_succ, hP1Run, QueryMachine.step, hread1]
        simp [M, rangeQM, hmPos.ne']
      have hP1EndNH : ∀ t < m + 1,
          M.halted (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t) = false :=
        fun t ht ↦ by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
          · exact hP1NH t hlt
          · rw [hP1Run]; rfl
      have hP1EndOut : ((List.range (m + 1)).map fun t ↦
          M.emit (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t,
            M.read (W_of (a, m))
              (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t))).flatten = [] := by
        rw [List.range_succ, List.map_append, List.flatten_append, hP1Out, List.map_singleton,
          List.flatten_singleton, hP1Run]; rfl
      have hP1EndSpace : ∀ t ≤ m + 1,
          (encRSt (M.runFrom (W_of (a, m)) (1, L_of a, 0, 0, Universal.init d) t)).length ≤
            stateBound a m := fun t ht ↦ by
        rcases lt_or_eq_of_le ht with hlt | rfl
        · rw [(hPhase1 a m t (Nat.lt_succ_iff.mp hlt)).1]
          exact hEncRStBound a m (by omega) (by rw [hW_len]; omega)
            (by rw [hW_len]; omega) (Nat.zero_le _) (hInitCfgLe a m)
        · rw [hP1EndRun]
          exact hEncRStBound a m (by omega) (by rw [hW_len]; omega)
            (by rw [hW_len]; omega) (Nat.zero_le _) (hInitCfgLe a m)
      have hLoop : ∀ k ≤ m, ∃ Tk : ℕ,
          M.runFrom (W_of (a, m)) (2, L_of a, m, 0, Universal.init d) Tk =
            (if k = 0 ∨ k < m then 2 else 3, L_of a, m, k, Universal.init d) ∧
          (∀ t < Tk,
            M.halted (M.runFrom (W_of (a, m)) (2, L_of a, m, 0, Universal.init d) t) = false) ∧
          ((List.range Tk).map fun t ↦
            M.emit (M.runFrom (W_of (a, m)) (2, L_of a, m, 0, Universal.init d) t,
              M.read (W_of (a, m))
                (M.runFrom (W_of (a, m)) (2, L_of a, m, 0, Universal.init d) t))).flatten =
            encList encOut ((List.range k).map fun i ↦ f (a, i)) ∧
          (∀ t ≤ Tk,
            (encRSt (M.runFrom (W_of (a, m)) (2, L_of a, m, 0, Universal.init d) t)).length ≤
              stateBound a m) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨0, by simp, fun _ h ↦ absurd h (by omega), rfl, fun t ht ↦ ?_⟩
          obtain rfl : t = 0 := by omega
          exact hEncRStBound a m (by omega) (by rw [hW_len]; omega)
            (by rw [hW_len]; omega) (Nat.zero_le _) (hInitCfgLe a m)
        | succ k ih =>
          obtain ⟨Tk, hTkRun, hTkNH, hTkOut, hTkSpace⟩ := ih (by omega)
          have hkm : k < m := by omega
          have hIfEq : (if k = 0 ∨ k < m then 2 else 3) = 2 := by simp [hkm]
          rw [hIfEq] at hTkRun
          obtain ⟨hRSim, hREnd, hRNH, hROut⟩ := hRound a m k hkm
          refine ⟨Tk + (uf (a, k) + 1), ?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
          · rw [QueryMachine.runFrom_add, hTkRun, hREnd]
            simp
          · rcases lt_or_ge t Tk with hlt | hge
            · exact hTkNH t hlt
            · rw [show t = Tk + (t - Tk) by omega, QueryMachine.runFrom_add, hTkRun]
              exact hRNH (t - Tk) (by omega)
          · rw [runFrom_output_add M (W_of (a, m)) _ Tk (uf (a, k) + 1), hTkOut, hTkRun, hROut,
              List.range_succ, List.map_append, List.map_singleton, encList_append, encList_cons,
              encList_nil, List.append_nil]
          · rcases le_or_gt t Tk with hle | hgt
            · exact hTkSpace t hle
            · rw [show t = Tk + (t - Tk) by omega, QueryMachine.runFrom_add, hTkRun]
              rcases lt_or_eq_of_le (show t - Tk ≤ uf (a, k) + 1 by omega) with hlt | heq
              · rw [hRSim (t - Tk) (Nat.lt_succ_iff.mp hlt)]
                exact hEncRStBound a m (by omega) (by rw [hW_len]; omega)
                  (by rw [hW_len]; omega) (by rw [hW_len]; omega)
                  (hCfgBound a m k hkm.le (t - Tk))
              · rw [heq, hREnd]
                exact hEncRStBound a m (by split_ifs <;> omega) (by rw [hW_len]; omega)
                  (by rw [hW_len]; omega) (by rw [hW_len]; omega) (hInitCfgLe a m)
      obtain ⟨Tm, hTmRun, hTmNH, hTmOut, hTmSpace⟩ := hLoop m le_rfl
      rw [show (if m = 0 ∨ m < m then 2 else 3) = 3 by simp [hmPos.ne']] at hTmRun
      let T0 := (encIn a).length + 1; let T1 := m + 1; let T := T0 + T1 + Tm
      have hPre01Run : M.runFrom (W_of (a, m)) M.init (T0 + T1) =
          (2, L_of a, m, 0, Universal.init d) := by
        rw [QueryMachine.runFrom_add, hP0Run, hP1EndRun]
      have hPre01NH : ∀ t < T0 + T1, M.halted (M.runFrom (W_of (a, m)) M.init t) = false :=
        fun t ht ↦ by
          rcases lt_or_ge t T0 with hlt | hge
          · exact hP0NH t hlt
          · rw [show t = T0 + (t - T0) by omega, QueryMachine.runFrom_add, hP0Run]
            exact hP1EndNH (t - T0) (by omega)
      have hPre01Out : ((List.range (T0 + T1)).map fun t ↦
          M.emit (M.runFrom (W_of (a, m)) M.init t,
            M.read (W_of (a, m)) (M.runFrom (W_of (a, m)) M.init t))).flatten = [] := by
        rw [runFrom_output_add M (W_of (a, m)) M.init T0 T1, hP0Out, hP0Run, hP1EndOut]; rfl
      have hRunTotal : M.run (W_of (a, m)) T = (3, L_of a, m, m, Universal.init d) := by
        change M.runFrom (W_of (a, m)) M.init (T0 + T1 + Tm) = _
        rw [QueryMachine.runFrom_add, hPre01Run, hTmRun]
      have hNHTotal : ∀ t < T, M.halted (M.run (W_of (a, m)) t) = false := fun t ht ↦ by
        rcases lt_or_ge t (T0 + T1) with hlt | hge
        · exact hPre01NH t hlt
        · change M.halted (M.runFrom (W_of (a, m)) M.init t) = false
          rw [show t = (T0 + T1) + (t - (T0 + T1)) by omega, QueryMachine.runFrom_add, hPre01Run]
          exact hTmNH _ (by omega)
      refine ⟨T, by rw [hRunTotal]; rfl, hNHTotal, ?_, fun t ht ↦ ?_⟩
      · rw [M.output_eq_of_not_halted _ hNHTotal]
        change _ = ((List.range ((T0 + T1) + Tm)).map fun i ↦
          M.emit (M.runFrom (W_of (a, m)) M.init i,
            M.read (W_of (a, m)) (M.runFrom (W_of (a, m)) M.init i))).flatten ++
          M.finish (M.run (W_of (a, m)) T)
        rw [runFrom_output_add M (W_of (a, m)) M.init (T0 + T1) Tm, hPre01Out, hPre01Run, hTmOut]
        simp [M, rangeQM]
      · change (encRSt (M.runFrom (W_of (a, m)) M.init t)).length ≤ stateBound a m
        rcases le_or_gt t T0 with hle0 | hgt0
        · exact hP0Space t hle0
        · rcases le_or_gt t (T0 + T1) with hle1 | hgt1
          · rw [show t = T0 + (t - T0) by omega, QueryMachine.runFrom_add, hP0Run]
            exact hP1EndSpace (t - T0) (by omega)
          · rw [show t = (T0 + T1) + (t - (T0 + T1)) by omega, QueryMachine.runFrom_add, hPre01Run]
            exact hTmSpace (t - (T0 + T1)) (by omega)
  choose time hhalt hpre hout hspace using hAllRuns
  exact M.computableInLogSpace
    (rangeQM_query_inSpace d) (rangeQM_next_inSpace d) (rangeQM_emit_inSpace d)
    (rangeQM_halted_inSpace d) (ComputableInSpace.budget_const [])
    time hhalt hpre hout ⟨64 + 16 * K_cfg, fun p t ht ↦ hspace p t ht⟩

/-- Composed unbounded-range batch evaluation in logarithmic space. -/
theorem computableInLogSpace_map_range' {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {r : α → ℕ} {f : α × ℕ → β}
    (hr : ComputableInLogSpace r encIn encUnary)
    (hf : ComputableInLogSpace f (encPair encIn encUnary) encOut) :
    ComputableInLogSpace (fun a : α ↦ (List.range (r a)).map fun i ↦ f (a, i))
      encIn (encList encOut) :=
  (computableInLogSpace_map_range hf).comp (ComputableInLogSpace.pair .id hr)

private def flattenFramedT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [])
    | true, b => (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma flattenFramedT_run_frame (w rest : List Bool) :
    flattenFramedT.run false (frame w ++ rest) = w ++ flattenFramedT.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [frame_cons, Transducer.run_cons, flattenFramedT] using ih

private lemma computableInLogSpace_listFlattenBits :
    ComputableInLogSpace List.flatten (encList encBits) encBits :=
  flattenFramedT.computableInLogSpace fun xss ↦ by
    induction xss with
    | nil => rfl
    | cons xs xss ih =>
      change xs ++ xss.flatten = flattenFramedT.run false (frame xs ++ encList encBits xss)
      rw [flattenFramedT_run_frame]
      exact congrArg (xs ++ ·) ih

private lemma computableInLogSpace_unframeBoolList :
    ComputableInLogSpace (fun bs : List Bool ↦ bs) (encList encBool) encBits :=
  flattenFramedT.computableInLogSpace fun bs ↦ by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change b :: bs = flattenFramedT.run false (frame [b] ++ encList encBool bs)
      rw [flattenFramedT_run_frame]
      exact congrArg (b :: ·) ih

/-- Unbounded-range Boolean batch evaluation into a raw bit word in logarithmic space. -/
theorem computableInLogSpace_mapToBits_range {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {f : α × ℕ → Bool}
    (hr : ComputableInLogSpace r encIn encUnary)
    (hf : ComputableInLogSpace f (encPair encIn encUnary) encBool) :
    ComputableInLogSpace (fun a : α ↦ (List.range (r a)).map fun i ↦ f (a, i))
      encIn encBits :=
  computableInLogSpace_unframeBoolList.comp (computableInLogSpace_map_range' hr hf)

/-- Parameterized list mapping in logarithmic space. -/
theorem computableInLogSpace_listMap {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {l : α → List β} {f : α × β → γ}
    (hl : ComputableInLogSpace l encIn (encList encB))
    (hf : ComputableInLogSpace f (encPair encIn encB) encOut) :
    ComputableInLogSpace (fun a : α ↦ (l a).map fun b ↦ f (a, b))
      encIn (encList encOut) := by
  let isNil : α → Bool := fun a ↦ (encList encB (l a)).isEmpty
  have hisNil : ComputableInLogSpace isNil encIn encBool :=
    (ComputableInLogSpace.of_isEmpty (encIn := encList encB) (f :=
      fun xs ↦ (encList encB xs).isEmpty)
      fun _ ↦ rfl).comp hl
  let NonNil := {a : α // isNil a = false}
  let encNonNil : NonNil ↪ List Bool := (Function.Embedding.subtype _).trans encIn
  have hNonempty : ∀ x : NonNil, l x.1 ≠ [] := fun ⟨a, ha⟩ hEq ↦ by
    simp [isNil, hEq] at ha
  let headOf : NonNil → β := fun x ↦
    match h : l x.1 with
    | b :: _ => b
    | [] => absurd h (hNonempty x)
  have hHead : ComputableInLogSpace headOf encNonNil encB :=
    (ComputableInLogSpace.of_unframe (encIn := encList encB) (encOut := encBits)
      (f := fun xs ↦ unframe (encList encB xs)) fun _ ↦ rfl).comp (hl.restrict _) |>.congr
      fun x ↦ by
        dsimp only [headOf, Function.comp_apply]
        split
        · rename_i b bs hEq
          simp [hEq]
        · rename_i hEq
          exact absurd hEq (hNonempty x)
  let elemAt : NonNil × ℕ → β := fun p ↦ ((l p.1.1)[p.2]?).getD (headOf p.1)
  have hOpt : ComputableInLogSpace (fun p : NonNil × ℕ ↦ (l p.1.1)[p.2]?)
      (encPair encNonNil encUnary) (encOption encB) :=
    ComputableInLogSpace.getElem?'
      ((hl.restrict _).comp (ComputableInLogSpace.fst encNonNil encUnary))
      (ComputableInLogSpace.snd encNonNil encUnary)
  have hOptEmpty : ComputableInLogSpace
      (fun p : NonNil × ℕ ↦ (encOption encB (l p.1.1)[p.2]?).isEmpty)
      (encPair encNonNil encUnary) encBool :=
    (ComputableInLogSpace.of_isEmpty (encIn := encOption encB)
      (f := fun o ↦ (encOption encB o).isEmpty) fun _ ↦ rfl).comp hOpt
  have hElemAt : ComputableInLogSpace elemAt (encPair encNonNil encUnary) encB := by
    refine (ComputableInLogSpace.ite_subtype (f := headOf ∘ Prod.fst) (g := elemAt) hOptEmpty
      ((hHead.comp (ComputableInLogSpace.fst encNonNil encUnary)).restrict _)
      (((ComputableInLogSpace.of_tail (encIn := encOption encB) (encOut := encBits)
        (f := fun o ↦ (encOption encB o).tail) fun _ ↦ rfl).comp (hOpt.restrict _)).congr
        fun ⟨p, hp⟩ ↦ ?_)).congr_fun fun p ↦ ?_
    · cases h : (l p.1.1)[p.2]? with
      | none => rw [h] at hp; simp at hp
      | some b => simp [h, elemAt]
    · cases h : (l p.1.1)[p.2]? <;> simp [h, elemAt]
  have hLen : ComputableInLogSpace (fun x : NonNil ↦ (l x.1).length) encNonNil encUnary :=
    ComputableInLogSpace.listLength.comp (hl.restrict _)
  have hCall : ComputableInLogSpace (fun p : NonNil × ℕ ↦ f (p.1.1, elemAt p))
      (encPair encNonNil encUnary) encOut :=
    hf.comp (ComputableInLogSpace.pair
      ((ComputableInLogSpace.of_eq (f := Subtype.val) fun _ ↦ rfl).comp
        (ComputableInLogSpace.fst encNonNil encUnary))
      hElemAt)
  have hBranchNonNil : ComputableInLogSpace
      (fun x : NonNil ↦ (l x.1).map fun b ↦ f (x.1, b)) encNonNil (encList encOut) :=
    (computableInLogSpace_map_range' hLen hCall).congr_fun fun x ↦ by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      have hi : i < (l x.1).length := by simpa using h1
      simp [elemAt, List.getElem?_eq_getElem hi]
  refine (ComputableInLogSpace.ite_subtype (f := fun _ : α ↦ ([] : List γ))
    (g := fun a : α ↦ (l a).map fun b ↦ f (a, b)) hisNil
    ((ComputableInLogSpace.const ([] : List γ)).restrict _)
    hBranchNonNil).congr_fun fun a ↦ ?_
  by_cases h : isNil a = true
  · have hEq : l a = [] := by
      cases hla : l a
      · rfl
      · simp [isNil, hla] at h
    simp [h, hEq]
  · simp [Bool.eq_false_iff.mpr h]

end RangeMap

/-! ### 2. Undirected Odd Factor is in `L` -/

section OddFactorUGraph

/-- The undirected odd-factor problem: graph instances whose simple graph admits a spanning
odd-degree subgraph. -/
def OddFactorUGraph : Set Cslib.Complexity.UGraphInstance :=
  {G | PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph G.graph}

private def ugraphHeaderT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (false, [true])
    | false, false => (true, [])
    | true, _ => (true, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma ugraphHeaderT_run_true (w : List Bool) :
    ugraphHeaderT.run true w = [] := by
  induction w with
  | nil => rfl
  | cons _ w ih => simpa [Transducer.run_cons, ugraphHeaderT] using ih

private lemma ugraphHeaderT_run_replicate (n : ℕ) (rest : List Bool) :
    ugraphHeaderT.run false (List.replicate n true ++ false :: rest) =
      List.replicate n true := by
  induction n with
  | zero =>
    rw [List.replicate_zero, List.nil_append, Transducer.run_cons]
    exact ugraphHeaderT_run_true rest
  | succ n ih =>
    simpa [List.replicate_succ, Transducer.run_cons, ugraphHeaderT] using ih

private lemma computableInLogSpace_ugraphN :
    ComputableInLogSpace Cslib.Complexity.UGraphInstance.n
      Cslib.Complexity.encUGraph encUnary :=
  ugraphHeaderT.computableInLogSpace fun G ↦
    (ugraphHeaderT_run_replicate G.n (Cslib.Complexity.adjacencyMatrix G.adj)).symm

private lemma computableInLogSpace_unarySub :
    ComputableInLogSpace (fun p : ℕ × ℕ ↦ p.1 - p.2) (encPair encUnary encUnary) encUnary :=
  (ComputableInLogSpace.bitsDrop.comp
    (ComputableInLogSpace.pair
      ((ComputableInLogSpace.of_eq (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl).comp
        (ComputableInLogSpace.fst encUnary encUnary))
      (ComputableInLogSpace.snd encUnary encUnary))).congr
    fun ⟨a, b⟩ ↦ by simp [List.drop_replicate]

private lemma computableInLogSpace_unaryLt :
    ComputableInLogSpace (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encUnary encUnary) encBool := by
  have hSub := computableInLogSpace_unarySub.comp
    (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encUnary)
      (ComputableInLogSpace.fst encUnary encUnary))
  have hEmp := (ComputableInLogSpace.of_isEmpty (encIn := encUnary)
    (f := fun n ↦ (encUnary n).isEmpty) fun _ ↦ rfl).comp hSub
  refine ((ComputableInLogSpace.of_finite (encIn := encBool) fun b : Bool ↦ !b).comp hEmp).congr_fun
    fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (encUnary (b - a)).isEmpty = decide (b ≤ a) by simp [Nat.sub_eq_zero_iff_le]]
  by_cases h : a < b
  · have hle : ¬ b ≤ a := by omega
    simp [h, hle]
  · have hle : b ≤ a := by omega
    simp [h, hle]

private def ustconAt (p : (Cslib.Complexity.UGraphInstance × ℕ) × ℕ) :
    Cslib.Complexity.USTCONInstance :=
  if h : p.1.2 < p.1.1.n ∧ p.2 < p.1.1.n then
    ⟨p.1.1.n, p.1.1.adj, p.1.1.symm, p.1.1.loopless, ⟨p.1.2, h.1⟩, ⟨p.2, h.2⟩⟩
  else
    Cslib.Complexity.USTCONInstance.emptyTwo

private lemma computableInLogSpace_ustconAt :
    ComputableInLogSpace ustconAt
      (encPair (encPair Cslib.Complexity.encUGraph encUnary) encUnary)
      Cslib.Complexity.encUSTCON := by
  let encIn3 := encPair (encPair Cslib.Complexity.encUGraph encUnary) encUnary
  have hGS := ComputableInLogSpace.fst (encPair Cslib.Complexity.encUGraph encUnary) encUnary
  have hG := (ComputableInLogSpace.fst Cslib.Complexity.encUGraph encUnary).comp hGS
  have hs := (ComputableInLogSpace.snd Cslib.Complexity.encUGraph encUnary).comp hGS
  have ht := ComputableInLogSpace.snd (encPair Cslib.Complexity.encUGraph encUnary) encUnary
  have hn := computableInLogSpace_ugraphN.comp hG
  have hCond : ComputableInLogSpace (fun p ↦ decide (p.1.2 < p.1.1.n ∧ p.2 < p.1.1.n))
      encIn3 encBool :=
    (ComputableInLogSpace.bool_and
      (computableInLogSpace_unaryLt.comp (ComputableInLogSpace.pair hs hn))
      (computableInLogSpace_unaryLt.comp (ComputableInLogSpace.pair ht hn))).congr_fun
      fun p ↦ by simp [Bool.decide_and]
  have hn1 : ComputableInLogSpace (fun p ↦ p.1.1.n + 1) encIn3 encUnary :=
    ComputableInLogSpace.unaryAdd hn (ComputableInLogSpace.const 1)
  have hMat : ComputableInLogSpace (fun p ↦ (Cslib.Complexity.encUGraph p.1.1).drop (p.1.1.n + 1))
      encIn3 encBits :=
    ComputableInLogSpace.bitsDrop' (ComputableInLogSpace.encoding_comp hG) hn1
  let unaryBits {f : ((Cslib.Complexity.UGraphInstance × ℕ) × ℕ) → ℕ}
      (hf : ComputableInLogSpace f encIn3 encUnary) :
      ComputableInLogSpace (fun p ↦ List.replicate (f p) true) encIn3 encBits :=
    (ComputableInLogSpace.of_eq (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl).comp hf
  have hF : ComputableInLogSpace (fun _ ↦ [false]) encIn3 encBits :=
    ComputableInLogSpace.const [false]
  have hRaw := ComputableInLogSpace.bitsAppend (unaryBits hn)
    (ComputableInLogSpace.bitsAppend hF
      (ComputableInLogSpace.bitsAppend (unaryBits hs)
        (ComputableInLogSpace.bitsAppend hF
          (ComputableInLogSpace.bitsAppend (unaryBits ht)
            (ComputableInLogSpace.bitsAppend hF hMat)))))
  refine (ComputableInLogSpace.ite_subtype (f := ustconAt)
    (g := fun _ ↦ Cslib.Complexity.USTCONInstance.emptyTwo) hCond
    ((hRaw.restrict _).congr fun ⟨p, hp⟩ ↦ ?_)
    ((ComputableInLogSpace.const Cslib.Complexity.USTCONInstance.emptyTwo).restrict _)).congr_fun
    fun p ↦ ?_
  · have hlt : p.1.2 < p.1.1.n ∧ p.2 < p.1.1.n := of_decide_eq_true hp
    have hDrop : (Cslib.Complexity.encUGraph p.1.1).drop (p.1.1.n + 1) =
        Cslib.Complexity.adjacencyMatrix p.1.1.adj := by
      let m := Cslib.Complexity.adjacencyMatrix p.1.1.adj
      change (List.replicate p.1.1.n true ++ false :: m).drop (p.1.1.n + 1) = m
      rw [show List.replicate p.1.1.n true ++ false :: m =
        (List.replicate p.1.1.n true ++ [false]) ++ m by simp,
        List.drop_append_of_le_length (by simp)]; simp
    simp only [Function.comp_apply, ustconAt, hlt, hDrop]; rfl
  · by_cases hlt : p.1.2 < p.1.1.n ∧ p.2 < p.1.1.n <;> simp [ustconAt, hlt]

private lemma foldl_bne_eq_false_iff_even_count_true (bs : List Bool) :
    bs.foldl bne false = false ↔ Even (bs.count true) := by
  suffices ∀ init : Bool,
      (bs.foldl bne init = false) ↔ (init = false ↔ Even (bs.count true)) by
    simpa using this false
  induction bs with
  | nil => intro init; cases init <;> simp
  | cons b bs ih =>
    intro init
    cases b <;> cases init <;>
      simp [List.foldl_cons, ih, Nat.even_add_one]

/-- **Undirected Odd Factor is in `L`**: deciding whether an undirected graph admits a spanning
odd-degree subgraph is in deterministic logarithmic space. -/
theorem oddFactorUGraph_mem_L :
    OddFactorUGraph ∈ Cslib.Complexity.L Cslib.Complexity.encUGraph := by
  classical
  have hSpec : ∀ G : Cslib.Complexity.UGraphInstance,
      PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph G.graph ↔
        (((List.range G.n).map fun s ↦
            !(((List.range G.n).map fun t ↦
                decide (ustconAt ((G, s), t) ∈ Cslib.Complexity.USTCON)).foldl bne false)).all id) =
          true := fun G ↦ by
    rw [PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_card_filter_connectedComponent]
    simp only [List.all_eq_true, List.mem_map, List.mem_range, id_eq, Bool.not_eq_true',
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        foldl_bne_eq_false_iff_even_count_true]
    have hCountEq : ∀ (s : ℕ) (hs : s < G.n),
        ((List.range G.n).map fun t ↦
            decide (ustconAt ((G, s), t) ∈ Cslib.Complexity.USTCON)).count true =
          (Finset.univ.filter fun v : Fin G.n ↦
            G.graph.connectedComponentMk v = G.graph.connectedComponentMk ⟨s, hs⟩).card := by
      intro s hs
      have hRange : List.range G.n = (List.finRange G.n).map Fin.val :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [hRange, List.map_map, List.count_eq_countP, List.countP_map]
      have hEqP : ((fun x : Fin G.n ↦
            decide (ustconAt ((G, s), x.val) ∈ Cslib.Complexity.USTCON) == true)) =
          fun x : Fin G.n ↦
            decide (G.graph.connectedComponentMk x = G.graph.connectedComponentMk ⟨s, hs⟩) := by
        funext x; apply Bool.eq_iff_iff.mpr; have hx : x.val < G.n := x.isLt
        simp only [beq_iff_eq, decide_eq_true_eq, ustconAt, hs, hx, and_self, ↓reduceDIte,
          Cslib.Complexity.USTCON, Set.mem_ofPred_eq, _root_.SimpleGraph.ConnectedComponent.eq]
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      rw [List.countP_eq_length_filter]; simp only [Function.comp_def]
      rw [hEqP, ← List.toFinset_card_of_nodup ((List.nodup_finRange G.n).filter _)]
      congr 1; ext x; simp
    refine ⟨fun hEven s hs ↦ ?_, fun hAll C ↦ ?_⟩
    · rw [hCountEq s hs]; convert hEven (G.graph.connectedComponentMk ⟨s, hs⟩)
    · obtain ⟨v, rfl⟩ := C.exists_rep
      have hv := hAll v.val v.isLt; rw [hCountEq v.val v.isLt, Fin.eta] at hv; exact hv
  have hReach := Cslib.USTCON.computableInLogSpace_decide.comp computableInLogSpace_ustconAt
  have hInnerBits := computableInLogSpace_mapToBits_range
    (computableInLogSpace_ugraphN.comp
      (ComputableInLogSpace.fst Cslib.Complexity.encUGraph encUnary)) hReach
  have hEvenAt :=
    (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) fun b : Bool ↦ !b).comp
      ((ComputableInLogSpace.bitsFoldl bne false).comp hInnerBits)
  have hOuterBits := computableInLogSpace_mapToBits_range computableInLogSpace_ugraphN hEvenAt
  exact ⟨_, (ComputableInLogSpace.bitsAll id).comp hOuterBits, hSpec⟩

end OddFactorUGraph

/-! ### 3. Bipartite Matrix Graphs and Bipartite Odd-Factor Language in `L` -/

section BipartiteOddFactor

/-- The bipartite simple graph on `Fin n ⊕ Fin n` induced by a Boolean matrix
`g : Fin n × Fin n → Bool`. -/
def bipartiteMatrixGraph {n : ℕ} (g : Fin n × Fin n → Bool) :
    _root_.SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl i, .inr j => g (i, j) = true
    | .inr j, .inl i => g (i, j) = true
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with k | l <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> exact h⟩

/-- Left-to-right adjacency in `bipartiteMatrixGraph g`. -/
@[simp]
theorem bipartiteMatrixGraph_adj_inl_inr {n : ℕ} (g : Fin n × Fin n → Bool) (i j : Fin n) :
    (bipartiteMatrixGraph g).Adj (.inl i) (.inr j) ↔ g (i, j) = true := by
  simp [bipartiteMatrixGraph]

/-- Right-to-left adjacency in `bipartiteMatrixGraph g`. -/
@[simp]
theorem bipartiteMatrixGraph_adj_inr_inl {n : ℕ} (g : Fin n × Fin n → Bool) (j i : Fin n) :
    (bipartiteMatrixGraph g).Adj (.inr j) (.inl i) ↔ g (i, j) = true := by
  simp [bipartiteMatrixGraph]

/-- Left-part vertices are non-adjacent in `bipartiteMatrixGraph g`. -/
@[simp]
theorem not_bipartiteMatrixGraph_adj_inl_inl {n : ℕ} (g : Fin n × Fin n → Bool) (i k : Fin n) :
    ¬ (bipartiteMatrixGraph g).Adj (.inl i) (.inl k) := by
  simp [bipartiteMatrixGraph]

/-- Right-part vertices are non-adjacent in `bipartiteMatrixGraph g`. -/
@[simp]
theorem not_bipartiteMatrixGraph_adj_inr_inr {n : ℕ} (g : Fin n × Fin n → Bool) (j l : Fin n) :
    ¬ (bipartiteMatrixGraph g).Adj (.inr j) (.inr l) := by
  simp [bipartiteMatrixGraph]

/-- Pointwise monotonicity of `bipartiteMatrixGraph`. -/
theorem bipartiteMatrixGraph_mono {n : ℕ} {g₁ g₂ : Fin n × Fin n → Bool} (h : g₁ ≤ g₂) :
    bipartiteMatrixGraph g₁ ≤ bipartiteMatrixGraph g₂ := by
  intro u v hadj
  rcases u with i | j <;> rcases v with k | l <;> try exact False.elim hadj
  · exact Bool.eq_true_of_true_le (hadj ▸ h (i, l))
  · exact Bool.eq_true_of_true_le (hadj ▸ h (k, j))

/-- Slice family for bipartite odd factor: outputs `true` iff `M = n^2` (`(Nat.sqrt M)^2 = M`) and
the `Nat.sqrt M × Nat.sqrt M` bipartite graph encoded by `x` admits a spanning odd-degree subgraph
(`false` on non-square input lengths). -/
noncomputable def bipartiteOddFactorSlice (M : ℕ) (x : Cslib.BitString M) : Bool :=
  if h : Nat.sqrt M * Nat.sqrt M = M then
    by classical exact decide (PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
      (bipartiteMatrixGraph fun e : Fin (Nat.sqrt M) × Fin (Nat.sqrt M) ↦
        x (Fin.cast h (finProdFinEquiv e))))
  else false

private lemma hasOddFactor_cast_sq {m n : ℕ} (hm : m = n) (h : m * m = n * n)
    (x : Cslib.BitString (n * n)) :
    PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
      (bipartiteMatrixGraph fun e : Fin m × Fin m ↦ x (Fin.cast h (finProdFinEquiv e))) ↔
    PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
      (bipartiteMatrixGraph (Cslib.Circuits.BipartiteMatching.graph x)) := by
  subst hm
  rfl

/-- At square input lengths `M = n * n`, `bipartiteOddFactorSlice (n * n) x` decides whether
`bipartiteMatrixGraph (BipartiteMatching.graph x)` admits a spanning odd-degree subgraph. -/
theorem bipartiteOddFactorSlice_sq (n : ℕ) (x : Cslib.BitString (n * n)) :
    bipartiteOddFactorSlice (n * n) x =
      by classical exact decide (PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
        (bipartiteMatrixGraph (Cslib.Circuits.BipartiteMatching.graph x))) := by
  classical
  have hm : Nat.sqrt (n * n) = n := Nat.sqrt_eq n
  have hsq : Nat.sqrt (n * n) * Nat.sqrt (n * n) = n * n := by rw [hm]
  unfold bipartiteOddFactorSlice
  simp only [hsq, ↓reduceDIte]
  congr 1
  exact propext (hasOddFactor_cast_sq hm hsq x)

/-- Every slice of `bipartiteOddFactorSlice` is monotone. -/
theorem monotone_bipartiteOddFactorSlice (M : ℕ) : Monotone (bipartiteOddFactorSlice M) := by
  classical
  intro x y hxy
  unfold bipartiteOddFactorSlice
  split_ifs with hsq
  · by_cases hx : PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
        (bipartiteMatrixGraph fun e : Fin (Nat.sqrt M) × Fin (Nat.sqrt M) ↦
          x (Fin.cast hsq (finProdFinEquiv e)))
    · have hy : PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
          (bipartiteMatrixGraph fun e : Fin (Nat.sqrt M) × Fin (Nat.sqrt M) ↦
            y (Fin.cast hsq (finProdFinEquiv e))) :=
        hx.mono (bipartiteMatrixGraph_mono fun e ↦ hxy (Fin.cast hsq (finProdFinEquiv e)))
      simp [hx, hy]
    · simp [hx]
  · exact Bool.le_refl false

/-- The language over `{0, 1}^*` assembled from `bipartiteOddFactorSlice`. -/
noncomputable def bipartiteOddFactorLanguage : _root_.Language Bool :=
  _root_.Language.ofSlices bipartiteOddFactorSlice

/-- Length-`M` slice of `bipartiteOddFactorLanguage`. -/
@[simp]
theorem slice_bipartiteOddFactorLanguage (M : ℕ) :
    bipartiteOddFactorLanguage.slice M = bipartiteOddFactorSlice M := by
  rw [bipartiteOddFactorLanguage, _root_.Language.slice_ofSlices]

/-- Word membership in `bipartiteOddFactorLanguage`. -/
@[simp]
theorem mem_bipartiteOddFactorLanguage (w : List Bool) :
    w ∈ bipartiteOddFactorLanguage ↔
      bipartiteOddFactorSlice w.length (fun i ↦ w[i]) = true := by
  rw [bipartiteOddFactorLanguage, _root_.Language.mem_ofSlices]

private def emptyOneUGraph : Cslib.Complexity.UGraphInstance :=
  ⟨1, fun _ _ ↦ false, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

private lemma emptyOneUGraph_notMem_OddFactorUGraph : emptyOneUGraph ∉ OddFactorUGraph := by
  intro h
  rw [OddFactorUGraph, Set.mem_ofPred_eq,
    PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card] at h
  let v₀ : Fin emptyOneUGraph.n := ⟨0, by decide⟩
  have hSupp : (emptyOneUGraph.graph.connectedComponentMk v₀).supp = Set.univ := by
    ext ⟨x, hx⟩
    obtain rfl : x = 0 := by change x < 1 at hx; omega
    simp [v₀]
  have hEv := h (emptyOneUGraph.graph.connectedComponentMk v₀)
  rw [hSupp, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hEv
  exact absurd hEv (by decide)

private def bipEntry (w : List Bool) (n r c : ℕ) : Bool :=
  if r < n ∧ n ≤ c ∧ c < 2 * n then
    (w.drop ((c - n) + n * r)).headD false
  else if n ≤ r ∧ r < 2 * n ∧ c < n then
    (w.drop ((r - n) + n * c)).headD false
  else false

private def bipUGraphSq (w : List Bool) (n : ℕ) : Cslib.Complexity.UGraphInstance where
  n := 2 * n
  adj r c := bipEntry w n r.val c.val
  symm r c := by
    unfold bipEntry
    by_cases h1 : r.val < n ∧ n ≤ c.val ∧ c.val < 2 * n
    · have hn1 : ¬ (c.val < n ∧ n ≤ r.val ∧ r.val < 2 * n) := by omega
      simp only [h1, hn1, and_self, ↓reduceIte]
    · by_cases h2 : n ≤ r.val ∧ r.val < 2 * n ∧ c.val < n
      · simp only [h1, h2, and_self, ↓reduceIte]
      · have hn1 : ¬ (c.val < n ∧ n ≤ r.val ∧ r.val < 2 * n) := by omega
        have hn2 : ¬ (n ≤ c.val ∧ c.val < 2 * n ∧ r.val < n) := by omega
        simp only [h1, h2, hn1, hn2, ↓reduceIte]
  loopless r := by
    unfold bipEntry
    have hn1 : ¬ (r.val < n ∧ n ≤ r.val ∧ r.val < 2 * n) := by omega
    have hn2 : ¬ (n ≤ r.val ∧ r.val < 2 * n ∧ r.val < n) := by omega
    simp only [hn1, hn2, ↓reduceIte]

private def bipUGraphOfWord (w : List Bool) : Cslib.Complexity.UGraphInstance :=
  if Nat.sqrt w.length * Nat.sqrt w.length = w.length then
    bipUGraphSq w (Nat.sqrt w.length)
  else emptyOneUGraph

private lemma bipUGraphOfWord_mem_iff (w : List Bool) :
    bipUGraphOfWord w ∈ OddFactorUGraph ↔ w ∈ bipartiteOddFactorLanguage := by
  classical
  rw [bipartiteOddFactorLanguage, _root_.Language.mem_ofSlices]
  by_cases hsq : Nat.sqrt w.length * Nat.sqrt w.length = w.length
  · have hL : bipUGraphOfWord w ∈ OddFactorUGraph ↔
        PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph (bipUGraphOfWord w).graph := Iff.rfl
    have hR : bipartiteOddFactorSlice w.length (fun i ↦ w[i]) = true ↔
        PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
          (bipartiteMatrixGraph fun e : Fin (Nat.sqrt w.length) × Fin (Nat.sqrt w.length) ↦
            w[(Fin.cast hsq (finProdFinEquiv e)).val]) := by
      simp [bipartiteOddFactorSlice, hsq]
    rw [hL, hR]
    let n := Nat.sqrt w.length
    have hG : bipUGraphOfWord w = bipUGraphSq w n := by simp [bipUGraphOfWord, hsq, n]
    rw [hG]
    let eVert : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
      (finCongr (two_mul n)).trans finSumFinEquiv.symm
    have hIso : (bipUGraphSq w n).graph ≃g
        bipartiteMatrixGraph (fun e : Fin n × Fin n ↦
          w[(Fin.cast hsq (finProdFinEquiv e)).val]) := by
      refine ⟨eVert, fun {u v} ↦ ?_⟩
      have hu : u.val < 2 * n := u.isLt; have hv : v.val < 2 * n := v.isLt
      change (bipartiteMatrixGraph _).Adj (eVert ⟨u.val, hu⟩) (eVert ⟨v.val, hv⟩) ↔
        bipEntry w n u.val v.val = true
      have heVert : ∀ (k : ℕ) (hk : k < 2 * n),
          eVert ⟨k, hk⟩ = if hlt : k < n then .inl ⟨k, hlt⟩ else .inr ⟨k - n, by omega⟩ := by
        intro k hk; change finSumFinEquiv.symm (finCongr (two_mul n) ⟨k, hk⟩) = _
        by_cases hlt : k < n
        · simp only [hlt, ↓reduceDIte]
          rw [show finCongr (two_mul n) ⟨k, hk⟩ = Fin.castAdd n ⟨k, hlt⟩ from rfl,
            finSumFinEquiv_symm_apply_castAdd]
        · simp only [hlt, ↓reduceDIte]
          rw [show finCongr (two_mul n) ⟨k, hk⟩ = Fin.natAdd n ⟨k - n, by omega⟩ by
            ext; dsimp; omega, finSumFinEquiv_symm_apply_natAdd]
      rw [heVert u.val hu, heVert v.val hv]
      have hHeadDrop : ∀ (i j : Fin n), (w.drop (j.val + n * i.val)).headD false =
          w[(Fin.cast hsq (finProdFinEquiv (i, j))).val] := fun i j ↦ by
        have hIdx : (Fin.cast hsq (finProdFinEquiv (i, j))).val = j.val + n * i.val := by
          simp [finProdFinEquiv, n]
        have hLt : j.val + n * i.val < w.length :=
          hIdx ▸ (Fin.cast hsq (finProdFinEquiv (i, j))).isLt
        rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hLt,
          Option.getD_some]
        simp only [hIdx]
      by_cases huLt : u.val < n <;> by_cases hvLt : v.val < n
      · simp [huLt, hvLt, Nat.not_le.mpr huLt, Nat.not_le.mpr hvLt, bipartiteMatrixGraph, bipEntry]
      · have hvGe : n ≤ v.val := by omega
        simp only [huLt, hvLt, ↓reduceDIte, bipartiteMatrixGraph, bipEntry, hvGe, hv, and_self,
          ↓reduceIte]
        rw [hHeadDrop ⟨u.val, huLt⟩ ⟨v.val - n, by omega⟩]
      · have huGe : n ≤ u.val := by omega
        simp only [huLt, hvLt, ↓reduceDIte, bipartiteMatrixGraph, bipEntry, false_and,
          huGe, hu, and_self, ↓reduceIte]
        rw [hHeadDrop ⟨v.val, hvLt⟩ ⟨u.val - n, by omega⟩]
      · simp [huLt, hvLt, bipartiteMatrixGraph, bipEntry]
    exact PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph.iso_iff hIso
  · simp [bipUGraphOfWord, bipartiteOddFactorSlice, hsq, emptyOneUGraph_notMem_OddFactorUGraph]

private def bitsLenT : Transducer Bool Unit :=
  ⟨(), fun _ _ ↦ ((), [true]), fun _ ↦ [], by simp, by simp⟩

private lemma computableInLogSpace_bitsLength :
    ComputableInLogSpace List.length encBits encUnary :=
  bitsLenT.computableInLogSpace fun w ↦ by
    induction w with
    | nil => rfl
    | cons _ w ih => exact congrArg (true :: ·) ih

private def countTrueT : Transducer Bool Unit :=
  ⟨(), fun _ b ↦ ((), if b then [true] else []), fun _ ↦ [],
    fun _ b ↦ by cases b <;> simp, by simp⟩

private lemma countTrueT_run_map {α : Type} (l : List α) (p : α → Bool) :
    countTrueT.run () (l.map p) = List.replicate (l.filter (fun x ↦ p x)).length true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, Transducer.run_cons, List.filter_cons]
    cases p x
    · change countTrueT.run () (l.map p) = _; simp [ih]
    · change true :: countTrueT.run () (l.map p) = _; simp [ih, List.replicate_succ]

private lemma computableInLogSpace_unaryMul :
    ComputableInLogSpace (fun p : ℕ × ℕ ↦ p.1 * p.2) (encPair encUnary encUnary) encUnary := by
  have hList : ComputableInLogSpace
      (fun p : ℕ × ℕ ↦ (List.range p.1).map fun _ ↦ List.replicate p.2 true)
      (encPair encUnary encUnary) (encList encBits) :=
    computableInLogSpace_map_range' (ComputableInLogSpace.fst encUnary encUnary)
      (((ComputableInLogSpace.of_eq (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl).comp
        (ComputableInLogSpace.snd encUnary encUnary)).comp
        (ComputableInLogSpace.fst (encPair encUnary encUnary) encUnary))
  refine (computableInLogSpace_listFlattenBits.comp hList).congr fun ⟨a, b⟩ ↦ ?_
  change List.replicate (a * b) true = ((List.range a).map fun _ ↦ List.replicate b true).flatten
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ← ih, List.map_singleton,
      List.flatten_singleton, Nat.succ_mul, List.replicate_add]

private lemma filter_range_lt_eq (M m : ℕ) (hm : m ≤ M) :
    ((List.range M).filter fun k ↦ decide (k < m)).length = m := by
  induction M generalizing m with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; rfl
  | succ M ih =>
    rw [List.range_succ, List.filter_append]
    rcases lt_or_eq_of_le hm with hlt | rfl
    · simp [show ¬ M < m by omega, ih m (Nat.lt_succ_iff.mp hlt)]
    · rw [List.filter_eq_self.mpr fun k hk ↦ by have := List.mem_range.mp hk; simp; omega]; simp

private lemma computableInLogSpace_unarySqrt :
    ComputableInLogSpace Nat.sqrt encUnary encUnary := by
  have hLe : ComputableInLogSpace (fun p : ℕ × ℕ ↦ decide ((p.2 + 1) * (p.2 + 1) ≤ p.1))
      (encPair encUnary encUnary) encBool := by
    have hk1 := ComputableInLogSpace.unaryAdd (ComputableInLogSpace.snd encUnary encUnary)
      (ComputableInLogSpace.const 1)
    have hSq := computableInLogSpace_unaryMul.comp (ComputableInLogSpace.pair hk1 hk1)
    have hGt := computableInLogSpace_unaryLt.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encUnary) hSq)
    exact ((ComputableInLogSpace.of_finite (encIn := encBool) fun b : Bool ↦ !b).comp hGt).congr_fun
      fun ⟨M, k⟩ ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : (k + 1) * (k + 1) ≤ M <;>
          simp [h, show (M < (k + 1) * (k + 1)) ↔ ¬ (k + 1) * (k + 1) ≤ M by omega]
  have hBits := computableInLogSpace_mapToBits_range .id hLe
  have hCount : ComputableInLogSpace
      (fun bs : List Bool ↦ (bs.filter (· == true)).length) encBits encUnary :=
    countTrueT.computableInLogSpace fun bs ↦ by simpa using (countTrueT_run_map bs id).symm
  refine (hCount.comp hBits).congr_fun fun M ↦ ?_
  dsimp only [Function.comp_apply]; rw [List.filter_map, List.length_map]
  have hPred : ((· == true) ∘ fun k ↦ decide ((k + 1) * (k + 1) ≤ M)) =
      fun k ↦ decide (k < Nat.sqrt M) := by
    funext k; simp only [Function.comp_apply, beq_true, decide_eq_decide]
    exact Nat.le_sqrt.symm
  rw [hPred]; exact (filter_range_lt_eq M (Nat.sqrt M) (Nat.sqrt_le_self M)).symm

private lemma computableInLogSpace_bipUGraphOfWord :
    ComputableInLogSpace bipUGraphOfWord encBits Cslib.Complexity.encUGraph := by
  have hM := computableInLogSpace_bitsLength
  have hn := computableInLogSpace_unarySqrt.comp hM
  have hnSq := computableInLogSpace_unaryMul.comp (ComputableInLogSpace.pair hn hn)
  have hIsSq : ComputableInLogSpace
      (fun w : List Bool ↦ decide (Nat.sqrt w.length * Nat.sqrt w.length = w.length))
      encBits encBool := by
    have h1 := computableInLogSpace_unaryLt.comp (ComputableInLogSpace.pair hnSq hM)
    have h2 := computableInLogSpace_unaryLt.comp (ComputableInLogSpace.pair hM hnSq)
    exact (ComputableInLogSpace.bool_and
      ((ComputableInLogSpace.of_finite (encIn := encBool) fun b : Bool ↦ !b).comp h1)
      ((ComputableInLogSpace.of_finite (encIn := encBool) fun b : Bool ↦ !b).comp h2)).congr_fun
      fun w ↦ by
        by_cases h : Nat.sqrt w.length * Nat.sqrt w.length = w.length
        · simp [h]
        · rcases lt_or_gt_of_ne h with hlt | hgt
          · simp [h, hlt, show ¬ w.length < Nat.sqrt w.length * Nat.sqrt w.length by omega]
          · simp [h, hgt, show ¬ Nat.sqrt w.length * Nat.sqrt w.length < w.length by omega]
  have h2n : ComputableInLogSpace (fun w : List Bool ↦ 2 * Nat.sqrt w.length) encBits encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hn).congr_fun fun _ ↦ Nat.mul_comm 2 _
  let encRow := encPair encBits encUnary; let encCell := encPair encRow encUnary
  have hCellW := (ComputableInLogSpace.fst encBits encUnary).comp
    (ComputableInLogSpace.fst encRow encUnary)
  have hCellR := (ComputableInLogSpace.snd encBits encUnary).comp
    (ComputableInLogSpace.fst encRow encUnary)
  have hCellC := ComputableInLogSpace.snd encRow encUnary
  have hCellN := hn.comp hCellW; have hCell2N := h2n.comp hCellW
  let uLt {a b : ((List Bool × ℕ) × ℕ) → ℕ}
      (ha : ComputableInLogSpace a encCell encUnary)
      (hb : ComputableInLogSpace b encCell encUnary) :=
    computableInLogSpace_unaryLt.comp (ComputableInLogSpace.pair ha hb)
  let uGe {a b : ((List Bool × ℕ) × ℕ) → ℕ}
      (ha : ComputableInLogSpace a encCell encUnary)
      (hb : ComputableInLogSpace b encCell encUnary) :=
    (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) fun x : Bool ↦ !x).comp
      (uLt ha hb)
  have hCond1 := ComputableInLogSpace.bool_and (uLt hCellR hCellN)
    (ComputableInLogSpace.bool_and (uGe hCellC hCellN) (uLt hCellC hCell2N))
  have hCond2 := ComputableInLogSpace.bool_and (uGe hCellR hCellN)
    (ComputableInLogSpace.bool_and (uLt hCellR hCell2N) (uLt hCellC hCellN))
  have hIdx1 := ComputableInLogSpace.unaryAdd
    (computableInLogSpace_unarySub.comp (ComputableInLogSpace.pair hCellC hCellN))
    (computableInLogSpace_unaryMul.comp (ComputableInLogSpace.pair hCellN hCellR))
  have hIdx2 := ComputableInLogSpace.unaryAdd
    (computableInLogSpace_unarySub.comp (ComputableInLogSpace.pair hCellR hCellN))
    (computableInLogSpace_unaryMul.comp (ComputableInLogSpace.pair hCellN hCellC))
  have hRead1 := (ComputableInLogSpace.bitsHeadD false).comp
    (ComputableInLogSpace.bitsDrop' hCellW hIdx1)
  have hRead2 := (ComputableInLogSpace.bitsHeadD false).comp
    (ComputableInLogSpace.bitsDrop' hCellW hIdx2)
  have hEntry : ComputableInLogSpace
      (fun q : (List Bool × ℕ) × ℕ ↦ bipEntry q.1.1 (Nat.sqrt q.1.1.length) q.1.2 q.2)
      encCell encBool :=
    (ComputableInLogSpace.ite hCond1 hRead1
      (ComputableInLogSpace.ite hCond2 hRead2 (ComputableInLogSpace.const false))).congr_fun
      fun ⟨⟨w, r⟩, c⟩ ↦ by
        dsimp only [Function.comp_apply, bipEntry]
        have h1 : ((decide (r < w.length.sqrt) &&
            (!decide (c < w.length.sqrt) && decide (c < 2 * w.length.sqrt))) = true) ↔
            (r < w.length.sqrt ∧ w.length.sqrt ≤ c ∧ c < 2 * w.length.sqrt) := by simp
        have h2 : ((!decide (r < w.length.sqrt) &&
            (decide (r < 2 * w.length.sqrt) && decide (c < w.length.sqrt))) = true) ↔
            (w.length.sqrt ≤ r ∧ r < 2 * w.length.sqrt ∧ c < w.length.sqrt) := by simp
        simp only [h1, h2]
  have hRow := computableInLogSpace_mapToBits_range
    (h2n.comp (ComputableInLogSpace.fst encBits encUnary)) hEntry
  have hAllRows := computableInLogSpace_listFlattenBits.comp
    (computableInLogSpace_map_range' h2n hRow)
  have hSqRaw := ComputableInLogSpace.bitsAppend
    ((ComputableInLogSpace.of_eq (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl).comp h2n)
    (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [false]) hAllRows)
  refine (ComputableInLogSpace.ite_subtype (f := bipUGraphOfWord)
    (g := fun _ ↦ emptyOneUGraph) hIsSq
    ((hSqRaw.restrict _).congr fun ⟨w, hw⟩ ↦ ?_)
    ((ComputableInLogSpace.const emptyOneUGraph).restrict _)).congr_fun fun w ↦ ?_
  · have hsq : Nat.sqrt w.length * Nat.sqrt w.length = w.length := of_decide_eq_true hw
    simp only [Function.comp_apply, bipUGraphOfWord, hsq, ↓reduceIte, bipUGraphSq,
      Cslib.Complexity.encUGraph_apply,
      Cslib.Complexity.UGraphInstance.encode, Cslib.Complexity.UGraphInstance.toDigraph,
      Cslib.Complexity.DigraphInstance.encode]
    rw [Cslib.Complexity.adjacencyMatrix_eq_flatMap _
      (bipEntry w (Nat.sqrt w.length)) (fun _ _ ↦ rfl), List.flatMap_def]
    simp
  · by_cases hsq : Nat.sqrt w.length * Nat.sqrt w.length = w.length <;> simp [bipUGraphOfWord, hsq]

/-- **Bipartite Odd-Factor Language is in `L`**: the sliced bipartite odd-factor language belongs
to deterministic logarithmic space over raw bit strings. -/
theorem bipartiteOddFactorLanguage_mem_L :
    bipartiteOddFactorLanguage ∈ Cslib.Complexity.L encBits := by
  have hRed : Cslib.Complexity.LogSpaceReducible encBits Cslib.Complexity.encUGraph
      bipartiteOddFactorLanguage OddFactorUGraph :=
    ⟨bipUGraphOfWord, computableInLogSpace_bipUGraphOfWord,
      fun w ↦ (bipUGraphOfWord_mem_iff w).symm⟩
  exact hRed.mem_L oddFactorUGraph_mem_L

private lemma bipartiteOddFactorLanguage_sanity :
    [true] ∈ bipartiteOddFactorLanguage ∧ [false] ∉ bipartiteOddFactorLanguage := by
  classical
  refine ⟨?_, ?_⟩
  · rw [show ([true] : List Bool) = List.ofFn (fun _ : Fin (1 * 1) ↦ true) from rfl,
      bipartiteOddFactorLanguage, _root_.Language.ofFn_mem_ofSlices, bipartiteOddFactorSlice_sq 1,
      decide_eq_true_eq, PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff]
    refine ⟨⊤, fun _ ↦ Set.mem_univ _, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
    let G1 := bipartiteMatrixGraph
      (Cslib.Circuits.BipartiteMatching.graph fun _ : Fin (1 * 1) ↦ true)
    rcases v with i | j
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hEq : (⊤ : G1.Subgraph).neighborSet (.inl 0) = {.inr 0} := by
        ext x; simp only [_root_.SimpleGraph.Subgraph.mem_neighborSet, Set.mem_singleton_iff]
        rcases x with a | b
        · exact ⟨False.elim, fun h ↦ by cases h⟩
        · obtain rfl : b = 0 := Subsingleton.elim b 0
          exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hEq, Set.ncard_singleton]; exact odd_one
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have hEq : (⊤ : G1.Subgraph).neighborSet (.inr 0) = {.inl 0} := by
        ext x; simp only [_root_.SimpleGraph.Subgraph.mem_neighborSet, Set.mem_singleton_iff]
        rcases x with a | b
        · obtain rfl : a = 0 := Subsingleton.elim a 0
          exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        · exact ⟨False.elim, fun h ↦ by cases h⟩
      rw [hEq, Set.ncard_singleton]; exact odd_one
  · rw [← bipUGraphOfWord_mem_iff]
    intro h
    rw [OddFactorUGraph, Set.mem_ofPred_eq,
      PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card] at h
    have hSupp : ((bipUGraphOfWord [false]).graph.connectedComponentMk
        ⟨0, by simp [bipUGraphOfWord, bipUGraphSq]⟩).supp =
        {⟨0, by simp [bipUGraphOfWord, bipUGraphSq]⟩} := by
      ext x; simp only [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff,
        _root_.SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨w⟩ ↦ ?_, fun hx ↦ hx ▸ .refl _⟩
      cases w with
      | nil => rfl
      | @cons _ b _ hadj _ => fin_cases x <;> fin_cases b <;>
          simp [bipUGraphOfWord, bipUGraphSq, bipEntry] at hadj
    have hEv := h ((bipUGraphOfWord [false]).graph.connectedComponentMk
      ⟨0, by simp [bipUGraphOfWord, bipUGraphSq]⟩)
    rw [hSupp, Nat.card_coe_set_eq, Set.ncard_singleton] at hEv; exact absurd hEv (by decide)

end BipartiteOddFactor
end Complexity
end PaperLib
