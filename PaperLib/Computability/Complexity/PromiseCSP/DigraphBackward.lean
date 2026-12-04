module

public import Mathlib.ModelTheory.Basic
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import PaperLib.Computability.Complexity.PromiseCSP.Minion
public import PaperLib.Computability.Complexity.PromiseCSP.PathGadget
public import PaperLib.Computability.Complexity.PromiseCSP.Quotient
public import PaperLib.Computability.Complexity.PromiseCSP.Leveling
public import PaperLib.Computability.Complexity.PromiseCSP.PathSolver
public import PaperLib.Computability.Complexity.PromiseCSP.DigraphGadget
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Backward Polynomial-Time Reduction from Digraph PCSPs to Relational PCSPs

This module formalizes the backward reduction $\mathbf{G} \mapsto \mathbf{X}(\mathbf{G})$ from the
balanced height-5 digraph PCSP $\mathrm{PCSP}(\mathbf{D}'(\mathbf{A}), \mathbf{D}'(\mathbf{B}))$
back to $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$, establishing well-formedness
(`bwdReduce_wellFormed`), structural decode and leveling/path-kind lemmas, and completeness
(`bwdReduce_yes`) under standard Lean axioms (soundness and polynomial-time computability are
proved in `PaperLib.Computability.Complexity.PromiseCSP.DigraphReduction`).

## Main definitions

- `PaperLib.Computability.PCSP.bwdRelOfPair`, `bwdAcc`, `bwdIntEdges`, `bwdIsIntRep`,
  `bwdKindVec`, `bwdVPairs`, `bwdForcedRelAt`, `bwdValid`, `bwdUPairs`, `bwdTupleIdx`,
  `bwdAccs`, `bwdRelTable`, `bwdReduce`: the backward reduction assembling the relational instance
  $\mathbf{X}(\mathbf{G})$ from canonical leveling, oriented-path solving, and level-5/level-0
  quotients.

## Main results

- `PaperLib.Computability.PCSP.bwdReduce_wellFormed`: well-formedness of `bwdReduce`.
- `PaperLib.Computability.PCSP.bwdReduce_yes`: completeness of `bwdReduce`.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint satisfaction*,
  Proc. STOC 2019, 602–613, doi:10.1145/3313276.3316300.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Cslib.Logic Cslib.Complexity

attribute [local instance] digraphVertexStruct

/-! ### Backward reduction definitions -/

/-- Relation symbol index owning the `(relation, coordinate)` pair `c`, or `v.count` if out of
range. -/
@[expose] def bwdRelOfPair {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (c : ℕ) : ℕ :=
  (((List.finRange v.count).map fun i =>
    if pairOffset v i.val ≤ c ∧ c < pairOffset v i.val + v.arity i then [i.val]
    else []).flatten).headD v.count

/-- Sorted list of gadget path indices `c : Fin (numPairs v)` accepted on the component specified
by `kind`. -/
@[expose] def bwdAcc {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (edges : List (ℕ × ℕ)) (kind : List ℕ) : List ℕ :=
  ((List.finRange (numPairs v)).map fun c =>
    if pathAccepts (gadgetPath (numPairs v) c) V edges kind then [c.val] else []).flatten

/-- Interior-edge filter: height-5 edges with both endpoints at levels `1..4`. -/
@[expose] def bwdIntEdges (edges : List (ℕ × ℕ)) (lvls hts : List ℕ) : List (ℕ × ℕ) :=
  edges.filter fun e =>
    decide (hts.getD e.1 0 = 5 ∧ 1 ≤ lvls.getD e.1 0 ∧ lvls.getD e.2 0 ≤ 4)

/-- Test whether `r` is the canonical representative of a height-5 interior component. -/
@[expose] def bwdIsIntRep (V : ℕ) (lvls hts intRep : List ℕ) (r : ℕ) : Bool :=
  decide (hts.getD r 0 = 5 ∧ 1 ≤ lvls.getD r 0 ∧ lvls.getD r 0 ≤ 4 ∧ intRep.getD r V = r)

/-- Kind vector for the interior component with representative `r`. -/
@[expose] def bwdKindVec (V : ℕ) (edges : List (ℕ × ℕ)) (lvls hts intRep : List ℕ) (r : ℕ) :
    List ℕ :=
  (List.range V).map fun w =>
    if hts.getD w 0 = 5 then
      if 1 ≤ lvls.getD w 0 ∧ lvls.getD w 0 ≤ 4 then
        if intRep.getD w V = r then lvls.getD w 0 else 6
      else if lvls.getD w 0 = 0 then
        if edges.any fun e => decide (e.1 = w ∧ intRep.getD e.2 V = r) then 0 else 6
      else
        if edges.any fun e => decide (e.2 = w ∧ intRep.getD e.1 V = r) then 5 else 6
    else 6

/-- Level-5 quotient pairs linking each interior component's virtual anchor `V + r` to its
attached level-5 vertices. -/
@[expose] def bwdVPairs (V : ℕ) (edges : List (ℕ × ℕ)) (lvls hts intRep : List ℕ) :
    List (ℕ × ℕ) :=
  (edges.filter fun e =>
    decide (hts.getD e.1 0 = 5 ∧ lvls.getD e.1 0 = 4 ∧ lvls.getD e.2 0 = 5)).map
    fun e => (V + intRep.getD e.1 V, e.2)

/-- Forced relation symbol of level-5 quotient class `cV`, or `v.count` if unconstrained. -/
@[expose] def bwdForcedRelAt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (lvls hts intRep repV : List ℕ) (accs : List (List ℕ)) (cV : ℕ) : ℕ :=
  let hits := (List.range V).filter fun r =>
    bwdIsIntRep V lvls hts intRep r &&
    decide (repV.getD (V + r) (2 * V) = cV) &&
    decide ((accs.getD r []).length = 1)
  if hits.isEmpty then v.count
  else bwdRelOfPair v ((accs.getD (hits.headD 0) []).headD 0)

/-- Consistency check: every height-5 interior component accepts at least one gadget path, and all
singleton-accepting interior components in the same `repV`-class agree on their forced relation. -/
@[expose] def bwdValid {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (lvls hts intRep repV forcedRels : List ℕ) (accs : List (List ℕ)) : Bool :=
  (List.range V).all (fun r =>
    !bwdIsIntRep V lvls hts intRep r || decide (1 ≤ (accs.getD r []).length)) &&
  (List.range V).all (fun r =>
    !bwdIsIntRep V lvls hts intRep r ||
    !decide ((accs.getD r []).length = 1) ||
    decide (forcedRels.getD (repV.getD (V + r) (2 * V)) v.count =
      bwdRelOfPair v ((accs.getD r []).headD 0)))

/-- Level-0 quotient pairs on `(2 * N + 2) * V` vertices identifying each attached level-0 vertex
with its corresponding relation coordinate slot or component anchor. -/
@[expose] def bwdUPairs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (edges : List (ℕ × ℕ)) (lvls hts intRep repV : List ℕ) (accs : List (List ℕ)) :
    List (ℕ × ℕ) :=
  let N := numPairs v
  (edges.filter fun e =>
    decide (hts.getD e.1 0 = 5 ∧ lvls.getD e.1 0 = 0 ∧ lvls.getD e.2 0 = 1)).map fun e =>
    let r := intRep.getD e.2 V
    let acc := accs.getD r []
    if acc.length = 1 then (e.1, V + repV.getD (V + r) (2 * V) * N + acc.headD 0)
    else (e.1, V + 2 * V * N + r)

/-- Tuple index in `Fin (VU ^ v.arity i)` of the tuple assigned to `repV`-class `cV`. -/
@[expose] def bwdTupleIdx {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (repU : List ℕ) (cV : ℕ) (i : Fin v.count) : ℕ :=
  let N := numPairs v
  let VU := (2 * N + 2) * V
  ((List.finRange (v.arity i)).map fun j =>
    repU.getD (V + cV * N + (pairIndex v i j).val) VU * VU ^ j.val).sum

/-- Precomputed table of all accepting gadget path lists for a leveled digraph. -/
@[expose] def bwdAccs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (edges : List (ℕ × ℕ)) (lvls hts intRep : List ℕ) : List (List ℕ) :=
  (List.range V).map fun r =>
    if bwdIsIntRep V lvls hts intRep r then
      bwdAcc v V edges (bwdKindVec V edges lvls hts intRep r)
    else []

/-- Relation truth table for symbol `i` produced by `bwdReduce`. -/
@[expose] def bwdRelTable {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (forcedRels repU : List ℕ) (i : Fin v.count) : List Bool :=
  let VU := (2 * numPairs v + 2) * V
  if v.arity i = 0 then [false]
  else
    (List.range (VU ^ v.arity i)).map fun idx =>
      (List.range (2 * V)).any fun cV =>
        decide (forcedRels.getD cV v.count = i.val) &&
        decide (bwdTupleIdx v V repU cV i = idx)

/-- The **backward polynomial-time reduction** from `PCSP(D'(A), D'(B))` to `PCSP(A, B)`, using
a fixed no-instance `a_no` for rejection. -/
@[expose] def bwdReduce {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (a_no : EncodedStructure) (G : EncodedStructure) : EncodedStructure :=
  let V := G.1
  let edges := extractDigraphEdges G
  if !digraphVocab.checkShape G || !checkLeveling V edges then a_no
  else
    let lvls := (List.range V).map fun u => canonLevel V edges u
    let hts := (List.range V).map fun u => compHeight V edges u
    let intRep := repList V (bwdIntEdges edges lvls hts)
    let accs := bwdAccs v V edges lvls hts intRep
    let repV := repList (2 * V) (bwdVPairs V edges lvls hts intRep)
    let forcedRels := (List.range (2 * V)).map fun cV =>
      bwdForcedRelAt v V lvls hts intRep repV accs cV
    if !bwdValid v V lvls hts intRep repV forcedRels accs then a_no
    else
      let repU := repList ((2 * numPairs v + 2) * V)
        (bwdUPairs v V edges lvls hts intRep repV accs)
      ((2 * numPairs v + 2) * V, (List.finRange v.count).map (bwdRelTable v V forcedRels repU))

/-! ### Structural lemmas for `bwdReduce` -/

@[simp] theorem bwdRelOfPair_pairIndex {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (i : Fin v.count) (j : Fin (v.arity i)) :
    bwdRelOfPair v (pairIndex v i j).val = i.val := by
  unfold bwdRelOfPair
  have hmem : ∀ k : Fin v.count,
      (pairOffset v k.val ≤ (pairIndex v i j).val ∧
        (pairIndex v i j).val < pairOffset v k.val + v.arity k) ↔ k = i := by
    intro k
    constructor
    · intro ⟨hlo, hhi⟩
      have hlt : (pairIndex v i j).val - pairOffset v k.val < v.arity k := by omega
      have hEq : pairIndex v k ⟨(pairIndex v i j).val - pairOffset v k.val, hlt⟩ =
          pairIndex v i j := by
        have hpi : (pairIndex v i j).val = pairOffset v i.val + j.val := rfl
        apply Fin.ext; simp only [pairIndex_val]; omega
      exact (pairIndex_injective v hEq).1
    · rintro rfl
      simp only [pairIndex_val]; constructor <;> omega
  have hflat : (((List.finRange v.count).map fun k =>
      if pairOffset v k.val ≤ (pairIndex v i j).val ∧
        (pairIndex v i j).val < pairOffset v k.val + v.arity k then [k.val] else []).flatten) =
      [i.val] := by
    have hmap : ∀ (l : List (Fin v.count)), l.Nodup → i ∈ l →
        (l.map fun k => if pairOffset v k.val ≤ (pairIndex v i j).val ∧
          (pairIndex v i j).val < pairOffset v k.val + v.arity k then [k.val] else []).flatten =
        [i.val] := by
      intro l hnd hi
      induction l with
      | nil => simp at hi
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hi
        simp only [List.map_cons, List.flatten_cons]
        by_cases ha : a = i
        · subst ha
          have hnil : (t.map fun k => if pairOffset v k.val ≤ (pairIndex v a j).val ∧
              (pairIndex v a j).val < pairOffset v k.val + v.arity k then [k.val] else []).flatten
              = [] := by
            rw [List.flatten_eq_nil_iff]
            intro s hs
            rw [List.mem_map] at hs
            rcases hs with ⟨k, hk, rfl⟩
            have hne : k ≠ a := fun h => hnd.1 (h ▸ hk)
            simp [(hmem k).not.mpr hne]
          simp [(hmem a).mpr rfl, hnil]
        · have hi' : i ∈ t := hi.resolve_left (Ne.symm ha)
          simp [(hmem a).not.mpr ha, ih hnd.2 hi']
    exact hmap _ (List.nodup_finRange v.count) (List.mem_finRange i)
  rw [hflat]; rfl

theorem mem_bwdAcc_iff {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (V : ℕ) (edges : List (ℕ × ℕ)) (kind : List ℕ) (c : ℕ) :
    c ∈ bwdAcc v V edges kind ↔
      ∃ hc : c < numPairs v, pathAccepts (gadgetPath (numPairs v) ⟨c, hc⟩) V edges kind = true := by
  unfold bwdAcc
  rw [List.mem_flatten]
  constructor
  · rintro ⟨s, hs, hcs⟩
    rw [List.mem_map] at hs
    rcases hs with ⟨d, _, rfl⟩
    split_ifs at hcs with hacc
    · simp only [List.mem_singleton] at hcs
      subst hcs; exact ⟨d.isLt, hacc⟩
    · simp at hcs
  · rintro ⟨hc, hacc⟩
    refine ⟨[c], ?_, List.mem_singleton.mpr rfl⟩
    rw [List.mem_map]
    exact ⟨⟨c, hc⟩, List.mem_finRange _, by simp [hacc]⟩

theorem bwdAcc_pairwise {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (V : ℕ) (edges : List (ℕ × ℕ)) (kind : List ℕ) :
    (bwdAcc v V edges kind).Pairwise (· < ·) := by
  unfold bwdAcc
  have hpw : ∀ (l : List (Fin (numPairs v))), l.Pairwise (fun a b => a.val < b.val) →
      ((l.map fun c =>
        if pathAccepts (gadgetPath (numPairs v) c) V edges kind then [c.val]
        else []).flatten).Pairwise (· < ·) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hl
      simp only [List.map_cons, List.flatten_cons]
      split_ifs with hacc
      · simp only [List.singleton_append, List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih hl.2⟩
        rw [List.mem_flatten] at hb
        rcases hb with ⟨s, hs, hbs⟩
        rw [List.mem_map] at hs
        rcases hs with ⟨d, hd, rfl⟩
        split_ifs at hbs
        · simp only [List.mem_singleton] at hbs; subst hbs; exact hl.1 d hd
        · simp at hbs
      · simpa using ih hl.2
  exact hpw _ (List.pairwise_lt_finRange _)

private theorem bwdTupleIdx_eq_tupleIndex {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (V : ℕ) (repU : List ℕ) (cV : ℕ) (i : Fin v.count)
    (hrep : ∀ j : Fin (v.arity i),
      repU.getD (V + cV * numPairs v + (pairIndex v i j).val) ((2 * numPairs v + 2) * V) <
        (2 * numPairs v + 2) * V) :
    bwdTupleIdx v V repU cV i =
      tupleIndex (fun j : Fin (v.arity i) =>
        (⟨repU.getD (V + cV * numPairs v + (pairIndex v i j).val) ((2 * numPairs v + 2) * V),
          hrep j⟩ : Fin ((2 * numPairs v + 2) * V))) := by
  unfold bwdTupleIdx
  rw [tupleIndex_apply]
  have hsum : ∀ (k : ℕ) (f : Fin k → ℕ), ((List.finRange k).map f).sum = ∑ j : Fin k, f j := by
    intro k f
    rw [Finset.sum_eq_multiset_sum]
    have hfin : Finset.univ.val = (List.finRange k : Multiset (Fin k)) := by
      ext x; simp
    rw [hfin]; rfl
  exact hsum _ _

/-- Well-formedness of `bwdReduce` whenever `a_no` is well-formed. -/
theorem bwdReduce_wellFormed {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (a_no : EncodedStructure) (hwf_no : v.WellFormed a_no) (G : EncodedStructure) :
    v.WellFormed (bwdReduce v a_no G) := by
  unfold bwdReduce
  dsimp only
  split_ifs with h1 h2
  · exact hwf_no
  · exact hwf_no
  · refine ⟨by simp, fun i => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta]
    unfold bwdRelTable
    split_ifs with h0
    · simp [h0]
    · simp

theorem relMap_decode_bwdReduce {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (V : ℕ) (forcedRels repU : List ℕ)
    (hrepU : ∀ (i : Fin v.count) (cV : ℕ), cV < 2 * V →
      ∀ j : Fin (v.arity i),
        repU.getD (V + cV * numPairs v + (pairIndex v i j).val) ((2 * numPairs v + 2) * V) <
          (2 * numPairs v + 2) * V)
    (i : Fin v.count) (x : Fin (v.arity i) → Fin ((2 * numPairs v + 2) * V)) :
    let X : EncodedStructure :=
      ((2 * numPairs v + 2) * V, (List.finRange v.count).map (bwdRelTable v V forcedRels repU))
    (v.decode X).RelMap (v.symbol i).2 x ↔
      1 ≤ v.arity i ∧
      ∃ cV < 2 * V, forcedRels.getD cV v.count = i.val ∧
        ∀ j : Fin (v.arity i),
          (x j).val =
            repU.getD (V + cV * numPairs v + (pairIndex v i j).val) ((2 * numPairs v + 2) * V) := by
  intro X
  change (v.table X (v.symbol i)).getD (tupleIndex x) false = true ↔ _
  have htab : v.table X (v.symbol i) = bwdRelTable v V forcedRels repU i := by
    unfold Vocabulary.table
    have hidx : v.index (v.symbol i) = i.val := by
      dsimp [Vocabulary.index, Vocabulary.symbol]; simp
    rw [hidx]; dsimp [X]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta]
  rw [htab]
  unfold bwdRelTable
  by_cases h0 : v.arity i = 0
  · simp only [h0, ↓reduceIte]
    have hidx0 : tupleIndex x = 0 := by
      have := tupleIndex_lt x
      have hpow : ((2 * numPairs v + 2) * V) ^ v.arity i = 1 := by rw [h0, pow_zero]
      omega
    rw [hidx0]; simp
  · have hpos : 1 ≤ v.arity i := by omega
    simp only [h0, ↓reduceIte, hpos, true_and]
    have hlt : tupleIndex x < ((2 * numPairs v + 2) * V) ^ v.arity i := tupleIndex_lt x
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨cV, hcV, hf, hti⟩
      refine ⟨cV, hcV, hf, fun j => ?_⟩
      rw [bwdTupleIdx_eq_tupleIndex v V repU cV i (hrepU i cV hcV)] at hti
      exact congrArg (fun f => (f j).val) (tupleIndex_injective hti).symm
    · rintro ⟨cV, hcV, hf, hx⟩
      refine ⟨cV, hcV, hf, ?_⟩
      rw [bwdTupleIdx_eq_tupleIndex v V repU cV i (hrepU i cV hcV)]
      exact congrArg tupleIndex (funext fun j => Fin.ext (hx j).symm)

private theorem relMap_of_symbol_eq_bwd {L : FirstOrder.Language.{0, 0}} {S : Type} [L.Structure S]
    {n : ℕ} {r : L.Relations n} {s : Σ k, L.Relations k} (hs : s = ⟨n, r⟩)
    {x : Fin s.1 → S} {y : Fin n → S} (hrel : RelMap s.2 x)
    (hxy : ∀ j : Fin n, y j = x (Fin.cast (congrArg Sigma.fst hs).symm j)) :
    RelMap r y := by
  rcases s with ⟨k, r'⟩; cases hs
  have hEq : y = x := funext hxy
  rwa [hEq]

private theorem eqvGen_edgeAdj_lt {V : ℕ} {pairs : List (ℕ × ℕ)} {x y : ℕ}
    (h : Relation.EqvGen (EdgeAdj V pairs) x y) : x < V ↔ y < V := by
  induction h with
  | rel _ _ hab => exact ⟨fun _ => hab.2.1, fun _ => hab.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem repList_idemp {V : ℕ} {pairs : List (ℕ × ℕ)} {u : ℕ} (hu : u < V) :
    (repList V pairs).getD ((repList V pairs).getD u V) V = (repList V pairs).getD u V := by
  have hr : (repList V pairs).getD u V < V := repList_getD_lt hu
  rw [repList_getD_eq_iff hr hu]
  exact (repList_getD_eqvGen hu).symm

theorem intEdges_prop {V : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V) (hck : checkLeveling V edges = true) :
    let lvls := (List.range V).map fun u => canonLevel V edges u
    let hts := (List.range V).map fun u => compHeight V edges u
    let intEdges := bwdIntEdges edges lvls hts
    let intRep := repList V intEdges
    (∀ e ∈ intEdges, e ∈ edges ∧ compHeight V edges e.1 = 5 ∧ compHeight V edges e.2 = 5 ∧
      1 ≤ canonLevel V edges e.1 ∧ canonLevel V edges e.1 ≤ 4 ∧
      1 ≤ canonLevel V edges e.2 ∧ canonLevel V edges e.2 ≤ 4) ∧
    (∀ u < V, compHeight V edges u = 5 → 1 ≤ canonLevel V edges u → canonLevel V edges u ≤ 4 →
      bwdIsIntRep V lvls hts intRep (intRep.getD u V) = true) := by
  intro lvls hts intEdges intRep
  have hspec := canonLevel_spec hedges hck
  have hlvls_get : ∀ u < V, lvls.getD u 0 = canonLevel V edges u := fun u hu => by
    dsimp [lvls]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hhts_get : ∀ u < V, hts.getD u 0 = compHeight V edges u := fun u hu => by
    dsimp [hts]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hmem : ∀ e ∈ intEdges, e ∈ edges ∧ compHeight V edges e.1 = 5 ∧
      compHeight V edges e.2 = 5 ∧ 1 ≤ canonLevel V edges e.1 ∧ canonLevel V edges e.1 ≤ 4 ∧
      1 ≤ canonLevel V edges e.2 ∧ canonLevel V edges e.2 ≤ 4 := by
    intro e he
    dsimp [intEdges, bwdIntEdges] at he
    rw [List.mem_filter] at he
    rcases he with ⟨he, hcond⟩
    simp only [decide_eq_true_eq] at hcond
    have h1 := hedges e he
    rw [hhts_get e.1 h1.1, hlvls_get e.1 h1.1, hlvls_get e.2 h1.2] at hcond
    have hlstep := hspec.2.1 e he
    have hhteq := hspec.2.2.2.2.1 e.1 e.2 h1.1 h1.2
      (Relation.EqvGen.rel _ _ ⟨h1.1, h1.2, Or.inl he⟩)
    exact ⟨he, hcond.1, hhteq.symm.trans hcond.1, hcond.2.1, by omega, by omega, hcond.2.2⟩
  refine ⟨hmem, fun u hu h5 hl1 hl4 => ?_⟩
  have hpres : ∀ {x y}, Relation.EqvGen (EdgeAdj V intEdges) x y →
      (compHeight V edges x = 5 ∧ 1 ≤ canonLevel V edges x ∧ canonLevel V edges x ≤ 4 ↔
       compHeight V edges y = 5 ∧ 1 ≤ canonLevel V edges y ∧ canonLevel V edges y ≤ 4) := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      rcases hab.2.2 with hdir | hdir
      · have hm := hmem (a, b) hdir
        exact ⟨fun _ => ⟨hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩,
          fun _ => ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩⟩
      · have hm := hmem (b, a) hdir
        exact ⟨fun _ => ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
          fun _ => ⟨hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hr_lt : intRep.getD u V < V := repList_getD_lt hu
  have hprops := (hpres (repList_getD_eqvGen (V := V) (pairs := intEdges) hu)).mp ⟨h5, hl1, hl4⟩
  dsimp [bwdIsIntRep]; simp only [decide_eq_true_eq]
  rw [hhts_get _ hr_lt, hlvls_get _ hr_lt, repList_idemp hu]
  exact ⟨hprops.1, hprops.2.1, hprops.2.2, rfl⟩

theorem bwdKind_props {V : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V) (hck : checkLeveling V edges = true) (r : ℕ) :
    let lvls := (List.range V).map fun u => canonLevel V edges u
    let hts := (List.range V).map fun u => compHeight V edges u
    let intRep := repList V (bwdIntEdges edges lvls hts)
    let kind := bwdKindVec V edges lvls hts intRep r
    (∀ u < V, kind.getD u 6 ≠ 6 →
      kind.getD u 6 = canonLevel V edges u ∧ compHeight V edges u = 5) ∧
    (∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 →
      kind.getD e.2 6 = kind.getD e.1 6 + 1) ∧
    (∀ u < V, kind.getD u 6 ≠ 6 →
      (1 ≤ canonLevel V edges u ∧ canonLevel V edges u ≤ 4 → intRep.getD u V = r) ∧
      (canonLevel V edges u = 0 → ∃ e ∈ edges, e.1 = u ∧ intRep.getD e.2 V = r) ∧
      (canonLevel V edges u = 5 → ∃ e ∈ edges, e.2 = u ∧ intRep.getD e.1 V = r)) ∧
    (∀ u < V, compHeight V edges u = 5 → 1 ≤ canonLevel V edges u → canonLevel V edges u ≤ 4 →
      intRep.getD u V = r → kind.getD u 6 = canonLevel V edges u) ∧
    (∀ e ∈ edges, compHeight V edges e.1 = 5 → canonLevel V edges e.1 = 0 →
      intRep.getD e.2 V = r → kind.getD e.1 6 = 0) ∧
    (∀ e ∈ edges, compHeight V edges e.1 = 5 → canonLevel V edges e.2 = 5 →
      intRep.getD e.1 V = r → kind.getD e.2 6 = 5) := by
  intro lvls hts intRep kind
  have hspec := canonLevel_spec hedges hck
  have hlvls_get : ∀ u < V, lvls.getD u 0 = canonLevel V edges u := fun u hu => by
    dsimp [lvls]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hhts_get : ∀ u < V, hts.getD u 0 = compHeight V edges u := fun u hu => by
    dsimp [hts]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hget : ∀ u (hu : u < V), kind.getD u 6 =
      if compHeight V edges u = 5 then
        if 1 ≤ canonLevel V edges u ∧ canonLevel V edges u ≤ 4 then
          if intRep.getD u V = r then canonLevel V edges u else 6
        else if canonLevel V edges u = 0 then
          if edges.any fun e => decide (e.1 = u ∧ intRep.getD e.2 V = r) then 0 else 6
        else if edges.any fun e => decide (e.2 = u ∧ intRep.getD e.1 V = r) then 5 else 6
      else 6 := fun u hu => by
    dsimp [kind, bwdKindVec]
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
    rw [hhts_get u hu, hlvls_get u hu]
  have h1 : ∀ u < V, kind.getD u 6 ≠ 6 →
      kind.getD u 6 = canonLevel V edges u ∧ compHeight V edges u = 5 := by
    intro u hu hne; rw [hget u hu] at hne ⊢; have hle := hspec.1 u hu
    split_ifs at hne ⊢ with h5 hmid _ hl0 _ <;> first | contradiction | exact ⟨by omega, h5⟩
  refine ⟨h1, fun e he hne1 hne2 => ?_, fun u hu hne => ?_, fun u hu h5 hl1 hl4 hir => ?_,
    fun e he h5 hl0 hir => ?_, fun e he h5 hl5 hir => ?_⟩
  · rw [(h1 e.1 (hedges e he).1 hne1).1, (h1 e.2 (hedges e he).2 hne2).1]
    exact hspec.2.1 e he
  · rw [hget u hu] at hne; have hle := hspec.1 u hu
    refine ⟨fun hm => ?_, fun hl0 => ?_, fun hl5 => ?_⟩
    · by_cases h5 : compHeight V edges u = 5
      · simp only [h5, hm, and_self, ↓reduceIte] at hne
        by_contra hne_r; simp only [hne_r, ↓reduceIte] at hne; exact hne rfl
      · simp only [h5, ↓reduceIte] at hne; exact (hne rfl).elim
    · by_cases h5 : compHeight V edges u = 5
      · simp only [h5, hl0, ↓reduceIte] at hne
        by_contra hnot_any
        have hfl : (edges.any fun e => decide (e.1 = u ∧ intRep.getD e.2 V = r)) = false := by
          rw [List.any_eq_false]
          intro e he; simp only [decide_eq_true_eq]
          intro hc; exact hnot_any ⟨e, he, hc.1, hc.2⟩
        simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hne; exact hne rfl
      · simp only [h5, ↓reduceIte] at hne; exact (hne rfl).elim
    · by_cases h5 : compHeight V edges u = 5
      · have hnot : ¬ (1 ≤ canonLevel V edges u ∧ canonLevel V edges u ≤ 4) := by omega
        have hnot0 : canonLevel V edges u ≠ 0 := by omega
        simp only [h5, hnot, hnot0, ↓reduceIte] at hne
        by_contra hnot_any
        have hfl : (edges.any fun e => decide (e.2 = u ∧ intRep.getD e.1 V = r)) = false := by
          rw [List.any_eq_false]
          intro e he; simp only [decide_eq_true_eq]
          intro hc; exact hnot_any ⟨e, he, hc.1, hc.2⟩
        simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hne; exact hne rfl
      · simp only [h5, ↓reduceIte] at hne; exact (hne rfl).elim
  · rw [hget u hu]; simp only [h5, hl1, hl4, hir, and_self, ↓reduceIte]
  · rw [hget e.1 (hedges e he).1]
    have hany : (edges.any fun e' => decide (e'.1 = e.1 ∧ intRep.getD e'.2 V = r)) = true :=
      List.any_eq_true.mpr ⟨e, he, by rw [hir]; simp⟩
    simp only [h5, hl0, hany, ↓reduceIte]; rfl
  · have hht2 := (hspec.2.2.2.2.1 e.1 e.2 (hedges e he).1 (hedges e he).2
      (Relation.EqvGen.rel _ _ ⟨(hedges e he).1, (hedges e he).2, Or.inl he⟩)).symm.trans h5
    rw [hget e.2 (hedges e he).2]
    have hany : (edges.any fun e' => decide (e'.2 = e.2 ∧ intRep.getD e'.1 V = r)) = true :=
      List.any_eq_true.mpr ⟨e, he, by rw [hir]; simp⟩
    have hnot1 : ¬ (1 ≤ canonLevel V edges e.2 ∧ canonLevel V edges e.2 ≤ 4) := by omega
    have hnot0 : canonLevel V edges e.2 ≠ 0 := by omega
    simp only [hht2, hnot1, hnot0, hany, ↓reduceIte]

private theorem dgLvl_hom_eq_canonLevel {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L}
    {S : Type} [L.Structure S] {V : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V) (hck : checkLeveling V edges = true)
    (h : Fin V → DigraphVertex v S)
    (hedge : ∀ e (he : e ∈ edges),
      DigraphEdge (h ⟨e.1, (hedges e he).1⟩) (h ⟨e.2, (hedges e he).2⟩))
    {u : ℕ} (hu : u < V) (hht : compHeight V edges u = 5) :
    dgLvl (h ⟨u, hu⟩) = canonLevel V edges u ∧ ¬ IsP4Vertex (h ⟨u, hu⟩) := by
  have hspec := canonLevel_spec hedges hck
  have hdiff : ∀ x y (heqv : Relation.EqvGen (EdgeAdj V edges) x y) (hx : x < V),
      dgLvl (h ⟨x, hx⟩) + canonLevel V edges y =
        dgLvl (h ⟨y, (eqvGen_edgeAdj_lt heqv).mp hx⟩) + canonLevel V edges x := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      intro _
      rcases hab with ⟨ha, hb, hdir | hdir⟩
      · have h1 := digraphVertex_edge_lvl (hedge (a, b) hdir)
        have h2 := hspec.2.1 (a, b) hdir; dsimp only at h1 h2; omega
      · have h1 := digraphVertex_edge_lvl (hedge (b, a) hdir)
        have h2 := hspec.2.1 (b, a) hdir; dsimp only at h1 h2; omega
    | refl _ => intro _; rfl
    | symm a b hab ih => intro ha; have := ih ((eqvGen_edgeAdj_lt hab).mpr ha); omega
    | trans a b c hab hbc ih1 ih2 =>
      intro ha; have h1 := ih1 ha; have h2 := ih2 ((eqvGen_edgeAdj_lt hab).mp ha); omega
  rcases hspec.2.2.2.2.2.1 u hu with ⟨w0, hw0, heqv0, hl0⟩
  rcases hspec.2.2.2.2.2.2 u hu with ⟨w5, hw5, heqv5, hl5⟩
  rw [hht] at hl5
  have hd0 := hdiff u w0 heqv0 hu
  have hd5 := hdiff u w5 heqv5 hu
  have hle0 := digraphVertex_lvl_le_five (h ⟨w0, hw0⟩)
  have hle5 := digraphVertex_lvl_le_five (h ⟨w5, hw5⟩)
  have hlv_eq : dgLvl (h ⟨u, hu⟩) = canonLevel V edges u := by omega
  refine ⟨hlv_eq, fun hp4 => ?_⟩
  have hp4_all : ∀ x y (heqv : Relation.EqvGen (EdgeAdj V edges) x y) (hx : x < V),
      (IsP4Vertex (h ⟨x, hx⟩) ↔ IsP4Vertex (h ⟨y, (eqvGen_edgeAdj_lt heqv).mp hx⟩)) := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      intro _
      rcases hab with ⟨_, _, hdir | hdir⟩
      · exact isP4Vertex_iff_of_edge (hedge (a, b) hdir)
      · exact (isP4Vertex_iff_of_edge (hedge (b, a) hdir)).symm
    | refl _ => intro _; exact Iff.rfl
    | symm a b hab ih => intro ha; exact (ih ((eqvGen_edgeAdj_lt hab).mpr ha)).symm
    | trans a b c hab hbc ih1 ih2 =>
      intro ha; exact (ih1 ha).trans (ih2 ((eqvGen_edgeAdj_lt hab).mp ha))
  have hp4_5 := (hp4_all u w5 heqv5 hu).mp hp4
  have h5_lvl : dgLvl (h ⟨w5, hw5⟩) = 5 := by omega
  cases hval : h ⟨w5, hw5⟩ with
  | p4 ℓ => rw [hval] at h5_lvl; simp only [dgLvl_p4] at h5_lvl; omega
  | _ => rw [hval] at hp4_5; exact hp4_5

private def bwdIntTag {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] :
    DigraphVertex v S →
      Option (Sum (Σ r : PosRel v S, Fin (v.arity r.1)) (S × PosRel v S × QPair v))
  | .pInt r j _ => some (Sum.inl ⟨r, j⟩)
  | .qInt a r q _ _ _ => some (Sum.inr (a, r, q))
  | _ => none

private def bwdIntRel {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] :
    DigraphVertex v S → Option (PosRel v S)
  | .pInt r _ _ => some r
  | .qInt _ r _ _ _ _ => some r
  | _ => none

/-! ### Completeness of `bwdReduce` -/

/-- **Completeness of `bwdReduce`**: any digraph admitting a homomorphism into `D'(A)` reduces to a
structure admitting a homomorphism into `A`. -/
theorem bwdReduce_yes {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {A : Type} [L.Structure A] (hA : Nonempty A) (a_no : EncodedStructure)
    {G : EncodedStructure} (hwf : digraphVocab.WellFormed G)
    (hh : let := digraphVocab.decode G;
      Nonempty (Fin G.1 →[digraphLang] DigraphVertex v A)) :
    let := v.decode (bwdReduce v a_no G);
    Nonempty (Fin (bwdReduce v a_no G).1 →[L] A) := by
  let V := G.1
  let edges := extractDigraphEdges G
  let N := numPairs v
  let VU := (2 * N + 2) * V
  have hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V := fun e he => extractDigraphEdges_lt he
  have hshape : digraphVocab.checkShape G = true :=
    (digraphVocab.checkShape_eq_true_iff G).mpr hwf
  rcases hh with ⟨h⟩
  have h_edge : ∀ e (he : e ∈ edges),
      DigraphEdge (h ⟨e.1, (hedges e he).1⟩) (h ⟨e.2, (hedges e he).2⟩) :=
    fun e he => by
      have hrel : (digraphVocab.decode G).RelMap digraphEdge
          (fun k : Fin 2 => if k.val = 0 then ⟨e.1, (hedges e he).1⟩ else ⟨e.2, (hedges e he).2⟩) :=
        (mem_extractDigraphEdges_iff _).mp (by simpa using he)
      exact @Hom.map_rel digraphLang _ _ (digraphVocab.decode G) (digraphVertexStruct v A) h
        2 digraphEdge _ hrel
  have hck : checkLeveling V edges = true := by
    rw [checkLeveling_eq_true_iff hedges]
    exact ⟨fun u => if hu : u < V then dgLvl (h ⟨u, hu⟩) else 0,
      fun u hu => by simp only [hu, ↓reduceDIte]; exact digraphVertex_lvl_le_five _,
      fun e he => by
        simp only [(hedges e he).1, (hedges e he).2, ↓reduceDIte]
        exact digraphVertex_edge_lvl (h_edge e he)⟩
  have hspec := canonLevel_spec hedges hck
  let lvls := (List.range V).map fun u => canonLevel V edges u
  let hts := (List.range V).map fun u => compHeight V edges u
  let intEdges := bwdIntEdges edges lvls hts
  let intRep := repList V intEdges
  let accs := bwdAccs v V edges lvls hts intRep
  let vPairs := bwdVPairs V edges lvls hts intRep
  let repV := repList (2 * V) vPairs
  let forcedRels := (List.range (2 * V)).map fun cV =>
    bwdForcedRelAt v V lvls hts intRep repV accs cV
  let uPairs := bwdUPairs v V edges lvls hts intRep repV accs
  let repU := repList VU uPairs
  have hlvls_get : ∀ u < V, lvls.getD u 0 = canonLevel V edges u := fun u hu => by
    dsimp [lvls]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hhts_get : ∀ u < V, hts.getD u 0 = compHeight V edges u := fun u hu => by
    dsimp [hts]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hdg : ∀ u (hu : u < V), compHeight V edges u = 5 →
      dgLvl (h ⟨u, hu⟩) = canonLevel V edges u ∧ ¬ IsP4Vertex (h ⟨u, hu⟩) := fun u hu h5 =>
    dgLvl_hom_eq_canonLevel hedges hck (fun x => h x) h_edge hu h5
  rcases intEdges_prop hedges hck with ⟨hint_mem, hint_rep_is⟩
  -- `bwdIntTag (h u)` is constant on every `intEdges`-component
  have htag_eq : ∀ {x y} (heqv : Relation.EqvGen (EdgeAdj V intEdges) x y) (hx : x < V),
      bwdIntTag (h ⟨x, hx⟩) = bwdIntTag (h ⟨y, (eqvGen_edgeAdj_lt heqv).mp hx⟩) := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      intro _
      rcases hab with ⟨ha, hb, hdir | hdir⟩
      · rcases hint_mem (a, b) hdir with ⟨he, hhta, hhtb, hla1, hla4, hlb1, hlb4⟩
        dsimp only at hhta hhtb hla1 hla4 hlb1 hlb4
        have hde := h_edge (a, b) he
        rcases hdg a ha hhta with ⟨hlva, hnp4a⟩
        rcases hdg b hb hhtb with ⟨hlvb, _⟩
        cases hva : h ⟨a, ha⟩ with
        | dom _ => rw [hva] at hlva; simp only [dgLvl_dom] at hlva; omega
        | rel _ => rw [hva] at hlva; simp only [dgLvl_rel] at hlva; omega
        | p4 _ => exact (hnp4a (by rw [hva]; trivial)).elim
        | pInt rA j k =>
          rw [hva] at hde; rcases digraphEdge_pInt_out hde with ⟨i₂, hi₂, _, h2⟩
          rw [h2, dgLvl_pVert rA j hi₂] at hlvb
          have hP := gadgetPath_isBalanced5 N (pairIndex v rA.1 j)
          rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
          have hi0 : 0 < i₂ := by
            by_contra h0; have : i₂ = 0 := by omega
            rw [this, hP.2.1] at hlvb; omega
          have hiL : i₂ < 10 * N + 17 := by
            by_contra hL; have : i₂ = 10 * N + 17 := by omega
            rw [this, hP.2.2.1] at hlvb; omega
          rw [h2, pVert_interior rA j hi0 hiL]; rfl
        | qInt aA rA q x₁ y₁ hl =>
          rw [hva] at hde; rcases digraphEdge_qInt_out hde with ⟨i₂, j₂, hi₂, hj₂, h₂, _, _, h2⟩
          rw [h2, dgLvl_qVert aA rA q hi₂ hj₂ h₂] at hlvb
          have hP := gadgetPath_isBalanced5 N q.fst
          rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
          have hi0 : i₂ ≠ 0 := by intro h0; rw [h0, hP.2.1] at hlvb; omega
          have hiL : i₂ ≠ 10 * N + 17 := by intro hL; rw [hL, hP.2.2.1] at hlvb; omega
          rcases qVert_interior aA rA q hi0 hiL hi₂ hj₂ h₂ with ⟨_, _, hqv⟩
          rw [h2, hqv]; rfl
      · rcases hint_mem (b, a) hdir with ⟨he, hhtb, hhta, hlb1, hlb4, hla1, hla4⟩
        dsimp only at hhtb hhta hlb1 hlb4 hla1 hla4
        have hde := h_edge (b, a) he
        rcases hdg a ha hhta with ⟨hlva, hnp4a⟩
        rcases hdg b hb hhtb with ⟨hlvb, _⟩
        cases hva : h ⟨a, ha⟩ with
        | dom _ => rw [hva] at hlva; simp only [dgLvl_dom] at hlva; omega
        | rel _ => rw [hva] at hlva; simp only [dgLvl_rel] at hlva; omega
        | p4 _ => exact (hnp4a (by rw [hva]; trivial)).elim
        | pInt rA j k =>
          rw [hva] at hde; rcases digraphEdge_pInt_in hde with ⟨i₁, hi₁, _, h1⟩
          rw [h1, dgLvl_pVert rA j hi₁] at hlvb
          have hP := gadgetPath_isBalanced5 N (pairIndex v rA.1 j)
          rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
          have hi0 : 0 < i₁ := by
            by_contra h0; have : i₁ = 0 := by omega
            rw [this, hP.2.1] at hlvb; omega
          have hiL : i₁ < 10 * N + 17 := by
            by_contra hL; have : i₁ = 10 * N + 17 := by omega
            rw [this, hP.2.2.1] at hlvb; omega
          rw [h1, pVert_interior rA j hi0 hiL]; rfl
        | qInt aA rA q x₁ y₁ hl =>
          rw [hva] at hde; rcases digraphEdge_qInt_in hde with ⟨i₁, j₁, hi₁, hj₁, h₁, _, _, h1⟩
          rw [h1, dgLvl_qVert aA rA q hi₁ hj₁ h₁] at hlvb
          have hP := gadgetPath_isBalanced5 N q.fst
          rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
          have hi0 : i₁ ≠ 0 := by intro h0; rw [h0, hP.2.1] at hlvb; omega
          have hiL : i₁ ≠ 10 * N + 17 := by intro hL; rw [hL, hP.2.2.1] at hlvb; omega
          rcases qVert_interior aA rA q hi0 hiL hi₁ hj₁ h₁ with ⟨_, _, hqv⟩
          rw [h1, hqv]; rfl
    | refl _ => intro _; rfl
    | symm _ _ hab ih => intro ha; exact (ih ((eqvGen_edgeAdj_lt hab).mpr ha)).symm
    | trans _ _ _ hab _ ih1 ih2 =>
      intro ha; exact (ih1 ha).trans (ih2 ((eqvGen_edgeAdj_lt hab).mp ha))
  have hisInt_props : ∀ r, bwdIsIntRep V lvls hts intRep r = true →
      r < V ∧ compHeight V edges r = 5 ∧ 1 ≤ canonLevel V edges r ∧
      canonLevel V edges r ≤ 4 ∧ intRep.getD r V = r := by
    intro r hr
    dsimp [bwdIsIntRep] at hr; simp only [decide_eq_true_eq] at hr
    have hlt : r < V := by
      by_contra hge
      have hne : r ≥ hts.length := by dsimp [hts]; simp; omega
      rw [List.getD_eq_default _ _ hne] at hr; omega
    rw [hhts_get r hlt, hlvls_get r hlt] at hr
    exact ⟨hlt, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  -- Core characterization of `bwdAcc` on any interior component `K_r`
  have hacc_char : ∀ r (hr : bwdIsIntRep V lvls hts intRep r = true),
      let hr' := hisInt_props r hr
      (∀ rA j k, h ⟨r, hr'.1⟩ = .pInt rA j k →
        (pairIndex v rA.1 j).val ∈ accs.getD r [] ∧
        (∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) → compHeight V edges e.1 = 5 →
          canonLevel V edges e.1 = 0 → intRep.getD e.2 V = r →
          h ⟨e.1, he1⟩ = .dom (rA.2.1 j)) ∧
        (∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) → compHeight V edges e.1 = 5 →
          canonLevel V edges e.2 = 5 → intRep.getD e.1 V = r →
          h ⟨e.2, he2⟩ = .rel rA)) ∧
      (∀ aA rA q x y hl, h ⟨r, hr'.1⟩ = .qInt aA rA q x y hl →
        q.fst.val ∈ accs.getD r [] ∧ q.snd.val ∈ accs.getD r [] ∧
        (∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) → compHeight V edges e.1 = 5 →
          canonLevel V edges e.1 = 0 → intRep.getD e.2 V = r →
          h ⟨e.1, he1⟩ = .dom aA) ∧
        (∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) → compHeight V edges e.1 = 5 →
          canonLevel V edges e.2 = 5 → intRep.getD e.1 V = r →
          h ⟨e.2, he2⟩ = .rel rA)) := by
    intro r hr
    have hr' := hisInt_props r hr
    have hacc_eq : accs.getD r [] = bwdAcc v V edges (bwdKindVec V edges lvls hts intRep r) := by
      dsimp [accs, bwdAccs]
      rw [List.getD_eq_getElem _ _ (by simp [hr'.1]), List.getElem_map, List.getElem_range]
      simp [hr]
    have hkp := bwdKind_props hedges hck r
    have hint_same : ∀ u (hu : u < V), intRep.getD u V = r →
        bwdIntTag (h ⟨u, hu⟩) = bwdIntTag (h ⟨r, hr'.1⟩) := fun u hu hir => by
      have heqv := repList_getD_eqvGen (V := V) (pairs := intEdges) hu
      rw [hir] at heqv
      exact htag_eq heqv hu
    constructor
    · intro rA j k hpr
      have hall_p : ∀ u (hu : u < V), intRep.getD u V = r → ∃ ku, h ⟨u, hu⟩ = .pInt rA j ku := by
        intro u hu hir
        have ht := hint_same u hu hir; rw [hpr] at ht
        cases hv : h ⟨u, hu⟩ <;> rw [hv] at ht <;> dsimp [bwdIntTag] at ht <;> cases ht
        exact ⟨_, rfl⟩
      have h0_eq : ∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) →
          compHeight V edges e.1 = 5 → canonLevel V edges e.1 = 0 → intRep.getD e.2 V = r →
          h ⟨e.1, he1⟩ = .dom (rA.2.1 j) := by
        intro e he he1 he2 h5 hl0 hir
        rcases hall_p e.2 he2 hir with ⟨ku, hku⟩
        have hde := h_edge e he; rw [hku] at hde
        rcases digraphEdge_pInt_in hde with ⟨i₁, hi₁, _, h1⟩
        have hlv := (hdg e.1 he1 h5).1; rw [hl0, h1, dgLvl_pVert rA j hi₁] at hlv
        have hP := gadgetPath_isBalanced5 N (pairIndex v rA.1 j)
        rw [OrientedPath.isBalanced5_iff] at hP; dsimp only [N] at hP; rw [gadgetPath_len] at hP
        have hi0 : i₁ = 0 := by
          by_contra hne; by_cases hlt : i₁ < 10 * N + 17
          · have := (hP.2.2.2.1 i₁ (by omega) hlt).1; omega
          · have : i₁ = 10 * numPairs v + 17 := by dsimp [N] at hlt; omega
            rw [this, hP.2.2.1] at hlv; omega
        rw [h1, hi0, pVert_zero]
      have h5_eq : ∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) →
          compHeight V edges e.1 = 5 → canonLevel V edges e.2 = 5 → intRep.getD e.1 V = r →
          h ⟨e.2, he2⟩ = .rel rA := by
        intro e he he1 he2 h5 hl5 hir
        rcases hall_p e.1 he1 hir with ⟨ku, hku⟩
        have hde := h_edge e he; rw [hku] at hde
        rcases digraphEdge_pInt_out hde with ⟨i₂, hi₂, _, h2⟩
        have hht2 := (hspec.2.2.2.2.1 e.1 e.2 he1 he2
          (Relation.EqvGen.rel _ _ ⟨he1, he2, Or.inl he⟩)).symm.trans h5
        have hlv := (hdg e.2 he2 hht2).1; rw [hl5, h2, dgLvl_pVert rA j hi₂] at hlv
        have hP := gadgetPath_isBalanced5 N (pairIndex v rA.1 j)
        rw [OrientedPath.isBalanced5_iff] at hP; dsimp only [N] at hP; rw [gadgetPath_len] at hP
        have hiL : i₂ = 10 * N + 17 := by
          by_contra hne; by_cases h0 : i₂ = 0
          · rw [h0, hP.2.1] at hlv; omega
          · have := (hP.2.2.2.1 i₂ (by omega) (by omega)).2; omega
        rw [h2, hiL, pVert_last]
      refine ⟨?_, h0_eq, h5_eq⟩
      rw [hacc_eq, mem_bwdAcc_iff]
      refine ⟨(pairIndex v rA.1 j).isLt, ?_⟩
      rw [pathAccepts_eq_true_iff hedges hkp.2.1]
      let kind := bwdKindVec V edges lvls hts intRep r
      let hP := gadgetPath_isBalanced5 N (pairIndex v rA.1 j)
      let hmap (u : ℕ) : ℕ :=
        if hu : u < V then
          if hku : kind.getD u 6 ≠ 6 then
            if hl0 : canonLevel V edges u = 0 then 0
            else if hl5 : canonLevel V edges u = 5 then 10 * N + 17
            else
              (Classical.choose (hall_p u hu ((hkp.2.2.1 u hu hku).1
                ⟨by have := hspec.1 u hu; omega, by have := hspec.1 u hu; omega⟩))).val + 1
          else 0
        else 0
      have hmap_vert : ∀ u (hu : u < V), kind.getD u 6 ≠ 6 →
          h ⟨u, hu⟩ = pVert rA j (hmap u) := fun u hu hku => by
        have hht5 := (hkp.1 u hu hku).2
        by_cases hl0 : canonLevel V edges u = 0
        · rcases (hkp.2.2.1 u hu hku).2.1 hl0 with ⟨e, he, rfl, hir⟩
          have h0 := h0_eq e he (hedges e he).1 (hedges e he).2 hht5 hl0 hir
          simp only [hmap, hu, eq_true hku, hl0, ↓reduceDIte]; rw [pVert_zero]; exact h0
        · by_cases hl5 : canonLevel V edges u = 5
          · rcases (hkp.2.2.1 u hu hku).2.2 hl5 with ⟨e, he, rfl, hir⟩
            have hht1 := (hspec.2.2.2.2.1 e.1 e.2 (hedges e he).1 (hedges e he).2
              (Relation.EqvGen.rel _ _ ⟨(hedges e he).1, (hedges e he).2, Or.inl he⟩)).trans hht5
            have h5 := h5_eq e he (hedges e he).1 (hedges e he).2 hht1 hl5 hir
            have h50 : (5 : ℕ) ≠ 0 := by omega
            simp only [hmap, hu, eq_true hku, hl5, h50, ↓reduceDIte]; rw [pVert_last]; exact h5
          · have hir := (hkp.2.2.1 u hu hku).1 ⟨by have := hspec.1 u hu; omega,
              by have := hspec.1 u hu; omega⟩
            have hsp := Classical.choose_spec (hall_p u hu hir)
            simp only [hmap, hu, eq_true hku, hl0, hl5, ↓reduceDIte]
            rw [pVert_interior rA j (by omega) (by
              have := (Classical.choose (hall_p u hu hir)).isLt; omega)]
            exact hsp
      have hmap_le : ∀ u < V, kind.getD u 6 ≠ 6 → hmap u ≤ 10 * N + 17 := fun u hu hku => by
        simp only [hmap, hu, eq_true hku, ↓reduceDIte]; split_ifs
        · omega
        · exact le_rfl
        · have hir := (hkp.2.2.1 u hu hku).1
            ⟨by have := hspec.1 u hu; omega, by have := hspec.1 u hu; omega⟩
          have := (Classical.choose (hall_p u hu hir)).isLt; omega
      refine ⟨hmap, fun u hu hku => ?_, fun u hu hk0 => ?_, fun u hu hk5 => ?_,
        fun e he hk1 hk2 => ?_⟩
      · rw [gadgetPath_len]
        refine ⟨hmap_le u hu hku, ?_⟩
        rw [← dgLvl_pVert rA j (hmap_le u hu hku), ← hmap_vert u hu hku,
          (hdg u hu (hkp.1 u hu hku).2).1, (hkp.1 u hu hku).1]
      · have hne : kind.getD u 6 ≠ 6 := by dsimp only [kind, lvls, hts, intRep, intEdges]; omega
        have hl0 : canonLevel V edges u = 0 := by rw [← (hkp.1 u hu hne).1, hk0]
        simp only [hmap, hu, eq_true hne, hl0, ↓reduceDIte]
      · have hne : kind.getD u 6 ≠ 6 := by dsimp only [kind, lvls, hts, intRep, intEdges]; omega
        have hl5 : canonLevel V edges u = 5 := by rw [← (hkp.1 u hu hne).1, hk5]
        have h50 : (5 : ℕ) ≠ 0 := by omega
        rw [gadgetPath_len]; simp only [hmap, hu, eq_true hne, hl5, h50, ↓reduceDIte]; rfl
      · have hde := h_edge e he
        rw [hmap_vert e.1 (hedges e he).1 hk1, hmap_vert e.2 (hedges e he).2 hk2] at hde
        have hle1 := hmap_le e.1 (hedges e he).1 hk1
        have hle2 := hmap_le e.2 (hedges e he).2 hk2
        have hmid : (0 < hmap e.1 ∧ hmap e.1 < 10 * N + 17) ∨
            (0 < hmap e.2 ∧ hmap e.2 < 10 * N + 17) := by
          have hl1 := dgLvl_pVert rA j hle1; have hl2 := dgLvl_pVert rA j hle2
          rw [← hmap_vert e.1 (hedges e he).1 hk1, (hdg e.1 (hedges e he).1
            (hkp.1 e.1 (hedges e he).1 hk1).2).1] at hl1
          rw [← hmap_vert e.2 (hedges e he).2 hk2, (hdg e.2 (hedges e he).2
            (hkp.1 e.2 (hedges e he).2 hk2).2).1] at hl2
          have hstep := hspec.2.1 e he
          rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
          by_cases hm1 : hmap e.1 = 0
          · right
            have hw0 : 0 < hmap e.2 := by
              by_contra h0; have : hmap e.2 = 0 := by omega
              rw [hm1, hP.2.1] at hl1; rw [this, hP.2.1] at hl2; omega
            have hwL : hmap e.2 < 10 * N + 17 := by
              by_contra hL; have : hmap e.2 = 10 * N + 17 := by omega
              rw [hm1, hP.2.1] at hl1; rw [this, hP.2.2.1] at hl2; omega
            exact ⟨hw0, hwL⟩
          · by_cases hm1L : hmap e.1 = 10 * N + 17
            · rw [hm1L, hP.2.2.1] at hl1; have := hspec.1 e.2 (hedges e he).2; omega
            · exact Or.inl ⟨by omega, by omega⟩
        rcases hmid with ⟨ha0, haL⟩ | ⟨hb0, hbL⟩
        · rw [pVert_interior rA j ha0 haL] at hde
          rcases digraphEdge_pInt_out hde with ⟨i₂, hi₂, hedge', h2⟩
          have hEq := pVert_injective rA j hle2 hi₂ h2
          rw [← hEq, show hmap e.1 - 1 + 1 = hmap e.1 by omega] at hedge'; exact hedge'
        · rw [pVert_interior rA j hb0 hbL] at hde
          rcases digraphEdge_pInt_in hde with ⟨i₁, hi₁, hedge', h1⟩
          have hEq := pVert_injective rA j hle1 hi₁ h1
          rw [← hEq, show hmap e.2 - 1 + 1 = hmap e.2 by omega] at hedge'; exact hedge'
    · intro aA rA q x₁ y₁ hl hqr
      have hall_q : ∀ u (hu : u < V), intRep.getD u V = r →
          ∃ (xy : Fin (10 * N + 16) × Fin (10 * N + 16)), ∃ hl₂,
            h ⟨u, hu⟩ = .qInt aA rA q xy.1 xy.2 hl₂ := by
        intro u hu hir
        have ht := hint_same u hu hir; rw [hqr] at ht
        cases hv : h ⟨u, hu⟩ <;> rw [hv] at ht <;> dsimp [bwdIntTag] at ht <;> cases ht
        exact ⟨(_, _), _, rfl⟩
      have h0_eq : ∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) →
          compHeight V edges e.1 = 5 → canonLevel V edges e.1 = 0 → intRep.getD e.2 V = r →
          h ⟨e.1, he1⟩ = .dom aA := by
        intro e he he1 he2 h5 hl0 hir
        rcases hall_q e.2 he2 hir with ⟨xy, hlu, hku⟩
        have hde := h_edge e he; rw [hku] at hde
        rcases digraphEdge_qInt_in hde with ⟨i₁, j₁, hi₁, hj₁, h₁, _, _, h1⟩
        have hlv := (hdg e.1 he1 h5).1; rw [hl0, h1, dgLvl_qVert aA rA q hi₁ hj₁ h₁] at hlv
        have hP := gadgetPath_isBalanced5 N q.fst
        rw [OrientedPath.isBalanced5_iff] at hP; dsimp only [N] at hP; rw [gadgetPath_len] at hP
        have hi0 : i₁ = 0 := by
          by_contra hne; by_cases hlt : i₁ < 10 * N + 17
          · have := (hP.2.2.2.1 i₁ (by omega) hlt).1; omega
          · have : i₁ = 10 * numPairs v + 17 := by dsimp [N] at hlt; omega
            rw [this, hP.2.2.1] at hlv; omega
        subst hi0; rw [h1, qVert_zero]
      have h5_eq : ∀ e ∈ edges, (he1 : e.1 < V) → (he2 : e.2 < V) →
          compHeight V edges e.1 = 5 → canonLevel V edges e.2 = 5 → intRep.getD e.1 V = r →
          h ⟨e.2, he2⟩ = .rel rA := by
        intro e he he1 he2 h5 hl5 hir
        rcases hall_q e.1 he1 hir with ⟨xy, hlu, hku⟩
        have hde := h_edge e he; rw [hku] at hde
        rcases digraphEdge_qInt_out hde with ⟨i₂, j₂, hi₂, hj₂, h₂, _, _, h2⟩
        have hht2 := (hspec.2.2.2.2.1 e.1 e.2 he1 he2
          (Relation.EqvGen.rel _ _ ⟨he1, he2, Or.inl he⟩)).symm.trans h5
        have hlv := (hdg e.2 he2 hht2).1; rw [hl5, h2, dgLvl_qVert aA rA q hi₂ hj₂ h₂] at hlv
        have hP := gadgetPath_isBalanced5 N q.fst
        rw [OrientedPath.isBalanced5_iff] at hP; dsimp only [N] at hP; rw [gadgetPath_len] at hP
        have hiL : i₂ = 10 * N + 17 := by
          by_contra hne; by_cases h0 : i₂ = 0
          · rw [h0, hP.2.1] at hlv; omega
          · have := (hP.2.2.2.1 i₂ (by omega) (by omega)).2; omega
        subst hiL; rw [h2, qVert_last]
      let kind := bwdKindVec V edges lvls hts intRep r
      let xyFun (u : ℕ) (hu : u < V) (hku : kind.getD u 6 ≠ 6)
          (hl0 : canonLevel V edges u ≠ 0) (hl5 : canonLevel V edges u ≠ 5) :
          Fin (10 * N + 16) × Fin (10 * N + 16) :=
        Classical.choose (hall_q u hu ((hkp.2.2.1 u hu hku).1
          ⟨by have := hspec.1 u hu; omega, by have := hspec.1 u hu; omega⟩))
      have hxy_spec : ∀ u (hu : u < V) (hku : kind.getD u 6 ≠ 6)
          (hl0 : canonLevel V edges u ≠ 0) (hl5 : canonLevel V edges u ≠ 5),
          ∃ hl₂, h ⟨u, hu⟩ = .qInt aA rA q (xyFun u hu hku hl0 hl5).1
            (xyFun u hu hku hl0 hl5).2 hl₂ := fun u hu hku hl0 hl5 =>
        Classical.choose_spec (hall_q u hu ((hkp.2.2.1 u hu hku).1
          ⟨by have := hspec.1 u hu; omega, by have := hspec.1 u hu; omega⟩))
      let h1 (u : ℕ) : ℕ :=
        if hu : u < V then
          if hku : kind.getD u 6 ≠ 6 then
            if hl0 : canonLevel V edges u = 0 then 0
            else if hl5 : canonLevel V edges u = 5 then 10 * N + 17
            else (xyFun u hu hku hl0 hl5).1.val + 1
          else 0
        else 0
      let h2 (u : ℕ) : ℕ :=
        if hu : u < V then
          if hku : kind.getD u 6 ≠ 6 then
            if hl0 : canonLevel V edges u = 0 then 0
            else if hl5 : canonLevel V edges u = 5 then 10 * N + 17
            else (xyFun u hu hku hl0 hl5).2.val + 1
          else 0
        else 0
      have hh1_le : ∀ u (hu : u < V), kind.getD u 6 ≠ 6 → h1 u ≤ 10 * N + 17 := fun u hu hku => by
        simp only [h1, hu, eq_true hku, ↓reduceDIte]; split_ifs with hl0 hl5
        · omega
        · exact le_rfl
        · have := (xyFun u hu hku hl0 hl5).1.isLt; omega
      have hh2_le : ∀ u (hu : u < V), kind.getD u 6 ≠ 6 → h2 u ≤ 10 * N + 17 := fun u hu hku => by
        simp only [h2, hu, eq_true hku, ↓reduceDIte]; split_ifs with hl0 hl5
        · omega
        · exact le_rfl
        · have := (xyFun u hu hku hl0 hl5).2.isLt; omega
      have hhlvl : ∀ u (hu : u < V) (hku : kind.getD u 6 ≠ 6),
          (gadgetPath N q.fst).lvl (h1 u) = (gadgetPath N q.snd).lvl (h2 u) := fun u hu hku => by
        have hP1 := gadgetPath_isBalanced5 N q.fst; have hP2 := gadgetPath_isBalanced5 N q.snd
        rw [OrientedPath.isBalanced5_iff] at hP1 hP2; rw [gadgetPath_len] at hP1 hP2
        by_cases hl0 : canonLevel V edges u = 0
        · simp only [h1, h2, hu, eq_true hku, hl0, ↓reduceDIte]; rw [hP1.2.1, hP2.2.1]
        · by_cases hl5 : canonLevel V edges u = 5
          · have h50 : (5 : ℕ) ≠ 0 := by omega
            simp only [h1, h2, hu, eq_true hku, hl5, h50, ↓reduceDIte]; rw [hP1.2.2.1, hP2.2.2.1]
          · simp only [h1, h2, hu, eq_true hku, hl0, hl5, ↓reduceDIte]
            rcases hxy_spec u hu hku hl0 hl5 with ⟨hl₂, _⟩; exact hl₂
      have hq_vert : ∀ u (hu : u < V) (hku : kind.getD u 6 ≠ 6),
          h ⟨u, hu⟩ = qVert aA rA q (h1 u) (h2 u) (hh1_le u hu hku) (hh2_le u hu hku)
            (hhlvl u hu hku) := fun u hu hku => by
        have hht5 := (hkp.1 u hu hku).2
        by_cases hl0 : canonLevel V edges u = 0
        · rcases (hkp.2.2.1 u hu hku).2.1 hl0 with ⟨e, he, rfl, hir⟩
          have heq0 := h0_eq e he (hedges e he).1 (hedges e he).2 hht5 hl0 hir
          simp only [h1, h2, hu, eq_true hku, hl0, ↓reduceDIte]; rw [qVert_zero]; exact heq0
        · by_cases hl5 : canonLevel V edges u = 5
          · rcases (hkp.2.2.1 u hu hku).2.2 hl5 with ⟨e, he, rfl, hir⟩
            have hht1 := (hspec.2.2.2.2.1 e.1 e.2 (hedges e he).1 (hedges e he).2
              (Relation.EqvGen.rel _ _ ⟨(hedges e he).1, (hedges e he).2, Or.inl he⟩)).trans hht5
            have heq5 := h5_eq e he (hedges e he).1 (hedges e he).2 hht1 hl5 hir
            have h50 : (5 : ℕ) ≠ 0 := by omega
            simp only [h1, h2, hu, eq_true hku, hl5, h50, ↓reduceDIte]; rw [qVert_last]; exact heq5
          · rcases hxy_spec u hu hku hl0 hl5 with ⟨hl₂, hsp⟩
            have hne0 : (xyFun u hu hku hl0 hl5).1.val + 1 ≠ 0 := by omega
            have hneL : (xyFun u hu hku hl0 hl5).1.val + 1 ≠ 10 * N + 17 := by
              have := (xyFun u hu hku hl0 hl5).1.isLt; omega
            have hle1' : (xyFun u hu hku hl0 hl5).1.val + 1 ≤ 10 * N + 17 := by omega
            have hle2' : (xyFun u hu hku hl0 hl5).2.val + 1 ≤ 10 * N + 17 := by
              have := (xyFun u hu hku hl0 hl5).2.isLt; omega
            rcases qVert_interior aA rA q hne0 hneL hle1' hle2' hl₂ with ⟨_, _, hqv⟩
            rw [hsp]; simp only [h1, h2, hu, eq_true hku, hl0, hl5, ↓reduceDIte]; rw [hqv]
            have hqeq : ∀ (a b c d : Fin (10 * N + 16)) ha hb, a = c → b = d →
                DigraphVertex.qInt aA rA q a b ha = .qInt aA rA q c d hb := by
              rintro _ _ _ _ _ _ rfl rfl; rfl
            exact hqeq _ _ _ _ _ _ (Fin.ext (by dsimp)) (Fin.ext (by dsimp))
      have hq_edges : ∀ e ∈ edges, (hk1 : kind.getD e.1 6 ≠ 6) → (hk2 : kind.getD e.2 6 ≠ 6) →
          (gadgetPath N q.fst).Edge (h1 e.1) (h1 e.2) ∧
          (gadgetPath N q.snd).Edge (h2 e.1) (h2 e.2) := by
        intro e he hk1 hk2
        have hde := h_edge e he
        rw [hq_vert e.1 (hedges e he).1 hk1, hq_vert e.2 (hedges e he).2 hk2] at hde
        have hP1 := gadgetPath_isBalanced5 N q.fst
        rw [OrientedPath.isBalanced5_iff] at hP1; rw [gadgetPath_len] at hP1
        have hmid : (h1 e.1 ≠ 0 ∧ h1 e.1 ≠ 10 * N + 17) ∨
            (h1 e.2 ≠ 0 ∧ h1 e.2 ≠ 10 * N + 17) := by
          have hl1 := dgLvl_qVert aA rA q (hh1_le e.1 (hedges e he).1 hk1)
            (hh2_le e.1 (hedges e he).1 hk1) (hhlvl e.1 (hedges e he).1 hk1)
          have hl2 := dgLvl_qVert aA rA q (hh1_le e.2 (hedges e he).2 hk2)
            (hh2_le e.2 (hedges e he).2 hk2) (hhlvl e.2 (hedges e he).2 hk2)
          rw [← hq_vert e.1 (hedges e he).1 hk1, (hdg e.1 (hedges e he).1
            (hkp.1 e.1 (hedges e he).1 hk1).2).1] at hl1
          rw [← hq_vert e.2 (hedges e he).2 hk2, (hdg e.2 (hedges e he).2
            (hkp.1 e.2 (hedges e he).2 hk2).2).1] at hl2
          have hstep := hspec.2.1 e he
          by_cases hm1 : h1 e.1 = 0
          · right
            have hw0 : h1 e.2 ≠ 0 := by
              intro h0; rw [hm1, hP1.2.1] at hl1; rw [h0, hP1.2.1] at hl2; omega
            refine ⟨hw0, fun hwL => ?_⟩
            rw [hm1, hP1.2.1] at hl1; rw [hwL, hP1.2.2.1] at hl2; omega
          · by_cases hm1L : h1 e.1 = 10 * N + 17
            · rw [hm1L, hP1.2.2.1] at hl1; have := hspec.1 e.2 (hedges e he).2; omega
            · exact Or.inl ⟨hm1, hm1L⟩
        rcases hmid with ⟨ha0, haL⟩ | ⟨hb0, hbL⟩
        · rcases qVert_interior aA rA q ha0 haL (hh1_le e.1 (hedges e he).1 hk1)
            (hh2_le e.1 (hedges e he).1 hk1) (hhlvl e.1 (hedges e he).1 hk1) with ⟨hj0, _, hqv⟩
          rw [hqv] at hde
          rcases digraphEdge_qInt_out hde with ⟨i₂, j₂, hi₂, hj₂, h₂, he1, he2, h2eq⟩
          rcases qVert_injective aA rA q (hh1_le e.2 (hedges e he).2 hk2) hi₂
            (hh2_le e.2 (hedges e he).2 hk2) hj₂ (hhlvl e.2 (hedges e he).2 hk2) h₂ h2eq with
            ⟨ha2, hb2⟩
          rw [← ha2, show h1 e.1 - 1 + 1 = h1 e.1 by omega] at he1
          rw [← hb2, show h2 e.1 - 1 + 1 = h2 e.1 by omega] at he2; exact ⟨he1, he2⟩
        · rcases qVert_interior aA rA q hb0 hbL (hh1_le e.2 (hedges e he).2 hk2)
            (hh2_le e.2 (hedges e he).2 hk2) (hhlvl e.2 (hedges e he).2 hk2) with ⟨hj0, _, hqv⟩
          rw [hqv] at hde
          rcases digraphEdge_qInt_in hde with ⟨i₁, j₁, hi₁, hj₁, h₁, he1, he2, h1eq⟩
          rcases qVert_injective aA rA q (hh1_le e.1 (hedges e he).1 hk1) hi₁
            (hh2_le e.1 (hedges e he).1 hk1) hj₁ (hhlvl e.1 (hedges e he).1 hk1) h₁ h1eq with
            ⟨ha1, hb1⟩
          rw [← ha1, show h1 e.2 - 1 + 1 = h1 e.2 by omega] at he1
          rw [← hb1, show h2 e.2 - 1 + 1 = h2 e.2 by omega] at he2; exact ⟨he1, he2⟩
      refine ⟨?_, ?_, h0_eq, h5_eq⟩
      · rw [hacc_eq, mem_bwdAcc_iff]
        refine ⟨q.fst.isLt, ?_⟩
        rw [pathAccepts_eq_true_iff hedges hkp.2.1]
        refine ⟨h1, fun u hu hku => ⟨by rw [gadgetPath_len]; exact hh1_le u hu hku, ?_⟩,
          fun u hu hk0 => by
            have hne : kind.getD u 6 ≠ 6 := by dsimp only [kind, lvls, hts, intRep, intEdges]; omega
            have hl0 : canonLevel V edges u = 0 := by rw [← (hkp.1 u hu hne).1, hk0]
            simp only [h1, hu, eq_true hne, hl0, ↓reduceDIte],
          fun u hu hk5 => by
            have hne : kind.getD u 6 ≠ 6 := by dsimp only [kind, lvls, hts, intRep, intEdges]; omega
            have hl5 : canonLevel V edges u = 5 := by rw [← (hkp.1 u hu hne).1, hk5]
            have h50 : (5 : ℕ) ≠ 0 := by omega
            rw [gadgetPath_len]; simp only [h1, hu, eq_true hne, hl5, h50, ↓reduceDIte]; rfl,
          fun e he hk1 hk2 => (hq_edges e he hk1 hk2).1⟩
        rw [← dgLvl_qVert aA rA q (hh1_le u hu hku) (hh2_le u hu hku) (hhlvl u hu hku),
          ← hq_vert u hu hku, (hdg u hu (hkp.1 u hu hku).2).1, (hkp.1 u hu hku).1]
      · rw [hacc_eq, mem_bwdAcc_iff]
        refine ⟨q.snd.isLt, ?_⟩
        rw [pathAccepts_eq_true_iff hedges hkp.2.1]
        refine ⟨h2, fun u hu hku => ⟨by rw [gadgetPath_len]; exact hh2_le u hu hku, ?_⟩,
          fun u hu hk0 => by
            have hne : kind.getD u 6 ≠ 6 := by dsimp only [kind, lvls, hts, intRep, intEdges]; omega
            have hl0 : canonLevel V edges u = 0 := by rw [← (hkp.1 u hu hne).1, hk0]
            simp only [h2, hu, eq_true hne, hl0, ↓reduceDIte],
          fun u hu hk5 => by
            have hne : kind.getD u 6 ≠ 6 := by dsimp only [kind, lvls, hts, intRep, intEdges]; omega
            have hl5 : canonLevel V edges u = 5 := by rw [← (hkp.1 u hu hne).1, hk5]
            have h50 : (5 : ℕ) ≠ 0 := by omega
            rw [gadgetPath_len]; simp only [h2, hu, eq_true hne, hl5, h50, ↓reduceDIte]; rfl,
          fun e he hk1 hk2 => (hq_edges e he hk1 hk2).2⟩
        rw [← hhlvl u hu hku,
          ← dgLvl_qVert aA rA q (hh1_le u hu hku) (hh2_le u hu hku) (hhlvl u hu hku),
          ← hq_vert u hu hku, (hdg u hu (hkp.1 u hu hku).2).1, (hkp.1 u hu hku).1]
  -- Level-5 relation tag on `0 .. 2*V - 1`
  let relTag (w : ℕ) : Option (PosRel v A) :=
    if hw : w < V then
      match h ⟨w, hw⟩ with
      | .rel rA => some rA
      | _ => none
    else if hw2 : w < 2 * V then
      bwdIntRel (h ⟨w - V, by omega⟩)
    else none
  have hrelTag_eq : ∀ {x y}, Relation.EqvGen (EdgeAdj (2 * V) vPairs) x y →
      relTag x = relTag y := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      have hdir_step : ∀ p q, (p, q) ∈ vPairs → relTag p = relTag q := by
        intro p q hpq
        dsimp [vPairs, bwdVPairs] at hpq
        rw [List.mem_map] at hpq
        rcases hpq with ⟨e, he_f, hpair⟩
        rw [List.mem_filter] at he_f
        rcases he_f with ⟨he, hcond⟩
        simp only [decide_eq_true_eq] at hcond
        have h1 := hedges e he
        rw [hhts_get e.1 h1.1, hlvls_get e.1 h1.1, hlvls_get e.2 h1.2] at hcond
        have hp : p = V + intRep.getD e.1 V := (congrArg Prod.fst hpair).symm
        have hq : q = e.2 := (congrArg Prod.snd hpair).symm
        subst hp; subst hq
        have hr_lt : intRep.getD e.1 V < V := repList_getD_lt h1.1
        have hr_is : bwdIsIntRep V lvls hts intRep (intRep.getD e.1 V) = true :=
          hint_rep_is e.1 h1.1 hcond.1 (by omega) (by omega)
        have hrt_p : relTag (V + intRep.getD e.1 V) = bwdIntRel (h ⟨intRep.getD e.1 V, hr_lt⟩) := by
          have hge : ¬ (V + intRep.getD e.1 V < V) := by omega
          have hlt2 : V + intRep.getD e.1 V < 2 * V := by omega
          simp only [relTag, hge, hlt2, ↓reduceDIte,
            show V + intRep.getD e.1 V - V = intRep.getD e.1 V by omega]
        rw [hrt_p]
        rcases hdg (intRep.getD e.1 V) hr_lt (hisInt_props _ hr_is).2.1 with ⟨hlvr, hnp4r⟩
        have hl1r := (hisInt_props _ hr_is).2.2.1
        have hl4r := (hisInt_props _ hr_is).2.2.2.1
        cases hvr : h ⟨intRep.getD e.1 V, hr_lt⟩ with
        | dom _ => rw [hvr] at hlvr; simp only [dgLvl_dom] at hlvr; omega
        | rel _ => rw [hvr] at hlvr; simp only [dgLvl_rel] at hlvr; omega
        | p4 _ => exact (hnp4r (by rw [hvr]; trivial)).elim
        | pInt rA j k =>
          have h5 := ((hacc_char _ hr_is).1 rA j k hvr).2.2 e he h1.1 h1.2 hcond.1 hcond.2.2 rfl
          simp only [relTag, bwdIntRel, h1.2, ↓reduceDIte, h5]
        | qInt aA rA q' x₁ y₁ hl =>
          have h5 := ((hacc_char _ hr_is).2 aA rA q' x₁ y₁ hl hvr).2.2.2 e he h1.1 h1.2
            hcond.1 hcond.2.2 rfl
          simp only [relTag, bwdIntRel, h1.2, ↓reduceDIte, h5]
      rcases hab.2.2 with hdir | hdir
      · exact hdir_step a b hdir
      · exact (hdir_step b a hdir).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  -- Singleton `bwdAcc` forces `h r = .pInt rA j k` with `pairIndex v rA.1 j = c`
  have hsingle_p : ∀ r (hr : bwdIsIntRep V lvls hts intRep r = true),
      (accs.getD r []).length = 1 →
      ∃ (rA : PosRel v A) (j : Fin (v.arity rA.1)) (k : Fin (10 * N + 16)),
        h ⟨r, (hisInt_props r hr).1⟩ = .pInt rA j k ∧
        (accs.getD r []).headD 0 = (pairIndex v rA.1 j).val := by
    intro r hr hlen1
    have hr' := hisInt_props r hr
    rcases hdg r hr'.1 hr'.2.1 with ⟨hlvr, hnp4r⟩
    cases hvr : h ⟨r, hr'.1⟩ with
    | dom _ => rw [hvr] at hlvr; simp only [dgLvl_dom] at hlvr; omega
    | rel _ => rw [hvr] at hlvr; simp only [dgLvl_rel] at hlvr; omega
    | p4 _ => exact (hnp4r (by rw [hvr]; trivial)).elim
    | pInt rA j k =>
      have hmem := ((hacc_char r hr).1 rA j k hvr).1
      cases hlist : accs.getD r [] with
      | nil => rw [hlist] at hlen1; simp at hlen1
      | cons a t =>
        rw [hlist] at hlen1 hmem
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
        subst ht
        simp only [List.mem_singleton] at hmem
        exact ⟨rA, j, k, rfl, hmem.symm⟩
    | qInt aA rA q x₁ y₁ hl =>
      exfalso
      rcases (hacc_char r hr).2 aA rA q x₁ y₁ hl hvr with ⟨hm1, hm2, _⟩
      have hne : q.fst.val ≠ q.snd.val := Nat.ne_of_lt q.lt
      cases hlist : accs.getD r [] with
      | nil => rw [hlist] at hlen1; simp at hlen1
      | cons a t =>
        rw [hlist] at hlen1 hm1 hm2
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
        subst ht
        simp only [List.mem_singleton] at hm1 hm2
        exact hne (hm1.trans hm2.symm)
  -- `bwdValid = true`
  have hvalid : bwdValid v V lvls hts intRep repV forcedRels accs = true := by
    unfold bwdValid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro r hr
      by_cases his : bwdIsIntRep V lvls hts intRep r = true
      · right
        have hr' := hisInt_props r his
        rcases hdg r hr'.1 hr'.2.1 with ⟨hlvr, hnp4r⟩
        cases hvr : h ⟨r, hr'.1⟩ with
        | dom _ => rw [hvr] at hlvr; simp only [dgLvl_dom] at hlvr; omega
        | rel _ => rw [hvr] at hlvr; simp only [dgLvl_rel] at hlvr; omega
        | p4 _ => exact (hnp4r (by rw [hvr]; trivial)).elim
        | pInt rA j k =>
          have hm := ((hacc_char r his).1 rA j k hvr).1
          exact List.length_pos_of_mem hm
        | qInt aA rA q x₁ y₁ hl =>
          have hm := ((hacc_char r his).2 aA rA q x₁ y₁ hl hvr).1
          exact List.length_pos_of_mem hm
      · left; exact Bool.eq_false_iff.mpr his
    · intro r hr
      by_cases his : bwdIsIntRep V lvls hts intRep r = true
      · by_cases hlen1 : (accs.getD r []).length = 1
        · right
          rcases hsingle_p r his hlen1 with ⟨rA, j, k, hpr, hhead⟩
          let cV := repV.getD (V + r) (2 * V)
          have hcV_lt : cV < 2 * V := repList_getD_lt (by omega)
          have hfr_eq : forcedRels.getD cV v.count =
              bwdForcedRelAt v V lvls hts intRep repV accs cV := by
            dsimp [forcedRels]
            rw [List.getD_eq_getElem _ _ (by simp [hcV_lt]), List.getElem_map, List.getElem_range]
          rw [hfr_eq]
          unfold bwdForcedRelAt
          set hits := (List.range V).filter fun r' =>
            bwdIsIntRep V lvls hts intRep r' &&
            decide (repV.getD (V + r') (2 * V) = cV) &&
            decide ((accs.getD r' []).length = 1)
          have hr_mem : r ∈ hits := by
            dsimp [hits]; rw [List.mem_filter]
            exact ⟨List.mem_range.mpr hr, by simp only [his, cV, hlen1, Bool.and_self, decide_true]⟩
          have hne : hits.isEmpty = false := by
            cases hht : hits with
            | nil => rw [hht] at hr_mem; simp at hr_mem
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hhead_mem : hits.headD 0 ∈ hits := by
            cases hht : hits with
            | nil => rw [hht] at hr_mem; simp at hr_mem
            | cons a t => simp [List.headD]
          dsimp [hits] at hhead_mem; rw [List.mem_filter] at hhead_mem
          rcases hhead_mem with ⟨hrm', hcond'⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
          rcases hsingle_p (hits.headD 0) hcond'.1.1 hcond'.2 with ⟨rA', j', k', hpr', hhead'⟩
          have heqvV : Relation.EqvGen (EdgeAdj (2 * V) vPairs) (V + hits.headD 0) (V + r) := by
            have := (repList_getD_eq_iff (V := 2 * V) (pairs := vPairs)
              (by have := List.mem_range.mp hrm'; omega) (by omega)).mp hcond'.1.2
            exact this
          have hrt := hrelTag_eq heqvV
          dsimp [relTag] at hrt
          have hrm'_lt : hits.headD 0 < V := List.mem_range.mp hrm'
          have hge1 : ¬ (V + hits.headD 0 < V) := by omega
          have hlt1 : V + hits.headD 0 < 2 * V := by omega
          have hge2 : ¬ (V + r < V) := by omega
          have hlt2 : V + r < 2 * V := by omega
          simp only [hge1, hlt1, hge2, hlt2, ↓reduceDIte,
            show V + hits.headD 0 - V = hits.headD 0 by omega,
            show V + r - V = r by omega] at hrt
          rw [hpr', hpr] at hrt; dsimp [bwdIntRel] at hrt
          injection hrt with hEqR
          rw [hhead', hhead, bwdRelOfPair_pairIndex, bwdRelOfPair_pairIndex, hEqR]
        · left; right; exact hlen1
      · left; left; exact Bool.eq_false_iff.mpr his
  -- Unfold `bwdReduce` using `hshape`, `hck`, `hvalid`
  have hred : bwdReduce v a_no G =
      (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU)) := by
    unfold bwdReduce
    dsimp only [V, edges, lvls, hts, intEdges, intRep, accs, vPairs, repV, forcedRels,
      uPairs, repU, VU, N] at hck hvalid ⊢
    rw [hshape, hck, hvalid]; rfl
  rw [hred]
  -- Define `f : Fin VU → A` constant on `uPairs`, descending via `repU`
  have hVU_eq : VU = V + 2 * V * N + V := by dsimp [VU]; ring
  let domVal (w : ℕ) : A :=
    if hw : w < V then
      match h ⟨w, hw⟩ with
      | .dom a => a
      | _ => hA.some
    else if hw1 : w < V + 2 * V * N then
      let cV := (w - V) / N
      let c := (w - V) % N
      if hc : c < N then
        match relTag cV with
        | some rA =>
          if hrel : rA.1.val = bwdRelOfPair v c then
            let idx := c - pairOffset v rA.1.val
            if hidx : idx < v.arity rA.1 then rA.2.1 ⟨idx, hidx⟩ else hA.some
          else hA.some
        | none => hA.some
      else hA.some
    else if hw2 : w < VU then
      let r := w - (V + 2 * V * N)
      match h ⟨r, by omega⟩ with
      | .pInt rA j _ => rA.2.1 j
      | .qInt aA _ _ _ _ _ => aA
      | _ => hA.some
    else hA.some
  have hdom_uPairs : ∀ {x y}, Relation.EqvGen (EdgeAdj VU uPairs) x y →
      domVal x = domVal y := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      have hstep : ∀ p q, (p, q) ∈ uPairs → domVal p = domVal q := by
        intro p q hpq
        dsimp [uPairs, bwdUPairs] at hpq
        rw [List.mem_map] at hpq
        rcases hpq with ⟨e, he_f, hpair⟩
        rw [List.mem_filter] at he_f
        rcases he_f with ⟨he, hcond⟩
        simp only [decide_eq_true_eq] at hcond
        have h1 := hedges e he
        rw [hhts_get e.1 h1.1, hlvls_get e.1 h1.1, hlvls_get e.2 h1.2] at hcond
        have hht2 := (hspec.2.2.2.2.1 e.1 e.2 h1.1 h1.2
          (Relation.EqvGen.rel _ _ ⟨h1.1, h1.2, Or.inl he⟩)).symm.trans hcond.1
        have hr_lt : intRep.getD e.2 V < V := repList_getD_lt h1.2
        have hr_is := hint_rep_is e.2 h1.2 hht2 (by omega) (by omega)
        set r := intRep.getD e.2 V
        by_cases hlen1 : (accs.getD r []).length = 1
        · simp only [hlen1, ↓reduceIte] at hpair
          have hp : p = e.1 := (congrArg Prod.fst hpair).symm
          subst hp
          have hq : q = V + repV.getD (V + r) (2 * V) * N + (accs.getD r []).headD 0 :=
            (congrArg Prod.snd hpair).symm
          subst hq
          rcases hsingle_p r hr_is hlen1 with ⟨rA, j, k, hpr, hhead⟩
          have h0 := ((hacc_char r hr_is).1 rA j k hpr).2.1 e he h1.1 h1.2 hcond.1 hcond.2.1 rfl
          have hcV_lt : repV.getD (V + r) (2 * V) < 2 * V := repList_getD_lt (by omega)
          have hrt : relTag (repV.getD (V + r) (2 * V)) = some rA := by
            have heqvV := repList_getD_eqvGen (V := 2 * V) (pairs := vPairs) (u := V + r) (by omega)
            rw [← hrelTag_eq heqvV]
            have hge' : ¬ (V + r < V) := by omega
            have hlt' : V + r < 2 * V := by omega
            simp only [relTag, hge', hlt', ↓reduceDIte, show V + r - V = r by omega, hpr]; rfl
          have hN_pos : 0 < N := Nat.pos_of_ne_zero (by
            intro hN0; have := (pairIndex v rA.1 j).isLt; omega)
          have hsub : V + repV.getD (V + r) (2 * V) * N + (accs.getD r []).headD 0 - V =
              repV.getD (V + r) (2 * V) * N + (pairIndex v rA.1 j).val := by omega
          have hdiv : (repV.getD (V + r) (2 * V) * N + (pairIndex v rA.1 j).val) / N =
              repV.getD (V + r) (2 * V) := by
            rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (pairIndex v rA.1 j).isLt,
              add_zero]
          have hmod : (repV.getD (V + r) (2 * V) * N + (pairIndex v rA.1 j).val) % N =
              (pairIndex v rA.1 j).val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (pairIndex v rA.1 j).isLt]
          have hq_lt1 : V + repV.getD (V + r) (2 * V) * N + (accs.getD r []).headD 0 <
              V + 2 * V * N := by
            have hc_lt : (accs.getD r []).headD 0 < N := hhead ▸ (pairIndex v rA.1 j).isLt
            have hmul : (repV.getD (V + r) (2 * V) + 1) * N ≤ 2 * V * N :=
              Nat.mul_le_mul_right N hcV_lt
            nlinarith
          have hq_ge : ¬ (V + repV.getD (V + r) (2 * V) * N + (accs.getD r []).headD 0 < V) := by
            omega
          have hlt_pi : (pairIndex v rA.1 j).val < N := (pairIndex v rA.1 j).isLt
          simp only [domVal, h1.1, h0, hq_ge, hq_lt1, ↓reduceDIte, hsub, hdiv, hmod,
            hlt_pi, hrt, bwdRelOfPair_pairIndex]
          have hj_eq : (pairIndex v rA.1 j).val - pairOffset v rA.1.val = j.val := by
            simp only [pairIndex_val]; omega
          simp only [hj_eq, j.isLt, ↓reduceDIte]
        · simp only [hlen1, ↓reduceIte] at hpair
          have hp : p = e.1 := (congrArg Prod.fst hpair).symm; subst hp
          have hq : q = V + 2 * V * N + r := (congrArg Prod.snd hpair).symm; subst hq
          have hge1 : ¬ (V + 2 * V * N + r < V) := by omega
          have hge2 : ¬ (V + 2 * V * N + r < V + 2 * V * N) := by omega
          have hlt3 : V + 2 * V * N + r < VU := by omega
          simp only [domVal, h1.1, hge1, hge2, hlt3, ↓reduceDIte,
            show V + 2 * V * N + r - (V + 2 * V * N) = r by omega]
          rcases hdg r hr_lt (hisInt_props r hr_is).2.1 with ⟨hlvr, hnp4r⟩
          have hl1r := (hisInt_props r hr_is).2.2.1; have hl4r := (hisInt_props r hr_is).2.2.2.1
          cases hvr : h ⟨r, hr_lt⟩ with
          | dom _ => rw [hvr] at hlvr; simp only [dgLvl_dom] at hlvr; omega
          | rel _ => rw [hvr] at hlvr; simp only [dgLvl_rel] at hlvr; omega
          | p4 _ => exact (hnp4r (by rw [hvr]; trivial)).elim
          | pInt rA j k =>
            rw [((hacc_char r hr_is).1 rA j k hvr).2.1 e he h1.1 h1.2 hcond.1 hcond.2.1 rfl]
          | qInt aA rA q' x₁ y₁ hl =>
            rw [((hacc_char r hr_is).2 aA rA q' x₁ y₁ hl hvr).2.2.1 e he h1.1 h1.2 hcond.1
              hcond.2.1 rfl]
      rcases hab.2.2 with hdir | hdir
      · exact hstep a b hdir
      · exact (hstep b a hdir).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hrepU_lt : ∀ (i : Fin v.count) (cV : ℕ), cV < 2 * V → ∀ j : Fin (v.arity i),
      repU.getD (V + cV * N + (pairIndex v i j).val) VU < VU := fun i cV hcV j => by
    have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV
    have hlt : V + cV * N + (pairIndex v i j).val < VU := by
      have := (pairIndex v i j).isLt; dsimp [VU]; nlinarith
    exact repList_getD_lt hlt
  let _ : L.Structure (Fin (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU)).1) :=
    v.decode (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU))
  refine ⟨⟨fun u => domVal u.val, fun f _ => isEmptyElim f, fun {n} r x hrel => ?_⟩⟩
  let i : Fin v.count := v.symbol.symm ⟨n, r⟩
  have hsym : v.symbol i = ⟨n, r⟩ := v.symbol.apply_symm_apply _
  have har : v.arity i = n := congrArg Sigma.fst hsym
  let x' : Fin (v.arity i) → Fin VU := fun j => x (Fin.cast har j)
  have hrel' : (v.decode (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU))).RelMap
      (v.symbol i).2 x' := by
    have hcast : ∀ (s : Σ k, L.Relations k) (hs : s = ⟨n, r⟩) (y : Fin s.1 → Fin VU),
        (∀ j, y j = x (Fin.cast (congrArg Sigma.fst hs) j)) →
        (v.decode (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU))).RelMap
          s.2 y := by
      rintro ⟨k, r'⟩ hs y hy; cases hs
      have : y = x := funext hy; rwa [this]
    exact hcast (v.symbol i) hsym x' fun _ => rfl
  rcases (relMap_decode_bwdReduce v V forcedRels repU hrepU_lt i x').mp hrel' with
    ⟨hpos, cV, hcV, hfcV, hx'⟩
  -- Retrieve a singleton `r` in `cV` witnessing `forcedRels.getD cV v.count = i.val`
  have hfr_eq : forcedRels.getD cV v.count = bwdForcedRelAt v V lvls hts intRep repV accs cV := by
    dsimp [forcedRels]
    rw [List.getD_eq_getElem _ _ (by simp [hcV]), List.getElem_map, List.getElem_range]
  rw [hfr_eq] at hfcV
  unfold bwdForcedRelAt at hfcV
  set hits := (List.range V).filter fun r' =>
    bwdIsIntRep V lvls hts intRep r' &&
    decide (repV.getD (V + r') (2 * V) = cV) &&
    decide ((accs.getD r' []).length = 1)
  have hne : hits.isEmpty = false := by
    cases hht : hits.isEmpty with
    | false => rfl
    | true =>
      simp only [hht, ↓reduceIte] at hfcV
      have := i.isLt; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hfcV
  have hhead_mem : hits.headD 0 ∈ hits := by
    cases hht : hits with
    | nil => rw [hht] at hne; cases hne
    | cons a t => exact List.mem_cons_self
  dsimp [hits] at hhead_mem; rw [List.mem_filter] at hhead_mem
  rcases hhead_mem with ⟨hrm', hcond'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
  rcases hsingle_p (hits.headD 0) hcond'.1.1 hcond'.2 with ⟨rA, j0, k0, hpr, hhead⟩
  have hrm'_lt : hits.headD 0 < V := List.mem_range.mp hrm'
  have hrt : relTag cV = some rA := by
    have hlt_hits : V + hits.headD 0 < 2 * V := by omega
    have heqvV : Relation.EqvGen (EdgeAdj (2 * V) vPairs) (V + hits.headD 0) cV := by
      have h0 := repList_getD_eqvGen (V := 2 * V) (pairs := vPairs) hlt_hits
      exact hcond'.1.2 ▸ h0
    rw [← hrelTag_eq heqvV]
    have hge' : ¬ (V + hits.headD 0 < V) := by omega
    have hlt' : V + hits.headD 0 < 2 * V := by omega
    change (if hw : V + hits.headD 0 < V then _ else if hw2 : V + hits.headD 0 < 2 * V then
      bwdIntRel (h ⟨V + hits.headD 0 - V, _⟩) else none) = some rA
    simp only [hge', hlt', ↓reduceDIte]
    have hsub' : (⟨V + hits.headD 0 - V, by omega⟩ : Fin V) = ⟨hits.headD 0, hrm'_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hsub', hpr]; rfl
  have hrA_i : rA.1 = i := by
    rw [hhead, bwdRelOfPair_pairIndex] at hfcV
    exact Fin.ext hfcV
  have hdom_coord : ∀ j : Fin (v.arity i),
      domVal (x' j).val = rA.2.1 (Fin.cast (congrArg v.arity hrA_i.symm) j) := by
    intro j
    rw [hx' j]
    have hlt_slot : V + cV * N + (pairIndex v i j).val < VU := by
      have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV
      have := (pairIndex v i j).isLt; dsimp [VU]; nlinarith
    rw [← hdom_uPairs (repList_getD_eqvGen (V := VU) (pairs := uPairs) hlt_slot)]
    have hlt1 : V + cV * N + (pairIndex v i j).val < V + 2 * V * N := by
      have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV
      have := (pairIndex v i j).isLt; nlinarith
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (by
      intro hN0; have := (pairIndex v i j).isLt; omega)
    have hsub : V + cV * N + (pairIndex v i j).val - V = cV * N + (pairIndex v i j).val := by omega
    have hdiv : (cV * N + (pairIndex v i j).val) / N = cV := by
      rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (pairIndex v i j).isLt, add_zero]
    have hmod : (cV * N + (pairIndex v i j).val) % N = (pairIndex v i j).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (pairIndex v i j).isLt]
    have hge' : ¬ (V + cV * N + (pairIndex v i j).val < V) := by omega
    have hlt_pi : (pairIndex v i j).val < N := (pairIndex v i j).isLt
    have hrA_val : rA.1.val = i.val := congrArg Fin.val hrA_i
    simp only [domVal, hge', hlt1, ↓reduceDIte, hsub, hdiv, hmod, hlt_pi, hrt,
      bwdRelOfPair_pairIndex, hrA_val]
    have hj_eq : (pairIndex v i j).val - pairOffset v i.val = j.val := by
      simp only [pairIndex_val]; omega
    have hcast_rA : ∀ (i' : Fin v.count) (hi' : i' = i) (t : Fin (v.arity i') → A),
        (if hidx : (pairIndex v i j).val - pairOffset v i.val < v.arity i' then
          t ⟨(pairIndex v i j).val - pairOffset v i.val, hidx⟩ else hA.some) =
        t (Fin.cast (congrArg v.arity hi'.symm) j) := by
      rintro _ rfl t; simp only [hj_eq, j.isLt, ↓reduceDIte]; rfl
    exact hcast_rA rA.1 hrA_i rA.2.1
  have hsymA : v.symbol rA.1 = ⟨n, r⟩ := by rw [hrA_i, hsym]
  exact relMap_of_symbol_eq_bwd hsymA rA.2.2.2 fun j => by
    have h := hdom_coord (Fin.cast har.symm j)
    have hcast_x : x' (Fin.cast har.symm j) = x j := rfl
    have hcast_r : rA.2.1 (Fin.cast (congrArg v.arity hrA_i.symm) (Fin.cast har.symm j)) =
        rA.2.1 (Fin.cast (congrArg Sigma.fst hsymA).symm j) := rfl
    rw [hcast_x, hcast_r] at h
    exact h

end PCSP

end Computability

end PaperLib
