module

public import PaperLib.Computability.Complexity.PolyDelay.Defs
public import PaperLib.Computability.Complexity.PolyDelay.FinDigraph
public import PaperLib.Logic.NonClassical.Argumentation.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Combinatorics.Digraph.DirectedClique

/-!
# Greedy Extension and JYP Preorder Step for Maximal Conflict-Free Subsets

This module defines the greedy conflict-free extension operators, parent–child tree transitions,
and stateless preorder traversal step of Johnson, Yannakakis, and Papadimitriou (1988) for
maximal conflict-free vertex subsets (naive extensions) of a finite directed graph
`D : FinDigraph`, and proves their polynomial-time computability on multi-stack Turing machines
(`Turing.FinTM2`), strictly under standard Lean axioms (`0` `sorry`/`axiom`/`native_decide`).

## Main declarations

- `PaperLib.Digraph.canAddVertexWithBase`, `PaperLib.Digraph.extendFromStep`,
  `PaperLib.Digraph.extendFromBits`, `PaperLib.Digraph.length_extendFromBits`,
  `PaperLib.Digraph.firstNaiveBits`, `PaperLib.Digraph.length_firstNaiveBits`,
  `PaperLib.Digraph.prefixExtendBits`.
- `PaperLib.Digraph.childBaseBits`, `PaperLib.Digraph.length_childBaseBits`,
  `PaperLib.Digraph.childCandidateBits`, `PaperLib.Digraph.length_childCandidateBits`.
- `PaperLib.Digraph.parentScanStep`, `PaperLib.Digraph.parentRaw`,
  `PaperLib.Digraph.parentIsSome`, `PaperLib.Digraph.parentIdx`, `PaperLib.Digraph.parentBits`,
  `PaperLib.Digraph.parentOf`, `PaperLib.Digraph.isValidChild`.
- `PaperLib.Digraph.firstChildScanStep`, `PaperLib.Digraph.firstChildRaw`,
  `PaperLib.Digraph.firstChildIsSome`, `PaperLib.Digraph.firstChildIdx`,
  `PaperLib.Digraph.firstValidChildAfter`, `PaperLib.Digraph.climbStep`,
  `PaperLib.Digraph.climbRaw`, `PaperLib.Digraph.nextNaiveBits`,
  `PaperLib.Digraph.naiveEnumStep`.
- `PaperLib.Digraph.computableInPolyTime_extendFromBits`,
  `PaperLib.Digraph.computableInPolyTime_firstNaiveBits`,
  `PaperLib.Digraph.computableInPolyTime_nextNaiveBits`,
  `PaperLib.Digraph.computableInPolyTime_naiveEnumStep`.
- `PaperLib.Digraph.IsNaiveBits`, `PaperLib.Digraph.isNaive_decodeFinSetBool_extendFromBits`,
  `PaperLib.Digraph.isNaive_decodeFinSetBool_firstNaiveBits`, `PaperLib.Digraph.bitsToNatMSB`.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph _root_.Computability PaperLib.Computability

/-! ### 1. Greedy Conflict-Free Extension and JYP Tree Operators -/

/-- Decides whether vertex `k` has no self-loop in `D` and no incident arc (in either direction)
to any vertex `j < k` set in `acc` or any vertex `m < D.1` set in `base`. -/
@[expose] noncomputable def canAddVertexWithBase (D : FinDigraph) (acc base : List Bool) (k : ℕ) :
    Bool :=
  !(finDigraphAdjBool D k k) && ((List.range k).all fun j ↦
      !(acc.getD j false) || (!(finDigraphAdjBool D j k) && !(finDigraphAdjBool D k j))) &&
    ((List.range D.1).all fun m ↦
      !(base.getD m false) || (!(finDigraphAdjBool D m k) && !(finDigraphAdjBool D k m)))

lemma canAddVertexWithBase_def (D : FinDigraph) (acc base : List Bool) (k : ℕ) :
    canAddVertexWithBase D acc base k = (!(finDigraphAdjBool D k k) && ((List.range k).all fun j ↦
        !(acc.getD j false) || (!(finDigraphAdjBool D j k) && !(finDigraphAdjBool D k j))) &&
      ((List.range D.1).all fun m ↦ !(base.getD m false) ||
        (!(finDigraphAdjBool D m k) && !(finDigraphAdjBool D k m)))) := rfl

/-- Single-step transition for `extendFromBits`. -/
@[expose] noncomputable def extendFromStep (p : ((FinDigraph × List Bool) × ℕ) × List Bool) :
    List Bool :=
  p.2 ++ [if p.1.1.2.getD p.1.2 false then true
    else canAddVertexWithBase p.1.1.1 p.2 p.1.1.2 p.1.2]

lemma extendFromStep_def (p : ((FinDigraph × List Bool) × ℕ) × List Bool) :
    extendFromStep p =
      p.2 ++ [if p.1.1.2.getD p.1.2 false then true
        else canAddVertexWithBase p.1.1.1 p.2 p.1.1.2 p.1.2] := rfl

/-- Greedily extends a bit-string `base` on `D : FinDigraph` over vertices `0, 1, ..., D.1 - 1`
via bounded unary iteration, preserving every bit set in `base` and adding compatible vertices in
increasing index order. -/
@[expose] noncomputable def extendFromBits (D : FinDigraph) (base : List Bool) : List Bool :=
  iterUnary extendFromStep (fun _ ↦ []) (D, base) D.1

lemma extendFromBits_def (D : FinDigraph) (base : List Bool) :
    extendFromBits D base = iterUnary extendFromStep (fun _ ↦ []) (D, base) D.1 := rfl

private lemma length_iterUnary_extendFromStep (D : FinDigraph) (base : List Bool) (k : ℕ) :
    (iterUnary extendFromStep (fun _ ↦ []) (D, base) k).length = k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih => simp [iterUnary_succ, extendFromStep, ih]

@[simp, grind =]
theorem length_extendFromBits (D : FinDigraph) (base : List Bool) :
    (extendFromBits D base).length = D.1 := length_iterUnary_extendFromStep D base D.1

/-- Canonical root bit-string `firstNaiveBits D`, obtained by greedily extending the all-`false`
bit-string of length `D.1`. -/
@[expose] noncomputable def firstNaiveBits (D : FinDigraph) : List Bool :=
  extendFromBits D (List.replicate D.1 false)

lemma firstNaiveBits_def (D : FinDigraph) :
    firstNaiveBits D = extendFromBits D (List.replicate D.1 false) := rfl

@[simp, grind =]
theorem length_firstNaiveBits (D : FinDigraph) : (firstNaiveBits D).length = D.1 :=
  length_extendFromBits D _

/-- Prefix-truncated greedy extension
`extendFromBits D (w.take k ++ replicate (D.1 - k) false)`. -/
@[expose] noncomputable def prefixExtendBits (D : FinDigraph) (w : List Bool) (k : ℕ) :
    List Bool :=
  extendFromBits D (w.take k ++ List.replicate (D.1 - k) false)

lemma prefixExtendBits_def (D : FinDigraph) (w : List Bool) (k : ℕ) :
    prefixExtendBits D w k = extendFromBits D (w.take k ++ List.replicate (D.1 - k) false) := rfl

/-- Base bit-string obtained from `w` by forcing vertex `v` in, keeping compatible vertices
`< v`, and clearing vertices `> v`. -/
@[expose] noncomputable def childBaseBits (D : FinDigraph) (w : List Bool) (v : ℕ) : List Bool :=
  (List.range D.1).map fun j ↦ decide (j = v) ||
    (decide (j < v) && w.getD j false && !(finDigraphAdjBool D v j) && !(finDigraphAdjBool D j v))

lemma childBaseBits_def (D : FinDigraph) (w : List Bool) (v : ℕ) :
    childBaseBits D w v = (List.range D.1).map fun j ↦ decide (j = v) ||
      (decide (j < v) && w.getD j false &&
        !(finDigraphAdjBool D v j) && !(finDigraphAdjBool D j v)) := rfl

@[simp, grind =]
theorem length_childBaseBits (D : FinDigraph) (w : List Bool) (v : ℕ) :
    (childBaseBits D w v).length = D.1 := by simp [childBaseBits_def]

/-- Greedy naive extension obtained by forcing `v` into `w`, removing vertices incident to `v`,
and extending via `extendFromBits`. -/
@[expose] noncomputable def childCandidateBits (D : FinDigraph) (w : List Bool) (v : ℕ) :
    List Bool :=
  extendFromBits D (childBaseBits D w v)

lemma childCandidateBits_def (D : FinDigraph) (w : List Bool) (v : ℕ) :
    childCandidateBits D w v = extendFromBits D (childBaseBits D w v) := rfl

@[simp, grind =]
theorem length_childCandidateBits (D : FinDigraph) (w : List Bool) (v : ℕ) :
    (childCandidateBits D w v).length = D.1 := length_extendFromBits D _

/-- Single-step scan for the largest `k < D.1` where `prefixExtendBits D w k` changes. -/
@[expose] noncomputable def parentScanStep (p : ((FinDigraph × List Bool) × ℕ) × List Bool) :
    List Bool :=
  let t₀ := prefixExtendBits p.1.1.1 p.1.1.2 p.1.2
  if decide (t₀ = prefixExtendBits p.1.1.1 p.1.1.2 (p.1.2 + 1)) then p.2
  else true :: (List.replicate p.1.2 false ++ t₀)

lemma parentScanStep_def (p : ((FinDigraph × List Bool) × ℕ) × List Bool) :
    parentScanStep p =
      (let t₀ := prefixExtendBits p.1.1.1 p.1.1.2 p.1.2
       if decide (t₀ = prefixExtendBits p.1.1.1 p.1.1.2 (p.1.2 + 1)) then p.2
       else true :: (List.replicate p.1.2 false ++ t₀)) := rfl

/-- Packed binary accumulator encoding `parentOf D w`. -/
@[expose] noncomputable def parentRaw (D : FinDigraph) (w : List Bool) : List Bool :=
  iterUnary parentScanStep (fun _ ↦ []) (D, w) D.1

lemma parentRaw_def (D : FinDigraph) (w : List Bool) :
    parentRaw D w = iterUnary parentScanStep (fun _ ↦ []) (D, w) D.1 := rfl

/-- Boolean indicator of whether `w` has a JYP parent (`parentOf D w` is `some`). -/
@[expose] noncomputable def parentIsSome (D : FinDigraph) (w : List Bool) : Bool :=
  decide (D.1 < (parentRaw D w).length)

lemma parentIsSome_def (D : FinDigraph) (w : List Bool) :
    parentIsSome D w = decide (D.1 < (parentRaw D w).length) := rfl

/-- Index `v` of the canonical JYP parent of `w` (defaulting to `0` at the root). -/
@[expose] noncomputable def parentIdx (D : FinDigraph) (w : List Bool) : ℕ :=
  (parentRaw D w).length - (D.1 + 1)

lemma parentIdx_def (D : FinDigraph) (w : List Bool) :
    parentIdx D w = (parentRaw D w).length - (D.1 + 1) := rfl

/-- Bit-string of the canonical JYP parent of `w` (when `parentIsSome D w = true`). -/
@[expose] noncomputable def parentBits (D : FinDigraph) (w : List Bool) : List Bool :=
  ((parentRaw D w).reverse.take D.1).reverse

lemma parentBits_def (D : FinDigraph) (w : List Bool) :
    parentBits D w = ((parentRaw D w).reverse.take D.1).reverse := rfl

/-- Canonical JYP tree parent `(p, v)` of `w` (returning `none` at the root
`firstNaiveBits D`). -/
@[expose] noncomputable def parentOf (D : FinDigraph) (w : List Bool) : Option (List Bool × ℕ) :=
  if parentIsSome D w then some (parentBits D w, parentIdx D w) else none

lemma parentOf_def (D : FinDigraph) (w : List Bool) :
    parentOf D w = if parentIsSome D w then some (parentBits D w, parentIdx D w) else none := rfl

/-- Decides whether `v < D.1` is a valid JYP tree child index of `w`. -/
@[expose] noncomputable def isValidChild (D : FinDigraph) (w : List Bool) (v : ℕ) : Bool :=
  decide (v < D.1) && !(finDigraphAdjBool D v v) && !(w.getD v false) &&
    decide (parentOf D (childCandidateBits D w v) = some (w, v))

lemma isValidChild_def (D : FinDigraph) (w : List Bool) (v : ℕ) :
    isValidChild D w v = (decide (v < D.1) && !(finDigraphAdjBool D v v) && !(w.getD v false) &&
      decide (parentOf D (childCandidateBits D w v) = some (w, v))) := rfl

/-- Single-step scan for the smallest valid child index `k ≥ lower` of `w`. -/
@[expose]
noncomputable def firstChildScanStep (p : (((FinDigraph × List Bool) × ℕ) × ℕ) × List Bool) :
    List Bool :=
  if p.2.headD false then p.2
  else if decide (p.1.1.2 ≤ p.1.2) && isValidChild p.1.1.1.1 p.1.1.1.2 p.1.2 then
    true :: List.replicate p.1.2 false else p.2

lemma firstChildScanStep_def (p : (((FinDigraph × List Bool) × ℕ) × ℕ) × List Bool) :
    firstChildScanStep p =
      (if p.2.headD false then p.2
       else if decide (p.1.1.2 ≤ p.1.2) && isValidChild p.1.1.1.1 p.1.1.1.2 p.1.2 then
         true :: List.replicate p.1.2 false else p.2) := rfl

/-- Packed binary accumulator for `firstValidChildAfter D w lower`. -/
@[expose] noncomputable def firstChildRaw (D : FinDigraph) (w : List Bool) (lower : ℕ) :
    List Bool :=
  iterUnary firstChildScanStep (fun _ ↦ []) ((D, w), lower) D.1

lemma firstChildRaw_def (D : FinDigraph) (w : List Bool) (lower : ℕ) :
    firstChildRaw D w lower = iterUnary firstChildScanStep (fun _ ↦ []) ((D, w), lower) D.1 := rfl

/-- Boolean indicator of whether `w` has a valid JYP child index `≥ lower`. -/
@[expose] noncomputable def firstChildIsSome (D : FinDigraph) (w : List Bool) (lower : ℕ) : Bool :=
  (firstChildRaw D w lower).headD false

lemma firstChildIsSome_def (D : FinDigraph) (w : List Bool) (lower : ℕ) :
    firstChildIsSome D w lower = (firstChildRaw D w lower).headD false := rfl

/-- Smallest valid JYP child index `≥ lower` of `w` (defaulting to `0` when none exists). -/
@[expose] noncomputable def firstChildIdx (D : FinDigraph) (w : List Bool) (lower : ℕ) : ℕ :=
  (firstChildRaw D w lower).length - 1

lemma firstChildIdx_def (D : FinDigraph) (w : List Bool) (lower : ℕ) :
    firstChildIdx D w lower = (firstChildRaw D w lower).length - 1 := rfl

/-- Smallest valid JYP child index `v < D.1` of `w` satisfying `lower ≤ v`. -/
@[expose] noncomputable def firstValidChildAfter (D : FinDigraph) (w : List Bool) (lower : ℕ) :
    Option ℕ :=
  if firstChildIsSome D w lower then some (firstChildIdx D w lower) else none

lemma firstValidChildAfter_def (D : FinDigraph) (w : List Bool) (lower : ℕ) :
    firstValidChildAfter D w lower =
      if firstChildIsSome D w lower then some (firstChildIdx D w lower) else none := rfl

/-- Single-step ancestor climb in the stateless preorder traversal of the JYP tree. -/
@[expose] noncomputable def climbStep (p : ((FinDigraph × List Bool) × ℕ) × List Bool) :
    List Bool :=
  let D := p.1.1.1; if p.2.headD false then p.2 else
    let cur := p.2.tail; if parentIsSome D cur then
      let par := parentBits D cur; let idx := parentIdx D cur
      if firstChildIsSome D par (idx + 1) then
        true :: childCandidateBits D par (firstChildIdx D par (idx + 1)) else false :: par
    else p.2

lemma climbStep_def (p : ((FinDigraph × List Bool) × ℕ) × List Bool) :
    climbStep p =
      (let D := p.1.1.1; if p.2.headD false then p.2 else
        let cur := p.2.tail; if parentIsSome D cur then
          let par := parentBits D cur; let idx := parentIdx D cur
          if firstChildIsSome D par (idx + 1) then
            true :: childCandidateBits D par (firstChildIdx D par (idx + 1)) else false :: par
        else p.2) := rfl

/-- Packed binary result of the `D.1`-step ancestor climb from `w`. -/
@[expose] noncomputable def climbRaw (D : FinDigraph) (w : List Bool) : List Bool :=
  iterUnary climbStep (fun q ↦ false :: q.2) (D, w) D.1

lemma climbRaw_def (D : FinDigraph) (w : List Bool) :
    climbRaw D w = iterUnary climbStep (fun q ↦ false :: q.2) (D, w) D.1 := rfl

/-- Next naive extension bit-string after `w` in the stateless preorder traversal of the JYP tree,
or `none` if `w` is the last naive extension. -/
@[expose] noncomputable def nextNaiveBits (D : FinDigraph) (w : List Bool) : Option (List Bool) :=
  if firstChildIsSome D w 0 then some (childCandidateBits D w (firstChildIdx D w 0))
  else let cl := climbRaw D w; if cl.headD false then some cl.tail else none

lemma nextNaiveBits_def (D : FinDigraph) (w : List Bool) : nextNaiveBits D w =
      if firstChildIsSome D w 0 then some (childCandidateBits D w (firstChildIdx D w 0))
      else let cl := climbRaw D w; if cl.headD false then some cl.tail else none := rfl

/-- Incremental step function enumerating all maximal conflict-free vertex subsets of
`D : FinDigraph`, using the current `D.1`-bit characteristic vector `w` as its sole state. -/
@[expose] noncomputable def naiveEnumStep (p : FinDigraph × Option (List Bool)) :
    Option (List Bool × List Bool) :=
  match p.2 with
  | none => let w₀ := firstNaiveBits p.1; some (w₀, w₀)
  | some w => match nextNaiveBits p.1 w with | none => none | some w' => some (w', w')

lemma naiveEnumStep_def (p : FinDigraph × Option (List Bool)) : naiveEnumStep p = match p.2 with
      | none => let w₀ := firstNaiveBits p.1; some (w₀, w₀)
      | some w => match nextNaiveBits p.1 w with | none => none | some w' => some (w', w') := rfl

@[simp, grind =]
lemma naiveEnumStep_none (D : FinDigraph) :
    naiveEnumStep (D, none) = some (firstNaiveBits D, firstNaiveBits D) := rfl

@[simp, grind =]
lemma naiveEnumStep_some (D : FinDigraph) (w : List Bool) :
    naiveEnumStep (D, some w) = (nextNaiveBits D w).map fun w' ↦ (w', w') := by
  cases h : nextNaiveBits D w <;> simp [naiveEnumStep_def, h]

/-! ### 2. Polynomial-Time Computability via Bounded Unary Iteration -/

section PolyTimeCombinators

private noncomputable abbrev eBoolList : List Bool → List Bool := id

private noncomputable abbrev eDigBits : FinDigraph × List Bool → List (Bool ⊕ Bool) :=
  encodeProdList encodeFinDigraph eBoolList

private noncomputable abbrev eDigBitsNat :
    (FinDigraph × List Bool) × ℕ → List ((Bool ⊕ Bool) ⊕ Unit) :=
  encodeProdList eDigBits unaryUnit

private noncomputable abbrev StepEnv := ((FinDigraph × List Bool) × ℕ) × List Bool

private noncomputable abbrev encStepEnv : StepEnv → List (((Bool ⊕ Bool) ⊕ Unit) ⊕ Bool) :=
  encodeProdList eDigBitsNat eBoolList

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea eBoolList f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea eBoolList f) (hg : ComputableInPolyTime ea eBoolList g) :
    ComputableInPolyTime ea eBoolList (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {hb : α → Bool} {hl : α → List Bool}
    (hh : ComputableInPolyTime ea encodeBool hb) (ht : ComputableInPolyTime ea eBoolList hl) :
    ComputableInPolyTime ea eBoolList (fun x ↦ hb x :: hl x) :=
  (hh.prodMk ht).comp computableInPolyTime_list_cons

private lemma plistTake {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fl : α → List Bool}
    {fk : α → ℕ} (hl : ComputableInPolyTime ea eBoolList fl)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea eBoolList (fun x ↦ (fl x).take (fk x)) := by
  have hlen := hl.comp (computableInPolyTime_length eBoolList)
  refine ((psub hlen (psub hlen hk)).build_bool_list (pgetD (pfst.comp hl) psnd)).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply, eBoolList, id_eq]
  rw [show (fl x).length - ((fl x).length - fk x) = min (fk x) (fl x).length by omega]
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi₁
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (lt_of_lt_of_le hi₁ (Nat.min_le_right _ _))]

private lemma plistEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea eBoolList f) (hg : ComputableInPolyTime ea eBoolList g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) := by
  have hlenF := hf.comp (computableInPolyTime_length eBoolList)
  refine ((peq hlenF (hg.comp (computableInPolyTime_length eBoolList))).and
    (hlenF.forall_lt ((pgetD (pfst.comp hf) psnd).beq_bool (pgetD (pfst.comp hg) psnd)))).of_eq
    fun x ↦ ?_
  apply Bool.eq_iff_iff.mpr; dsimp only [Function.comp_apply, eBoolList, id_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨hlen, hall⟩ ↦ List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_,
    fun h ↦ ⟨by simp [h], fun i _ ↦ by simp [h]⟩⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂] using hall i hi₁

private lemma iterateFinDigraph {β βΓ : Type} {eb : β → List βΓ}
    {fD : β → FinDigraph} (hD : ComputableInPolyTime eb encodeFinDigraph fD)
    {init : β → List Bool} (hinit : ComputableInPolyTime eb eBoolList init)
    {step : (β × ℕ) × List Bool → List Bool} (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList eb unaryUnit) eBoolList) eBoolList step)
    (c₁ c₀ : ℕ) (hlen : ∀ y j, j ≤ (fD y).1 →
      (iterUnary step init y j).length ≤ c₁ * (fD y).1 + c₀ + (eb y).length) :
    ComputableInPolyTime eb eBoolList (fun y ↦ iterUnary step init y (fD y).1) := by
  rcases hD.exists_output_length_poly with ⟨BD, hBD⟩
  refine (hD.comp computableInPolyTime_numVertices_finDigraph).iterate_unary hinit hstep
    (Polynomial.C c₁ * BD + Polynomial.X + Polynomial.C c₀) fun y j hj ↦ ?_
  have hd_sq : (fD y).1 ≤ (encodeFinDigraph (fD y)).length := by
    rw [length_encodeFinDigraph]; exact Nat.le_mul_self (fD y).1
  have hd_le := hd_sq.trans (hBD y); have hl := hlen y j hj
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

private lemma computableInPolyTime_canAddVertexWithBase_comp {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fD : α → FinDigraph} {facc fbase : α → List Bool} {fk : α → ℕ}
    (hD : ComputableInPolyTime ea encodeFinDigraph fD)
    (hacc : ComputableInPolyTime ea eBoolList facc)
    (hbase : ComputableInPolyTime ea eBoolList fbase)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ canAddVertexWithBase (fD x) (facc x) (fbase x) (fk x)) := by
  have hadj :=
    (computableInPolyTime_finDigraphAdjBool_comp (pfst.comp hD) psnd (pfst.comp hk)).not.and
      (computableInPolyTime_finDigraphAdjBool_comp (pfst.comp hD) (pfst.comp hk) psnd).not
  exact ((computableInPolyTime_finDigraphAdjBool_comp hD hk hk).not.and
    (hk.forall_lt ((pgetD (pfst.comp hacc) psnd).not.or hadj))).and
    ((hD.comp computableInPolyTime_numVertices_finDigraph).forall_lt
      ((pgetD (pfst.comp hbase) psnd).not.or hadj))

/-- `extendFromBits` is computable in polynomial time. -/
theorem computableInPolyTime_extendFromBits :
    ComputableInPolyTime (encodeProdList encodeFinDigraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p : FinDigraph × List Bool ↦ extendFromBits p.1 p.2) := by
  have hb := ComputableInPolyTime.ite (pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd))
    (pconst true) (computableInPolyTime_canAddVertexWithBase_comp
      (pfst.comp (pfst.comp pfst)) psnd (pfst.comp (pfst.comp psnd)) (pfst.comp psnd))
  refine iterateFinDigraph pfst (pconst [])
    (pappend psnd (hb.comp computableInPolyTime_list_encodeBool_to_list)) 1 0 fun p j _ ↦ ?_
  rw [length_iterUnary_extendFromStep]; omega

/-- `firstNaiveBits` is computable in polynomial time. -/
theorem computableInPolyTime_firstNaiveBits :
    ComputableInPolyTime encodeFinDigraph (id : List Bool → List Bool) firstNaiveBits :=
  ((computableInPolyTime_id encodeFinDigraph).prodMk
    ((computableInPolyTime_numVertices_finDigraph.prodMk (pconst false)).comp
      computableInPolyTime_list_replicate)).comp computableInPolyTime_extendFromBits

private lemma computableInPolyTime_prefixExtendBits :
    ComputableInPolyTime eDigBitsNat eBoolList
      (fun q : (FinDigraph × List Bool) × ℕ ↦ prefixExtendBits q.1.1 q.1.2 q.2) :=
  ((pfst.comp pfst).prodMk (pappend (plistTake (pfst.comp psnd) psnd)
    (((psub ((pfst.comp pfst).comp computableInPolyTime_numVertices_finDigraph) psnd).prodMk
      (pconst false)).comp computableInPolyTime_list_replicate))).comp
    computableInPolyTime_extendFromBits

private lemma computableInPolyTime_childCandidateBits :
    ComputableInPolyTime eDigBitsNat eBoolList
      (fun q : (FinDigraph × List Bool) × ℕ ↦ childCandidateBits q.1.1 q.1.2 q.2) :=
  ((pfst.comp pfst).prodMk
    (((pfst.comp pfst).comp computableInPolyTime_numVertices_finDigraph).build_bool_list
      ((peq psnd (pfst.comp psnd)).or
        ((((plt psnd (pfst.comp psnd)).and (pgetD (pfst.comp (pfst.comp psnd)) psnd)).and
          (computableInPolyTime_finDigraphAdjBool_comp
            (pfst.comp (pfst.comp pfst)) (pfst.comp psnd) psnd).not).and
          (computableInPolyTime_finDigraphAdjBool_comp
            (pfst.comp (pfst.comp pfst)) psnd (pfst.comp psnd)).not)))).comp
    computableInPolyTime_extendFromBits

private lemma length_iterUnary_parentScanStep (D : FinDigraph) (w : List Bool) (j : ℕ) :
    (iterUnary parentScanStep (fun _ ↦ []) (D, w) j).length ≤ D.1 + j + 1 := by
  induction j with
  | zero => simp [iterUnary_zero]
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [parentScanStep]; split_ifs
    · exact ih.trans (by omega)
    · simp only [List.length_cons, List.length_append, List.length_replicate,
        prefixExtendBits, length_extendFromBits]; omega

private lemma computableInPolyTime_parentRaw :
    ComputableInPolyTime eDigBits eBoolList
      (fun p : FinDigraph × List Bool ↦ parentRaw p.1 p.2) := by
  have ht0 : ComputableInPolyTime encStepEnv eBoolList
      (fun q : StepEnv ↦ prefixExtendBits q.1.1.1 q.1.1.2 q.1.2) :=
    pfst.comp computableInPolyTime_prefixExtendBits
  have h11 : ComputableInPolyTime encStepEnv eDigBits (fun q : StepEnv ↦ q.1.1) :=
    pfst.comp pfst
  have ht1 := (h11.prodMk
    ((pfst.comp psnd).comp computableInPolyTime_succ_unary)).comp
    computableInPolyTime_prefixExtendBits
  have hstep : ComputableInPolyTime encStepEnv eBoolList parentScanStep :=
    ComputableInPolyTime.ite (plistEq ht0 ht1) psnd (pcons (pconst true)
      (pappend (((pfst.comp psnd).prodMk (pconst false)).comp
        computableInPolyTime_list_replicate) ht0))
  refine iterateFinDigraph pfst (pconst []) hstep 2 1 fun ⟨D, w⟩ j hj ↦ ?_
  have hlen := length_iterUnary_parentScanStep D w j; dsimp only at hj ⊢; omega

private lemma computableInPolyTime_parentIsSome : ComputableInPolyTime eDigBits encodeBool
    (fun p : FinDigraph × List Bool ↦ parentIsSome p.1 p.2) :=
  plt (pfst.comp computableInPolyTime_numVertices_finDigraph)
    (computableInPolyTime_parentRaw.comp (computableInPolyTime_length eBoolList))

private lemma computableInPolyTime_parentIdx :
    ComputableInPolyTime eDigBits unaryUnit
      (fun p : FinDigraph × List Bool ↦ parentIdx p.1 p.2) :=
  psub (computableInPolyTime_parentRaw.comp (computableInPolyTime_length eBoolList))
    ((pfst.comp computableInPolyTime_numVertices_finDigraph).comp computableInPolyTime_succ_unary)

private lemma computableInPolyTime_parentBits :
    ComputableInPolyTime eDigBits eBoolList
      (fun p : FinDigraph × List Bool ↦ parentBits p.1 p.2) :=
  (plistTake (computableInPolyTime_parentRaw.comp computableInPolyTime_list_reverse)
    (pfst.comp computableInPolyTime_numVertices_finDigraph)).comp
    computableInPolyTime_list_reverse

private lemma computableInPolyTime_isValidChild :
    ComputableInPolyTime eDigBitsNat encodeBool
      (fun q : (FinDigraph × List Bool) × ℕ ↦ isValidChild q.1.1 q.1.2 q.2) := by
  have hcand := (pfst.comp pfst).prodMk computableInPolyTime_childCandidateBits
  have hpeq : ComputableInPolyTime eDigBitsNat encodeBool
      (fun q : (FinDigraph × List Bool) × ℕ ↦
        decide (parentOf q.1.1 (childCandidateBits q.1.1 q.1.2 q.2) = some (q.1.2, q.2))) := by
    refine ((hcand.comp computableInPolyTime_parentIsSome).and
      ((plistEq (hcand.comp computableInPolyTime_parentBits) (pfst.comp psnd)).and
        (peq (hcand.comp computableInPolyTime_parentIdx) psnd))).of_eq fun x ↦ ?_
    cases h : parentIsSome x.1.1 (childCandidateBits x.1.1 x.1.2 x.2) <;>
      simp [parentOf_def, h, Prod.mk.injEq]
  exact (((plt psnd ((pfst.comp pfst).comp computableInPolyTime_numVertices_finDigraph)).and
    (computableInPolyTime_finDigraphAdjBool_comp (pfst.comp pfst) psnd psnd).not).and
    (pgetD (pfst.comp psnd) psnd).not).and hpeq

private lemma length_iterUnary_firstChildScanStep (D : FinDigraph) (w : List Bool) (lower j : ℕ) :
    (iterUnary firstChildScanStep (fun _ ↦ []) ((D, w), lower) j).length ≤ j + 1 := by
  induction j with
  | zero => simp [iterUnary_zero]
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [firstChildScanStep]; split_ifs <;> simp_all <;> omega

private lemma computableInPolyTime_firstChildRaw :
    ComputableInPolyTime (encodeProdList eDigBitsNat unaryUnit) eBoolList
      (fun q : ((FinDigraph × List Bool) × ℕ) × ℕ ↦ firstChildRaw q.1.1.1 q.1.1.2 q.1.2) := by
  let encFC := encodeProdList (encodeProdList eDigBitsNat unaryUnit) eBoolList
  have hk2 : ComputableInPolyTime encFC unaryUnit
      (fun q : (((FinDigraph × List Bool) × ℕ) × ℕ) × List Bool ↦ q.1.2) :=
    pfst.comp psnd
  have hbase : ComputableInPolyTime encFC eDigBits
      (fun q : (((FinDigraph × List Bool) × ℕ) × ℕ) × List Bool ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hval := (hbase.prodMk hk2).comp computableInPolyTime_isValidChild
  have hstep : ComputableInPolyTime encFC eBoolList firstChildScanStep :=
    ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD) psnd
      (ComputableInPolyTime.ite ((ple (pfst.comp (pfst.comp psnd)) hk2).and hval)
        (pcons (pconst true)
          ((hk2.prodMk (pconst false)).comp computableInPolyTime_list_replicate))
        psnd)
  have hD0 : ComputableInPolyTime eDigBitsNat encodeFinDigraph
      (fun q : (FinDigraph × List Bool) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  refine pfst.comp (iterateFinDigraph hD0 (pconst []) hstep 1 1
    fun ⟨⟨D, w⟩, lower⟩ j _ ↦ ?_)
  have hlen := length_iterUnary_firstChildScanStep D w lower j; omega

private lemma length_iterUnary_climbStep (D : FinDigraph) (w : List Bool) (j : ℕ) :
    (iterUnary climbStep (fun q ↦ false :: q.2) (D, w) j).length ≤
      max (w.length + 1) (D.1 + 1) := by
  induction j with
  | zero => simp [iterUnary_zero]
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [climbStep]; split_ifs
    · exact ih
    · simp only [List.length_cons, length_childCandidateBits]; exact le_max_right _ _
    · simp only [parentBits, List.length_cons, List.length_reverse, List.length_take]
      exact (Nat.succ_le_succ (Nat.min_le_left _ _)).trans (le_max_right _ _)
    · exact ih

/-- `nextNaiveBits` is computable in polynomial time. -/
theorem computableInPolyTime_nextNaiveBits :
    ComputableInPolyTime (encodeProdList encodeFinDigraph (id : List Bool → List Bool))
      (encodeOptionList (id : List Bool → List Bool))
      (fun p : FinDigraph × List Bool ↦ nextNaiveBits p.1 p.2) := by
  have hD : ComputableInPolyTime encStepEnv encodeFinDigraph (fun q : StepEnv ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hcur : ComputableInPolyTime encStepEnv eBoolList (fun q : StepEnv ↦ q.2.tail) :=
    psnd.comp computableInPolyTime_list_tail
  have hDcur := hD.prodMk hcur
  have hpar := hDcur.comp computableInPolyTime_parentBits
  have hidx1 := (hDcur.comp computableInPolyTime_parentIdx).comp computableInPolyTime_succ_unary
  have hzero : ComputableInPolyTime encStepEnv unaryUnit (fun _ : StepEnv ↦ 0) := pconst 0
  have hfcArg := ((hD.prodMk hpar).prodMk hidx1).prodMk hzero
  have hfcRaw := hfcArg.comp computableInPolyTime_firstChildRaw
  have hstep : ComputableInPolyTime encStepEnv eBoolList climbStep :=
    ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD) psnd
      (ComputableInPolyTime.ite (hDcur.comp computableInPolyTime_parentIsSome)
        (ComputableInPolyTime.ite (hfcRaw.comp computableInPolyTime_list_headD)
          (pcons (pconst true) (((hD.prodMk hpar).prodMk
            (psub (hfcRaw.comp (computableInPolyTime_length eBoolList)) (pconst 1))).comp
            computableInPolyTime_childCandidateBits))
          (pcons (pconst false) hpar))
        psnd)
  have hclimb : ComputableInPolyTime eDigBits eBoolList
      (fun p : FinDigraph × List Bool ↦ climbRaw p.1 p.2) := by
    refine iterateFinDigraph pfst (pcons (pconst false) psnd) hstep 1 1 fun ⟨D, w⟩ j _ ↦ ?_
    have hlen := length_iterUnary_climbStep D w j
    simp only [length_encodeProdList, eBoolList, id_eq]; omega
  have hfc0 := (((computableInPolyTime_id eDigBits).prodMk (pconst 0)).prodMk (pconst 0)).comp
    computableInPolyTime_firstChildRaw
  exact ComputableInPolyTime.ite (hfc0.comp computableInPolyTime_list_headD)
    ((((computableInPolyTime_id eDigBits).prodMk
      (psub (hfc0.comp (computableInPolyTime_length eBoolList)) (pconst 1))).comp
      computableInPolyTime_childCandidateBits).comp
      (computableInPolyTime_some_optionList eBoolList))
    (ComputableInPolyTime.ite (hclimb.comp computableInPolyTime_list_headD)
      ((hclimb.comp computableInPolyTime_list_tail).comp
        (computableInPolyTime_some_optionList eBoolList))
      (computableInPolyTime_none_optionList eDigBits eBoolList))

/-- The incremental enumeration step `naiveEnumStep` is computable in polynomial time. -/
theorem computableInPolyTime_naiveEnumStep : ComputableInPolyTime
      (encodeProdList encodeFinDigraph (encodeOptionList (id : List Bool → List Bool)))
      (encodeOptionList
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      naiveEnumStep := by
  let eSt := encodeOptionList (id : List Bool → List Bool)
  let ePair := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let enc := encodeProdList encodeFinDigraph eSt
  have hdup := (computableInPolyTime_id eBoolList).prodMk (computableInPolyTime_id eBoolList)
  have hpair := (computableInPolyTime_fst encodeFinDigraph eSt).prodMk
    ((computableInPolyTime_snd encodeFinDigraph eSt).comp
      computableInPolyTime_getD_optionList_bool)
  refine (((computableInPolyTime_snd encodeFinDigraph eSt).comp
      (computableInPolyTime_isSome_optionList eBoolList)).ite
    (((computableInPolyTime_id enc).prodMk (hpair.comp computableInPolyTime_nextNaiveBits)).comp
      (computableInPolyTime_option_map ((computableInPolyTime_snd enc eBoolList).comp hdup)))
    ((((computableInPolyTime_fst encodeFinDigraph eSt).comp
      computableInPolyTime_firstNaiveBits).comp hdup).comp
      (computableInPolyTime_some_optionList ePair))).of_eq fun ⟨D, o⟩ ↦ ?_
  cases o with
  | none => rfl
  | some w =>
    dsimp only [Function.comp_apply, Option.getD_some, naiveEnumStep_def]
    cases nextNaiveBits D w <;> rfl

end PolyTimeCombinators

/-! ### 3. Naive Bit-String Invariant and Greedy Extension Soundness -/

/-- Characteristic bit-string invariant
`w.length = D.1 ∧ IsNaive D.2 (decodeFinSetBool D.1 w)`. -/
@[expose] def IsNaiveBits (D : FinDigraph) (w : List Bool) : Prop :=
  w.length = D.1 ∧ IsNaive D.2 (decodeFinSetBool D.1 w)

private lemma mem_decodeFinSetBool_nat {n u : ℕ} {w : List Bool} (hu : u < n) :
    (⟨u, hu⟩ : Fin n) ∈ decodeFinSetBool n w ↔ w.getD u false = true :=
  mem_decodeFinSetBool_iff

/-- Boolean characterization of `canAddVertexWithBase D acc base k = true`. -/
theorem canAddVertexWithBase_eq_true_iff {D : FinDigraph} {acc base : List Bool} {k : ℕ} :
    canAddVertexWithBase D acc base k = true ↔ finDigraphAdjBool D k k = false ∧
      (∀ j < k, acc.getD j false = true →
        finDigraphAdjBool D j k = false ∧ finDigraphAdjBool D k j = false) ∧
      (∀ m < D.1, base.getD m false = true →
        finDigraphAdjBool D m k = false ∧ finDigraphAdjBool D k m = false) := by
  simp only [canAddVertexWithBase_def, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun j hj ha ↦ ?_, fun m hm hb ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun j hj ↦ ?_⟩, fun m hm ↦ ?_⟩⟩
  · rw [List.getD_eq_getElem?_getD] at ha; exact (h2 j hj).resolve_left (by simp [ha])
  · rw [List.getD_eq_getElem?_getD] at hb; exact (h3 m hm).resolve_left (by simp [hb])
  · cases h : acc.getD j false with | false => exact .inl rfl | true => exact .inr (h2 j hj h)
  · cases h : base.getD m false with | false => exact .inl rfl | true => exact .inr (h3 m hm h)

/-- Boolean characterization of `canAddVertexWithBase D acc base k = false`. -/
theorem canAddVertexWithBase_eq_false_iff {D : FinDigraph} {acc base : List Bool} {k : ℕ} :
    canAddVertexWithBase D acc base k = false ↔ finDigraphAdjBool D k k = true ∨
      (∃ j < k, acc.getD j false = true ∧
        (finDigraphAdjBool D j k = true ∨ finDigraphAdjBool D k j = true)) ∨
      (∃ m < D.1, base.getD m false = true ∧
        (finDigraphAdjBool D m k = true ∨ finDigraphAdjBool D k m = true)) := by
  rw [← Bool.not_eq_true, canAddVertexWithBase_eq_true_iff, not_and_or, not_and_or]
  push Not; simp only [imp_iff_not_or, Bool.not_eq_false]

private lemma getD_extendAcc_of_lt {D : FinDigraph} {base : List Bool} {j k : ℕ} (hjk : j < k) :
    (iterUnary extendFromStep (fun _ ↦ []) (D, base) k).getD j false =
      (iterUnary extendFromStep (fun _ ↦ []) (D, base) (j + 1)).getD j false := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst h; rfl
    · rw [iterUnary_succ, extendFromStep, List.getD_append _ _ _ _
        (by rw [length_iterUnary_extendFromStep]; omega)]
      exact ih (by omega)

private lemma canAddVertexWithBase_congr {D : FinDigraph} {acc₁ acc₂ base : List Bool} {k : ℕ}
    (h : ∀ j < k, acc₁.getD j false = acc₂.getD j false) :
    canAddVertexWithBase D acc₁ base k = canAddVertexWithBase D acc₂ base k := by
  simp only [canAddVertexWithBase_def]; congr 1; congr 1
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun ha j hj ↦ by rw [← h j hj]; exact ha j hj,
    fun ha j hj ↦ by rw [h j hj]; exact ha j hj⟩

/-- Bitwise recurrence satisfied by `extendFromBits D base` at every vertex index `k < D.1`. -/
theorem getD_extendFromBits {D : FinDigraph} {base : List Bool} {k : ℕ} (hk : k < D.1) :
    (extendFromBits D base).getD k false = if base.getD k false then true
      else canAddVertexWithBase D (extendFromBits D base) base k := by
  rw [extendFromBits_def, getD_extendAcc_of_lt hk, iterUnary_succ]; dsimp only [extendFromStep]
  have hlen : (iterUnary extendFromStep (fun _ ↦ []) (D, base) k).length ≤ k :=
    le_of_eq (length_iterUnary_extendFromStep D base k)
  have hidx : k - (iterUnary extendFromStep (fun _ ↦ []) (D, base) k).length = 0 := by
    rw [length_iterUnary_extendFromStep]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen, hidx,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1; exact canAddVertexWithBase_congr fun j hj ↦
    (getD_extendAcc_of_lt (D := D) (base := base) hj).trans
      (getD_extendAcc_of_lt (D := D) (base := base) (Nat.lt_trans hj hk)).symm

/-- `extendFromBits D base` preserves every vertex set in `base`. -/
theorem subset_decodeFinSetBool_extendFromBits (D : FinDigraph) (base : List Bool) :
    decodeFinSetBool D.1 base ⊆ decodeFinSetBool D.1 (extendFromBits D base) := by
  intro u hu; rw [mem_decodeFinSetBool_iff] at hu ⊢; rw [getD_extendFromBits u.2, hu]; rfl

/-- `finDigraphAdjBool D u.1 v.1 = true` holds if and only if `D.2.Adj u v`. -/
theorem finDigraphAdjBool_eq_true_iff {D : FinDigraph} (u v : Fin D.1) :
    finDigraphAdjBool D u.1 v.1 = true ↔ D.2.Adj u v := by
  rw [finDigraphAdjBool_fin D u v]; let _ := Classical.decRel D.2.Adj; simp

/-- `finDigraphAdjBool D u.1 v.1 = false` holds if and only if `¬ D.2.Adj u v`. -/
theorem finDigraphAdjBool_eq_false_iff {D : FinDigraph} (u v : Fin D.1) :
    finDigraphAdjBool D u.1 v.1 = false ↔ ¬ D.2.Adj u v := by
  rw [← Bool.not_eq_true, finDigraphAdjBool_eq_true_iff]

/-- If `decodeFinSetBool D.1 base` is conflict-free, then `extendFromBits D base` also decodes to
a conflict-free vertex subset of `D`. -/
theorem isConflictFree_decodeFinSetBool_extendFromBits {D : FinDigraph} {base : List Bool}
    (hcf : IsConflictFree D.2 (decodeFinSetBool D.1 base)) :
    IsConflictFree D.2 (decodeFinSetBool D.1 (extendFromBits D base)) := by
  rw [isConflictFree_iff_forall]; intro u hu v hv hadj
  rw [mem_decodeFinSetBool_iff, getD_extendFromBits u.2] at hu
  rw [mem_decodeFinSetBool_iff, getD_extendFromBits v.2] at hv
  have hf : ∀ {x : Fin D.1}, base.getD x.1 false = false →
      (if base.getD x.1 false = true then true
        else canAddVertexWithBase D (extendFromBits D base) base x.1) =
      canAddVertexWithBase D (extendFromBits D base) base x.1 := fun hb ↦ by rw [hb]; rfl
  by_cases hub : base.getD u.1 false = true <;> by_cases hvb : base.getD v.1 false = true
  · exact hcf.not_adj hub hvb hadj
  · rw [hf (Bool.eq_false_iff.mpr hvb), canAddVertexWithBase_eq_true_iff] at hv
    exact (finDigraphAdjBool_eq_false_iff u v).mp (hv.2.2 u.1 u.2 hub).1 hadj
  · rw [hf (Bool.eq_false_iff.mpr hub), canAddVertexWithBase_eq_true_iff] at hu
    exact (finDigraphAdjBool_eq_false_iff u v).mp (hu.2.2 v.1 v.2 hvb).2 hadj
  · rw [hf (Bool.eq_false_iff.mpr hub), canAddVertexWithBase_eq_true_iff] at hu
    rw [hf (Bool.eq_false_iff.mpr hvb), canAddVertexWithBase_eq_true_iff] at hv
    rcases lt_trichotomy u.1 v.1 with huv | heq | hvu
    · have hue : (extendFromBits D base).getD u.1 false = true := by
        rw [getD_extendFromBits u.2, hf (Bool.eq_false_iff.mpr hub),
          canAddVertexWithBase_eq_true_iff]; exact hu
      exact (finDigraphAdjBool_eq_false_iff u v).mp (hv.2.1 u.1 huv hue).1 hadj
    · obtain rfl := Fin.ext heq; exact (finDigraphAdjBool_eq_false_iff u u).mp hu.1 hadj
    · have hve : (extendFromBits D base).getD v.1 false = true := by
        rw [getD_extendFromBits v.2, hf (Bool.eq_false_iff.mpr hvb),
          canAddVertexWithBase_eq_true_iff]; exact hv
      exact (finDigraphAdjBool_eq_false_iff u v).mp (hu.2.1 v.1 hvu hve).2 hadj

/-- If `decodeFinSetBool D.1 base` is conflict-free, `extendFromBits D base` decodes to a naive
extension of `D`. -/
theorem isNaive_decodeFinSetBool_extendFromBits {D : FinDigraph} {base : List Bool}
    (hcf : IsConflictFree D.2 (decodeFinSetBool D.1 base)) :
    IsNaive D.2 (decodeFinSetBool D.1 (extendFromBits D base)) := by
  rw [isNaive_iff_forall_notMem_selfAttackSet_or_incident]
  refine ⟨isConflictFree_decodeFinSetBool_extendFromBits hcf, fun z hz ↦ ?_⟩
  rw [mem_decodeFinSetBool_iff, getD_extendFromBits z.2] at hz
  have hbz : base.getD z.1 false = false :=
    Bool.eq_false_iff.mpr fun h ↦ by rw [h] at hz; simp at hz
  simp only [hbz, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true,
    canAddVertexWithBase_eq_false_iff] at hz
  rcases hz with hdiag | ⟨j, hj, hjn, hjadj⟩ | ⟨m, hm, hmn, hmadj⟩
  · exact .inl ((finDigraphAdjBool_eq_true_iff z z).mp hdiag)
  · refine .inr ⟨⟨j, hj.trans z.2⟩, hjn, mem_incidentNeighborSet_iff.mpr ?_⟩
    rcases hjadj with h1 | h2
    · exact .inr ((finDigraphAdjBool_eq_true_iff ⟨j, _⟩ z).mp h1)
    · exact .inl ((finDigraphAdjBool_eq_true_iff z ⟨j, _⟩).mp h2)
  · refine .inr ⟨⟨m, hm⟩, subset_decodeFinSetBool_extendFromBits D base hmn,
      mem_incidentNeighborSet_iff.mpr ?_⟩
    rcases hmadj with h1 | h2
    · exact .inr ((finDigraphAdjBool_eq_true_iff ⟨m, hm⟩ z).mp h1)
    · exact .inl ((finDigraphAdjBool_eq_true_iff z ⟨m, hm⟩).mp h2)

/-- `firstNaiveBits D` always decodes to a naive extension of `D`. -/
theorem isNaive_decodeFinSetBool_firstNaiveBits (D : FinDigraph) :
    IsNaive D.2 (decodeFinSetBool D.1 (firstNaiveBits D)) := by
  refine isNaive_decodeFinSetBool_extendFromBits ?_
  have hemp : decodeFinSetBool D.1 (List.replicate D.1 false) = ∅ := by
    ext u; simp [List.getD_eq_getElem?_getD, u.2]
  rw [hemp]; exact isConflictFree_empty D.2


/-- Binary integer value of a bit-string with the most significant bit at index `0`. -/
@[expose] def bitsToNatMSB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + bitsToNatMSB bs

lemma bitsToNatMSB_nil : bitsToNatMSB [] = 0 := rfl

lemma bitsToNatMSB_cons (b : Bool) (bs : List Bool) :
    bitsToNatMSB (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + bitsToNatMSB bs := rfl

end PaperLib.Digraph
