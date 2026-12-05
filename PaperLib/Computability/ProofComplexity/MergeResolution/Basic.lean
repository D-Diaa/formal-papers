module

public import PaperLib.Computability.ProofComplexity.RefutationSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Merge Resolution (`M-Res`): Merge-Maps, Isomorphism, and Verifiers

This module formalizes the branching-program merge-maps, polynomial-time canonical DAG isomorphism
checker, merge-map combination rules, and polynomial-time Boolean verifiers for Merge Resolution
(`M-Res`), its weakening extensions (`M-ResW_∃`, `M-ResW_∀`, `M-ResW_{∃∀}`), and regular Merge
Resolution (`Reg-M-Res`, `Reg-M-ResW_∀`), all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.MergeNode`, `PaperLib.PrenexQBF.MergeMap`: branching-program
  nodes (Boolean constants and existential-variable branches) and merge-maps (`trivial` or `dag`).
* `PaperLib.PrenexQBF.MergeMap.eval`, `PaperLib.PrenexQBF.MergeMap.isIsoB`:
  branching-program evaluation and polynomial-time rooted ordered DAG isomorphism checking.
* `PaperLib.PrenexQBF.MResMode`, `PaperLib.PrenexQBF.MResLine`,
  `PaperLib.PrenexQBF.MResStep`: weakening modes, `(clause, maps)` lines, and steps.
* `PaperLib.PrenexQBF.checkMResStepB`, `PaperLib.PrenexQBF.checkMResDerivB`,
  `PaperLib.PrenexQBF.checkMResRegularB`: polynomial-time verifiers for general and regular
  Merge Resolution refutations.

## Main results

* `PaperLib.PrenexQBF.MergeMap.eval_eq_of_isIsoB`: evaluation invariance under
  `MergeMap.isIsoB`.
* `PaperLib.PrenexQBF.MergeMap.eval_congr_of_wfB`: well-formed merge-maps depend only on
  existential variables preceding `u`.

## References

* O. Beyersdorff, J. Blinkhorn, and M. Mahajan, "Building strategies into QBF proofs",
  *Journal of Automated Reasoning* 64(1):125–145, 2020, doi:10.1007/s10817-019-09513-3.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Merge-map nodes, DAGs, encodings, and decoders -/

/-- A node in a merge-map branching program: a Boolean constant leaf or an internal branch node
querying existential variable `x` (`x = false ↦ a`, `x = true ↦ b`). -/
inductive MergeNode : Type where
  /-- Constant Boolean leaf. -/
  | const (b : Bool)
  /-- Branch node: if `x = false` go to `a`, else go to `b`. -/
  | branch (x a b : ℕ)
  deriving DecidableEq

/-- Sum representation of `MergeNode` for encoding and polynomial-time pattern matching. -/
abbrev MergeNodeSum : Type := Bool ⊕ ((ℕ × ℕ) × ℕ)

/-- Convert `MergeNode` to its sum representation. -/
@[expose] def MergeNode.toSum : MergeNode → MergeNodeSum
  | .const b => .inl b
  | .branch x a b => .inr ((x, a), b)

/-- `MergeNode.toSum` on `.const`. -/
@[simp] theorem MergeNode.toSum_const (b : Bool) : MergeNode.toSum (.const b) = .inl b := rfl

/-- `MergeNode.toSum` on `.branch`. -/
@[simp] theorem MergeNode.toSum_branch (x a b : ℕ) :
    MergeNode.toSum (.branch x a b) = .inr ((x, a), b) := rfl

/-- Convert `MergeNodeSum` back to `MergeNode`. -/
@[expose] def MergeNode.ofSum : MergeNodeSum → MergeNode
  | .inl b => .const b
  | .inr ((x, a), b) => .branch x a b

private theorem MergeNode.ofSum_toSum (nd : MergeNode) : MergeNode.ofSum (MergeNode.toSum nd) =
    nd :=
  by cases nd <;> rfl

private theorem MergeNode.toSum_ofSum (s : MergeNodeSum) :
    MergeNode.toSum (MergeNode.ofSum s) = s := by
  rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Sum encoding of `MergeNodeSum`. -/
abbrev encMergeNodeSum : MergeNodeSum ↪ List Bool :=
  encSum encBool (encPair (encPair encNat encNat) encNat)

/-- Injective bit-string encoding of `MergeNode`. -/
@[expose] def encMergeNode : MergeNode ↪ List Bool :=
  (⟨MergeNode.toSum, fun a b h ↦ by
    have := congrArg MergeNode.ofSum h
    simpa only [MergeNode.ofSum_toSum] using this⟩ : MergeNode ↪ MergeNodeSum).trans
    encMergeNodeSum

/-- Bit-length of `encMergeNode (.const b)`. -/
@[simp] theorem length_encMergeNode_const (b : Bool) : (encMergeNode (.const b)).length = 2 := rfl

/-- Bit-length of `encMergeNode (.branch x a b)`. -/
@[simp] theorem length_encMergeNode_branch (x a b : ℕ) :
    (encMergeNode (.branch x a b)).length =
      1 + (2 * (2 * (encNat x).length + 1 + (encNat a).length) + 1 + (encNat b).length) := by
  change (encMergeNodeSum (.inr ((x, a), b))).length = _
  simp only [encMergeNodeSum, length_encSum, Sum.elim_inr, length_encPair]
  omega

/-- Total polynomial-degree decoder for `encMergeNode`. -/
def mergeNodeDecoder : Decoder encMergeNode :=
  (Decoder.bool.sum ((Decoder.nat.pair Decoder.nat).pair Decoder.nat)).map
    MergeNode.ofSum MergeNode.toSum MergeNode.ofSum_toSum
    (fun a ↦ congrArg encMergeNodeSum (MergeNode.toSum_ofSum a))

/-- A merge-map (deterministic branching program computing a partial universal strategy): either the
trivial strategy `*` or a rooted DAG whose nodes are listed in strictly ascending ID order. -/
inductive MergeMap : Type where
  /-- Trivial merge-map `*`. -/
  | trivial
  /-- Rooted DAG with root node ID `root` and ascending `(id, MergeNode)` table `nodes`. -/
  | dag (root : ℕ) (nodes : List (ℕ × MergeNode))
  deriving DecidableEq

/-- Option representation of `MergeMap` for encoding and polynomial-time pattern matching. -/
abbrev MergeMapOpt : Type := Option (ℕ × List (ℕ × MergeNode))

/-- Convert `MergeMap` to its option representation. -/
@[expose] def MergeMap.toOpt : MergeMap → MergeMapOpt
  | .trivial => none
  | .dag r ns => some (r, ns)

/-- Convert `MergeMapOpt` back to `MergeMap`. -/
@[expose] def MergeMap.ofOpt : MergeMapOpt → MergeMap
  | none => .trivial
  | some (r, ns) => .dag r ns

private theorem MergeMap.ofOpt_toOpt (M : MergeMap) : MergeMap.ofOpt (MergeMap.toOpt M) = M := by
  cases M <;> rfl

private theorem MergeMap.toOpt_ofOpt (o : MergeMapOpt) : MergeMap.toOpt (MergeMap.ofOpt o) = o := by
  rcases o with _ | ⟨_, _⟩ <;> rfl

/-- Option encoding of `MergeMapOpt`. -/
abbrev encMergeMapOpt : MergeMapOpt ↪ List Bool :=
  encOption (encPair encNat (encList (encPair encNat encMergeNode)))

/-- Injective bit-string encoding of `MergeMap`. -/
@[expose] def encMergeMap : MergeMap ↪ List Bool :=
  (⟨MergeMap.toOpt, fun a b h ↦ by
    have := congrArg MergeMap.ofOpt h
    simpa only [MergeMap.ofOpt_toOpt] using this⟩ : MergeMap ↪ MergeMapOpt).trans
    encMergeMapOpt

/-- `MergeMap.toOpt` on `.trivial`. -/
@[simp] theorem MergeMap.toOpt_trivial : MergeMap.toOpt .trivial = none := rfl

/-- `MergeMap.toOpt` on `.dag`. -/
@[simp] theorem MergeMap.toOpt_dag (r : ℕ) (ns : List (ℕ × MergeNode)) :
    MergeMap.toOpt (.dag r ns) = some (r, ns) := rfl

/-- Bit-length of `encMergeMap .trivial`. -/
@[simp] theorem length_encMergeMap_trivial : (encMergeMap .trivial).length = 0 := rfl

/-- Bit-length of `encMergeMap (.dag r ns)`. -/
@[simp] theorem length_encMergeMap_dag (r : ℕ) (ns : List (ℕ × MergeNode)) :
    (encMergeMap (.dag r ns)).length =
      1 + (2 * (encNat r).length + 1 + (encList (encPair encNat encMergeNode) ns).length) := by
  change (encMergeMapOpt (some (r, ns))).length = _
  simp only [encMergeMapOpt, encOption, Function.Embedding.coeFn_mk, Option.elim_some,
    List.length_cons, length_encPair]
  omega

/-- Total polynomial-degree decoder for `encMergeMap`. -/
def mergeMapDecoder : Decoder encMergeMap :=
  (Decoder.option (Decoder.nat.pair (Decoder.list (Decoder.nat.pair mergeNodeDecoder)))).map
    MergeMap.ofOpt MergeMap.toOpt MergeMap.ofOpt_toOpt
    (fun a ↦ congrArg encMergeMapOpt (MergeMap.toOpt_ofOpt a))

namespace MergeMap

/-- Constant merge-map for Boolean `b` using canonical leaf ID `0` (`false`) or `1` (`true`). -/
@[expose] def mkConst (b : Bool) : MergeMap :=
  if b then .dag 1 [(1, .const true)] else .dag 0 [(0, .const false)]

/-- `mkConst false` equals the canonical leaf-`0` DAG. -/
@[simp] theorem mkConst_false : mkConst false = .dag 0 [(0, .const false)] := rfl

/-- `mkConst true` equals the canonical leaf-`1` DAG. -/
@[simp] theorem mkConst_true : mkConst true = .dag 1 [(1, .const true)] := rfl

/-- `mkConst b` is never `.trivial`. -/
@[simp] theorem mkConst_ne_trivial (b : Bool) : mkConst b ≠ .trivial := by
  cases b <;> simp

/-- Lookup node ID `id` in node table `ns`. -/
@[expose] def nodeLookup (ns : List (ℕ × MergeNode)) (id : ℕ) : Option MergeNode :=
  (ns.find? fun p ↦ p.1 == id).map Prod.snd

/-- Node lookup on the empty table returns `none`. -/
@[simp] theorem nodeLookup_nil (id : ℕ) : nodeLookup [] id = none := rfl

/-- Node lookup on a cons cell. -/
@[simp] theorem nodeLookup_cons (p : ℕ × MergeNode) (ns : List (ℕ × MergeNode)) (id : ℕ) :
    nodeLookup (p :: ns) id = if p.1 = id then some p.2 else nodeLookup ns id := by
  unfold nodeLookup
  rw [List.find?_cons]
  by_cases h : p.1 = id
  · simp [h]
  · simp [h, beq_false_of_ne h]

/-- If `nodeLookup ns id = some nd`, then `(id, nd) ∈ ns`. -/
theorem mem_of_nodeLookup_eq_some {ns : List (ℕ × MergeNode)} {id : ℕ} {nd : MergeNode}
    (h : nodeLookup ns id = some nd) : (id, nd) ∈ ns := by
  unfold nodeLookup at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, v⟩, hf, rfl⟩ := h
  have hk : k = id := beq_iff_eq.1 (by simpa using List.find?_some hf)
  exact hk ▸ List.mem_of_find?_eq_some hf

/-- Check that a list of `(id, node)` entries has strictly ascending IDs. -/
@[expose] def idsSortedB (ns : List (ℕ × MergeNode)) : Bool :=
  (ns.zip ns.tail).all fun p ↦ decide (p.1.1 < p.2.1)

/-- Empty node tables are sorted. -/
@[simp] theorem idsSortedB_nil : idsSortedB [] = true := rfl

/-- Singleton node tables are sorted. -/
@[simp] theorem idsSortedB_singleton (p : ℕ × MergeNode) : idsSortedB [p] = true := rfl

/-- Two-or-more node table sortedness equation. -/
@[simp] theorem idsSortedB_cons_cons (a b : ℕ × MergeNode) (t : List (ℕ × MergeNode)) :
    idsSortedB (a :: b :: t) = (decide (a.1 < b.1) && idsSortedB (b :: t)) := rfl

/-- Boolean well-formedness check for a `MergeMap` of universal variable `u` in `Φ` with all node
IDs strictly bounded by `idBound`. -/
@[expose] def wfB (Φ : PCNF) (u idBound : ℕ) : MergeMap → Bool
  | .trivial => true
  | .dag r ns =>
    idsSortedB ns &&
    (ns.any fun p ↦ p.1 == r) &&
    (ns.all fun p ↦
      decide (p.1 < idBound) &&
      match p.2 with
      | .const _ => true
      | .branch x a b =>
        decide (x ∈ Φ.existVars) && Φ.precedesB x u &&
        decide (a < p.1) && decide (b < p.1) &&
        (ns.any fun q ↦ q.1 == a) && (ns.any fun q ↦ q.1 == b))

/-- The trivial merge-map is always well-formed. -/
@[simp] theorem wfB_trivial (Φ : PCNF) (u idBound : ℕ) :
    wfB Φ u idBound .trivial = true := rfl

/-- Well-formedness of a merge-map is monotone in the ID bound. -/
theorem wfB_mono {Φ : PCNF} {u b₁ b₂ : ℕ} {M : MergeMap} (hle : b₁ ≤ b₂)
    (h : M.wfB Φ u b₁ = true) : M.wfB Φ u b₂ = true := by
  cases M with
  | trivial => rfl
  | dag r ns =>
    simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, fun p hp ↦ ⟨(h.2 p hp).1.trans_le hle, (h.2 p hp).2⟩⟩

/-- `mkConst b` is well-formed whenever `idBound ≥ 2`. -/
theorem wfB_mkConst (Φ : PCNF) (u : ℕ) {idBound : ℕ} (hb : Bool) (h : 2 ≤ idBound) :
    (mkConst hb).wfB Φ u idBound = true := by
  cases hb <;> simp [mkConst, wfB] <;> omega

/-- Evaluate node ID `id` in table `ns` under existential assignment `α` using fuel `fuel`. -/
@[expose] def evalFuel (ns : List (ℕ × MergeNode)) (α : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, id =>
    match nodeLookup ns id with
    | some (.const b) => b
    | some (.branch x a b) => if α x then evalFuel ns α fuel b else evalFuel ns α fuel a
    | none => false

/-- Zero-fuel evaluation returns `false`. -/
@[simp] theorem evalFuel_zero (ns : List (ℕ × MergeNode)) (α : ℕ → Bool) (id : ℕ) :
    evalFuel ns α 0 id = false := rfl

/-- Step equation for `evalFuel`. -/
theorem evalFuel_succ (ns : List (ℕ × MergeNode)) (α : ℕ → Bool) (fuel id : ℕ) :
    evalFuel ns α (fuel + 1) id =
      match nodeLookup ns id with
      | some (.const b) => b
      | some (.branch x a b) => if α x then evalFuel ns α fuel b else evalFuel ns α fuel a
      | none => false := rfl

/-- Evaluate a `MergeMap` under existential assignment `α` (returning `false` on `trivial`). -/
@[expose] def eval (α : ℕ → Bool) : MergeMap → Bool
  | .trivial => false
  | .dag r ns => evalFuel ns α (r + 1) r

/-- Evaluating the trivial merge-map yields `false`. -/
@[simp] theorem eval_trivial (α : ℕ → Bool) : eval α .trivial = false := rfl

/-- Evaluating a DAG starts `evalFuel` at its root. -/
theorem eval_dag (α : ℕ → Bool) (r : ℕ) (ns : List (ℕ × MergeNode)) :
    eval α (.dag r ns) = evalFuel ns α (r + 1) r := rfl

/-- Evaluating `mkConst b` yields `b`. -/
@[simp] theorem eval_mkConst (α : ℕ → Bool) (b : Bool) : eval α (mkConst b) = b := by
  cases b <;> rfl

/-- Whether a `MergeMap` is either `trivial` or evaluates to a constant leaf at its root. -/
@[expose] def isTrivOrConst : MergeMap → Bool
  | .trivial => true
  | .dag r ns =>
    match nodeLookup ns r with
    | some (.const _) => true
    | _ => false

/-- The trivial merge-map satisfies `isTrivOrConst`. -/
@[simp] theorem isTrivOrConst_trivial : isTrivOrConst .trivial = true := rfl

/-- `mkConst b` satisfies `isTrivOrConst`. -/
@[simp] theorem isTrivOrConst_mkConst (b : Bool) : isTrivOrConst (mkConst b) = true := by
  cases b <;> rfl

/-- `isTrivOrConst` on a DAG inspects `nodeLookup ns r`. -/
theorem isTrivOrConst_dag (r : ℕ) (ns : List (ℕ × MergeNode)) :
    isTrivOrConst (.dag r ns) =
      match nodeLookup ns r with | some (.const _) => true | _ => false := rfl

/-- Whether a `MergeMap` is a constant leaf `b` at its root. -/
@[expose] def isConstVal (b : Bool) : MergeMap → Bool
  | .trivial => false
  | .dag r ns =>
    match nodeLookup ns r with
    | some (.const b') => b' == b
    | _ => false

/-- The trivial merge-map is not a constant value. -/
@[simp] theorem isConstVal_trivial (b : Bool) : isConstVal b .trivial = false := rfl

/-- `isConstVal b (mkConst b') = (b' == b)`. -/
@[simp] theorem isConstVal_mkConst (b b' : Bool) :
    isConstVal b (mkConst b') = (b' == b) := by
  cases b <;> cases b' <;> rfl

/-- `isConstVal` on a DAG inspects `nodeLookup ns r`. -/
theorem isConstVal_dag (b : Bool) (r : ℕ) (ns : List (ℕ × MergeNode)) :
    isConstVal b (.dag r ns) =
      match nodeLookup ns r with | some (.const b') => b' == b | _ => false := rfl

/-! ### Polynomial-time canonical DAG isomorphism `isIsoB` -/

/-- One BFS expansion step of a candidate node-pair relation `R` between `ns₁` and `ns₂`, frozen
once `R.length > ns₁.length` to guarantee polynomial intermediate state size. -/
@[expose] def isoExpandStep (ns₁ ns₂ : List (ℕ × MergeNode)) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if ns₁.length < R.length then R
  else
    (R ++ R.flatMap fun p ↦
      match nodeLookup ns₁ p.1, nodeLookup ns₂ p.2 with
      | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
      | _, _ => []).eraseDupsBy (· == ·)

/-- Compute the reachable node-pair relation starting from `(r₁, r₂)` by `ns₁.length + 1` rounds of
`isoExpandStep`. -/
@[expose] def isoRel (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) : List (ℕ × ℕ) :=
  (isoExpandStep ns₁ ns₂)^[ns₁.length + 1] [(r₁, r₂)]

/-- Check that node `u₁` in `ns₁` and node `u₂` in `ns₂` exist and carry matching labels (`const b`
with equal `b`, or `branch x` with equal `x`). -/
@[expose] def nodeMatchB (ns₁ ns₂ : List (ℕ × MergeNode)) (u₁ u₂ : ℕ) : Bool :=
  match nodeLookup ns₁ u₁, nodeLookup ns₂ u₂ with
  | some (.const b₁), some (.const b₂) => b₁ == b₂
  | some (.branch x₁ _ _), some (.branch x₂ _ _) => x₁ == x₂
  | _, _ => false

/-- Polynomial-time rooted ordered DAG isomorphism check for `MergeMap`. -/
@[expose] def isIsoB : MergeMap → MergeMap → Bool
  | .trivial, .trivial => true
  | .dag r₁ ns₁, .dag r₂ ns₂ =>
    let R := isoRel r₁ r₂ ns₁ ns₂
    decide (R.length ≤ ns₁.length) &&
      (R.all fun p ↦ nodeMatchB ns₁ ns₂ p.1 p.2) &&
      PCNF.nodupNatB (R.map Prod.fst) &&
      PCNF.nodupNatB (R.map Prod.snd)
  | _, _ => false

/-- `isIsoB .trivial .trivial = true`. -/
@[simp] theorem isIsoB_trivial_trivial : isIsoB .trivial .trivial = true := rfl

/-- `isIsoB .trivial (.dag r ns) = false`. -/
@[simp] theorem isIsoB_trivial_dag (r : ℕ) (ns : List (ℕ × MergeNode)) :
    isIsoB .trivial (.dag r ns) = false := rfl

/-- `isIsoB (.dag r ns) .trivial = false`. -/
@[simp] theorem isIsoB_dag_trivial (r : ℕ) (ns : List (ℕ × MergeNode)) :
    isIsoB (.dag r ns) .trivial = false := rfl

/-- Boolean equation for `isIsoB` on two DAGs. -/
theorem isIsoB_dag_eq (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) :
    isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) =
      (decide ((isoRel r₁ r₂ ns₁ ns₂).length ≤ ns₁.length) &&
        ((isoRel r₁ r₂ ns₁ ns₂).all fun p ↦ nodeMatchB ns₁ ns₂ p.1 p.2) &&
        PCNF.nodupNatB ((isoRel r₁ r₂ ns₁ ns₂).map Prod.fst) &&
        PCNF.nodupNatB ((isoRel r₁ r₂ ns₁ ns₂).map Prod.snd)) := rfl

/-- Characterization of `isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true`. -/
theorem isIsoB_dag_iff (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) :
    isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true ↔
      (isoRel r₁ r₂ ns₁ ns₂).length ≤ ns₁.length ∧
      (∀ p ∈ isoRel r₁ r₂ ns₁ ns₂, nodeMatchB ns₁ ns₂ p.1 p.2 = true) ∧
      ((isoRel r₁ r₂ ns₁ ns₂).map Prod.fst).Nodup ∧
      ((isoRel r₁ r₂ ns₁ ns₂).map Prod.snd).Nodup := by
  simp only [isIsoB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    PCNF.nodupNatB_eq_true_iff, and_assoc]

/-- Characterization of `nodeMatchB ns₁ ns₂ u₁ u₂`. -/
theorem nodeMatchB_eq (ns₁ ns₂ : List (ℕ × MergeNode)) (u₁ u₂ : ℕ) :
    nodeMatchB ns₁ ns₂ u₁ u₂ =
      match nodeLookup ns₁ u₁, nodeLookup ns₂ u₂ with
      | some (.const b₁), some (.const b₂) => b₁ == b₂
      | some (.branch x₁ _ _), some (.branch x₂ _ _) => x₁ == x₂
      | _, _ => false := rfl

/-- `isoExpandStep` freezes when `ns₁.length < R.length`. -/
theorem isoExpandStep_of_lt {ns₁ ns₂ : List (ℕ × MergeNode)} {R : List (ℕ × ℕ)}
    (h : ns₁.length < R.length) : isoExpandStep ns₁ ns₂ R = R := by
  simp [isoExpandStep, h]

/-- `isoExpandStep` expands branch pairs when `R.length ≤ ns₁.length`. -/
theorem isoExpandStep_of_le {ns₁ ns₂ : List (ℕ × MergeNode)} {R : List (ℕ × ℕ)}
    (h : R.length ≤ ns₁.length) :
    isoExpandStep ns₁ ns₂ R =
      (R ++ R.flatMap fun p ↦
        match nodeLookup ns₁ p.1, nodeLookup ns₂ p.2 with
        | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
        | _, _ => []).eraseDupsBy (· == ·) := by
  simp [isoExpandStep, not_lt.2 h]

/-- `isoRel` expressed as `ns₁.length + 1` iterations of `isoExpandStep`. -/
theorem isoRel_eq_iterate (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) :
    isoRel r₁ r₂ ns₁ ns₂ = (isoExpandStep ns₁ ns₂)^[ns₁.length + 1] [(r₁, r₂)] := rfl

/-! ### Merging two sorted node tables and combining merge-maps -/

/-- Check that any node ID present in both `ns₁` and `ns₂` carries the exact same `MergeNode`. -/
@[expose] def compatNodesB (ns₁ ns₂ : List (ℕ × MergeNode)) : Bool :=
  ns₁.all fun p ↦
    match nodeLookup ns₂ p.1 with
    | none => true
    | some nd => nd == p.2

/-- Empty left table is always compatible with any right table. -/
@[simp] theorem compatNodesB_nil_left (ns₂ : List (ℕ × MergeNode)) :
    compatNodesB [] ns₂ = true := rfl

/-- Characterization of `compatNodesB ns₁ ns₂ = true`. -/
theorem compatNodesB_eq_true_iff {ns₁ ns₂ : List (ℕ × MergeNode)} :
    compatNodesB ns₁ ns₂ = true ↔
      ∀ p ∈ ns₁, ∀ nd, nodeLookup ns₂ p.1 = some nd → nd = p.2 := by
  simp only [compatNodesB, List.all_eq_true]
  constructor
  · intro h p hp nd hlu; have := h p hp; rw [hlu] at this; exact beq_iff_eq.1 this
  · intro h p hp; cases hlu : nodeLookup ns₂ p.1 with
    | none => rfl
    | some nd => exact beq_iff_eq.2 (h p hp nd hlu)

/-- One step of iterative merging of two ascending `(id, MergeNode)` lists. -/
@[expose] def mergeSortedStep
    (st : List (ℕ × MergeNode) × List (ℕ × MergeNode) × List (ℕ × MergeNode)) :
    List (ℕ × MergeNode) × List (ℕ × MergeNode) × List (ℕ × MergeNode) :=
  match st.1, st.2.1 with
  | [], [] => ([], [], st.2.2)
  | a :: t₁, [] => (t₁, [], st.2.2 ++ [a])
  | [], b :: t₂ => ([], t₂, st.2.2 ++ [b])
  | a :: t₁, b :: t₂ =>
    if a.1 < b.1 then (t₁, b :: t₂, st.2.2 ++ [a])
    else if b.1 < a.1 then (a :: t₁, t₂, st.2.2 ++ [b])
    else (t₁, t₂, st.2.2 ++ [a])

/-- `mergeSortedStep` on empty inputs. -/
@[simp] theorem mergeSortedStep_nil_nil (acc : List (ℕ × MergeNode)) :
    mergeSortedStep ([], [], acc) = ([], [], acc) := rfl

/-- `mergeSortedStep` when right input is empty. -/
@[simp] theorem mergeSortedStep_cons_nil (a : ℕ × MergeNode) (t₁ acc : List (ℕ × MergeNode)) :
    mergeSortedStep (a :: t₁, [], acc) = (t₁, [], acc ++ [a]) := rfl

/-- `mergeSortedStep` when left input is empty. -/
@[simp] theorem mergeSortedStep_nil_cons (b : ℕ × MergeNode) (t₂ acc : List (ℕ × MergeNode)) :
    mergeSortedStep ([], b :: t₂, acc) = ([], t₂, acc ++ [b]) := rfl

/-- `mergeSortedStep` when both inputs are nonempty. -/
theorem mergeSortedStep_cons_cons (a b : ℕ × MergeNode) (t₁ t₂ acc : List (ℕ × MergeNode)) :
    mergeSortedStep (a :: t₁, b :: t₂, acc) =
      if a.1 < b.1 then (t₁, b :: t₂, acc ++ [a])
      else if b.1 < a.1 then (a :: t₁, t₂, acc ++ [b])
      else (t₁, t₂, acc ++ [a]) := rfl

/-- Merge two strictly ascending `(id, MergeNode)` lists, keeping the entry from `ns₁` on shared
IDs (sound when `compatNodesB ns₁ ns₂ = true`). -/
@[expose] def mergeSortedNodes (ns₁ ns₂ : List (ℕ × MergeNode)) : List (ℕ × MergeNode) :=
  (mergeSortedStep^[ns₁.length + ns₂.length] (ns₁, ns₂, [])).2.2

/-- Equation for `mergeSortedNodes` as iterated `mergeSortedStep`. -/
theorem mergeSortedNodes_eq (ns₁ ns₂ : List (ℕ × MergeNode)) :
    mergeSortedNodes ns₁ ns₂ = (mergeSortedStep^[ns₁.length + ns₂.length] (ns₁, ns₂, [])).2.2 := rfl

/-- Recursive specification of `mergeSortedNodes`. -/
@[expose] def mergeSortedNodesRec :
    List (ℕ × MergeNode) → List (ℕ × MergeNode) → List (ℕ × MergeNode)
  | [], ns₂ => ns₂
  | ns₁, [] => ns₁
  | a :: t₁, b :: t₂ =>
    if a.1 < b.1 then a :: mergeSortedNodesRec t₁ (b :: t₂)
    else if b.1 < a.1 then b :: mergeSortedNodesRec (a :: t₁) t₂
    else a :: mergeSortedNodesRec t₁ t₂

/-- `mergeSortedNodesRec` with empty left input. -/
@[simp] theorem mergeSortedNodesRec_nil_left (ns₂ : List (ℕ × MergeNode)) :
    mergeSortedNodesRec [] ns₂ = ns₂ := by
  simp [mergeSortedNodesRec]

/-- `mergeSortedNodesRec` with empty right input. -/
@[simp] theorem mergeSortedNodesRec_nil_right (ns₁ : List (ℕ × MergeNode)) :
    mergeSortedNodesRec ns₁ [] = ns₁ := by
  cases ns₁ <;> simp [mergeSortedNodesRec]

/-- `mergeSortedNodesRec` on two cons cells. -/
theorem mergeSortedNodesRec_cons_cons (a b : ℕ × MergeNode) (t₁ t₂ : List (ℕ × MergeNode)) :
    mergeSortedNodesRec (a :: t₁) (b :: t₂) =
      if a.1 < b.1 then a :: mergeSortedNodesRec t₁ (b :: t₂)
      else if b.1 < a.1 then b :: mergeSortedNodesRec (a :: t₁) t₂
      else a :: mergeSortedNodesRec t₁ t₂ := by
  rw [mergeSortedNodesRec]

/-- Combine two merge-maps `M₁` and `M₂` for universal variable `u` when resolving on existential
pivot `piv` at fresh node ID `newId`. Returns `none` if the resolution step is blocked. -/
@[expose] def mergeStepB (Φ : PCNF) (u piv newId : ℕ) (M₁ M₂ : MergeMap) : Option MergeMap :=
  match M₁, M₂ with
  | .trivial, M₂ => some M₂
  | M₁, .trivial => some M₁
  | .dag r₁ ns₁, .dag r₂ ns₂ =>
    if isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
      some (if r₁ ≤ r₂ then .dag r₁ ns₁ else .dag r₂ ns₂)
    else if Φ.precedesB piv u && compatNodesB ns₁ ns₂ then
      some (.dag newId (mergeSortedNodes ns₁ ns₂ ++ [(newId, .branch piv r₁ r₂)]))
    else none

/-- Merging with `.trivial` on the left returns `some M₂`. -/
@[simp] theorem mergeStepB_trivial_left (Φ : PCNF) (u piv newId : ℕ) (M₂ : MergeMap) :
    mergeStepB Φ u piv newId .trivial M₂ = some M₂ := rfl

/-- Merging with `.trivial` on the right returns `some M₁`. -/
@[simp] theorem mergeStepB_trivial_right (Φ : PCNF) (u piv newId : ℕ) (M₁ : MergeMap) :
    mergeStepB Φ u piv newId M₁ .trivial = some M₁ := by
  cases M₁ <;> rfl

/-- `mergeStepB` on two DAGs. -/
theorem mergeStepB_dag_dag (Φ : PCNF) (u piv newId r₁ r₂ : ℕ)
    (ns₁ ns₂ : List (ℕ × MergeNode)) :
    mergeStepB Φ u piv newId (.dag r₁ ns₁) (.dag r₂ ns₂) =
      if isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
        some (if r₁ ≤ r₂ then .dag r₁ ns₁ else .dag r₂ ns₂)
      else if Φ.precedesB piv u && compatNodesB ns₁ ns₂ then
        some (.dag newId (mergeSortedNodes ns₁ ns₂ ++ [(newId, .branch piv r₁ r₂)]))
      else none := rfl

/-- `mergeStepB` on two isomorphic DAGs selects the smaller-root representative. -/
theorem mergeStepB_dag_of_isIsoB {Φ : PCNF} {u piv newId r₁ r₂ : ℕ}
    {ns₁ ns₂ : List (ℕ × MergeNode)} (h : isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true) :
    mergeStepB Φ u piv newId (.dag r₁ ns₁) (.dag r₂ ns₂) =
      some (if r₁ ≤ r₂ then .dag r₁ ns₁ else .dag r₂ ns₂) := by
  simp [mergeStepB, h]

/-- `mergeStepB` on two non-isomorphic DAGs builds a branch node if precedence and compatibility
hold. -/
theorem mergeStepB_dag_of_not_isIsoB {Φ : PCNF} {u piv newId r₁ r₂ : ℕ}
    {ns₁ ns₂ : List (ℕ × MergeNode)} (h : isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = false) :
    mergeStepB Φ u piv newId (.dag r₁ ns₁) (.dag r₂ ns₂) =
      if Φ.precedesB piv u && compatNodesB ns₁ ns₂ then
        some (.dag newId (mergeSortedNodes ns₁ ns₂ ++ [(newId, .branch piv r₁ r₂)]))
      else none := by
  simp [mergeStepB, h]

/-- `mergeStepB` returns `some .trivial` only when both inputs are `.trivial`. -/
theorem mergeStepB_eq_some_trivial_iff {Φ : PCNF} {u piv newId : ℕ} {M₁ M₂ : MergeMap} :
    mergeStepB Φ u piv newId M₁ M₂ = some .trivial ↔ M₁ = .trivial ∧ M₂ = .trivial := by
  cases M₁ <;> cases M₂
  · simp [mergeStepB]
  · simp [mergeStepB]
  · simp [mergeStepB]
  · simp only [mergeStepB, reduceCtorEq, and_self, iff_false]
    split_ifs <;> simp

end MergeMap

/-! ### `M-Res` modes, lines, steps, and verifiers -/

/-- Weakening mode for Merge Resolution. -/
inductive MResMode : Type where
  /-- Base `M-Res` (no weakening). -/
  | base
  /-- `M-ResW_∃` (existential clause weakening only). -/
  | existWeak
  /-- `M-ResW_∀` (strategy weakening only). -/
  | univWeak
  /-- `M-ResW_{∃∀}` (both existential clause and strategy weakening). -/
  | bothWeak
  deriving DecidableEq

/-- Whether `mode` permits existential clause weakening. -/
@[expose] def MResMode.allowsExistWeak : MResMode → Bool
  | .existWeak | .bothWeak => true
  | _ => false

/-- `MResMode.allowsExistWeak` on `.base`. -/
@[simp] theorem MResMode.allowsExistWeak_base : MResMode.allowsExistWeak .base = false := rfl

/-- `MResMode.allowsExistWeak` on `.existWeak`. -/
@[simp] theorem MResMode.allowsExistWeak_existWeak :
    MResMode.allowsExistWeak .existWeak = true := rfl

/-- `MResMode.allowsExistWeak` on `.univWeak`. -/
@[simp] theorem MResMode.allowsExistWeak_univWeak :
    MResMode.allowsExistWeak .univWeak = false := rfl

/-- `MResMode.allowsExistWeak` on `.bothWeak`. -/
@[simp] theorem MResMode.allowsExistWeak_bothWeak :
    MResMode.allowsExistWeak .bothWeak = true := rfl

/-- Whether `mode` permits universal strategy weakening. -/
@[expose] def MResMode.allowsUnivWeak : MResMode → Bool
  | .univWeak | .bothWeak => true
  | _ => false

/-- `MResMode.allowsUnivWeak` on `.base`. -/
@[simp] theorem MResMode.allowsUnivWeak_base : MResMode.allowsUnivWeak .base = false := rfl

/-- `MResMode.allowsUnivWeak` on `.existWeak`. -/
@[simp] theorem MResMode.allowsUnivWeak_existWeak :
    MResMode.allowsUnivWeak .existWeak = false := rfl

/-- `MResMode.allowsUnivWeak` on `.univWeak`. -/
@[simp] theorem MResMode.allowsUnivWeak_univWeak :
    MResMode.allowsUnivWeak .univWeak = true := rfl

/-- `MResMode.allowsUnivWeak` on `.bothWeak`. -/
@[simp] theorem MResMode.allowsUnivWeak_bothWeak :
    MResMode.allowsUnivWeak .bothWeak = true := rfl

/-- A line of an `M-Res` derivation: an existential clause `C` together with one `MergeMap` per
universal variable `u ∈ Φ.univVars` (stored as an association list aligned with `Φ.univVars`). -/
abbrev MResLine : Type := Clause ℕ × List (ℕ × MergeMap)

/-- Encoding of `MResLine`. -/
abbrev encMResLine : MResLine ↪ List Bool :=
  encPair (encClause encNat) (encList (encPair encNat encMergeMap))

/-- Bit-length of `encMResLine L`. -/
theorem length_encMResLine (L : MResLine) :
    (encMResLine L).length =
      2 * (encClause encNat L.1).length + 1 +
        (encList (encPair encNat encMergeMap) L.2).length :=
  length_encPair L

/-- Decoder for `MResLine`. -/
def mresLineDecoder : Decoder encMResLine :=
  (Decoder.list (Decoder.nat.pair Decoder.bool)).pair
    (Decoder.list (Decoder.nat.pair mergeMapDecoder))

/-- Justification step for a line in an `M-Res` derivation. -/
inductive MResStep : Type where
  /-- Axiom clause `Φ.matrix[aIdx]`. -/
  | axiomIdx (aIdx : ℕ)
  /-- Resolution of earlier lines `i₁` (containing `(piv, true)`) and `i₂` (containing
  `(piv, false)`) on existential pivot `piv`. -/
  | res (i₁ i₂ piv : ℕ)
  /-- Existential clause weakening of earlier line `i` by existential literal `(x, b)`. -/
  | existWeak (i x : ℕ) (b : Bool)
  /-- Strategy weakening of earlier line `i` replacing `M^u = trivial` by constant `b`. -/
  | univWeak (i u : ℕ) (b : Bool)
  deriving DecidableEq

/-- Sum representation of `MResStep` for encoding and polynomial-time pattern matching. -/
abbrev MResStepSum : Type :=
  ℕ ⊕ (((ℕ × ℕ) × ℕ) ⊕ (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool)))

/-- Convert `MResStep` to its sum representation. -/
@[expose] def MResStep.toSum : MResStep → MResStepSum
  | .axiomIdx a => .inl a
  | .res i₁ i₂ piv => .inr (.inl ((i₁, i₂), piv))
  | .existWeak i x b => .inr (.inr (.inl ((i, x), b)))
  | .univWeak i u b => .inr (.inr (.inr ((i, u), b)))

/-- `MResStep.toSum` on `.axiomIdx`. -/
@[simp] theorem MResStep.toSum_axiomIdx (a : ℕ) : MResStep.toSum (.axiomIdx a) = .inl a := rfl

/-- `MResStep.toSum` on `.res`. -/
@[simp] theorem MResStep.toSum_res (i₁ i₂ piv : ℕ) :
    MResStep.toSum (.res i₁ i₂ piv) = .inr (.inl ((i₁, i₂), piv)) := rfl

/-- `MResStep.toSum` on `.existWeak`. -/
@[simp] theorem MResStep.toSum_existWeak (i x : ℕ) (b : Bool) :
    MResStep.toSum (.existWeak i x b) = .inr (.inr (.inl ((i, x), b))) := rfl

/-- `MResStep.toSum` on `.univWeak`. -/
@[simp] theorem MResStep.toSum_univWeak (i u : ℕ) (b : Bool) :
    MResStep.toSum (.univWeak i u b) = .inr (.inr (.inr ((i, u), b))) := rfl

/-- Convert `MResStepSum` back to `MResStep`. -/
@[expose] def MResStep.ofSum : MResStepSum → MResStep
  | .inl a => .axiomIdx a
  | .inr (.inl ((i₁, i₂), piv)) => .res i₁ i₂ piv
  | .inr (.inr (.inl ((i, x), b))) => .existWeak i x b
  | .inr (.inr (.inr ((i, u), b))) => .univWeak i u b

private theorem MResStep.ofSum_toSum (s : MResStep) : MResStep.ofSum (MResStep.toSum s) = s := by
  cases s <;> rfl

private theorem MResStep.toSum_ofSum (s : MResStepSum) : MResStep.toSum (MResStep.ofSum s) = s := by
  rcases s with _ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Sum encoding of `MResStepSum`. -/
abbrev encMResStepSum : MResStepSum ↪ List Bool :=
  encSum encNat
    (encSum (encPair (encPair encNat encNat) encNat)
      (encSum (encPair (encPair encNat encNat) encBool)
        (encPair (encPair encNat encNat) encBool)))

/-- Injective bit-string encoding of `MResStep`. -/
@[expose] def encMResStep : MResStep ↪ List Bool :=
  (⟨MResStep.toSum, fun a b h ↦ by
    have := congrArg MResStep.ofSum h
    simpa only [MResStep.ofSum_toSum] using this⟩ : MResStep ↪ MResStepSum).trans
    encMResStepSum

/-- Bit-length of `encMResStep (.axiomIdx a)`. -/
@[simp] theorem length_encMResStep_axiomIdx (a : ℕ) :
    (encMResStep (.axiomIdx a)).length = 1 + (encNat a).length := by
  change (encMResStepSum (.inl a)).length = _
  simp only [encMResStepSum, length_encSum, Sum.elim_inl]
  omega

/-- Bit-length of `encMResStep (.res i₁ i₂ piv)`. -/
@[simp] theorem length_encMResStep_res (i₁ i₂ piv : ℕ) :
    (encMResStep (.res i₁ i₂ piv)).length =
      2 + (2 * (2 * (encNat i₁).length + 1 + (encNat i₂).length) + 1 + (encNat piv).length) := by
  change (encMResStepSum (.inr (.inl ((i₁, i₂), piv)))).length = _
  simp only [encMResStepSum, length_encSum, Sum.elim_inr, Sum.elim_inl, length_encPair]
  omega

/-- Bit-length of `encMResStep (.existWeak i x b)`. -/
@[simp] theorem length_encMResStep_existWeak (i x : ℕ) (b : Bool) :
    (encMResStep (.existWeak i x b)).length =
      3 + (2 * (2 * (encNat i).length + 1 + (encNat x).length) + 1 + 1) := by
  have hb : (encBool b).length = 1 := rfl
  change (encMResStepSum (.inr (.inr (.inl ((i, x), b))))).length = _
  simp only [encMResStepSum, length_encSum, Sum.elim_inr, Sum.elim_inl, length_encPair, hb]
  omega

/-- Bit-length of `encMResStep (.univWeak i u b)`. -/
@[simp] theorem length_encMResStep_univWeak (i u : ℕ) (b : Bool) :
    (encMResStep (.univWeak i u b)).length =
      3 + (2 * (2 * (encNat i).length + 1 + (encNat u).length) + 1 + 1) := by
  have hb : (encBool b).length = 1 := rfl
  change (encMResStepSum (.inr (.inr (.inr ((i, u), b))))).length = _
  simp only [encMResStepSum, length_encSum, Sum.elim_inr, length_encPair, hb]
  omega

/-- Total polynomial-degree decoder for `encMResStep`. -/
def mresStepDecoder : Decoder encMResStep :=
  (Decoder.nat.sum
    (((Decoder.nat.pair Decoder.nat).pair Decoder.nat).sum
      (((Decoder.nat.pair Decoder.nat).pair Decoder.bool).sum
        ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)))).map
    MResStep.ofSum MResStep.toSum MResStep.ofSum_toSum
    (fun a ↦ congrArg encMResStepSum (MResStep.toSum_ofSum a))

/-- Encoding of an `M-Res` derivation entry `MResLine × MResStep`. -/
abbrev encMResEntry : (MResLine × MResStep) ↪ List Bool :=
  encPair encMResLine encMResStep

/-- Bit-length of `encMResEntry e`. -/
theorem length_encMResEntry (e : MResLine × MResStep) :
    (encMResEntry e).length = 2 * (encMResLine e.1).length + 1 + (encMResStep e.2).length :=
  length_encPair e

/-- Decoder for `MResLine × MResStep`. -/
def mresEntryDecoder : Decoder encMResEntry :=
  mresLineDecoder.pair mresStepDecoder

/-- Boolean non-tautology check for an existential clause. -/
@[expose] def mresClauseNonTautB (c : Clause ℕ) : Bool :=
  !(c.any fun l ↦ decide ((l.1, !l.2) ∈ c))

/-- Empty clause is non-tautological. -/
@[simp] theorem mresClauseNonTautB_nil : mresClauseNonTautB [] = true := rfl

/-- Characterization of `mresClauseNonTautB c = true`. -/
theorem mresClauseNonTautB_eq_true_iff {c : Clause ℕ} :
    mresClauseNonTautB c = true ↔ ∀ l ∈ c, (l.1, !l.2) ∉ c := by
  simp [mresClauseNonTautB]

/-- Boolean well-formedness check for an `MResLine` at derivation index `idx`:
- `C` contains only existential variables, is non-tautological, and is duplicate-free;
- `maps` has keys equal to `Φ.univVars`, and each `M^u` passes `MergeMap.wfB Φ u (idx + 3)`. -/
@[expose] def mresLineWfB (Φ : PCNF) (idx : ℕ) (L : MResLine) : Bool :=
  (L.1.all fun l ↦ decide (l.1 ∈ Φ.existVars)) &&
    mresClauseNonTautB L.1 &&
    decide (L.2.map Prod.fst = Φ.univVars) &&
    (L.2.all fun p ↦ p.2.wfB Φ p.1 (idx + 3))

/-- Characterization of `mresLineWfB Φ idx L = true`. -/
theorem mresLineWfB_eq_true_iff {Φ : PCNF} {idx : ℕ} {L : MResLine} :
    mresLineWfB Φ idx L = true ↔
      (∀ l ∈ L.1, l.1 ∈ Φ.existVars) ∧ mresClauseNonTautB L.1 = true ∧
      L.2.map Prod.fst = Φ.univVars ∧ ∀ p ∈ L.2, p.2.wfB Φ p.1 (idx + 3) = true := by
  simp only [mresLineWfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- Convert a non-tautological matrix clause `A` of `Φ` into its axiom `MResLine`. -/
@[expose] def axiomMResLine (Φ : PCNF) (A : Clause ℕ) : MResLine :=
  let C := (A.filter fun l ↦ decide (l.1 ∈ Φ.existVars)).eraseDupsBy (· == ·)
  let maps := Φ.univVars.map fun u ↦
    if decide ((u, true) ∈ A) then (u, MergeMap.mkConst false)
    else if decide ((u, false) ∈ A) then (u, MergeMap.mkConst true)
    else (u, .trivial)
  (C, maps)

/-- Existential clause of `axiomMResLine Φ A`. -/
@[simp] theorem axiomMResLine_fst (Φ : PCNF) (A : Clause ℕ) :
    (axiomMResLine Φ A).1 = (A.filter fun l ↦ decide (l.1 ∈ Φ.existVars)).eraseDupsBy (· == ·) :=
  rfl

/-- Merge-map table of `axiomMResLine Φ A`. -/
@[simp] theorem axiomMResLine_snd (Φ : PCNF) (A : Clause ℕ) :
    (axiomMResLine Φ A).2 = Φ.univVars.map fun u ↦
      if decide ((u, true) ∈ A) then (u, MergeMap.mkConst false)
      else if decide ((u, false) ∈ A) then (u, MergeMap.mkConst true)
      else (u, .trivial) := rfl

/-- Combine two aligned `(u, MergeMap)` tables for existential pivot `piv` at line index `idx`. -/
@[expose] def mergeMapsListsB (Φ : PCNF) (piv idx : ℕ)
    (maps₁ maps₂ : List (ℕ × MergeMap)) : Option (List (ℕ × MergeMap)) :=
  if maps₁.length != maps₂.length then none
  else
    let pairs := (maps₁.zip maps₂).map fun q ↦
      if q.1.1 == q.2.1 then
        (MergeMap.mergeStepB Φ q.1.1 piv (idx + 2) q.1.2 q.2.2).map fun M₃ ↦ (q.1.1, M₃)
      else none
    if pairs.all Option.isSome then some (pairs.map fun o ↦ o.getD (0, .trivial))
    else none

/-- Elementwise characterization of `mergeMapsListsB Φ piv idx maps₁ maps₂ = some maps₃`. -/
theorem mergeMapsListsB_eq_some_iff {Φ : PCNF} {piv idx : ℕ}
    {maps₁ maps₂ maps₃ : List (ℕ × MergeMap)} :
    mergeMapsListsB Φ piv idx maps₁ maps₂ = some maps₃ ↔
      maps₁.length = maps₂.length ∧ maps₃.length = maps₁.length ∧
      ∀ (i : ℕ) (h₁ : i < maps₁.length) (h₂ : i < maps₂.length) (h₃ : i < maps₃.length),
        (maps₁[i]).1 = (maps₂[i]).1 ∧ (maps₃[i]).1 = (maps₁[i]).1 ∧
        MergeMap.mergeStepB Φ (maps₁[i]).1 piv (idx + 2) (maps₁[i]).2 (maps₂[i]).2 =
          some (maps₃[i]).2 := by
  unfold mergeMapsListsB
  by_cases hlen : maps₁.length = maps₂.length
  · have hne : (maps₁.length != maps₂.length) = false := by simp [hlen]
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    set pairs := (maps₁.zip maps₂).map fun q ↦
      if q.1.1 == q.2.1 then
        (MergeMap.mergeStepB Φ q.1.1 piv (idx + 2) q.1.2 q.2.2).map fun M₃ ↦ (q.1.1, M₃)
      else none
    have hplen : pairs.length = maps₁.length := by simp [pairs, hlen]
    constructor
    · intro h
      split_ifs at h with hall
      simp only [Option.some.injEq] at h; subst h
      refine ⟨hlen, by simp [hplen], fun i hi1 hi2 hi3 ↦ ?_⟩
      have hpi : i < pairs.length := by omega
      have his : (pairs[i]).isSome = true := List.all_eq_true.1 hall _ (List.getElem_mem hpi)
      simp only [pairs, List.getElem_map, List.getElem_zip] at his ⊢
      split_ifs at his with hu
      · rw [Option.isSome_map] at his
        obtain ⟨M₃, hM₃⟩ := Option.isSome_iff_exists.1 his
        rw [hM₃]; simp [beq_iff_eq.1 hu]
      · simp at his
    · rintro ⟨-, h3len, hspec⟩
      have hall : pairs.all Option.isSome = true := by
        refine List.all_eq_true.2 fun o ho ↦ ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
        obtain ⟨hu, -, hm⟩ := hspec i (by omega) (by omega) (by omega)
        simp only [pairs, List.getElem_map, List.getElem_zip, beq_iff_eq.2 hu, ↓reduceIte, hm,
          Option.isSome_map, Option.isSome_some]
      simp only [hall, ↓reduceIte, Option.some.injEq]
      refine List.ext_getElem (by simp [hplen, h3len]) fun i hi1 hi2 ↦ ?_
      obtain ⟨hu, hu3, hm⟩ := hspec i (by omega) (by omega) hi2
      simp only [pairs, List.getElem_map, List.getElem_zip, beq_iff_eq.2 hu, ↓reduceIte, hm,
        Option.map_some, Option.getD_some]
      exact Prod.ext hu3.symm rfl
  · have hne : (maps₁.length != maps₂.length) = true := bne_iff_ne.2 hlen
    rw [hne]; simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h; exact absurd h hlen

/-- Default dummy `MResLine × MResStep` for total `List.getD` indexing. -/
@[expose] def dummyMResEntry : MResLine × MResStep := (([], []), .axiomIdx 0)

/-- First component of `dummyMResEntry`. -/
@[simp] theorem dummyMResEntry_fst : dummyMResEntry.1 = ([], []) := rfl

/-- Second component of `dummyMResEntry`. -/
@[simp] theorem dummyMResEntry_snd : dummyMResEntry.2 = .axiomIdx 0 := rfl

/-- Boolean verifier for a single step `entry` at index `idx` of `ls` under `mode`. -/
@[expose] def checkMResStepB (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (idx : ℕ) (entry : MResLine × MResStep) : Bool :=
  let L := entry.1
  mresLineWfB Φ idx L &&
  match entry.2 with
  | .axiomIdx aIdx =>
    let A := Φ.matrix.getD aIdx []
    decide (aIdx < Φ.matrix.length) && mresClauseNonTautB A && decide (L = axiomMResLine Φ A)
  | .res i₁ i₂ piv =>
    let L₁ := (ls.getD i₁ dummyMResEntry).1
    let L₂ := (ls.getD i₂ dummyMResEntry).1
    decide (i₁ < idx) && decide (i₂ < idx) &&
      decide (piv ∈ Φ.existVars) &&
      decide ((piv, true) ∈ L₁.1) && decide ((piv, false) ∈ L₂.1) &&
      decide (L.1 = (L₁.1.filter (· != (piv, true)) ++
        L₂.1.filter (· != (piv, false))).eraseDupsBy (· == ·)) &&
      (mergeMapsListsB Φ piv idx L₁.2 L₂.2 == some L.2)
  | .existWeak i x b =>
    let L₁ := (ls.getD i dummyMResEntry).1
    mode.allowsExistWeak && decide (i < idx) && decide (x ∈ Φ.existVars) &&
      decide ((x, !b) ∉ L₁.1) &&
      decide (L.1 = (L₁.1 ++ [(x, b)]).eraseDupsBy (· == ·)) &&
      decide (L.2 = L₁.2)
  | .univWeak i u b =>
    let L₁ := (ls.getD i dummyMResEntry).1
    mode.allowsUnivWeak && decide (i < idx) && decide (u ∈ Φ.univVars) &&
      decide (L.1 = L₁.1) &&
      (L₁.2.any fun p ↦ p.1 == u && (p.2 == .trivial)) &&
      decide (L.2 = L₁.2.map fun p ↦ if p.1 == u then (p.1, MergeMap.mkConst b) else p)

/-- Step equation for `checkMResStepB` on an `.axiomIdx` step. -/
theorem checkMResStepB_axiomIdx (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (idx aIdx : ℕ) (L : MResLine) :
    checkMResStepB mode Φ ls idx (L, .axiomIdx aIdx) =
      (mresLineWfB Φ idx L &&
        (decide (aIdx < Φ.matrix.length) && mresClauseNonTautB (Φ.matrix.getD aIdx []) &&
          decide (L = axiomMResLine Φ (Φ.matrix.getD aIdx [])))) := rfl

/-- Step equation for `checkMResStepB` on a `.res` step. -/
theorem checkMResStepB_res (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (idx i₁ i₂ piv : ℕ) (L : MResLine) :
    checkMResStepB mode Φ ls idx (L, .res i₁ i₂ piv) =
      (mresLineWfB Φ idx L &&
        (decide (i₁ < idx) && decide (i₂ < idx) && decide (piv ∈ Φ.existVars) &&
          decide ((piv, true) ∈ (ls.getD i₁ dummyMResEntry).1.1) &&
          decide ((piv, false) ∈ (ls.getD i₂ dummyMResEntry).1.1) &&
          decide (L.1 = ((ls.getD i₁ dummyMResEntry).1.1.filter (· != (piv, true)) ++
            (ls.getD i₂ dummyMResEntry).1.1.filter (· != (piv, false))).eraseDupsBy (· == ·)) &&
          (mergeMapsListsB Φ piv idx (ls.getD i₁ dummyMResEntry).1.2
            (ls.getD i₂ dummyMResEntry).1.2 == some L.2))) := rfl

/-- Step equation for `checkMResStepB` on an `.existWeak` step. -/
theorem checkMResStepB_existWeak (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (idx i x : ℕ) (b : Bool) (L : MResLine) :
    checkMResStepB mode Φ ls idx (L, .existWeak i x b) =
      (mresLineWfB Φ idx L &&
        (mode.allowsExistWeak && decide (i < idx) && decide (x ∈ Φ.existVars) &&
          decide ((x, !b) ∉ (ls.getD i dummyMResEntry).1.1) &&
          decide (L.1 = ((ls.getD i dummyMResEntry).1.1 ++ [(x, b)]).eraseDupsBy (· == ·)) &&
          decide (L.2 = (ls.getD i dummyMResEntry).1.2))) := rfl

/-- Step equation for `checkMResStepB` on a `.univWeak` step. -/
theorem checkMResStepB_univWeak (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep))
    (idx i u : ℕ) (b : Bool) (L : MResLine) :
    checkMResStepB mode Φ ls idx (L, .univWeak i u b) =
      (mresLineWfB Φ idx L &&
        (mode.allowsUnivWeak && decide (i < idx) && decide (u ∈ Φ.univVars) &&
          decide (L.1 = (ls.getD i dummyMResEntry).1.1) &&
          ((ls.getD i dummyMResEntry).1.2.any fun p ↦ p.1 == u && (p.2 == .trivial)) &&
          decide (L.2 = (ls.getD i dummyMResEntry).1.2.map fun p ↦
            if p.1 == u then (p.1, MergeMap.mkConst b) else p))) := rfl

/-- Boolean verifier for an `M-Res` refutation of `Φ` under `mode`. -/
@[expose] def checkMResDerivB (mode : MResMode) (Φ : PCNF)
    (ls : List (MResLine × MResStep)) : Bool :=
  Φ.wellFormedB && !ls.isEmpty &&
    (ls.zipIdx.all fun p ↦ checkMResStepB mode Φ ls p.2 p.1) &&
    decide ((ls.getD (ls.length - 1) dummyMResEntry).1.1 = [])

/-- Predicate expressing that every line of `ls` passes `checkMResStepB`. -/
@[expose] def IsMResDeriv (mode : MResMode) (Φ : PCNF) (ls : List (MResLine × MResStep)) : Prop :=
  ∀ p ∈ ls.zipIdx, checkMResStepB mode Φ ls p.2 p.1 = true

/-- Compute, for each prefix of `ls`, the list of existential pivot variables resolved along any
DAG path ending at line `i`, together with a Boolean flag recording whether every resolution step
satisfies the regularity constraint (no pivot resolved twice along any path). -/
@[expose] def regularTraceB (ls : List (MResLine × MResStep)) : List (List ℕ) × Bool :=
  ls.foldl (fun (st : List (List ℕ) × Bool) (entry : MResLine × MResStep) ↦
    match entry.2 with
    | .axiomIdx _ => (st.1 ++ [[]], st.2)
    | .existWeak i _ _ | .univWeak i _ _ =>
      (st.1 ++ [st.1.getD i []], st.2)
    | .res i₁ i₂ piv =>
      let r₁ := st.1.getD i₁ []
      let r₂ := st.1.getD i₂ []
      let ok := !(decide (piv ∈ r₁)) && !(decide (piv ∈ r₂))
      (st.1 ++ [(piv :: (r₁ ++ r₂)).eraseDupsBy (· == ·)], st.2 && ok))
    ([], true)

/-- Empty derivation has empty regular trace and flag `true`. -/
@[simp] theorem regularTraceB_nil : regularTraceB [] = ([], true) := rfl

/-- Appending one step updates `regularTraceB` by one fold step. -/
theorem regularTraceB_append_singleton (ls : List (MResLine × MResStep))
    (entry : MResLine × MResStep) :
    regularTraceB (ls ++ [entry]) =
      let st := regularTraceB ls
      match entry.2 with
      | .axiomIdx _ => (st.1 ++ [[]], st.2)
      | .existWeak i _ _ | .univWeak i _ _ => (st.1 ++ [st.1.getD i []], st.2)
      | .res i₁ i₂ piv =>
        let r₁ := st.1.getD i₁ []
        let r₂ := st.1.getD i₂ []
        let ok := !(decide (piv ∈ r₁)) && !(decide (piv ∈ r₂))
        (st.1 ++ [(piv :: (r₁ ++ r₂)).eraseDupsBy (· == ·)], st.2 && ok) := by
  simp [regularTraceB]

/-- Boolean verifier for a **regular** `M-Res` refutation of `Φ` under `mode`: valid `M-Res`
refutation in which no existential variable is resolved twice along any DAG path. -/
@[expose] def checkMResRegularB (mode : MResMode) (Φ : PCNF)
    (ls : List (MResLine × MResStep)) : Bool :=
  checkMResDerivB mode Φ ls && (regularTraceB ls).2

/-- Characterization of `checkMResRegularB mode Φ ls = true`. -/
theorem checkMResRegularB_eq_true_iff {mode : MResMode} {Φ : PCNF}
    {ls : List (MResLine × MResStep)} :
    checkMResRegularB mode Φ ls = true ↔
      checkMResDerivB mode Φ ls = true ∧ (regularTraceB ls).2 = true := by
  simp [checkMResRegularB]

/-! ### Exact bijection characterization of `MergeMap.isIsoB` -/

namespace MergeMap

private theorem mem_eraseDupsBy_pair {l : List (ℕ × ℕ)} {a : ℕ × ℕ} :
    a ∈ l.eraseDupsBy (· == ·) ↔ a ∈ l := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons x t =>
      simp only [List.length_cons] at hl
      rw [List.eraseDupsBy_cons, List.mem_cons, List.mem_cons]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, false_or]
        rw [ih _ ((List.length_filter_le _ _).trans_lt (by omega)) rfl, List.mem_filter]
        exact ⟨And.left, fun ha ↦ ⟨ha, by simp [hax]⟩⟩

private theorem mem_isoExpandStep_of_mem {ns₁ ns₂ : List (ℕ × MergeNode)} {R : List (ℕ × ℕ)}
    {p : ℕ × ℕ} (hp : p ∈ R) : p ∈ isoExpandStep ns₁ ns₂ R := by
  unfold isoExpandStep
  split_ifs
  · exact hp
  · exact mem_eraseDupsBy_pair.2 (List.mem_append_left _ hp)

private theorem nodup_eraseDupsBy_pair (l : List (ℕ × ℕ)) :
    (l.eraseDupsBy (· == ·)).Nodup := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons x t =>
      simp only [List.length_cons] at hl
      rw [List.eraseDupsBy_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih _ ((List.length_filter_le _ _).trans_lt (by omega)) _ rfl⟩
      have := mem_eraseDupsBy_pair.1 hmem
      rw [List.mem_filter] at this; simp at this

/-- Root pair `(r₁, r₂)` always belongs to `isoRel r₁ r₂ ns₁ ns₂`. -/
theorem root_mem_isoRel (r₁ r₂ : ℕ) (ns₁ ns₂ : List (ℕ × MergeNode)) :
    (r₁, r₂) ∈ isoRel r₁ r₂ ns₁ ns₂ := by
  have hsub : ∀ t, (r₁, r₂) ∈ (isoExpandStep ns₁ ns₂)^[t] [(r₁, r₂)] := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply']; exact mem_isoExpandStep_of_mem ih
  exact hsub (ns₁.length + 1)

/-- Whenever `isoRel` stays within `ns₁.length` pairs, it is closed under branch children. -/
theorem isoRel_fixed_point {r₁ r₂ : ℕ} {ns₁ ns₂ : List (ℕ × MergeNode)}
    (hlen : (isoRel r₁ r₂ ns₁ ns₂).length ≤ ns₁.length) :
    ∀ p ∈ isoRel r₁ r₂ ns₁ ns₂, ∀ x₁ a₁ b₁ x₂ a₂ b₂,
      nodeLookup ns₁ p.1 = some (.branch x₁ a₁ b₁) →
      nodeLookup ns₂ p.2 = some (.branch x₂ a₂ b₂) →
      (a₁, a₂) ∈ isoRel r₁ r₂ ns₁ ns₂ ∧ (b₁, b₂) ∈ isoRel r₁ r₂ ns₁ ns₂ := by
  let step := isoExpandStep ns₁ ns₂
  have hmono : ∀ t, (step^[t] [(r₁, r₂)]).Nodup ∧
      ∀ p ∈ step^[t] [(r₁, r₂)], p ∈ step^[t + 1] [(r₁, r₂)] := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp, fun p hp ↦ ?_⟩
      simpa [Function.iterate_one] using mem_isoExpandStep_of_mem hp
    | succ t ih =>
      refine ⟨?_, fun p hp ↦ ?_⟩
      · rw [Function.iterate_succ_apply']
        unfold step isoExpandStep
        split_ifs
        · exact ih.1
        · exact nodup_eraseDupsBy_pair _
      · rw [Function.iterate_succ_apply']
        exact mem_isoExpandStep_of_mem hp
  have hsub_iter : ∀ t₁ t₂, t₁ ≤ t₂ → ∀ p ∈ step^[t₁] [(r₁, r₂)], p ∈ step^[t₂] [(r₁, r₂)] := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact fun _ h ↦ h
    | @step m _ ih => exact fun p hp ↦ (hmono m).2 p (ih p hp)
  have hlen_mono : ∀ t₁ t₂, t₁ ≤ t₂ →
    (step^[t₁] [(r₁, r₂)]).length ≤ (step^[t₂] [(r₁, r₂)]).length :=
    fun t₁ t₂ hle ↦ by
      have hcard := Finset.card_le_card (Finset.subset_iff.2 fun p hp ↦
        List.mem_toFinset.2 (hsub_iter t₁ t₂ hle p (List.mem_toFinset.1 hp)))
      rw [List.toFinset_card_of_nodup (hmono t₁).1,
        List.toFinset_card_of_nodup (hmono t₂).1] at hcard
      exact hcard
  have hexFix : ∃ t ≤ ns₁.length, (step^[t] [(r₁, r₂)]).length =
    (step^[t + 1] [(r₁, r₂)]).length := by
    by_contra hall
    push Not at hall
    have hgt : ∀ t ≤ ns₁.length + 1, t + 1 ≤ (step^[t] [(r₁, r₂)]).length := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hlen_mono t (t + 1) (Nat.le_succ t)
        have hne := hall t (by omega)
        omega
    have := hgt (ns₁.length + 1) le_rfl
    change ns₁.length + 2 ≤ (isoRel r₁ r₂ ns₁ ns₂).length at this
    omega
  obtain ⟨t, ht, hfix⟩ := hexFix
  have hsame : ∀ p, p ∈ step^[t + 1] [(r₁, r₂)] ↔ p ∈ step^[t] [(r₁, r₂)] := by
    intro p
    refine ⟨fun hp ↦ ?_, (hmono t).2 p⟩
    by_contra hnot
    have hsub : (step^[t] [(r₁, r₂)]).toFinset ⊂ (step^[t + 1] [(r₁, r₂)]).toFinset := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_iff.2 fun q hq ↦
        List.mem_toFinset.2 ((hmono t).2 q (List.mem_toFinset.1 hq)), fun heq ↦ hnot ?_⟩
      exact List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hp)
    have hlt := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup (hmono t).1, List.toFinset_card_of_nodup (hmono (t +
      1)).1] at hlt
    omega
  have hstepEq : ∀ R : List (ℕ × ℕ), R.length ≤ ns₁.length →
      step R = (R ++ R.flatMap fun q ↦
        match nodeLookup ns₁ q.1, nodeLookup ns₂ q.2 with
        | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
        | _, _ => []).eraseDupsBy (· == ·) := fun R hR ↦ by
    unfold step isoExpandStep
    simp only [not_lt.2 hR, ↓reduceIte]
    rfl
  have heqRel : ∀ p, p ∈ isoRel r₁ r₂ ns₁ ns₂ ↔ p ∈ step^[t] [(r₁, r₂)] := by
    have h1 : ∀ k, ∀ p, p ∈ step^[t + k] [(r₁, r₂)] ↔ p ∈ step^[t] [(r₁, r₂)] := by
      intro k
      induction k with
      | zero => exact fun _ ↦ Iff.rfl
      | succ k ih =>
        have hlenTK : (step^[t + k] [(r₁, r₂)]).length = (step^[t] [(r₁, r₂)]).length := by
          have hcard := Finset.card_bij (s := (step^[t + k] [(r₁, r₂)]).toFinset)
            (t := (step^[t] [(r₁, r₂)]).toFinset) (fun a _ ↦ a)
            (fun _ h ↦ List.mem_toFinset.2 ((ih _).1 (List.mem_toFinset.1 h)))
            (fun _ _ _ _ h ↦ h)
            (fun b hb ↦ ⟨b, List.mem_toFinset.2 ((ih _).2 (List.mem_toFinset.1 hb)), rfl⟩)
          rwa [List.toFinset_card_of_nodup (hmono (t + k)).1,
            List.toFinset_card_of_nodup (hmono t).1] at hcard
        have hleTK : (step^[t + k] [(r₁, r₂)]).length ≤ ns₁.length := by
          rw [hlenTK]
          exact (hlen_mono t (ns₁.length + 1) (by omega)).trans hlen
        have hleT : (step^[t] [(r₁, r₂)]).length ≤ ns₁.length :=
          (hlen_mono t (ns₁.length + 1) (by omega)).trans hlen
        intro p
        rw [show t + (k + 1) = (t + k) + 1 by omega, Function.iterate_succ_apply']
        constructor
        · intro hp
          rw [hstepEq _ hleTK, mem_eraseDupsBy_pair, List.mem_append] at hp
          rcases hp with hA | hB
          · exact (ih p).1 hA
          · obtain ⟨q, hq, hqp⟩ := List.mem_flatMap.1 hB
            have hqT : q ∈ step^[t] [(r₁, r₂)] := (ih q).1 hq
            have hqT1 : p ∈ step^[t + 1] [(r₁, r₂)] := by
              rw [Function.iterate_succ_apply', hstepEq _ hleT, mem_eraseDupsBy_pair,
                List.mem_append]
              exact Or.inr (List.mem_flatMap.2 ⟨q, hqT, hqp⟩)
            exact (hsame p).1 hqT1
        · intro hp
          exact mem_isoExpandStep_of_mem ((ih p).2 hp)
    have hsplit : ns₁.length + 1 = t + (ns₁.length + 1 - t) := by omega
    intro p
    have := h1 (ns₁.length + 1 - t) p
    rwa [← hsplit] at this
  intro p hp x₁ a₁ b₁ x₂ a₂ b₂ hn1 hn2
  have hpT : p ∈ step^[t] [(r₁, r₂)] := (heqRel p).1 hp
  have hleT : (step^[t] [(r₁, r₂)]).length ≤ ns₁.length :=
    (hlen_mono t (ns₁.length + 1) (by omega)).trans hlen
  have hstep1 : ∀ q ∈ [(a₁, a₂), (b₁, b₂)], q ∈ step^[t + 1] [(r₁, r₂)] := by
    intro q hq
    rw [Function.iterate_succ_apply', hstepEq _ hleT, mem_eraseDupsBy_pair, List.mem_append]
    exact Or.inr (List.mem_flatMap.2 ⟨p, hpT, by simp [hn1, hn2, hq]⟩)
  exact ⟨(heqRel _).2 ((hsame _).1 (hstep1 _ (by simp))),
    (heqRel _).2 ((hsame _).1 (hstep1 _ (by simp)))⟩

/-- `idsSortedB ns = true` iff `ns.map Prod.fst` is strictly sorted ascending (`Pairwise (· < ·)`).
-/
theorem idsSortedB_eq_true_iff {ns : List (ℕ × MergeNode)} :
    idsSortedB ns = true ↔ (ns.map Prod.fst).Pairwise (· < ·) := by
  induction ns with
  | nil => simp [idsSortedB]
  | cons a t ih =>
    cases t with
    | nil => simp [idsSortedB]
    | cons b t =>
      simp only [idsSortedB, List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq, List.map_cons, List.pairwise_cons] at ih ⊢
      constructor
      · rintro ⟨hab, hrest⟩
        have hpw := ih.1 hrest
        refine ⟨fun x hx ↦ ?_, hpw⟩
        rcases List.mem_cons.1 hx with rfl | hxt
        · exact hab
        · exact hab.trans (hpw.1 x hxt)
      · rintro ⟨h1, h2⟩
        exact ⟨h1 b.1 (by simp), ih.2 h2⟩

/-- In a sorted node table, `nodeLookup ns id = some nd` iff `(id, nd) ∈ ns`. -/
theorem nodeLookup_eq_some_iff_of_sorted {ns : List (ℕ × MergeNode)}
    (hs : idsSortedB ns = true) {id : ℕ} {nd : MergeNode} :
    nodeLookup ns id = some nd ↔ (id, nd) ∈ ns := by
  have hnd : (ns.map Prod.fst).Nodup :=
    (idsSortedB_eq_true_iff.1 hs).imp (fun h ↦ Nat.ne_of_lt h)
  unfold nodeLookup
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k, v⟩, hf, rfl⟩
    have hk : k = id := beq_iff_eq.1 (by simpa using List.find?_some hf)
    subst hk
    exact List.mem_of_find?_eq_some hf
  · intro hmem
    obtain ⟨p, hf⟩ : ∃ p, ns.find? (fun q ↦ q.1 == id) = some p := by
      cases hf : ns.find? (fun q ↦ q.1 == id) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have := (List.find?_eq_none.1 hf) (id, nd) hmem
        simp at this
    refine ⟨p, hf, ?_⟩
    have hpMem := List.mem_of_find?_eq_some hf
    have hp1 : p.1 = id := beq_iff_eq.1 (by simpa using List.find?_some hf)
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
    obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hpMem
    have hij : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simp [hei, hej, hp1]))
    subst hij; rw [hei] at hej; exact (congrArg Prod.snd hej).symm

/-- Characterization of `MergeMap.wfB Φ u idBound (.dag r ns) = true`. -/
theorem wfB_dag_iff {Φ : PCNF} {u idBound r : ℕ} {ns : List (ℕ × MergeNode)} :
    (MergeMap.dag r ns).wfB Φ u idBound = true ↔
      idsSortedB ns = true ∧ (∃ nd, (r, nd) ∈ ns) ∧
      ∀ p ∈ ns, p.1 < idBound ∧
        match p.2 with
        | .const _ => True
        | .branch x a b => x ∈ Φ.existVars ∧ Φ.Precedes x u ∧ a < p.1 ∧ b < p.1 ∧
            (∃ nd, (a, nd) ∈ ns) ∧ (∃ nd, (b, nd) ∈ ns) := by
  unfold wfB
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hs, ⟨q, hq, hqr⟩⟩, hall⟩
    refine ⟨hs, ⟨q.2, hqr ▸ hq⟩, fun p hp ↦ ?_⟩
    obtain ⟨hlt, hm⟩ := hall p hp
    refine ⟨hlt, ?_⟩
    cases hnd : p.2 with
    | const _ => trivial
    | branch x a b =>
      rw [hnd] at hm
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
        PCNF.precedesB_eq_true_iff] at hm
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨qa, hqa, hqar⟩⟩, ⟨qb, hqb, hqbr⟩⟩ := hm
      exact ⟨h1, h2, h3, h4, ⟨qa.2, hqar ▸ hqa⟩, ⟨qb.2, hqbr ▸ hqb⟩⟩
  · rintro ⟨hs, ⟨nd, hrm⟩, hall⟩
    refine ⟨⟨hs, ⟨(r, nd), hrm, rfl⟩⟩, fun p hp ↦ ?_⟩
    obtain ⟨hlt, hm⟩ := hall p hp
    refine ⟨hlt, ?_⟩
    cases hnd : p.2 with
    | const _ => rfl
    | branch x a b =>
      rw [hnd] at hm
      obtain ⟨h1, h2, h3, h4, ⟨nda, ha⟩, ⟨ndb, hb⟩⟩ := hm
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
        PCNF.precedesB_eq_true_iff]
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨(a, nda), ha, rfl⟩⟩, ⟨(b, ndb), hb, rfl⟩⟩

/-- In a well-formed DAG, `evalFuel ns α f id` is independent of fuel once `id < f`. -/
theorem evalFuel_eq_of_lt {Φ : PCNF} {u idBound r : ℕ} {ns : List (ℕ × MergeNode)}
    (hwf : (MergeMap.dag r ns).wfB Φ u idBound = true) (α : ℕ → Bool) :
    ∀ {id f₁ f₂ : ℕ}, (∃ nd, (id, nd) ∈ ns) → id < f₁ → id < f₂ →
      evalFuel ns α f₁ id = evalFuel ns α f₂ id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
    intro f₁ f₂ ⟨nd, hnd⟩ hf₁ hf₂
    rcases f₁ with _ | f₁; · omega
    rcases f₂ with _ | f₂; · omega
    obtain ⟨hs, -, hall⟩ := wfB_dag_iff.1 hwf
    have hlu := (nodeLookup_eq_some_iff_of_sorted hs).2 hnd
    simp only [evalFuel, hlu]
    cases h : nd with
    | const b => rfl
    | branch x a b =>
      rw [h] at hnd
      obtain ⟨_, _, _, ha, hb, hma, hmb⟩ := hall (id, .branch x a b) hnd
      dsimp only
      split_ifs
      · exact ih b hb hmb (by omega) (by omega)
      · exact ih a ha hma (by omega) (by omega)

/-- Unfolding of `MergeMap.eval` on a well-formed branch root. -/
theorem eval_dag_branch {Φ : PCNF} {u idBound r : ℕ} {ns : List (ℕ × MergeNode)}
    (hwf : (MergeMap.dag r ns).wfB Φ u idBound = true) {x a b : ℕ}
    (hroot : (r, .branch x a b) ∈ ns) (α : ℕ → Bool) :
    (MergeMap.dag r ns).eval α =
      if α x then (MergeMap.dag b ns).eval α else (MergeMap.dag a ns).eval α := by
  obtain ⟨hs, -, hall⟩ := wfB_dag_iff.1 hwf
  obtain ⟨_, _, _, ha, hb, hma, hmb⟩ := hall _ hroot
  have hlu := (nodeLookup_eq_some_iff_of_sorted hs).2 hroot
  dsimp only [MergeMap.eval]
  rw [evalFuel, hlu]
  dsimp only at ha hb ⊢
  split_ifs
  · exact evalFuel_eq_of_lt hwf α hmb hb (Nat.lt_succ_self b)
  · exact evalFuel_eq_of_lt hwf α hma ha (Nat.lt_succ_self a)

/-- Unfolding of `MergeMap.eval` on a constant root. -/
theorem eval_dag_const {Φ : PCNF} {u idBound r : ℕ} {ns : List (ℕ × MergeNode)}
    (hwf : (MergeMap.dag r ns).wfB Φ u idBound = true) {b : Bool}
    (hroot : (r, .const b) ∈ ns) (α : ℕ → Bool) :
    (MergeMap.dag r ns).eval α = b := by
  obtain ⟨hs, -, -⟩ := wfB_dag_iff.1 hwf
  have hlu := (nodeLookup_eq_some_iff_of_sorted hs).2 hroot
  dsimp only [MergeMap.eval]
  rw [evalFuel, hlu]

/-- `MergeMap.eval` of a well-formed DAG depends only on existential variables preceding `u`. -/
theorem eval_congr_of_wfB {Φ : PCNF} {u idBound : ℕ} {M : MergeMap}
    (hwf : M.wfB Φ u idBound = true) {α β : ℕ → Bool}
    (h : ∀ x ∈ Φ.existVars, Φ.Precedes x u → α x = β x) :
    M.eval α = M.eval β := by
  cases M with
  | trivial => rfl
  | dag r ns =>
    suffices ∀ id, (∃ nd, (id, nd) ∈ ns) → evalFuel ns α (id + 1) id = evalFuel ns β (id + 1) id
      from this r (wfB_dag_iff.1 hwf).2.1
    intro id
    induction id using Nat.strongRecOn with
    | ind id ih =>
      rintro ⟨nd, hnd⟩
      obtain ⟨hs, -, hall⟩ := wfB_dag_iff.1 hwf
      have hlu := (nodeLookup_eq_some_iff_of_sorted hs).2 hnd
      simp only [evalFuel, hlu]
      cases hnd' : nd with
      | const _ => rfl
      | branch x a b =>
        rw [hnd'] at hnd
        obtain ⟨_, hxE, hpr, ha, hb, hma, hmb⟩ := hall _ hnd
        dsimp only at ha hb ⊢
        rw [h x hxE hpr]
        split_ifs
        · rw [evalFuel_eq_of_lt hwf α hmb hb (Nat.lt_succ_self b),
            evalFuel_eq_of_lt hwf β hmb hb (Nat.lt_succ_self b)]
          exact ih b hb hmb
        · rw [evalFuel_eq_of_lt hwf α hma ha (Nat.lt_succ_self a),
            evalFuel_eq_of_lt hwf β hma ha (Nat.lt_succ_self a)]
          exact ih a ha hma

/-- Evaluation invariance under `MergeMap.isIsoB`: isomorphic well-formed merge-maps compute the
exact same Boolean function. -/
theorem eval_eq_of_isIsoB {Φ : PCNF} {u idBound : ℕ} {M₁ M₂ : MergeMap}
    (hwf₁ : M₁.wfB Φ u idBound = true) (hwf₂ : M₂.wfB Φ u idBound = true)
    (hiso : M₁.isIsoB M₂ = true) (α : ℕ → Bool) :
    M₁.eval α = M₂.eval α := by
  cases M₁ with
  | trivial =>
    cases M₂ with
    | trivial => rfl
    | dag _ _ => simp [isIsoB] at hiso
  | dag r₁ ns₁ =>
    cases M₂ with
    | trivial => simp [isIsoB] at hiso
    | dag r₂ ns₂ =>
      unfold isIsoB at hiso
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        PCNF.nodupNatB_eq_true_iff] at hiso
      obtain ⟨⟨⟨hlen, hmatch⟩, _⟩, _⟩ := hiso
      have hfix := isoRel_fixed_point hlen
      have hrootMem : (r₁, r₂) ∈ isoRel r₁ r₂ ns₁ ns₂ := by
        have hsub : ∀ t, (r₁, r₂) ∈ (isoExpandStep ns₁ ns₂)^[t] [(r₁, r₂)] := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih => rw [Function.iterate_succ_apply']; exact mem_isoExpandStep_of_mem ih
        exact hsub (ns₁.length + 1)
      suffices ∀ id₁ id₂, (id₁, id₂) ∈ isoRel r₁ r₂ ns₁ ns₂ →
          evalFuel ns₁ α (id₁ + 1) id₁ = evalFuel ns₂ α (id₂ + 1) id₂ from
        this r₁ r₂ hrootMem
      intro id₁
      induction id₁ using Nat.strongRecOn with
      | ind id₁ ih =>
        intro id₂ hmem
        have hm := hmatch (id₁, id₂) hmem
        unfold nodeMatchB at hm
        cases hlu1 : nodeLookup ns₁ id₁ with
        | none => simp [hlu1] at hm
        | some nd₁ =>
          cases hlu2 : nodeLookup ns₂ id₂ with
          | none => simp [hlu1, hlu2] at hm
          | some nd₂ =>
            rw [hlu1, hlu2] at hm
            obtain ⟨hs₁, -, hall₁⟩ := wfB_dag_iff.1 hwf₁
            obtain ⟨hs₂, -, hall₂⟩ := wfB_dag_iff.1 hwf₂
            have h1 := (nodeLookup_eq_some_iff_of_sorted hs₁).1 hlu1
            have h2 := (nodeLookup_eq_some_iff_of_sorted hs₂).1 hlu2
            cases nd₁ with
            | const b₁ =>
              cases nd₂ with
              | const b₂ =>
                simp only [beq_iff_eq] at hm
                simp [evalFuel, hlu1, hlu2, hm]
              | branch _ _ _ => simp at hm
            | branch x₁ a₁ b₁ =>
              cases nd₂ with
              | const _ => simp at hm
              | branch x₂ a₂ b₂ =>
                simp only [beq_iff_eq] at hm
                subst hm
                obtain ⟨_, _, _, ha₁, hb₁, hma₁, hmb₁⟩ := hall₁ _ h1
                obtain ⟨_, _, _, ha₂, hb₂, hma₂, hmb₂⟩ := hall₂ _ h2
                dsimp only at ha₁ hb₁ ha₂ hb₂ ⊢
                obtain ⟨hmemA, hmemB⟩ := hfix (id₁, id₂) hmem x₁ a₁ b₁ x₁ a₂ b₂ hlu1 hlu2
                simp only [evalFuel, hlu1, hlu2]
                split_ifs
                · rw [evalFuel_eq_of_lt hwf₁ α hmb₁ hb₁ (Nat.lt_succ_self b₁),
                    evalFuel_eq_of_lt hwf₂ α hmb₂ hb₂ (Nat.lt_succ_self b₂)]
                  exact ih b₁ hb₁ b₂ hmemB
                · rw [evalFuel_eq_of_lt hwf₁ α hma₁ ha₁ (Nat.lt_succ_self a₁),
                    evalFuel_eq_of_lt hwf₂ α hma₂ ha₂ (Nat.lt_succ_self a₂)]
                  exact ih a₁ ha₁ a₂ hmemA

end MergeMap

/-- Characterization of `checkMResDerivB mode Φ ls = true`. -/
theorem checkMResDerivB_eq_true_iff {mode : MResMode} {Φ : PCNF}
    {ls : List (MResLine × MResStep)} :
    checkMResDerivB mode Φ ls = true ↔
      Φ.WellFormed ∧ ls ≠ [] ∧ IsMResDeriv mode Φ ls ∧
        (ls.getD (ls.length - 1) dummyMResEntry).1.1 = [] := by
  simp only [checkMResDerivB, Bool.and_eq_true, PCNF.wellFormedB_eq_true_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, IsMResDeriv, and_assoc]

/-- Every line of an `IsMResDeriv` passes `mresLineWfB`. -/
theorem IsMResDeriv.lineWfB {mode : MResMode} {Φ : PCNF} {ls : List (MResLine × MResStep)}
    (h : IsMResDeriv mode Φ ls) {k : ℕ} (hk : k < ls.length) :
    mresLineWfB Φ k (ls[k]).1 = true := by
  have hmem : (ls[k], k) ∈ ls.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
  have hs := h _ hmem
  unfold checkMResStepB at hs
  simp only [Bool.and_eq_true] at hs
  exact hs.1

end PrenexQBF
end PaperLib
