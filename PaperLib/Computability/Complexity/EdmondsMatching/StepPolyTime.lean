module

public import PaperLib.Computability.Complexity.EdmondsMatching.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Edmonds' Maximum Weight Matching Algorithm: Single-Step Polynomial-Time Bounds

This module proves that every subroutine of Edmonds' primal-dual maximum-weight perfect matching
algorithm (`edmondsInit`, `expandStep`, `growStep`, `shrinkStep`, `armAugmentData`,
`rebaseOneBlossom`, `augmentStep`, `dualStep`, `edmondsStep`, and `matchingTotalWeight`) is
uniformly computable in polynomial time under the flat binary/structural encodings defined in
`PaperLib.Computability.Complexity.EdmondsMatching.Defs`.

## Main results

* `PaperLib.Complexity.Edmonds.computableInPolyTime_matchingTotalWeight`: evaluating the total
  weight of a matching against a flat integer weight table lies in polynomial time.
* `PaperLib.Complexity.Edmonds.computableInPolyTime_edmondsInit`: `edmondsInit` is computable in
  polynomial time (with unary vertex count `N`).
* `PaperLib.Complexity.Edmonds.computableInPolyTime_edmondsStep`: one iteration of `edmondsStep`
  is uniformly computable in polynomial time (with unary vertex count `N`).

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding-length and generic polynomial-time helpers -/

private theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  change ((l₁ ++ l₂).flatMap (frame ∘ enc)).length = _
  rw [List.flatMap_append, List.length_append]
  rfl

private theorem length_encList_cons {α : Type*} (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc (a :: l)).length = 2 * (enc a).length + 1 + (encList enc l).length := by
  change ((a :: l).flatMap (frame ∘ enc)).length = _
  rw [List.flatMap_cons, List.length_append, Function.comp_apply, length_frame]
  rfl

private theorem length_encList_perm {α : Type*} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  change (l₁.flatMap (frame ∘ enc)).length = (l₂.flatMap (frame ∘ enc)).length
  rw [List.length_flatMap, List.length_flatMap]
  exact (h.map _).sum_eq

private theorem length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (p : α → Bool)
    (l : List α) : (encList enc (l.filter p)).length ≤ (encList enc l).length :=
  length_encList_sublist enc List.filter_sublist

private theorem length_encBlossom_rotateLeft (B : Blossom) (j : ℕ) :
    (encBlossom
      { B with
        cycle := rotateLeft B.cycle j
        cycleEdges := rotateLeft B.cycleEdges j }).length = (encBlossom B).length := by
  have hp1 : (rotateLeft B.cycle j).Perm B.cycle := by
    simp_rw [rotateLeft_eq]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hp2 : (rotateLeft B.cycleEdges j).Perm B.cycleEdges := by
    simp_rw [rotateLeft_eq]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  simp only [encBlossom_apply, encBlossomFields, length_encPair,
    length_encList_perm encNat hp1, length_encList_perm (encPair encNat encNat) hp2]

private theorem optionElimWith {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : α → Option β} {fallback : α → γ} {body : α × β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime body (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (value a).elim (fallback a) fun b => body (a, b))
      encA encC :=
  optionElimWithInput hvalue hfallback hbody

private theorem optionMapWith {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : α → Option β} {f : α × β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hf : ComputableInPolyTime f (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (value a).map fun b => f (a, b)) encA (encOption encC) :=
  optionMapWithInput hvalue hf

private theorem computableInPolyTime_listHead? {α : Type} [Inhabited α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.head? (α := α)) (encList enc) (encOption enc) := by
  have h : ComputableInPolyTime
      (fun l : List α => if l.isEmpty then (none : Option α) else some (l.headD default))
      (encList enc) (encOption enc) :=
    ite' (listIsEmpty' enc) (const none) ((optionSome enc).comp (headD default))
  exact h.of_enc_eq fun l => congrArg (encOption enc) (by cases l <;> rfl)

private theorem computableInPolyTime_optionBind {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {opt : α → Option β} {f : α × β → Option γ}
    (hopt : ComputableInPolyTime opt encA (encOption encB))
    (hf : ComputableInPolyTime f (encPair encA encB) (encOption encC)) :
    ComputableInPolyTime (fun a => (opt a).bind fun b => f (a, b)) encA (encOption encC) := by
  have h := optionElimWith hopt (const none) hf
  exact h.of_enc_eq fun a => congrArg (encOption encC) (by cases opt a <;> rfl)

private theorem computableInPolyTime_optionIsNone {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {opt : α → Option β}
    (hopt : ComputableInPolyTime opt encA (encOption encB)) :
    ComputableInPolyTime (fun a => (opt a).isNone) encA encBool := by
  have h := bool_not.comp (optionIsSome hopt)
  exact h.of_enc_eq fun a => congrArg encBool (by
    simp only [Function.comp_apply]; cases opt a <;> rfl)

private theorem computableInPolyTime_binary_le {α : Type} {encA : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encA encNat)
    (hg : ComputableInPolyTime g encA encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encA encBool := by
  have h := bool_not.comp (binary_lt' hg hf)
  exact h.of_enc_eq fun x => congrArg encBool (by
    simp only [Function.comp_apply]
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, show g x < f x by omega])

private theorem computableInPolyTime_intBin_min :
    ComputableInPolyTime (fun p : ℤ × ℤ => min p.1 p.2)
      (encPair encIntBin encIntBin) encIntBin := by
  have h := ite' (intBin_le' (fst encIntBin encIntBin) (snd encIntBin encIntBin))
    (fst encIntBin encIntBin) (snd encIntBin encIntBin)
  exact h.of_enc_eq fun p => congrArg encIntBin (by
    by_cases hle : p.1 ≤ p.2
    · simp only [hle, decide_true, ↓reduceIte, min_eq_left]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte,
        min_eq_right (le_of_not_ge hle)])

private theorem computableInPolyTime_intBin_max :
    ComputableInPolyTime (fun p : ℤ × ℤ => max p.1 p.2)
      (encPair encIntBin encIntBin) encIntBin := by
  have h := ite' (intBin_le' (fst encIntBin encIntBin) (snd encIntBin encIntBin))
    (snd encIntBin encIntBin) (fst encIntBin encIntBin)
  exact h.of_enc_eq fun p => congrArg encIntBin (by
    by_cases hle : p.1 ≤ p.2
    · simp only [hle, decide_true, ↓reduceIte, max_eq_right]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, max_eq_left (le_of_not_ge hle)])

private theorem computableInPolyTime_range_bin {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn encNatList := by
  have h := (map unary_to_binary).comp (range.comp hn)
  exact h.of_enc_eq fun x => congrArg encNatList (by simp)

private theorem computableInPolyTime_listMinInt :
    ComputableInPolyTime (fun p : List ℤ × ℤ => listMinInt p.1 p.2)
      (encPair encIntList encIntBin) encIntBin := by
  have hfold : ComputableInPolyTime (fun p : ℤ × List ℤ => p.2.foldl min p.1)
      (encPair encIntBin encIntList) encIntBin := by
    refine (foldl_spec (encIn := encPair encIntBin encIntList) (encA := encIntBin)
      (encB := encIntBin) (encL := encIntList)
      (snd encIntBin encIntList) (fst encIntBin encIntList) computableInPolyTime_intBin_min
      (fun p _ acc => acc = p.1 ∨ acc ∈ p.2)
      (fun _ => Or.inl rfl)
      (fun p _ acc v hpref hinv => by
        by_cases hle : acc ≤ v
        · rw [min_eq_left hle]; exact hinv
        · rw [min_eq_right (le_of_not_ge hle)]; exact Or.inr (hpref.subset (by simp)))
      (size := fun p => (encPair encIntBin encIntList p).length)
      PolyBounded.self
      (fun p _ acc _ hinv => by
        rw [length_encPair]
        rcases hinv with rfl | hmem
        · omega
        · have hle := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encIntList)
            p.2 acc hmem
          omega)).1
  have h := ite' ((listIsEmpty' encIntBin).comp (fst encIntList encIntBin))
    (snd encIntList encIntBin)
    (hfold.comp (((headD (0 : ℤ)).comp (fst encIntList encIntBin)).prod
      ((listTail encIntBin).comp (fst encIntList encIntBin))))
  exact h.of_enc_eq fun ⟨l, d⟩ => congrArg encIntBin (by cases l <;> rfl)

private theorem computableInPolyTime_foldlMaxZero :
    ComputableInPolyTime (fun W : List ℤ => W.foldl max 0) encIntList encIntBin := by
  refine (foldl_spec (encIn := encIntList) (encA := encIntBin) (encB := encIntBin)
    (encL := encIntList) id' (const (0 : ℤ)) computableInPolyTime_intBin_max
    (fun W _ acc => acc = 0 ∨ acc ∈ W)
    (fun _ => Or.inl rfl)
    (fun W _ acc v hpref hinv => by
      by_cases hle : acc ≤ v
      · rw [max_eq_right hle]; exact Or.inr (hpref.subset (by simp))
      · rw [max_eq_left (le_of_not_ge hle)]; exact hinv)
    (size := fun W => (encIntList W).length + 2)
    (PolyBounded.self.add (.const 2))
    (fun W _ acc _ hinv => by
      rcases hinv with rfl | hmem
      · simp
      · have hle := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encIntList)
          W acc hmem
        omega)).1

/-! ### Basic lookup, slack, and forest primitives -/

private theorem computableInPolyTime_canonEdge :
    ComputableInPolyTime (fun p : ℕ × ℕ => canonEdge p.1 p.2)
      (encPair encNat encNat) encNatPair := by
  simp_rw [canonEdge_eq]
  exact ite_decide (computableInPolyTime_binary_le (fst encNat encNat) (snd encNat encNat))
    id' ((snd encNat encNat).prod (fst encNat encNat))

private theorem computableInPolyTime_swapPair :
    ComputableInPolyTime swapPair encNatPair encNatPair :=
  (snd encNat encNat).prod (fst encNat encNat)

private theorem computableInPolyTime_div2Nonneg :
    ComputableInPolyTime div2Nonneg encIntBin encIntBin :=
  intBin_natCast.comp (binary_shiftRight' intBin_toNat (const 1))

private theorem computableInPolyTime_wGet :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => wGet p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encIntList) encNatPair) encIntBin := by
  simp_rw [wGet_eq]
  set encA := encPair encUnary encIntList
  have hN := unary_to_binary.comp ((fst encUnary encIntList).comp (fst encA encNatPair))
  have hW := (snd encUnary encIntList).comp (fst encA encNatPair)
  have hu := (fst encNat encNat).comp (snd encA encNatPair)
  have hv := (snd encNat encNat).comp (snd encA encNatPair)
  exact listGetD_binary (0 : ℤ) hW (binary_add' (binary_mul.comp (hu.prod hN)) hv)

/-- Evaluating `matchingTotalWeight N W M` lies in polynomial time. -/
theorem computableInPolyTime_matchingTotalWeight :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × List (ℕ × ℕ) =>
        matchingTotalWeight p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntList) encNatPairList) encIntBin := by
  simp_rw [matchingTotalWeight_eq]
  exact intBin_sum.comp
    (mapWith computableInPolyTime_wGet
      (fst (encPair encUnary encIntList) encNatPairList)
      (snd (encPair encUnary encIntList) encNatPairList))

private theorem computableInPolyTime_blossomDualSum :
    ComputableInPolyTime (fun p : List Blossom × (ℕ × ℕ) => blossomDualSum p.1 p.2.1 p.2.2)
      (encPair encBlossomList encNatPair) encIntBin := by
  set encIn := encPair encBlossomList encNatPair
  have hm := encBlossom_members_polyTime (snd encIn encBlossom)
  have hp2 := (snd encBlossomList encNatPair).comp (fst encIn encBlossom)
  have hfilt := filterWith
    (bool_and' (decide_mem hm ((fst encNat encNat).comp hp2))
      (decide_mem hm ((snd encNat encNat).comp hp2)))
    id' (fst encBlossomList encNatPair)
  exact (intBin_sum.comp ((map (encBlossom_z_polyTime id')).comp hfilt)).of_enc_eq fun p =>
    congrArg encIntBin rfl

private theorem computableInPolyTime_slack :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × EdmondsState) × (ℕ × ℕ) => slack p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encIntList) encEdmondsState) encNatPair) encIntBin := by
  simp_rw [slack_eq]
  set encNW := encPair encUnary encIntList
  set encA := encPair encNW encEdmondsState
  have hst := (snd encNW encEdmondsState).comp (fst encA encNatPair)
  have hy := encEdmondsState_y_polyTime hst
  have hB := encEdmondsState_blossoms_polyTime hst
  have huv := snd encA encNatPair
  have hu := (fst encNat encNat).comp huv
  have hv := (snd encNat encNat).comp huv
  have hbd := computableInPolyTime_blossomDualSum.comp (hB.prod huv)
  have hw := computableInPolyTime_wGet.comp
    (((fst encNW encEdmondsState).comp (fst encA encNatPair)).prod huv)
  exact intBin_sub' (intBin_add' (intBin_add' (listGetD_binary (0 : ℤ) hy hu)
    (listGetD_binary (0 : ℤ) hy hv)) hbd) hw

private theorem computableInPolyTime_surfaceBlossom? :
    ComputableInPolyTime (fun p : List Blossom × ℕ => surfaceBlossom? p.1 p.2)
      (encPair encBlossomList encNat) (encOption encBlossom) := by
  set encIn := encPair encBlossomList encNat
  have h := findWith
    (decide_mem (encBlossom_members_polyTime (snd encIn encBlossom))
      ((snd encBlossomList encNat).comp (fst encIn encBlossom)))
    id' (listReverseWithInput (fst encBlossomList encNat))
  exact h.of_enc_eq fun p => congrArg (encOption encBlossom) rfl

private theorem computableInPolyTime_surface :
    ComputableInPolyTime (fun p : List Blossom × ℕ => surface p.1 p.2)
      (encPair encBlossomList encNat) encNat := by
  simp_rw [surface_eq]
  exact optionElimWith computableInPolyTime_surfaceBlossom? (snd encBlossomList encNat)
    (encBlossom_bid_polyTime (snd (encPair encBlossomList encNat) encBlossom))

private theorem computableInPolyTime_membersOf :
    ComputableInPolyTime (fun p : (ℕ × List Blossom) × ℕ => membersOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBlossomList) encNat) encNatList := by
  set encA := encPair encUnary encBlossomList
  set encIn := encPair encA encNat
  have hN := unary_to_binary.comp ((fst encUnary encBlossomList).comp (fst encA encNat))
  have hB := (snd encUnary encBlossomList).comp (fst encA encNat)
  have hpid := snd encA encNat
  have hfind := findWith
    (beq (encBlossom_bid_polyTime (snd encIn encBlossom)) (hpid.comp (fst encIn encBlossom)))
    id' hB
  have h := ite_decide (binary_lt' hpid hN) (cons' hpid (const []))
    (optionElimWith hfind (const []) (encBlossom_members_polyTime (snd encIn encBlossom)))
  exact h.of_enc_eq fun p => congrArg encNatList rfl

private theorem computableInPolyTime_treeNode? :
    ComputableInPolyTime (fun p : List TreeNode × ℕ => treeNode? p.1 p.2)
      (encPair encTreeNodeList encNat) (encOption encTreeNode) := by
  set encIn := encPair encTreeNodeList encNat
  have h := findWith
    (beq (encTreeNode_pid_polyTime (snd encIn encTreeNode))
      ((snd encTreeNodeList encNat).comp (fst encIn encTreeNode)))
    id' (fst encTreeNodeList encNat)
  exact h.of_enc_eq fun p => congrArg (encOption encTreeNode) rfl

private theorem computableInPolyTime_isEven :
    ComputableInPolyTime (fun p : List TreeNode × ℕ => isEven p.1 p.2)
      (encPair encTreeNodeList encNat) encBool := by
  simp_rw [isEven_eq]
  exact optionElimWith computableInPolyTime_treeNode? (const false)
    (bool_not.comp (encTreeNode_isOdd_polyTime (snd (encPair encTreeNodeList encNat) encTreeNode)))

private theorem computableInPolyTime_isOdd :
    ComputableInPolyTime (fun p : List TreeNode × ℕ => isOdd p.1 p.2)
      (encPair encTreeNodeList encNat) encBool := by
  simp_rw [isOdd_eq]
  exact optionElimWith computableInPolyTime_treeNode? (const false)
    (encTreeNode_isOdd_polyTime (snd (encPair encTreeNodeList encNat) encTreeNode))

private theorem computableInPolyTime_isUnlabeled :
    ComputableInPolyTime (fun p : List TreeNode × ℕ => isUnlabeled p.1 p.2)
      (encPair encTreeNodeList encNat) encBool := by
  simp_rw [isUnlabeled_eq]
  exact bool_not.comp (optionIsSome computableInPolyTime_treeNode?)

private theorem computableInPolyTime_surfaceMate? :
    ComputableInPolyTime (fun p : (List Blossom × List (ℕ × ℕ)) × ℕ => surfaceMate? p.1.1 p.1.2 p.2)
      (encPair (encPair encBlossomList encNatPairList) encNat)
      (encOption (encPair encNat encNatPair)) := by
  set encBM := encPair encBlossomList encNatPairList
  set encIn := encPair encBM encNat
  have hB := (fst encBlossomList encNatPairList).comp (fst encBM encNat)
  have hM := (snd encBlossomList encNatPairList).comp (fst encBM encNat)
  have hp := snd encBM encNat
  have hBq := hB.comp (fst encIn encNatPair)
  have he := snd encIn encNatPair
  have he1 := (fst encNat encNat).comp he
  have he2 := (snd encNat encNat).comp he
  have hs1 := computableInPolyTime_surface.comp (hBq.prod he1)
  have hs2 := computableInPolyTime_surface.comp (hBq.prod he2)
  have hpq := hp.comp (fst encIn encNatPair)
  have hfind := findWith
    (bool_or' (bool_and' (beq hs1 hpq) (bne hs2 hpq)) (bool_and' (beq hs2 hpq) (bne hs1 hpq)))
    id' hM
  have h := optionMapWith hfind
    (ite' (beq hs1 hpq) (hs2.prod (he1.prod he2)) (hs1.prod (he2.prod he1)))
  exact h.of_enc_eq fun p => congrArg (encOption (encPair encNat encNatPair)) rfl

private theorem computableInPolyTime_surfaceIds :
    ComputableInPolyTime (fun p : ℕ × List Blossom => surfaceIds p.1 p.2)
      (encPair encUnary encBlossomList) encNatList := by
  simp_rw [surfaceIds_eq]
  have hlist : ComputableInPolyTime (fun p : ℕ × List Blossom =>
        (List.range p.1).map (surface p.2))
      (encPair encUnary encBlossomList) encNatList :=
    mapWith computableInPolyTime_surface (snd encUnary encBlossomList)
      (computableInPolyTime_range_bin (fst encUnary encBlossomList))
  have hstep : ComputableInPolyTime
      (fun q : List ℕ × ℕ => if decide (q.2 ∈ q.1) then q.1 else q.1 ++ [q.2])
      (encPair encNatList encNat) encNatList :=
    ite' (decide_mem (fst encNatList encNat) (snd encNatList encNat))
      (fst encNatList encNat) (snoc encNat)
  refine (foldl_spec (encIn := encPair encUnary encBlossomList) (encA := encNat)
    (encB := encNatList) (encL := encNatList)
    hlist (const []) hstep
    (fun p consumed acc =>
      acc.length ≤ consumed.length ∧
      ∀ x ∈ acc, x ∈ (List.range p.1).map (surface p.2))
    (fun _ => ⟨le_rfl, fun _ h => by cases h⟩)
    (fun p _ acc v hpref ⟨hlen, hsub⟩ => by
      split_ifs
      · exact ⟨by simp; omega, hsub⟩
      · refine ⟨by simp; omega, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with ha | hv
        · exact hsub x ha
        · rw [List.mem_singleton.mp hv]; exact hpref.subset (by simp))
    (size := fun p =>
      let L := (encNatList ((List.range p.1).map (surface p.2))).length
      L * (2 * L + 1))
    (hlist.polyBounded_length.mul ((PolyBounded.const 2 |>.mul hlist.polyBounded_length).add
      (.const 1)))
    (fun p _ acc hpref ⟨hlen, hsub⟩ => by
      set L := (encNatList ((List.range p.1).map (surface p.2))).length
      have h1 := length_encList_le encNat acc (b := L) fun x hx =>
        SizedListEncoding.length_elem_le (encA := encNat) (encL := encNatList) _ x (hsub x hx)
      have h2 : acc.length ≤ L := hlen.trans (hpref.length_le.trans
        (SizedListEncoding.length_le (encA := encNat) (encL := encNatList) _))
      exact h1.trans (Nat.mul_le_mul_right _ h2))).1

private theorem computableInPolyTime_initTree :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List Blossom => initTree p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNatPairList) encBlossomList) encTreeNodeList := by
  set encNM := encPair encUnary encNatPairList
  set encIn := encPair encNM encBlossomList
  have hN := (fst encUnary encNatPairList).comp (fst encNM encBlossomList)
  have hM := (snd encUnary encNatPairList).comp (fst encNM encBlossomList)
  have hB := snd encNM encBlossomList
  have hids := computableInPolyTime_surfaceIds.comp (hN.prod hB)
  have hfilt := filterWith
    (bool_not.comp (optionIsSome (computableInPolyTime_surfaceMate?.comp
      (((hB.comp (fst encIn encNat)).prod (hM.comp (fst encIn encNat))).prod (snd encIn encNat)))))
    id' hids
  have hmk : ComputableInPolyTime
      (fun p : ℕ => (⟨p, false, none, (0, 0), p⟩ : TreeNode)) encNat encTreeNode :=
    encTreeNode_mk_polyTime id' (const false) (const none) (const (0, 0)) id'
  exact ((map hmk).comp hfilt).of_enc_eq fun p =>
    congrArg encTreeNodeList rfl

private theorem computableInPolyTime_pathStep :
    ComputableInPolyTime (fun p : List TreeNode × List ℕ => pathStep p.1 p.2)
      (encPair encTreeNodeList encNatList) encNatList := by
  set encIn := encPair encTreeNodeList encNatList
  set encQ := encPair encIn encNat
  have htree := (fst encTreeNodeList encNatList).comp (fst encIn encNat)
  have hacc := (snd encTreeNodeList encNatList).comp (fst encIn encNat)
  have hcur := snd encIn encNat
  have hbind := computableInPolyTime_optionBind
    (computableInPolyTime_treeNode?.comp (htree.prod hcur))
    (encTreeNode_parent_polyTime (snd encQ encTreeNode))
  have h := optionElimWith
    ((computableInPolyTime_listHead? encNat).comp (snd encTreeNodeList encNatList))
    (const [])
    (optionElimWith hbind hacc (cons' (snd encQ encNat) (hacc.comp (fst encQ encNat))))
  exact h.of_enc_eq fun ⟨tree, acc⟩ => congrArg encNatList (by
    simp_rw [pathStep_eq]; simp only [Function.comp_apply]
    cases h1 : acc.head? with
    | none => rfl
    | some cur =>
      simp only [Option.elim_some]
      cases (treeNode? tree cur).bind TreeNode.parent <;> rfl)

private theorem computableInPolyTime_pathFromRoot :
    ComputableInPolyTime (fun p : (ℕ × List TreeNode) × ℕ => pathFromRoot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encTreeNodeList) encNat) encNatList := by
  simp_rw [pathFromRoot_eq]
  set encNT := encPair encUnary encTreeNodeList
  refine iterateWith_of_bounded_growth
    (par := fun p : (ℕ × List TreeNode) × ℕ => p.1.2)
    (count := fun p => p.1.1)
    (init := fun p => [p.2])
    (step := pathStep)
    ((snd encUnary encTreeNodeList).comp (fst encNT encNat))
    ((fst encUnary encTreeNodeList).comp (fst encNT encNat))
    (cons' (snd encNT encNat) (const []))
    computableInPolyTime_pathStep
    (growth := fun p => 2 * (encTreeNodeList p.1.2).length + 1)
    (((PolyBounded.const 2).mul
      ((snd encUnary encTreeNodeList).comp (fst encNT encNat)).polyBounded_length).add
      (.const 1)) ?_
  intro p acc
  simp_rw [pathStep_eq]
  cases hhead : acc.head? with
  | none =>
    change (([] : List ℕ).flatMap (frame ∘ encNat)).length ≤ _
    simp
  | some cur =>
    dsimp only
    cases htn : treeNode? p.1.2 cur with
    | none => simp only [Option.bind_none]; omega
    | some tn =>
      cases hpar : tn.parent with
      | none => simp only [Option.bind_some, hpar]; omega
      | some par =>
        simp only [Option.bind_some, hpar]
        rw [length_encList_cons]
        have htn_mem : tn ∈ p.1.2 := List.mem_of_find?_eq_some htn
        have hpar_le : (encNat par).length ≤ (encTreeNode tn).length := by
          have h1 := encTreeNode_parent_length_le tn
          rw [hpar, encOption_some, List.length_cons] at h1
          omega
        have htn_le : (encTreeNode tn).length ≤ (encTreeNodeList p.1.2).length :=
          SizedListEncoding.length_elem_le (encA := encTreeNode) (encL := encTreeNodeList)
            p.1.2 tn htn_mem
        rw [encNatList_eq, encTreeNodeList_eq] at *
        omega

private theorem computableInPolyTime_commonPrefixLen :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => commonPrefixLen p.1 p.2)
      (encPair encNatList encNatList) encUnary := by
  set encIn := encPair encNatList encNatList
  set encQ := encPair encIn encUnary
  have hr1 := range.comp ((length_list encNat).comp (fst encNatList encNatList))
  have hlt := unary_lt' (snd encIn encUnary)
    ((length_list encNat).comp ((snd encNatList encNatList).comp (fst encIn encUnary)))
  have hr2 := range.comp (unary_succ.comp (snd encIn encUnary))
  have hp := (fst encIn encUnary).comp (fst encQ encUnary)
  have hj := snd encQ encUnary
  have hall := allWith
    (beq (listGetDWithInput ((fst encNatList encNatList).comp hp) hj 0)
      (listGetDWithInput ((snd encNatList encNatList).comp hp) hj 0))
    id' hr2
  have h := (length_list encUnary).comp (filterWith (bool_and' hlt hall) id' hr1)
  exact h.of_enc_eq fun p => congrArg encUnary rfl

private theorem computableInPolyTime_rotateLeft {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × ℕ => rotateLeft p.1 p.2)
      (encPair (encList enc) encUnary) (encList enc) := by
  simp_rw [rotateLeft_eq]
  exact listAppend'
    (listDropWithInput (fst (encList enc) encUnary) (snd (encList enc) encUnary))
    (listTakeWithInput (fst (encList enc) encUnary) (snd (encList enc) encUnary))

/-! ### Atomic primal-dual steps: expand, grow, shrink, augment, dual -/

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_expandStep :
    ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × (Blossom × TreeNode) => expandStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encEdmondsState) (encPair encBlossom encTreeNode))
      encEdmondsState := by
  set encNS := encPair encUnary encEdmondsState
  set encBT := encPair encBlossom encTreeNode
  set encIn := encPair encNS encBT
  have hN := (fst encUnary encEdmondsState).comp (fst encNS encBT)
  have hst := (snd encUnary encEdmondsState).comp (fst encNS encBT)
  have hB := (fst encBlossom encTreeNode).comp (snd encNS encBT)
  have htnB := (snd encBlossom encTreeNode).comp (snd encNS encBT)
  have hBcyc := encBlossom_cycle_polyTime hB
  have hrL := range.comp ((length_list encNat).comp hBcyc)
  have hc_j := listGetDWithInput (hBcyc.comp (fst encIn encUnary)) (snd encIn encUnary) 0
  have hmems_j := computableInPolyTime_membersOf.comp
    (((hN.comp (fst encIn encUnary)).prod
      (encEdmondsState_blossoms_polyTime (hst.comp (fst encIn encUnary)))).prod hc_j)
  have hvIn_j := (fst encNat encNat).comp
    (encTreeNode_parentEdge_polyTime (htnB.comp (fst encIn encUnary)))
  have hj := optionGetDWithInput (findWith (decide_mem hmems_j hvIn_j) id' hrL) (const 0)
  set encJ := encPair encIn encUnary
  have hp := fst encIn encUnary
  have hqj := snd encIn encUnary
  have hstq := hst.comp hp
  have hBq := hB.comp hp
  have htnBq := htnB.comp hp
  have hcycq := encBlossom_cycle_polyTime hBq
  have hceq := encBlossom_cycleEdges_polyTime hBq
  have hbidq := encBlossom_bid_polyTime hBq
  have hLq := (length_list encNat).comp hcycq
  have hentry := encTreeNode_mk_polyTime (listGetDWithInput hcycq hqj 0) (const true)
    (encTreeNode_parent_polyTime htnBq) (encTreeNode_parentEdge_polyTime htnBq)
    (encTreeNode_root_polyTime htnBq)
  have ht := snd encJ encUnary
  have h2t := unary_mul' (const 2) ht
  have h2t1 := unary_add' h2t (const 1)
  have h2t2 := unary_add' h2t (const 2)
  have hcyc' := hcycq.comp (fst encJ encUnary)
  have hce' := hceq.comp (fst encJ encUnary)
  have hrt' := (encTreeNode_root_polyTime htnBq).comp (fst encJ encUnary)
  have hcE1 := listGetDWithInput hcyc' h2t1 0
  have heven := flatMapWith
    (cons' (encTreeNode_mk_polyTime hcE1 (const false)
        ((optionSome encNat).comp (listGetDWithInput hcyc' h2t2 0))
        (listGetDWithInput hce' h2t1 (0, 0)) hrt')
      (cons' (encTreeNode_mk_polyTime (listGetDWithInput hcyc' h2t 0) (const true)
        ((optionSome encNat).comp hcE1) (listGetDWithInput hce' h2t (0, 0)) hrt') (const [])))
    id' (range.comp (unary_div' hqj (const 2)))
  have hidx := unary_add' (hqj.comp (fst encJ encUnary)) h2t
  have hidx1 := unary_add' hidx (const 1)
  have hidx2 := unary_mod' (unary_add' hidx (const 2)) (hLq.comp (fst encJ encUnary))
  have hcE2 := listGetDWithInput hcyc' hidx1 0
  have hodd := flatMapWith
    (cons' (encTreeNode_mk_polyTime hcE2 (const false)
        ((optionSome encNat).comp (listGetDWithInput hcyc' hidx 0))
        (computableInPolyTime_swapPair.comp (listGetDWithInput hce' hidx (0, 0))) hrt')
      (cons' (encTreeNode_mk_polyTime (listGetDWithInput hcyc' hidx2 0) (const true)
        ((optionSome encNat).comp hcE2)
        (computableInPolyTime_swapPair.comp (listGetDWithInput hce' hidx1 (0, 0))) hrt')
        (const [])))
    id' (range.comp (unary_sub' (unary_div' hLq (const 2)) (unary_div' hqj (const 2))))
  have hchain := ite' (unary_beq (unary_mod' hqj (const 2)) (const 0)) heven hodd
  have hnewB := filterWith
    (bne (encBlossom_bid_polyTime (snd encJ encBlossom)) (hbidq.comp (fst encJ encBlossom)))
    id' (encEdmondsState_blossoms_polyTime hstq)
  have htf := filterWith
    (bne (encTreeNode_pid_polyTime (snd encJ encTreeNode)) (hbidq.comp (fst encJ encTreeNode)))
    id' (encEdmondsState_tree_polyTime hstq)
  have htn := snd encJ encTreeNode
  have hc0 := (listGetDWithInput hcycq (const 0) 0).comp (fst encJ encTreeNode)
  have hbaseTree := mapWith
    (ite' (beq (encTreeNode_parent_polyTime htn)
        ((optionSome encNat).comp (hbidq.comp (fst encJ encTreeNode))))
      (encTreeNode_mk_polyTime (encTreeNode_pid_polyTime htn) (encTreeNode_isOdd_polyTime htn)
        ((optionSome encNat).comp hc0) (encTreeNode_parentEdge_polyTime htn)
        (encTreeNode_root_polyTime htn))
      htn)
    id' htf
  have haux := encEdmondsState_mk_polyTime (encEdmondsState_matching_polyTime hstq)
    (encEdmondsState_y_polyTime hstq) hnewB (listAppend' hbaseTree (cons' hentry hchain))
    (encEdmondsState_nextBid_polyTime hstq)
  exact (haux.comp (id'.prod hj)).of_enc_eq fun p => congrArg encEdmondsState rfl

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_growStep :
    ComputableInPolyTime
      (fun p : EdmondsState × ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × (ℕ × ℕ) × ℕ)) =>
        growStep p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2.1.1 p.2.2.2.2.1.2
          p.2.2.2.2.2)
      (encPair encEdmondsState
        (encPair encNatPair (encPair encNatPair (encPair encNat (encPair encNatPair encNat)))))
      encEdmondsState := by
  simp_rw [growStep_eq]
  set encT4 := encPair encNatPair encNat
  set encT3 := encPair encNat encT4
  set encT2 := encPair encNatPair encT3
  set encArgs := encPair encNatPair encT2
  have hst := fst encEdmondsState encArgs
  have hargs := snd encEdmondsState encArgs
  have huv := (fst encNatPair encT2).comp hargs
  have ht2 := (snd encNatPair encT2).comp hargs
  have hpq := (fst encNatPair encT3).comp ht2
  have ht3 := (snd encNatPair encT3).comp ht2
  have ht4 := (snd encNat encT4).comp ht3
  have hab := (fst encNatPair encNat).comp ht4
  have hn1 := encTreeNode_mk_polyTime ((snd encNat encNat).comp hpq) (const true)
    ((optionSome encNat).comp ((fst encNat encNat).comp hpq))
    (((snd encNat encNat).comp huv).prod ((fst encNat encNat).comp huv))
    ((snd encNatPair encNat).comp ht4)
  have hn2 := encTreeNode_mk_polyTime ((fst encNat encT4).comp ht3) (const false)
    ((optionSome encNat).comp ((snd encNat encNat).comp hpq))
    (((snd encNat encNat).comp hab).prod ((fst encNat encNat).comp hab))
    ((snd encNatPair encNat).comp ht4)
  exact encEdmondsState_mk_polyTime (encEdmondsState_matching_polyTime hst)
    (encEdmondsState_y_polyTime hst) (encEdmondsState_blossoms_polyTime hst)
    (listAppend' (encEdmondsState_tree_polyTime hst) (cons' hn1 (cons' hn2 (const []))))
    (encEdmondsState_nextBid_polyTime hst)

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_shrinkStep :
    ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        shrinkStep p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encEdmondsState) (encPair encNatPair encNatPair))
      encEdmondsState := by
  set encNS := encPair encUnary encEdmondsState
  set encPP := encPair encNatPair encNatPair
  set encIn := encPair encNS encPP
  have hN := (fst encUnary encEdmondsState).comp (fst encNS encPP)
  have hst := (snd encUnary encEdmondsState).comp (fst encNS encPP)
  have htree := encEdmondsState_tree_polyTime hst
  have hblos := encEdmondsState_blossoms_polyTime hst
  have huv := (fst encNatPair encNatPair).comp (snd encNS encPP)
  have hp := (fst encNat encNat).comp ((snd encNatPair encNatPair).comp (snd encNS encPP))
  have hq := (snd encNat encNat).comp ((snd encNatPair encNatPair).comp (snd encNS encPP))
  have hpathP := computableInPolyTime_pathFromRoot.comp ((hN.prod htree).prod hp)
  have hpathQ := computableInPolyTime_pathFromRoot.comp ((hN.prod htree).prod hq)
  have hcp1 := unary_sub' (computableInPolyTime_commonPrefixLen.comp (hpathP.prod hpathQ)) (const 1)
  have harmP := listDropWithInput hpathP hcp1
  have harmQ := listDropWithInput hpathQ hcp1
  have hlca := listHeadDWithInput harmP hp
  have hrevQ := listReverseWithInput (listDropWithInput harmQ (const 1))
  have hcyc := listAppend' harmP hrevQ
  have hpe_n := optionElimWith
    (computableInPolyTime_treeNode?.comp ((htree.comp (fst encIn encNat)).prod (snd encIn encNat)))
    (const (0, 0)) (encTreeNode_parentEdge_polyTime (snd (encPair encIn encNat) encTreeNode))
  have hedgesP := mapWith (computableInPolyTime_swapPair.comp hpe_n) id'
    (listDropWithInput harmP (const 1))
  have hedgesQ := mapWith hpe_n id' hrevQ
  have hcycEdges := listAppend' (listAppend' hedgesP (cons' huv (const []))) hedgesQ
  have hmems := flatMapWith computableInPolyTime_membersOf (hN.prod hblos) hcyc
  have hnewBid := encEdmondsState_nextBid_polyTime hst
  have hnewB := encBlossom_mk_polyTime hnewBid hmems hcyc hcycEdges (const (0 : ℤ))
  have htnLca_def := encTreeNode_mk_polyTime hlca (const false) (const none) (const (0, 0)) hlca
  have htnLca := optionGetDWithInput (computableInPolyTime_treeNode?.comp (htree.prod hlca))
    htnLca_def
  set encAux := encPair encNatList (encPair encNat (encPair encTreeNode encBlossom))
  set encQ := encPair encIn encAux
  have hpq := fst encIn encAux
  have haux := snd encIn encAux
  have hcycq := (fst encNatList (encPair encNat (encPair encTreeNode encBlossom))).comp haux
  have hrest1 := (snd encNatList (encPair encNat (encPair encTreeNode encBlossom))).comp haux
  have hlcaq := (fst encNat (encPair encTreeNode encBlossom)).comp hrest1
  have hrest2 := (snd encNat (encPair encTreeNode encBlossom)).comp hrest1
  have htnLcaq := (fst encTreeNode encBlossom).comp hrest2
  have hnewBq := (snd encTreeNode encBlossom).comp hrest2
  have hstq := hst.comp hpq
  have hnbq := encEdmondsState_nextBid_polyTime hstq
  have hisNone := computableInPolyTime_optionIsNone (encTreeNode_parent_polyTime htnLcaq)
  have hnewLca := encTreeNode_mk_polyTime hnbq (const false)
    (encTreeNode_parent_polyTime htnLcaq) (encTreeNode_parentEdge_polyTime htnLcaq)
    (ite' hisNone hnbq (encTreeNode_root_polyTime htnLcaq))
  have htf := filterWith
    (bool_not.comp (decide_mem (hcycq.comp (fst encQ encTreeNode))
      (encTreeNode_pid_polyTime (snd encQ encTreeNode))))
    id' (encEdmondsState_tree_polyTime hstq)
  set encQT := encPair encQ encTreeNode
  have htn := snd encQ encTreeNode
  have hq' := fst encQ encTreeNode
  have hpar' := optionElimWith (encTreeNode_parent_polyTime htn) (const none)
    (ite' (decide_mem ((hcycq.comp hq').comp (fst encQT encNat)) (snd encQT encNat))
      ((optionSome encNat).comp ((hnbq.comp hq').comp (fst encQT encNat)))
      ((optionSome encNat).comp (snd encQT encNat)))
  have hroot' := ite'
    (bool_and' (beq (encTreeNode_root_polyTime htn) (hlcaq.comp hq')) (hisNone.comp hq'))
    (hnbq.comp hq') (encTreeNode_root_polyTime htn)
  have hkept := mapWith
    (encTreeNode_mk_polyTime (encTreeNode_pid_polyTime htn) (encTreeNode_isOdd_polyTime htn)
      hpar' (encTreeNode_parentEdge_polyTime htn) hroot')
    id' htf
  have hbuild := encEdmondsState_mk_polyTime (encEdmondsState_matching_polyTime hstq)
    (encEdmondsState_y_polyTime hstq)
    ((snoc encBlossom).comp ((encEdmondsState_blossoms_polyTime hstq).prod hnewBq))
    ((snoc encTreeNode).comp (hkept.prod hnewLca))
    (binary_add' hnbq (const 1))
  exact (hbuild.comp (id'.prod (hcyc.prod (hlca.prod (htnLca.prod hnewB))))).of_enc_eq fun p =>
    congrArg encEdmondsState (by
      simp_rw [shrinkStep_eq]
      simp only [Function.comp_apply]
      have hgd : ∀ (l : List ℕ) (d : ℕ), l.getD 0 d = l.headD d := fun l d => by cases l <;> rfl
      simp only [hgd]
      refine congrArg (fun t =>
        ({ matching := _, y := _, blossoms := _, tree := t, nextBid := _ } : EdmondsState)) ?_
      refine congrArg (fun l => l ++ _) ?_
      apply List.map_congr_left
      intro tn _
      refine congrArg (fun par =>
        ({ pid := _, isOdd := _, parent := par, parentEdge := _, root := _ } : TreeNode)) ?_
      cases tn.parent <;> rfl)

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_armAugmentData :
    ComputableInPolyTime
      (fun p : (List TreeNode × List ℕ) × ℕ => armAugmentData p.1.1 p.1.2 p.2)
      (encPair (encPair encTreeNodeList encNatList) encNat)
      (encPair encNatPairList (encPair encNatPairList encNatPairList)) := by
  set encTP := encPair encTreeNodeList encNatList
  set encIn := encPair encTP encNat
  set encQ := encPair encIn encUnary
  have htree := (fst encTreeNodeList encNatList).comp (fst encTP encNat)
  have hpath := (snd encTreeNodeList encNatList).comp (fst encTP encNat)
  have hendV := snd encTP encNat
  have ha := unary_div' ((length_list encNat).comp hpath) (const 2)
  have hra := range.comp ha
  have ht := snd encIn encUnary
  have h2t := unary_mul' (const 2) ht
  have hxE := listGetDWithInput (hpath.comp (fst encIn encUnary)) h2t 0
  have hxO := listGetDWithInput (hpath.comp (fst encIn encUnary)) (unary_add' h2t (const 1)) 0
  have hxE2 := listGetDWithInput (hpath.comp (fst encIn encUnary)) (unary_add' h2t (const 2)) 0
  have hpe2 := optionElimWith
    (computableInPolyTime_treeNode?.comp ((htree.comp (fst encIn encUnary)).prod hxE2))
    (const (0, 0)) (encTreeNode_parentEdge_polyTime (snd encQ encTreeNode))
  have hpe1 := optionElimWith
    (computableInPolyTime_treeNode?.comp ((htree.comp (fst encIn encUnary)).prod hxO))
    (const (0, 0)) (encTreeNode_parentEdge_polyTime (snd encQ encTreeNode))
  have hrem := mapWith (computableInPolyTime_canonEdge.comp hpe2) id' hra
  have hadd := mapWith (computableInPolyTime_canonEdge.comp hpe1) id' hra
  have hreqs_main := flatMapWith
    (cons' (hxE.prod ((snd encNat encNat).comp hpe1))
      (cons' (hxO.prod ((fst encNat encNat).comp hpe1)) (const [])))
    id' hra
  have hreqs := (snoc encNatPair).comp
    (hreqs_main.prod ((listGetDWithInput hpath (unary_mul' (const 2) ha) 0).prod hendV))
  exact (hrem.prod (hadd.prod hreqs)).of_enc_eq fun p =>
    congrArg (encPair encNatPairList (encPair encNatPairList encNatPairList)) rfl

private abbrev RebaseAcc := List (ℕ × ℕ) × List (ℕ × ℕ) × List Blossom

private abbrev encRebaseAcc : RebaseAcc ↪ List Bool :=
  encPair encNatPairList (encPair encNatPairList encBlossomList)

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_rebaseOneBlossom :
    ComputableInPolyTime
      (fun p : ((ℕ × List Blossom) × RebaseAcc) × Blossom =>
        rebaseOneBlossom p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBlossomList) encRebaseAcc) encBlossom)
      encRebaseAcc := by
  set encP := encPair encUnary encBlossomList
  set encPA := encPair encP encRebaseAcc
  set encIn := encPair encPA encBlossom
  set encRB := encPair encNatPairList encBlossomList
  have hN := (fst encUnary encBlossomList).comp
    ((fst encP encRebaseAcc).comp (fst encPA encBlossom))
  have horig := (snd encUnary encBlossomList).comp
    ((fst encP encRebaseAcc).comp (fst encPA encBlossom))
  have hacc := (snd encP encRebaseAcc).comp (fst encPA encBlossom)
  have hM := (fst encNatPairList encRB).comp hacc
  have hreq := (fst encNatPairList encBlossomList).comp ((snd encNatPairList encRB).comp hacc)
  have houtB := (snd encNatPairList encBlossomList).comp ((snd encNatPairList encRB).comp hacc)
  have hB := snd encPA encBlossom
  have hfind := findWith
    (beq ((fst encNat encNat).comp (snd encIn encNatPair))
      ((encBlossom_bid_polyTime hB).comp (fst encIn encNatPair)))
    id' hreq
  have hnone := hM.prod (hreq.prod (cons' hB houtB))
  set encQ := encPair encIn encNatPair
  have hp_q := fst encIn encNatPair
  have hv_q := (snd encNat encNat).comp (snd encIn encNatPair)
  have hcyc_q := encBlossom_cycle_polyTime (hB.comp hp_q)
  have hj_q := optionGetDWithInput
    (findWith
      (decide_mem (computableInPolyTime_membersOf.comp
          ((((hN.comp hp_q).comp (fst encQ encUnary)).prod
            ((horig.comp hp_q).comp (fst encQ encUnary))).prod
            (listGetDWithInput (hcyc_q.comp (fst encQ encUnary)) (snd encQ encUnary) 0)))
        (hv_q.comp (fst encQ encUnary)))
      id' (range.comp ((length_list encNat).comp hcyc_q)))
    (const 0)
  set encQJ := encPair encQ encUnary
  have hq := fst encQ encUnary
  have hj := snd encQ encUnary
  have hp := hp_q.comp hq
  have hv := hv_q.comp hq
  have hBs := hB.comp hp
  have hcyc := encBlossom_cycle_polyTime hBs
  have hce := encBlossom_cycleEdges_polyTime hBs
  have hL := (length_list encNat).comp hcyc
  have hcj := listGetDWithInput hcyc hj 0
  have hr := unary_div' hj (const 2)
  have hcnt := unary_sub' (unary_div' hL (const 2)) hr
  have hrr := range.comp hr
  have hrc := range.comp hcnt
  have h2t := unary_mul' (const 2) (snd encQJ encUnary)
  have hce' := hce.comp (fst encQJ encUnary)
  have hcyc' := hcyc.comp (fst encQJ encUnary)
  have hremE := mapWith (computableInPolyTime_canonEdge.comp
    (listGetDWithInput hce' (unary_add' h2t (const 1)) (0, 0))) id' hrr
  have haddE := mapWith (computableInPolyTime_canonEdge.comp
    (listGetDWithInput hce' h2t (0, 0))) id' hrr
  have heE := listGetDWithInput hce' h2t (0, 0)
  have hreqE := (snoc encNatPair).comp ((flatMapWith
    (cons' ((listGetDWithInput hcyc' h2t 0).prod ((fst encNat encNat).comp heE))
      (cons' ((listGetDWithInput hcyc' (unary_add' h2t (const 1)) 0).prod
        ((snd encNat encNat).comp heE)) (const [])))
    id' hrr).prod (hcj.prod hv))
  have h2rs := unary_mul' (const 2) (unary_add' (hr.comp (fst encQJ encUnary)) (snd encQJ encUnary))
  have hidxO := unary_add' h2rs (const 2)
  have hremO := mapWith (computableInPolyTime_canonEdge.comp
    (listGetDWithInput hce' (unary_add' h2rs (const 1)) (0, 0))) id' hrc
  have haddO := mapWith (computableInPolyTime_canonEdge.comp
    (listGetDWithInput hce' hidxO (0, 0))) id' hrc
  have heO := listGetDWithInput hce' hidxO (0, 0)
  have hreqO := cons' (hcj.prod hv) (flatMapWith
    (cons' ((listGetDWithInput hcyc' hidxO 0).prod ((fst encNat encNat).comp heO))
      (cons' ((listGetDWithInput hcyc' (unary_mod' (unary_add' hidxO (const 1))
          (hL.comp (fst encQJ encUnary))) 0).prod ((snd encNat encNat).comp heO)) (const [])))
    id' hrc)
  have htriple := ite' (unary_beq (unary_mod' hj (const 2)) (const 0))
    (hremE.prod (haddE.prod hreqE)) (hremO.prod (haddO.prod hreqO))
  have hrem := (fst encNatPairList (encPair encNatPairList encNatPairList)).comp htriple
  have htail := (snd encNatPairList (encPair encNatPairList encNatPairList)).comp htriple
  have hadd := (fst encNatPairList encNatPairList).comp htail
  have hnewReqs := (snd encNatPairList encNatPairList).comp htail
  have hM' := listAppend'
    (filterWith
      (bool_not.comp (decide_mem (hrem.comp (fst encQJ encNatPair)) (snd encQJ encNatPair)))
      id' (hM.comp hp))
    hadd
  have hB' := encBlossom_mk_polyTime (encBlossom_bid_polyTime hBs)
    (encBlossom_members_polyTime hBs)
    ((computableInPolyTime_rotateLeft encNat).comp (hcyc.prod hj))
    ((computableInPolyTime_rotateLeft encNatPair).comp (hce.prod hj))
    (encBlossom_z_polyTime hBs)
  have hsome_j := hM'.prod ((listAppend' (hreq.comp hp) hnewReqs).prod (cons' hB' (houtB.comp hp)))
  have h := optionElimWith hfind hnone (hsome_j.comp (id'.prod hj_q))
  exact h.of_enc_eq fun p => congrArg encRebaseAcc (by
    simp_rw [rebaseOneBlossom_eq]; simp only [Function.comp_apply]
    cases p.1.2.2.1.find? fun r => r.1 == p.2.bid with
    | none => rfl
    | some rv => simp only [Option.elim_some])

private theorem length_encNat_getD_le_blossom (B : Blossom) (i : ℕ) :
    (encNat (B.cycle.getD i 0)).length ≤ (encBlossom B).length := by
  by_cases hi : i < B.cycle.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encNatList)
      B.cycle B.cycle[i] (List.getElem_mem hi)).trans (encBlossom_cycle_length_le B)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp [encNat_apply]

private theorem length_encNat_edge_le_blossom (B : Blossom) (i : ℕ) :
    (encNat (B.cycleEdges.getD i (0, 0)).1).length ≤ (encBlossom B).length ∧
    (encNat (B.cycleEdges.getD i (0, 0)).2).length ≤ (encBlossom B).length := by
  by_cases hi : i < B.cycleEdges.length
  · rw [List.getD_eq_getElem _ _ hi]
    have h1 := SizedListEncoding.length_elem_le (encA := encNatPair) (encL := encNatPairList)
      B.cycleEdges B.cycleEdges[i] (List.getElem_mem hi)
    have h2 := encBlossom_cycleEdges_length_le B
    rw [length_encPair] at h1; omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp [encNat_apply]

private theorem length_encNatPair_canonEdge_le {a b S : ℕ}
    (ha : (encNat a).length ≤ S) (hb : (encNat b).length ≤ S) :
    (encNatPair (canonEdge a b)).length ≤ 3 * S + 1 := by
  simp_rw [canonEdge_eq]; split_ifs <;> (rw [length_encPair]; dsimp only; omega)

private theorem length_encNatPairList_map_canonEdge_le (B : Blossom) {S m : ℕ}
    (hB_le : (encBlossom B).length ≤ S) (hm : m ≤ S) (idx : ℕ → ℕ) :
    (encNatPairList ((List.range m).map fun t =>
      let e := B.cycleEdges.getD (idx t) (0, 0); canonEdge e.1 e.2)).length ≤ S * (6 * S + 3) := by
  have h1 := length_encList_le encNatPair
    ((List.range m).map fun t => let e := B.cycleEdges.getD (idx t) (0, 0); canonEdge e.1 e.2)
    (b := 3 * S + 1) fun e he => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
      have heB := length_encNat_edge_le_blossom B (idx t)
      exact length_encNatPair_canonEdge_le (heB.1.trans hB_le) (heB.2.trans hB_le)
  simp only [List.length_map, List.length_range] at h1
  calc _ ≤ m * (2 * (3 * S + 1) + 1) := h1
    _ ≤ S * (6 * S + 3) := by nlinarith

private theorem rebaseOneBlossom_growth (N : ℕ) (orig : List Blossom) (acc : RebaseAcc)
    (B : Blossom) {S : ℕ} (hB_le : (encBlossom B).length ≤ S)
    (hreq_v : ∀ r ∈ acc.2.1, (encNat r.2).length ≤ S) :
    let acc' := rebaseOneBlossom N orig acc B
    (∀ r ∈ acc'.2.1, (encNat r.2).length ≤ S) ∧
    (encNatPairList acc'.1).length ≤ (encNatPairList acc.1).length + S * (6 * S + 3) ∧
    (encNatPairList acc'.2.1).length ≤
      (encNatPairList acc.2.1).length + (S + 1) * (6 * S + 3) ∧
    (encBlossomList acc'.2.2).length ≤ (encBlossomList acc.2.2).length + (2 * S + 1) := by
  rw [rebaseOneBlossom_eq]; dsimp only
  rcases acc with ⟨M, req, outB⟩
  cases hfind : req.find? fun r => r.1 == B.bid with
  | none =>
    refine ⟨hreq_v, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
    dsimp only; rw [encBlossomList_eq, length_encList_cons]; omega
  | some rv =>
    have hv_le : (encNat rv.2).length ≤ S := hreq_v rv (List.mem_of_find?_eq_some hfind)
    have hL_le : B.cycle.length ≤ S :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encNatList) B.cycle).trans
        ((encBlossom_cycle_length_le B).trans hB_le)
    have hrot_le : ∀ j, (encBlossom
        { B with
          cycle := rotateLeft B.cycle j
          cycleEdges := rotateLeft B.cycleEdges j }).length ≤ S := fun j => by
      rw [length_encBlossom_rotateLeft]; exact hB_le
    have hB'_bound : ∀ j, (encBlossomList
        ({ B with
           cycle := rotateLeft B.cycle j
           cycleEdges := rotateLeft B.cycleEdges j } :: outB)).length ≤
        (encBlossomList outB).length + (2 * S + 1) := fun j => by
      have := hrot_le j
      rw [encBlossomList_eq, length_encList_cons]; omega
    have hreq_enc_of : ∀ (nr : List (ℕ × ℕ)), nr.length ≤ S + 1 →
        (∀ x ∈ nr, (encNat x.1).length ≤ S ∧ (encNat x.2).length ≤ S) →
        (encNatPairList nr).length ≤ (S + 1) * (6 * S + 3) := fun nr hlen hbd => by
      have h1 := length_encList_le encNatPair nr (b := 3 * S + 1) fun x hx => by
        have ⟨h1, h2⟩ := hbd x hx; rw [length_encPair]; omega
      calc _ ≤ nr.length * (2 * (3 * S + 1) + 1) := h1
        _ ≤ (S + 1) * (6 * S + 3) := by nlinarith
    dsimp only
    split_ifs with hev
    · set L := B.cycle.length
      set j := ((List.range L).find? fun idx =>
        decide (rv.2 ∈ membersOf N orig (B.cycle.getD idx 0))).getD 0
      have hj_le : j ≤ L := by
        dsimp only [j]
        cases hf : (List.range L).find? fun idx =>
            decide (rv.2 ∈ membersOf N orig (B.cycle.getD idx 0)) with
        | none => simp
        | some idx =>
          have := List.mem_range.mp (List.mem_of_find?_eq_some hf); simp; omega
      set r := j / 2
      have hadd_le := length_encNatPairList_map_canonEdge_le B (m := r) hB_le (by omega)
        (fun t => 2 * t)
      have hnr_v : ∀ x ∈ ((List.range r).flatMap fun t =>
            let e := B.cycleEdges.getD (2 * t) (0, 0)
            [(B.cycle.getD (2 * t) 0, e.1), (B.cycle.getD (2 * t + 1) 0, e.2)]) ++
            [(B.cycle.getD j 0, rv.2)],
          (encNat x.1).length ≤ S ∧ (encNat x.2).length ≤ S := by
        intro x hx; rw [List.mem_append, List.mem_flatMap, List.mem_singleton] at hx
        rcases hx with ⟨t, _, hxt⟩ | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
          have heB := length_encNat_edge_le_blossom B (2 * t)
          rcases hxt with rfl | rfl
          · exact ⟨(length_encNat_getD_le_blossom B _).trans hB_le, heB.1.trans hB_le⟩
          · exact ⟨(length_encNat_getD_le_blossom B _).trans hB_le, heB.2.trans hB_le⟩
        · exact ⟨(length_encNat_getD_le_blossom B _).trans hB_le, hv_le⟩
      have hnr_len : (((List.range r).flatMap fun t =>
            let e := B.cycleEdges.getD (2 * t) (0, 0)
            [(B.cycle.getD (2 * t) 0, e.1), (B.cycle.getD (2 * t + 1) 0, e.2)]) ++
            [(B.cycle.getD j 0, rv.2)]).length ≤ S + 1 := by
        simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
        have : ((List.range r).map fun _ => 2).sum = 2 * r := by simp; ring
        rw [this]; omega
      refine ⟨fun x hx => (List.mem_append.mp hx).elim (hreq_v x) (fun h => (hnr_v x h).2), ?_, ?_,
        hB'_bound j⟩
      · rw [length_encList_append]
        exact Nat.add_le_add (length_encList_filter_le encNatPair _ M) hadd_le
      · rw [length_encList_append]
        exact Nat.add_le_add le_rfl (hreq_enc_of _ hnr_len hnr_v)
    · set L := B.cycle.length
      set j := ((List.range L).find? fun idx =>
        decide (rv.2 ∈ membersOf N orig (B.cycle.getD idx 0))).getD 0
      set r := j / 2; set cnt := L / 2 - r
      have hadd_le := length_encNatPairList_map_canonEdge_le B (m := cnt) hB_le (by omega)
        (fun s => 2 * (r + s) + 2)
      have hnr_v : ∀ x ∈ (B.cycle.getD j 0, rv.2) :: (List.range cnt).flatMap fun s =>
            let idx := 2 * (r + s) + 2; let e := B.cycleEdges.getD idx (0, 0)
            [(B.cycle.getD idx 0, e.1), (B.cycle.getD ((idx + 1) % L) 0, e.2)],
          (encNat x.1).length ≤ S ∧ (encNat x.2).length ≤ S := by
        intro x hx; rw [List.mem_cons, List.mem_flatMap] at hx
        rcases hx with rfl | ⟨s, _, hxs⟩
        · exact ⟨(length_encNat_getD_le_blossom B _).trans hB_le, hv_le⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
          have heB := length_encNat_edge_le_blossom B (2 * (r + s) + 2)
          rcases hxs with rfl | rfl
          · exact ⟨(length_encNat_getD_le_blossom B _).trans hB_le, heB.1.trans hB_le⟩
          · exact ⟨(length_encNat_getD_le_blossom B _).trans hB_le, heB.2.trans hB_le⟩
      have hnr_len : ((B.cycle.getD j 0, rv.2) :: (List.range cnt).flatMap fun s =>
            let idx := 2 * (r + s) + 2; let e := B.cycleEdges.getD idx (0, 0)
            [(B.cycle.getD idx 0, e.1), (B.cycle.getD ((idx + 1) % L) 0, e.2)]).length ≤ S + 1 := by
        simp only [List.length_cons, List.length_flatMap, List.length_nil]
        have : ((List.range cnt).map fun _ => 2).sum = 2 * cnt := by simp; ring
        rw [this]; omega
      refine ⟨fun x hx => (List.mem_append.mp hx).elim (hreq_v x) (fun h => (hnr_v x h).2), ?_, ?_,
        hB'_bound j⟩
      · rw [length_encList_append]
        exact Nat.add_le_add (length_encList_filter_le encNatPair _ M) hadd_le
      · rw [length_encList_append]
        exact Nat.add_le_add le_rfl (hreq_enc_of _ hnr_len hnr_v)

private def augmentInit (N : ℕ) (st : EdmondsState) (u v p q : ℕ) : RebaseAcc :=
  let (remP, addP, reqP) := armAugmentData st.tree (pathFromRoot N st.tree p) u
  let (remQ, addQ, reqQ) := armAugmentData st.tree (pathFromRoot N st.tree q) v
  let M0 := (st.matching.filter fun e => !decide (e ∈ remP ++ remQ)) ++
    (canonEdge u v :: (addP ++ addQ))
  (M0, reqP ++ reqQ, [])

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_augmentInit :
    ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        augmentInit p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encEdmondsState) (encPair encNatPair encNatPair))
      encRebaseAcc := by
  set encNS := encPair encUnary encEdmondsState
  set encPP := encPair encNatPair encNatPair
  set encIn := encPair encNS encPP
  set enc2 := encPair encNatPairList encNatPairList
  have hN := (fst encUnary encEdmondsState).comp (fst encNS encPP)
  have hst := (snd encUnary encEdmondsState).comp (fst encNS encPP)
  have htree := encEdmondsState_tree_polyTime hst
  have hM := encEdmondsState_matching_polyTime hst
  have hu := (fst encNat encNat).comp ((fst encNatPair encNatPair).comp (snd encNS encPP))
  have hv := (snd encNat encNat).comp ((fst encNatPair encNatPair).comp (snd encNS encPP))
  have hp := (fst encNat encNat).comp ((snd encNatPair encNatPair).comp (snd encNS encPP))
  have hq := (snd encNat encNat).comp ((snd encNatPair encNatPair).comp (snd encNS encPP))
  have harmP := computableInPolyTime_armAugmentData.comp
    ((htree.prod (computableInPolyTime_pathFromRoot.comp ((hN.prod htree).prod hp))).prod hu)
  have harmQ := computableInPolyTime_armAugmentData.comp
    ((htree.prod (computableInPolyTime_pathFromRoot.comp ((hN.prod htree).prod hq))).prod hv)
  have hrem0 := listAppend' ((fst encNatPairList enc2).comp harmP)
    ((fst encNatPairList enc2).comp harmQ)
  have hadd0 := cons' (computableInPolyTime_canonEdge.comp (hu.prod hv))
    (listAppend' ((fst encNatPairList encNatPairList).comp ((snd encNatPairList enc2).comp harmP))
      ((fst encNatPairList encNatPairList).comp ((snd encNatPairList enc2).comp harmQ)))
  have hM0 := listAppend'
    (filterWith
      (bool_not.comp (decide_mem (hrem0.comp (fst encIn encNatPair)) (snd encIn encNatPair)))
      id' hM)
    hadd0
  have hreq0 := listAppend'
    ((snd encNatPairList encNatPairList).comp ((snd encNatPairList enc2).comp harmP))
    ((snd encNatPairList encNatPairList).comp ((snd encNatPairList enc2).comp harmQ))
  exact (hM0.prod (hreq0.prod (const (encOut := encBlossomList) ([] : List Blossom)))).of_enc_eq
    fun x => congrArg encRebaseAcc (by unfold augmentInit; rfl)

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_augmentFold :
    ComputableInPolyTime
      (fun x : (ℕ × List Blossom) × RebaseAcc =>
        x.1.2.reverse.foldl (rebaseOneBlossom x.1.1 x.1.2) x.2)
      (encPair (encPair encUnary encBlossomList) encRebaseAcc)
      encRebaseAcc := by
  set encP := encPair encUnary encBlossomList
  set encIn := encPair encP encRebaseAcc
  set encRB := encPair encNatPairList encBlossomList
  have hblos := (snd encUnary encBlossomList).comp (fst encP encRebaseAcc)
  have hacc := snd encP encRebaseAcc
  have hM0 := (fst encNatPairList encRB).comp hacc
  have hreq0 := (fst encNatPairList encBlossomList).comp ((snd encNatPairList encRB).comp hacc)
  have hout0 := (snd encNatPairList encBlossomList).comp ((snd encNatPairList encRB).comp hacc)
  let S : (ℕ × List Blossom) × RebaseAcc → ℕ := fun x =>
    (encNatPairList x.2.1).length + (encNatPairList x.2.2.1).length +
      (encBlossomList x.2.2.2).length + (encBlossomList x.1.2).length + 1
  have hS_poly : PolyBounded (fun x => (encIn x).length) S :=
    (((hM0.polyBounded_length.add hreq0.polyBounded_length).add hout0.polyBounded_length).add
      hblos.polyBounded_length).add (.const 1)
  exact (foldlWith_spec (encIn := encIn) (encA := encBlossom) (encB := encRebaseAcc)
    (encL := encBlossomList) (encP := encP)
    (par := fun x => x.1)
    (list := fun x => x.1.2.reverse)
    (step := fun par acc B => rebaseOneBlossom par.1 par.2 acc B)
    (fst encP encRebaseAcc) (listReverseWithInput hblos) hacc computableInPolyTime_rebaseOneBlossom
    (fun x consumed acc =>
      (∀ r ∈ acc.2.1, (encNat r.2).length ≤ S x) ∧
      (encNatPairList acc.1).length ≤ S x + consumed.length * (S x * (6 * S x + 3)) ∧
      (encNatPairList acc.2.1).length ≤ S x + consumed.length * ((S x + 1) * (6 * S x + 3)) ∧
      (encBlossomList acc.2.2).length ≤ S x + consumed.length * (2 * S x + 1))
    (fun x => by
      refine ⟨fun r hr => ?_, by dsimp only [S]; omega, by dsimp only [S]; omega,
        by dsimp only [S]; omega⟩
      have h1 := SizedListEncoding.length_elem_le (encA := encNatPair) (encL := encNatPairList)
        x.2.2.1 r hr
      rw [length_encPair] at h1; dsimp only [S]; omega)
    (fun x consumed acc B hpref ⟨hrv, h1, h2, h3⟩ => by
      have hBm : B ∈ x.1.2 := List.mem_reverse.mp (hpref.subset (by simp))
      have hB_le : (encBlossom B).length ≤ S x := by
        have := SizedListEncoding.length_elem_le (encA := encBlossom) (encL := encBlossomList)
          x.1.2 B hBm
        dsimp only [S]; omega
      obtain ⟨hrv', h1', h2', h3'⟩ := rebaseOneBlossom_growth x.1.1 x.1.2 acc B hB_le hrv
      refine ⟨hrv', ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega
      · rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega
      · rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega)
    (size := fun x => 8 * (S x + S x * ((S x + 1) * (6 * S x + 3)) + 1))
    ((PolyBounded.const 8).mul ((hS_poly.add (hS_poly.mul
      ((hS_poly.add (.const 1)).mul (((PolyBounded.const 6).mul hS_poly).add (.const 3))))).add
      (.const 1)))
    (fun x consumed acc hpref ⟨_, h1, h2, h3⟩ => by
      have hcl : consumed.length ≤ S x := by
        have hle := hpref.length_le; rw [List.length_reverse] at hle
        have hbl := SizedListEncoding.length_le (encA := encBlossom) (encL := encBlossomList) x.1.2
        dsimp only [S]; omega
      change (encPair encNatPairList encRB acc).length ≤ _
      rw [length_encPair, length_encPair]
      set s := S x
      set P := s * ((s + 1) * (6 * s + 3))
      have ha : consumed.length * (s * (6 * s + 3)) ≤ P :=
        (Nat.mul_le_mul_right _ hcl).trans
          (Nat.mul_le_mul_left s (Nat.mul_le_mul_right _ (Nat.le_succ s)))
      have hb : consumed.length * ((s + 1) * (6 * s + 3)) ≤ P := Nat.mul_le_mul_right _ hcl
      have hc1 : 2 * s + 1 ≤ (s + 1) * (6 * s + 3) :=
        (by omega : 2 * s + 1 ≤ 6 * s + 3).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
      have hc : consumed.length * (2 * s + 1) ≤ P :=
        (Nat.mul_le_mul_right _ hcl).trans (Nat.mul_le_mul_left s hc1)
      omega)).1

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_augmentStep :
    ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        augmentStep p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encEdmondsState) (encPair encNatPair encNatPair))
      encEdmondsState := by
  set encNS := encPair encUnary encEdmondsState
  set encPP := encPair encNatPair encNatPair
  set encRB := encPair encNatPairList encBlossomList
  have hN := (fst encUnary encEdmondsState).comp (fst encNS encPP)
  have hst := (snd encUnary encEdmondsState).comp (fst encNS encPP)
  have hblos := encEdmondsState_blossoms_polyTime hst
  have hfold := computableInPolyTime_augmentFold.comp
    ((hN.prod hblos).prod computableInPolyTime_augmentInit)
  have hM1 := (fst encNatPairList encRB).comp hfold
  have hB1 := (snd encNatPairList encBlossomList).comp ((snd encNatPairList encRB).comp hfold)
  have htree1 := computableInPolyTime_initTree.comp ((hN.prod hM1).prod hB1)
  exact (encEdmondsState_mk_polyTime hM1 (encEdmondsState_y_polyTime hst) hB1 htree1
    (encEdmondsState_nextBid_polyTime hst)).of_enc_eq fun x => congrArg encEdmondsState (by
      rw [augmentStep_eq]; unfold augmentInit; rfl)

private theorem computableInPolyTime_pairs :
    ComputableInPolyTime
      (fun N : ℕ => (List.range N).flatMap fun u => (List.range N).map fun v => (u, v))
      encUnary encNatPairList := by
  have h := flatMapWith
    (mapWith (((snd encUnary encNat).comp (fst (encPair encUnary encNat) encNat)).prod
        (snd (encPair encUnary encNat) encNat))
      id' (computableInPolyTime_range_bin (fst encUnary encNat)))
    id' (computableInPolyTime_range_bin id')
  exact h.of_enc_eq fun N => congrArg encNatPairList rfl

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
private theorem computableInPolyTime_dualStep :
    ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × EdmondsState => dualStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntList) encEdmondsState) encEdmondsState := by
  set encNW := encPair encUnary encIntList
  set encIn := encPair encNW encEdmondsState
  have hN := (fst encUnary encIntList).comp (fst encNW encEdmondsState)
  have hst := snd encNW encEdmondsState
  have hblos := encEdmondsState_blossoms_polyTime hst
  have htree := encEdmondsState_tree_polyTime hst
  have hpairs := computableInPolyTime_pairs.comp hN
  have hp1 := computableInPolyTime_surface.comp
    ((hblos.comp (fst encIn encNatPair)).prod ((fst encNat encNat).comp (snd encIn encNatPair)))
  have hp2 := computableInPolyTime_surface.comp
    ((hblos.comp (fst encIn encNatPair)).prod ((snd encNat encNat).comp (snd encIn encNatPair)))
  have hev1 := computableInPolyTime_isEven.comp ((htree.comp (fst encIn encNatPair)).prod hp1)
  have hev2 := computableInPolyTime_isEven.comp ((htree.comp (fst encIn encNatPair)).prod hp2)
  have hun2 := computableInPolyTime_isUnlabeled.comp ((htree.comp (fst encIn encNatPair)).prod hp2)
  have hd2 := mapWith (computableInPolyTime_div2Nonneg.comp computableInPolyTime_slack) id'
    (filterWith (bool_and' (bool_and' (bne hp1 hp2) hev1) hev2) id' hpairs)
  have hd1 := mapWith computableInPolyTime_slack id' (filterWith (bool_and' hev1 hun2) id' hpairs)
  have hd3 := (map (computableInPolyTime_div2Nonneg.comp (encBlossom_z_polyTime id'))).comp
    (filterWith (computableInPolyTime_isOdd.comp
      ((htree.comp (fst encIn encBlossom)).prod (encBlossom_bid_polyTime (snd encIn encBlossom))))
      id' hblos)
  have hdelta := computableInPolyTime_listMinInt.comp
    ((listAppend' (listAppend' hd2 hd1) hd3).prod (const (0 : ℤ)))
  set encD := encPair encIn encIntBin
  have hp := fst encIn encIntBin
  have hd := snd encIn encIntBin
  have hstq := hst.comp hp
  have hblosq := encEdmondsState_blossoms_polyTime hstq
  have htreeq := encEdmondsState_tree_polyTime hstq
  have hpv := computableInPolyTime_surface.comp
    ((hblosq.comp (fst encD encNat)).prod (snd encD encNat))
  have hyv := listGetD_binary (encA := encIntBin) (0 : ℤ)
    ((encEdmondsState_y_polyTime hstq).comp (fst encD encNat)) (snd encD encNat)
  have hd_v := hd.comp (fst encD encNat)
  have hy' := mapWith
    (ite' (computableInPolyTime_isEven.comp ((htreeq.comp (fst encD encNat)).prod hpv))
      (intBin_sub' hyv hd_v)
      (ite' (computableInPolyTime_isOdd.comp ((htreeq.comp (fst encD encNat)).prod hpv))
        (intBin_add' hyv hd_v) hyv))
    id' (computableInPolyTime_range_bin (hN.comp hp))
  have hBq := snd encD encBlossom
  have hbid := encBlossom_bid_polyTime hBq
  have hz := encBlossom_z_polyTime hBq
  have h2d := intBin_mul' (const (2 : ℤ)) (hd.comp (fst encD encBlossom))
  have hB' := mapWith
    (ite' (computableInPolyTime_isEven.comp ((htreeq.comp (fst encD encBlossom)).prod hbid))
      (encBlossom_mk_polyTime hbid (encBlossom_members_polyTime hBq)
        (encBlossom_cycle_polyTime hBq) (encBlossom_cycleEdges_polyTime hBq) (intBin_add' hz h2d))
      (ite' (computableInPolyTime_isOdd.comp ((htreeq.comp (fst encD encBlossom)).prod hbid))
        (encBlossom_mk_polyTime hbid (encBlossom_members_polyTime hBq)
          (encBlossom_cycle_polyTime hBq) (encBlossom_cycleEdges_polyTime hBq) (intBin_sub' hz h2d))
        hBq))
    id' hblosq
  have hupd := encEdmondsState_mk_polyTime (encEdmondsState_matching_polyTime hstq) hy' hB' htreeq
    (encEdmondsState_nextBid_polyTime hstq)
  exact (hupd.comp (id'.prod hdelta)).of_enc_eq fun p => congrArg encEdmondsState rfl

/-! ### Top-level polynomial-time certificates for `edmondsInit` and `edmondsStep` -/

/-- Constructing the initial primal-dual state `edmondsInit N W` lies in polynomial time. -/
theorem computableInPolyTime_edmondsInit :
    ComputableInPolyTime (fun p : ℕ × List ℤ => edmondsInit p.1 p.2)
      (encPair encUnary encIntList) encEdmondsState := by
  simp_rw [edmondsInit_eq]
  have hN := fst encUnary encIntList
  have hW := snd encUnary encIntList
  have hy0 := replicate hN (computableInPolyTime_foldlMaxZero.comp hW)
  have hmk : ComputableInPolyTime
      (fun v : ℕ => (⟨v, false, none, (0, 0), v⟩ : TreeNode)) encNat encTreeNode :=
    encTreeNode_mk_polyTime id' (const false) (const none) (const (0, 0)) id'
  have htree0 := (map hmk).comp (computableInPolyTime_range_bin hN)
  exact encEdmondsState_mk_polyTime (const []) hy0 (const []) htree0 (unary_to_binary.comp hN)

attribute [local irreducible] encBlossom encTreeNode encEdmondsState
  encNat encUnary encIntBin in
/-- Executing a single primal-dual iteration `edmondsStep N W st` lies in polynomial time. -/
theorem computableInPolyTime_edmondsStep :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × EdmondsState => edmondsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntList) encEdmondsState) encEdmondsState := by
  set encNW := encPair encUnary encIntList
  set encIn := encPair encNW encEdmondsState
  have hN := (fst encUnary encIntList).comp (fst encNW encEdmondsState)
  have hNbin := unary_to_binary.comp hN
  have hst := snd encNW encEdmondsState
  have hblos := encEdmondsState_blossoms_polyTime hst
  have htree := encEdmondsState_tree_polyTime hst
  have hM := encEdmondsState_matching_polyTime hst
  have hperf := unary_beq (unary_mul' (const 2) ((length_list encNatPair).comp hM)) hN
  set encQT := encPair encIn encTreeNode
  have htn := snd encIn encTreeNode
  have hpid := encTreeNode_pid_polyTime htn
  have hbf := findWith
    (beq (encBlossom_bid_polyTime (snd encQT encBlossom)) (hpid.comp (fst encQT encBlossom)))
    id' (hblos.comp (fst encIn encTreeNode))
  have hf1 := findWith
    (bool_and' (bool_and' (encTreeNode_isOdd_polyTime htn)
      (computableInPolyTime_binary_le (hNbin.comp (fst encIn encTreeNode)) hpid))
      (optionElimWith hbf (const false)
        (beq (encBlossom_z_polyTime (snd encQT encBlossom)) (const (0 : ℤ)))))
    id' htree
  have hcase1 := optionElimWith hbf (hst.comp (fst encIn encTreeNode))
    (computableInPolyTime_expandStep.comp
      ((((hN.comp (fst encIn encTreeNode)).prod
        (hst.comp (fst encIn encTreeNode))).comp (fst encQT encBlossom)).prod
        ((snd encQT encBlossom).prod (htn.comp (fst encQT encBlossom)))))
  have hpairs := computableInPolyTime_pairs.comp hN
  set encQP := encPair encIn encNatPair
  have hp1 := computableInPolyTime_surface.comp
    ((hblos.comp (fst encIn encNatPair)).prod ((fst encNat encNat).comp (snd encIn encNatPair)))
  have hp2 := computableInPolyTime_surface.comp
    ((hblos.comp (fst encIn encNatPair)).prod ((snd encNat encNat).comp (snd encIn encNatPair)))
  have hev1 := computableInPolyTime_isEven.comp ((htree.comp (fst encIn encNatPair)).prod hp1)
  have hev2 := computableInPolyTime_isEven.comp ((htree.comp (fst encIn encNatPair)).prod hp2)
  have hun2 := computableInPolyTime_isUnlabeled.comp ((htree.comp (fst encIn encNatPair)).prod hp2)
  have hslk0 := beq computableInPolyTime_slack (const (0 : ℤ))
  have hf2 := findWith (bool_and' (bool_and' hev1 hun2) hslk0) id' hpairs
  have hrootP := optionElimWith
    (computableInPolyTime_treeNode?.comp ((htree.comp (fst encIn encNatPair)).prod hp1))
    hp1 (encTreeNode_root_polyTime (snd encQP encTreeNode))
  have hrootQ := optionElimWith
    (computableInPolyTime_treeNode?.comp ((htree.comp (fst encIn encNatPair)).prod hp2))
    hp2 (encTreeNode_root_polyTime (snd encQP encTreeNode))
  set encM := encPair encNat encNatPair
  have hmate := computableInPolyTime_surfaceMate?.comp
    (((hblos.comp (fst encIn encNatPair)).prod (hM.comp (fst encIn encNatPair))).prod hp2)
  have hqM := fst encQP encM
  have hmM := snd encQP encM
  have hcase2 := optionElimWith hmate (hst.comp (fst encIn encNatPair))
    (computableInPolyTime_growStep.comp
      ((hst.comp ((fst encIn encNatPair).comp hqM)).prod
        (((snd encIn encNatPair).comp hqM).prod
          (((hp1.comp hqM).prod (hp2.comp hqM)).prod
            (((fst encNat encNatPair).comp hmM).prod
              (((snd encNat encNatPair).comp hmM).prod (hrootP.comp hqM)))))))
  have hf3 := findWith (bool_and' (bool_and' (bool_and' (bne hp1 hp2) hev1) hev2) hslk0) id' hpairs
  have harg := ((hN.comp (fst encIn encNatPair)).prod (hst.comp (fst encIn encNatPair))).prod
    ((snd encIn encNatPair).prod (hp1.prod hp2))
  have hcase3 := ite' (bne hrootP hrootQ) (computableInPolyTime_augmentStep.comp harg)
    (computableInPolyTime_shrinkStep.comp harg)
  have hfull := ite' hperf hst
    (optionElimWith hf1
      (optionElimWith hf2 (optionElimWith hf3 computableInPolyTime_dualStep hcase3) hcase2)
      hcase1)
  exact hfull.of_enc_eq fun p => congrArg encEdmondsState (by
    simp_rw [edmondsStep_eq]; simp only [Function.comp_apply]
    by_cases h : (2 * p.2.matching.length == p.1.1) = true
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases p.2.tree.find? fun tn => tn.isOdd && decide (p.1.1 ≤ tn.pid) &&
          ((p.2.blossoms.find? fun B => B.bid == tn.pid).elim false fun B => B.z == 0) with
      | some tnB =>
        simp only [Option.elim_some]
        cases p.2.blossoms.find? fun B => B.bid == tnB.pid <;> rfl
      | none =>
        simp only [Option.elim_none]
        cases ((List.range p.1.1).flatMap fun u => (List.range p.1.1).map fun v => (u, v)).find?
            fun e => isEven p.2.tree (surface p.2.blossoms e.1) &&
              isUnlabeled p.2.tree (surface p.2.blossoms e.2) &&
              (slack p.1.1 p.1.2 p.2 e.1 e.2 == 0) with
        | some uv =>
          rcases uv with ⟨u, v⟩; simp only [Option.elim_some]
          cases surfaceMate? p.2.blossoms p.2.matching (surface p.2.blossoms v) with
          | none => rfl
          | some m => rcases m with ⟨r, a, b⟩; rfl
        | none =>
          simp only [Option.elim_none]
          cases ((List.range p.1.1).flatMap fun u => (List.range p.1.1).map fun v => (u, v)).find?
              fun e => surface p.2.blossoms e.1 != surface p.2.blossoms e.2 &&
                isEven p.2.tree (surface p.2.blossoms e.1) &&
                isEven p.2.tree (surface p.2.blossoms e.2) &&
                (slack p.1.1 p.1.2 p.2 e.1 e.2 == 0) with
          | none => rfl
          | some uv => rcases uv with ⟨u, v⟩; rfl)

end PaperLib.Complexity.Edmonds
