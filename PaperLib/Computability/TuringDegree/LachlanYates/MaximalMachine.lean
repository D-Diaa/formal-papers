module

public import PaperLib.Computability.TuringDegree.Priority.PriorityTree
public import PaperLib.Computability.TuringDegree.LachlanYates.ComplementMarkers

import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RecursiveIn

/-!
# Lachlan's Relativized Maximal Minimal-Pair Priority Tree Machine

Building on `PaperLib.Computability.TuringDegree.LachlanYates.ComplementMarkers`, this module
defines the priority-tree outcome rule over `List ℕ`, visit-count record tracking, initialization
thresholds `tInit`, graded `e`-state marker promotion, and the `A`-computable stage trajectory
`state A` generating `mSet A` and `nSet A`.

## Main declarations

- `TuringDegree.LachlanYates.MachineState`, `TuringDegree.LachlanYates.assocGet`,
  `TuringDegree.LachlanYates.tInit`: priority-tree stage state, record lookup, and left-injury
  initialization threshold with prefix monotonicity.
- `TuringDegree.LachlanYates.decodeSigmaM`, `TuringDegree.LachlanYates.decodeSigmaN`,
  `TuringDegree.LachlanYates.encodeSigmas`, `TuringDegree.LachlanYates.certifiesBranch`,
  `TuringDegree.LachlanYates.outcome`: reverse-lexicographic `(σ_M, σ_N)` branch encoding and
  bounded certified outcome selector.
- `TuringDegree.LachlanYates.findTargetJ`, `TuringDegree.LachlanYates.findPromoE`,
  `TuringDegree.LachlanYates.findPromoK`, `TuringDegree.LachlanYates.step`,
  `TuringDegree.LachlanYates.state`, `TuringDegree.LachlanYates.mSet`,
  `TuringDegree.LachlanYates.nSet`: graded promotion engine, primitive recursion of `step`,
  `A`-computability of `state A`, and `A`-computable enumerability of `mSet A` and `nSet A`.
-/

@[expose] public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Priority PaperLib.Computability

namespace TuringDegree.LachlanYates

/-! ### Priority tree state, `tInit`, certified branches, and graded promotion -/

/-- Machine state `(mBits, nBits, records, pastPaths)`. -/
abbrev MachineState := ℕ × ℕ × List (List ℕ × ℕ) × List (List ℕ)

/-- Initial machine state at stage `0`. -/
def initState : MachineState := (0, 0, [], [])

/-- Binary bitmask of `M_s`. -/
def mBits (st : MachineState) : ℕ := st.1

/-- Binary bitmask of `N_s`. -/
def nBits (st : MachineState) : ℕ := st.2.1

/-- Association list of visit-count records for priority tree nodes. -/
def records (st : MachineState) : List (List ℕ × ℕ) := st.2.2.1

/-- History `[δ_0, …, δ_{s-1}]` of past stage accessible paths. -/
def pastPaths (st : MachineState) : List (List ℕ) := st.2.2.2

/-- Association-list lookup on `List ℕ` keys defaulting to `0`. -/
def assocGet : List (List ℕ × ℕ) → List ℕ → ℕ
  | [], _ => 0
  | p :: l, α => if p.1 = α then p.2 else assocGet l α

theorem assocGet_filter_of_true (l : List (List ℕ × ℕ)) (q : List ℕ → Bool) (α : List ℕ)
    (hq : q α = true) :
    assocGet (l.filter fun p ↦ q p.1) α = assocGet l α := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filter_cons]
    by_cases hp : p.1 = α
    · simp [hq, assocGet, hp]
    · cases hqp : q p.1
      · simp [assocGet, hp, ih]
      · simp [assocGet, hp, ih]

theorem assocGet_filter_of_false (l : List (List ℕ × ℕ)) (q : List ℕ → Bool) (α : List ℕ)
    (hq : q α = false) :
    assocGet (l.filter fun p ↦ q p.1) α = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filter_cons]
    cases hqp : q p.1
    · exact ih
    · have hp : p.1 ≠ α := by
        intro heq
        rw [heq, hq] at hqp
        cases hqp
      simp [assocGet, hp, ih]

/-- Auxiliary scan computing `max ({0} ∪ {t + 1 | t < n ∧ StrictLeftOf paths[t] α})`. -/
def tInitAux (paths : List (List ℕ)) (α : List ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    match paths[t]? with
    | some δ => if StrictLeftOf δ α then t + 1 else tInitAux paths α t
    | none => tInitAux paths α t

/-- Latest left-injury initialization stage `t + 1` of node `α` recorded in `paths`. -/
def tInit (paths : List (List ℕ)) (α : List ℕ) : ℕ :=
  tInitAux paths α paths.length

theorem tInitAux_le (paths : List (List ℕ)) (α : List ℕ) (n : ℕ) :
    tInitAux paths α n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ t ih =>
    dsimp only [tInitAux]
    cases paths[t]? with
    | none => exact ih.trans (Nat.le_succ t)
    | some δ =>
      dsimp only
      split_ifs
      · exact le_rfl
      · exact ih.trans (Nat.le_succ t)

theorem tInitAux_append_singleton (paths : List (List ℕ)) (δ α : List ℕ) (n : ℕ)
    (hn : n ≤ paths.length) :
    tInitAux (paths ++ [δ]) α n = tInitAux paths α n := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have ht : t < paths.length := Nat.lt_of_succ_le hn
    dsimp only [tInitAux]
    rw [List.getElem?_append_left ht, ih ht.le]

/-- Evolution of `tInit` when appending the stage-`s` accessible path `δ`. -/
theorem tInit_concat (paths : List (List ℕ)) (δ α : List ℕ) :
    tInit (paths ++ [δ]) α =
      if StrictLeftOf δ α then paths.length + 1 else tInit paths α := by
  rw [tInit, List.length_append, List.length_singleton, tInitAux]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  dsimp only [List.getElem?_cons_zero]
  rw [tInitAux_append_singleton paths δ α paths.length le_rfl]
  rfl

/-- `tInit` is non-decreasing when appending a new path. -/
theorem le_tInit_concat (paths : List (List ℕ)) (δ α : List ℕ) :
    tInit paths α ≤ tInit (paths ++ [δ]) α := by
  rw [tInit_concat]
  split_ifs
  · exact (tInitAux_le paths α paths.length).trans (Nat.le_succ _)
  · exact le_rfl

/-- Prefix monotonicity of `tInit`: if `α <+: β`, then `tInit paths α ≤ tInit paths β`. -/
theorem tInit_mono_isPrefix (paths : List (List ℕ)) {α β : List ℕ} (h : α <+: β) :
    tInit paths α ≤ tInit paths β := by
  suffices hall : ∀ n, tInitAux paths α n ≤ tInitAux paths β n from hall paths.length
  intro n
  induction n with
  | zero => exact le_rfl
  | succ t ih =>
    dsimp only [tInitAux]
    cases paths[t]? with
    | none => exact ih
    | some δ =>
      dsimp only
      by_cases hlα : StrictLeftOf δ α
      · have hlβ : StrictLeftOf δ β := hlα.of_isPrefix (List.prefix_refl δ) h
        rw [ite_eq_left hlα, ite_eq_left hlβ]
      · rw [ite_eq_right hlα]
        split_ifs
        · exact (tInitAux_le paths α t).trans (Nat.le_succ t)
        · exact ih

/-- First requirement code `c₁` of requirement index `r`. -/
def reqCode1 (r : ℕ) : Code := ofNat Code r.unpair.1

/-- Second requirement code `c₂` of requirement index `r`. -/
def reqCode2 (r : ℕ) : Code := ofNat Code r.unpair.2

/-- Encode a pair of oracle codes `(c₁, c₂)` as requirement index `r`. -/
def encodePair (c₁ c₂ : Code) : ℕ := Nat.pair (encode c₁) (encode c₂)

theorem reqCode1_encodePair (c₁ c₂ : Code) : reqCode1 (encodePair c₁ c₂) = c₁ := by
  simp [reqCode1, encodePair]

theorem reqCode2_encodePair (c₁ c₂ : Code) : reqCode2 (encodePair c₁ c₂) = c₂ := by
  simp [reqCode2, encodePair]

/-- Decode `σ_M` from branch index `q < 2 ^ r * 2 ^ r` (larger `σ_M` has smaller `q`). -/
def decodeSigmaM (r q : ℕ) : ℕ :=
  2 ^ r - 1 - q / 2 ^ r

/-- Decode `σ_N` from branch index `q < 2 ^ r * 2 ^ r` (larger `σ_N` has smaller `q`). -/
def decodeSigmaN (r q : ℕ) : ℕ :=
  2 ^ r - 1 - q % 2 ^ r

/-- Encode `(σ_M, σ_N)` (`< 2 ^ r`) into branch index `q < 2 ^ r * 2 ^ r`. -/
def encodeSigmas (r σM σN : ℕ) : ℕ :=
  (2 ^ r - 1 - σM) * 2 ^ r + (2 ^ r - 1 - σN)

theorem encodeSigmas_lt {r σM σN : ℕ} (hM : σM < 2 ^ r) (hN : σN < 2 ^ r) :
    encodeSigmas r σM σN < 2 ^ r * 2 ^ r := by
  dsimp only [encodeSigmas]
  have ha : 2 ^ r - 1 - σM < 2 ^ r := by omega
  have hb : 2 ^ r - 1 - σN < 2 ^ r := by omega
  calc (2 ^ r - 1 - σM) * 2 ^ r + (2 ^ r - 1 - σN)
      < (2 ^ r - 1 - σM) * 2 ^ r + 2 ^ r := by omega
    _ = (2 ^ r - 1 - σM + 1) * 2 ^ r := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ (by omega)

theorem decodeSigmaM_encodeSigmas {r σM σN : ℕ} (hM : σM < 2 ^ r) (hN : σN < 2 ^ r) :
    decodeSigmaM r (encodeSigmas r σM σN) = σM := by
  dsimp only [decodeSigmaM, encodeSigmas]
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hb : 2 ^ r - 1 - σN < 2 ^ r := by omega
  have hdiv : ((2 ^ r - 1 - σM) * 2 ^ r + (2 ^ r - 1 - σN)) / 2 ^ r = 2 ^ r - 1 - σM := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [hdiv]
  omega

theorem decodeSigmaN_encodeSigmas {r σM σN : ℕ} (_hM : σM < 2 ^ r) (hN : σN < 2 ^ r) :
    decodeSigmaN r (encodeSigmas r σM σN) = σN := by
  dsimp only [decodeSigmaN, encodeSigmas]
  have hb : 2 ^ r - 1 - σN < 2 ^ r := by omega
  have hmod : ((2 ^ r - 1 - σM) * 2 ^ r + (2 ^ r - 1 - σN)) % 2 ^ r = 2 ^ r - 1 - σN := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [hmod]
  omega

/-- Any smaller branch index `q < encodeSigmas r σM σN` decodes to a strictly larger `σ_M` or
`σ_N`. -/
theorem lt_decodeSigma_of_lt_encodeSigmas {r q σM σN : ℕ}
    (hM : σM < 2 ^ r) (hN : σN < 2 ^ r) (hq : q < encodeSigmas r σM σN) :
    σM < decodeSigmaM r q ∨ σN < decodeSigmaN r q := by
  dsimp only [encodeSigmas, decodeSigmaM, decodeSigmaN] at hq ⊢
  have hdivmod := (Nat.div_add_mod q (2 ^ r)).symm
  have hmod_lt : q % 2 ^ r < 2 ^ r := Nat.mod_lt q (Nat.two_pow_pos r)
  have hmul : 2 ^ r * (q / 2 ^ r) = (q / 2 ^ r) * 2 ^ r := Nat.mul_comm _ _
  rw [hmul] at hdivmod
  by_cases h1 : q / 2 ^ r < 2 ^ r - 1 - σM
  · exact Or.inl (by omega)
  · have h2 : q / 2 ^ r = 2 ^ r - 1 - σM := by
      by_contra hne
      have hge : 2 ^ r - 1 - σM + 1 ≤ q / 2 ^ r := by omega
      have hle : (2 ^ r - 1 - σM + 1) * 2 ^ r ≤ (q / 2 ^ r) * 2 ^ r :=
        Nat.mul_le_mul_right _ hge
      have hexp : (2 ^ r - 1 - σM + 1) * 2 ^ r = (2 ^ r - 1 - σM) * 2 ^ r + 2 ^ r := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h2] at hdivmod
    exact Or.inr (by omega)

/-- Stage agreement test at input `x` between `reqCode1 r` on `M_s ⊕ A` and `reqCode2 r` on
`N_s ⊕ A`. -/
def agreesAtBoth (aBits mB nB r s x : ℕ) : Bool :=
  match Code.evaln (joinAnswers mB aBits) s (reqCode1 r) x,
        Code.evaln (joinAnswers nB aBits) s (reqCode2 r) x with
  | some d₁, some d₂ => decide (d₁.output = d₂.output)
  | _, _ => false

/-- Definitional unfolding of `agreesAtBoth`. -/
theorem agreesAtBoth_def (aBits mB nB r s x : ℕ) :
    agreesAtBoth aBits mB nB r s x =
      match Code.evaln (joinAnswers mB aBits) s (reqCode1 r) x,
            Code.evaln (joinAnswers nB aBits) s (reqCode2 r) x with
      | some d₁, some d₂ => decide (d₁.output = d₂.output)
      | _, _ => false := rfl

/-- Certification test for outcome branch `q < 2 ^ r * 2 ^ r` at node `α` (`r = α.length`). -/
def certifiesBranch (aBits : ℕ) (st : MachineState) (s : ℕ) (α : List ℕ) (q : ℕ) : Bool :=
  let r := α.length
  let R := assocGet (records st) (α ++ [q])
  let i0 := max r (tInit (pastPaths st) α)
  let m0 := marker (mBits st) i0
  let n0 := marker (nBits st) i0
  let mBnd := marker (mBits st) (i0 + R + 1)
  let nBnd := marker (nBits st) (i0 + R + 1)
  let σM := decodeSigmaM r q
  let σN := decodeSigmaN r q
  let u1 := maxBelow (R + 1) fun x ↦
    Code.stageUse (joinAnswers (mBits st) aBits) s (reqCode1 r) x
  let u2 := maxBelow (R + 1) fun x ↦
    Code.stageUse (joinAnswers (nBits st) aBits) s (reqCode2 r) x
  decide (mBnd < s) && decide (nBnd < s) &&
    allBelow (R + 1) (fun x ↦ agreesAtBoth aBits (mBits st) (nBits st) r s x) &&
    allBelow (max u1 mBnd) (fun z ↦
      (mBits st).testBit z || decide (z < m0) || decide (σM ≤ rState aBits r s z)) &&
    allBelow (max u2 nBnd) (fun z ↦
      (nBits st).testBit z || decide (z < n0) || decide (σN ≤ rState aBits r s z))

/-- Definitional unfolding of `certifiesBranch`. -/
theorem certifiesBranch_def (aBits : ℕ) (st : MachineState) (s : ℕ) (α : List ℕ) (q : ℕ) :
    certifiesBranch aBits st s α q =
      (let r := α.length
      let R := assocGet (records st) (α ++ [q])
      let i0 := max r (tInit (pastPaths st) α)
      let m0 := marker (mBits st) i0
      let n0 := marker (nBits st) i0
      let mBnd := marker (mBits st) (i0 + R + 1)
      let nBnd := marker (nBits st) (i0 + R + 1)
      let σM := decodeSigmaM r q
      let σN := decodeSigmaN r q
      let u1 := maxBelow (R + 1) fun x ↦
        Code.stageUse (joinAnswers (mBits st) aBits) s (reqCode1 r) x
      let u2 := maxBelow (R + 1) fun x ↦
        Code.stageUse (joinAnswers (nBits st) aBits) s (reqCode2 r) x
      decide (mBnd < s) && decide (nBnd < s) &&
        allBelow (R + 1) (fun x ↦ agreesAtBoth aBits (mBits st) (nBits st) r s x) &&
        allBelow (max u1 mBnd) (fun z ↦
          (mBits st).testBit z || decide (z < m0) || decide (σM ≤ rState aBits r s z)) &&
        allBelow (max u2 nBnd) (fun z ↦
          (nBits st).testBit z || decide (z < n0) || decide (σN ≤ rState aBits r s z))) := rfl

/-- Stage outcome at node `α`: least certified branch `q < 2 ^ r * 2 ^ r`, or `2 ^ r * 2 ^ r`. -/
def outcome (aBits : ℕ) (st : MachineState) (s : ℕ) (α : List ℕ) : ℕ :=
  let B := 2 ^ α.length * 2 ^ α.length
  firstTrue B (certifiesBranch aBits st s α)

/-- Definitional unfolding of `outcome`. -/
theorem outcome_def (aBits : ℕ) (st : MachineState) (s : ℕ) (α : List ℕ) :
    outcome aBits st s α =
      firstTrue (2 ^ α.length * 2 ^ α.length) (certifiesBranch aBits st s α) := rfl

/-- `outcome` at `α` is bounded by `2 ^ α.length * 2 ^ α.length`. -/
theorem outcome_le (aBits : ℕ) (st : MachineState) (s : ℕ) (α : List ℕ) :
    outcome aBits st s α ≤ 2 ^ α.length * 2 ^ α.length :=
  firstTrue_le _ _

/-- Prepend incremented visit counts for all nonempty prefixes `δ.take (m + 1)` (`m < s`). -/
def bumpPrefixes (δ : List ℕ) : ℕ → List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | 0, recs => recs
  | m + 1, recs =>
    let cur := bumpPrefixes δ m recs
    let β := δ.take (m + 1)
    (β, assocGet cur β + 1) :: cur

/-- Remove records for all nodes strictly to the right of `δ`. -/
def resetRight (δ : List ℕ) (recs : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  recs.filter fun p ↦ !decide (StrictLeftOf δ p.1)

theorem assocGet_bumpPrefixes (δ : List ℕ) {s : ℕ} (hδ : δ.length = s)
    (recs : List (List ℕ × ℕ)) :
    ∀ m ≤ s, ∀ β : List ℕ,
      assocGet (bumpPrefixes δ m recs) β =
        if β ≠ [] ∧ β.length ≤ m ∧ β <+: δ then assocGet recs β + 1 else assocGet recs β := by
  intro m hm β
  induction m with
  | zero =>
    dsimp only [bumpPrefixes]
    have hfalse : ¬ (β ≠ [] ∧ β.length ≤ 0 ∧ β <+: δ) := by
      rintro ⟨hne, h0, _⟩
      exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0))
    rw [ite_eq_right hfalse]
  | succ m ih =>
    have hm' : m ≤ s := Nat.le_of_succ_le hm
    dsimp only [bumpPrefixes, assocGet]
    have hlen_take : (δ.take (m + 1)).length = m + 1 := by
      rw [List.length_take, hδ]
      exact Nat.min_eq_left hm
    by_cases heq : δ.take (m + 1) = β
    · rw [ite_eq_left heq]
      have hlenβ : β.length = m + 1 := heq ▸ hlen_take
      have hnot_m : ¬ (β ≠ [] ∧ β.length ≤ m ∧ β <+: δ) := by omega
      have hyes : β ≠ [] ∧ β.length ≤ m + 1 ∧ β <+: δ := by
        refine ⟨?_, by omega, ?_⟩
        · intro hnil
          simp [hnil] at hlenβ
        · rw [← heq]
          exact List.take_prefix (m + 1) δ
      rw [heq, ih hm', ite_eq_right hnot_m, ite_eq_left hyes]
    · rw [ite_eq_right heq, ih hm']
      congr 1
      apply propext
      constructor
      · rintro ⟨hne, hle, hpref⟩
        exact ⟨hne, Nat.le_succ_of_le hle, hpref⟩
      · rintro ⟨hne, hle, hpref⟩
        refine ⟨hne, ?_, hpref⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | hlen_eq
        · exact Nat.lt_succ_iff.mp hlt
        · exfalso
          apply heq
          rcases hpref with ⟨ξ, rfl⟩
          rw [List.take_left' hlen_eq]

/-- Least target marker index `j < s` (`j > k`, `marker bits j < s`) strictly increasing the
`(e + 1)`-state of `marker bits k`, or `s` if none exists. -/
def findTargetJ (aBits bits s k e : ℕ) : ℕ :=
  firstTrue s fun j ↦
    decide (k < j) && decide (marker bits j < s) &&
      decide (rState aBits (e + 1) s (marker bits k) < rState aBits (e + 1) s (marker bits j))

/-- Least requirement index `e ≤ k` eligible to promote `marker bits k` at stage `s`, or `k + 1`
if none exists. -/
def findPromoE (aBits : ℕ) (paths : List (List ℕ)) (δ : List ℕ) (bits s k : ℕ) : ℕ :=
  firstTrue (k + 1) fun e ↦
    decide (e < s) && decide (tInit paths (δ.take (e + 1)) ≤ marker bits k) &&
      decide (findTargetJ aBits bits s k e < s)

/-- Definitional unfolding of `findPromoE`. -/
theorem findPromoE_def (aBits : ℕ) (paths : List (List ℕ)) (δ : List ℕ) (bits s k : ℕ) :
    findPromoE aBits paths δ bits s k =
      firstTrue (k + 1) fun e ↦
        decide (e < s) && decide (tInit paths (δ.take (e + 1)) ≤ marker bits k) &&
          decide (findTargetJ aBits bits s k e < s) := rfl

/-- Least marker index `k < s` eligible for promotion on `M` or `N` at stage `s`, or `s` if none
exists. -/
def findPromoK (aBits : ℕ) (st : MachineState) (s : ℕ) (δ : List ℕ) : ℕ :=
  firstTrue s fun k ↦
    decide (findPromoE aBits (pastPaths st) δ (mBits st) s k ≤ k) ||
      decide (findPromoE aBits (pastPaths st) δ (nBits st) s k ≤ k)

/-- Accessible stage path of length `s` from `st` and `aBits`. -/
def accPathOf (aBits : ℕ) (st : MachineState) (s : ℕ) : List ℕ :=
  accessiblePath (fun _ α ↦ outcome aBits st s α) s

/-- Single-stage transition of Lachlan's priority-tree machine. -/
def step (aBits : ℕ) (st : MachineState) (s : ℕ) : MachineState :=
  let δ := accPathOf aBits st s
  let recs' := resetRight δ (bumpPrefixes δ s (records st))
  let paths' := pastPaths st ++ [δ]
  let k := findPromoK aBits st s δ
  if k < s then
    let eM := findPromoE aBits (pastPaths st) δ (mBits st) s k
    if eM ≤ k then
      let jM := findTargetJ aBits (mBits st) s k eM
      let m' := dumpRange (mBits st) (marker (mBits st) k) (marker (mBits st) jM)
      (m', nBits st, recs', paths')
    else
      let eN := findPromoE aBits (pastPaths st) δ (nBits st) s k
      let jN := findTargetJ aBits (nBits st) s k eN
      let n' := dumpRange (nBits st) (marker (nBits st) k) (marker (nBits st) jN)
      (mBits st, n', recs', paths')
  else
    (mBits st, nBits st, recs', paths')

/-- Definitional unfolding of `step`. -/
theorem step_def (aBits : ℕ) (st : MachineState) (s : ℕ) :
    step aBits st s =
      (let δ := accPathOf aBits st s
      let recs' := resetRight δ (bumpPrefixes δ s (records st))
      let paths' := pastPaths st ++ [δ]
      let k := findPromoK aBits st s δ
      if k < s then
        let eM := findPromoE aBits (pastPaths st) δ (mBits st) s k
        if eM ≤ k then
          let jM := findTargetJ aBits (mBits st) s k eM
          let m' := dumpRange (mBits st) (marker (mBits st) k) (marker (mBits st) jM)
          (m', nBits st, recs', paths')
        else
          let eN := findPromoE aBits (pastPaths st) δ (nBits st) s k
          let jN := findTargetJ aBits (nBits st) s k eN
          let n' := dumpRange (nBits st) (marker (nBits st) k) (marker (nBits st) jN)
          (mBits st, n', recs', paths')
      else
        (mBits st, nBits st, recs', paths')) := rfl

/-- Full `A`-computable stage trajectory `state A : ℕ → MachineState`. -/
noncomputable def state (A : Set ℕ) : ℕ → MachineState
  | 0 => initState
  | s + 1 => step (aMask A s) (state A s) s

/-- Initial machine state at stage `0`. -/
@[simp] theorem state_zero (A : Set ℕ) : state A 0 = initState := rfl

/-- Stage-successor recurrence for `state A`. -/
theorem state_succ (A : Set ℕ) (s : ℕ) :
    state A (s + 1) = step (aMask A s) (state A s) s := rfl

/-- Stage outcome rule of `state A`. -/
noncomputable def stageOutcome (A : Set ℕ) (s : ℕ) (α : List ℕ) : ℕ :=
  outcome (aMask A s) (state A s) s α

/-- Definitional unfolding of `stageOutcome`. -/
theorem stageOutcome_def (A : Set ℕ) (s : ℕ) (α : List ℕ) :
    stageOutcome A s α = outcome (aMask A s) (state A s) s α := rfl

/-- Stage-`s` accessible path of `state A`. -/
noncomputable def accPath (A : Set ℕ) (s : ℕ) : List ℕ :=
  accessiblePath (stageOutcome A) s

/-- Definitional unfolding of `accPath`. -/
theorem accPath_def (A : Set ℕ) (s : ℕ) :
    accPath A s = accessiblePath (stageOutcome A) s := rfl

theorem accPathOf_state_eq (A : Set ℕ) (s : ℕ) :
    accPathOf (aMask A s) (state A s) s = accPath A s := by
  simp only [accPathOf, accPath, accessiblePath_def]
  suffices h : ∀ n, accessiblePrefix (fun _ α ↦ outcome (aMask A s) (state A s) s α) s n =
      accessiblePrefix (stageOutcome A) s n from h s
  intro n
  induction n with
  | zero => simp [accessiblePrefix_zero]
  | succ n ih => simp [accessiblePrefix_succ, stageOutcome, ih]

theorem pastPaths_state_succ (A : Set ℕ) (s : ℕ) :
    pastPaths (state A (s + 1)) = pastPaths (state A s) ++ [accPath A s] := by
  rw [← accPathOf_state_eq]
  dsimp only [state, step]
  split_ifs
  · rfl
  · rfl
  · rfl

theorem length_pastPaths_state (A : Set ℕ) (s : ℕ) :
    (pastPaths (state A s)).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pastPaths_state_succ, List.length_append, List.length_singleton, ih]

/-- Stepwise evolution of `tInit` along `state A`. -/
theorem tInit_state_succ (A : Set ℕ) (s : ℕ) (α : List ℕ) :
    tInit (pastPaths (state A (s + 1))) α =
      if StrictLeftOf (accPath A s) α then s + 1 else tInit (pastPaths (state A s)) α := by
  rw [pastPaths_state_succ, tInit_concat, length_pastPaths_state]

/-- Exact one-step evolution of `assocGet (records (state A s)) β` for every nonempty node `β`. -/
theorem assocGet_records_state_succ (A : Set ℕ) (s : ℕ) {β : List ℕ} (hβ : β ≠ []) :
    assocGet (records (state A (s + 1))) β =
      if StrictLeftOf (accPath A s) β then 0
      else if β <+: accPath A s then assocGet (records (state A s)) β + 1
      else assocGet (records (state A s)) β := by
  have hrec_eq : records (state A (s + 1)) =
      resetRight (accPath A s) (bumpPrefixes (accPath A s) s (records (state A s))) := by
    rw [← accPathOf_state_eq]
    dsimp only [state, step]
    split_ifs
    · rfl
    · rfl
    · rfl
  rw [hrec_eq]
  have hlen : (accPath A s).length = s := length_accessiblePath (stageOutcome A) s
  by_cases hl : StrictLeftOf (accPath A s) β
  · rw [ite_eq_left hl, resetRight]
    have hqf : (!decide (StrictLeftOf (accPath A s) β)) = false := by
      rw [decide_eq_true hl]
      rfl
    exact assocGet_filter_of_false _ (fun γ ↦ !decide (StrictLeftOf (accPath A s) γ)) β hqf
  · rw [ite_eq_right hl, resetRight]
    have hqt : (!decide (StrictLeftOf (accPath A s) β)) = true := by
      rw [decide_eq_false hl]
      rfl
    rw [assocGet_filter_of_true _ (fun γ ↦ !decide (StrictLeftOf (accPath A s) γ)) β hqt]
    rw [assocGet_bumpPrefixes (accPath A s) hlen _ s le_rfl β]
    by_cases hp : β <+: accPath A s
    · have hblen : β.length ≤ s := hlen ▸ hp.length_le
      rw [ite_eq_left ⟨hβ, hblen, hp⟩, ite_eq_left hp]
    · have hnot : ¬ (β ≠ [] ∧ β.length ≤ s ∧ β <+: accPath A s) := fun h ↦ hp h.2.2
      rw [ite_eq_right hnot, ite_eq_right hp]

/-- Monotonicity of `mBits (state A s)` bit-by-bit in `s`. -/
theorem testBit_mBits_mono {A : Set ℕ} {s₁ s₂ z : ℕ} (hs : s₁ ≤ s₂)
    (h : (mBits (state A s₁)).testBit z = true) :
    (mBits (state A s₂)).testBit z = true := by
  induction s₂, hs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    dsimp only [state, step]
    split_ifs
    · dsimp only [mBits] at ih ⊢
      rw [testBit_dumpRange, ih, Bool.true_or]
    · exact ih
    · exact ih

/-- Monotonicity of `nBits (state A s)` bit-by-bit in `s`. -/
theorem testBit_nBits_mono {A : Set ℕ} {s₁ s₂ z : ℕ} (hs : s₁ ≤ s₂)
    (h : (nBits (state A s₁)).testBit z = true) :
    (nBits (state A s₂)).testBit z = true := by
  induction s₂, hs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    dsimp only [state, step]
    split_ifs
    · exact ih
    · dsimp only [nBits] at ih ⊢
      rw [testBit_dumpRange, ih, Bool.true_or]
    · exact ih

/-- First constructed `A`-c.e. set `M = ⋃_s M_s`. -/
def mSet (A : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ s : ℕ, (mBits (state A s)).testBit x = true}

/-- Second constructed `A`-c.e. set `N = ⋃_s N_s`. -/
def nSet (A : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ s : ℕ, (nBits (state A s)).testBit x = true}

/-! ### Primitive recursiveness of `step` and `A`-computability of `state A` -/

section Effectivity

open Primrec

private theorem strictLeftOf_nat_iff {α β : List ℕ} :
    StrictLeftOf α β ↔
      ∃ k ∈ List.range (min α.length β.length),
        α.take k = β.take k ∧ α.getD k 0 < β.getD k 0 := by
  induction α generalizing β with
  | nil => simp
  | cons a α ih =>
    cases β with
    | nil => simp
    | cons b β =>
      rw [cons_strictLeftOf_cons_iff]
      simp only [List.length_cons, List.mem_range]
      constructor
      · rintro (hab | ⟨rfl, hleft⟩)
        · exact ⟨0, lt_min (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), rfl, hab⟩
        · obtain ⟨k, hk, htake, hlt⟩ := ih.mp hleft
          have hk' : k < min α.length β.length := List.mem_range.mp hk
          refine ⟨k + 1, lt_min
            (Nat.succ_lt_succ (lt_of_lt_of_le hk' (min_le_left _ _)))
            (Nat.succ_lt_succ (lt_of_lt_of_le hk' (min_le_right _ _))),
            by simp [htake], hlt⟩
      · rintro ⟨k, hk, htake, hlt⟩
        cases k with
        | zero => exact Or.inl hlt
        | succ k =>
          have hab : a = b := by
            have hh := congrArg List.head? htake
            simpa using hh
          subst hab
          refine Or.inr ⟨rfl, ih.mpr ⟨k, List.mem_range.mpr ?_, ?_, hlt⟩⟩
          · exact lt_min (Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hk (min_le_left _ _)))
              (Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hk (min_le_right _ _)))
          · simpa using congrArg List.tail htake

private theorem primrec₂_listGetD_nat : Primrec₂ fun (l : List ℕ) (k : ℕ) ↦ l.getD k 0 :=
  (option_getD.comp list_getElem? (const 0)).to₂.of_eq fun l k ↦ by simp [List.getD]

private theorem primrecRel_strictLeftOf_nat : PrimrecRel (StrictLeftOf (Λ := ℕ)) := by
  have hR : PrimrecRel fun (k : ℕ) (p : List ℕ × List ℕ) ↦
      p.1.take k = p.2.take k ∧ p.1.getD k 0 < p.2.getD k 0 :=
    (Primrec.eq.comp (list_take.comp fst (fst.comp snd))
      (list_take.comp fst (snd.comp snd))).and
      (Primrec.nat_lt.comp (primrec₂_listGetD_nat.comp (fst.comp snd) fst)
        (primrec₂_listGetD_nat.comp (snd.comp snd) fst))
  have hmin : Primrec fun p : List ℕ × List ℕ ↦ min p.1.length p.2.length :=
    (Primrec.ite (Primrec.nat_le.comp (list_length.comp fst) (list_length.comp snd))
      (list_length.comp fst) (list_length.comp snd)).of_eq fun p ↦ by
      by_cases h : p.1.length ≤ p.2.length
      · simp [h]
      · simp [h, Nat.le_of_not_ge h]
  exact (hR.exists_mem_list.comp (list_range.comp hmin) Primrec.id).of_eq fun _ ↦
    strictLeftOf_nat_iff.symm

/-- Association-list lookup `assocGet` is primitive recursive. -/
theorem primrec₂_assocGet : Primrec₂ assocGet := by
  have hstep : Primrec₂ fun (p : List (List ℕ × ℕ) × List ℕ) (q : (List ℕ × ℕ) × ℕ) ↦
      if q.1.1 = p.2 then q.1.2 else q.2 :=
    (Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (snd.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact (list_foldr fst (const 0) hstep).to₂.of_eq fun l α ↦ by
    induction l with
    | nil => rfl
    | cons p l ih => simp [assocGet, ih]

private theorem primrec₂_tInit : Primrec₂ tInit := by
  have hstep : Primrec₂ fun (p : List (List ℕ) × List ℕ) (q : ℕ × ℕ) ↦
      match p.1[q.1]? with
      | some δ => if StrictLeftOf δ p.2 then q.1 + 1 else q.2
      | none => q.2 := by
    let R := (List (List ℕ) × List ℕ) × (ℕ × ℕ)
    have hp1 : Primrec fun x : R ↦ x.1.1 := fst.comp fst
    have hq1 : Primrec fun x : R ↦ x.2.1 := fst.comp snd
    have hq2 : Primrec fun x : R ↦ x.2.2 := snd.comp snd
    have hget := list_getElem?.comp hp1 hq1
    let S := R × List ℕ
    have hs_α : Primrec fun y : S ↦ y.1.1.2 := snd.comp (fst.comp fst)
    have hs_q1 : Primrec fun y : S ↦ y.1.2.1 := fst.comp (snd.comp fst)
    have hs_q2 : Primrec fun y : S ↦ y.1.2.2 := snd.comp (snd.comp fst)
    have hs_δ : Primrec fun y : S ↦ y.2 := snd
    have hsome := Primrec.ite
      (primrecRel_strictLeftOf_nat.comp hs_δ hs_α) (succ.comp hs_q1) hs_q2
    exact (option_casesOn hget hq2 hsome.to₂).to₂.of_eq fun p q ↦ by
      cases p.1[q.1]?
      · rfl
      · rfl
  exact (nat_rec' (list_length.comp fst) (const 0) hstep).to₂.of_eq fun paths α ↦ by
    dsimp only [tInit]
    induction paths.length with
    | zero => rfl
    | succ t ih => simp [tInitAux, ih]

private theorem primrec_agreesAtBoth :
    Primrec fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      agreesAtBoth p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 := by
  let P := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
  have ha : Primrec fun p : P ↦ p.1.1 := fst.comp fst
  have hm : Primrec fun p : P ↦ p.1.2.1 := fst.comp (snd.comp fst)
  have hn : Primrec fun p : P ↦ p.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hr : Primrec fun p : P ↦ p.1.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have hs : Primrec fun p : P ↦ p.1.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have hc1 := (Primrec.ofNat Code).comp (fst.comp (Primrec.unpair.comp hr))
  have hc2 := (Primrec.ofNat Code).comp (snd.comp (Primrec.unpair.comp hr))
  have hev1 := (Code.primrec_evaln primrec_joinAnswers).comp
    ((hm.pair ha).pair (hs.pair (hc1.pair snd)))
  have hev2 := (Code.primrec_evaln primrec_joinAnswers).comp
    ((hn.pair ha).pair (hs.pair (hc2.pair snd)))
  have hout := option_casesOn hev1 (const false)
    (option_casesOn (hev2.comp fst) (const false)
      (Primrec.eq.comp (Code.Halt.primrec_output.comp (snd.comp fst))
        (Code.Halt.primrec_output.comp snd)).decide.to₂).to₂
  exact hout.of_eq fun p ↦ by
    dsimp only [agreesAtBoth, reqCode1, reqCode2]
    cases Code.evaln (joinAnswers p.1.2.1 p.1.1) p.1.2.2.2.2 (ofNat Code p.1.2.2.2.1.unpair.1) p.2
    · rfl
    · cases Code.evaln (joinAnswers p.1.2.2.1 p.1.1) p.1.2.2.2.2
          (ofNat Code p.1.2.2.2.1.unpair.2) p.2
      · rfl
      · rfl

private theorem primrec_certifiesBranch :
    Primrec₂ fun (p : (ℕ × MachineState × ℕ) × List ℕ) (q : ℕ) ↦
      certifiesBranch p.1.1 p.1.2.1 p.1.2.2 p.2 q := by
  let Q := ((ℕ × MachineState × ℕ) × List ℕ) × ℕ
  have ha : Primrec fun x : Q ↦ x.1.1.1 := fst.comp (fst.comp fst)
  have hst : Primrec fun x : Q ↦ x.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Primrec fun x : Q ↦ x.1.1.2.2 := snd.comp (snd.comp (fst.comp fst))
  have hα : Primrec fun x : Q ↦ x.1.2 := snd.comp fst
  have hq : Primrec fun x : Q ↦ x.2 := snd
  have hmB : Primrec fun x : Q ↦ mBits (x.1.1.2.1) := fst.comp hst
  have hnB : Primrec fun x : Q ↦ nBits (x.1.1.2.1) := fst.comp (snd.comp hst)
  have hrecs : Primrec fun x : Q ↦ records (x.1.1.2.1) := fst.comp (snd.comp (snd.comp hst))
  have hpaths : Primrec fun x : Q ↦ pastPaths (x.1.1.2.1) := snd.comp (snd.comp (snd.comp hst))
  have hr := list_length.comp hα
  have hR := primrec₂_assocGet.comp hrecs (list_concat.comp hα hq)
  have hi0 := nat_max.comp hr (primrec₂_tInit.comp hpaths hα)
  have hm0 := primrec₂_marker.comp hmB hi0
  have hn0 := primrec₂_marker.comp hnB hi0
  have hiR := succ.comp (nat_add.comp hi0 hR)
  have hmBnd := primrec₂_marker.comp hmB hiR
  have hnBnd := primrec₂_marker.comp hnB hiR
  have hpow := nat_pow.comp (const 2) hr
  have hσM := nat_sub.comp (nat_sub.comp hpow (const 1)) (nat_div.comp hq hpow)
  have hσN := nat_sub.comp (nat_sub.comp hpow (const 1)) (nat_mod.comp hq hpow)
  have hc1 := (Primrec.ofNat Code).comp (fst.comp (Primrec.unpair.comp hr))
  have hc2 := (Primrec.ofNat Code).comp (snd.comp (Primrec.unpair.comp hr))
  have hu1 := primrec_maxBelow (succ.comp hR)
    ((Code.primrec_stageUse primrec_joinAnswers).comp
      (((hmB.comp fst).pair (ha.comp fst)).pair
        ((hs.comp fst).pair ((hc1.comp fst).pair snd)))).to₂
  have hu2 := primrec_maxBelow (succ.comp hR)
    ((Code.primrec_stageUse primrec_joinAnswers).comp
      (((hnB.comp fst).pair (ha.comp fst)).pair
        ((hs.comp fst).pair ((hc2.comp fst).pair snd)))).to₂
  have hagr := primrec_allBelow (succ.comp hR)
    (primrec_agreesAtBoth.comp
      (((ha.comp fst).pair ((hmB.comp fst).pair ((hnB.comp fst).pair
        ((hr.comp fst).pair (hs.comp fst))))).pair snd)).to₂
  have hunifM := primrec_allBelow (nat_max.comp hu1 hmBnd)
    ((dom_bool₂ (· || ·)).comp
      ((dom_bool₂ (· || ·)).comp
        (nat_testBit.comp (hmB.comp fst) snd)
        (Primrec.nat_lt.comp snd (hm0.comp fst)).decide)
      (Primrec.nat_le.comp (hσM.comp fst)
        (primrec_rState.comp ((ha.comp fst).pair ((hr.comp fst).pair
          ((hs.comp fst).pair snd))))).decide).to₂
  have hunifN := primrec_allBelow (nat_max.comp hu2 hnBnd)
    ((dom_bool₂ (· || ·)).comp
      ((dom_bool₂ (· || ·)).comp
        (nat_testBit.comp (hnB.comp fst) snd)
        (Primrec.nat_lt.comp snd (hn0.comp fst)).decide)
      (Primrec.nat_le.comp (hσN.comp fst)
        (primrec_rState.comp ((ha.comp fst).pair ((hr.comp fst).pair
          ((hs.comp fst).pair snd))))).decide).to₂
  have hbnd := (dom_bool₂ (· && ·)).comp
    (Primrec.nat_lt.comp hmBnd hs).decide (Primrec.nat_lt.comp hnBnd hs).decide
  exact ((dom_bool₂ (· && ·)).comp
    ((dom_bool₂ (· && ·)).comp ((dom_bool₂ (· && ·)).comp hbnd hagr) hunifM)
    hunifN).to₂.of_eq fun _ _ ↦ rfl

private theorem primrec_outcome :
    Primrec fun p : (ℕ × MachineState × ℕ) × List ℕ ↦
      outcome p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hpow : Primrec fun p : (ℕ × MachineState × ℕ) × List ℕ ↦ 2 ^ p.2.length :=
    nat_pow.comp (const 2) (list_length.comp snd)
  exact (primrec_firstTrue (nat_mul.comp hpow hpow) primrec_certifiesBranch).of_eq fun _ ↦ rfl

/-- Accessible path computation `accPathOf` is primitive recursive. -/
theorem primrec_accPathOf :
    Primrec fun p : ℕ × MachineState × ℕ ↦ accPathOf p.1 p.2.1 p.2.2 := by
  have hstep : Primrec₂ fun (q : (ℕ × MachineState × ℕ) × ℕ) (r : ℕ × List ℕ) ↦
      r.2 ++ [outcome q.1.1 q.1.2.1 q.1.2.2 r.2] :=
    (list_concat.comp (snd.comp snd)
      (primrec_outcome.comp ((fst.comp fst).pair (snd.comp snd)))).to₂
  have hrec : Primrec fun q : (ℕ × MachineState × ℕ) × ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) []
        (fun _ l ↦ l ++ [outcome q.1.1 q.1.2.1 q.1.2.2 l]) q.2 :=
    (nat_rec' snd (const ([] : List ℕ)) hstep).of_eq fun _ ↦ rfl
  refine (hrec.comp (Primrec.id.pair (snd.comp snd))).of_eq fun p ↦ ?_
  dsimp only [id_eq, accPathOf]
  rw [accessiblePath_def]
  suffices h : ∀ n, Nat.rec (motive := fun _ ↦ List ℕ) []
      (fun _ l ↦ l ++ [outcome p.1 p.2.1 p.2.2 l]) n =
      accessiblePrefix (fun _ α ↦ outcome p.1 p.2.1 p.2.2 α) p.2.2 n from h p.2.2
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [accessiblePrefix_succ, ih]

private theorem primrec_bumpPrefixes :
    Primrec fun p : List ℕ × ℕ × List (List ℕ × ℕ) ↦ bumpPrefixes p.1 p.2.1 p.2.2 := by
  have hstep : Primrec₂ fun (p : List ℕ × ℕ × List (List ℕ × ℕ))
      (q : ℕ × List (List ℕ × ℕ)) ↦
      (p.1.take (q.1 + 1), assocGet q.2 (p.1.take (q.1 + 1)) + 1) :: q.2 := by
    let R := (List ℕ × ℕ × List (List ℕ × ℕ)) × (ℕ × List (List ℕ × ℕ))
    have hp1 : Primrec fun x : R ↦ x.1.1 := fst.comp fst
    have hq1 : Primrec fun x : R ↦ x.2.1 := fst.comp snd
    have hq2 : Primrec fun x : R ↦ x.2.2 := snd.comp snd
    have hβ := list_take.comp (succ.comp hq1) hp1
    have hval := succ.comp (primrec₂_assocGet.comp hq2 hβ)
    exact (list_cons.comp (hβ.pair hval) hq2).to₂
  exact (nat_rec' (fst.comp snd) (snd.comp snd) hstep).of_eq fun p ↦ by
    induction p.2.1 with
    | zero => rfl
    | succ m ih => simp [bumpPrefixes, ih]

private theorem primrec₂_resetRight : Primrec₂ resetRight := by
  have hR : PrimrecRel fun (e : List ℕ × ℕ) (δ : List ℕ) ↦ ¬ StrictLeftOf δ e.1 :=
    (primrecRel_strictLeftOf_nat.comp snd (fst.comp fst)).not
  exact (hR.listFilter.comp snd fst).to₂.of_eq fun δ recs ↦ by simp [resetRight]

private theorem primrec_findTargetJ :
    Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      findTargetJ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  let P := ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ
  have ha : Primrec fun x : P ↦ x.1.1.1 := fst.comp (fst.comp fst)
  have hb : Primrec fun x : P ↦ x.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Primrec fun x : P ↦ x.1.1.2.2.1 := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have hk : Primrec fun x : P ↦ x.1.1.2.2.2 := snd.comp (snd.comp (snd.comp (fst.comp fst)))
  have he : Primrec fun x : P ↦ x.1.2 := snd.comp fst
  have hj : Primrec fun x : P ↦ x.2 := snd
  have hmk := primrec₂_marker.comp hb hk
  have hmj := primrec₂_marker.comp hb hj
  have hrk := primrec_rState.comp (ha.pair ((succ.comp he).pair (hs.pair hmk)))
  have hrj := primrec_rState.comp (ha.pair ((succ.comp he).pair (hs.pair hmj)))
  have htest := (dom_bool₂ (· && ·)).comp
    ((dom_bool₂ (· && ·)).comp (Primrec.nat_lt.comp hk hj).decide
      (Primrec.nat_lt.comp hmj hs).decide)
    (Primrec.nat_lt.comp hrk hrj).decide
  exact (primrec_firstTrue (fst.comp (snd.comp (snd.comp fst))) htest.to₂).of_eq fun _ ↦ rfl

private theorem primrec_findPromoE :
    Primrec fun p : (ℕ × List (List ℕ) × List ℕ × ℕ × ℕ) × ℕ ↦
      findPromoE p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 := by
  let P := ((ℕ × List (List ℕ) × List ℕ × ℕ × ℕ) × ℕ) × ℕ
  have ha : Primrec fun x : P ↦ x.1.1.1 := fst.comp (fst.comp fst)
  have hpth : Primrec fun x : P ↦ x.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hδ : Primrec fun x : P ↦ x.1.1.2.2.1 := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have hb : Primrec fun x : P ↦ x.1.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have hs : Primrec fun x : P ↦ x.1.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have hk : Primrec fun x : P ↦ x.1.2 := snd.comp fst
  have he : Primrec fun x : P ↦ x.2 := snd
  have hti := primrec₂_tInit.comp hpth (list_take.comp (succ.comp he) hδ)
  have hmk := primrec₂_marker.comp hb hk
  have hj := primrec_findTargetJ.comp ((ha.pair (hb.pair (hs.pair hk))).pair he)
  have htest := (dom_bool₂ (· && ·)).comp
    ((dom_bool₂ (· && ·)).comp (Primrec.nat_lt.comp he hs).decide
      (Primrec.nat_le.comp hti hmk).decide)
    (Primrec.nat_lt.comp hj hs).decide
  exact (primrec_firstTrue (succ.comp snd) htest.to₂).of_eq fun _ ↦ rfl

private theorem primrec_findPromoK :
    Primrec fun p : (ℕ × MachineState × ℕ) × List ℕ ↦
      findPromoK p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let P := ((ℕ × MachineState × ℕ) × List ℕ) × ℕ
  have ha : Primrec fun x : P ↦ x.1.1.1 := fst.comp (fst.comp fst)
  have hst : Primrec fun x : P ↦ x.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Primrec fun x : P ↦ x.1.1.2.2 := snd.comp (snd.comp (fst.comp fst))
  have hδ : Primrec fun x : P ↦ x.1.2 := snd.comp fst
  have hk : Primrec fun x : P ↦ x.2 := snd
  have hmB := fst.comp hst
  have hnB := fst.comp (snd.comp hst)
  have hpth := snd.comp (snd.comp (snd.comp hst))
  have heM := primrec_findPromoE.comp
    ((ha.pair (hpth.pair (hδ.pair (hmB.pair hs)))).pair hk)
  have heN := primrec_findPromoE.comp
    ((ha.pair (hpth.pair (hδ.pair (hnB.pair hs)))).pair hk)
  have htest := (dom_bool₂ (· || ·)).comp
    (Primrec.nat_le.comp heM hk).decide (Primrec.nat_le.comp heN hk).decide
  exact (primrec_firstTrue (snd.comp (snd.comp fst)) htest.to₂).of_eq fun _ ↦ rfl

/-- The single-stage transition `step` is primitive recursive. -/
theorem primrec_step :
    Primrec fun p : ℕ × MachineState × ℕ ↦ step p.1 p.2.1 p.2.2 := by
  let P := ℕ × MachineState × ℕ
  have ha : Primrec fun p : P ↦ p.1 := fst
  have hst : Primrec fun p : P ↦ p.2.1 := fst.comp snd
  have hs : Primrec fun p : P ↦ p.2.2 := snd.comp snd
  have hmB := fst.comp hst
  have hnB := fst.comp (snd.comp hst)
  have hrecs := fst.comp (snd.comp (snd.comp hst))
  have hpth := snd.comp (snd.comp (snd.comp hst))
  have hδ := primrec_accPathOf
  have hrecs' := primrec₂_resetRight.comp hδ
    (primrec_bumpPrefixes.comp (hδ.pair (hs.pair hrecs)))
  have hpth' := list_concat.comp hpth hδ
  have hk := primrec_findPromoK.comp (Primrec.id.pair hδ)
  have heM := primrec_findPromoE.comp
    ((ha.pair (hpth.pair (hδ.pair (hmB.pair hs)))).pair hk)
  have heN := primrec_findPromoE.comp
    ((ha.pair (hpth.pair (hδ.pair (hnB.pair hs)))).pair hk)
  have hjM := primrec_findTargetJ.comp ((ha.pair (hmB.pair (hs.pair hk))).pair heM)
  have hjN := primrec_findTargetJ.comp ((ha.pair (hnB.pair (hs.pair hk))).pair heN)
  have hm' := primrec_dumpRange.comp
    (hmB.pair ((primrec₂_marker.comp hmB hk).pair (primrec₂_marker.comp hmB hjM)))
  have hn' := primrec_dumpRange.comp
    (hnB.pair ((primrec₂_marker.comp hnB hk).pair (primrec₂_marker.comp hnB hjN)))
  have htail := hrecs'.pair hpth'
  have hbrM := hm'.pair (hnB.pair htail)
  have hbrN := hmB.pair (hn'.pair htail)
  have hbrNone := hmB.pair (hnB.pair htail)
  exact (Primrec.ite (Primrec.nat_lt.comp hk hs)
    (Primrec.ite (Primrec.nat_le.comp heM hk) hbrM hbrN) hbrNone).of_eq fun _ ↦ rfl

/-- The full stage trajectory `state A` is computable in `{A.oracle}`. -/
theorem computableIn_state (A : Set ℕ) : ComputableIn {A.oracle} (state A) := by
  have ha := computableIn_aMask A
  have hstep : ComputableIn₂ {A.oracle} fun (_ : ℕ) (q : ℕ × MachineState) ↦
      step (aMask A q.1) q.2 q.1 :=
    RecursiveIn.of_eq (primrec_step.computableIn.comp
      ((ha.comp (ComputableIn.fst.comp ComputableIn.snd)).pair
        ((ComputableIn.snd.comp ComputableIn.snd).pair
          (ComputableIn.fst.comp ComputableIn.snd)))) fun _ ↦ rfl
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const initState) hstep) fun s ↦ ?_
  congr 1
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [state, ← ih]

/-- `mSet A` is computably enumerable relative to `A.oracle`. -/
theorem rePredIn_mSet (A : Set ℕ) : REPredIn {A.oracle} (· ∈ mSet A) := by
  have hst : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ mBits (state A p.2)) :=
    (fst.computableIn.comp (computableIn_state A)).comp ComputableIn.snd
  have hpred : ComputablePredIn {A.oracle}
      (fun p : ℕ × ℕ ↦ (mBits (state A p.2)).testBit p.1 = true) :=
    computablePredIn_iff.mpr ⟨fun p ↦ (mBits (state A p.2)).testBit p.1,
      RecursiveIn.of_eq (nat_testBit.computableIn.comp (hst.pair ComputableIn.fst)) fun _ ↦ rfl,
      fun _ ↦ Iff.rfl⟩
  exact hpred.rePredIn_exists_nat

/-- `nSet A` is computably enumerable relative to `A.oracle`. -/
theorem rePredIn_nSet (A : Set ℕ) : REPredIn {A.oracle} (· ∈ nSet A) := by
  have hst : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ nBits (state A p.2)) :=
    ((fst.comp snd).computableIn.comp (computableIn_state A)).comp ComputableIn.snd
  have hpred : ComputablePredIn {A.oracle}
      (fun p : ℕ × ℕ ↦ (nBits (state A p.2)).testBit p.1 = true) :=
    computablePredIn_iff.mpr ⟨fun p ↦ (nBits (state A p.2)).testBit p.1,
      RecursiveIn.of_eq (nat_testBit.computableIn.comp (hst.pair ComputableIn.fst)) fun _ ↦ rfl,
      fun _ ↦ Iff.rfl⟩
  exact hpred.rePredIn_exists_nat

end Effectivity

end TuringDegree.LachlanYates
