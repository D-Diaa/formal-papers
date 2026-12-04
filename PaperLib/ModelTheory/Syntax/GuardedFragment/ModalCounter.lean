/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum

/-!
# Binary Counter Gadgets and Polish Token Combinators in Modal Logic `K + U`

Constructs `E`-bit LSB-first binary counter formulas over propositional variable blocks
`base, ..., base + E - 1` in multimodal logic `K + U` (`MultiModal.Formula Bool ℕ`), proves their
exact Kripke semantics across local `R`-transitions (`box false`), and establishes deterministic
polynomial-time Polish bit-chunk compilation combinators under standard Lean axioms.

## Main definitions

* `PaperLib.GuardedFragment.modalTokens`: canonical pre-order Polish bit-chunk list of a
  `MultiModal.Formula Bool ℕ` formula.
* `PaperLib.GuardedFragment.readCounterBits`, `PaperLib.GuardedFragment.readCounterVal`: the `E`-bit
  Boolean list and LSB-first natural number `< 2 ^ E` read from a Kripke valuation at `base`.
* `PaperLib.GuardedFragment.copyVarAcrossBox`: modal formula forcing truth-value agreement of a
  propositional variable across all `box false` transitions.
* `PaperLib.GuardedFragment.counterAllFalse`, `PaperLib.GuardedFragment.counterAllTrue`,
  `PaperLib.GuardedFragment.counterEqConst`: local `E`-bit counter boundary and constant-matching
  formulas.
* `PaperLib.GuardedFragment.counterCopyBox`, `PaperLib.GuardedFragment.counterZeroBox`,
  `PaperLib.GuardedFragment.counterStepBox`: modal `box false` propagation formulas enforcing
  `val' = val`, `val' = 0`, `val' = val + 1` (`flip = false`), and `val' = val - 1` (`flip = true`).

## Main results

* `PaperLib.GuardedFragment.readCounterVal_lt_two_pow`: `readCounterVal V base E w < 2 ^ E`.
* `PaperLib.GuardedFragment.kripkeSatisfies_counterAllFalse_iff`,
  `PaperLib.GuardedFragment.kripkeSatisfies_counterAllTrue_iff`,
  `PaperLib.GuardedFragment.kripkeSatisfies_counterEqConst_iff`: exact Kripke characterizations of
  local counter tests.
* `PaperLib.GuardedFragment.kripkeSatisfies_counterCopyBox_iff`,
  `PaperLib.GuardedFragment.kripkeSatisfies_counterZeroBox_iff`,
  `PaperLib.GuardedFragment.kripkeSatisfies_counterStepBox_false_iff`,
  `PaperLib.GuardedFragment.kripkeSatisfies_counterStepBox_true_iff`: exact Kripke characterizations
  of `box false` counter transitions.
* `PaperLib.GuardedFragment.computableInPolyTime_conjList_range`,
  `PaperLib.GuardedFragment.computableInPolyTime_counterFormulas`: deterministic polynomial-time
  constructibility of Polish bit-chunk encodings for indexed conjunctions and all counter gadgets.

## References

* E. Spaan (1993), *Complexity of Modal Logics*, ILLC Dissertation Series, University of Amsterdam.
* P. Blackburn, M. de Rijke, and Y. Venema (2001), *Modal Logic*, Cambridge Tracts in Theoretical
  Computer Science, Vol. 53, Cambridge University Press, Section 6.8, Theorem 6.70.
-/

public section

namespace PaperLib.GuardedFragment

open Computability

/-! ### Section 1: Polish Token Representation and Fixed-Width Bit Arithmetic -/

/-- Canonical pre-order Polish bit-chunk representation of a `K + U` formula
`MultiModal.Formula Bool ℕ`. -/
def modalTokens : MultiModal.Formula Bool ℕ → List (List Bool)
  | .bot => [ [false, false, false] ]
  | .var p => [ [false, false, true] ++ encodeBinaryNat p]
  | .neg φ => [false, true, false] :: modalTokens φ
  | .and φ ψ => [false, true, true] :: (modalTokens φ ++ modalTokens ψ)
  | .box b φ => [true, false, b] :: modalTokens φ

/-- Flattened expansion of `modalTokens` on `MultiModal.Formula.conjList`. -/
theorem modalTokens_conjList (l : List (MultiModal.Formula Bool ℕ)) :
    modalTokens (MultiModal.Formula.conjList l) =
      (l.flatMap fun φ ↦ [false, true, true] :: modalTokens φ) ++
        [ [false, true, false], [false, false, false] ] := by
  induction l with
  | nil =>
    rfl
  | cons φ tl ih =>
    simp only [MultiModal.Formula.conjList_cons, modalTokens, ih, List.flatMap_cons,
      List.cons_append, List.append_assoc]

private theorem natOfBits_inj_of_length_eq :
    ∀ {L₁ L₂ : List Bool}, L₁.length = L₂.length → natOfBits L₁ = natOfBits L₂ → L₁ = L₂
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | b₁ :: bs₁, b₂ :: bs₂, hlen, hval => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [natOfBits_cons] at hval
    have hb : b₁ = b₂ := by
      cases b₁
      · cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval
          omega
      · cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval
          omega
        · rfl
    subst hb
    have hbs : natOfBits bs₁ = natOfBits bs₂ := by
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hval
        omega
      · simp only [↓reduceIte] at hval
        omega
    exact congrArg (b₁ :: ·) (natOfBits_inj_of_length_eq hlen hbs)

private theorem natOfBits_replicate_true (E : ℕ) :
    natOfBits (List.replicate E true) + 1 = 2 ^ E := by
  induction E with
  | zero =>
    rfl
  | succ E ih =>
    simp only [List.replicate_succ, natOfBits_cons, ↓reduceIte, pow_succ']
    omega

private theorem natOfBits_map_not (L : List Bool) :
    natOfBits (L.map (!·)) + natOfBits L + 1 = 2 ^ L.length := by
  induction L with
  | nil =>
    rfl
  | cons b bs ih =>
    simp only [List.map_cons, natOfBits_cons, List.length_cons, pow_succ']
    cases b
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem list_getD_eq_testBit_natOfBits :
    ∀ (L : List Bool) (i : ℕ), L.getD i false = Nat.testBit (natOfBits L) i
  | [], _ => by
    simp
  | b :: bs, 0 => by
    simp only [List.getD_cons_zero, natOfBits_cons, Nat.testBit_zero]
    cases b
    · simp [Nat.mul_mod_right]
    · have hm : (1 + 2 * natOfBits bs) % 2 = 1 := by omega
      simp [hm]
  | b :: bs, i + 1 => by
    simp only [List.getD_cons_succ, natOfBits_cons, Nat.testBit_succ]
    have hdiv : ((if b = true then 1 else 0) + 2 * natOfBits bs) / 2 = natOfBits bs := by
      cases b
      · simp
      · simp only [↓reduceIte]
        omega
    rw [hdiv]
    exact list_getD_eq_testBit_natOfBits bs i

private theorem encodeBinaryNat_getD_eq_testBit (val i : ℕ) :
    (encodeBinaryNat val).getD i false = Nat.testBit val i := by
  simpa only [natOfBits_encodeBinaryNat] using
    list_getD_eq_testBit_natOfBits (encodeBinaryNat val) i

private theorem natOfBits_testBit_range (E val : ℕ) (hval : val < 2 ^ E) :
    natOfBits ((List.range E).map fun i ↦ Nat.testBit val i) = val := by
  induction E generalizing val with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hval
    subst hval
    rfl
  | succ E ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, natOfBits_cons]
    have htl : ((fun i ↦ Nat.testBit val i) ∘ Nat.succ) = fun i ↦ Nat.testBit (val / 2) i := by
      funext i
      exact Nat.testBit_succ val i
    have hdiv_lt : val / 2 < 2 ^ E := by
      rw [pow_succ'] at hval
      omega
    rw [htl, ih (val / 2) hdiv_lt]
    cases htb : Nat.testBit val 0
    · rw [Nat.testBit_zero] at htb
      have h0 : val % 2 = 0 := by
        by_contra hne
        have h1 : val % 2 = 1 := by omega
        simp [h1] at htb
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [Nat.testBit_zero] at htb
      have h1 : val % 2 = 1 := by
        by_contra hne
        have h0 : val % 2 = 0 := by omega
        simp [h0] at htb
      simp only [↓reduceIte]
      omega

private theorem exists_first_false_of_lt_two_pow_sub_one {L : List Bool}
    (hlt : natOfBits L + 1 < 2 ^ L.length) :
    ∃ m, ∃ hm : m < L.length,
      L[m]'hm = false ∧ ∀ i (hi : i < m), L[i]'(Nat.lt_trans hi hm) = true := by
  induction L with
  | nil =>
    simp at hlt
  | cons b bs ih =>
    cases b
    · exact ⟨0, Nat.zero_lt_succ _, rfl, fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩
    · simp only [natOfBits_cons, ↓reduceIte, List.length_cons, pow_succ'] at hlt
      obtain ⟨m, hm, hfalse, htrue⟩ := ih (by omega)
      refine ⟨m + 1, Nat.succ_lt_succ hm, hfalse, ?_⟩
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact htrue j (Nat.lt_of_succ_lt_succ hi)

private theorem natOfBits_inc_at_carry :
    ∀ {L₁ L₂ : List Bool} {m : ℕ} (hlen : L₁.length = L₂.length) (hm : m < L₁.length),
      L₁[m]'hm = false →
      (∀ i (hi : i < m), L₁[i]'(Nat.lt_trans hi hm) = true) →
      ((L₂[m]'(hm.trans_eq hlen) = true ∧
        (∀ i (hi : i < m), L₂[i]'((Nat.lt_trans hi hm).trans_eq hlen) = false) ∧
        (∀ i (_ : m < i) (hi' : i < L₁.length),
          L₂[i]'(hi'.trans_eq hlen) = L₁[i]'hi')) ↔
        natOfBits L₂ = natOfBits L₁ + 1)
  | [], _, m, _, hm, _, _ => False.elim (Nat.not_lt_zero m hm)
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | b₁ :: bs₁, b₂ :: bs₂, 0, hlen, _, hb1, _ => by
    simp only [List.getElem_cons_zero] at hb1
    subst hb1
    have hlen' : bs₁.length = bs₂.length := by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact hlen
    simp only [List.getElem_cons_zero, natOfBits_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
    constructor
    · rintro ⟨rfl, _, hrest⟩
      have hbs : bs₂ = bs₁ := List.ext_getElem hlen'.symm fun j hj _ ↦ by
        exact hrest (j + 1) (Nat.zero_lt_succ j) (Nat.succ_lt_succ (hlen'.symm ▸ hj))
      rw [hbs]
      simp [Nat.add_comm]
    · intro hval
      have hb2 : b₂ = true := by
        cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval
          omega
        · rfl
      subst hb2
      simp only [↓reduceIte] at hval
      have hbs : bs₂ = bs₁ := natOfBits_inj_of_length_eq hlen'.symm (by omega)
      refine ⟨rfl, fun i hi ↦ False.elim (Nat.not_lt_zero i hi), fun i hi _ ↦ ?_⟩
      cases i with
      | zero => exact False.elim (Nat.lt_irrefl 0 hi)
      | succ j => simp [hbs]
  | b₁ :: bs₁, b₂ :: bs₂, m + 1, hlen, hm, hb1, hlow => by
    have hb1_0 : b₁ = true := hlow 0 (Nat.zero_lt_succ m)
    subst hb1_0
    have hlen' : bs₁.length = bs₂.length := by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact hlen
    have hm' : m < bs₁.length := Nat.lt_of_succ_lt_succ hm
    have hb1' : bs₁[m]'hm' = false := hb1
    have hlow' : ∀ i (hi : i < m), bs₁[i]'(Nat.lt_trans hi hm') = true :=
      fun i hi ↦ hlow (i + 1) (Nat.succ_lt_succ hi)
    have ih := natOfBits_inc_at_carry hlen' hm' hb1' hlow'
    simp only [List.getElem_cons_succ, natOfBits_cons, ↓reduceIte]
    constructor
    · rintro ⟨hm2, hlow2, hhigh2⟩
      have hb2_0 : b₂ = false := hlow2 0 (Nat.zero_lt_succ m)
      subst hb2_0
      have hbs : natOfBits bs₂ = natOfBits bs₁ + 1 :=
        ih.mp ⟨hm2, fun i hi ↦ hlow2 (i + 1) (Nat.succ_lt_succ hi),
          fun i hi hi' ↦ hhigh2 (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')⟩
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hbs]
      omega
    · intro hval
      have hb2_0 : b₂ = false := by
        cases b₂
        · rfl
        · simp only [↓reduceIte] at hval
          omega
      subst hb2_0
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval
      obtain ⟨hm2, hlow2, hhigh2⟩ := ih.mpr (by omega)
      refine ⟨hm2, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => rfl
        | succ j => exact hlow2 j (Nat.lt_of_succ_lt_succ hi)
      · intro i hi hi'
        cases i with
        | zero => exact False.elim (Nat.not_lt_zero _ hi)
        | succ j => exact hhigh2 j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

/-! ### Section 2: Counter Valuations and Modal `K + U` Counter Formulas -/

/-- Reads the `E`-bit Boolean list `[w ∈ V base, ..., w ∈ V (base + E - 1)]` at world `w`. -/
noncomputable def readCounterBits {W : Type*} (V : ℕ → Set W) (base E : ℕ) (w : W) : List Bool :=
  have _ := Classical.propDecidable
  (List.range E).map fun i ↦ if w ∈ V (base + i) then true else false

/-- Reads the LSB-first natural number `< 2 ^ E` encoded by `V` on `base, ..., base + E - 1`. -/
noncomputable def readCounterVal {W : Type*} (V : ℕ → Set W) (base E : ℕ) (w : W) : ℕ :=
  natOfBits (readCounterBits V base E w)

/-- Length of `readCounterBits V base E w` is `E`. -/
@[simp]
theorem length_readCounterBits {W : Type*} (V : ℕ → Set W) (base E : ℕ) (w : W) :
    (readCounterBits V base E w).length = E := by
  simp [readCounterBits]

/-- Every `E`-bit counter value lies strictly below `2 ^ E`. -/
theorem readCounterVal_lt_two_pow {W : Type*} (V : ℕ → Set W) (base E : ℕ) (w : W) :
    readCounterVal V base E w < 2 ^ E := by
  have hlt := natOfBits_lt_two_pow (readCounterBits V base E w)
  rwa [length_readCounterBits] at hlt

/-- Modal formula forcing propositional variable `p` to retain its truth value across every
`box false` transition. -/
def copyVarAcrossBox (p : ℕ) : MultiModal.Formula Bool ℕ :=
  ((MultiModal.Formula.var p).imp (.box false (.var p))).and
    ((MultiModal.Formula.neg (.var p)).imp (.box false (.neg (.var p))))

/-- Semantic characterization of `copyVarAcrossBox`. -/
theorem kripkeSatisfies_copyVarAcrossBox_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {p : ℕ} :
    (copyVarAcrossBox p).KripkeSatisfies R V w ↔
      ∀ w', (w, w') ∈ R false → (w' ∈ V p ↔ w ∈ V p) := by
  simp only [copyVarAcrossBox, MultiModal.Formula.kripkeSatisfies_and,
    MultiModal.Formula.kripkeSatisfies_imp, MultiModal.Formula.kripkeSatisfies_var,
    MultiModal.Formula.kripkeSatisfies_box, MultiModal.Formula.kripkeSatisfies_neg]
  constructor
  · rintro ⟨h1, h2⟩ w' hw'
    by_cases hp : w ∈ V p
    · exact ⟨fun _ ↦ hp, fun _ ↦ h1 hp w' hw'⟩
    · exact ⟨fun hp' ↦ False.elim (h2 hp w' hw' hp'), fun h ↦ False.elim (hp h)⟩
  · intro h
    exact ⟨fun hp w' hw' ↦ (h w' hw').mpr hp, fun hnp w' hw' hp' ↦ hnp ((h w' hw').mp hp')⟩

/-- Local `K + U` formula asserting that all `E` bits starting at `base` are `false` (`val = 0`). -/
def counterAllFalse (base E : ℕ) : MultiModal.Formula Bool ℕ :=
  MultiModal.Formula.conjList ((List.range E).map fun i ↦ .neg (.var (base + i)))

/-- Local `K + U` formula asserting that all `E` bits starting at `base` are `true`
(`val = 2 ^ E - 1`). -/
def counterAllTrue (base E : ℕ) : MultiModal.Formula Bool ℕ :=
  MultiModal.Formula.conjList ((List.range E).map fun i ↦ .var (base + i))

/-- Local `K + U` formula asserting that the `E`-bit counter at `base` equals `val`. -/
def counterEqConst (base E val : ℕ) : MultiModal.Formula Bool ℕ :=
  MultiModal.Formula.conjList ((List.range E).map fun i ↦
    if (encodeBinaryNat val).getD i false then .var (base + i) else .neg (.var (base + i)))

/-- Modal `box false` formula forcing every `R false`-successor to preserve the `E`-bit counter at
`base`. -/
def counterCopyBox (base E : ℕ) : MultiModal.Formula Bool ℕ :=
  MultiModal.Formula.conjList ((List.range E).map fun i ↦ copyVarAcrossBox (base + i))

/-- Definitional unfolding of `PaperLib.GuardedFragment.counterCopyBox`. -/
theorem counterCopyBox_def (base E : ℕ) :
    counterCopyBox base E =
      MultiModal.Formula.conjList ((List.range E).map fun i ↦ copyVarAcrossBox (base + i)) := by
  rfl

/-- Modal `box false` formula forcing every `R false`-successor to have counter value `0` at
`base`. -/
def counterZeroBox (base E : ℕ) : MultiModal.Formula Bool ℕ :=
  MultiModal.Formula.conjList ((List.range E).map fun i ↦ .box false (.neg (.var (base + i))))

/-- Definitional unfolding of `PaperLib.GuardedFragment.counterZeroBox`. -/
theorem counterZeroBox_def (base E : ℕ) :
    counterZeroBox base E =
      MultiModal.Formula.conjList
        ((List.range E).map fun i ↦ .box false (.neg (.var (base + i)))) := by
  rfl

/-- Polarity-conditional literal selecting `.neg (.var p)` when `flip = true` and `.var p` when
`flip = false`. -/
def polarityLit (flip : Bool) (p : ℕ) : MultiModal.Formula Bool ℕ :=
  if flip then .neg (.var p) else .var p

/-- Definitional unfolding of `PaperLib.GuardedFragment.polarityLit`. -/
theorem polarityLit_def (flip : Bool) (p : ℕ) :
    polarityLit flip p = if flip then .neg (.var p) else .var p := by
  rfl

/-- Modal `box false` formula forcing `val' = val + 1` when `flip = false` and `val' = val - 1`
when `flip = true`. -/
def counterStepBox (flip : Bool) (base E : ℕ) : MultiModal.Formula Bool ℕ :=
  MultiModal.Formula.conjList ((List.range E).map fun m ↦
    let cond :=
      (MultiModal.Formula.neg (polarityLit flip (base + m))).and
        (MultiModal.Formula.conjList ((List.range m).map fun i ↦ polarityLit flip (base + i)))
    let concl :=
      (MultiModal.Formula.box false (polarityLit flip (base + m))).and
        ((MultiModal.Formula.conjList ((List.range m).map fun i ↦
            .box false (.neg (polarityLit flip (base + i))))).and
          (MultiModal.Formula.conjList ((List.range (E - (m + 1))).map fun d ↦
            copyVarAcrossBox (base + (m + 1 + d)))))
    cond.imp concl)

/-- `counterAllFalse base E` holds at `w` iff `readCounterVal V base E w = 0`. -/
theorem kripkeSatisfies_counterAllFalse_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ} :
    (counterAllFalse base E).KripkeSatisfies R V w ↔ readCounterVal V base E w = 0 := by
  simp only [counterAllFalse, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_var,
    readCounterVal]
  constructor
  · intro h
    have hbits : readCounterBits V base E w = List.replicate E false := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [length_readCounterBits] at hi
      simp [readCounterBits, h i hi]
    rw [hbits, natOfBits_replicate_false]
  · intro hval i hi
    have hbits : readCounterBits V base E w = List.replicate E false :=
      natOfBits_inj_of_length_eq (by simp) (by rw [hval, natOfBits_replicate_false])
    have hget := congrArg (fun L ↦ L[i]?) hbits
    simp only [readCounterBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq, ite_eq_right_iff] at hget
    intro hw
    exact Bool.noConfusion (hget hw)

/-- `counterAllTrue base E` holds at `w` iff `readCounterVal V base E w + 1 = 2 ^ E`. -/
theorem kripkeSatisfies_counterAllTrue_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ} :
    (counterAllTrue base E).KripkeSatisfies R V w ↔
      readCounterVal V base E w + 1 = 2 ^ E := by
  simp only [counterAllTrue, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    MultiModal.Formula.kripkeSatisfies_var, readCounterVal]
  constructor
  · intro h
    have hbits : readCounterBits V base E w = List.replicate E true := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [length_readCounterBits] at hi
      simp [readCounterBits, h i hi]
    rw [hbits]
    exact natOfBits_replicate_true E
  · intro hval i hi
    have hbits : readCounterBits V base E w = List.replicate E true := by
      refine natOfBits_inj_of_length_eq (by simp) ?_
      have hrep := natOfBits_replicate_true E
      omega
    have hget := congrArg (fun L ↦ L[i]?) hbits
    simp only [readCounterBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq] at hget
    by_contra hnw
    simp [hnw] at hget

/-- For `val < 2 ^ E`, `counterEqConst base E val` holds at `w` iff
`readCounterVal V base E w = val`. -/
theorem kripkeSatisfies_counterEqConst_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E val : ℕ} (hval : val < 2 ^ E) :
    (counterEqConst base E val).KripkeSatisfies R V w ↔ readCounterVal V base E w = val := by
  simp only [counterEqConst, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    encodeBinaryNat_getD_eq_testBit, readCounterVal]
  constructor
  · intro h
    have hbits : readCounterBits V base E w = (List.range E).map (fun i ↦ Nat.testBit val i) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [length_readCounterBits] at hi
      have hi_sat := h i hi
      simp only [readCounterBits, List.getElem_map, List.getElem_range]
      cases htb : Nat.testBit val i
      · simp only [htb, Bool.false_eq_true, ↓reduceIte,
          MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_var] at hi_sat
        simp [hi_sat]
      · simp only [htb, ↓reduceIte, MultiModal.Formula.kripkeSatisfies_var] at hi_sat
        simp [hi_sat]
    rw [hbits, natOfBits_testBit_range E val hval]
  · intro heq i hi
    have hbits : readCounterBits V base E w = (List.range E).map (fun j ↦ Nat.testBit val j) :=
      natOfBits_inj_of_length_eq (by simp) (by rw [heq, natOfBits_testBit_range E val hval])
    have hget := congrArg (fun L ↦ L[i]?) hbits
    simp only [readCounterBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq] at hget
    cases htb : Nat.testBit val i
    · rw [htb] at hget
      simp only [Bool.false_eq_true, ↓reduceIte, MultiModal.Formula.kripkeSatisfies_neg,
        MultiModal.Formula.kripkeSatisfies_var]
      intro hw
      simp [hw] at hget
    · rw [htb] at hget
      simp only [↓reduceIte, MultiModal.Formula.kripkeSatisfies_var]
      by_contra hnw
      simp [hnw] at hget

/-- If `val < 2 ^ E` and `w` agrees with `(encodeBinaryNat val).getD i false` on every counter bit
`base + i` (`i < E`), then `readCounterVal V base E w = val`. -/
theorem readCounterVal_eq_of_encodeBinaryNat {W : Type*} {V : ℕ → Set W} {w : W}
    {base E val : ℕ} (hval : val < 2 ^ E)
    (hbits : ∀ i < E, (w ∈ V (base + i) ↔ (encodeBinaryNat val).getD i false = true)) :
    readCounterVal V base E w = val := by
  let R0 : Bool → SetRel W W := fun _ ↦ ∅
  refine (kripkeSatisfies_counterEqConst_iff (R := R0) hval).mp ?_
  rw [counterEqConst, MultiModal.Formula.kripkeSatisfies_conjList]
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨i, hiR, rfl⟩
  have hi := hbits i (List.mem_range.mp hiR)
  cases hget : (encodeBinaryNat val).getD i false
  · rw [hget] at hi
    simp [MultiModal.Formula.kripkeSatisfies_var, hi]
  · rw [hget] at hi
    simp [MultiModal.Formula.kripkeSatisfies_var, hi]

/-- `counterCopyBox base E` holds at `w` iff every `R false`-successor has the same `E`-bit counter
value as `w`. -/
theorem kripkeSatisfies_counterCopyBox_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ} :
    (counterCopyBox base E).KripkeSatisfies R V w ↔
      ∀ w', (w, w') ∈ R false → readCounterVal V base E w' = readCounterVal V base E w := by
  simp only [counterCopyBox, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    kripkeSatisfies_copyVarAcrossBox_iff, readCounterVal]
  constructor
  · intro h w' hw'
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [length_readCounterBits] at hi
    simp only [readCounterBits, List.getElem_map, List.getElem_range]
    by_cases hp : w ∈ V (base + i)
    · simp [hp, (h i hi w' hw').mpr hp]
    · have hp' : w' ∉ V (base + i) := fun h' ↦ hp ((h i hi w' hw').mp h')
      simp [hp, hp']
  · intro h i hi w' hw'
    have hbits : readCounterBits V base E w' = readCounterBits V base E w :=
      natOfBits_inj_of_length_eq (by simp) (h w' hw')
    have hget := congrArg (fun L ↦ L[i]?) hbits
    simp only [readCounterBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq] at hget
    constructor
    · intro hp'
      by_contra hnp
      simp [hp', hnp] at hget
    · intro hp
      by_contra hnp'
      simp [hp, hnp'] at hget

/-- `counterZeroBox base E` holds at `w` iff every `R false`-successor has counter value `0`. -/
theorem kripkeSatisfies_counterZeroBox_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ} :
    (counterZeroBox base E).KripkeSatisfies R V w ↔
      ∀ w', (w, w') ∈ R false → readCounterVal V base E w' = 0 := by
  simp only [counterZeroBox, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    MultiModal.Formula.kripkeSatisfies_box, MultiModal.Formula.kripkeSatisfies_neg,
    MultiModal.Formula.kripkeSatisfies_var]
  constructor
  · intro h w' hw'
    exact (kripkeSatisfies_counterAllFalse_iff (R := R)).mp (by
      simp only [counterAllFalse, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
        List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_var]
      exact fun i hi ↦ h i hi w' hw')
  · intro h i hi w' hw'
    have h0 := (kripkeSatisfies_counterAllFalse_iff (R := R)).mpr (h w' hw')
    simp only [counterAllFalse, MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map,
      List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_var] at h0
    exact h0 i hi

/-- When `readCounterVal V base E w + 1 < 2 ^ E`, `counterStepBox false base E` holds at `w` iff
every `R false`-successor `w'` satisfies
`readCounterVal V base E w' = readCounterVal V base E w + 1`. -/
theorem kripkeSatisfies_counterStepBox_false_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ}
    (hlt : readCounterVal V base E w + 1 < 2 ^ E) :
    (counterStepBox false base E).KripkeSatisfies R V w ↔
      ∀ w', (w, w') ∈ R false →
        readCounterVal V base E w' = readCounterVal V base E w + 1 := by
  let L₁ := readCounterBits V base E w
  have hlen₁ : L₁.length = E := length_readCounterBits V base E w
  have hltL : natOfBits L₁ + 1 < 2 ^ L₁.length := by rwa [hlen₁]
  obtain ⟨m₀, hm₀L, hfalse₀, htrue₀⟩ := exists_first_false_of_lt_two_pow_sub_one hltL
  have hm₀ : m₀ < E := hlen₁ ▸ hm₀L
  have hbit_iff : ∀ i (hi : i < E) (u : W),
      (readCounterBits V base E u)[i]'(by simp [hi]) = true ↔ u ∈ V (base + i) := by
    intro i hi u
    simp [readCounterBits]
  have hbit_false_iff : ∀ i (hi : i < E) (u : W),
      (readCounterBits V base E u)[i]'(by simp [hi]) = false ↔ u ∉ V (base + i) := by
    intro i hi u
    simp [readCounterBits]
  simp only [counterStepBox, polarityLit, Bool.false_eq_true, ↓reduceIte,
    MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    MultiModal.Formula.kripkeSatisfies_imp, MultiModal.Formula.kripkeSatisfies_and,
    MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_var,
    MultiModal.Formula.kripkeSatisfies_box, kripkeSatisfies_copyVarAcrossBox_iff]
  constructor
  · intro h w' hw'
    have hcond₀ : w ∉ V (base + m₀) ∧ ∀ i < m₀, w ∈ V (base + i) :=
      ⟨(hbit_false_iff m₀ hm₀ w).mp hfalse₀,
        fun i hi ↦ (hbit_iff i (Nat.lt_trans hi hm₀) w).mp (htrue₀ i hi)⟩
    obtain ⟨hm_w', hlow_w', hhigh_w'⟩ := h m₀ hm₀ hcond₀.1 hcond₀.2
    let L₂ := readCounterBits V base E w'
    have hlen₁₂ : L₁.length = L₂.length := by simp [L₁, L₂]
    refine (natOfBits_inc_at_carry hlen₁₂ hm₀L hfalse₀ htrue₀).mp ⟨?_, ?_, ?_⟩
    · exact (hbit_iff m₀ hm₀ w').mpr (hm_w' w' hw')
    · exact fun i hi ↦ (hbit_false_iff i (Nat.lt_trans hi hm₀) w').mpr (hlow_w' i hi w' hw')
    · intro i hi hi'
      have hiE : i < E := hlen₁ ▸ hi'
      have hd : i - (m₀ + 1) < E - (m₀ + 1) := by omega
      have heq_idx : m₀ + 1 + (i - (m₀ + 1)) = i := by omega
      have hiff := hhigh_w' (i - (m₀ + 1)) hd w' hw'
      rw [heq_idx] at hiff
      by_cases hw_i : w ∈ V (base + i)
      · exact ((hbit_iff i hiE w').mpr (hiff.mpr hw_i)).trans ((hbit_iff i hiE w).mpr hw_i).symm
      · have hnw' : w' ∉ V (base + i) := fun h' ↦ hw_i (hiff.mp h')
        exact ((hbit_false_iff i hiE w').mpr hnw').trans ((hbit_false_iff i hiE w).mpr hw_i).symm
  · intro h m hm hnm hlowm
    have hfm : L₁[m]'(hlen₁.symm ▸ hm) = false := (hbit_false_iff m hm w).mpr hnm
    have htm : ∀ i (hi : i < m), L₁[i]'(hlen₁.symm ▸ Nat.lt_trans hi hm) = true :=
      fun i hi ↦ (hbit_iff i (Nat.lt_trans hi hm) w).mpr (hlowm i hi)
    refine ⟨fun w' hw' ↦ ?_, fun i hi w' hw' ↦ ?_, fun d hd w' hw' ↦ ?_⟩
    · let L₂ := readCounterBits V base E w'
      have hlen₁₂ : L₁.length = L₂.length := by simp [L₁, L₂]
      have hinc := (natOfBits_inc_at_carry hlen₁₂ (hlen₁.symm ▸ hm) hfm htm).mpr (h w' hw')
      exact (hbit_iff m hm w').mp hinc.1
    · let L₂ := readCounterBits V base E w'
      have hlen₁₂ : L₁.length = L₂.length := by simp [L₁, L₂]
      have hinc := (natOfBits_inc_at_carry hlen₁₂ (hlen₁.symm ▸ hm) hfm htm).mpr (h w' hw')
      exact (hbit_false_iff i (Nat.lt_trans hi hm) w').mp (hinc.2.1 i hi)
    · let L₂ := readCounterBits V base E w'
      have hlen₁₂ : L₁.length = L₂.length := by simp [L₁, L₂]
      have hinc := (natOfBits_inc_at_carry hlen₁₂ (hlen₁.symm ▸ hm) hfm htm).mpr (h w' hw')
      have hiE : m + 1 + d < E := by omega
      have hbit_eq := hinc.2.2 (m + 1 + d) (by omega) (hlen₁.symm ▸ hiE)
      rw [← hbit_iff (m + 1 + d) hiE w', ← hbit_iff (m + 1 + d) hiE w, hbit_eq]

private theorem kripkeSatisfies_complVal_counterStepBox {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ} :
    (counterStepBox true base E).KripkeSatisfies R V w ↔
      (counterStepBox false base E).KripkeSatisfies R (fun p ↦ (V p)ᶜ) w := by
  have hcopy : ∀ (q : ℕ) (u : W),
      (copyVarAcrossBox q).KripkeSatisfies R V u ↔
        (copyVarAcrossBox q).KripkeSatisfies R (fun p ↦ (V p)ᶜ) u := by
    intro q u
    rw [kripkeSatisfies_copyVarAcrossBox_iff, kripkeSatisfies_copyVarAcrossBox_iff]
    exact forall_congr' fun u' ↦ imp_congr_right fun _ ↦ not_iff_not.symm
  simp only [counterStepBox, polarityLit, ↓reduceIte, Bool.false_eq_true,
    MultiModal.Formula.kripkeSatisfies_conjList, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    MultiModal.Formula.kripkeSatisfies_imp, MultiModal.Formula.kripkeSatisfies_and,
    MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_var,
    MultiModal.Formula.kripkeSatisfies_box, Set.mem_compl_iff, not_not, hcopy]

/-- When `0 < readCounterVal V base E w`, `counterStepBox true base E` holds at `w` iff every
`R false`-successor `w'` satisfies `readCounterVal V base E w' = readCounterVal V base E w - 1`. -/
theorem kripkeSatisfies_counterStepBox_true_iff {W : Type*} {R : Bool → SetRel W W}
    {V : ℕ → Set W} {w : W} {base E : ℕ}
    (hpos : 0 < readCounterVal V base E w) :
    (counterStepBox true base E).KripkeSatisfies R V w ↔
      ∀ w', (w, w') ∈ R false →
        readCounterVal V base E w' = readCounterVal V base E w - 1 := by
  have hcompl : ∀ u : W,
      readCounterVal (fun p ↦ (V p)ᶜ) base E u + readCounterVal V base E u + 1 = 2 ^ E := by
    intro u
    have hmap : readCounterBits (fun p ↦ (V p)ᶜ) base E u =
        (readCounterBits V base E u).map (!·) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [length_readCounterBits] at hi
      simp only [readCounterBits, List.getElem_map, List.getElem_range, Set.mem_compl_iff]
      by_cases hu : u ∈ V (base + i)
      · simp [hu]
      · simp [hu]
    simpa only [readCounterVal, hmap, length_readCounterBits] using
      natOfBits_map_not (readCounterBits V base E u)
  have hlt_c : readCounterVal (fun p ↦ (V p)ᶜ) base E w + 1 < 2 ^ E := by
    have hw := hcompl w
    omega
  rw [kripkeSatisfies_complVal_counterStepBox, kripkeSatisfies_counterStepBox_false_iff hlt_c]
  refine forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ?_
  have hw := hcompl w
  have hw' := hcompl w'
  omega

/-! ### Section 3: Polynomial-Time Polish Token Builders -/

private theorem computableInPolyTime_unaryToBinary_list :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hnat : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  have henc : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp hnat).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binary).comp henc
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero =>
      simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat]
  exact (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) []) hstep
    Polynomial.X (fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · have hlog := length_encodeBinaryNat_le j
        have hpow : j < 2 ^ n :=
          Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (Nat.succ_pos 1) hj)
        have hlt := Nat.log_lt_of_lt_pow hj0 hpow
        omega) |>.of_eq fun n ↦ hinv n n

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` builder for `var (p x)` when `p : α → ℕ` is
unary polynomial-time computable. -/
theorem computableInPolyTime_modalVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {p : α → ℕ} (hp : ComputableInPolyTime ea unaryUnit p) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (.var (p x))) := by
  have hbits : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ [false, false, true] ++ encodeBinaryNat (p x)) :=
    ((computableInPolyTime_const ea (id : List Bool → List Bool) [false, false, true]).prodMk
      (hp.comp computableInPolyTime_unaryToBinary_list)).comp computableInPolyTime_list_append
  exact (hbits.prodMk (computableInPolyTime_const ea encodeBitChunks [])).comp
    computableInPolyTime_bitChunks_cons

/-- Prepending a constant list of Polish token chunks preserves polynomial-time computability. -/
theorem computableInPolyTime_prependChunks {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (pref : List (List Bool)) {f : α → List (List Bool)}
    (hf : ComputableInPolyTime ea encodeBitChunks f) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ pref ++ f x) :=
  ((computableInPolyTime_const ea encodeBitChunks pref).prodMk hf).comp
    computableInPolyTime_bitChunks_append

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` closure under `neg`. -/
theorem computableInPolyTime_modalNeg {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → MultiModal.Formula Bool ℕ}
    (hf : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (f x))) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (.neg (f x))) :=
  computableInPolyTime_prependChunks [ [false, true, false] ] hf

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` closure under `box b`. -/
theorem computableInPolyTime_modalBox {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (b : Bool) {f : α → MultiModal.Formula Bool ℕ}
    (hf : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (f x))) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (.box b (f x))) :=
  computableInPolyTime_prependChunks [ [true, false, b] ] hf

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` closure under `dia b`. -/
theorem computableInPolyTime_modalDia {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (b : Bool) {f : α → MultiModal.Formula Bool ℕ}
    (hf : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (f x))) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (.dia b (f x))) :=
  computableInPolyTime_modalNeg (computableInPolyTime_modalBox b (computableInPolyTime_modalNeg hf))

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` closure under `and`. -/
theorem computableInPolyTime_modalAnd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → MultiModal.Formula Bool ℕ}
    (hf : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (f x)))
    (hg : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (g x))) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (.and (f x) (g x))) :=
  computableInPolyTime_prependChunks [ [false, true, true] ]
    ((hf.prodMk hg).comp computableInPolyTime_bitChunks_append)

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` closure under `imp`. -/
theorem computableInPolyTime_modalImp {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → MultiModal.Formula Bool ℕ}
    (hf : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (f x)))
    (hg : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (g x))) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens ((f x).imp (g x))) :=
  computableInPolyTime_modalNeg
    (computableInPolyTime_modalAnd hf (computableInPolyTime_modalNeg hg))

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` closure under `or`. -/
theorem computableInPolyTime_modalOr {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → MultiModal.Formula Bool ℕ}
    (hf : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (f x)))
    (hg : ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (g x))) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens ((f x).or (g x))) :=
  computableInPolyTime_modalNeg
    (computableInPolyTime_modalAnd (computableInPolyTime_modalNeg hf)
      (computableInPolyTime_modalNeg hg))

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` builder for `conjList ((List.range (B x)).map
(f x))` when `B` is unary polynomial-time computable and `(x, i) ↦ modalTokens (f x i)` is
polynomial-time computable. -/
theorem computableInPolyTime_conjList_range {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {B : α → ℕ} {f : α → ℕ → MultiModal.Formula Bool ℕ}
    (hB : ComputableInPolyTime ea unaryUnit B)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBitChunks
      (fun p ↦ modalTokens (f p.1 p.2))) :
    ComputableInPolyTime ea encodeBitChunks
      (fun x ↦ modalTokens (MultiModal.Formula.conjList ((List.range (B x)).map (f x)))) := by
  have hitem := computableInPolyTime_prependChunks [ [false, true, true] ] hf
  have hflat := hB.build_flatMap_bitChunks hitem
  refine ((hflat.prodMk (computableInPolyTime_const ea encodeBitChunks
    [ [false, true, false], [false, false, false] ])).comp
    computableInPolyTime_bitChunks_append).of_eq fun x ↦ ?_
  rw [modalTokens_conjList, List.flatMap_map]
  rfl

/-- Polynomial-time `encodeBitChunks ∘ modalTokens` builder for `copyVarAcrossBox (p x)`. -/
theorem computableInPolyTime_copyVarAcrossBox {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {p : α → ℕ} (hp : ComputableInPolyTime ea unaryUnit p) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ modalTokens (copyVarAcrossBox (p x))) := by
  have hv := computableInPolyTime_modalVar hp
  exact computableInPolyTime_modalAnd
    (computableInPolyTime_modalImp hv (computableInPolyTime_modalBox false hv))
    (computableInPolyTime_modalImp (computableInPolyTime_modalNeg hv)
      (computableInPolyTime_modalBox false (computableInPolyTime_modalNeg hv)))

/-- Bundled deterministic polynomial-time constructibility of all `K + U` counter gadgets for unary
polynomial-time parameters `base`, `E`, and `val`. -/
theorem computableInPolyTime_counterFormulas {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {base E val : α → ℕ}
    (hbase : ComputableInPolyTime ea unaryUnit base)
    (hE : ComputableInPolyTime ea unaryUnit E)
    (hval : ComputableInPolyTime ea unaryUnit val) :
    ComputableInPolyTime ea encodeBitChunks
        (fun x ↦ modalTokens (counterAllFalse (base x) (E x))) ∧
      ComputableInPolyTime ea encodeBitChunks
        (fun x ↦ modalTokens (counterAllTrue (base x) (E x))) ∧
      ComputableInPolyTime ea encodeBitChunks
        (fun x ↦ modalTokens (counterEqConst (base x) (E x) (val x))) ∧
      ComputableInPolyTime ea encodeBitChunks
        (fun x ↦ modalTokens (counterCopyBox (base x) (E x))) ∧
      ComputableInPolyTime ea encodeBitChunks
        (fun x ↦ modalTokens (counterZeroBox (base x) (E x))) ∧
      ∀ flip : Bool, ComputableInPolyTime ea encodeBitChunks
        (fun x ↦ modalTokens (counterStepBox flip (base x) (E x))) := by
  let enc1 := encodeProdList ea unaryUnit
  have hbi : ComputableInPolyTime enc1 unaryUnit (fun p : α × ℕ ↦ base p.1 + p.2) :=
    (((computableInPolyTime_fst _ _).comp hbase).prodMk
      (computableInPolyTime_snd _ _)).comp computableInPolyTime_add_unary
  have hvar_bi := computableInPolyTime_modalVar hbi
  have hAllF := computableInPolyTime_conjList_range
    (f := fun x i ↦ .neg (.var (base x + i))) hE (computableInPolyTime_modalNeg hvar_bi)
  have hAllT := computableInPolyTime_conjList_range
    (f := fun x i ↦ .var (base x + i)) hE hvar_bi
  have htest : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ (encodeBinaryNat (val p.1)).getD p.2 false) :=
    ((((computableInPolyTime_fst _ _).comp hval).comp
      computableInPolyTime_unaryToBinary_list).prodMk
      (computableInPolyTime_snd _ _)).comp computableInPolyTime_list_getD
  have hEqC := computableInPolyTime_conjList_range
    (f := fun x i ↦ if (encodeBinaryNat (val x)).getD i false
      then .var (base x + i) else .neg (.var (base x + i))) hE
    (ComputableInPolyTime.ite htest hvar_bi (computableInPolyTime_modalNeg hvar_bi) |>.of_eq
      fun p ↦ by
        cases (encodeBinaryNat (val p.1)).getD p.2 false
        · rfl
        · rfl)
  have hCopy := computableInPolyTime_conjList_range
    (f := fun x i ↦ copyVarAcrossBox (base x + i)) hE (computableInPolyTime_copyVarAcrossBox hbi)
  have hZero := computableInPolyTime_conjList_range
    (f := fun x i ↦ .box false (.neg (.var (base x + i)))) hE
    (computableInPolyTime_modalBox false (computableInPolyTime_modalNeg hvar_bi))
  refine ⟨hAllF, hAllT, hEqC, hCopy, hZero, fun flip ↦ ?_⟩
  let enc2 := encodeProdList enc1 unaryUnit
  have hpol1 : ComputableInPolyTime enc1 encodeBitChunks
      (fun p : α × ℕ ↦ modalTokens (polarityLit flip (base p.1 + p.2))) := by
    cases flip
    · exact hvar_bi
    · exact computableInPolyTime_modalNeg hvar_bi
  have hbj2 : ComputableInPolyTime enc2 unaryUnit (fun q : (α × ℕ) × ℕ ↦ base q.1.1 + q.2) :=
    ((((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp hbase).prodMk
      (computableInPolyTime_snd _ _)).comp computableInPolyTime_add_unary
  have hpol2 : ComputableInPolyTime enc2 encodeBitChunks
      (fun q : (α × ℕ) × ℕ ↦ modalTokens (polarityLit flip (base q.1.1 + q.2))) := by
    cases flip
    · exact computableInPolyTime_modalVar hbj2
    · exact computableInPolyTime_modalNeg (computableInPolyTime_modalVar hbj2)
  have hm_proj : ComputableInPolyTime enc1 unaryUnit (fun p : α × ℕ ↦ p.2) :=
    computableInPolyTime_snd _ _
  have hcond := computableInPolyTime_modalAnd
    (computableInPolyTime_modalNeg hpol1)
    (computableInPolyTime_conjList_range
      (f := fun (p : α × ℕ) i ↦ polarityLit flip (base p.1 + i)) hm_proj hpol2)
  have hlowBox := computableInPolyTime_conjList_range
    (f := fun (p : α × ℕ) i ↦ .box false (.neg (polarityLit flip (base p.1 + i)))) hm_proj
    (computableInPolyTime_modalBox false (computableInPolyTime_modalNeg hpol2))
  have hm1 : ComputableInPolyTime enc1 unaryUnit (fun p : α × ℕ ↦ p.2 + 1) :=
    hm_proj.comp computableInPolyTime_succ_unary
  have hrem : ComputableInPolyTime enc1 unaryUnit (fun p : α × ℕ ↦ E p.1 - (p.2 + 1)) :=
    (((computableInPolyTime_fst _ _).comp hE).prodMk hm1).comp computableInPolyTime_sub_unary
  have hhiIdx : ComputableInPolyTime enc2 unaryUnit
      (fun q : (α × ℕ) × ℕ ↦ base q.1.1 + (q.1.2 + 1 + q.2)) := by
    have h1 := (((computableInPolyTime_fst _ _).comp hm1).prodMk
      (computableInPolyTime_snd _ _)).comp computableInPolyTime_add_unary
    exact ((((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      hbase).prodMk h1).comp computableInPolyTime_add_unary
  have hhighCopy := computableInPolyTime_conjList_range
    (f := fun (p : α × ℕ) d ↦ copyVarAcrossBox (base p.1 + (p.2 + 1 + d))) hrem
    (computableInPolyTime_copyVarAcrossBox hhiIdx)
  have hconcl := computableInPolyTime_modalAnd
    (computableInPolyTime_modalBox false hpol1)
    (computableInPolyTime_modalAnd hlowBox hhighCopy)
  exact computableInPolyTime_conjList_range hE (computableInPolyTime_modalImp hcond hconcl)

end PaperLib.GuardedFragment
