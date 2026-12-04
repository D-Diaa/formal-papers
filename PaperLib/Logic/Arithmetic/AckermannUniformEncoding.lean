module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ackermann Bit-Tree Coding, Self-Delimiting Elias Codes, and Gödel's β-Function

This module develops constructive uniform arithmetic codings under standard Lean axioms:

1. **Hereditarily finite trees and the Ackermann bijection**:
   `HereditarilyFiniteTree` is constructed as the quotient of rooted finite trees `RawHFTree`
   by extensional bisimulation `RawHFTree.ExtEq`, proved equivalent to equality of Ackermann
   binary codes. The constructive equivalence `ackermannCodeEquivNat : HereditarilyFiniteTree ≃ ℕ`
   translates membership to `Nat.testBit`, inclusion to bitwise conjunction, and set operations
   (`empty`, `singleton`, `union`, `inter`, `ofList`, `ofFinset`) to bitwise arithmetic. We also
   establish well-foundedness `mem_wf`, strong epsilon-induction, constructive `Encodable` and
   `Primcodable` instances, and primitive recursiveness of Ackermann membership.

2. **Prefix-free Elias gamma and Elias delta self-delimiting codes**:
   We define `eliasGammaEncode`, `eliasDeltaEncode`, pair and sequence codings
   `eliasGammaPairEncode`, `eliasGammaSeqEncode`, `eliasDeltaSeqEncode`, together with their
   streaming self-delimiting decoders, exact sharp bit-length formulas, linear sequence bounds,
   concatenation compatibility, the bijection `bitsEquivNat : List Bool ≃ ℕ`, the combinator
   `encodableOfPrefixCode`, and primitive recursiveness theorems.

3. **Gödel's β-function lemma**:
   We define `godelBeta c d i := c % (1 + (i + 1) * d)`, prove `godelBeta_primrec`, and prove
   `godelBeta_lemma` via `Nat.chineseRemainderOfList` on moduli `1 + (i + 1) * d` with
   `d = (max xs.length (xs.foldr max 0)).factorial`, together with `godelBeta_seq_exists`
   and concrete non-vacuity witnesses.

## Formalization notes

None.
-/

namespace PaperLib.Logic.Arithmetic

public section

/-! ## Section 1: Hereditarily Finite Trees and the Ackermann Bijection -/

/-- Unquotiented finite rooted trees whose children represent elements of a hereditarily finite
set before quotienting by extensional equivalence. -/
inductive RawHFTree : Type
  | node (children : List RawHFTree) : RawHFTree

/-- Structural Ackermann binary code of an unquotiented finite rooted tree: the `k`-th bit is
set precisely when some child has Ackermann code `k`. -/
def RawHFTree.code : RawHFTree → ℕ
  | .node [] => 0
  | .node (t :: ts) => 2 ^ t.code ||| RawHFTree.code (.node ts)

/-- The empty raw tree has Ackermann code `0`. -/
@[simp]
theorem RawHFTree.code_nil : RawHFTree.code (.node []) = 0 := by
  rw [RawHFTree.code]

/-- Consing a child onto a raw tree bitwise-ORs `2 ^ t.code` into its Ackermann code. -/
@[simp]
theorem RawHFTree.code_cons (t : RawHFTree) (ts : List RawHFTree) :
    RawHFTree.code (.node (t :: ts)) = 2 ^ t.code ||| RawHFTree.code (.node ts) := by
  rw [RawHFTree.code]

/-- A bit `k` is set in the Ackermann code of `.node cs` iff some child in `cs` has code `k`. -/
theorem RawHFTree.testBit_code_iff (cs : List RawHFTree) (k : ℕ) :
    (RawHFTree.code (.node cs)).testBit k = true ↔ ∃ c ∈ cs, c.code = k := by
  induction cs with
  | nil =>
    simp
  | cons t ts ih =>
    rw [RawHFTree.code_cons, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨c, hc, hck⟩)
      · rw [Nat.testBit_two_pow, decide_eq_true_iff] at h
        exact ⟨t, List.mem_cons_self, h⟩
      · exact ⟨c, List.mem_cons_of_mem t hc, hck⟩
    · rintro ⟨c, hc, hck⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · left
        rw [Nat.testBit_two_pow, hck, decide_eq_true_iff]
      · exact Or.inr ⟨c, hc', hck⟩

private theorem rawCode_lt_of_testBit {m k : ℕ} (h : m.testBit k = true) : k < m := by
  have hle : 2 ^ k ≤ m := by
    by_contra hlt
    push Not at hlt
    rw [Nat.testBit_eq_false_of_lt hlt] at h
    exact Bool.false_ne_true h
  exact lt_of_lt_of_le Nat.lt_two_pow_self hle

private def rawExtEqAux : ℕ → RawHFTree → RawHFTree → Prop
  | 0, _, _ => False
  | fuel + 1, .node cs₁, .node cs₂ =>
      (∀ t₁ ∈ cs₁, ∃ t₂ ∈ cs₂, rawExtEqAux fuel t₁ t₂) ∧
        (∀ t₂ ∈ cs₂, ∃ t₁ ∈ cs₁, rawExtEqAux fuel t₁ t₂)

private theorem rawExtEqAux_congr_fuel :
    ∀ f₁ f₂ : ℕ, ∀ t₁ t₂ : RawHFTree, sizeOf t₁ ≤ f₁ → sizeOf t₁ ≤ f₂ →
      (rawExtEqAux f₁ t₁ t₂ ↔ rawExtEqAux f₂ t₁ t₂) := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ t₁ _ h₁
    cases t₁ with
    | node cs₁ =>
      have : 0 < sizeOf (RawHFTree.node cs₁) := by simp
      omega
  | succ f₁ ih =>
    intro f₂ t₁ t₂ h₁ h₂
    cases f₂ with
    | zero =>
      cases t₁ with
      | node cs₁ =>
        have : 0 < sizeOf (RawHFTree.node cs₁) := by simp
        omega
    | succ f₂ =>
      cases t₁ with
      | node cs₁ =>
        cases t₂ with
        | node cs₂ =>
          have hsz : sizeOf (RawHFTree.node cs₁) = sizeOf cs₁ + 1 := by simp [Nat.add_comm]
          have step : ∀ a ∈ cs₁, ∀ b, (rawExtEqAux f₁ a b ↔ rawExtEqAux f₂ a b) := fun a ha b =>
            have ha' : sizeOf a ≤ sizeOf cs₁ := le_of_lt (List.sizeOf_lt_of_mem ha)
            ih f₂ a b (by omega) (by omega)
          simp only [rawExtEqAux]
          exact and_congr
            ⟨fun h a ha => let ⟨b, hb, hab⟩ := h a ha; ⟨b, hb, (step a ha b).mp hab⟩,
             fun h a ha => let ⟨b, hb, hab⟩ := h a ha; ⟨b, hb, (step a ha b).mpr hab⟩⟩
            ⟨fun h b hb => let ⟨a, ha, hab⟩ := h b hb; ⟨a, ha, (step a ha b).mp hab⟩,
             fun h b hb => let ⟨a, ha, hab⟩ := h b hb; ⟨a, ha, (step a ha b).mpr hab⟩⟩

/-- Extensional bisimulation equivalence on unquotiented finite rooted trees. -/
def RawHFTree.ExtEq (t₁ t₂ : RawHFTree) : Prop := rawExtEqAux (sizeOf t₁) t₁ t₂

private theorem rawExtEq_def (cs₁ cs₂ : List RawHFTree) :
    RawHFTree.ExtEq (.node cs₁) (.node cs₂) ↔
      (∀ t₁ ∈ cs₁, ∃ t₂ ∈ cs₂, RawHFTree.ExtEq t₁ t₂) ∧
        (∀ t₂ ∈ cs₂, ∃ t₁ ∈ cs₁, RawHFTree.ExtEq t₁ t₂) := by
  unfold RawHFTree.ExtEq
  have hfuel : sizeOf (RawHFTree.node cs₁) = sizeOf cs₁ + 1 := by simp [Nat.add_comm]
  rw [hfuel, rawExtEqAux]
  have step : ∀ a ∈ cs₁, ∀ b, rawExtEqAux (sizeOf cs₁) a b ↔ RawHFTree.ExtEq a b := fun a ha b =>
    rawExtEqAux_congr_fuel (sizeOf cs₁) (sizeOf a) a b (le_of_lt (List.sizeOf_lt_of_mem ha))
      (le_refl _)
  exact and_congr
    ⟨fun h a ha => let ⟨b, hb, hab⟩ := h a ha; ⟨b, hb, (step a ha b).mp hab⟩,
     fun h a ha => let ⟨b, hb, hab⟩ := h a ha; ⟨b, hb, (step a ha b).mpr hab⟩⟩
    ⟨fun h b hb => let ⟨a, ha, hab⟩ := h b hb; ⟨a, ha, (step a ha b).mp hab⟩,
     fun h b hb => let ⟨a, ha, hab⟩ := h b hb; ⟨a, ha, (step a ha b).mpr hab⟩⟩

/-- Constructor introduction rule for extensional bisimulation on raw trees. -/
theorem RawHFTree.ExtEq.node {cs₁ cs₂ : List RawHFTree}
    (hl : ∀ t₁ ∈ cs₁, ∃ t₂ ∈ cs₂, RawHFTree.ExtEq t₁ t₂)
    (hr : ∀ t₂ ∈ cs₂, ∃ t₁ ∈ cs₁, RawHFTree.ExtEq t₁ t₂) :
    RawHFTree.ExtEq (.node cs₁) (.node cs₂) := (rawExtEq_def cs₁ cs₂).mpr ⟨hl, hr⟩

private theorem rawSize_lt {a : RawHFTree} {cs : List RawHFTree} {n : ℕ}
    (ha : a ∈ cs) (hn : sizeOf (RawHFTree.node cs) = n) : sizeOf a < n := by
  rw [← hn]; exact Nat.lt_trans (List.sizeOf_lt_of_mem ha) (by simp)

private theorem rawExtEq_refl_aux :
    ∀ n : ℕ, ∀ t : RawHFTree, sizeOf t = n → RawHFTree.ExtEq t t := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hn; cases t with
    | node cs =>
      exact RawHFTree.ExtEq.node (fun a ha => ⟨a, ha, ih (sizeOf a) (rawSize_lt ha hn) a rfl⟩)
        (fun a ha => ⟨a, ha, ih (sizeOf a) (rawSize_lt ha hn) a rfl⟩)

/-- Extensional equivalence is reflexive. -/
theorem RawHFTree.ExtEq.refl (t : RawHFTree) : RawHFTree.ExtEq t t :=
  rawExtEq_refl_aux (sizeOf t) t rfl

private theorem rawExtEq_symm_aux :
    ∀ n : ℕ, ∀ t₁ t₂ : RawHFTree, sizeOf t₁ = n →
      RawHFTree.ExtEq t₁ t₂ → RawHFTree.ExtEq t₂ t₁ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hn h; cases t₁ with | node cs₁ => cases t₂ with | node cs₂ =>
      rcases (rawExtEq_def cs₁ cs₂).mp h with ⟨hl, hr⟩
      exact RawHFTree.ExtEq.node
        (fun b hb => let ⟨a, ha, hab⟩ := hr b hb;
          ⟨a, ha, ih (sizeOf a) (rawSize_lt ha hn) a b rfl hab⟩)
        (fun a ha => let ⟨b, hb, hab⟩ := hl a ha;
          ⟨b, hb, ih (sizeOf a) (rawSize_lt ha hn) a b rfl hab⟩)

/-- Extensional equivalence is symmetric. -/
theorem RawHFTree.ExtEq.symm {t₁ t₂ : RawHFTree} (h : RawHFTree.ExtEq t₁ t₂) :
    RawHFTree.ExtEq t₂ t₁ := rawExtEq_symm_aux (sizeOf t₁) t₁ t₂ rfl h

private theorem rawExtEq_trans_aux :
    ∀ n : ℕ, ∀ t₁ t₂ t₃ : RawHFTree, sizeOf t₁ = n →
      RawHFTree.ExtEq t₁ t₂ → RawHFTree.ExtEq t₂ t₃ → RawHFTree.ExtEq t₁ t₃ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ t₃ hn h₁₂ h₂₃
    cases t₁ with | node cs₁ => cases t₂ with | node cs₂ => cases t₃ with | node cs₃ =>
      rcases (rawExtEq_def cs₁ cs₂).mp h₁₂ with ⟨hl₁, hr₁⟩
      rcases (rawExtEq_def cs₂ cs₃).mp h₂₃ with ⟨hl₂, hr₂⟩
      exact RawHFTree.ExtEq.node
        (fun a ha => let ⟨b, hb, hab⟩ := hl₁ a ha; let ⟨c, hc, hbc⟩ := hl₂ b hb;
          ⟨c, hc, ih (sizeOf a) (rawSize_lt ha hn) a b c rfl hab hbc⟩)
        (fun c hc => let ⟨b, hb, hbc⟩ := hr₂ c hc; let ⟨a, ha, hab⟩ := hr₁ b hb;
          ⟨a, ha, ih (sizeOf a) (rawSize_lt ha hn) a b c rfl hab hbc⟩)

/-- Extensional equivalence is transitive. -/
theorem RawHFTree.ExtEq.trans {t₁ t₂ t₃ : RawHFTree}
    (h₁₂ : RawHFTree.ExtEq t₁ t₂) (h₂₃ : RawHFTree.ExtEq t₂ t₃) :
    RawHFTree.ExtEq t₁ t₃ := rawExtEq_trans_aux (sizeOf t₁) t₁ t₂ t₃ rfl h₁₂ h₂₃

private theorem rawExtEq_imp_code_eq_aux :
    ∀ n : ℕ, ∀ t₁ t₂ : RawHFTree, sizeOf t₁ = n →
      RawHFTree.ExtEq t₁ t₂ → t₁.code = t₂.code := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hn h; cases t₁ with | node cs₁ => cases t₂ with | node cs₂ =>
      rcases (rawExtEq_def cs₁ cs₂).mp h with ⟨hl, hr⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [Bool.eq_iff_iff, RawHFTree.testBit_code_iff, RawHFTree.testBit_code_iff]
      exact ⟨fun ⟨a, ha, hak⟩ => let ⟨b, hb, hab⟩ := hl a ha;
          ⟨b, hb, hak ▸ (ih (sizeOf a) (rawSize_lt ha hn) a b rfl hab).symm⟩,
        fun ⟨b, hb, hbk⟩ => let ⟨a, ha, hab⟩ := hr b hb;
          ⟨a, ha, hbk ▸ ih (sizeOf a) (rawSize_lt ha hn) a b rfl hab⟩⟩

private theorem code_eq_imp_rawExtEq :
    ∀ n : ℕ, ∀ t₁ t₂ : RawHFTree, t₁.code = n → t₂.code = n → RawHFTree.ExtEq t₁ t₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ h₁ h₂
    cases t₁ with
    | node cs₁ =>
      cases t₂ with
      | node cs₂ =>
        refine RawHFTree.ExtEq.node ?_ ?_
        · intro a ha
          have hbit : (RawHFTree.code (.node cs₂)).testBit a.code = true := by
            rw [h₂, ← h₁, RawHFTree.testBit_code_iff]; exact ⟨a, ha, rfl⟩
          rw [RawHFTree.testBit_code_iff] at hbit
          rcases hbit with ⟨b, hb, hba⟩
          have hlt : a.code < n := by
            rw [← h₁]
            exact rawCode_lt_of_testBit ((RawHFTree.testBit_code_iff cs₁ a.code).mpr ⟨a, ha, rfl⟩)
          exact ⟨b, hb, ih a.code hlt a b rfl hba⟩
        · intro b hb
          have hbit : (RawHFTree.code (.node cs₁)).testBit b.code = true := by
            rw [h₁, ← h₂, RawHFTree.testBit_code_iff]; exact ⟨b, hb, rfl⟩
          rw [RawHFTree.testBit_code_iff] at hbit
          rcases hbit with ⟨a, ha, hab⟩
          have hlt : b.code < n := by
            rw [← h₂]
            exact rawCode_lt_of_testBit ((RawHFTree.testBit_code_iff cs₂ b.code).mpr ⟨b, hb, rfl⟩)
          exact ⟨a, ha, ih b.code hlt a b hab rfl⟩

/-- Two raw trees are extensionally equivalent iff they have the same Ackermann binary code. -/
theorem RawHFTree.ExtEq.iff_code_eq {t₁ t₂ : RawHFTree} :
    RawHFTree.ExtEq t₁ t₂ ↔ t₁.code = t₂.code :=
  ⟨rawExtEq_imp_code_eq_aux (sizeOf t₁) t₁ t₂ rfl,
    fun h => code_eq_imp_rawExtEq t₁.code t₁ t₂ rfl h.symm⟩

/-- Setoid of raw hereditarily finite trees under extensional equivalence. -/
def RawHFTree.setoid : Setoid RawHFTree where
  r := RawHFTree.ExtEq
  iseqv := ⟨RawHFTree.ExtEq.refl, RawHFTree.ExtEq.symm, RawHFTree.ExtEq.trans⟩

private def natToRawAux (n fuel : ℕ) : RawHFTree :=
  match fuel with
  | 0 => .node []
  | fuel + 1 =>
      .node <| (List.range n).filterMap fun k =>
        if n.testBit k then some (natToRawAux k fuel) else none

private theorem natToRawAux_code :
    ∀ n fuel : ℕ, n ≤ fuel → (natToRawAux n fuel).code = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro fuel hle
    cases n with
    | zero => cases fuel <;> simp [natToRawAux]
    | succ m =>
      cases fuel with
      | zero => omega
      | succ f =>
        rw [natToRawAux]
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Bool.eq_iff_iff, RawHFTree.testBit_code_iff]
        constructor
        · rintro ⟨c, hc, rfl⟩
          rw [List.mem_filterMap] at hc
          rcases hc with ⟨j, hj, hbit⟩
          have hjlt : j < m + 1 := List.mem_range.mp hj
          split_ifs at hbit with ht
          · cases hbit
            have hjcode : (natToRawAux j f).code = j := ih j hjlt f (by omega)
            rwa [hjcode]
        · intro hk
          have hlt : k < m + 1 := rawCode_lt_of_testBit hk
          refine ⟨natToRawAux k f, ?_, ih k hlt f (by omega)⟩
          rw [List.mem_filterMap]
          exact ⟨k, List.mem_range.mpr hlt, by simp [hk]⟩

private def natToRawHFTree (n : ℕ) : RawHFTree := natToRawAux n n

private theorem natToRawHFTree_code (n : ℕ) : (natToRawHFTree n).code = n :=
  natToRawAux_code n n (le_refl n)

/-- Extensional hereditarily finite sets/trees, obtained as the quotient of `RawHFTree` by
extensional bisimulation equivalence `RawHFTree.ExtEq`. -/
def HereditarilyFiniteTree : Type := Quotient RawHFTree.setoid

private def rawMem (t₁ : RawHFTree) : RawHFTree → Prop
  | .node cs => ∃ c ∈ cs, RawHFTree.ExtEq t₁ c

private theorem rawMem_iff_testBit (t₁ t₂ : RawHFTree) :
    rawMem t₁ t₂ ↔ t₂.code.testBit t₁.code = true := by
  cases t₂ with
  | node cs =>
    simp only [rawMem, RawHFTree.testBit_code_iff, RawHFTree.ExtEq.iff_code_eq]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

/-- Membership relation on hereditarily finite trees. -/
def HereditarilyFiniteTree.Mem : HereditarilyFiniteTree → HereditarilyFiniteTree → Prop :=
  Quotient.lift₂ rawMem fun a₁ b₁ a₂ b₂ ha hb => by
    have ha' : a₁.code = a₂.code := RawHFTree.ExtEq.iff_code_eq.mp ha
    have hb' : b₁.code = b₂.code := RawHFTree.ExtEq.iff_code_eq.mp hb
    exact propext (by rw [rawMem_iff_testBit, rawMem_iff_testBit, ha', hb'])

/-- Membership notation `x ∈ y` on `HereditarilyFiniteTree`. -/
instance instMembershipHereditarilyFiniteTree :
    Membership HereditarilyFiniteTree HereditarilyFiniteTree where
  mem y x := HereditarilyFiniteTree.Mem x y

/-- Unfolding lemma for membership notation on `HereditarilyFiniteTree`. -/
theorem HereditarilyFiniteTree.mem_def (x y : HereditarilyFiniteTree) :
    x ∈ y ↔ HereditarilyFiniteTree.Mem x y := by rfl

private def ackCode (x : HereditarilyFiniteTree) : ℕ :=
  Quotient.liftOn x RawHFTree.code fun _ _ h => RawHFTree.ExtEq.iff_code_eq.mp h

private def ackDecode (n : ℕ) : HereditarilyFiniteTree :=
  Quotient.mk RawHFTree.setoid (natToRawHFTree n)

/-- Constructive Ackermann binary-bit bijection between extensional hereditarily finite trees
and the natural numbers. -/
def ackermannCodeEquivNat : HereditarilyFiniteTree ≃ ℕ where
  toFun := ackCode
  invFun := ackDecode
  left_inv x := by
    refine Quotient.inductionOn x fun t => ?_
    exact Quotient.sound (RawHFTree.ExtEq.iff_code_eq.mpr (natToRawHFTree_code t.code))
  right_inv n := natToRawHFTree_code n

/-- Membership in `HereditarilyFiniteTree` corresponds to testing the Ackermann bit. -/
theorem mem_iff_testBit (x y : HereditarilyFiniteTree) :
    x ∈ y ↔ Nat.testBit (ackermannCodeEquivNat y) (ackermannCodeEquivNat x) = true := by
  refine Quotient.inductionOn₂ x y fun t₁ t₂ => ?_
  exact rawMem_iff_testBit t₁ t₂

/-- Decidable equality on `HereditarilyFiniteTree` induced constructively by
`ackermannCodeEquivNat`. -/
instance instDecidableEqHereditarilyFiniteTree : DecidableEq HereditarilyFiniteTree :=
  fun x y => decidable_of_iff (ackermannCodeEquivNat x = ackermannCodeEquivNat y)
    ackermannCodeEquivNat.injective.eq_iff

/-- Decidable membership on `HereditarilyFiniteTree` via Ackermann bit-testing. -/
instance instDecidableMemHereditarilyFiniteTree : DecidableRel HereditarilyFiniteTree.Mem :=
  fun x y => decidable_of_iff
    (Nat.testBit (ackermannCodeEquivNat y) (ackermannCodeEquivNat x) = true)
    (mem_iff_testBit x y).symm

/-- Extensionality for `HereditarilyFiniteTree`: two trees with identical members are equal. -/
@[ext]
theorem HereditarilyFiniteTree.ext {x y : HereditarilyFiniteTree}
    (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  apply ackermannCodeEquivNat.injective
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff]
  have hk := h (ackermannCodeEquivNat.symm k)
  rwa [mem_iff_testBit, mem_iff_testBit, ackermannCodeEquivNat.apply_symm_apply] at hk

/-- Inclusion of hereditarily finite trees is equivalent to bitwise conjunction stability of
their Ackermann codes. -/
theorem subset_iff_land (x y : HereditarilyFiniteTree) :
    (∀ z, z ∈ x → z ∈ y) ↔
      (ackermannCodeEquivNat x &&& ackermannCodeEquivNat y) = ackermannCodeEquivNat x := by
  constructor
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land]
    cases hx : (ackermannCodeEquivNat x).testBit k
    · simp
    · have hmem : ackermannCodeEquivNat.symm k ∈ x := by
        rw [mem_iff_testBit, ackermannCodeEquivNat.apply_symm_apply]; exact hx
      have hy : (ackermannCodeEquivNat y).testBit k = true := by
        have h := hsub _ hmem
        rwa [mem_iff_testBit, ackermannCodeEquivNat.apply_symm_apply] at h
      simp [hy]
  · intro hland z hz
    rw [mem_iff_testBit] at hz ⊢
    have hbit : ((ackermannCodeEquivNat x &&& ackermannCodeEquivNat y).testBit
        (ackermannCodeEquivNat z)) = true := by rwa [hland]
    rw [Nat.testBit_land, Bool.and_eq_true] at hbit
    exact hbit.2

/-- The empty hereditarily finite tree `∅`. -/
def HereditarilyFiniteTree.empty : HereditarilyFiniteTree :=
  Quotient.mk RawHFTree.setoid (.node [])

/-- The singleton hereditarily finite tree `{x}`. -/
def HereditarilyFiniteTree.singleton (x : HereditarilyFiniteTree) : HereditarilyFiniteTree :=
  Quotient.liftOn x (fun t => Quotient.mk RawHFTree.setoid (.node [t])) fun t₁ t₂ h =>
    Quotient.sound (RawHFTree.ExtEq.node
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact ⟨t₂, List.mem_singleton_self _, h⟩)
      (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨t₁, List.mem_singleton_self _, h⟩))

private def rawUnion : RawHFTree → RawHFTree → RawHFTree
  | .node cs₁, .node cs₂ => .node (cs₁ ++ cs₂)

private theorem rawUnion_code (t₁ t₂ : RawHFTree) :
    (rawUnion t₁ t₂).code = t₁.code ||| t₂.code := by
  cases t₁ with
  | node cs₁ =>
    cases t₂ with
    | node cs₂ =>
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Bool.eq_iff_iff, Nat.testBit_lor, Bool.or_eq_true]
      change (RawHFTree.code (.node (cs₁ ++ cs₂))).testBit k = true ↔ _
      rw [RawHFTree.testBit_code_iff, RawHFTree.testBit_code_iff, RawHFTree.testBit_code_iff]
      simp only [List.mem_append]
      exact ⟨fun ⟨c, hc, h⟩ => hc.elim (fun h1 => Or.inl ⟨c, h1, h⟩) (fun h2 => Or.inr ⟨c, h2, h⟩),
        fun h => h.elim (fun ⟨c, h1, h2⟩ => ⟨c, Or.inl h1, h2⟩)
          (fun ⟨c, h1, h2⟩ => ⟨c, Or.inr h1, h2⟩)⟩

/-- Binary union `x ∪ y` of hereditarily finite trees. -/
def HereditarilyFiniteTree.union (x y : HereditarilyFiniteTree) : HereditarilyFiniteTree :=
  Quotient.lift₂ (fun t₁ t₂ => Quotient.mk RawHFTree.setoid (rawUnion t₁ t₂))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change RawHFTree.ExtEq (rawUnion a₁ b₁) (rawUnion a₂ b₂)
      rw [RawHFTree.ExtEq.iff_code_eq, rawUnion_code, rawUnion_code,
        RawHFTree.ExtEq.iff_code_eq.mp ha, RawHFTree.ExtEq.iff_code_eq.mp hb])
    x y

/-- Binary intersection `x ∩ y` of hereditarily finite trees. -/
def HereditarilyFiniteTree.inter (x y : HereditarilyFiniteTree) : HereditarilyFiniteTree :=
  ackermannCodeEquivNat.symm (ackermannCodeEquivNat x &&& ackermannCodeEquivNat y)

/-- Ackermann code of the empty tree is `0`. -/
@[simp]
theorem ackermannCodeEquivNat_empty :
    ackermannCodeEquivNat HereditarilyFiniteTree.empty = 0 := by
  change RawHFTree.code (.node []) = 0; simp

/-- Ackermann code of a singleton `{x}` is `2 ^ ackermannCodeEquivNat x`. -/
@[simp]
theorem ackermannCodeEquivNat_singleton (x : HereditarilyFiniteTree) :
    ackermannCodeEquivNat (HereditarilyFiniteTree.singleton x) = 2 ^ ackermannCodeEquivNat x := by
  refine Quotient.inductionOn x fun t => ?_
  change RawHFTree.code (.node [t]) = 2 ^ t.code; simp

/-- Ackermann code of a union is the bitwise OR of the Ackermann codes. -/
@[simp]
theorem ackermannCodeEquivNat_union (x y : HereditarilyFiniteTree) :
    ackermannCodeEquivNat (HereditarilyFiniteTree.union x y) =
      ackermannCodeEquivNat x ||| ackermannCodeEquivNat y := by
  refine Quotient.inductionOn₂ x y fun t₁ t₂ => ?_; exact rawUnion_code t₁ t₂

/-- Ackermann code of an intersection is the bitwise AND of the Ackermann codes. -/
@[simp]
theorem ackermannCodeEquivNat_inter (x y : HereditarilyFiniteTree) :
    ackermannCodeEquivNat (HereditarilyFiniteTree.inter x y) =
      ackermannCodeEquivNat x &&& ackermannCodeEquivNat y :=
  ackermannCodeEquivNat.apply_symm_apply _

/-- No hereditarily finite tree is a member of `empty`. -/
@[simp]
theorem HereditarilyFiniteTree.not_mem_empty (x : HereditarilyFiniteTree) :
    x ∉ HereditarilyFiniteTree.empty := by
  rw [mem_iff_testBit, ackermannCodeEquivNat_empty]; simp

/-- Membership in `singleton y` is equality with `y`. -/
@[simp]
theorem HereditarilyFiniteTree.mem_singleton (x y : HereditarilyFiniteTree) :
    x ∈ HereditarilyFiniteTree.singleton y ↔ x = y := by
  rw [mem_iff_testBit, ackermannCodeEquivNat_singleton, Nat.testBit_two_pow,
    decide_eq_true_iff, eq_comm, ackermannCodeEquivNat.injective.eq_iff]

/-- Membership in `union y z` is disjunction of memberships. -/
@[simp]
theorem HereditarilyFiniteTree.mem_union (x y z : HereditarilyFiniteTree) :
    x ∈ HereditarilyFiniteTree.union y z ↔ x ∈ y ∨ x ∈ z := by
  rw [mem_iff_testBit, mem_iff_testBit, mem_iff_testBit, ackermannCodeEquivNat_union,
    Nat.testBit_lor, Bool.or_eq_true]

/-- Membership in `inter y z` is conjunction of memberships. -/
@[simp]
theorem HereditarilyFiniteTree.mem_inter (x y z : HereditarilyFiniteTree) :
    x ∈ HereditarilyFiniteTree.inter y z ↔ x ∈ y ∧ x ∈ z := by
  rw [mem_iff_testBit, mem_iff_testBit, mem_iff_testBit, ackermannCodeEquivNat_inter,
    Nat.testBit_land, Bool.and_eq_true]

private theorem hf_union_comm (x y : HereditarilyFiniteTree) :
    HereditarilyFiniteTree.union x y = HereditarilyFiniteTree.union y x := by
  ext z; simp [or_comm]

private theorem hf_union_assoc (x y z : HereditarilyFiniteTree) :
    HereditarilyFiniteTree.union (HereditarilyFiniteTree.union x y) z =
      HereditarilyFiniteTree.union x (HereditarilyFiniteTree.union y z) := by
  ext w; simp [or_assoc]

/-- Construct a hereditarily finite tree from a list of elements. -/
def HereditarilyFiniteTree.ofList (xs : List HereditarilyFiniteTree) : HereditarilyFiniteTree :=
  xs.foldr (fun x acc => HereditarilyFiniteTree.union (HereditarilyFiniteTree.singleton x) acc)
    HereditarilyFiniteTree.empty

/-- Membership in `ofList xs` is equivalent to list membership in `xs`. -/
@[simp]
theorem HereditarilyFiniteTree.mem_ofList (x : HereditarilyFiniteTree)
    (xs : List HereditarilyFiniteTree) :
    x ∈ HereditarilyFiniteTree.ofList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [HereditarilyFiniteTree.ofList]
  | cons a as ih =>
    simp only [HereditarilyFiniteTree.ofList, List.foldr_cons, HereditarilyFiniteTree.mem_union,
      HereditarilyFiniteTree.mem_singleton, List.mem_cons]
    exact or_congr_right (by simpa [HereditarilyFiniteTree.ofList] using ih)

/-- Construct a hereditarily finite tree from a finite set of elements. -/
def HereditarilyFiniteTree.ofFinset (s : Finset HereditarilyFiniteTree) :
    HereditarilyFiniteTree :=
  have : Std.Commutative HereditarilyFiniteTree.union := ⟨hf_union_comm⟩
  have : Std.Associative HereditarilyFiniteTree.union := ⟨hf_union_assoc⟩
  Finset.fold HereditarilyFiniteTree.union HereditarilyFiniteTree.empty
    HereditarilyFiniteTree.singleton s

/-- Membership in `ofFinset s` is equivalent to finset membership in `s`. -/
@[simp]
theorem HereditarilyFiniteTree.mem_ofFinset (x : HereditarilyFiniteTree)
    (s : Finset HereditarilyFiniteTree) :
    x ∈ HereditarilyFiniteTree.ofFinset s ↔ x ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp [HereditarilyFiniteTree.ofFinset]
  | @insert a t ha ih =>
    have hfold :
        HereditarilyFiniteTree.ofFinset (insert a t) =
          HereditarilyFiniteTree.union (HereditarilyFiniteTree.singleton a)
            (HereditarilyFiniteTree.ofFinset t) := by
      unfold HereditarilyFiniteTree.ofFinset
      have : Std.Commutative HereditarilyFiniteTree.union := ⟨hf_union_comm⟩
      have : Std.Associative HereditarilyFiniteTree.union := ⟨hf_union_assoc⟩
      exact Finset.fold_insert ha
    rw [hfold, HereditarilyFiniteTree.mem_union, HereditarilyFiniteTree.mem_singleton, ih,
      Finset.mem_insert]

/-- Membership strictly decreases the Ackermann binary code. -/
theorem ackermannCode_lt_of_mem {x y : HereditarilyFiniteTree} (h : x ∈ y) :
    ackermannCodeEquivNat x < ackermannCodeEquivNat y :=
  rawCode_lt_of_testBit ((mem_iff_testBit x y).mp h)

/-- Membership on `HereditarilyFiniteTree` is well-founded. -/
theorem mem_wf : WellFounded HereditarilyFiniteTree.Mem :=
  Subrelation.wf (fun h => ackermannCode_lt_of_mem h)
    (InvImage.wf ackermannCodeEquivNat Nat.lt_wfRel.wf)

/-- Strong well-founded epsilon-induction principle on hereditarily finite trees. -/
def HereditarilyFiniteTree.epsilonInduction {P : HereditarilyFiniteTree → Sort*}
    (ih : ∀ y, (∀ x, x ∈ y → P x) → P y) (x : HereditarilyFiniteTree) : P x :=
  mem_wf.fix ih x

/-- Constructive `Encodable` instance on `HereditarilyFiniteTree` via Ackermann coding. -/
instance instEncodableHereditarilyFiniteTree : Encodable HereditarilyFiniteTree :=
  Encodable.ofEquiv ℕ ackermannCodeEquivNat

/-- Constructive `Primcodable` instance on `HereditarilyFiniteTree` via Ackermann coding. -/
instance instPrimcodableHereditarilyFiniteTree : Primcodable HereditarilyFiniteTree :=
  Primcodable.ofEquiv ℕ ackermannCodeEquivNat

private theorem nat_pow_eq_iterate (a b : ℕ) :
    a ^ b = (fun x => x * a)^[b] 1 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ, Function.iterate_succ_apply', ih]

private theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec (fun p : ℕ × ℕ => (fun x => x * p.1)^[p.2] 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact h.of_eq fun p => (nat_pow_eq_iterate p.1 p.2).symm

/-- Ackermann membership bit-testing `(x, y) ↦ Nat.testBit y x` is primitive recursive. -/
theorem ackermannMemBit_primrec :
    Primrec (fun p : ℕ × ℕ => Nat.testBit p.2 p.1) := by
  have heq : (fun p : ℕ × ℕ => Nat.testBit p.2 p.1) =
      (fun p : ℕ × ℕ => decide ((p.2 / 2 ^ p.1) % 2 = 1)) := by
    funext ⟨x, y⟩; rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [heq]
  exact (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.snd
    (nat_pow_primrec.comp (Primrec.const 2) Primrec.fst)) (Primrec.const 2))
    (Primrec.const 1)).decide

/-- Membership on `HereditarilyFiniteTree` is a primitive recursive relation. -/
theorem hereditarilyFiniteTree_mem_primrec :
    PrimrecRel HereditarilyFiniteTree.Mem := by
  have hcode : Primrec ackermannCodeEquivNat := by
    change Primrec (fun x : HereditarilyFiniteTree => Encodable.encode x)
    exact Primrec.encode
  have hbit : Primrec (fun p : HereditarilyFiniteTree × HereditarilyFiniteTree =>
      Nat.testBit (ackermannCodeEquivNat p.2) (ackermannCodeEquivNat p.1)) :=
    ackermannMemBit_primrec.comp ((hcode.comp Primrec.fst).pair (hcode.comp Primrec.snd))
  exact (Primrec.eq.comp hbit (Primrec.const true)).of_eq fun p => (mem_iff_testBit p.1 p.2).symm

/-! ## Section 2: Prefix-Free Elias Gamma and Elias Delta Self-Delimiting Codes -/

private def bitsMSB (k m : ℕ) : List Bool :=
  (List.range k).map fun i => Nat.testBit m (k - 1 - i)

private theorem bitsMSB_length (k m : ℕ) : (bitsMSB k m).length = k := by
  simp [bitsMSB]

private theorem bitsMSB_zero (m : ℕ) : bitsMSB 0 m = [] := rfl

private theorem bitsMSB_succ (k m : ℕ) :
    bitsMSB (k + 1) m = bitsMSB k (m / 2) ++ [decide (m % 2 = 1)] := by
  simp only [bitsMSB, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hlt : i < k := List.mem_range.mp hi
    have hsub : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    rw [hsub, Nat.testBit_succ]
  · simp [Nat.testBit_zero]

private def stepMSB (acc : ℕ) (b : Bool) : ℕ :=
  2 * acc + if b then 1 else 0

private theorem stepMSB_eq (acc : ℕ) (b : Bool) :
    stepMSB acc b = 2 * acc + if b then 1 else 0 := rfl

private theorem mod_eq_sub_of_lt {a b k c : ℕ} (h : a = b + k * c) (hb : b < k) : a % k = b := by
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem foldl_stepMSB_bitsMSB (k m init : ℕ) :
    (bitsMSB k m).foldl stepMSB init = init * 2 ^ k + m % 2 ^ k := by
  induction k generalizing m init with
  | zero => simp [bitsMSB_zero, Nat.mod_one]
  | succ k ih =>
    rw [bitsMSB_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, stepMSB_eq]
    have hbit : (if decide (m % 2 = 1) = true then 1 else 0) = m % 2 := by
      have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
      by_cases h : m % 2 = 1
      · simp [h]
      · simp [h]; omega
    have hdivmod : m % 2 ^ (k + 1) = 2 * ((m / 2) % 2 ^ k) + m % 2 := by
      have h1 : m = 2 * (m / 2) + m % 2 := by have := Nat.div_add_mod m 2; omega
      have h2 : m / 2 = 2 ^ k * (m / 2 / 2 ^ k) + (m / 2) % 2 ^ k := by
        have := Nat.div_add_mod (m / 2) (2 ^ k); omega
      have h3 : m = (2 * ((m / 2) % 2 ^ k) + m % 2) + 2 ^ (k + 1) * (m / 2 / 2 ^ k) := by
        rw [pow_succ']; linarith
      have hlt : 2 * ((m / 2) % 2 ^ k) + m % 2 < 2 ^ (k + 1) := by
        have ha : (m / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow_pos (by decide) k)
        have hb : m % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [pow_succ']; omega
      exact mod_eq_sub_of_lt h3 hlt
    rw [hbit, hdivmod, pow_succ']; ring

private theorem foldl_stepMSB_bitsMSB_log2 (n : ℕ) :
    (bitsMSB (Nat.log2 (n + 1)) (n + 1)).foldl stepMSB 1 = n + 1 := by
  rw [foldl_stepMSB_bitsMSB, one_mul]
  have hge : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := by
    rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) (n + 1)
  have hsub : (n + 1) % 2 ^ Nat.log2 (n + 1) = n + 1 - 2 ^ Nat.log2 (n + 1) := by
    have h1 : n + 1 - 2 ^ Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) := by
      rw [pow_succ'] at hlt; omega
    have h2 : n + 1 = (n + 1 - 2 ^ Nat.log2 (n + 1)) + 2 ^ Nat.log2 (n + 1) * 1 := by
      rw [mul_one, Nat.sub_add_cancel hge]
    exact mod_eq_sub_of_lt h2 h1
  rw [hsub]; omega

private def countLeadingFalse : List Bool → ℕ × List Bool
  | false :: rest => let p := countLeadingFalse rest; (p.1 + 1, p.2)
  | bs => (0, bs)

private theorem countLeadingFalse_replicate_false (k : ℕ) (xs : List Bool) :
    countLeadingFalse (List.replicate k false ++ true :: xs) = (k, true :: xs) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countLeadingFalse, ih]

/-- Prefix-free Elias gamma encoding of `n : ℕ` (encoding `n + 1` as `k = ⌊log₂(n+1)⌋` unary
zeros, a leading `true` bit, and the `k` lower binary bits of `n + 1` in MSB-first order). -/
def eliasGammaEncode (n : ℕ) : List Bool :=
  let k := Nat.log2 (n + 1)
  List.replicate k false ++ true :: bitsMSB k (n + 1)

/-- Streaming self-delimiting decoder step for Elias gamma codes. -/
def eliasGammaDecodeStep (bs : List Bool) : Option (ℕ × List Bool) :=
  let p := countLeadingFalse bs
  match p.2 with
  | true :: payloadRest =>
      if p.1 ≤ payloadRest.length then
        some ((payloadRest.take p.1).foldl stepMSB 1 - 1, payloadRest.drop p.1)
      else none
  | _ => none

/-- Exact self-delimiting round-trip for Elias gamma coding. -/
@[simp]
theorem eliasGammaDecodeStep_append (n : ℕ) (rest : List Bool) :
    eliasGammaDecodeStep (eliasGammaEncode n ++ rest) = some (n, rest) := by
  unfold eliasGammaEncode eliasGammaDecodeStep
  rw [List.append_assoc, List.cons_append, countLeadingFalse_replicate_false]
  have hlen : (bitsMSB (Nat.log2 (n + 1)) (n + 1)).length = Nat.log2 (n + 1) :=
    bitsMSB_length _ _
  have hle : Nat.log2 (n + 1) ≤ (bitsMSB (Nat.log2 (n + 1)) (n + 1) ++ rest).length := by
    simp [hlen]
  simp only [hle, ↓reduceIte]
  rw [List.take_left' hlen, List.drop_left' hlen, foldl_stepMSB_bitsMSB_log2]; simp

/-- Exact sharp bit-length formula for Elias gamma encoding: `2 * ⌊log₂(n + 1)⌋ + 1`. -/
@[simp]
theorem eliasGammaEncode_length (n : ℕ) :
    (eliasGammaEncode n).length = 2 * Nat.log2 (n + 1) + 1 := by
  simp only [eliasGammaEncode, List.length_append, List.length_replicate, List.length_cons,
    bitsMSB_length]; omega

/-- Elias gamma coding is prefix-free. -/
theorem eliasGammaEncode_prefixFree {m n : ℕ}
    (h : eliasGammaEncode m <+: eliasGammaEncode n) : m = n := by
  rcases h with ⟨r, hr⟩
  have hdec := congrArg eliasGammaDecodeStep hr
  rw [eliasGammaDecodeStep_append, ← List.append_nil (eliasGammaEncode n),
    eliasGammaDecodeStep_append] at hdec
  exact (Prod.mk.inj (Option.some.inj hdec)).1

/-- Elias gamma encoding is injective. -/
theorem eliasGammaEncode_injective : Function.Injective eliasGammaEncode :=
  fun _ _ h => eliasGammaEncode_prefixFree ⟨[], by simpa using h⟩

/-- Prefix-free Elias delta encoding of `n : ℕ`: the Elias gamma code of `k = ⌊log₂(n + 1)⌋`
followed by the `k` lower binary bits of `n + 1` in MSB-first order. -/
def eliasDeltaEncode (n : ℕ) : List Bool :=
  let k := Nat.log2 (n + 1)
  eliasGammaEncode k ++ bitsMSB k (n + 1)

/-- Streaming self-delimiting decoder step for Elias delta codes. -/
def eliasDeltaDecodeStep (bs : List Bool) : Option (ℕ × List Bool) :=
  match eliasGammaDecodeStep bs with
  | some (k, afterLen) =>
      if k ≤ afterLen.length then
        some ((afterLen.take k).foldl stepMSB 1 - 1, afterLen.drop k)
      else none
  | none => none

/-- Exact self-delimiting round-trip for Elias delta coding. -/
@[simp]
theorem eliasDeltaDecodeStep_append (n : ℕ) (rest : List Bool) :
    eliasDeltaDecodeStep (eliasDeltaEncode n ++ rest) = some (n, rest) := by
  unfold eliasDeltaEncode eliasDeltaDecodeStep
  rw [List.append_assoc, eliasGammaDecodeStep_append]
  have hlen : (bitsMSB (Nat.log2 (n + 1)) (n + 1)).length = Nat.log2 (n + 1) :=
    bitsMSB_length _ _
  have hle : Nat.log2 (n + 1) ≤ (bitsMSB (Nat.log2 (n + 1)) (n + 1) ++ rest).length := by
    simp [hlen]
  simp only [hle, ↓reduceIte]
  rw [List.take_left' hlen, List.drop_left' hlen, foldl_stepMSB_bitsMSB_log2]; simp

/-- Exact sharp bit-length formula for Elias delta encoding. -/
@[simp]
theorem eliasDeltaEncode_length (n : ℕ) :
    (eliasDeltaEncode n).length =
      Nat.log2 (n + 1) + 2 * Nat.log2 (Nat.log2 (n + 1) + 1) + 1 := by
  simp only [eliasDeltaEncode, List.length_append, eliasGammaEncode_length, bitsMSB_length]; omega

/-- Elias delta coding is prefix-free. -/
theorem eliasDeltaEncode_prefixFree {m n : ℕ}
    (h : eliasDeltaEncode m <+: eliasDeltaEncode n) : m = n := by
  rcases h with ⟨r, hr⟩
  have hdec := congrArg eliasDeltaDecodeStep hr
  rw [eliasDeltaDecodeStep_append, ← List.append_nil (eliasDeltaEncode n),
    eliasDeltaDecodeStep_append] at hdec
  exact (Prod.mk.inj (Option.some.inj hdec)).1

/-- Elias delta encoding is injective. -/
theorem eliasDeltaEncode_injective : Function.Injective eliasDeltaEncode :=
  fun _ _ h => eliasDeltaEncode_prefixFree ⟨[], by simpa using h⟩

/-! ## Section 3: Self-Delimiting Pair and Sequence Coding, and Encodable Combinators -/

/-- Self-delimiting Elias gamma encoding of a pair of natural numbers. -/
def eliasGammaPairEncode (a b : ℕ) : List Bool := eliasGammaEncode a ++ eliasGammaEncode b

/-- Streaming self-delimiting decoder step for Elias gamma pair codes. -/
def eliasGammaPairDecodeStep (bs : List Bool) : Option ((ℕ × ℕ) × List Bool) :=
  match eliasGammaDecodeStep bs with
  | some (a, rest₁) =>
      match eliasGammaDecodeStep rest₁ with
      | some (b, rest₂) => some ((a, b), rest₂)
      | none => none
  | none => none

/-- Exact self-delimiting round-trip for Elias gamma pair coding. -/
@[simp]
theorem eliasGammaPairDecodeStep_append (a b : ℕ) (rest : List Bool) :
    eliasGammaPairDecodeStep (eliasGammaPairEncode a b ++ rest) = some ((a, b), rest) := by
  simp [eliasGammaPairEncode, eliasGammaPairDecodeStep, List.append_assoc]

/-- Exact sharp bit-length formula for Elias gamma pair encoding. -/
@[simp]
theorem eliasGammaPairEncode_length (a b : ℕ) :
    (eliasGammaPairEncode a b).length = 2 * Nat.log2 (a + 1) + 2 * Nat.log2 (b + 1) + 2 := by
  simp only [eliasGammaPairEncode, List.length_append, eliasGammaEncode_length]; omega

/-- Elias gamma pair coding is prefix-free. -/
theorem eliasGammaPairEncode_prefixFree {a₁ b₁ a₂ b₂ : ℕ}
    (h : eliasGammaPairEncode a₁ b₁ <+: eliasGammaPairEncode a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h with ⟨r, hr⟩
  have hdec := congrArg eliasGammaPairDecodeStep hr
  rw [eliasGammaPairDecodeStep_append, ← List.append_nil (eliasGammaPairEncode a₂ b₂),
    eliasGammaPairDecodeStep_append] at hdec
  exact Prod.mk.inj (Prod.mk.inj (Option.some.inj hdec)).1

private def decodeMany (step : List Bool → Option (ℕ × List Bool)) :
    ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
      match step bs with
      | some (x, rest₁) =>
          match decodeMany step k rest₁ with
          | some (xs, rest₂) => some (x :: xs, rest₂)
          | none => none
      | none => none

private theorem decodeMany_flatMap {enc : ℕ → List Bool}
    {step : List Bool → Option (ℕ × List Bool)}
    (hstep : ∀ n rest, step (enc n ++ rest) = some (n, rest))
    (xs : List ℕ) (rest : List Bool) :
    decodeMany step xs.length (xs.flatMap enc ++ rest) = some (xs, rest) := by
  induction xs generalizing rest with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeMany, hstep, ih]

/-- Self-delimiting Elias gamma encoding of a finite sequence of natural numbers:
prefix-encoded length followed by concatenated element codes. -/
def eliasGammaSeqEncode (xs : List ℕ) : List Bool :=
  eliasGammaEncode xs.length ++ xs.flatMap eliasGammaEncode

/-- Streaming self-delimiting decoder step for Elias gamma sequence codes. -/
def eliasGammaSeqDecodeStep (bs : List Bool) : Option (List ℕ × List Bool) :=
  match eliasGammaDecodeStep bs with
  | some (k, rest) => decodeMany eliasGammaDecodeStep k rest
  | none => none

/-- Exact self-delimiting round-trip for Elias gamma sequence coding. -/
@[simp]
theorem eliasGammaSeqDecodeStep_append (xs : List ℕ) (rest : List Bool) :
    eliasGammaSeqDecodeStep (eliasGammaSeqEncode xs ++ rest) = some (xs, rest) := by
  unfold eliasGammaSeqEncode eliasGammaSeqDecodeStep
  rw [List.append_assoc, eliasGammaDecodeStep_append]
  exact decodeMany_flatMap eliasGammaDecodeStep_append xs rest

/-- Elias gamma sequence coding is prefix-free. -/
theorem eliasGammaSeqEncode_prefixFree {xs ys : List ℕ}
    (h : eliasGammaSeqEncode xs <+: eliasGammaSeqEncode ys) : xs = ys := by
  rcases h with ⟨r, hr⟩
  have hdec := congrArg eliasGammaSeqDecodeStep hr
  rw [eliasGammaSeqDecodeStep_append, ← List.append_nil (eliasGammaSeqEncode ys),
    eliasGammaSeqDecodeStep_append] at hdec
  exact (Prod.mk.inj (Option.some.inj hdec)).1

private theorem length_flatMap_eliasGamma (xs : List ℕ) :
    (xs.flatMap eliasGammaEncode).length =
      xs.length + 2 * (xs.map fun x => Nat.log2 (x + 1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, eliasGammaEncode_length, ih,
      List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Exact bit-length equation for Elias gamma sequence coding. -/
theorem eliasGammaSeqEncode_length (xs : List ℕ) :
    (eliasGammaSeqEncode xs).length =
      (2 * Nat.log2 (xs.length + 1) + 1) + xs.length +
        2 * (xs.map fun x => Nat.log2 (x + 1)).sum := by
  simp only [eliasGammaSeqEncode, List.length_append, eliasGammaEncode_length,
    length_flatMap_eliasGamma]; omega

private theorem natLog2_add_one_le (n : ℕ) : Nat.log2 (n + 1) ≤ n := by
  rw [Nat.log2_eq_log_two]
  have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (Nat.succ_ne_zero n); omega

/-- Sharp linear bit-length upper bound for Elias gamma sequence coding. -/
theorem eliasGammaSeqEncode_length_le (xs : List ℕ) :
    (eliasGammaSeqEncode xs).length ≤
      3 * xs.length + 1 + 2 * (xs.map fun x => Nat.log2 (x + 1)).sum := by
  rw [eliasGammaSeqEncode_length]
  have hlog : Nat.log2 (xs.length + 1) ≤ xs.length := natLog2_add_one_le xs.length; omega

/-- Payload decomposition of `eliasGammaSeqEncode` on a concatenated list `xs ++ ys`. -/
theorem eliasGammaSeqEncode_append_payload (xs ys : List ℕ) :
    eliasGammaSeqEncode (xs ++ ys) =
      eliasGammaEncode (xs.length + ys.length) ++
        xs.flatMap eliasGammaEncode ++ ys.flatMap eliasGammaEncode := by
  simp [eliasGammaSeqEncode, List.flatMap_append, List.append_assoc]

private theorem natLog2_add_add_one_le (a b : ℕ) :
    Nat.log2 (a + b + 1) ≤ Nat.log2 (a + 1) + Nat.log2 (b + 1) := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  set k₁ := Nat.log 2 (a + 1); set k₂ := Nat.log 2 (b + 1)
  have ha : a + 1 < 2 ^ (k₁ + 1) := Nat.lt_pow_succ_log_self (by decide) (a + 1)
  have hb : b + 1 < 2 ^ (k₂ + 1) := Nat.lt_pow_succ_log_self (by decide) (b + 1)
  have hmul : 2 ^ k₁ + 2 ^ k₂ ≤ 2 ^ k₁ * 2 ^ k₂ + 1 := by
    have h1 : (1 : ℤ) ≤ 2 ^ k₁ := by exact_mod_cast Nat.one_le_pow k₁ 2 (by decide)
    have h2 : (1 : ℤ) ≤ 2 ^ k₂ := by exact_mod_cast Nat.one_le_pow k₂ 2 (by decide)
    have hint : (2 : ℤ) ^ k₁ + 2 ^ k₂ ≤ 2 ^ k₁ * 2 ^ k₂ + 1 := by nlinarith
    exact_mod_cast hint
  have hsum : 2 ^ (k₁ + 1) + 2 ^ (k₂ + 1) ≤ 2 ^ (k₁ + k₂ + 1) + 2 := by
    have hpow : 2 ^ (k₁ + k₂ + 1) = 2 * (2 ^ k₁ * 2 ^ k₂) := by rw [pow_succ', pow_add]
    have hp1 : 2 ^ (k₁ + 1) = 2 * 2 ^ k₁ := by rw [pow_succ']
    have hp2 : 2 ^ (k₂ + 1) = 2 * 2 ^ k₂ := by rw [pow_succ']
    omega
  have hlt : a + b + 1 < 2 ^ (k₁ + k₂ + 1) := by omega
  have hloglt : Nat.log 2 (a + b + 1) < k₁ + k₂ + 1 := Nat.log_lt_of_lt_pow (by omega) hlt; omega

/-- Subadditivity of Elias gamma sequence code lengths under list concatenation. -/
theorem eliasGammaSeqEncode_append_length_le (xs ys : List ℕ) :
    (eliasGammaSeqEncode (xs ++ ys)).length ≤
      (eliasGammaSeqEncode xs).length + (eliasGammaSeqEncode ys).length := by
  rw [eliasGammaSeqEncode_length, eliasGammaSeqEncode_length, eliasGammaSeqEncode_length,
    List.length_append, List.map_append, List.sum_append]
  have hsub := natLog2_add_add_one_le xs.length ys.length; omega

/-- Streaming concatenation compatibility: decoding two back-to-back Elias gamma sequence codes
peels off the first sequence and leaves the second sequence code intact for the next step. -/
theorem eliasGammaSeqDecodeStep_concat (xs ys : List ℕ) (rest : List Bool) :
    eliasGammaSeqDecodeStep (eliasGammaSeqEncode xs ++ eliasGammaSeqEncode ys ++ rest) =
      some (xs, eliasGammaSeqEncode ys ++ rest) := by
  rw [List.append_assoc, eliasGammaSeqDecodeStep_append]

/-- Self-delimiting Elias delta encoding of a finite sequence of natural numbers. -/
def eliasDeltaSeqEncode (xs : List ℕ) : List Bool :=
  eliasDeltaEncode xs.length ++ xs.flatMap eliasDeltaEncode

/-- Streaming self-delimiting decoder step for Elias delta sequence codes. -/
def eliasDeltaSeqDecodeStep (bs : List Bool) : Option (List ℕ × List Bool) :=
  match eliasDeltaDecodeStep bs with
  | some (k, rest) => decodeMany eliasDeltaDecodeStep k rest
  | none => none

/-- Exact self-delimiting round-trip for Elias delta sequence coding. -/
@[simp]
theorem eliasDeltaSeqDecodeStep_append (xs : List ℕ) (rest : List Bool) :
    eliasDeltaSeqDecodeStep (eliasDeltaSeqEncode xs ++ rest) = some (xs, rest) := by
  unfold eliasDeltaSeqEncode eliasDeltaSeqDecodeStep
  rw [List.append_assoc, eliasDeltaDecodeStep_append]
  exact decodeMany_flatMap eliasDeltaDecodeStep_append xs rest

/-- Elias delta sequence coding is prefix-free. -/
theorem eliasDeltaSeqEncode_prefixFree {xs ys : List ℕ}
    (h : eliasDeltaSeqEncode xs <+: eliasDeltaSeqEncode ys) : xs = ys := by
  rcases h with ⟨r, hr⟩
  have hdec := congrArg eliasDeltaSeqDecodeStep hr
  rw [eliasDeltaSeqDecodeStep_append, ← List.append_nil (eliasDeltaSeqEncode ys),
    eliasDeltaSeqDecodeStep_append] at hdec
  exact (Prod.mk.inj (Option.some.inj hdec)).1

/-- Streaming concatenation compatibility for Elias delta sequence codes. -/
theorem eliasDeltaSeqDecodeStep_concat (xs ys : List ℕ) (rest : List Bool) :
    eliasDeltaSeqDecodeStep (eliasDeltaSeqEncode xs ++ eliasDeltaSeqEncode ys ++ rest) =
      some (xs, eliasDeltaSeqEncode ys ++ rest) := by
  rw [List.append_assoc, eliasDeltaSeqDecodeStep_append]

private theorem length_flatMap_eliasDelta (xs : List ℕ) :
    (xs.flatMap eliasDeltaEncode).length =
      xs.length + (xs.map fun x => Nat.log2 (x + 1)).sum +
        2 * (xs.map fun x => Nat.log2 (Nat.log2 (x + 1) + 1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, eliasDeltaEncode_length, ih,
      List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Exact bit-length equation for Elias delta sequence coding. -/
theorem eliasDeltaSeqEncode_length (xs : List ℕ) :
    (eliasDeltaSeqEncode xs).length =
      Nat.log2 (xs.length + 1) + 2 * Nat.log2 (Nat.log2 (xs.length + 1) + 1) + 1 +
        xs.length + (xs.map fun x => Nat.log2 (x + 1)).sum +
        2 * (xs.map fun x => Nat.log2 (Nat.log2 (x + 1) + 1)).sum := by
  simp only [eliasDeltaSeqEncode, List.length_append, eliasDeltaEncode_length,
    length_flatMap_eliasDelta]; omega

/-- Sharp linear bit-length upper bound for Elias delta sequence coding. -/
theorem eliasDeltaSeqEncode_length_le (xs : List ℕ) :
    (eliasDeltaSeqEncode xs).length ≤
      4 * xs.length + 1 + 3 * (xs.map fun x => Nat.log2 (x + 1)).sum := by
  rw [eliasDeltaSeqEncode_length]
  have hsum :
      (xs.map fun x => Nat.log2 (Nat.log2 (x + 1) + 1)).sum ≤
        (xs.map fun x => Nat.log2 (x + 1)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := natLog2_add_one_le (Nat.log2 (x + 1)); omega
  have h1 := natLog2_add_one_le xs.length
  have h2 := natLog2_add_one_le (Nat.log2 (xs.length + 1))
  omega

private theorem foldl_stepMSB_bounds (bs : List Bool) (init : ℕ) :
    init * 2 ^ bs.length ≤ bs.foldl stepMSB init ∧
      bs.foldl stepMSB init < (init + 1) * 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ, stepMSB_eq]
    cases b <;> simp <;> constructor <;> linarith

private theorem bitsMSB_foldl_stepMSB (bs : List Bool) (init : ℕ) :
    bitsMSB bs.length (bs.foldl stepMSB init) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, bitsMSB_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, stepMSB_eq]
    have hdiv : (2 * bs.foldl stepMSB init + if b then 1 else 0) / 2 =
        bs.foldl stepMSB init := by
      cases b
      · simp
      · simp; omega
    have hmod : decide ((2 * bs.foldl stepMSB init + if b then 1 else 0) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih]

private theorem bitsEquivNat_toFun_add_one (bs : List Bool) :
    Nat.log2 (bs.foldl stepMSB 1) = bs.length ∧
      bs.foldl stepMSB 1 < 2 ^ (bs.length + 1) ∧ 1 ≤ bs.foldl stepMSB 1 := by
  have ⟨hlo, hhi⟩ := foldl_stepMSB_bounds bs 1
  have hpos : 1 ≤ bs.foldl stepMSB 1 :=
    le_trans (by simpa using Nat.one_le_pow bs.length 2 (by decide)) hlo
  have hlt : bs.foldl stepMSB 1 < 2 ^ (bs.length + 1) := by rw [pow_succ']; omega
  have hlog : Nat.log2 (bs.foldl stepMSB 1) = bs.length := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hlo) (by simpa [pow_succ'] using hhi)
  exact ⟨hlog, hlt, hpos⟩

/-- Bijective encoding of bitstrings into natural numbers by prepending a leading `true` bit
and subtracting `1`. -/
def bitsEquivNat : List Bool ≃ ℕ where
  toFun bs := bs.foldl stepMSB 1 - 1
  invFun n := bitsMSB (Nat.log2 (n + 1)) (n + 1)
  left_inv bs := by
    have ⟨hlog, _, hpos⟩ := bitsEquivNat_toFun_add_one bs
    have hadd : bs.foldl stepMSB 1 - 1 + 1 = bs.foldl stepMSB 1 := by omega
    change bitsMSB (Nat.log2 (bs.foldl stepMSB 1 - 1 + 1)) (bs.foldl stepMSB 1 - 1 + 1) = bs
    rw [hadd, hlog, bitsMSB_foldl_stepMSB]
  right_inv n := by
    change (bitsMSB (Nat.log2 (n + 1)) (n + 1)).foldl stepMSB 1 - 1 = n
    rw [foldl_stepMSB_bitsMSB_log2]; omega

/-- The integer code `bitsEquivNat bs` has exact binary length `bs.length` after adding `1`. -/
@[simp]
theorem log2_bitsEquivNat_add_one (bs : List Bool) :
    Nat.log2 (bitsEquivNat bs + 1) = bs.length := by
  have ⟨hlog, _, hpos⟩ := bitsEquivNat_toFun_add_one bs
  change Nat.log2 (bs.foldl stepMSB 1 - 1 + 1) = bs.length
  have hadd : bs.foldl stepMSB 1 - 1 + 1 = bs.foldl stepMSB 1 := by omega
  rw [hadd, hlog]

/-- Sharp exponential upper bound for `bitsEquivNat bs`. -/
theorem bitsEquivNat_lt_two_pow (bs : List Bool) :
    bitsEquivNat bs + 1 < 2 ^ (bs.length + 1) := by
  have ⟨_, hlt, hpos⟩ := bitsEquivNat_toFun_add_one bs
  change bs.foldl stepMSB 1 - 1 + 1 < 2 ^ (bs.length + 1)
  omega

/-- Constructive `Encodable` combinator induced by any self-delimiting prefix-free bitstring
encoder and streaming decoder. -/
@[instance_reducible]
def encodableOfPrefixCode {α : Type*} (enc : α → List Bool)
    (decStep : List Bool → Option (α × List Bool))
    (hround : ∀ a rest, decStep (enc a ++ rest) = some (a, rest)) : Encodable α where
  encode a := bitsEquivNat (enc a)
  decode n := (decStep (bitsEquivNat.symm n)).map Prod.fst
  encodek a := by
    rw [bitsEquivNat.symm_apply_apply]
    have h := hround a []
    rw [List.append_nil] at h; rw [h]; rfl

/-- Exact bit-length of codes produced by `encodableOfPrefixCode`. -/
theorem encodableOfPrefixCode_encode_length {α : Type*} (enc : α → List Bool)
    (decStep : List Bool → Option (α × List Bool))
    (hround : ∀ a rest, decStep (enc a ++ rest) = some (a, rest)) (a : α) :
    Nat.log2 (@Encodable.encode α (encodableOfPrefixCode enc decStep hround) a + 1) =
      (enc a).length := log2_bitsEquivNat_add_one (enc a)

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

/-- The floor base-2 logarithm `Nat.log2` is primitive recursive. -/
theorem natLog2_primrec : Primrec Nat.log2 := by
  have heq : Nat.log2 = fun n =>
      ((List.range n).filter (fun k => decide (2 ^ (k + 1) ≤ n))).length := by
    funext n
    cases n with
    | zero => simp
    | succ m =>
      have hfilt :
          (List.range (m + 1)).filter (fun k => decide (2 ^ (k + 1) ≤ m + 1)) =
            List.range (Nat.log2 (m + 1)) := by
        have hlt : Nat.log2 (m + 1) ≤ m + 1 := by have := natLog2_add_one_le m; omega
        have hsplit : List.range (m + 1) = List.range (Nat.log2 (m + 1)) ++
            (List.range (m + 1 - Nat.log2 (m + 1))).map (Nat.log2 (m + 1) + ·) := by
          have h := list_range_add (Nat.log2 (m + 1)) (m + 1 - Nat.log2 (m + 1))
          rwa [Nat.add_sub_of_le hlt] at h
        rw [hsplit, List.filter_append]
        have hleft :
            (List.range (Nat.log2 (m + 1))).filter (fun k => decide (2 ^ (k + 1) ≤ m + 1)) =
              List.range (Nat.log2 (m + 1)) := by
          rw [List.filter_eq_self]
          intro k hk
          rw [List.mem_range, Nat.log2_eq_log_two] at hk
          rw [decide_eq_true_iff]
          exact Nat.pow_le_of_le_log (Nat.succ_ne_zero m) hk
        have hright :
            ((List.range (m + 1 - Nat.log2 (m + 1))).map (Nat.log2 (m + 1) + ·)).filter
              (fun k => decide (2 ^ (k + 1) ≤ m + 1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          rw [List.mem_map] at hk
          rcases hk with ⟨j, -, rfl⟩
          rw [decide_eq_true_iff]
          intro hle
          have hlog : Nat.log2 (m + 1) + j + 1 ≤ Nat.log 2 (m + 1) :=
            Nat.le_log_of_pow_le (by decide) hle
          rw [Nat.log2_eq_log_two] at hlog; omega
        rw [hleft, hright, List.append_nil]
      rw [hfilt, List.length_range]
  rw [heq]
  have hrel : PrimrecRel (fun k n : ℕ => 2 ^ (k + 1) ≤ n) :=
    Primrec.nat_le.comp (nat_pow_primrec.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
      Primrec.snd
  exact Primrec.list_length.comp
    ((PrimrecRel.listFilter hrel).comp Primrec.list_range Primrec.id)

private theorem bitsMSB_primrec : Primrec₂ bitsMSB := by
  change Primrec (fun p : ℕ × ℕ => (List.range p.1).map (fun i => Nat.testBit p.2 (p.1 - 1 - i)))
  have hsub : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.1 - 1 - q.2) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))
      Primrec.snd
  have hbit : Primrec₂ (fun (p : ℕ × ℕ) (i : ℕ) => Nat.testBit p.2 (p.1 - 1 - i)) :=
    ackermannMemBit_primrec.comp (hsub.pair (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit

private theorem replicate_false_primrec : Primrec (fun k : ℕ => List.replicate k false) := by
  have heq : (fun k : ℕ => List.replicate k false) =
      fun k : ℕ => (List.range k).map (fun _ => false) := by
    funext k; apply List.ext_getElem <;> simp
  rw [heq]; exact Primrec.list_map Primrec.list_range (Primrec.const false)

/-- Elias gamma encoding is primitive recursive. -/
theorem eliasGammaEncode_primrec : Primrec eliasGammaEncode := by
  have hk : Primrec (fun n : ℕ => Nat.log2 (n + 1)) := natLog2_primrec.comp Primrec.succ
  exact Primrec.list_append.comp (replicate_false_primrec.comp hk)
    (Primrec.list_cons.comp (Primrec.const true) (bitsMSB_primrec.comp hk Primrec.succ))

/-- Elias delta encoding is primitive recursive. -/
theorem eliasDeltaEncode_primrec : Primrec eliasDeltaEncode := by
  have hk : Primrec (fun n : ℕ => Nat.log2 (n + 1)) := natLog2_primrec.comp Primrec.succ
  exact Primrec.list_append.comp (eliasGammaEncode_primrec.comp hk)
    (bitsMSB_primrec.comp hk Primrec.succ)

/-- Elias gamma pair encoding is primitive recursive. -/
theorem eliasGammaPairEncode_primrec : Primrec₂ eliasGammaPairEncode :=
  Primrec.list_append.comp
    (eliasGammaEncode_primrec.comp Primrec.fst) (eliasGammaEncode_primrec.comp Primrec.snd)

/-- Elias gamma sequence encoding is primitive recursive. -/
theorem eliasGammaSeqEncode_primrec : Primrec eliasGammaSeqEncode :=
  Primrec.list_append.comp
    (eliasGammaEncode_primrec.comp Primrec.list_length)
    (Primrec.list_flatMap Primrec.id (eliasGammaEncode_primrec.comp Primrec.snd))

/-- Elias delta sequence encoding is primitive recursive. -/
theorem eliasDeltaSeqEncode_primrec : Primrec eliasDeltaSeqEncode :=
  Primrec.list_append.comp
    (eliasDeltaEncode_primrec.comp Primrec.list_length)
    (Primrec.list_flatMap Primrec.id (eliasDeltaEncode_primrec.comp Primrec.snd))

/-! ## Section 4: Gödel's β-Function Lemma and Non-Vacuity Witnesses -/

/-- Gödel's `β`-function `β(c, d, i) = c mod (1 + (i + 1) * d)`. -/
def godelBeta (c d i : ℕ) : ℕ := c % (1 + (i + 1) * d)

/-- Evaluation equation for Gödel's `β`-function. -/
@[simp]
theorem godelBeta_apply (c d i : ℕ) : godelBeta c d i = c % (1 + (i + 1) * d) := by rfl

/-- Gödel's `β`-function is primitive recursive. -/
theorem godelBeta_primrec :
    Primrec (fun p : (ℕ × ℕ) × ℕ => godelBeta p.1.1 p.1.2 p.2) :=
  Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))

private theorem getElem_le_foldr_max (xs : List ℕ) :
    ∀ i (hi : i < xs.length), xs[i] ≤ xs.foldr max 0 := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ, List.foldr_cons]
      exact le_trans (ih j (Nat.lt_of_succ_lt_succ hi)) (le_max_right a _)

/-- Gödel's `β`-function lemma: every finite list `xs : List ℕ` is represented by some pair
`(c, d)` via `godelBeta c d i = xs[i]`, constructed by the Chinese Remainder Theorem on
pairwise coprime moduli `1 + (i + 1) * d` with `d = (max xs.length (xs.foldr max 0))!`. -/
theorem godelBeta_lemma (xs : List ℕ) :
    ∃ c d : ℕ, ∀ i (hi : i < xs.length), godelBeta c d i = xs[i] := by
  let M : ℕ := max xs.length (xs.foldr max 0)
  let d : ℕ := M.factorial
  let s : ℕ → ℕ := fun i => 1 + (i + 1) * d
  have hcop : (List.range xs.length).Pairwise (Function.onFun Nat.Coprime s) := by
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    have hdvd : (j + 1) - (i + 1) ∣ d :=
      Nat.dvd_factorial (by omega) (le_trans (by omega) (le_max_left _ _))
    simpa [Function.onFun, s, Nat.add_comm] using Nat.coprime_mul_succ hdvd
  let crt := Nat.chineseRemainderOfList (fun i => xs.getD i 0) s (List.range xs.length) hcop
  refine ⟨crt.1, d, fun i hi => ?_⟩
  have hmod : crt.1 ≡ xs.getD i 0 [MOD s i] := crt.2 i (List.mem_range.mpr hi)
  have hget : xs.getD i 0 = xs[i] := List.getD_eq_getElem (l := xs) (d := 0) hi
  have hlt : xs[i] < s i := by
    have h1 : xs[i] ≤ xs.foldr max 0 := getElem_le_foldr_max xs i hi
    have h2 : xs.foldr max 0 ≤ M := le_max_right _ _
    have h3 : M ≤ d := Nat.self_le_factorial M
    have h4 : d ≤ (i + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos i)
    change xs[i] < 1 + (i + 1) * d; omega
  rw [godelBeta_apply]; change crt.1 % s i = xs[i]
  rw [Nat.ModEq] at hmod; rw [hmod, hget, Nat.mod_eq_of_lt hlt]

/-- Sequence-encoding corollary of Gödel's `β`-function lemma storing the list length at
index `0` and the `i`-th entry at index `i + 1`. -/
theorem godelBeta_seq_exists (xs : List ℕ) :
    ∃ c d : ℕ, godelBeta c d 0 = xs.length ∧
      ∀ i (hi : i < xs.length), godelBeta c d (i + 1) = xs[i] := by
  rcases godelBeta_lemma (xs.length :: xs) with ⟨c, d, h⟩
  refine ⟨c, d, ?_, fun i hi => ?_⟩
  · have h0 := h 0 (by simp); simpa using h0
  · have hi' := h (i + 1) (by simp [hi]); simpa using hi'

/-- Concrete non-vacuity witness for `HereditarilyFiniteTree` and `ackermannCodeEquivNat`:
the set `{∅, {∅}}` has Ackermann code `3` and satisfies membership, intersection, and
non-self-membership identities. -/
private theorem hereditarilyFiniteTree_witness :
    let e := HereditarilyFiniteTree.empty
    let s1 := HereditarilyFiniteTree.singleton e
    let s2 := HereditarilyFiniteTree.ofList [e, s1]
    ackermannCodeEquivNat s2 = 3 ∧ e ∈ s2 ∧ s1 ∈ s2 ∧ s2 ∉ s2 ∧
      HereditarilyFiniteTree.inter s2 (HereditarilyFiniteTree.singleton s1) =
        HereditarilyFiniteTree.singleton s1 := by
  dsimp only
  have hcode : ackermannCodeEquivNat (HereditarilyFiniteTree.ofList
      [HereditarilyFiniteTree.empty,
        HereditarilyFiniteTree.singleton HereditarilyFiniteTree.empty]) = 3 := by
    simp [HereditarilyFiniteTree.ofList]
  refine ⟨hcode, by simp, by simp, fun hmem => by
    have := ackermannCode_lt_of_mem hmem; omega, ?_⟩
  ext z
  simp only [HereditarilyFiniteTree.mem_inter, HereditarilyFiniteTree.mem_ofList,
    HereditarilyFiniteTree.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨And.right, fun hz => ⟨Or.inr hz, hz⟩⟩

/-- Concrete non-vacuity witness for Elias gamma, Elias delta, and sequence coding. -/
private theorem eliasGamma_eliasDelta_witness :
    eliasGammaEncode 4 = [false, false, true, false, true] ∧
      (eliasGammaEncode 4).length = 5 ∧
      eliasDeltaEncode 4 = [false, true, true, false, true] ∧
      (eliasDeltaEncode 4).length = 5 ∧
      eliasGammaSeqDecodeStep (eliasGammaSeqEncode [3, 0, 5] ++ [true, false]) =
        some ([3, 0, 5], [true, false]) ∧
      eliasDeltaSeqDecodeStep (eliasDeltaSeqEncode [3, 0, 5] ++ [false]) =
        some ([3, 0, 5], [false]) :=
  ⟨by decide, by decide, by decide, by decide,
    eliasGammaSeqDecodeStep_append [3, 0, 5] [true, false],
    eliasDeltaSeqDecodeStep_append [3, 0, 5] [false]⟩

/-- Concrete non-vacuity witness for Gödel's `β`-function encoding `[2, 5, 1]`. -/
private theorem godelBeta_witness :
    godelBeta 590 6 0 = 2 ∧ godelBeta 590 6 1 = 5 ∧ godelBeta 590 6 2 = 1 := by
  decide

end

end PaperLib.Logic.Arithmetic
