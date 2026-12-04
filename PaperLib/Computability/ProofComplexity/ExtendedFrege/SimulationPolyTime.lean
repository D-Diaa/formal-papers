module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Simulation
public import PaperLib.Computability.ProofComplexity.MergeResolution.Systems
import PaperLib.Computability.ProofComplexity.ExtendedFrege.ImpsPolyTime
import PaperLib.Computability.ProofComplexity.MergeResolution.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of Chew–Slivovsky Simulation Building Blocks

This module proves polynomial-time computability and linear/polynomial line-count bounds for
Phase 0 and the core Phase 1 proof chunks (`phase0Lines`, `chunkDagEquiv`, `chunkStratCopy`,
`chunkStratBranch`, `chunkApplySchema2`, `chunkIffTransImps`, and a reusable `foldl` combiner
`computableInPolyTime_foldl_chunkOpt`) of the Chew–Slivovsky translation from Merge Resolution to
`QBF-eFrege`, all under standard Lean axioms. The full translator, `qbfEFrege`, and its
p-simulations are assembled in `PaperLib.Computability.ProofComplexity.ExtendedFrege.Systems`.

## Main results

* `PaperLib.PrenexQBF.computableInPolyTime_foldl_chunkOpt`: generic polynomial-time
  combiner for list-accumulating `foldl` proof-chunk builders.
* `PaperLib.PrenexQBF.polyTime_phase0Lines`,
  `PaperLib.PrenexQBF.polyTime_chunkStratCopy`,
  `PaperLib.PrenexQBF.polyTime_chunkStratBranch`: polynomial-time computability of Phase 0
  and the strategy-equivalence proof chunks.

## References

* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Computability.ProofComplexity.ExtendedFrege

/-! ### Encoding, arithmetic, and generic `foldl` polynomial-time helpers -/

private theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (a b : List α) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  induction a with
  | nil => simp
  | cons x t ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega

private theorem length_encList_le_sim {α : Type*} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

private theorem length_le_encList_sim {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | _ :: t => by
    have ih := length_le_encList_sim enc t
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega

private theorem length_mem_le_encList_sim {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (enc a).length ≤ (encList enc l).length
  | [], _, h => by simp at h
  | x :: t, a, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | ht
    · omega
    · have ih := length_mem_le_encList_sim enc ht; omega

private theorem length_encNat_add_le_sim (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  have h := Nat.size_add_le a b
  simp only [encNat_apply, Nat.size_eq_bits_len] at h ⊢
  omega

private theorem length_encNat_le_of_le_sim {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  have := Nat.size_le_size h
  simpa only [encNat_apply, Nat.size_eq_bits_len] using this

private theorem nat_size_poly_le (c d N : ℕ) :
    (encNat (c * (N + 1) ^ d)).length ≤ c + d * (N + 1) + 1 := by
  have hlt : ∀ m, m + 1 ≤ 2 ^ m := fun m ↦ by
    induction m with | zero => decide | succ m ih => rw [pow_succ]; omega
  have hpow : c * (N + 1) ^ d < 2 ^ (c + d * (N + 1) + 1) := by
    have h1 : c < 2 ^ c := by have := hlt c; omega
    have h2 : (N + 1) ^ d ≤ 2 ^ (d * (N + 1)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by have := hlt (N + 1); omega) d
    have h3 : c * (N + 1) ^ d < 2 ^ c * 2 ^ (d * (N + 1)) := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp
      · exact (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (Nat.succ_pos N))).trans_le
          (Nat.mul_le_mul_left _ h2)
    exact h3.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.2 hpow

private theorem polyBounded_pow_add (c d : ℕ) :
    PolyBounded (fun n : ℕ ↦ n) (fun n ↦ c * (n + 1) ^ d) := by
  have h1 : PolyBounded (fun n : ℕ ↦ n) (fun n ↦ n + 1) := PolyBounded.self.add (.const 1)
  have hpow : ∀ k, PolyBounded (fun n : ℕ ↦ n) (fun n ↦ (n + 1) ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using PolyBounded.const 1
    | succ k ih => simpa [pow_succ] using ih.mul h1
  exact (PolyBounded.const c).mul (hpow d)

/-- Pair-callback version of `optionElimWithInput` avoiding higher-order unification. -/
theorem polyTime_optionElim {γ α δ : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {ed : δ ↪ List Bool} {opt : γ → Option α} {noneVal : γ → δ} {someVal : γ × α → δ}
    (hopt : ComputableInPolyTime opt eg (encOption ea))
    (hnone : ComputableInPolyTime noneVal eg ed)
    (hsome : ComputableInPolyTime someVal (encPair eg ea) ed) :
    ComputableInPolyTime (fun x ↦ (opt x).elim (noneVal x) fun a ↦ someVal (x, a)) eg ed :=
  optionElimWithInput (body := fun x a ↦ someVal (x, a)) hopt hnone hsome

/-- Pair-callback version of `sumElimWithInput` avoiding higher-order unification. -/
theorem polyTime_sumElim {γ α β δ : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} {ed : δ ↪ List Bool} {val : γ → α ⊕ β}
    {leftVal : γ × α → δ} {rightVal : γ × β → δ}
    (hval : ComputableInPolyTime val eg (encSum ea eb))
    (hleft : ComputableInPolyTime leftVal (encPair eg ea) ed)
    (hright : ComputableInPolyTime rightVal (encPair eg eb) ed) :
    ComputableInPolyTime (fun x ↦ (val x).elim (fun a ↦ leftVal (x, a)) (fun b ↦ rightVal (x, b)))
      eg ed :=
  sumElimWithInput (left := fun x a ↦ leftVal (x, a)) (right := fun x b ↦ rightVal (x, b))
    hval hleft hright

/-- Pair-callback version of `findWithInput` avoiding higher-order unification. -/
theorem polyTime_find {γ α : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list eg (encList ea))
    (htest : ComputableInPolyTime test (encPair eg ea) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).find? fun a ↦ test (x, a)) eg (encOption ea) :=
  findWithInput (test := fun x a ↦ test (x, a)) hlist htest

private theorem polyTime_any {γ α : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list eg (encList ea))
    (htest : ComputableInPolyTime test (encPair eg ea) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).any fun a ↦ test (x, a)) eg encBool :=
  anyWithInput (test := fun x a ↦ test (x, a)) hlist htest

/-- Pair-callback version of `mapWithInput` avoiding higher-order unification. -/
theorem polyTime_map {γ α β : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list eg (encList ea))
    (hf : ComputableInPolyTime f (encPair eg ea) eb) :
    ComputableInPolyTime (fun x ↦ (list x).map fun a ↦ f (x, a)) eg (encList eb) :=
  mapWithInput (f := fun x a ↦ f (x, a)) hlist hf

/-- Pair-callback version of `flatMapWithInput` avoiding higher-order unification. -/
theorem polyTime_flatMap {γ α β : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} {list : γ → List α} {f : γ × α → List β}
    (hlist : ComputableInPolyTime list eg (encList ea))
    (hf : ComputableInPolyTime f (encPair eg ea) (encList eb)) :
    ComputableInPolyTime (fun x ↦ (list x).flatMap fun a ↦ f (x, a)) eg (encList eb) :=
  flatMapWithInput (f := fun x a ↦ f (x, a)) hlist hf

private theorem polyTime_instSchema2 {γ : Type} {encIn : γ ↪ List Bool}
    (sc : List (SchemaFormula 2 × SchemaStep 2)) {f0 f1 : γ → Formula ℕ} {off : γ → ℕ}
    (h0 : ComputableInPolyTime f0 encIn encFormula) (h1 : ComputableInPolyTime f1 encIn encFormula)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x ↦ instSchema sc ![f0 x, f1 x] (off x)) encIn
      (encList encQBFeFregeEntry) :=
  computableInPolyTime_instSchema sc (fun x ↦ ![f0 x, f1 x]) (fun | 0 => h0 | 1 => h1) off hoff

private theorem polyTime_instSchema3 {γ : Type} {encIn : γ ↪ List Bool}
    (sc : List (SchemaFormula 3 × SchemaStep 3)) {f0 f1 f2 : γ → Formula ℕ} {off : γ → ℕ}
    (h0 : ComputableInPolyTime f0 encIn encFormula) (h1 : ComputableInPolyTime f1 encIn encFormula)
    (h2 : ComputableInPolyTime f2 encIn encFormula)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x ↦ instSchema sc ![f0 x, f1 x, f2 x] (off x)) encIn
      (encList encQBFeFregeEntry) :=
  computableInPolyTime_instSchema sc (fun x ↦ ![f0 x, f1 x, f2 x])
    (fun | 0 => h0 | 1 => h1 | 2 => h2) off hoff

private theorem polyTime_instSchema5 {γ : Type} {encIn : γ ↪ List Bool}
    (sc : List (SchemaFormula 5 × SchemaStep 5)) {f0 f1 f2 f3 f4 : γ → Formula ℕ} {off : γ → ℕ}
    (h0 : ComputableInPolyTime f0 encIn encFormula) (h1 : ComputableInPolyTime f1 encIn encFormula)
    (h2 : ComputableInPolyTime f2 encIn encFormula) (h3 : ComputableInPolyTime f3 encIn encFormula)
    (h4 : ComputableInPolyTime f4 encIn encFormula)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x ↦ instSchema sc ![f0 x, f1 x, f2 x, f3 x, f4 x] (off x)) encIn
      (encList encQBFeFregeEntry) :=
  computableInPolyTime_instSchema sc (fun x ↦ ![f0 x, f1 x, f2 x, f3 x, f4 x])
    (fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4) off hoff

/-- Generic `ComputableInPolyTime` combiner for list-accumulating `foldl` producing
`(acc ++ c, optional-append idx)`. -/
theorem computableInPolyTime_foldl_chunkOpt {γ Item : Type}
    {encIn : γ ↪ List Bool} {encItem : Item ↪ List Bool}
    {list : γ → List Item} {init : γ → List (Formula ℕ × QBFeFregeStep)} {off : γ → ℕ}
    {f : γ → ℕ → List ℕ → Item → List (Formula ℕ × QBFeFregeStep) × Option ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encItem))
    (hinit : ComputableInPolyTime init encIn (encList encQBFeFregeEntry))
    (hoff : ComputableInPolyTime off encIn encNat)
    (hf : ComputableInPolyTime (fun q : ((γ × ℕ) × List ℕ) × Item ↦ f q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encIn encNat) (encList encNat)) encItem)
      (encPair (encList encQBFeFregeEntry) (encOption encNat)))
    (hLenB : ∃ B : γ → ℕ, PolyBounded (fun x ↦ (encIn x).length) B ∧
      ∀ x o idxs item, item ∈ list x → (f x o idxs item).1.length ≤ B x ∧
        ∀ idx, (f x o idxs item).2 = some idx →
          idx ≤ o + (f x o idxs item).1.length ∨ (encNat idx).length ≤ (encIn x).length) :
    ComputableInPolyTime (fun x ↦ (list x).foldl
      (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) item ↦
        let r := f x (off x + st.1.length) st.2 item
        (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx])) (init x, []))
      encIn (encPair (encList encQBFeFregeEntry) (encList encNat)) := by
  let encL := encList encQBFeFregeEntry
  let encSt := encPair encL (encList encNat)
  obtain ⟨B, hBpoly, hB⟩ := hLenB
  obtain ⟨cL, dL, hLle⟩ := hlist.polyBounded_length.exists_le
  obtain ⟨cI, dI, hIle⟩ := hinit.polyBounded_length.exists_le
  obtain ⟨cB, dB, hBle⟩ := hBpoly.exists_le
  obtain ⟨cO, dO, hOle⟩ := hoff.polyBounded_length.exists_le
  obtain ⟨cF, dF, hFle⟩ := hf.polyBounded_length.exists_le
  have hstep : ComputableInPolyTime
      (fun q : (γ × (List (Formula ℕ × QBFeFregeStep) × List ℕ)) × Item ↦
        let r := f q.1.1 (off q.1.1 + q.1.2.1.length) q.1.2.2 q.2
        (q.1.2.1 ++ r.1, match r.2 with | none => q.1.2.2 | some idx => q.1.2.2 ++ [idx]))
      (encPair (encPair encIn encSt) encItem) encSt := by
    let encQ := encPair (encPair encIn encSt) encItem
    have hX := (fst (encPair encIn encSt) encItem).fst'
    have hAcc := (fst (encPair encIn encSt) encItem).snd'.fst'
    have hIdxs := (fst (encPair encIn encSt) encItem).snd'.snd'
    have hO := binary_add.comp ((hoff.comp hX).prod
      (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hAcc)))
    have hR := hf.comp (((hX.prod hO).prod hIdxs).prod (snd (encPair encIn encSt) encItem))
    have hSome : ComputableInPolyTime
        (fun p : ((γ × (List (Formula ℕ × QBFeFregeStep) × List ℕ)) × Item) × ℕ ↦
          p.1.1.2.2 ++ [p.2]) (encPair encQ encNat) (encList encNat) :=
      ((listAppend encNat).comp ((hIdxs.comp (fst encQ encNat)).prod
        ((cons encNat).comp ((snd encQ encNat).prod (const []))))).of_enc_eq fun _ ↦ rfl
    have hNewIdxs := polyTime_optionElim hR.snd' hIdxs hSome
    exact (((listAppend encQBFeFregeEntry).comp (hAcc.prod hR.fst')).prod hNewIdxs).of_enc_eq
      fun q ↦ by
        dsimp only [Function.comp_apply]
        cases (f q.1.1 (off q.1.1 + q.1.2.1.length) q.1.2.2 q.2).2 <;> rfl
  let Lbnd (N : ℕ) : ℕ := cL * (N + 1) ^ dL
  let Ibnd (N : ℕ) : ℕ := cI * (N + 1) ^ dI
  let Boff (N : ℕ) : ℕ :=
    cO * (N + 1) ^ dO + (cI + dI * (N + 1) + 1) + (cL * cB + (dL + dB) * (N + 1) + 1) + 2
  let Bidxs (N : ℕ) : ℕ := Lbnd N * (2 * (Boff N + N) + 1)
  let Bin (N : ℕ) : ℕ := 2 * (2 * (2 * N + 1 + Boff N) + 1 + Bidxs N) + 1 + Lbnd N
  let Bchunk (N : ℕ) : ℕ := cF * (Bin N + 1) ^ dF
  let inv (x : γ) (pref : List Item) (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) : Prop :=
    st.1.length ≤ (init x).length + pref.length * B x ∧
    st.2.length ≤ pref.length ∧
    (∀ idx ∈ st.2, idx ≤ off x + st.1.length ∨ (encNat idx).length ≤ (encIn x).length) ∧
    (encL st.1).length ≤ (encL (init x)).length + pref.length * Bchunk (encIn x).length
  have hpoly : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ 2 * (Ibnd (encIn x).length + Lbnd (encIn x).length * Bchunk (encIn x).length) + 1 +
        Bidxs (encIn x).length) := by
    have hLb := polyBounded_pow_add cL dL
    have hIb := polyBounded_pow_add cI dI
    have hBoff : PolyBounded (fun N : ℕ ↦ N) Boff :=
      (((polyBounded_pow_add cO dO).add
        (((PolyBounded.const cI).add ((PolyBounded.const dI).mul
          (PolyBounded.self.add (.const 1)))).add (.const 1))).add
        (((PolyBounded.const (cL * cB)).add ((PolyBounded.const (dL + dB)).mul
          (PolyBounded.self.add (.const 1)))).add (.const 1))).add (.const 2)
    have hBidxs : PolyBounded (fun N : ℕ ↦ N) Bidxs :=
      hLb.mul (((PolyBounded.const 2).mul (hBoff.add PolyBounded.self)).add (.const 1))
    have hBin : PolyBounded (fun N : ℕ ↦ N) Bin :=
      (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).add hBoff)).add (.const 1)
        |>.add hBidxs)).add (.const 1)).add hLb
    have hBc : PolyBounded (fun N : ℕ ↦ N) Bchunk := (polyBounded_pow_add cF dF).comp hBin
    have htot := (((PolyBounded.const 2).mul (hIb.add (hLb.mul hBc))).add (.const 1)).add hBidxs
    exact htot.comp PolyBounded.self
  have hOffBound : ∀ (x : γ) (pref : List Item) (st : List (Formula ℕ × QBFeFregeStep) × List ℕ),
      pref.Sublist (list x) →
      st.1.length ≤ (init x).length + pref.length * B x →
      (encNat (off x + st.1.length)).length ≤ Boff (encIn x).length := fun x pref st hsub hlen ↦ by
    set N := (encIn x).length
    have hprefLe : pref.length ≤ Lbnd N :=
      hsub.length_le.trans ((length_le_encList_sim encItem (list x)).trans (hLle x))
    have hinitLe : (init x).length ≤ Ibnd N :=
      (length_le_encList_sim encQBFeFregeEntry (init x)).trans (hIle x)
    have hmulLe : pref.length * B x ≤ cL * cB * (N + 1) ^ (dL + dB) := by
      have h1 := Nat.mul_le_mul hprefLe (hBle x)
      simpa only [Lbnd, pow_add, mul_assoc, mul_left_comm, mul_comm] using h1
    have h1 := length_encNat_add_le_sim (off x) st.1.length
    have h2 := (length_encNat_le_of_le_sim hlen).trans
      (length_encNat_add_le_sim (init x).length (pref.length * B x))
    have h3 := (length_encNat_le_of_le_sim hinitLe).trans (nat_size_poly_le cI dI N)
    have h4 := (length_encNat_le_of_le_sim hmulLe).trans (nat_size_poly_le (cL * cB) (dL + dB) N)
    have h5 := hOle x
    change (encNat (off x)).length ≤ cO * (N + 1) ^ dO at h5
    simp only [Boff]; omega
  have hIdxsBound : ∀ (x : γ) (pref : List Item) (st : List (Formula ℕ × QBFeFregeStep) × List ℕ),
      pref.Sublist (list x) →
      st.1.length ≤ (init x).length + pref.length * B x →
      st.2.length ≤ pref.length →
      (∀ idx ∈ st.2, idx ≤ off x + st.1.length ∨ (encNat idx).length ≤ (encIn x).length) →
      (encList encNat st.2).length ≤ Bidxs (encIn x).length :=
    fun x pref st hsub hlen hilen hidxB ↦ by
    set N := (encIn x).length
    have hprefLe : pref.length ≤ Lbnd N :=
      hsub.length_le.trans ((length_le_encList_sim encItem (list x)).trans (hLle x))
    have hOB := hOffBound x pref st hsub hlen
    change (encNat (off x + st.1.length)).length ≤ Boff N at hOB
    have hle := length_encList_le_sim encNat st.2 (B := Boff N + N) fun idx hidx ↦ by
      rcases hidxB idx hidx with hle' | henc'
      · have := (length_encNat_le_of_le_sim hle').trans hOB; omega
      · omega
    exact hle.trans (Nat.mul_le_mul_right _ (hilen.trans hprefLe))
  refine (foldlWith_spec id' hlist (hinit.prod (const [])) hstep inv
    (fun _ ↦ ⟨by simp, by simp, fun _ h ↦ by simp at h, by simp⟩)
    (fun x pref st item hpre ⟨hlen, hilen, hidxB, hacc⟩ ↦ ?_)
    hpoly
    (fun x pref st hpre ⟨hlen, hilen, hidxB, hacc⟩ ↦ ?_)).1
  · set N := (encIn x).length
    have hsub : pref.Sublist (list x) :=
      (List.sublist_append_left pref [item]).trans hpre.sublist
    have hmem : item ∈ list x := hpre.subset (by simp)
    have hOB := hOffBound x pref st hsub hlen
    have hIB := hIdxsBound x pref st hsub hlen hilen hidxB
    change (encNat (off x + st.1.length)).length ≤ Boff N at hOB
    change (encList encNat st.2).length ≤ Bidxs N at hIB
    have hItemB : (encItem item).length ≤ Lbnd N :=
      (length_mem_le_encList_sim encItem hmem).trans (hLle x)
    have hInB : (encPair (encPair (encPair encIn encNat) (encList encNat)) encItem
        (((x, off x + st.1.length), st.2), item)).length ≤ Bin N := by
      simp only [length_encPair, Bin]
      change 2 * (2 * (2 * N + 1 + (encNat (off x + st.1.length)).length) + 1 +
        (encList encNat st.2).length) + 1 + (encItem item).length ≤ _
      omega
    have hrEnc : (encPair encL (encOption encNat)
        (f x (off x + st.1.length) st.2 item)).length ≤ Bchunk N := by
      dsimp only [Bchunk]
      exact (hFle _).trans (Nat.mul_le_mul_left cF (Nat.pow_le_pow_left
        (Nat.add_le_add_right hInB 1) dF))
    have hcEnc : (encL (f x (off x + st.1.length) st.2 item).1).length ≤ Bchunk N := by
      simp only [length_encPair] at hrEnc; omega
    obtain ⟨hcLen, hcIdx⟩ := hB x (off x + st.1.length) st.2 item hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega
    · dsimp only
      cases (f x (off x + st.1.length) st.2 item).2 <;>
        simp only [List.length_append, List.length_singleton] <;> omega
    · intro idx hidx
      dsimp only at hidx ⊢
      have hOldIdx : ∀ j ∈ st.2,
          j ≤ off x + (st.1 ++ (f x (off x + st.1.length) st.2 item).1).length ∨
            (encNat j).length ≤ (encIn x).length := fun j hj ↦
        (hidxB j hj).imp (fun h1 ↦ by simp only [List.length_append]; omega) id
      cases hr2 : (f x (off x + st.1.length) st.2 item).2 with
      | none => rw [hr2] at hidx; exact hOldIdx idx hidx
      | some idx' =>
        rw [hr2] at hidx
        rcases List.mem_append.1 hidx with hOld | hNew
        · exact hOldIdx idx hOld
        · simp only [List.mem_singleton] at hNew; subst hNew
          exact (hcIdx idx hr2).imp (fun h1 ↦ by simp only [List.length_append]; omega) id
    · have hN : (encIn x).length = N := rfl
      change (encL st.1).length ≤ (encL (init x)).length + pref.length * Bchunk N at hacc
      dsimp only [encL] at hacc hcEnc ⊢; rw [hN, length_encList_append]
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
  · set N := (encIn x).length
    have hprefLe : pref.length ≤ Lbnd N :=
      hpre.sublist.length_le.trans ((length_le_encList_sim encItem (list x)).trans (hLle x))
    have hIB := hIdxsBound x pref st hpre.sublist hlen hilen hidxB
    change (encList encNat st.2).length ≤ Bidxs N at hIB
    change (encL st.1).length ≤ (encL (init x)).length + pref.length * Bchunk N at hacc
    have hInitB : (encL (init x)).length ≤ Ibnd N := hIle x
    simp only [length_encPair]
    have hacc' := hacc.trans (Nat.add_le_add hInitB (Nat.mul_le_mul_right _ hprefLe))
    dsimp only [encL] at hacc' ⊢; omega

/-! ### Basic formula and Phase 0 polynomial-time combinators -/

private theorem polyTime_toTokens :
    ComputableInPolyTime formulaToTokens encFormula (encList encFormulaTok) :=
  of_eq fun _ ↦ rfl

/-- Polynomial-time computability of `Proposition.atom`. -/
theorem polyTime_atom :
    ComputableInPolyTime (fun x : ℕ ↦ Proposition.atom x) encNat encFormula :=
  ((cons encFormulaTok).comp
    (((sumInl encNat (encPair encBool encBool)).comp id').prod (const []))).of_enc_eq fun _ ↦ rfl

private theorem polyTime_binOp (tok : Bool × Bool) (op : Formula ℕ → Formula ℕ → Formula ℕ)
    (htok : ∀ a b, formulaToTokens (op a b) = .inr tok :: formulaToTokens a ++ formulaToTokens b) :
    ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ op p.1 p.2)
      (encPair encFormula encFormula) encFormula :=
  (((cons encFormulaTok).comp ((const (.inr tok)).prod
    ((listAppend encFormulaTok).comp
      ((fst (encList encFormulaTok) (encList encFormulaTok)).prod
        (snd (encList encFormulaTok) (encList encFormulaTok)))))).comp
      ((polyTime_toTokens.comp (fst encFormula encFormula)).prod
        (polyTime_toTokens.comp (snd encFormula encFormula)))).of_enc_eq fun p ↦ by
    change encList encFormulaTok (formulaToTokens (op p.1 p.2)) = _
    dsimp only [Function.comp_apply]; rw [htok, List.cons_append]

/-- Polynomial-time computability of `Proposition.imp`. -/
theorem polyTime_imp : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ p.1.imp p.2)
    (encPair encFormula encFormula) encFormula :=
  polyTime_binOp (true, true) Proposition.imp fun _ _ ↦ rfl

private theorem polyTime_and : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ p.1.and p.2)
    (encPair encFormula encFormula) encFormula :=
  polyTime_binOp (false, true) Proposition.and fun _ _ ↦ rfl

private theorem polyTime_or : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ p.1.or p.2)
    (encPair encFormula encFormula) encFormula :=
  polyTime_binOp (true, false) Proposition.or fun _ _ ↦ rfl

/-- Polynomial-time computability of `Proposition.neg`. -/
theorem polyTime_neg : ComputableInPolyTime (fun φ : Formula ℕ ↦ Proposition.neg φ)
    encFormula encFormula := (polyTime_imp.comp (id'.prod (const .falsum))).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability of `formulaIff`. -/
theorem polyTime_iff : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ formulaIff p.1 p.2)
    (encPair encFormula encFormula) encFormula :=
  polyTime_and.comp (polyTime_imp.prod (polyTime_imp.comp ((snd _ _).prod (fst _ _))))

/-- Polynomial-time computability of `formulaBool`. -/
theorem polyTime_formulaBool : ComputableInPolyTime formulaBool encBool encFormula := of_finite _

/-- Polynomial-time computability of `mresExtBase`. -/
theorem polyTime_mresExtBase :
    ComputableInPolyTime mresExtBase encPCNF encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2)
      (encPair encNat encNat) encNat :=
    binary_max' (fst _ _) (snd _ _)
  have hfold : ComputableInPolyTime (fun Φ : PCNF ↦ Φ.vars.foldl max 0) encPCNF encNat := by
    refine foldl' PCNF.computableInPolyTime_vars (const 0) hstep
      (PolyBounded.self.comp PCNF.computableInPolyTime_vars.polyBounded_length) ?_
    intro Φ k _
    have haux : ∀ (l : List ℕ) (acc : ℕ),
        (encNat (l.foldl max acc)).length ≤ max (encNat acc).length (encList encNat l).length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x t ih =>
        intro acc; simp only [List.foldl_cons]
        have h1 := ih (max acc x)
        have h2 : (encNat (max acc x)).length ≤
            max (encNat acc).length (encNat x).length := by
          rcases le_total acc x with h | h
          · simp [max_eq_right h]
          · simp [max_eq_left h]
        have h3 : (encNat x).length ≤ (encList encNat (x :: t)).length :=
          length_mem_le_encList_sim encNat (by simp)
        have h4 : (encList encNat t).length ≤ (encList encNat (x :: t)).length := by
          simp only [encList_cons, List.length_append, length_frame]; omega
        omega
    have h := haux (Φ.vars.take k) 0
    have htake : (encList encNat (Φ.vars.take k)).length ≤ (encList encNat Φ.vars).length :=
      length_encList_of_sublist encNat (List.take_sublist _ _)
    have h0 : (encNat 0).length = 0 := by decide
    rw [h0] at h
    simp only [Nat.max_eq_right (Nat.zero_le _)] at h
    exact h.trans htake
  exact (binary_add.comp (hfold.prod (const 1))).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability of `mresExtId`. -/
theorem polyTime_mresExtId :
    ComputableInPolyTime (fun p : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) ↦
      mresExtId p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat) encNat)
      encNat := by
  let enc5 := encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat
  have h1 := binary_mul.comp ((fst enc5 encNat).fst'.snd'.prod
    (fst enc5 encNat).fst'.fst'.fst'.snd')
  have h2 := binary_add.comp (h1.prod (fst enc5 encNat).snd')
  have h3 := binary_mul.comp (h2.prod (fst enc5 encNat).fst'.fst'.snd')
  have h4 := binary_add.comp ((fst enc5 encNat).fst'.fst'.fst'.fst'.prod h3)
  exact (binary_add.comp (h4.prod (snd enc5 encNat))).of_enc_eq fun _ ↦ rfl

private theorem polyTime_mergeNodeFormula :
    ComputableInPolyTime (fun p : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × MergeNode) ↦
      mergeNodeFormula p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat)
        encMergeNode) encFormula := by
  let enc5 := encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat
  let encP := encPair enc5 encMergeNode
  have hsum : ComputableInPolyTime (fun p : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × MergeNode) ↦ p.2.toSum)
      encP encMergeNodeSum :=
    (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
      fun _ ↦ rfl).comp (snd enc5 encMergeNode)
  have hC : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × MergeNode) × Bool ↦ formulaBool q.2)
      (encPair encP encBool) encFormula :=
    polyTime_formulaBool.comp (snd encP encBool)
  have hB : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × MergeNode) × ((ℕ × ℕ) × ℕ) ↦
      mergeNodeFormula q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2
        (.branch q.2.1.1 q.2.1.2 q.2.2))
      (encPair encP (encPair (encPair encNat encNat) encNat)) encFormula := by
    let encB := encPair (encPair encNat encNat) encNat
    have hx := polyTime_atom.comp (snd encP encB).fst'.fst'
    have ha := polyTime_atom.comp (polyTime_mresExtId.comp
      ((fst encP encB).fst'.prod (snd encP encB).fst'.snd'))
    have hb := polyTime_atom.comp (polyTime_mresExtId.comp
      ((fst encP encB).fst'.prod (snd encP encB).snd'))
    exact (polyTime_or.comp ((polyTime_and.comp (hx.prod hb)).prod
      (polyTime_and.comp ((polyTime_neg.comp hx).prod ha)))).of_enc_eq fun _ ↦ rfl
  exact (polyTime_sumElim hsum hC hB).of_enc_eq fun p ↦ by
    cases p.2 <;> rfl

/-- Polynomial-time computability of `phase0Lines`. -/
theorem polyTime_phase0Lines :
    ComputableInPolyTime (fun p : PCNF × List (MResLine × MResStep) ↦ phase0Lines p.1 p.2)
      (encPair encPCNF (encList encMResEntry)) (encList encQBFeFregeEntry) := by
  let encIn := encPair encPCNF (encList encMResEntry)
  let encEIdx := encPair encMResEntry encUnary
  let encMIdx := encPair (encPair encNat encMergeMap) encUnary
  let encOuter := encPair encIn encEIdx
  let encInner := encPair encOuter encMIdx
  have hBase := polyTime_mresExtBase.comp (fst encPCNF (encList encMResEntry))
  have hULen := binary_add.comp ((unary_to_binary.comp ((length_list encNat).comp
    (PCNF.computableInPolyTime_univVars.comp (fst encPCNF (encList encMResEntry))))).prod
      (const 1))
  have hStride := binary_add.comp ((unary_to_binary.comp ((length_list encMResEntry).comp
    (snd encPCNF (encList encMResEntry)))).prod (const 2))
  have hInner : ComputableInPolyTime
      (fun r : ((PCNF × List (MResLine × MResStep)) × ((MResLine × MResStep) × ℕ)) ×
          ((ℕ × MergeMap) × ℕ) ↦
        match r.2.1.2 with
        | .trivial => []
        | .dag _ ns =>
          let lv := pcnfVarLevel r.1.1.1 r.2.1.1 - 1
          ns.map fun nd ↦
            let e := mresExtId (mresExtBase r.1.1.1) (r.1.1.1.univVars.length + 1)
              (r.1.1.2.length + 2) r.1.2.2 r.2.2 nd.1
            let θ := mergeNodeFormula (mresExtBase r.1.1.1) (r.1.1.1.univVars.length + 1)
              (r.1.1.2.length + 2) r.1.2.2 r.2.2 nd.2
            (formulaIff (.atom e) θ, .ext e lv θ))
      encInner (encList encQBFeFregeEntry) := by
    have hopt : ComputableInPolyTime
        (fun r : ((PCNF × List (MResLine × MResStep)) × ((MResLine × MResStep) × ℕ)) ×
          ((ℕ × MergeMap) × ℕ) ↦ r.2.1.2.toOpt)
        encInner encMergeMapOpt :=
      (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
        fun _ ↦ rfl).comp (snd encOuter encMIdx).fst'.snd'
    let encDagPair := encPair encNat (encList (encPair encNat encMergeNode))
    let encS := encPair encInner encDagPair
    have hDag : ComputableInPolyTime
        (fun s : (((PCNF × List (MResLine × MResStep)) × ((MResLine × MResStep) × ℕ)) ×
            ((ℕ × MergeMap) × ℕ)) × (ℕ × List (ℕ × MergeNode)) ↦
          let lv := pcnfVarLevel s.1.1.1.1 s.1.2.1.1 - 1
          s.2.2.map fun nd ↦
            let e := mresExtId (mresExtBase s.1.1.1.1) (s.1.1.1.1.univVars.length + 1)
              (s.1.1.1.2.length + 2) s.1.1.2.2 s.1.2.2 nd.1
            let θ := mergeNodeFormula (mresExtBase s.1.1.1.1) (s.1.1.1.1.univVars.length + 1)
              (s.1.1.1.2.length + 2) s.1.1.2.2 s.1.2.2 nd.2
            (formulaIff (.atom e) θ, .ext e lv θ))
        encS (encList encQBFeFregeEntry) := by
      have hFst := fst encInner encDagPair
      have hParams := (((((hBase.comp hFst.fst'.fst').prod (hULen.comp hFst.fst'.fst')).prod
        (hStride.comp hFst.fst'.fst')).prod
        (unary_to_binary.comp hFst.fst'.snd'.snd')).prod
        (unary_to_binary.comp hFst.snd'.snd'))
      have hLv := binary_sub.comp ((computableInPolyTime_pcnfVarLevel.comp
        (hFst.fst'.fst'.fst'.prod hFst.snd'.fst'.fst')).prod (const 1))
      let encNode := encPair encNat encMergeNode
      let encT := encPair encS encNode
      have hNode : ComputableInPolyTime
          (fun t : ((((PCNF × List (MResLine × MResStep)) × ((MResLine × MResStep) × ℕ)) ×
              ((ℕ × MergeMap) × ℕ)) × (ℕ × List (ℕ × MergeNode))) × (ℕ × MergeNode) ↦
            let s := t.1; let nd := t.2
            let lv := pcnfVarLevel s.1.1.1.1 s.1.2.1.1 - 1
            let e := mresExtId (mresExtBase s.1.1.1.1) (s.1.1.1.1.univVars.length + 1)
              (s.1.1.1.2.length + 2) s.1.1.2.2 s.1.2.2 nd.1
            let θ := mergeNodeFormula (mresExtBase s.1.1.1.1) (s.1.1.1.1.univVars.length + 1)
              (s.1.1.1.2.length + 2) s.1.1.2.2 s.1.2.2 nd.2
            (formulaIff (.atom e) θ, QBFeFregeStep.ext e lv θ))
          encT encQBFeFregeEntry := by
        have hE := polyTime_mresExtId.comp
          ((hParams.comp (fst encS encNode)).prod (snd encS encNode).fst')
        have hΘ := polyTime_mergeNodeFormula.comp
          ((hParams.comp (fst encS encNode)).prod (snd encS encNode).snd')
        have hSt : ComputableInPolyTime
            (fun t : ((((PCNF × List (MResLine × MResStep)) × ((MResLine × MResStep) × ℕ)) ×
                ((ℕ × MergeMap) × ℕ)) × (ℕ × List (ℕ × MergeNode))) × (ℕ × MergeNode) ↦
              let s := t.1; let nd := t.2
              let lv := pcnfVarLevel s.1.1.1.1 s.1.2.1.1 - 1
              let e := mresExtId (mresExtBase s.1.1.1.1) (s.1.1.1.1.univVars.length + 1)
                (s.1.1.1.2.length + 2) s.1.1.2.2 s.1.2.2 nd.1
              let θ := mergeNodeFormula (mresExtBase s.1.1.1.1) (s.1.1.1.1.univVars.length + 1)
                (s.1.1.1.2.length + 2) s.1.1.2.2 s.1.2.2 nd.2
              (QBFeFregeStep.ext e lv θ).toSum)
            encT encQBFeFregeStepSum :=
          ((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _)))).comp
            ((hE.prod (hLv.comp (fst encS encNode))).prod hΘ)
        exact (polyTime_iff.comp ((polyTime_atom.comp hE).prod hΘ)).prod
          (hSt.of_enc_eq fun _ ↦ rfl)
      exact (polyTime_map (snd encInner encDagPair).snd' hNode).of_enc_eq
        fun _ ↦ rfl
    exact (polyTime_optionElim hopt (const []) hDag).of_enc_eq fun r ↦ by
      cases r.2.1.2 <;> rfl
  exact polyTime_flatMap ((zipIdx encMResEntry).comp (snd encPCNF (encList encMResEntry)))
    (polyTime_flatMap ((zipIdx (encPair encNat encMergeMap)).comp
      (snd encIn encEIdx).fst'.fst'.snd') hInner)

/-- Polynomial-time computability of `findExtLineIdx`. -/
theorem polyTime_findExtLineIdx :
    ComputableInPolyTime (fun p : List (Formula ℕ × QBFeFregeStep) × ℕ ↦ findExtLineIdx p.1 p.2)
      (encPair (encList encQBFeFregeEntry) encNat) encNat := by
  let encP := encPair (encList encQBFeFregeEntry) encNat
  let encEIdx := encPair encQBFeFregeEntry encUnary
  let encQ := encPair encP encEIdx
  let encExt := encPair (encPair encNat encNat) encFormula
  let encUR := encPair (encPair encNat encNat) encBool
  let encR3 := encSum encExt encUR
  let encR2 := encSum (encPair encNat encNat) encR3
  let encR1 := encSum encFregeAxiomTag encR2
  have hpred : ComputableInPolyTime
      (fun q : (List (Formula ℕ × QBFeFregeStep) × ℕ) × ((Formula ℕ × QBFeFregeStep) × ℕ) ↦
        match q.2.1.2 with | .ext e' _ _ => e' == q.1.2 | _ => false)
      encQ encBool := by
    have hsum : ComputableInPolyTime
        (fun q : (List (Formula ℕ × QBFeFregeStep) × ℕ) × ((Formula ℕ × QBFeFregeStep) × ℕ) ↦
          q.2.1.2.toSum) encQ encQBFeFregeStepSum :=
      (of_eq (f := QBFeFregeStep.toSum) (encIn := encQBFeFregeStep)
        (encOut := encQBFeFregeStepSum) fun _ ↦ rfl).comp (snd encP encEIdx).fst'.snd'
    have h3 : ComputableInPolyTime
        (fun t : ((List (Formula ℕ × QBFeFregeStep) × ℕ) × ((Formula ℕ × QBFeFregeStep) × ℕ)) ×
          (((ℕ × ℕ) × Formula ℕ) ⊕ ((ℕ × ℕ) × Bool)) ↦
          t.2.elim (fun e ↦ e.1.1 == t.1.1.2) (fun _ ↦ false))
        (encPair encQ encR3) encBool :=
      polyTime_sumElim (snd encQ encR3)
        (beq (snd (encPair encQ encR3) encExt).fst'.fst'
          (fst (encPair encQ encR3) encExt).fst'.fst'.snd')
        (const false)
    have h2 : ComputableInPolyTime
        (fun t : ((List (Formula ℕ × QBFeFregeStep) × ℕ) × ((Formula ℕ × QBFeFregeStep) × ℕ)) ×
          ((ℕ × ℕ) ⊕ (((ℕ × ℕ) × Formula ℕ) ⊕ ((ℕ × ℕ) × Bool))) ↦
          t.2.elim (fun _ ↦ false) (fun r ↦ r.elim (fun e ↦ e.1.1 == t.1.1.2) (fun _ ↦ false)))
        (encPair encQ encR2) encBool :=
      polyTime_sumElim (snd encQ encR2) (const false)
        (h3.comp ((fst (encPair encQ encR2) encR3).fst'.prod
          (snd (encPair encQ encR2) encR3)))
    have h1 : ComputableInPolyTime
        (fun t : ((List (Formula ℕ × QBFeFregeStep) × ℕ) × ((Formula ℕ × QBFeFregeStep) × ℕ)) ×
          (FregeAxiomTag ⊕ ((ℕ × ℕ) ⊕ (((ℕ × ℕ) × Formula ℕ) ⊕ ((ℕ × ℕ) × Bool)))) ↦
          t.2.elim (fun _ ↦ false) (fun r ↦ r.elim (fun _ ↦ false)
            (fun r ↦ r.elim (fun e ↦ e.1.1 == t.1.1.2) (fun _ ↦ false))))
        (encPair encQ encR1) encBool :=
      polyTime_sumElim (snd encQ encR1) (const false)
        (h2.comp ((fst (encPair encQ encR1) encR2).fst'.prod
          (snd (encPair encQ encR1) encR2)))
    exact (polyTime_sumElim hsum (const false) h1).of_enc_eq fun q ↦ by
      rcases q with ⟨⟨_, _⟩, ⟨⟨_, s⟩, _⟩⟩; cases s <;> rfl
  have hfind := polyTime_find
    ((zipIdx encQBFeFregeEntry).comp (fst (encList encQBFeFregeEntry) encNat)) hpred
  have hres := polyTime_optionElim hfind
    (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp
      (fst (encList encQBFeFregeEntry) encNat)))
    (unary_to_binary.comp (snd encP encEIdx).snd')
  exact hres.of_enc_eq fun p ↦ by
    congr 1
    set pred : (Formula ℕ × QBFeFregeStep) → Bool := fun r ↦
      match r.2 with | .ext e' _ _ => e' == p.2 | _ => false
    have haux : ∀ (l : List (Formula ℕ × QBFeFregeStep)) (off : ℕ),
        ((l.zipIdx off).find? fun q ↦ pred q.1).elim (l.length + off) Prod.snd =
          l.findIdx pred + off := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x t ih =>
        intro off; simp only [List.zipIdx_cons, List.find?_cons, List.findIdx_cons]
        cases pred x with
        | true => simp
        | false =>
          have := ih (off + 1)
          simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] at this ⊢
          rw [show t.length + 1 + off = t.length + (off + 1) by omega, this]; omega
    dsimp only [Function.comp_apply]
    have hfe : (fun a : (Formula ℕ × QBFeFregeStep) × ℕ ↦
        match a.1.2 with | .ext e' _ _ => e' == p.2 | _ => false) = (fun x ↦ pred x.1) := by
      funext ⟨⟨_, s⟩, _⟩; cases s <;> rfl
    rw [hfe]
    refine (by congr 1 : _ = p.1.findIdx pred).trans ?_
    simpa [Nat.add_zero] using (haux p.1 0).symm

private theorem polyTime_findPairIdx :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ findPairIdx p.1 p.2)
      (encPair (encList (encPair (encPair encNat encNat) encNat)) (encPair encNat encNat))
      encNat := by
  let encEntry := encPair encIdPair encNat
  let encP := encPair (encList encEntry) encIdPair
  have hfind := polyTime_find (fst (encList encEntry) encIdPair)
    (beq (snd encP encEntry).fst' (fst encP encEntry).snd')
  exact (polyTime_optionElim hfind (const 0)
    (snd encP encEntry).snd').of_enc_eq fun p ↦ by
    congr 1
    dsimp only [Function.comp_apply]
    change ((p.1.find? fun q ↦ q.1 == p.2).map Prod.snd).getD 0 = _
    cases p.1.find? fun q ↦ q.1 == p.2 <;> rfl

/-- Polynomial-time computability of `stratAntPairs`. -/
theorem polyTime_stratAntPairs :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) ↦
        stratAntPairs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat)
        (encList (encPair encNat encMergeMap)))
      (encList (encPair encNat encNat)) := by
  let encP := encPair (encPair (encPair (encPair encNat encNat) encNat) encNat)
    (encList (encPair encNat encMergeMap))
  let encMIdx := encPair (encPair encNat encMergeMap) encUnary
  let encQ := encPair encP encMIdx
  have hitem : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap))) × ((ℕ × MergeMap) × ℕ) ↦
        match q.2.1.2 with
        | .trivial => []
        | .dag r _ =>
          [(q.2.1.1, mresExtId q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.2.2 r)])
      encQ (encList (encPair encNat encNat)) := by
    have hopt : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap))) × ((ℕ × MergeMap) × ℕ) ↦
          q.2.1.2.toOpt)
        encQ encMergeMapOpt :=
      (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
        fun _ ↦ rfl).comp (snd encP encMIdx).fst'.snd'
    let encDag := encPair encNat (encList (encPair encNat encMergeNode))
    have hDag : ComputableInPolyTime
        (fun t : ((((((ℕ × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) × ((ℕ × MergeMap) × ℕ)) ×
          (ℕ × List (ℕ × MergeNode))) ↦
          [(t.1.2.1.1, mresExtId t.1.1.1.1.1.1 t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2 t.1.2.2 t.2.1)])
        (encPair encQ encDag) (encList encIdPair) :=
      ((cons encIdPair).comp (((fst encQ encDag).snd'.fst'.fst'.prod
        (polyTime_mresExtId.comp ((((fst encQ encDag).fst'.fst'.prod
          (unary_to_binary.comp (fst encQ encDag).snd'.snd')).prod
          (snd encQ encDag).fst')))).prod (const []))).of_enc_eq fun _ ↦ rfl
    exact (polyTime_optionElim hopt (const []) hDag).of_enc_eq fun q ↦ by
      cases q.2.1.2 <;> rfl
  exact polyTime_flatMap ((zipIdx (encPair encNat encMergeMap)).comp (snd _ _)) hitem

private theorem polyTime_stratAnts :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) ↦
        stratAnts p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat)
        (encList (encPair encNat encMergeMap)))
      (encList encFormula) :=
  mapWithInput polyTime_stratAntPairs
    (polyTime_iff.comp
      ((polyTime_atom.comp (snd _ _).fst').prod (polyTime_atom.comp (snd _ _).snd')))

/-- Polynomial-time computability of `clauseAnts`. -/
theorem polyTime_clauseAnts :
    ComputableInPolyTime clauseAnts (encClause encNat) (encList encFormula) := by
  have hneg : ComputableInPolyTime Literal.negFormula (encPair encNat encBool) encFormula :=
    ((snd encNat encBool).ite' (polyTime_neg.comp (polyTime_atom.comp (fst encNat encBool)))
      (polyTime_atom.comp (fst encNat encBool))).of_enc_eq fun l ↦ by
      rcases l with ⟨_, _ | _⟩ <;> rfl
  exact mapWithInput (eraseDupsByWithInput id' (beq (fst _ _).snd' (snd _ _)))
    (hneg.comp (snd _ _))

/-- Polynomial-time computability of `lineAnts`. -/
theorem polyTime_lineAnts :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × MResLine) ↦
        lineAnts p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encMResLine)
      (encList encFormula) :=
  (listAppend encFormula).comp
    ((polyTime_stratAnts.comp ((fst _ _).prod (snd _ _).snd')).prod
      (polyTime_clauseAnts.comp (snd _ _).fst'))

/-- Polynomial-time computability of `lineFormula`. -/
theorem polyTime_lineFormula :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × MResLine) ↦
        lineFormula p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encMResLine)
      encFormula :=
  (computableInPolyTime_imps.comp (polyTime_lineAnts.prod (const .falsum))).of_enc_eq fun _ ↦ rfl

/-! ### Polynomial-time computability of `chunkIffTransImps`, `chunkDagEquiv`, `chunkStrat*` -/

/-- Polynomial-time computability of `chunkApplySchema2`. -/
theorem polyTime_chunkApplySchema2 {k : ℕ}
    (sc : List (SchemaFormula k × SchemaStep k)) {γ : Type} {encIn : γ ↪ List Bool}
    (env : γ → Fin k → Formula ℕ)
    (henv : ∀ i : Fin k, ComputableInPolyTime (fun x ↦ env x i) encIn encFormula)
    {Γ : γ → List (Formula ℕ)} {a b c : γ → Formula ℕ} {iA iB off : γ → ℕ}
    (hΓ : ComputableInPolyTime Γ encIn (encList encFormula))
    (ha : ComputableInPolyTime a encIn encFormula) (hb : ComputableInPolyTime b encIn encFormula)
    (hc : ComputableInPolyTime c encIn encFormula)
    (hiA : ComputableInPolyTime iA encIn encNat) (hiB : ComputableInPolyTime iB encIn encNat)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x ↦ chunkApplySchema2 (Γ x) sc (env x) (a x) (b x) (c x)
      (iA x) (iB x) (off x)) encIn (encList encQBFeFregeEntry) := by
  let hLen {f} (hf : ComputableInPolyTime f encIn (encList encQBFeFregeEntry)) :=
    unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)
  have hc1 := computableInPolyTime_instSchema sc env henv off hoff
  have ho1 := binary_add.comp (hoff.prod (hLen hc1))
  have hi1 := binary_sub.comp (ho1.prod (const 1))
  have hc2 := computableInPolyTime_chunkImpsLift.comp
    (((hΓ.prod (polyTime_imp.comp (ha.prod (polyTime_imp.comp (hb.prod hc))))).prod hi1).prod ho1)
  have hi2 := (((listIsEmpty' encFormula).comp hΓ).ite' hi1
    (binary_sub.comp ((binary_add.comp (ho1.prod (binary_mul.comp ((const 2).prod
      (unary_to_binary.comp ((length_list encFormula).comp hΓ)))))).prod (const 1)))).of_enc_eq
    fun x ↦ by cases Γ x <;> rfl
  have ho2 := binary_add.comp (ho1.prod (hLen hc2))
  have hc3 := computableInPolyTime_chunkImpsMp.comp
    (((((hΓ.prod ha).prod (polyTime_imp.comp (hb.prod hc))).prod hi2).prod hiA).prod ho2)
  have ho3 := binary_add.comp (ho2.prod (hLen hc3))
  have hi3 := binary_sub.comp (ho3.prod (const 1))
  have hc4 := computableInPolyTime_chunkImpsMp.comp
    (((((hΓ.prod hb).prod hc).prod hi3).prod hiB).prod ho3)
  exact (listAppend encQBFeFregeEntry).comp
    (((listAppend encQBFeFregeEntry).comp
      (((listAppend encQBFeFregeEntry).comp (hc1.prod hc2)).prod hc3)).prod hc4)

private theorem polyTime_chunkIffTransImps :
    ComputableInPolyTime
      (fun p : (((((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ) × ℕ) × ℕ ↦
        chunkIffTransImps p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encList encFormula) encFormula)
        encFormula) encFormula) encNat) encNat) encNat)
      (encList encQBFeFregeEntry) := by
  let enc6 := encPair (encPair (encPair (encPair (encPair (encList encFormula) encFormula)
    encFormula) encFormula) encNat) encNat
  have hA := (fst enc6 encNat).fst'.fst'.fst'.fst'.snd'
  have hB := (fst enc6 encNat).fst'.fst'.fst'.snd'
  have hC := (fst enc6 encNat).fst'.fst'.snd'
  exact (polyTime_chunkApplySchema2 schemaIffTrans
    (fun p ↦ ![p.1.1.1.1.1.2, p.1.1.1.1.2, p.1.1.1.2]) (fun | 0 => hA | 1 => hB | 2 => hC)
    (fst enc6 encNat).fst'.fst'.fst'.fst'.fst' (polyTime_iff.comp (hA.prod hB))
    (polyTime_iff.comp (hB.prod hC)) (polyTime_iff.comp (hA.prod hC))
    (fst enc6 encNat).fst'.snd' (fst enc6 encNat).snd' (snd enc6 encNat)).of_enc_eq fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [← chunkIffTransImps_eq_chunkApplySchema2]

private abbrev DagStepP0 : Type :=
  ((((((((List (Formula ℕ × QBFeFregeStep) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) ×
    List (ℕ × MergeNode)) × List (ℕ × MergeNode))

private abbrev encDagStepP0 : DagStepP0 ↪ List Bool :=
  encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encList encQBFeFregeEntry) encNat) encNat) encNat) encNat) encNat) encNat)
    encNodeTable) encNodeTable

private abbrev DagStepArgs : Type :=
  (DagStepP0 × List ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)

private abbrev encDagStepArgs : DagStepArgs ↪ List Bool :=
  encPair (encPair encDagStepP0 (encList (encPair encIdPair encNat))) (encPair encIdPair encNat)

private abbrev DagEquivArgs : Type := (DagStepP0 × List (ℕ × ℕ)) × ℕ

private abbrev encDagEquivArgs : DagEquivArgs ↪ List Bool :=
  encPair (encPair encDagStepP0 (encList encIdPair)) encNat

private theorem polyTime_chunkDagEquivStep :
    ComputableInPolyTime
      (fun q : DagStepArgs ↦
        chunkDagEquivStep q.1.1.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.1.1.2
          q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2
          q.2.1 q.2.2)
      encDagStepArgs (encList encQBFeFregeEntry) := by
  let encDone := encList (encPair encIdPair encNat)
  let encQ1 := encPair encDagStepP0 encDone
  let encQ2 := encPair encIdPair encNat
  let encQ := encDagStepArgs
  -- Helper entry constructors for `.mp` and `.ax`:
  have hMpStep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (QBFeFregeStep.mp p.1 p.2).toSum)
      (encPair encNat encNat) encQBFeFregeStepSum :=
    (sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))
  have hMpEntry : ComputableInPolyTime
      (fun p : Formula ℕ × (ℕ × ℕ) ↦ (p.1, QBFeFregeStep.mp p.2.1 p.2.2))
      (encPair encFormula (encPair encNat encNat)) encQBFeFregeEntry :=
    (fst encFormula (encPair encNat encNat)).prod
      ((hMpStep.of_enc_eq fun _ ↦ rfl).comp (snd encFormula (encPair encNat encNat)))
  have hAndIntroEntry : ComputableInPolyTime
      (fun p : Formula ℕ × Formula ℕ ↦
        ((FregeAxiomTag.andIntro p.1 p.2).formula, QBFeFregeStep.ax (.andIntro p.1 p.2)))
      (encPair encFormula encFormula) encQBFeFregeEntry := by
    have hf := polyTime_imp.comp ((fst encFormula encFormula).prod
      (polyTime_imp.comp ((snd encFormula encFormula).prod polyTime_and)))
    have htag : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦
        (FregeAxiomTag.andIntro p.1 p.2).toSum) (encPair encFormula encFormula)
        encFregeAxiomTagSum :=
      ((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp
        ((sumInr _ _).comp (sumInl _ _)))))).comp id'
    have hst : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦
        (QBFeFregeStep.ax (.andIntro p.1 p.2)).toSum) (encPair encFormula encFormula)
        encQBFeFregeStepSum :=
      ((sumInr _ _).comp (sumInl _ _)).comp (htag.of_enc_eq fun _ ↦ rfl)
    exact hf.prod (hst.of_enc_eq fun _ ↦ rfl)
  -- Project inputs cleanly:
  have hls0 := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hbase := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have huLen := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hstride := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hi1 := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.fst'.snd'
  have hi2 := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.snd'
  have hj := (fst encQ1 encQ2).fst'.fst'.fst'.snd'
  have hns1 := (fst encQ1 encQ2).fst'.fst'.snd'
  have hns2 := (fst encQ1 encQ2).fst'.snd'
  have hdone := (fst encQ1 encQ2).snd'
  have hp := (snd encQ1 encQ2).fst'
  have hoff := (snd encQ1 encQ2).snd'
  have hlu1 := computableInPolyTime_nodeLookup.comp (hns1.prod hp.fst')
  have hlu2 := computableInPolyTime_nodeLookup.comp (hns2.prod hp.snd')
  have he1 := polyTime_mresExtId.comp
    (((((hbase.prod huLen).prod hstride).prod hi1).prod hj).prod hp.fst')
  have he2 := polyTime_mresExtId.comp
    (((((hbase.prod huLen).prod hstride).prod hi2).prod hj).prod hp.snd')
  have hk1 := polyTime_findExtLineIdx.comp (hls0.prod he1)
  have hk2 := polyTime_findExtLineIdx.comp (hls0.prod he2)
  let encQNd1 := encPair encQ encMergeNode
  have hnd1Sum : ComputableInPolyTime (fun r : (_ × MergeNode) ↦ r.2.toSum) encQNd1
      encMergeNodeSum :=
    (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
      fun _ ↦ rfl).comp (snd encQ encMergeNode)
  have hConstBranch := by
    let encS := encPair encQNd1 encBool
    have hfb := polyTime_formulaBool.comp (snd encQNd1 encBool)
    have he1' := he1.comp (fst encQNd1 encBool).fst'
    have he2' := he2.comp (fst encQNd1 encBool).fst'
    have hk1' := hk1.comp (fst encQNd1 encBool).fst'
    have hk2' := hk2.comp (fst encQNd1 encBool).fst'
    have hoff' := hoff.comp (fst encQNd1 encBool).fst'
    have ha1 := polyTime_atom.comp he1'; have ha2 := polyTime_atom.comp he2'
    have hc1 := polyTime_instSchema2 schemaIffSymm ha2 hfb hoff'
    have hj1 := binary_sub.comp ((binary_add.comp (hoff'.prod
      (const schemaIffSymm.length))).prod (const 1))
    have hj2 := binary_add.comp (hj1.prod (const 1))
    have hc2 := polyTime_instSchema3 schemaIffTrans ha1 hfb ha2
      (binary_add.comp (hj2.prod (const 1)))
    have hj3 := binary_add.comp (hj2.prod (const schemaIffTrans.length))
    have hfull := (listAppend encQBFeFregeEntry).comp
      (((listAppend encQBFeFregeEntry).comp
        (((listAppend encQBFeFregeEntry).comp (hc1.prod
          ((cons encQBFeFregeEntry).comp ((hMpEntry.comp ((polyTime_iff.comp (hfb.prod ha2)).prod
            (hk2'.prod hj1))).prod (const []))))).prod hc2)).prod
        ((cons encQBFeFregeEntry).comp ((hMpEntry.comp ((polyTime_imp.comp ((polyTime_iff.comp
          (hfb.prod ha2)).prod (polyTime_iff.comp (ha1.prod ha2)))).prod (hk1'.prod hj3))).prod
          ((cons encQBFeFregeEntry).comp ((hMpEntry.comp ((polyTime_iff.comp (ha1.prod ha2)).prod
            (hj2.prod (binary_add.comp (hj3.prod (const 1)))))).prod (const []))))))
    have hsum2 : ComputableInPolyTime (fun t : ((DagStepArgs × MergeNode) × Bool) × MergeNode ↦
        t.2.toSum) (encPair encS encMergeNode) encMergeNodeSum :=
      (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
        fun _ ↦ rfl).comp (snd encS encMergeNode)
    exact polyTime_optionElim (hlu2.comp (fst encQNd1 encBool).fst') (const [])
      (polyTime_sumElim hsum2 (hfull.comp (fst (encPair encS encMergeNode) encBool).fst')
        (const []))
  let encBr := encPair (encPair encNat encNat) encNat
  have hBranchBranch := by
    let encS := encPair encQNd1 encBr; let encSNd2 := encPair encS encMergeNode
    let encU := encPair encSNd2 encBr
    have hsum2 : ComputableInPolyTime (fun t : _ × MergeNode ↦ t.2.toSum) encSNd2
        encMergeNodeSum :=
      (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
        fun _ ↦ rfl).comp (snd encS encMergeNode)
    have hInner := by
      have hU := fst encSNd2 encBr; have hQ := hU.fst'.fst'.fst'
      have hPar1 := (((((hbase.comp hQ).prod (huLen.comp hQ)).prod (hstride.comp hQ)).prod
        (hi1.comp hQ)).prod (hj.comp hQ))
      have hPar2 := (((((hbase.comp hQ).prod (huLen.comp hQ)).prod (hstride.comp hQ)).prod
        (hi2.comp hQ)).prod (hj.comp hQ))
      have hx := polyTime_atom.comp hU.fst'.snd'.fst'.fst'
      have ha1 := polyTime_atom.comp (polyTime_mresExtId.comp (hPar1.prod hU.fst'.snd'.fst'.snd'))
      have hb1 := polyTime_atom.comp (polyTime_mresExtId.comp (hPar1.prod hU.fst'.snd'.snd'))
      have ha2 := polyTime_atom.comp
        (polyTime_mresExtId.comp (hPar2.prod (snd encSNd2 encBr).fst'.snd'))
      have hb2 := polyTime_atom.comp (polyTime_mresExtId.comp (hPar2.prod (snd encSNd2 encBr).snd'))
      have hbr1 := polyTime_or.comp ((polyTime_and.comp (hx.prod hb1)).prod
        (polyTime_and.comp ((polyTime_neg.comp hx).prod ha1)))
      have hbr2 := polyTime_or.comp ((polyTime_and.comp (hx.prod hb2)).prod
        (polyTime_and.comp ((polyTime_neg.comp hx).prod ha2)))
      have he1' := polyTime_atom.comp (he1.comp hQ); have he2' := polyTime_atom.comp (he2.comp hQ)
      have hk1' := hk1.comp hQ; have hk2' := hk2.comp hQ; have hoff' := hoff.comp hQ
      have hiA := polyTime_findPairIdx.comp ((hdone.comp hQ).prod
        (hU.fst'.snd'.fst'.snd'.prod (snd encSNd2 encBr).fst'.snd'))
      have hiB := polyTime_findPairIdx.comp ((hdone.comp hQ).prod
        (hU.fst'.snd'.snd'.prod (snd encSNd2 encBr).snd'))
      have hApp := listAppend encQBFeFregeEntry; have hCons := cons encQBFeFregeEntry
      let hSub1 {f} (h : ComputableInPolyTime f encU encNat) := binary_sub.comp (h.prod (const 1))
      let hAdd1 {f} (h : ComputableInPolyTime f encU encNat) := binary_add.comp (h.prod (const 1))
      let hSng {f} (h : ComputableInPolyTime f encU encQBFeFregeEntry) :=
        hCons.comp (h.prod (const []))
      have hc1 := polyTime_instSchema2 schemaIffMpL ha1 ha2 hoff'
      have hl1 := binary_add.comp (hoff'.prod (const schemaIffMpL.length))
      have hc2 := polyTime_instSchema2 schemaIffMpR ha1 ha2 (hAdd1 hl1)
      have hl2 := binary_add.comp ((hAdd1 hl1).prod (const schemaIffMpR.length))
      have hc3 := polyTime_instSchema2 schemaIffMpL hb1 hb2 (hAdd1 hl2)
      have hl3 := binary_add.comp ((hAdd1 hl2).prod (const schemaIffMpL.length))
      have hc4 := polyTime_instSchema2 schemaIffMpR hb1 hb2 (hAdd1 hl3)
      have hl4 := binary_add.comp ((hAdd1 hl3).prod (const schemaIffMpR.length))
      have hc5 := polyTime_instSchema5 schemaBranchImp hx ha1 hb1 ha2 hb2 (hAdd1 hl4)
      have hl5 := binary_add.comp ((hAdd1 hl4).prod (const schemaBranchImp.length))
      have hc6 := polyTime_instSchema5 schemaBranchImp hx ha2 hb2 ha1 hb1
        (binary_add.comp (hl5.prod (const 2)))
      have hl6 := binary_add.comp ((binary_add.comp (hl5.prod (const 2))).prod
        (const schemaBranchImp.length))
      have hl7 := binary_add.comp (hl6.prod (const 2))
      have hc7 := polyTime_instSchema2 schemaIffSymm he2' hbr2
        (binary_add.comp (hl7.prod (const 3)))
      have hl8 := binary_add.comp ((binary_add.comp (hl7.prod (const 3))).prod
        (const schemaIffSymm.length))
      have hc8 := polyTime_instSchema3 schemaIffTrans he1' hbr1 hbr2 (hAdd1 hl8)
      have hl9 := binary_add.comp ((hAdd1 hl8).prod (const schemaIffTrans.length))
      have hc9 := polyTime_instSchema3 schemaIffTrans he1' hbr2 he2'
        (binary_add.comp (hl9.prod (const 2)))
      have hl10 := binary_add.comp ((binary_add.comp (hl9.prod (const 2))).prod
        (const schemaIffTrans.length))
      have hP1 := hApp.comp (hc1.prod (hSng (hMpEntry.comp
        ((polyTime_imp.comp (ha1.prod ha2)).prod (hiA.prod (hSub1 hl1))))))
      have hP2 := hApp.comp ((hApp.comp (hP1.prod hc2)).prod (hSng (hMpEntry.comp
        ((polyTime_imp.comp (ha2.prod ha1)).prod (hiA.prod (hSub1 hl2))))))
      have hP3 := hApp.comp ((hApp.comp (hP2.prod hc3)).prod (hSng (hMpEntry.comp
        ((polyTime_imp.comp (hb1.prod hb2)).prod (hiB.prod (hSub1 hl3))))))
      have hP4 := hApp.comp ((hApp.comp (hP3.prod hc4)).prod (hSng (hMpEntry.comp
        ((polyTime_imp.comp (hb2.prod hb1)).prod (hiB.prod (hSub1 hl4))))))
      have hP5 := hApp.comp ((hApp.comp (hP4.prod hc5)).prod (hCons.comp ((hMpEntry.comp
        ((polyTime_imp.comp ((polyTime_imp.comp (hb1.prod hb2)).prod
          (polyTime_imp.comp (hbr1.prod hbr2)))).prod (hl1.prod (hSub1 hl5)))).prod
        (hSng (hMpEntry.comp ((polyTime_imp.comp (hbr1.prod hbr2)).prod (hl3.prod hl5)))))))
      have hP6 := hApp.comp ((hApp.comp (hP5.prod hc6)).prod (hCons.comp ((hMpEntry.comp
        ((polyTime_imp.comp ((polyTime_imp.comp (hb2.prod hb1)).prod
          (polyTime_imp.comp (hbr2.prod hbr1)))).prod (hl2.prod (hSub1 hl6)))).prod
        (hSng (hMpEntry.comp ((polyTime_imp.comp (hbr2.prod hbr1)).prod (hl4.prod hl6)))))))
      have hP7 := hApp.comp (hP6.prod (hCons.comp ((hAndIntroEntry.comp
        ((polyTime_imp.comp (hbr1.prod hbr2)).prod (polyTime_imp.comp (hbr2.prod hbr1)))).prod
        (hCons.comp ((hMpEntry.comp ((polyTime_imp.comp ((polyTime_imp.comp (hbr2.prod hbr1)).prod
          (polyTime_iff.comp (hbr1.prod hbr2)))).prod ((hAdd1 hl5).prod hl7))).prod
        (hSng (hMpEntry.comp ((polyTime_iff.comp (hbr1.prod hbr2)).prod
          ((hAdd1 hl6).prod (hAdd1 hl7))))))))))
      have hP8 := hApp.comp ((hApp.comp (hP7.prod hc7)).prod (hSng (hMpEntry.comp
        ((polyTime_iff.comp (hbr2.prod he2')).prod (hk2'.prod (hSub1 hl8))))))
      have hP9 := hApp.comp ((hApp.comp (hP8.prod hc8)).prod (hCons.comp ((hMpEntry.comp
        ((polyTime_imp.comp ((polyTime_iff.comp (hbr1.prod hbr2)).prod
          (polyTime_iff.comp (he1'.prod hbr2)))).prod (hk1'.prod (hSub1 hl9)))).prod
        (hSng (hMpEntry.comp ((polyTime_iff.comp (he1'.prod hbr2)).prod
          ((binary_add.comp (hl7.prod (const 2))).prod hl9)))))))
      exact hApp.comp ((hApp.comp (hP9.prod hc9)).prod (hCons.comp ((hMpEntry.comp
        ((polyTime_imp.comp ((polyTime_iff.comp (hbr2.prod he2')).prod
          (polyTime_iff.comp (he1'.prod he2')))).prod ((hAdd1 hl9).prod (hSub1 hl10)))).prod
        (hSng (hMpEntry.comp ((polyTime_iff.comp (he1'.prod he2')).prod (hl8.prod hl10)))))))
    exact polyTime_optionElim (hlu2.comp (fst encQNd1 encBr).fst') (const [])
      (polyTime_sumElim hsum2 (const []) hInner)
  exact (polyTime_optionElim hlu1 (const [])
    (polyTime_sumElim hnd1Sum hConstBranch hBranchBranch)).of_enc_eq fun q ↦ by
      congr 1
      dsimp only [Function.comp_apply]
      change (match MergeMap.nodeLookup q.1.1.1.2 q.2.1.1, MergeMap.nodeLookup q.1.1.2 q.2.1.2 with
        | some (.const b), some (.const _) => _
        | some (.branch x a₁ b₁), some (.branch _ a₂ b₂) => _
        | _, _ => []) = _
      cases MergeMap.nodeLookup q.1.1.1.2 q.2.1.1 with
      | none => rfl
      | some nd₁ =>
        cases MergeMap.nodeLookup q.1.1.2 q.2.1.2 with
        | none => cases nd₁ <;> rfl
        | some nd₂ =>
          cases nd₁ with
          | const b₁ =>
            cases nd₂ with
            | const b₂ =>
              simp only [Option.elim_some, MergeNode.toSum_const, Sum.elim_inl, length_instSchema]
            | branch _ _ _ => rfl
          | branch x₁ a₁ b₁ =>
            cases nd₂ with
            | const _ => rfl
            | branch x₂ a₂ b₂ =>
              simp only [Option.elim_some, MergeNode.toSum_branch, Sum.elim_inr, length_instSchema,
                mergeNodeFormula_branch, FregeAxiomTag.formula_andIntro]
              rfl

private theorem polyTime_chunkDagEquiv :
    ComputableInPolyTime
      (fun q : DagEquivArgs ↦
        chunkDagEquiv q.1.1.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.1.1.2
          q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2
          q.1.2 q.2)
      encDagEquivArgs
      (encPair (encList encQBFeFregeEntry) (encList (encPair encIdPair encNat))) := by
  let encP0 := encDagStepP0; let encP1 := encPair encP0 (encList encIdPair)
  let encP := encDagEquivArgs; let encDone := encList (encPair encIdPair encNat)
  let encSt := encPair (encList encQBFeFregeEntry) encDone
  obtain ⟨cF, dF, hFle⟩ := polyTime_chunkDagEquivStep.polyBounded_length.exists_le
  have hstep : ComputableInPolyTime
      (fun r : (DagEquivArgs × (List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ))) ×
          (ℕ × ℕ) ↦
        let q := r.1.1; let st := r.1.2; let p := r.2
        let c := chunkDagEquivStep q.1.1.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.1.1.2
          q.1.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
          q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 st.2 p (q.2 + st.1.length)
        (st.1 ++ c, st.2 ++ [(p, q.2 + st.1.length + c.length - 1)]))
      (encPair (encPair encP encSt) encIdPair) encSt := by
    have hQ := (fst (encPair encP encSt) encIdPair).fst'
    have hSt := (fst (encPair encP encSt) encIdPair).snd'
    have hO := binary_add.comp (hQ.snd'.prod
      (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hSt.fst')))
    have hC := polyTime_chunkDagEquivStep.comp
      ((hQ.fst'.fst'.prod hSt.snd').prod ((snd (encPair encP encSt) encIdPair).prod hO))
    have hIdx := binary_sub.comp ((binary_add.comp (hO.prod
      (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hC)))).prod (const 1))
    exact ((listAppend encQBFeFregeEntry).comp (hSt.fst'.prod hC)).prod
      ((listAppend (encPair encIdPair encNat)).comp
        (hSt.snd'.prod ((cons (encPair encIdPair encNat)).comp
          (((snd (encPair encP encSt) encIdPair).prod hIdx).prod (const [])))))
  let Boff (N : ℕ) : ℕ := N + dagEquivStepLenBound * N + 20
  let Bdone (N : ℕ) : ℕ := N * (2 * (2 * N + 1 + Boff N) + 1)
  let Bin (N : ℕ) : ℕ := 2 * (2 * N + 1 + Bdone N) + 1 + (2 * N + 1 + Boff N)
  let Bc (N : ℕ) : ℕ := cF * (Bin N + 1) ^ dF
  let inv (q : DagEquivArgs) (pref : List (ℕ × ℕ))
      (st : List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ)) : Prop :=
    st.1.length ≤ pref.length * dagEquivStepLenBound ∧ st.2.length = pref.length ∧
    (∀ r ∈ st.2, (encIdPair r.1).length ≤ (encP q).length ∧ r.2 ≤ q.2 + st.1.length) ∧
    (encList encQBFeFregeEntry st.1).length ≤ pref.length * Bc (encP q).length
  have hpoly : PolyBounded (fun q ↦ (encP q).length)
      (fun q ↦ 2 * ((encP q).length * Bc (encP q).length) + 1 + Bdone (encP q).length) := by
    have hBo : PolyBounded (fun N : ℕ ↦ N) Boff :=
      (PolyBounded.self.add ((PolyBounded.const dagEquivStepLenBound).mul PolyBounded.self)).add
        (.const 20)
    have hBd : PolyBounded (fun N : ℕ ↦ N) Bdone :=
      PolyBounded.self.mul (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).add hBo)).add (.const 1))
    have hBi : PolyBounded (fun N : ℕ ↦ N) Bin :=
      (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul PolyBounded.self).add
        (.const 1)).add hBd)).add (.const 1)).add ((((PolyBounded.const 2).mul
          PolyBounded.self).add (.const 1)).add hBo)
    exact ((((PolyBounded.const 2).mul (PolyBounded.self.mul
      ((polyBounded_pow_add cF dF).comp hBi))).add (.const 1)).add hBd).comp PolyBounded.self
  have hEncNatLe : ∀ n : ℕ, (encNat n).length ≤ n := fun n ↦ by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_self n
  have hOBDB : ∀ (q : DagEquivArgs) (pref : List (ℕ × ℕ))
      (st : List (Formula ℕ × QBFeFregeStep) × List ((ℕ × ℕ) × ℕ)),
      pref.Sublist q.1.2 → inv q pref st →
      (encNat (q.2 + st.1.length)).length ≤ Boff (encP q).length ∧
      (encDone st.2).length ≤ Bdone (encP q).length ∧ pref.length ≤ (encP q).length :=
    fun q pref st hsub ⟨hlen, hdl, hdB, _⟩ ↦ by
      set N := (encP q).length
      have hpairsEnc : (encList encIdPair q.1.2).length ≤ N := by
        dsimp only [N, encP]; rw [length_encPair, length_encPair]; omega
      have hprefLe : pref.length ≤ N :=
        (hsub.length_le.trans (length_le_encList_sim _ _)).trans hpairsEnc
      have hOffEnc : (encNat q.2).length ≤ N := by
        dsimp only [N, encP]; rw [length_encPair]; omega
      have hOB : (encNat (q.2 + st.1.length)).length ≤ Boff N := by
        have h1 := length_encNat_add_le_sim q.2 st.1.length
        have h2 := (length_encNat_le_of_le_sim hlen).trans (hEncNatLe _)
        have h3 : pref.length * dagEquivStepLenBound ≤ N * dagEquivStepLenBound :=
          Nat.mul_le_mul_right _ hprefLe
        simp only [Boff]; rw [Nat.mul_comm dagEquivStepLenBound N]; omega
      refine ⟨hOB, (length_encList_le_sim _ st.2 (B := 2 * N + 1 + Boff N) fun r hr ↦ ?_).trans
        (Nat.mul_le_mul_right _ (hdl.trans_le hprefLe)), hprefLe⟩
      have h1 := (hdB r hr).1
      have h2 := (length_encNat_le_of_le_sim (hdB r hr).2).trans hOB
      rw [length_encPair]; omega
  refine (foldlWith_spec id' (fst encP1 encNat).snd' (const ([], [])) hstep inv
    (fun _ ↦ ⟨by simp, rfl, fun _ h ↦ by simp at h, by simp⟩)
    (fun q pref st item hpre hinv ↦ ?_) hpoly (fun q pref st hpre hinv ↦ ?_)).1
  · set N := (encP q).length
    have hN : (encP q).length = N := rfl
    obtain ⟨hOB, hDB, hprefLe⟩ :=
      hOBDB q pref st ((List.sublist_append_left pref [item]).trans hpre.sublist) hinv
    obtain ⟨hlen, hdl, hdB, hacc⟩ := hinv
    rw [hN] at hOB hDB hprefLe hacc
    have hpairsEnc : (encList encIdPair q.1.2).length ≤ N := by
      dsimp only [N, encP]; rw [length_encPair, length_encPair]; omega
    have hItemB : (encIdPair item).length ≤ N :=
      (length_mem_le_encList_sim _ (hpre.subset (by simp))).trans hpairsEnc
    have hStepIn : (encPair (encPair encP0 encDone) (encPair encIdPair encNat)
        ((q.1.1, st.2), (item, q.2 + st.1.length))).length ≤ Bin N := by
      have hq11 : (encP0 q.1.1).length ≤ N := by
        dsimp only [N, encP, encP0]
        rw [length_encPair (p := q), length_encPair (p := q.1)]; omega
      rw [length_encPair (p := ((q.1.1, st.2), (item, q.2 + st.1.length))),
        length_encPair (p := (q.1.1, st.2)), length_encPair (p := (item, q.2 + st.1.length))]
      dsimp only [Bin]; omega
    have hcEnc : (encList encQBFeFregeEntry (chunkDagEquivStep
        q.1.1.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.1.1.2
        q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2
        st.2 item (q.2 + st.1.length))).length ≤ Bc N := by
      dsimp only [Bc]
      exact (hFle _).trans (Nat.mul_le_mul_left cF (Nat.pow_le_pow_left
        (Nat.add_le_add_right hStepIn 1) dF))
    have hcLen := length_chunkDagEquivStep_le q.1.1.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.1.1.2
      q.1.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
      q.1.1.1.2 q.1.1.2 st.2 item (q.2 + st.1.length)
    refine ⟨by simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
               omega,
      by simp [hdl], fun r hr ↦ ?_,
      by rw [hN, length_encList_append]
         simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega⟩
    rcases List.mem_append.1 hr with hOld | hNew
    · exact ⟨(hdB r hOld).1, (hdB r hOld).2.trans (by simp)⟩
    · simp only [List.mem_singleton] at hNew; subst hNew; exact ⟨hItemB, by simp; omega⟩
  · set N := (encP q).length
    have hN : (encP q).length = N := rfl
    obtain ⟨_, hDB, hprefLe⟩ := hOBDB q pref st hpre.sublist hinv
    have hacc := hinv.2.2.2
    rw [hN] at hDB hprefLe hacc
    change (encList (encPair encIdPair encNat) st.2).length ≤ Bdone N at hDB
    rw [length_encPair]
    have hacc' := hacc.trans (Nat.mul_le_mul_right _ hprefLe)
    omega

/-- Polynomial-time computability of `chunkStratCopy`. -/
theorem polyTime_chunkStratCopy :
    ComputableInPolyTime
      (fun p : (((((((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) ×
          ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × List (ℕ × MergeNode)) ×
          List (ℕ × MergeNode)) × List (ℕ × ℕ)) × ℕ ↦
        chunkStratCopy p.1.1.1.1.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2
          p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encPair (encPair (encPair (encPair (encList encQBFeFregeEntry) (encList encFormula))
        encNat) encNat) encNat) encNat) encNat) encNat) encNat) encNat) encNat)
        (encList (encPair encNat encMergeNode))) (encList (encPair encNat encMergeNode)))
        (encList (encPair encNat encNat))) encNat)
      (encList encQBFeFregeEntry) := by
  let encH := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
    encNat) encNat
  let encP1 := encPair (encPair (encPair (encPair (encPair encH encNat) encNat)
    encNodeTable) encNodeTable) (encList encIdPair)
  let encP := encPair encP1 encNat
  have hp0 := (fst encP1 encNat).fst'.fst'.fst'.fst'.fst'
  have hls0 := hp0.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hΓ := hp0.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hbase := hp0.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have huLen := hp0.fst'.fst'.fst'.fst'.fst'.snd'
  have hstride := hp0.fst'.fst'.fst'.fst'.snd'; have hi := hp0.fst'.fst'.fst'.snd'
  have hiSrc := hp0.fst'.fst'.snd'; have hj := hp0.fst'.snd'; have hu := hp0.snd'
  have hrCur := (fst encP1 encNat).fst'.fst'.fst'.fst'.snd'
  have hrSrc := (fst encP1 encNat).fst'.fst'.fst'.snd'
  have hnsCur := (fst encP1 encNat).fst'.fst'.snd'
  have hnsSrc := (fst encP1 encNat).fst'.snd'; have hpairs := (fst encP1 encNat).snd'
  have hoff := snd encP1 encNat
  have hDag := polyTime_chunkDagEquiv.comp
    ((((((((((hls0.prod hbase).prod huLen).prod hstride).prod hi).prod hiSrc).prod hj).prod
      hnsCur).prod hnsSrc).prod hpairs).prod hoff)
  have hiEq := polyTime_findPairIdx.comp (hDag.snd'.prod (hrCur.prod hrSrc))
  have heCur := polyTime_mresExtId.comp
    (((((hbase.prod huLen).prod hstride).prod hi).prod hj).prod hrCur)
  have heSrc := polyTime_mresExtId.comp
    (((((hbase.prod huLen).prod hstride).prod hiSrc).prod hj).prod hrSrc)
  have haU := polyTime_atom.comp hu; have haC := polyTime_atom.comp heCur
  have haS := polyTime_atom.comp heSrc
  let hLen {f} (hf : ComputableInPolyTime f encP (encList encQBFeFregeEntry)) :=
    unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)
  have ho1 := binary_add.comp (hoff.prod (hLen hDag.fst'))
  have hcMem := computableInPolyTime_chunkImpsMem.comp
    ((hΓ.prod (idxOfWithInput hΓ (polyTime_iff.comp (haU.prod haC)))).prod ho1)
  have ho2 := binary_add.comp (ho1.prod (hLen hcMem))
  have hiMem := binary_sub.comp (ho2.prod (const 1))
  have hcLift := computableInPolyTime_chunkImpsLift.comp
    (((hΓ.prod (polyTime_iff.comp (haC.prod haS))).prod hiEq).prod ho2)
  have hiLift := (((listIsEmpty' encFormula).comp hΓ).ite' hiEq
    (binary_sub.comp ((binary_add.comp (ho2.prod (binary_mul.comp ((const 2).prod
      (unary_to_binary.comp ((length_list encFormula).comp hΓ)))))).prod (const 1)))).of_enc_eq
    fun p ↦ by cases p.1.1.1.1.1.1.1.1.1.1.1.1.1.2 <;> rfl
  have ho3 := binary_add.comp (ho2.prod (hLen hcLift))
  have hcTr := polyTime_chunkIffTransImps.comp
    ((((((hΓ.prod haU).prod haC).prod haS).prod hiMem).prod hiLift).prod ho3)
  exact (listAppend encQBFeFregeEntry).comp
    (((listAppend encQBFeFregeEntry).comp
      (((listAppend encQBFeFregeEntry).comp (hDag.fst'.prod hcMem)).prod hcLift)).prod hcTr)

/-- Polynomial-time computability of `chunkStratBranch`. -/
theorem polyTime_chunkStratBranch :
    ComputableInPolyTime
      (fun p : ((((((((((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) ×
          ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Bool) × ℕ) ×
          List (ℕ × MergeNode)) × List (ℕ × MergeNode)) × ℕ ↦
        chunkStratBranch p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2
          p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
        encNat) encNat) encNat) encNat) encNat) encNat) encBool) encNat)
        (encList (encPair encNat encMergeNode))) (encList (encPair encNat encMergeNode))) encNat)
      (encList encQBFeFregeEntry) := by
  let PArg : Type := ((((((((((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) ×
    ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Bool) × ℕ) ×
    List (ℕ × MergeNode)) × List (ℕ × MergeNode)) × ℕ
  let encH := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
    encNat) encNat
  let encP1 := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    encH encNat) encNat) encNat) encNat) encBool) encNat) encNodeTable) encNodeTable
  let encP : PArg ↪ List Bool := encPair encP1 encNat
  have hp0 := (fst encP1 encNat).fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hls0 := hp0.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hΓ := hp0.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hbase := hp0.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have huLen := hp0.fst'.fst'.fst'.fst'.fst'.snd'
  have hstride := hp0.fst'.fst'.fst'.fst'.snd'; have hi := hp0.fst'.fst'.fst'.snd'
  have hiSrc := hp0.fst'.fst'.snd'; have hj := hp0.fst'.snd'; have hu := hp0.snd'
  have hpiv := (fst encP1 encNat).fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hr1 := (fst encP1 encNat).fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hr2 := (fst encP1 encNat).fst'.fst'.fst'.fst'.fst'.snd'
  have hrSrc := (fst encP1 encNat).fst'.fst'.fst'.fst'.snd'
  have hIsT := (fst encP1 encNat).fst'.fst'.fst'.snd'
  have hiCond := (fst encP1 encNat).fst'.fst'.snd'
  have hnsCur := (fst encP1 encNat).fst'.snd'; have hnsSrc := (fst encP1 encNat).snd'
  have hoff := snd encP1 encNat
  have hPairs : ComputableInPolyTime (fun p : PArg ↦ p.1.2.map fun q ↦ (q.1, q.1))
      encP (encList encIdPair) :=
    (polyTime_map hnsSrc
      ((snd encP encNodeEntry).fst'.prod (snd encP encNodeEntry).fst')).of_enc_eq
      fun _ ↦ congrArg _ rfl
  have hDag : ComputableInPolyTime (fun p : PArg ↦
      chunkDagEquiv p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        p.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.2
        p.1.1.2 p.1.2 (p.1.2.map fun q ↦ (q.1, q.1)) p.2)
      encP (encPair (encList encQBFeFregeEntry) (encList (encPair encIdPair encNat))) :=
    (polyTime_chunkDagEquiv.comp
      ((((((((((hls0.prod hbase).prod huLen).prod hstride).prod hi).prod hiSrc).prod hj).prod
        hnsCur).prod hnsSrc).prod hPairs).prod hoff)).of_enc_eq fun _ ↦ congrArg _ rfl
  have hP := (((hbase.prod huLen).prod hstride).prod hi).prod hj
  have heNew := polyTime_mresExtId.comp (hP.prod (binary_add.comp (hi.prod (const 2))))
  have he1 := polyTime_mresExtId.comp (hP.prod hr1)
  have he2 := polyTime_mresExtId.comp (hP.prod hr2)
  have heCh := polyTime_mresExtId.comp (hP.prod hrSrc)
  have heSrc := polyTime_mresExtId.comp
    (((((hbase.prod huLen).prod hstride).prod hiSrc).prod hj).prod hrSrc)
  have haU := polyTime_atom.comp hu; have haP := polyTime_atom.comp hpiv
  have haNew := polyTime_atom.comp heNew; have ha1 := polyTime_atom.comp he1
  have ha2 := polyTime_atom.comp he2; have haCh := polyTime_atom.comp heCh
  have haSrc := polyTime_atom.comp heSrc
  have hbr : ComputableInPolyTime (fun p : PArg ↦
      mergeNodeFormula p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        p.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.2
        (.branch p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2)) encP encFormula :=
    (polyTime_or.comp ((polyTime_and.comp (haP.prod ha2)).prod
      (polyTime_and.comp ((polyTime_neg.comp haP).prod ha1)))).of_enc_eq fun _ ↦ congrArg _ rfl
  let hLiftIdx {X : Type} {encX : X ↪ List Bool} {Γf : X → List (Formula ℕ)}
      (hΓX : ComputableInPolyTime Γf encX (encList encFormula))
      {fI fO : X → ℕ} (hI : ComputableInPolyTime fI encX encNat)
      (hO : ComputableInPolyTime fO encX encNat) :
      ComputableInPolyTime (fun x ↦ chunkImpsLiftIdx (Γf x) (fI x) (fO x)) encX encNat :=
    (((listIsEmpty' encFormula).comp hΓX).ite' hI
      (binary_sub.comp ((binary_add.comp (hO.prod (binary_mul.comp ((const 2).prod
        (unary_to_binary.comp ((length_list encFormula).comp hΓX)))))).prod
          (const 1)))).of_enc_eq fun _ ↦ congrArg _ rfl
  let St : Type := (PArg × (List (Formula ℕ × QBFeFregeStep) × ℕ)) × (ℕ × ℕ)
  let encStL := encPair encP (encPair (encList encQBFeFregeEntry) encNat)
  let encSt : St ↪ List Bool := encPair encStL (encPair encNat encNat)
  let eAt (p : PArg) (i' id : ℕ) : ℕ :=
    mresExtId p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      p.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i' p.1.1.1.1.1.1.1.1.1.1.2 id
  let brAt (p : PArg) : Formula ℕ :=
    mergeNodeFormula p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      p.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.2
      (.branch p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2)
  have hApp := listAppend encQBFeFregeEntry
  have hStage1 : ComputableInPolyTime (fun p : PArg ↦
      let (cEq, done) := chunkDagEquiv p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
        p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        p.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.1.1.2
        p.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.1.1.2 p.1.1.2 p.1.2
        (p.1.2.map fun q ↦ (q.1, q.1)) p.2
      let Γ := p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; let u := p.1.1.1.1.1.1.1.1.1.2
      let iEq := findPairIdx done (p.1.1.1.1.1.2, p.1.1.1.1.1.2)
      let eNew := eAt p p.1.1.1.1.1.1.1.1.1.1.1.1.2 (p.1.1.1.1.1.1.1.1.1.1.1.1.2 + 2)
      let iDef := findExtLineIdx p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 eNew
      let o1 := p.2 + cEq.length
      let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom u) (.atom eNew))) o1
      let o2 := o1 + cMem.length
      let cLDef := chunkImpsLift Γ (formulaIff (.atom eNew) (brAt p)) iDef o2
      let o3 := o2 + cLDef.length
      let cT1 := chunkIffTransImps Γ (.atom u) (.atom eNew) (brAt p) (o2 - 1)
        (chunkImpsLiftIdx Γ iDef o2) o3
      let o4 := o3 + cT1.length
      ((p, (cEq ++ cMem ++ cLDef ++ cT1, iEq)), (o4, o4 - 1))) encP encSt := by
    let hLen {f} (hf : ComputableInPolyTime f encP (encList encQBFeFregeEntry)) :=
      unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)
    have hiEq := polyTime_findPairIdx.comp (hDag.snd'.prod (hrSrc.prod hrSrc))
    have hiDef := polyTime_findExtLineIdx.comp (hls0.prod heNew)
    have ho1 := binary_add.comp (hoff.prod (hLen hDag.fst'))
    have hcMem := computableInPolyTime_chunkImpsMem.comp
      ((hΓ.prod (idxOfWithInput hΓ (polyTime_iff.comp (haU.prod haNew)))).prod ho1)
    have ho2 := binary_add.comp (ho1.prod (hLen hcMem))
    have hcLDef := computableInPolyTime_chunkImpsLift.comp
      (((hΓ.prod (polyTime_iff.comp (haNew.prod hbr))).prod hiDef).prod ho2)
    have ho3 := binary_add.comp (ho2.prod (hLen hcLDef))
    have hcT1 := polyTime_chunkIffTransImps.comp ((((((hΓ.prod haU).prod haNew).prod hbr).prod
      (binary_sub.comp (ho2.prod (const 1)))).prod (hLiftIdx hΓ hiDef ho2)).prod ho3)
    have ho4 := binary_add.comp (ho3.prod (hLen hcT1))
    have hAcc1 := hApp.comp ((hApp.comp ((hApp.comp (hDag.fst'.prod hcMem)).prod hcLDef)).prod hcT1)
    exact ((id'.prod (hAcc1.prod hiEq)).prod
      (ho4.prod (binary_sub.comp (ho4.prod (const 1))))).of_enc_eq fun _ ↦ by
      refine congrArg _ ?_; dsimp only [Function.comp_apply]
  have hStage2 : ComputableInPolyTime (fun s : St ↦
      let p := s.1.1; let acc1 := s.1.2.1; let iEq := s.1.2.2; let o4 := s.2.1; let iT1 := s.2.2
      let Γ := p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2; let i := p.1.1.1.1.1.1.1.1.1.1.1.1.2
      let e1 := eAt p i p.1.1.1.1.1.1.1.2; let e2 := eAt p i p.1.1.1.1.1.1.2
      let eCh := eAt p i p.1.1.1.1.1.2; let piv := p.1.1.1.1.1.1.1.1.2
      let cBr := if p.1.1.1.1.2 then instSchema schemaBranchTrue ![.atom piv, .atom e1, .atom e2] o4
        else instSchema schemaBranchFalse ![.atom piv, .atom e1, .atom e2] o4
      let condF := if p.1.1.1.1.2 then .atom piv else Proposition.neg (.atom piv)
      let o5 := o4 + cBr.length
      let cLBr := chunkImpsLift Γ (.imp condF (formulaIff (brAt p) (.atom eCh))) (o5 - 1) o5
      let o6 := o5 + cLBr.length
      let cMpBr := chunkImpsMp Γ condF (formulaIff (brAt p) (.atom eCh))
        (chunkImpsLiftIdx Γ (o5 - 1) o5) p.1.1.1.2 o6
      let o7 := o6 + cMpBr.length
      let cT2 := chunkIffTransImps Γ (.atom p.1.1.1.1.1.1.1.1.1.2) (brAt p) (.atom eCh)
        iT1 (o7 - 1) o7
      let o8 := o7 + cT2.length
      ((p, (acc1 ++ cBr ++ cLBr ++ cMpBr ++ cT2, iEq)), (o8, o8 - 1))) encSt encSt := by
    let hLenS {f} (hf : ComputableInPolyTime f encSt (encList encQBFeFregeEntry)) :=
      unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)
    have hPs := (fst encStL (encPair encNat encNat)).fst'
    have hAcc1 := (fst encStL (encPair encNat encNat)).snd'.fst'
    have hiEqS := (fst encStL (encPair encNat encNat)).snd'.snd'
    have ho4 := (snd encStL (encPair encNat encNat)).fst'
    have hiT1 := (snd encStL (encPair encNat encNat)).snd'
    have hΓs := hΓ.comp hPs; have haUs := haU.comp hPs; have haPs := haP.comp hPs
    have ha1s := ha1.comp hPs; have ha2s := ha2.comp hPs; have haChs := haCh.comp hPs
    have hbrs := hbr.comp hPs; have hIsTs := hIsT.comp hPs; have hiConds := hiCond.comp hPs
    have hcBr := hIsTs.ite' (polyTime_instSchema3 schemaBranchTrue haPs ha1s ha2s ho4)
      (polyTime_instSchema3 schemaBranchFalse haPs ha1s ha2s ho4)
    have ho5 := binary_add.comp (ho4.prod (hLenS hcBr))
    have hiBr := binary_sub.comp (ho5.prod (const 1))
    have hCondF := hIsTs.ite' haPs (polyTime_neg.comp haPs)
    have hcLBr := computableInPolyTime_chunkImpsLift.comp
      (((hΓs.prod (polyTime_imp.comp (hCondF.prod (polyTime_iff.comp (hbrs.prod haChs))))).prod
        hiBr).prod ho5)
    have ho6 := binary_add.comp (ho5.prod (hLenS hcLBr))
    have hcMpBr := computableInPolyTime_chunkImpsMp.comp
      (((((hΓs.prod hCondF).prod (polyTime_iff.comp (hbrs.prod haChs))).prod
        (hLiftIdx hΓs hiBr ho5)).prod hiConds).prod ho6)
    have ho7 := binary_add.comp (ho6.prod (hLenS hcMpBr))
    have hcT2 := polyTime_chunkIffTransImps.comp ((((((hΓs.prod haUs).prod hbrs).prod haChs).prod
      hiT1).prod (binary_sub.comp (ho7.prod (const 1)))).prod ho7)
    have ho8 := binary_add.comp (ho7.prod (hLenS hcT2))
    have hAcc2 := hApp.comp ((hApp.comp ((hApp.comp (hAcc1.prod hcBr)).prod hcLBr)).prod hcMpBr)
    exact ((hPs.prod ((hApp.comp (hAcc2.prod hcT2)).prod hiEqS)).prod
      (ho8.prod (binary_sub.comp (ho8.prod (const 1))))).of_enc_eq fun _ ↦ by
      refine congrArg _ ?_; dsimp only [Function.comp_apply]
  have hStage3 : ComputableInPolyTime (fun s : St ↦
      let p := s.1.1; let Γ := p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      let eCh := eAt p p.1.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.2
      let eSrc := eAt p p.1.1.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.2
      let cLEq := chunkImpsLift Γ (formulaIff (.atom eCh) (.atom eSrc)) s.1.2.2 s.2.1
      let o9 := s.2.1 + cLEq.length
      let cT3 := chunkIffTransImps Γ (.atom p.1.1.1.1.1.1.1.1.1.2) (.atom eCh) (.atom eSrc)
        s.2.2 (chunkImpsLiftIdx Γ s.1.2.2 s.2.1) o9
      s.1.2.1 ++ cLEq ++ cT3) encSt (encList encQBFeFregeEntry) := by
    let hLenS {f} (hf : ComputableInPolyTime f encSt (encList encQBFeFregeEntry)) :=
      unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)
    have hPs := (fst encStL (encPair encNat encNat)).fst'
    have hAcc2 := (fst encStL (encPair encNat encNat)).snd'.fst'
    have hiEqS := (fst encStL (encPair encNat encNat)).snd'.snd'
    have ho8 := (snd encStL (encPair encNat encNat)).fst'
    have hiT2 := (snd encStL (encPair encNat encNat)).snd'
    have hΓs := hΓ.comp hPs; have haUs := haU.comp hPs
    have haChs := haCh.comp hPs; have haSrcs := haSrc.comp hPs
    have hcLEq := computableInPolyTime_chunkImpsLift.comp
      (((hΓs.prod (polyTime_iff.comp (haChs.prod haSrcs))).prod hiEqS).prod ho8)
    have ho9 := binary_add.comp (ho8.prod (hLenS hcLEq))
    have hcT3 := polyTime_chunkIffTransImps.comp ((((((hΓs.prod haUs).prod haChs).prod haSrcs).prod
      hiT2).prod (hLiftIdx hΓs hiEqS ho8)).prod ho9)
    exact (hApp.comp ((hApp.comp (hAcc2.prod hcLEq)).prod hcT3)).of_enc_eq fun _ ↦ by
      refine congrArg _ ?_; dsimp only [Function.comp_apply]
  exact (hStage3.comp (hStage2.comp hStage1)).of_enc_eq fun _ ↦ congrArg _ rfl

end PrenexQBF
end PaperLib
