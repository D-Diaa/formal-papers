module

public import PaperLib.Computability.Circuit.CopyTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Boolean Circuit Fan-Out Reduction

This module builds on `PaperLib.Computability.Circuit.CopyTree` to prove the standard binary
copy-tree fan-out reduction: every De Morgan Boolean circuit with `s` gates and `o` outputs can be
transformed into a semantically equivalent Boolean circuit in which every input and internal-gate
wire has total fan-out at most `2` (and fan-in at most `2`), with size `≤ 7 * s + 3 * o` and depth
`≤ (2 * Nat.clog 2 (2 * s + o) + 1) * (depth + 1)`.

## Main definitions

- `PaperLib.Circuits.ConsumerOcc`: consumer occurrence (gate argument slot or output slot) in a
  Boolean circuit.
- `PaperLib.Circuits.consumerWire`, `PaperLib.Circuits.consumerSlot`: wire read by and unique slot
  index of each consumer occurrence.
- `PaperLib.Circuits.toFanOutTwo`: explicit fan-out-`2` transformation for any De Morgan Boolean
  circuit.

## Main results

- `PaperLib.Circuits.eval_toFanOutTwo`: semantic preservation on all Boolean inputs.
- `PaperLib.Circuits.hasMaxFanOut_toFanOutTwo`: every wire in `toFanOutTwo c` has fan-out `≤ 2`.
- `PaperLib.Circuits.size_toFanOutTwo_le`: linear size bound `size ≤ 7 * c.size + 3 * o`.
- `PaperLib.Circuits.depth_toFanOutTwo_le`: logarithmic depth blow-up bound.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Chapter 6, Cambridge
  University Press, 2009.
- Y. Babichenko and A. Rubinstein, *Settling the Complexity of Nash Equilibrium in Congestion
  Games*, SIAM Journal on Computing, 2026, doi:10.1137/21m1430042.
-/

public section

namespace PaperLib.Circuits

open Cslib.Circuits Finset

section FanOutTwo

/-- Consumer occurrence in a circuit `c`: either an argument slot `(k, j)` of internal gate `k`, or
a designated output slot `j`. -/
abbrev ConsumerOcc {n o : ℕ} (c : Circuit Boolean.signature n o) :=
  (Σ k : Fin c.size, Fin (Boolean.signature.Arity (c.program.lines k).op)) ⊕ Fin o

/-- The wire read by a consumer occurrence `occ` in `c`. -/
@[expose]
def consumerWire {n o : ℕ} (c : Circuit Boolean.signature n o) (occ : ConsumerOcc c) :
    Wire n c.size :=
  match occ with
  | .inl ⟨k, j⟩ => (c.program.lines k).wires j
  | .inr j => c.outputs j

@[simp]
theorem consumerWire_inl {n o : ℕ} (c : Circuit Boolean.signature n o) (k : Fin c.size)
    (j : Fin (Boolean.signature.Arity (c.program.lines k).op)) :
    consumerWire c (.inl ⟨k, j⟩) = (c.program.lines k).wires j := rfl

@[simp]
theorem consumerWire_inr {n o : ℕ} (c : Circuit Boolean.signature n o) (j : Fin o) :
    consumerWire c (.inr j) = c.outputs j := rfl

/-- Enumerates every consumer occurrence of `c` without duplicates. -/
def allConsumerOccs {n o : ℕ} (c : Circuit Boolean.signature n o) : List (ConsumerOcc c) :=
  ((List.finRange c.size).flatMap fun k ↦
    (List.finRange (Boolean.signature.Arity (c.program.lines k).op)).map fun j ↦
      Sum.inl ⟨k, j⟩) ++
  (List.finRange o).map Sum.inr

private theorem nodup_flatMap_aux {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | @cons a l ha hl ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
      ih (fun b hb ↦ hf b (List.mem_cons_of_mem _ hb))
         (fun b hb c hc hbc ↦
           hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc),
      fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hxb⟩ := hy
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)
      (fun h ↦ ha b hb h) x hx hxb

private theorem list_sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ j : Fin m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

private theorem list_filter_finRange_length {m : ℕ} (p : Fin m → Bool) :
    ((List.finRange m).filter p).length = (Finset.univ.filter fun j : Fin m ↦ p j = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  congr 1; ext j; simp

theorem nodup_allConsumerOccs {n o : ℕ} (c : Circuit Boolean.signature n o) :
    (allConsumerOccs c).Nodup := by
  rw [allConsumerOccs, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_flatMap_aux (List.nodup_finRange c.size) ?_ ?_
    · intro k _
      exact (List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl)
    · intro k₁ _ k₂ _ hne occ h₁ h₂
      simp only [List.mem_map] at h₁ h₂
      obtain ⟨_, _, rfl⟩ := h₁
      obtain ⟨_, _, h⟩ := h₂
      cases h; exact hne rfl
  · exact (List.nodup_finRange o).map (fun _ _ h ↦ by cases h; rfl)
  · intro occ h₁ occ' h₂ heq
    subst heq
    simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
    obtain ⟨_, _, _, _, rfl⟩ := h₁
    obtain ⟨_, _, h⟩ := h₂
    cases h

theorem mem_allConsumerOccs {n o : ℕ} (c : Circuit Boolean.signature n o) (occ : ConsumerOcc c) :
    occ ∈ allConsumerOccs c := by
  rw [allConsumerOccs, List.mem_append]
  cases occ with
  | inl p =>
    left; simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, rfl⟩
  | inr j =>
    right; simp only [List.mem_map]
    exact ⟨j, List.mem_finRange j, rfl⟩

/-- List of all consumer occurrences reading wire `w` in `c`. -/
def wireConsumerList {n o : ℕ} (c : Circuit Boolean.signature n o) (w : Wire n c.size) :
    List (ConsumerOcc c) :=
  (allConsumerOccs c).filter fun occ ↦ decide (consumerWire c occ = w)

theorem length_wireConsumerList {n o : ℕ} (c : Circuit Boolean.signature n o) (w : Wire n c.size) :
    (wireConsumerList c w).length = circuitWireFanOut c w := by
  rw [wireConsumerList, allConsumerOccs, List.filter_append, List.length_append,
    circuitWireFanOut_eq]
  congr 1
  · rw [List.filter_flatMap, List.length_flatMap, programWireFanOut_eq_sum]
    have hsum : ∀ (l : List (Fin c.size)),
        (l.map fun k ↦
          (((List.finRange (Boolean.signature.Arity (c.program.lines k).op)).map
            fun j ↦ (Sum.inl ⟨k, j⟩ : ConsumerOcc c)).filter
            fun occ ↦ decide (consumerWire c occ = w)).length).sum =
        (l.map fun k ↦ lineWireCount (c.program.lines k) w).sum := by
      intro l; congr 1; refine List.map_congr_left fun k _ ↦ ?_
      rw [List.filter_map, List.length_map, lineWireCount_eq_card]
      have hlen := list_filter_finRange_length
        (fun j : Fin (Boolean.signature.Arity (c.program.lines k).op) ↦
          decide ((c.program.lines k).wires j = w))
      rw [show ((fun occ ↦ decide (consumerWire c occ = w)) ∘ fun j ↦ Sum.inl ⟨k, j⟩) =
          (fun j ↦ decide ((c.program.lines k).wires j = w)) from rfl, hlen]
      simp only [decide_eq_true_eq]
    rw [hsum, list_sum_map_finRange]
  · rw [List.filter_map, List.length_map]
    have hlen := list_filter_finRange_length (fun j : Fin o ↦ decide (c.outputs j = w))
    rw [show ((fun occ ↦ decide (consumerWire c occ = w)) ∘ Sum.inr) =
        (fun j ↦ decide (c.outputs j = w)) from rfl, hlen]
    simp only [decide_eq_true_eq]

/-- Unique slot index in `Fin (circuitWireFanOut c w)` assigned to every consumer occurrence
reading wire `w`. -/
def consumerSlot {n o : ℕ} (c : Circuit Boolean.signature n o) (occ : ConsumerOcc c) :
    Fin (circuitWireFanOut c (consumerWire c occ)) :=
  ⟨(wireConsumerList c (consumerWire c occ)).idxOf occ, by
    rw [← length_wireConsumerList]
    exact List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨mem_allConsumerOccs c occ, by simp⟩)⟩

theorem consumerSlot_injective {n o : ℕ} (c : Circuit Boolean.signature n o)
    {occ₁ occ₂ : ConsumerOcc c} (hw : consumerWire c occ₁ = consumerWire c occ₂)
    (hidx : (consumerSlot c occ₁).val = (consumerSlot c occ₂).val) : occ₁ = occ₂ := by
  have h1 : occ₁ ∈ wireConsumerList c (consumerWire c occ₁) :=
    List.mem_filter.mpr ⟨mem_allConsumerOccs c occ₁, by simp⟩
  have h2 : occ₂ ∈ wireConsumerList c (consumerWire c occ₁) :=
    List.mem_filter.mpr ⟨mem_allConsumerOccs c occ₂, by simp [hw]⟩
  dsimp only [consumerSlot] at hidx
  rw [← hw] at hidx
  have hlt1 : (wireConsumerList c (consumerWire c occ₁)).idxOf occ₁ <
      (wireConsumerList c (consumerWire c occ₁)).length := List.idxOf_lt_length_of_mem h1
  have hlt2 : (wireConsumerList c (consumerWire c occ₁)).idxOf occ₂ <
      (wireConsumerList c (consumerWire c occ₁)).length := List.idxOf_lt_length_of_mem h2
  have hget := congrArg (fun i ↦ (wireConsumerList c (consumerWire c occ₁))[i]?) hidx
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, List.getElem_idxOf,
    List.getElem_idxOf] at hget
  exact Option.some.inj hget

/-- Topological ordering property: every argument wire of gate `k` in `p` refers to an input or a
strictly earlier gate `< k.val`. -/
private theorem program_lines_wires_lt {n g : ℕ} (p : Program Boolean.signature n g) (k : Fin g) :
    ∀ j : Fin (Boolean.signature.Arity (p.lines k).op),
      match (p.lines k).wires j with | .input _ => True | .gate m => m.val < k.val := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g' p' line ih =>
    cases k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last]
      intro j
      dsimp only [Line.mapWires] at j ⊢
      dsimp only [Function.comp_apply]
      rw [Wire.Renaming.castSucc_apply, Fin.val_last]
      cases line.wires j with
      | input _ => trivial
      | gate m => exact m.isLt
    | cast k' =>
      rw [Program.lines_gate_castSucc]
      intro j
      dsimp only [Line.mapWires] at j ⊢
      dsimp only [Function.comp_apply]
      rw [Wire.Renaming.castSucc_apply, Fin.val_castSucc]
      have hk := ih k' j
      cases hw : (p'.lines k').wires j with
      | input _ => simp
      | gate m =>
        rw [hw] at hk
        simp [Wire.castSucc_gate, hk]

/-- Intermediate state while building the fan-out-2 circuit: current program `prog`, plus a
ready-to-use copy bank `bank w : Fin (circuitWireFanOut c w) → Wire n g` for every wire `w`
processed so far (inputs and gates `< stage`). -/
private structure BuildState {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ) where
  g : ℕ
  prog : Program Boolean.signature n g
  bank : ∀ (w : Wire n c.size), (match w with | .input _ => True | .gate k => k.val < stage) →
    Fin (circuitWireFanOut c w) → Wire n g

/-- Phase 1: build copy trees for all `n` input wires `0, ..., n - 1`. -/
private def buildInputTrees {n o : ℕ} (c : Circuit Boolean.signature n o) :
    ∀ (m : ℕ), m ≤ n →
      Σ (g : ℕ) (_ : Program Boolean.signature n g),
        ∀ i : Fin n, i.val < m → Fin (circuitWireFanOut c (.input i)) → Wire n g
  | 0, _ => ⟨0, .empty, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | m + 1, hm =>
      let prev := buildInputTrees c m (Nat.le_of_succ_le hm)
      let i₀ : Fin n := ⟨m, hm⟩
      let res := appendCopyTree (circuitWireFanOut c (.input i₀)) prev.2.1 (.input i₀)
      ⟨prev.1 + res.extra, res.prog, fun i hi ↦
        if hlt : i.val < m then
          fun slot ↦ (prev.2.2 i hlt slot).castAdd res.extra
        else
          have heq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
          heq ▸ res.copies⟩

/-- Phase 2: step through original gates `0, ..., c.size - 1`, appending each gate (rewired to
fresh copies from earlier wires' copy banks) followed by its own copy tree. -/
private def buildGateTrees {n o : ℕ} (c : Circuit Boolean.signature n o) :
    ∀ (stage : ℕ), stage ≤ c.size → BuildState c stage
  | 0, _ =>
      let inp := buildInputTrees c n le_rfl
      ⟨inp.1, inp.2.1, fun w hw ↦
        match w, hw with
        | .input i, _ => inp.2.2 i i.isLt
        | .gate _, h => absurd h (Nat.not_lt_zero _)⟩
  | stage + 1, hst =>
      let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
      let k₀ : Fin c.size := ⟨stage, hst⟩
      let origLine := c.program.lines k₀
      have harg_lt : ∀ j : Fin (Boolean.signature.Arity origLine.op),
          match origLine.wires j with | .input _ => True | .gate m => m.val < stage := fun j ↦ by
        have hlt := program_lines_wires_lt c.program k₀ j
        cases hw : origLine.wires j with
        | input _ => trivial
        | gate m => rw [hw] at hlt; exact hlt
      let newLine : Line Boolean.signature n prev.g :=
        ⟨origLine.op, fun j ↦
          prev.bank (origLine.wires j) (harg_lt j) (consumerSlot c (.inl ⟨k₀, j⟩))⟩
      let p1 := prev.prog.gate newLine
      let newGateWire : Wire n (prev.g + 1) := .gate (Fin.last prev.g)
      let res := appendCopyTree (circuitWireFanOut c (.gate k₀)) p1 newGateWire
      ⟨prev.g + 1 + res.extra, res.prog, fun w hw ↦
        match w, hw with
        | .input i, _ => fun slot ↦ ((prev.bank (.input i) trivial slot).castSucc).castAdd res.extra
        | .gate m, hlt =>
            if hm : m.val < stage then
              fun slot ↦ ((prev.bank (.gate m) hm slot).castSucc).castAdd res.extra
            else
              have heq : m = k₀ := Fin.ext (by dsimp [k₀]; omega)
              heq ▸ res.copies⟩

/-- **Fan-out-2 Boolean circuit transformation**: replaces every wire of `c` with a binary copy tree
of unary `not` buffers so that every wire in the resulting circuit has total fan-out at most `2`.
-/
def toFanOutTwo {n o : ℕ} (c : Circuit Boolean.signature n o) :
    Circuit Boolean.signature n o :=
  let final := buildGateTrees c c.size le_rfl
  ⟨final.prog, fun j ↦
    final.bank (c.outputs j) (by cases c.outputs j <;> simp)
      (consumerSlot c (.inr j))⟩

private theorem buildInputTrees_eval {n o : ℕ} (c : Circuit Boolean.signature n o) (m : ℕ)
    (hm : m ≤ n) (x : Fin n → Bool) :
    ∀ (i : Fin n) (hi : i.val < m) (slot : Fin (circuitWireFanOut c (.input i))),
      (buildInputTrees c m hm).2.1.trace Boolean.interpretation x
        ((buildInputTrees c m hm).2.2 i hi slot) = x i := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi slot
    dsimp only [buildInputTrees]
    obtain ⟨hpres, hcopy⟩ :=
      appendCopyTree_eval (buildInputTrees c m (Nat.le_of_succ_le hm)).2.1
        (.input ⟨m, hm⟩) (circuitWireFanOut c (.input ⟨m, hm⟩)) x
    split_ifs with hlt
    · rw [hpres]; exact ih (Nat.le_of_succ_le hm) i hlt slot
    · have heq : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      subst heq; simpa using hcopy slot

private theorem buildGateTrees_eval {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ)
    (hst : stage ≤ c.size) (x : Fin n → Bool) :
    ∀ (w : Wire n c.size)
      (hw : match w with | .input _ => True | .gate k => k.val < stage)
      (slot : Fin (circuitWireFanOut c w)),
      (buildGateTrees c stage hst).prog.trace Boolean.interpretation x
        ((buildGateTrees c stage hst).bank w hw slot) =
      c.program.trace Boolean.interpretation x w := by
  induction stage with
  | zero =>
    intro w hw slot
    cases w with
    | input i => exact buildInputTrees_eval c n le_rfl x i i.isLt slot
    | gate k => exact absurd hw (Nat.not_lt_zero _)
  | succ stage ih =>
    intro w hw slot
    dsimp only [buildGateTrees]
    let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
    let k₀ : Fin c.size := ⟨stage, hst⟩
    let origLine := c.program.lines k₀
    obtain ⟨hpres, hcopy⟩ := appendCopyTree_eval (prev.prog.gate _) (.gate (Fin.last prev.g))
      (circuitWireFanOut c (.gate k₀)) x
    cases w with
    | input i =>
      rw [hpres, Program.trace_gate_castSucc]
      exact ih (Nat.le_of_succ_le hst) (.input i) trivial slot
    | gate m =>
      dsimp only
      split_ifs with hm
      · rw [hpres, Program.trace_gate_castSucc]
        exact ih (Nat.le_of_succ_le hst) (.gate m) hm slot
      · have heq : m = k₀ := Fin.ext (by dsimp [k₀]; omega)
        subst heq
        have hc : (appendCopyTree _ _ _).prog.trace Boolean.interpretation x
            ((appendCopyTree _ _ _).copies slot) =
            (prev.prog.gate _).trace Boolean.interpretation x (.gate (Fin.last prev.g)) :=
          hcopy slot
        simpa only [eq_rec_constant] using hc.trans (by
          change (prev.prog.gate _).eval Boolean.interpretation x (Fin.last prev.g) =
            c.program.eval Boolean.interpretation x k₀
          rw [Program.eval_gate_last, ← Program.lines_eval c.program Boolean.interpretation x k₀]
          unfold Line.eval
          congr 1; funext j
          exact ih (Nat.le_of_succ_le hst) (origLine.wires j) _ _)

/-- **Semantic preservation**: `toFanOutTwo c` computes the exact same Boolean function as `c`. -/
@[simp]
theorem eval_toFanOutTwo {n o : ℕ} (c : Circuit Boolean.signature n o) (x : Fin n → Bool) :
    (toFanOutTwo c).eval Boolean.interpretation x = c.eval Boolean.interpretation x := by
  funext j
  exact buildGateTrees_eval c c.size le_rfl x (c.outputs j) _ (consumerSlot c (.inr j))

private theorem sum_circuitWireFanOut {n o : ℕ} (c : Circuit Boolean.signature n o) :
    ∑ w : Wire n c.size, circuitWireFanOut c w =
      (∑ k : Fin c.size, Boolean.signature.Arity (c.program.lines k).op) + o := by
  have h1 : ∀ w, circuitWireFanOut c w = (wireConsumerList c w).length :=
    fun w ↦ (length_wireConsumerList c w).symm
  simp_rw [h1]
  have hpart : ∑ w : Wire n c.size, (wireConsumerList c w).length =
      (allConsumerOccs c).length := by
    have hmap : ∀ l : List (ConsumerOcc c),
        ∑ w : Wire n c.size, (l.filter fun occ ↦ decide (consumerWire c occ = w)).length =
          l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons, List.length_cons, ← ih]
        have hsingle : ∑ w : Wire n c.size, (if decide (consumerWire c a = w) then 1 else 0) =
          1 := by
          simp
        have hsplit : ∀ w : Wire n c.size,
            (if decide (consumerWire c a = w) then
              a :: l.filter (fun occ ↦ decide (consumerWire c occ = w))
            else l.filter (fun occ ↦ decide (consumerWire c occ = w))).length =
            (l.filter (fun occ ↦ decide (consumerWire c occ = w))).length +
              (if decide (consumerWire c a = w) then 1 else 0) := fun w ↦ by
          split_ifs <;> simp
        simp_rw [hsplit, sum_add_distrib, hsingle]
    exact hmap (allConsumerOccs c)
  rw [hpart, allConsumerOccs, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange]
  congr 1
  simp only [List.length_map, List.length_finRange]
  exact list_sum_map_finRange _

/-- **Linear size bound**: `toFanOutTwo c` has at most `7 * c.size + 3 * o` gates. -/
theorem size_toFanOutTwo_le {n o : ℕ} (c : Circuit Boolean.signature n o) :
    (toFanOutTwo c).size ≤ 7 * c.size + 3 * o := by
  have hinp : ∀ (m : ℕ) (hm : m ≤ n),
      (buildInputTrees c m hm).1 ≤
        3 * ∑ i : Fin n with i.val < m, circuitWireFanOut c (.input i) := by
    intro m; induction m with
    | zero => intro _; simp [buildInputTrees]
    | succ m ih =>
      intro hm
      dsimp only [buildInputTrees]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := appendCopyTree_extra_le (buildInputTrees c m (Nat.le_of_succ_le hm)).2.1
        (.input ⟨m, hm⟩) (circuitWireFanOut c (.input ⟨m, hm⟩))
      have hsplit : ∑ i : Fin n with i.val < m + 1, circuitWireFanOut c (.input i) =
          (∑ i : Fin n with i.val < m, circuitWireFanOut c (.input i)) +
            circuitWireFanOut c (.input ⟨m, hm⟩) := by
        have hsub : (univ.filter fun i : Fin n ↦ i.val < m + 1) =
            (univ.filter fun i : Fin n ↦ i.val < m) ∪ {⟨m, hm⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, Fin.ext_iff]
          omega
        rw [hsub, sum_union (by simp)]
        simp
      rw [hsplit]; omega
  have hgate : ∀ (stage : ℕ) (hst : stage ≤ c.size),
      (buildGateTrees c stage hst).g ≤
        (buildInputTrees c n le_rfl).1 + stage +
          3 * ∑ k : Fin c.size with k.val < stage, circuitWireFanOut c (.gate k) := by
    intro stage; induction stage with
    | zero => intro _; simp [buildGateTrees]
    | succ stage ih =>
      intro hst
      dsimp only [buildGateTrees]
      let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
      let k₀ : Fin c.size := ⟨stage, hst⟩
      let origLine := c.program.lines k₀
      let newLine : Line Boolean.signature n prev.g :=
        ⟨origLine.op, fun j ↦
          prev.bank (origLine.wires j)
            (by
              have hlt := program_lines_wires_lt c.program k₀ j
              cases hw : origLine.wires j with
              | input _ => trivial
              | gate m => rw [hw] at hlt; exact hlt)
            (consumerSlot c (.inl ⟨k₀, j⟩))⟩
      have h1 := ih (Nat.le_of_succ_le hst)
      have h2 := appendCopyTree_extra_le (prev.prog.gate newLine) (Wire.gate (Fin.last prev.g))
        (circuitWireFanOut c (.gate k₀))
      have hsplit : ∑ k : Fin c.size with k.val < stage + 1, circuitWireFanOut c (.gate k) =
          (∑ k : Fin c.size with k.val < stage, circuitWireFanOut c (.gate k)) +
            circuitWireFanOut c (.gate ⟨stage, hst⟩) := by
        have hsub : (univ.filter fun k : Fin c.size ↦ k.val < stage + 1) =
            (univ.filter fun k : Fin c.size ↦ k.val < stage) ∪ {⟨stage, hst⟩} := by
          ext k; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, Fin.ext_iff]
          omega
        rw [hsub, sum_union (by simp)]
        simp
      rw [hsplit]
      change prev.g + 1 + (appendCopyTree (circuitWireFanOut c (.gate k₀))
        (prev.prog.gate newLine) (Wire.gate (Fin.last prev.g))).extra ≤ _
      dsimp only [prev, k₀] at h2 ⊢
      omega
  have htotal : (toFanOutTwo c).size ≤
      c.size + 3 * ∑ w : Wire n c.size, circuitWireFanOut c w := by
    change (buildGateTrees c c.size le_rfl).g ≤ _
    have hg := hgate c.size le_rfl
    have hi := hinp n le_rfl
    have hfilt_i : (univ.filter fun i : Fin n ↦ i.val < n) = univ := by ext i; simp
    have hfilt_k : (univ.filter fun k : Fin c.size ↦ k.val < c.size) = univ := by
      ext k; simp
    rw [hfilt_i] at hi; rw [hfilt_k] at hg
    have hsum_w : ∑ w : Wire n c.size, circuitWireFanOut c w =
        (∑ i : Fin n, circuitWireFanOut c (.input i)) +
          ∑ k : Fin c.size, circuitWireFanOut c (.gate k) := by
      rw [Fintype.sum_equiv (Wire.equiv n c.size) _
        (fun s ↦ circuitWireFanOut c (Sum.elim Wire.input Wire.gate s))
        (fun w ↦ by cases w <;> rfl)]
      rw [Fintype.sum_sum_type]; rfl
    rw [hsum_w]; omega
  have harity : ∑ k : Fin c.size, Boolean.signature.Arity (c.program.lines k).op ≤ 2 * c.size := by
    calc ∑ k : Fin c.size, Boolean.signature.Arity (c.program.lines k).op
        ≤ ∑ _k : Fin c.size, 2 := sum_le_sum fun k _ ↦ by
            cases (c.program.lines k).op <;> simp
      _ = 2 * c.size := by simp [mul_comm]
  rw [sum_circuitWireFanOut] at htotal
  omega

/-- **Depth bound**: every gate and output depth in `toFanOutTwo c` increases by at most a
logarithmic factor `2 * Nat.clog 2 (2 * c.size + o) + 1`. -/
theorem depth_toFanOutTwo_le {n o : ℕ} (c : Circuit Boolean.signature n o) :
    (toFanOutTwo c).depth ≤ (2 * Nat.clog 2 (2 * c.size + o) + 1) * (c.depth + 1) := by
  have hfan_le : ∀ w : Wire n c.size, circuitWireFanOut c w ≤ 2 * c.size + o := by
    intro w
    have hle : circuitWireFanOut c w ≤ ∑ u : Wire n c.size, circuitWireFanOut c u :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ w)
    have harity :
        ∑ k : Fin c.size, Boolean.signature.Arity (c.program.lines k).op ≤ 2 * c.size := by
      calc ∑ k : Fin c.size, Boolean.signature.Arity (c.program.lines k).op
          ≤ ∑ _k : Fin c.size, 2 := sum_le_sum fun k _ ↦ by
              cases (c.program.lines k).op <;> simp
        _ = 2 * c.size := by simp [mul_comm]
    rw [sum_circuitWireFanOut] at hle; omega
  let L := Nat.clog 2 (2 * c.size + o)
  have hclog_le : ∀ w : Wire n c.size, Nat.clog 2 (circuitWireFanOut c w) ≤ L :=
    fun w ↦ Nat.clog_mono_right 2 (hfan_le w)
  have hinp_dep : ∀ (m : ℕ) (hm : m ≤ n) (i : Fin n) (hi : i.val < m)
      (slot : Fin (circuitWireFanOut c (.input i))),
      (buildInputTrees c m hm).2.1.wireDepths ((buildInputTrees c m hm).2.2 i hi slot) ≤
        2 * L := by
    intro m; induction m with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm i hi slot
      dsimp only [buildInputTrees]
      obtain ⟨hpres, hdep⟩ := appendCopyTree_depth (buildInputTrees c m (Nat.le_of_succ_le hm)).2.1
        (.input ⟨m, hm⟩) (circuitWireFanOut c (.input ⟨m, hm⟩))
      split_ifs with hlt
      · rw [hpres]; exact ih (Nat.le_of_succ_le hm) i hlt slot
      · have heq : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        subst heq
        have h := hdep slot
        rw [Program.wireDepths_input, zero_add] at h
        have hc := hclog_le (.input ⟨m, hm⟩)
        have hfinal : (appendCopyTree (circuitWireFanOut c (.input ⟨m, hm⟩))
            (buildInputTrees c m (Nat.le_of_succ_le hm)).2.1 (.input ⟨m, hm⟩)).prog.wireDepths
            ((appendCopyTree (circuitWireFanOut c (.input ⟨m, hm⟩))
              (buildInputTrees c m (Nat.le_of_succ_le hm)).2.1 (.input ⟨m, hm⟩)).copies slot) ≤
            2 * L := by omega
        simpa only [eq_rec_constant] using hfinal
  have hgate_dep : ∀ (stage : ℕ) (hst : stage ≤ c.size) (w : Wire n c.size)
      (hw : match w with | .input _ => True | .gate k => k.val < stage)
      (slot : Fin (circuitWireFanOut c w)),
      (buildGateTrees c stage hst).prog.wireDepths
        ((buildGateTrees c stage hst).bank w hw slot) ≤
        (2 * L + 1) * c.program.wireDepths w + 2 * L := by
    intro stage; induction stage with
    | zero =>
      intro _ w hw slot
      cases w with
      | input i =>
        rw [Program.wireDepths_input, mul_zero, zero_add]
        exact hinp_dep n le_rfl i i.isLt slot
      | gate k => exact absurd hw (Nat.not_lt_zero _)
    | succ stage ih =>
      intro hst w hw slot
      dsimp only [buildGateTrees]
      let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
      let k₀ : Fin c.size := ⟨stage, hst⟩
      let origLine := c.program.lines k₀
      let newLine : Line Boolean.signature n prev.g :=
        ⟨origLine.op, fun j ↦
          prev.bank (origLine.wires j)
            (by
              have hlt := program_lines_wires_lt c.program k₀ j
              cases hw : origLine.wires j with
              | input _ => trivial
              | gate m => rw [hw] at hlt; exact hlt)
            (consumerSlot c (.inl ⟨k₀, j⟩))⟩
      obtain ⟨hpres, hdep⟩ := appendCopyTree_depth (prev.prog.gate newLine)
        (.gate (Fin.last prev.g)) (circuitWireFanOut c (.gate k₀))
      cases w with
      | input i =>
        rw [hpres, Program.wireDepths_gate_castSucc]
        exact ih (Nat.le_of_succ_le hst) (.input i) trivial slot
      | gate m =>
        dsimp only
        split_ifs with hm
        · rw [hpres, Program.wireDepths_gate_castSucc]
          exact ih (Nat.le_of_succ_le hst) (.gate m) hm slot
        · have heq : m = k₀ := Fin.ext (by dsimp [k₀]; omega)
          subst heq
          have h := hdep slot
          have hline_dep : (prev.prog.gate newLine).wireDepths (.gate (Fin.last prev.g)) ≤
              (2 * L + 1) * (c.program.wireDepths (.gate k₀) - 1) + 2 * L + 1 := by
            rw [Program.wireDepths_gateWire, Program.depths_gate_last, Line.depth_le_add_one_iff]
            intro j
            have hj := ih (Nat.le_of_succ_le hst) (origLine.wires j)
              (by
                have hlt := program_lines_wires_lt c.program k₀ j
                cases hw : origLine.wires j with
                | input _ => trivial
                | gate m => rw [hw] at hlt; exact hlt)
              (consumerSlot c (.inl ⟨k₀, j⟩))
            have hlt_dep : c.program.wireDepths (origLine.wires j) + 1 ≤
                c.program.wireDepths (.gate k₀) := by
              have hprog_dep : ∀ {g : ℕ} (p : Program Boolean.signature n g) (k : Fin g),
                  ∀ j : Fin (Boolean.signature.Arity (p.lines k).op),
                    p.wireDepths ((p.lines k).wires j) + 1 ≤ p.depths k := by
                intro g p; induction p with
                | empty => intro k; exact Fin.elim0 k
                | @gate g' p' line ih' =>
                  intro k
                  cases k using Fin.lastCases with
                  | last =>
                    rw [Program.lines_gate_last]
                    intro j
                    dsimp only [Line.mapWires] at j ⊢
                    dsimp only [Function.comp_apply]
                    rw [Wire.Renaming.castSucc_apply, Program.wireDepths_gate_castSucc,
                      Program.depths_gate_last]
                    have hle := (line.depth_le_add_one_iff p'.wireDepths
                      (d := line.depth p'.wireDepths - 1)).mp
                      (by have := line.depth_pos p'.wireDepths; omega) j
                    have := line.depth_pos p'.wireDepths; omega
                  | cast k' =>
                    rw [Program.lines_gate_castSucc]
                    intro j
                    dsimp only [Line.mapWires] at j ⊢
                    dsimp only [Function.comp_apply]
                    rw [Wire.Renaming.castSucc_apply, Program.wireDepths_gate_castSucc,
                      Program.depths_gate_castSucc]
                    exact ih' k' j
              exact hprog_dep c.program k₀ j
            have hmul : (2 * L + 1) * c.program.wireDepths (origLine.wires j) ≤
                (2 * L + 1) * (c.program.wireDepths (.gate k₀) - 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have hq_eq : prev.prog.wireDepths (newLine.wires j) =
                (buildGateTrees c stage (Nat.le_of_succ_le hst)).prog.wireDepths
                  ((buildGateTrees c stage (Nat.le_of_succ_le hst)).bank (origLine.wires j)
                    (by
                      have hlt := program_lines_wires_lt c.program k₀ j
                      cases hw : origLine.wires j with
                      | input _ => trivial
                      | gate m => rw [hw] at hlt; exact hlt)
                    (consumerSlot c (.inl ⟨k₀, j⟩))) := rfl
            rw [hq_eq]
            omega
          have hc := hclog_le (.gate k₀)
          have hpos_dep : 1 ≤ c.program.wireDepths (.gate k₀) := by
            have hprog_pos : ∀ {g : ℕ} (p : Program Boolean.signature n g) (k : Fin g),
                1 ≤ p.depths k := by
              intro g p; induction p with
              | empty => intro k; exact Fin.elim0 k
              | gate p' line ih' =>
                intro k; cases k using Fin.lastCases with
                | last =>
                  rw [Program.depths_gate_last]
                  exact Nat.succ_le_of_lt (line.depth_pos p'.wireDepths)
                | cast k' => simpa using ih' k'
            rw [Program.wireDepths_gateWire]
            exact hprog_pos c.program k₀
          have hstep_mul : (2 * L + 1) * (c.program.wireDepths (.gate k₀) - 1) + (2 * L + 1) =
              (2 * L + 1) * c.program.wireDepths (.gate k₀) := by
            have := Nat.mul_sub_left_distrib (2 * L + 1) (c.program.wireDepths (.gate k₀)) 1
            rw [mul_one] at this
            have hle : 2 * L + 1 ≤ (2 * L + 1) * c.program.wireDepths (.gate k₀) :=
              Nat.le_mul_of_pos_right _ hpos_dep
            omega
          have hfinal : (appendCopyTree (circuitWireFanOut c (.gate k₀))
              (prev.prog.gate newLine) (.gate (Fin.last prev.g))).prog.wireDepths
              ((appendCopyTree (circuitWireFanOut c (.gate k₀))
                (prev.prog.gate newLine) (.gate (Fin.last prev.g))).copies slot) ≤
              (2 * L + 1) * c.program.wireDepths (.gate k₀) + 2 * L :=
            calc _ ≤ (prev.prog.gate newLine).wireDepths (.gate (Fin.last prev.g)) +
                       2 * Nat.clog 2 (circuitWireFanOut c (.gate k₀)) := h
              _ ≤ ((2 * L + 1) * (c.program.wireDepths (.gate k₀) - 1) + 2 * L + 1) + 2 * L :=
                  Nat.add_le_add hline_dep (Nat.mul_le_mul_left 2 hc)
              _ = (2 * L + 1) * c.program.wireDepths (.gate k₀) + 2 * L := by
                  rw [← hstep_mul]; omega
          simpa only [eq_rec_constant] using hfinal
  rw [Circuit.depth_le_iff]
  intro j
  dsimp only [Circuit.outputDepths, toFanOutTwo, Function.comp_apply]
  have h := hgate_dep c.size le_rfl (c.outputs j) (by cases c.outputs j <;> simp)
    (consumerSlot c (.inr j))
  have hout : c.program.wireDepths (c.outputs j) ≤ c.depth := c.outputDepths_le_depth j
  have hmul : (2 * L + 1) * c.program.wireDepths (c.outputs j) ≤ (2 * L + 1) * c.depth :=
    Nat.mul_le_mul_left _ hout
  have hgoal : (2 * L + 1) * c.depth + 2 * L ≤ (2 * L + 1) * (c.depth + 1) := by
    rw [Nat.mul_add, mul_one]; omega
  exact h.trans (Nat.le_trans (Nat.add_le_add_right hmul _) hgoal)

/-- Whether a consumer occurrence `occ` is pending after `stage` gates have been processed:
its wire is already in `bank`, and if it is a gate argument, its gate index is `≥ stage`. -/
private def occPending {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ)
    (occ : ConsumerOcc c) : Prop :=
  (match consumerWire c occ with | .input _ => True | .gate m => m.val < stage) ∧
  (match occ with | .inl ⟨k, _⟩ => stage ≤ k.val | .inr _ => True)

private instance instDecidableOccPending {n o : ℕ} (c : Circuit Boolean.signature n o)
    (stage : ℕ) (occ : ConsumerOcc c) : Decidable (occPending c stage occ) := by
  unfold occPending
  cases consumerWire c occ <;> cases occ <;> infer_instance

/-- The wire in `buildGateTrees c stage hst` assigned to a pending consumer occurrence `occ`. -/
private def occAssignedWire {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ)
    (hst : stage ≤ c.size) (occ : ConsumerOcc c) (h : occPending c stage occ) :
    Wire n (buildGateTrees c stage hst).g :=
  (buildGateTrees c stage hst).bank (consumerWire c occ) h.1 (consumerSlot c occ)

private theorem fin_cast_wire_val {n g : ℕ} {f : Wire n g → ℕ} {w₁ w₂ : Wire n g}
    (h : w₁ = w₂) (x : Fin (f w₁)) : (h ▸ x : Fin (f w₂)).val = x.val := by
  subst h; rfl

private theorem bank_zero_input {n o : ℕ} (c : Circuit Boolean.signature n o) (w : Wire n c.size)
    (h1 : match w with | .input _ => True | .gate m => m.val < 0)
    (s : Fin (circuitWireFanOut c w)) (i : Fin n) (hw : w = .input i) :
    (buildInputTrees c n le_rfl).2.2 i i.isLt (hw ▸ s) =
      (buildGateTrees c 0 (Nat.zero_le c.size)).bank w h1 s := by
  subst hw; rfl

private theorem occAssignedWire_stage_zero_input {n o : ℕ} (c : Circuit Boolean.signature n o)
    (occ : ConsumerOcc c) (hpend : occPending c 0 occ) (i : Fin n)
    (hw : consumerWire c occ = .input i) :
    (buildInputTrees c n le_rfl).2.2 i i.isLt (hw ▸ consumerSlot c occ) =
      occAssignedWire c 0 (Nat.zero_le c.size) occ hpend :=
  bank_zero_input c (consumerWire c occ) hpend.1 (consumerSlot c occ) i hw

private def gateStepLine {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ)
    (hst : stage + 1 ≤ c.size) :
    Line Boolean.signature n (buildGateTrees c stage (Nat.le_of_succ_le hst)).g :=
  let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
  let k₀ : Fin c.size := ⟨stage, hst⟩
  let origLine := c.program.lines k₀
  ⟨origLine.op, fun j ↦
    prev.bank (origLine.wires j)
      (by
        have hlt := program_lines_wires_lt c.program k₀ j
        cases hw : origLine.wires j with
        | input _ => trivial
        | gate m => rw [hw] at hlt; exact hlt)
      (consumerSlot c (.inl ⟨k₀, j⟩))⟩

private def gateStepCopyTree {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ)
    (hst : stage + 1 ≤ c.size) :
    CopyTreeResult n ((buildGateTrees c stage (Nat.le_of_succ_le hst)).g + 1)
      (circuitWireFanOut c (.gate ⟨stage, hst⟩)) :=
  let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
  appendCopyTree (circuitWireFanOut c (.gate ⟨stage, hst⟩))
    (prev.prog.gate (gateStepLine c stage hst)) (.gate (Fin.last prev.g))

private theorem bank_succ_new {n o : ℕ} (c : Circuit Boolean.signature n o)
    (stage : ℕ) (hst : stage + 1 ≤ c.size) (w : Wire n c.size)
    (h1 : match w with | .input _ => True | .gate m => m.val < stage + 1)
    (s : Fin (circuitWireFanOut c w)) (hw : w = .gate ⟨stage, hst⟩) :
    (gateStepCopyTree c stage hst).copies (hw ▸ s) =
      (buildGateTrees c (stage + 1) hst).bank w h1 s := by
  subst hw
  dsimp only [gateStepCopyTree, gateStepLine, buildGateTrees]
  simp

private theorem occAssignedWire_stage_succ_new {n o : ℕ} (c : Circuit Boolean.signature n o)
    (stage : ℕ) (hst : stage + 1 ≤ c.size) (occ : ConsumerOcc c)
    (hpend : occPending c (stage + 1) occ)
    (hw : consumerWire c occ = .gate ⟨stage, hst⟩) :
    (gateStepCopyTree c stage hst).copies (hw ▸ consumerSlot c occ) =
      occAssignedWire c (stage + 1) hst occ hpend :=
  bank_succ_new c stage hst (consumerWire c occ) hpend.1 (consumerSlot c occ) hw

private theorem bank_step_old {n o : ℕ} (c : Circuit Boolean.signature n o) (stage : ℕ)
    (hst : stage + 1 ≤ c.size) (w : Wire n c.size) :
    ∀ (h1) (h0) (s : Fin (circuitWireFanOut c w)),
      (buildGateTrees c (stage + 1) hst).bank w h1 s =
        (((buildGateTrees c stage (Nat.le_of_succ_le hst)).bank w h0 s).castSucc).castAdd
          (gateStepCopyTree c stage hst).extra := by
  cases w with
  | input _ => intro _ _ _; rfl
  | gate m =>
    intro h1 h0 s
    dsimp only [buildGateTrees, gateStepCopyTree, gateStepLine]
    simp [h0]

private theorem occAssignedWire_step_old {n o : ℕ} (c : Circuit Boolean.signature n o)
    (stage : ℕ) (hst : stage + 1 ≤ c.size) (occ : ConsumerOcc c)
    (hpend : occPending c (stage + 1) occ)
    (hne : consumerWire c occ ≠ .gate ⟨stage, hst⟩) :
    ∃ h0 : occPending c stage occ,
      occAssignedWire c (stage + 1) hst occ hpend =
        ((occAssignedWire c stage (Nat.le_of_succ_le hst) occ h0).castSucc).castAdd
          (gateStepCopyTree c stage hst).extra := by
  have h1 : match consumerWire c occ with | .input _ => True | .gate m => m.val < stage := by
    have := hpend.1
    cases hw : consumerWire c occ with
    | input _ => trivial
    | gate m =>
      rw [hw] at this
      have hmk : m ≠ ⟨stage, hst⟩ := fun h ↦ hne (hw.trans (congrArg Wire.gate h))
      have : m.val ≠ stage := fun h ↦ hmk (Fin.ext h)
      omega
  have h0 : occPending c stage occ :=
    ⟨h1, match occ, hpend.2 with | .inl ⟨_, _⟩, h => Nat.le_of_succ_le h | .inr _, _ => trivial⟩
  exact ⟨h0, bank_step_old c stage hst (consumerWire c occ) hpend.1 h0.1 (consumerSlot c occ)⟩

/-- **Fan-out-2 guarantee**: every wire in `toFanOutTwo c` has total fan-out at most `2`. -/
theorem hasMaxFanOut_toFanOutTwo {n o : ℕ} (c : Circuit Boolean.signature n o) :
    HasMaxFanOut (toFanOutTwo c) 2 := by
  classical
  have hinp_inv : ∀ (m : ℕ) (hm : m ≤ n),
      (∀ x : Wire n (buildInputTrees c m hm).1,
        programWireFanOut (buildInputTrees c m hm).2.1 x +
          (∑ i : Fin n, if hi : i.val < m then
            (Finset.univ.filter fun slot ↦ (buildInputTrees c m hm).2.2 i hi slot = x).card
          else 0) ≤ 2) ∧
      (∀ i : Fin n, m ≤ i.val →
        programWireFanOut (buildInputTrees c m hm).2.1 (.input i) = 0 ∧
        (∑ j : Fin n, if hj : j.val < m then
          (Finset.univ.filter fun slot ↦
            (buildInputTrees c m hm).2.2 j hj slot = .input i).card
        else 0) = 0) := by
    intro m; induction m with
    | zero =>
      intro hm
      refine ⟨fun x ↦ ?_, fun i _ ↦ ?_⟩
      · have h0 : ∀ i : Fin n, ¬ (i.val < 0) := fun _ ↦ Nat.not_lt_zero _
        simp only [h0, ↓reduceDIte, sum_const_zero, add_zero]
        cases x with
        | input _ => simp [buildInputTrees]
        | gate k => exact Fin.elim0 k
      · simp [buildInputTrees]
    | succ m ih =>
      intro hm
      obtain ⟨hprev_bound, hprev_zero⟩ := ih (Nat.le_of_succ_le hm)
      let prev := buildInputTrees c m (Nat.le_of_succ_le hm)
      let i₀ : Fin n := ⟨m, hm⟩
      let res := appendCopyTree (circuitWireFanOut c (.input i₀)) prev.2.1 (.input i₀)
      obtain ⟨h_old, h_new⟩ := appendCopyTree_usage prev.2.1 (.input i₀)
        (circuitWireFanOut c (.input i₀))
      have hres_eq :
          appendCopyTree (circuitWireFanOut c (.input i₀)) prev.2.1 (.input i₀) = res := rfl
      rw [hres_eq] at h_old h_new
      have hsum_split : ∀ (x : Wire n (prev.1 + res.extra)),
          (∑ i : Fin n, if hi : i.val < m + 1 then
            (Finset.univ.filter fun slot ↦
              (buildInputTrees c (m + 1) hm).2.2 i hi slot = x).card else 0) =
          (∑ i : Fin n, if hi : i.val < m then
            (Finset.univ.filter fun slot ↦
              (prev.2.2 i hi slot).castAdd res.extra = x).card else 0) +
          (Finset.univ.filter fun slot ↦ res.copies slot = x).card := by
        intro x
        have hstep : ∀ i : Fin n,
            (if hi : i.val < m + 1 then
              (Finset.univ.filter fun slot ↦
                (buildInputTrees c (m + 1) hm).2.2 i hi slot = x).card else 0) =
            (if hi : i.val < m then
              (Finset.univ.filter fun slot ↦
                (prev.2.2 i hi slot).castAdd res.extra = x).card else 0) +
            (if i = i₀ then
              (Finset.univ.filter fun slot ↦ res.copies slot = x).card else 0) := by
          intro i
          by_cases hlt : i.val < m
          · have hlt1 : i.val < m + 1 := Nat.lt_succ_of_lt hlt
            have hne : i ≠ i₀ := fun h ↦ by simp [i₀, h] at hlt
            simp only [hlt, hlt1, hne, ↓reduceDIte, ↓reduceIte, add_zero, buildInputTrees]
            rfl
          · by_cases heq : i = i₀
            · subst heq
              have hlt1 : i₀.val < m + 1 := Nat.lt_succ_self m
              simp only [hlt, hlt1, ↓reduceDIte, ↓reduceIte, zero_add, buildInputTrees]
              rfl
            · have hnot1 : ¬ (i.val < m + 1) := by
                intro h1; exact heq (Fin.ext (by dsimp [i₀]; omega))
              simp only [hlt, hnot1, heq, ↓reduceDIte, ↓reduceIte, add_zero]
        simp_rw [hstep]
        rw [sum_add_distrib, Finset.sum_ite_eq' univ i₀]
        simp
      have hcast_sum : ∀ u : Wire n prev.1,
          (∑ i : Fin n, if hi : i.val < m then
            (Finset.univ.filter fun slot ↦
              (prev.2.2 i hi slot).castAdd res.extra = u.castAdd res.extra).card else 0) =
          (∑ i : Fin n, if hi : i.val < m then
            (Finset.univ.filter fun slot ↦ prev.2.2 i hi slot = u).card else 0) := by
        intro u; refine sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · congr 1; ext slot; simp [wire_castAdd_injective.eq_iff]
        · rfl
      have hnew_sum : ∀ k : Fin res.extra,
          (∑ i : Fin n, if hi : i.val < m then
            (Finset.univ.filter fun slot ↦
              (prev.2.2 i hi slot).castAdd res.extra =
                .gate (Fin.natAdd prev.1 k)).card else 0) = 0 := by
        intro k; refine sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro slot _ h
          cases hp : prev.2.2 i hi slot with
          | input _ => simp [hp] at h
          | gate a =>
            simp only [hp, Wire.castAdd_gate, Wire.gate.injEq] at h
            have hval := congrArg Fin.val h; simp at hval; omega
        · rfl
      have hstep_main : (∀ x : Wire n (prev.1 + res.extra),
          programWireFanOut res.prog x +
            (∑ i : Fin n, if hi : i.val < m + 1 then
              (Finset.univ.filter fun slot ↦
                (buildInputTrees c (m + 1) hm).2.2 i hi slot = x).card else 0) ≤ 2) ∧
          (∀ i : Fin n, m + 1 ≤ i.val →
            programWireFanOut res.prog (.input i) = 0 ∧
            (∑ j : Fin n, if hj : j.val < m + 1 then
              (Finset.univ.filter fun slot ↦
                (buildInputTrees c (m + 1) hm).2.2 j hj slot = .input i).card else 0) = 0) := by
        refine ⟨fun x ↦ ?_, fun i hi ↦ ?_⟩
        · rw [hsum_split x]
          cases x with
          | input j =>
            have hcs :
                (∑ i : Fin n, if hi : i.val < m then
                  (Finset.univ.filter fun slot ↦
                    (prev.2.2 i hi slot).castAdd res.extra = .input j).card else 0) =
                (∑ i : Fin n, if hi : i.val < m then
                  (Finset.univ.filter fun slot ↦ prev.2.2 i hi slot = .input j).card else 0) := by
              refine sum_congr rfl fun i _ ↦ ?_
              split_ifs with hi
              · congr 1; ext slot
                simp only [mem_filter, mem_univ, true_and, ← Wire.castAdd_input res.extra j,
                  wire_castAdd_injective.eq_iff]
              · rfl
            have h1 := h_old (.input j)
            have h2 := hprev_bound (.input j)
            change programWireFanOut prev.2.1 (.input j) +
              (∑ i : Fin n, if hi : i.val < m then
                (Finset.univ.filter fun slot ↦ prev.2.2 i hi slot = .input j).card else 0) ≤ 2
              at h2
            simp only [copyTreeUsage_eq, Wire.castAdd_input] at h1
            have hgoal : programWireFanOut res.prog (.input j) +
                ((∑ i : Fin n, if hi : i.val < m then
                  (Finset.univ.filter fun slot ↦ prev.2.2 i hi slot = .input j).card else 0) +
                  (Finset.univ.filter fun slot ↦ res.copies slot = .input j).card) ≤ 2 := by
              by_cases hj : j = i₀
              · subst hj
                obtain ⟨hz1, hz2⟩ := hprev_zero i₀ le_rfl
                change programWireFanOut prev.2.1 (.input i₀) = 0 at hz1
                change (∑ i : Fin n, if hi : i.val < m then
                  (Finset.univ.filter fun slot ↦ prev.2.2 i hi slot = .input i₀).card else 0) = 0
                  at hz2
                rw [hz1] at h1
                rw [hz2]
                simp only [↓reduceIte, zero_add] at h1
                have : min (circuitWireFanOut c (.input i₀)) 2 ≤ 2 := Nat.min_le_right _ _
                omega
              · have hne : (Wire.input j : Wire n prev.1) ≠ .input i₀ :=
                  fun h ↦ hj (Wire.input.inj h)
                simp only [hne, ↓reduceIte, add_zero] at h1
                omega
            convert hgoal using 3
          | gate k =>
            have hk_lt : k.val < prev.1 + res.extra := k.isLt
            by_cases hk : k.val < prev.1
            · let k' : Fin prev.1 := ⟨k.val, hk⟩
              have hx : (Wire.gate k : Wire n (prev.1 + res.extra)) =
                  (Wire.gate k').castAdd res.extra := by
                rw [Wire.castAdd_gate]; congr 1
              rw [hx, hcast_sum]
              have h1 := h_old (.gate k')
              have h2 := hprev_bound (.gate k')
              change programWireFanOut prev.2.1 (.gate k') +
                (∑ i : Fin n, if hi : i.val < m then
                  (Finset.univ.filter fun slot ↦ prev.2.2 i hi slot = .gate k').card else 0) ≤ 2
                at h2
              simp only [copyTreeUsage_eq,
                show (Wire.gate k' : Wire n prev.1) ≠ .input i₀ by simp,
                ↓reduceIte, add_zero] at h1
              omega
            · let k' : Fin res.extra := ⟨k.val - prev.1, by omega⟩
              have hx : (Wire.gate k : Wire n (prev.1 + res.extra)) =
                  .gate (Fin.natAdd prev.1 k') := by
                congr 1; ext; simp [k']; omega
              rw [hx, hnew_sum, zero_add]
              exact h_new k'
        · have hne : (Wire.input i : Wire n prev.1) ≠ .input i₀ := by
            intro h; have := Wire.input.inj h; simp [i₀, Fin.ext_iff] at this; omega
          have h1 := h_old (.input i)
          obtain ⟨hz1, hz2⟩ := hprev_zero i (by omega)
          simp only [copyTreeUsage_eq, hne, ↓reduceIte, add_zero, Wire.castAdd_input] at h1
          rw [hz1] at h1
          have hzero_res : programWireFanOut res.prog (.input i) = 0 ∧
              (Finset.univ.filter fun slot ↦ res.copies slot = .input i).card = 0 := by
            omega
          refine ⟨hzero_res.1, ?_⟩
          have hterm1 : (∑ i₁ : Fin n, if hi₁ : i₁.val < m then
              (Finset.univ.filter fun slot ↦
                (prev.2.2 i₁ hi₁ slot).castAdd res.extra = .input i).card else 0) = 0 := by
            calc (∑ i₁ : Fin n, if hi₁ : i₁.val < m then
                  (Finset.univ.filter fun slot ↦
                    (prev.2.2 i₁ hi₁ slot).castAdd res.extra = .input i).card else 0)
                = ∑ j : Fin n, if hj : j.val < m then
                    (Finset.univ.filter fun slot ↦
                      (buildInputTrees c m (Nat.le_of_succ_le hm)).2.2 j hj slot =
                        .input i).card else 0 := by
                  refine sum_congr rfl fun i₁ _ ↦ ?_
                  split_ifs with hi₁
                  · congr 1; ext slot
                    simp only [mem_filter, mem_univ, true_and, ← Wire.castAdd_input res.extra i,
                      wire_castAdd_injective.eq_iff]
                    rfl
                  · rfl
              _ = 0 := hz2
          have hs := hsum_split (.input i)
          rw [hterm1, hzero_res.2, add_zero] at hs
          convert hs
          exact Iff.rfl
      dsimp only [buildInputTrees, prev, res, i₀] at hstep_main ⊢
      refine ⟨fun x ↦ ?_, fun i hi ↦ ⟨(hstep_main.2 i hi).1, ?_⟩⟩
      · convert hstep_main.1 x using 2
        refine sum_congr rfl fun i₁ _ ↦ ?_
        split_ifs with hi₁ <;> rfl
      · convert (hstep_main.2 i hi).2 using 1
  have hgate_inv : ∀ (stage : ℕ) (hst : stage ≤ c.size)
      (x : Wire n (buildGateTrees c stage hst).g),
      programWireFanOut (buildGateTrees c stage hst).prog x +
        (Finset.univ.filter fun occ : ConsumerOcc c ↦
          ∃ h : occPending c stage occ, occAssignedWire c stage hst occ h = x).card ≤ 2 := by
    intro stage; induction stage with
    | zero =>
      intro _ x
      have hcard_le :
          (Finset.univ.filter fun occ : ConsumerOcc c ↦
            ∃ h : occPending c 0 occ,
              occAssignedWire c 0 (Nat.zero_le c.size) occ h = x).card ≤
          (∑ i : Fin n,
            (Finset.univ.filter fun slot ↦
              (buildInputTrees c n le_rfl).2.2 i i.isLt slot = x).card) := by
        let S := Finset.univ.filter fun occ : ConsumerOcc c ↦
          ∃ h : occPending c 0 occ, occAssignedWire c 0 (Nat.zero_le c.size) occ h = x
        have hpart : S.card =
            ∑ i : Fin n, (S.filter fun occ ↦ consumerWire c occ = .input i).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext occ
            simp only [mem_biUnion, mem_univ, true_and, mem_filter, S]
            constructor
            · rintro ⟨h, hx⟩
              cases hw : consumerWire c occ with
              | input i => exact ⟨i, ⟨h, hx⟩, rfl⟩
              | gate k =>
                have := h.1; rw [hw] at this; exact absurd this (Nat.not_lt_zero _)
            · rintro ⟨_, h, _⟩; exact h
          · intro i _ j _ hij
            exact Finset.disjoint_left.mpr fun occ h1 h2 ↦
              hij (Wire.input.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
        rw [hpart]
        refine sum_le_sum fun i _ ↦ ?_
        by_cases hzero : circuitWireFanOut c (.input i) = 0
        · have hS0 : S.filter (fun occ ↦ consumerWire c occ = .input i) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro occ hocc
            have hw : consumerWire c occ = .input i := (mem_filter.mp hocc).2
            have hlt : 0 < circuitWireFanOut c (consumerWire c occ) :=
              Nat.zero_lt_of_lt (consumerSlot c occ).isLt
            rw [hw, hzero] at hlt; omega
          simp [hS0]
        · refine Finset.card_le_card_of_injOn
            (fun occ ↦ if hw : consumerWire c occ = .input i then hw ▸ consumerSlot c occ
              else ⟨0, Nat.pos_of_ne_zero hzero⟩) ?_ ?_
          · intro occ hocc
            have hw : consumerWire c occ = .input i := (mem_filter.mp hocc).2
            obtain ⟨hpend, hx⟩ := (mem_filter.mp (mem_filter.mp hocc).1).2
            simp only [hw, ↓reduceDIte, mem_coe, mem_filter, mem_univ, true_and]
            rw [occAssignedWire_stage_zero_input c occ hpend i hw, hx]
          · intro occ₁ h1 occ₂ h2 heq
            have hw1 : consumerWire c occ₁ = .input i := (mem_filter.mp h1).2
            have hw2 : consumerWire c occ₂ = .input i := (mem_filter.mp h2).2
            simp only [hw1, hw2, ↓reduceDIte] at heq
            have hval : (consumerSlot c occ₁).val = (consumerSlot c occ₂).val := by
              have h1' := fin_cast_wire_val hw1 (consumerSlot c occ₁)
              have h2' := fin_cast_wire_val hw2 (consumerSlot c occ₂)
              rw [← h1', ← h2', congrArg Fin.val heq]
            exact consumerSlot_injective c (hw1.trans hw2.symm) hval
      have h0 := (hinp_inv n le_rfl).1 x
      have h0 := (hinp_inv n le_rfl).1 x
      have h0' : programWireFanOut (buildInputTrees c n le_rfl).2.1 x +
          (∑ i : Fin n,
            (Finset.univ.filter fun slot ↦
              (buildInputTrees c n le_rfl).2.2 i i.isLt slot = x).card) ≤ 2 := by
        refine le_trans (Nat.add_le_add_left ?_ _) h0
        refine sum_le_sum fun i _ ↦ ?_
        simp only [i.isLt, ↓reduceDIte]
        exact le_of_eq (by congr 1; ext slot; simp)
      change programWireFanOut (buildInputTrees c n le_rfl).2.1 x + _ ≤ 2
      exact (Nat.add_le_add_left hcard_le _).trans h0'
    | succ stage ih =>
      intro hst
      let prev := buildGateTrees c stage (Nat.le_of_succ_le hst)
      let k₀ : Fin c.size := ⟨stage, hst⟩
      let origLine := c.program.lines k₀
      let newLine := gateStepLine c stage hst
      let p1 := prev.prog.gate newLine
      let newGateWire : Wire n (prev.g + 1) := .gate (Fin.last prev.g)
      let res := gateStepCopyTree c stage hst
      suffices hmain : ∀ x : Wire n (prev.g + 1 + res.extra),
          programWireFanOut res.prog x +
            (Finset.univ.filter fun occ : ConsumerOcc c ↦
              ∃ h : occPending c (stage + 1) occ,
                occAssignedWire c (stage + 1) hst occ h = x).card ≤ 2 by
        dsimp only [buildGateTrees, prev, res, p1, newLine, newGateWire, origLine, k₀,
          gateStepCopyTree, gateStepLine] at hmain ⊢
        intro x
        convert hmain x using 2
        congr 1; apply Finset.filter_congr_decidable
      intro x
      obtain ⟨h_old, h_new⟩ := appendCopyTree_usage p1 newGateWire
        (circuitWireFanOut c (.gate k₀))
      have hres_eq : appendCopyTree (circuitWireFanOut c (.gate k₀)) p1 newGateWire = res := rfl
      rw [hres_eq] at h_old h_new
      let S_next := Finset.univ.filter fun occ : ConsumerOcc c ↦
        ∃ h : occPending c (stage + 1) occ, occAssignedWire c (stage + 1) hst occ h = x
      let S_old := S_next.filter fun occ ↦ consumerWire c occ ≠ .gate k₀
      let S_new := S_next.filter fun occ ↦ consumerWire c occ = .gate k₀
      have hS_split : S_next.card = S_old.card + S_new.card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext occ; simp only [S_old, S_new, mem_union, mem_filter]
          by_cases h : consumerWire c occ = .gate k₀ <;> simp [h]
        · rw [Finset.disjoint_left]; intro occ h1 h2
          exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hS_new_le : S_new.card ≤
          (Finset.univ.filter fun slot : Fin (circuitWireFanOut c (.gate k₀)) ↦
            res.copies slot = x).card := by
        by_cases hzero : circuitWireFanOut c (.gate k₀) = 0
        · have hS0 : S_new = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro occ hocc
            have hw : consumerWire c occ = .gate k₀ := (mem_filter.mp hocc).2
            have hlt : 0 < circuitWireFanOut c (consumerWire c occ) :=
              Nat.zero_lt_of_lt (consumerSlot c occ).isLt
            rw [hw, hzero] at hlt; omega
          simp [hS0]
        · refine Finset.card_le_card_of_injOn
            (fun occ ↦ if hw : consumerWire c occ = .gate k₀ then hw ▸ consumerSlot c occ
              else ⟨0, Nat.pos_of_ne_zero hzero⟩) ?_ ?_
          · intro occ hocc
            have hw : consumerWire c occ = .gate k₀ := (mem_filter.mp hocc).2
            obtain ⟨hpend, hx⟩ := (mem_filter.mp (mem_filter.mp hocc).1).2
            simp only [hw, ↓reduceDIte, mem_coe, mem_filter, mem_univ, true_and]
            rw [occAssignedWire_stage_succ_new c stage hst occ hpend hw, hx]
          · intro occ₁ h1 occ₂ h2 heq
            have hw1 : consumerWire c occ₁ = .gate k₀ := (mem_filter.mp h1).2
            have hw2 : consumerWire c occ₂ = .gate k₀ := (mem_filter.mp h2).2
            simp only [hw1, hw2, ↓reduceDIte] at heq
            have hval : (consumerSlot c occ₁).val = (consumerSlot c occ₂).val := by
              have h1' := fin_cast_wire_val hw1 (consumerSlot c occ₁)
              have h2' := fin_cast_wire_val hw2 (consumerSlot c occ₂)
              rw [← h1', ← h2', congrArg Fin.val heq]
            exact consumerSlot_injective c (hw1.trans hw2.symm) hval
      have hp1_inv : ∀ u : Wire n (prev.g + 1),
          programWireFanOut p1 u +
            (Finset.univ.filter fun occ : ConsumerOcc c ↦
              consumerWire c occ ≠ .gate k₀ ∧
              ∃ h : occPending c (stage + 1) occ,
                occAssignedWire c (stage + 1) hst occ h = u.castAdd res.extra).card ≤ 2 := by
        intro u
        cases u using Wire.lastCases with
        | last =>
          have h0 : programWireFanOut p1 (.gate (Fin.last prev.g)) = 0 :=
            programWireFanOut_gate_last prev.prog newLine
          have hc0 : (Finset.univ.filter fun occ : ConsumerOcc c ↦
              consumerWire c occ ≠ .gate k₀ ∧
              ∃ h : occPending c (stage + 1) occ,
                occAssignedWire c (stage + 1) hst occ h =
                  (Wire.gate (Fin.last prev.g)).castAdd res.extra).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            rintro occ _ ⟨hne, hpend, hx⟩
            obtain ⟨h0_p, heq⟩ := occAssignedWire_step_old c stage hst occ hpend hne
            rw [heq] at hx
            have hbad := wire_castAdd_injective hx
            cases hbad_w : occAssignedWire c stage (Nat.le_of_succ_le hst) occ h0_p with
            | input _ => simp [hbad_w, Wire.castSucc] at hbad
            | gate g =>
              simp only [hbad_w, Wire.castSucc_gate, Wire.gate.injEq] at hbad
              exact Fin.castSucc_ne_last g hbad
          rw [h0, hc0]; omega
        | castSucc u₀ =>
          rw [programWireFanOut_gate_castSucc]
          have hih := ih (Nat.le_of_succ_le hst) u₀
          let S_prev := Finset.univ.filter fun occ : ConsumerOcc c ↦
            ∃ h : occPending c stage occ,
              occAssignedWire c stage (Nat.le_of_succ_le hst) occ h = u₀
          let A := Finset.univ.filter fun occ : ConsumerOcc c ↦
            ∃ j : Fin (Boolean.signature.Arity origLine.op),
              occ = .inl ⟨k₀, j⟩ ∧ newLine.wires j = u₀
          let B := Finset.univ.filter fun occ : ConsumerOcc c ↦
            consumerWire c occ ≠ .gate k₀ ∧
            ∃ h : occPending c (stage + 1) occ,
              occAssignedWire c (stage + 1) hst occ h = (u₀.castSucc).castAdd res.extra
          have hA_card : lineWireCount newLine u₀ = A.card := by
            rw [lineWireCount_eq_card]
            refine Finset.card_bij (fun j _ ↦ Sum.inl ⟨k₀, j⟩) ?_ ?_ ?_
            · intro j hj; exact mem_filter.mpr ⟨mem_univ _, ⟨j, rfl, (mem_filter.mp hj).2⟩⟩
            · intro j₁ _ j₂ _ h
              have := Sigma.mk.inj_iff.mp (Sum.inl.inj h)
              exact eq_of_heq this.2
            · intro occ hocc
              obtain ⟨j, rfl, hj⟩ := (mem_filter.mp hocc).2
              exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, rfl⟩
          have hAB_disj : Disjoint A B := by
            rw [Finset.disjoint_left]
            rintro occ hA hB
            obtain ⟨j, rfl, _⟩ := (mem_filter.mp hA).2
            obtain ⟨_, hpend, _⟩ := (mem_filter.mp hB).2
            have := hpend.2; simp [k₀] at this
          have hAB_sub : A ∪ B ⊆ S_prev := by
            intro occ hocc
            rcases mem_union.mp hocc with hA | hB
            · obtain ⟨j, rfl, hj⟩ := (mem_filter.mp hA).2
              refine mem_filter.mpr ⟨mem_univ _, ⟨⟨?_, by simp [k₀]⟩, hj⟩⟩
              dsimp only [consumerWire]
              have hlt := program_lines_wires_lt c.program k₀ j
              cases hw : origLine.wires j with
              | input _ => trivial
              | gate m => rw [hw] at hlt; exact hlt
            · obtain ⟨hne, hpend, hx⟩ := (mem_filter.mp hB).2
              obtain ⟨h0, heq⟩ := occAssignedWire_step_old c stage hst occ hpend hne
              rw [heq] at hx
              exact mem_filter.mpr ⟨mem_univ _,
                ⟨h0, wire_castSucc_injective (wire_castAdd_injective hx)⟩⟩
          have hcard_le : A.card + B.card ≤ S_prev.card := by
            rw [← card_union_of_disjoint hAB_disj]; exact card_le_card hAB_sub
          change programWireFanOut prev.prog u₀ + S_prev.card ≤ 2 at hih
          change programWireFanOut prev.prog u₀ + lineWireCount newLine u₀ + B.card ≤ 2
          rw [hA_card]; omega
      rw [hS_split]
      cases x with
      | input j =>
        have h1 := h_old (.input j)
        have h2 := hp1_inv (.input j)
        have hne : (Wire.input j : Wire n (prev.g + 1)) ≠ newGateWire := by simp [newGateWire]
        simp only [copyTreeUsage_eq, hne, ↓reduceIte, add_zero, Wire.castAdd_input] at h1
        have h2' : programWireFanOut p1 (.input j) + S_old.card ≤ 2 := by
          refine le_trans (Nat.add_le_add_left (Finset.card_le_card fun occ hocc ↦ ?_) _) h2
          simp only [S_old, S_next, mem_filter, mem_univ, true_and] at hocc
          exact mem_filter.mpr ⟨mem_univ _, hocc.2,
            by simpa only [Wire.castAdd_input] using hocc.1⟩
        omega
      | gate k =>
        have hk_lt : k.val < prev.g + 1 + res.extra := k.isLt
        by_cases hk : k.val < prev.g + 1
        · let k' : Fin (prev.g + 1) := ⟨k.val, hk⟩
          have hx : (Wire.gate k : Wire n (prev.g + 1 + res.extra)) =
              (Wire.gate k').castAdd res.extra := by
            rw [Wire.castAdd_gate]; congr 1
          rw [hx] at hS_new_le ⊢
          have h1 := h_old (.gate k')
          have h2 := hp1_inv (.gate k')
          have hOld_eq : S_old.card = (Finset.univ.filter fun occ : ConsumerOcc c ↦
              consumerWire c occ ≠ .gate k₀ ∧ ∃ h : occPending c (stage + 1) occ,
                occAssignedWire c (stage + 1) hst occ h =
                  (Wire.gate k').castAdd res.extra).card := by
            congr 1; ext occ
            simp only [S_old, S_next, mem_filter, mem_univ, true_and, and_comm, hx]
          rw [hOld_eq]
          by_cases hng : (Wire.gate k' : Wire n (prev.g + 1)) = newGateWire
          · rw [hng] at h1 h2 hS_new_le
            have h0 : programWireFanOut p1 newGateWire = 0 :=
              programWireFanOut_gate_last prev.prog newLine
            simp only [copyTreeUsage_eq, ↓reduceIte, h0, zero_add] at h1
            have hmin : min (circuitWireFanOut c (.gate k₀)) 2 ≤ 2 := Nat.min_le_right _ _
            have hS_old_0 : (Finset.univ.filter fun occ : ConsumerOcc c ↦
                consumerWire c occ ≠ .gate k₀ ∧ ∃ h : occPending c (stage + 1) occ,
                  occAssignedWire c (stage + 1) hst occ h =
                    newGateWire.castAdd res.extra).card = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              rintro occ _ ⟨hne, hpend, hxw⟩
              obtain ⟨h0_p, heq⟩ := occAssignedWire_step_old c stage hst occ hpend hne
              rw [heq] at hxw
              have hbad := wire_castAdd_injective hxw
              cases hbad_w : occAssignedWire c stage (Nat.le_of_succ_le hst) occ h0_p with
              | input _ => simp [hbad_w, newGateWire, Wire.castSucc] at hbad
              | gate g =>
                simp only [hbad_w, newGateWire, Wire.castSucc_gate, Wire.gate.injEq] at hbad
                exact Fin.castSucc_ne_last g hbad
            rw [hng, hS_old_0]; omega
          · simp only [copyTreeUsage_eq, hng, ↓reduceIte, add_zero] at h1; omega
        · let k' : Fin res.extra := ⟨k.val - (prev.g + 1), by omega⟩
          have hx : (Wire.gate k : Wire n (prev.g + 1 + res.extra)) =
              .gate (Fin.natAdd (prev.g + 1) k') := by
            congr 1; ext; simp [k']; omega
          rw [hx] at hS_new_le ⊢
          have h1 := h_new k'
          have hS_old_0 : S_old.card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            rintro occ hocc hne
            simp only [S_next, mem_filter, mem_univ, true_and] at hocc
            obtain ⟨hpend, hxw⟩ := hocc
            obtain ⟨h0_p, heq⟩ := occAssignedWire_step_old c stage hst occ hpend hne
            rw [heq, hx] at hxw
            cases hbad_w : occAssignedWire c stage (Nat.le_of_succ_le hst) occ h0_p with
            | input _ => simp [hbad_w] at hxw
            | gate a =>
              simp only [hbad_w, Wire.castSucc_gate, Wire.castAdd_gate] at hxw
              have hval := congrArg Fin.val (Wire.gate.inj hxw)
              have ha_lt : a.val < prev.g := a.isLt
              simp at hval; omega
          rw [hS_old_0, zero_add]
          rw [copyTreeUsage_eq] at h1; omega
  rw [hasMaxFanOut_iff]
  intro x
  have hfinal := hgate_inv c.size le_rfl x
  have hout_eq :
      (Finset.univ.filter fun j : Fin o ↦ (toFanOutTwo c).outputs j = x).card ≤
      (Finset.univ.filter fun occ : ConsumerOcc c ↦
        ∃ h : occPending c c.size occ, occAssignedWire c c.size le_rfl occ h = x).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ Sum.inr j) ?_ ?_
    · intro j hj
      have hmem := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _, ⟨⟨?_, trivial⟩, hmem⟩⟩
      cases hco : c.outputs j <;> simp [consumerWire, hco]
    · intro _ _ _ _ h; exact Sum.inr.inj h
  rw [circuitWireFanOut_eq]
  exact (Nat.add_le_add_left hout_eq _).trans (by convert hfinal; rfl)

end FanOutTwo

/-! ### Non-degeneracy witness -/

/-- Nontrivial separation witness: a single input wire broadcast to 3 outputs violates fan-out 2,
while its `toFanOutTwo` transform satisfies `HasMaxFanOut · 2` and preserves evaluation. -/
example :
    let c : Circuit Boolean.signature 1 3 := Circuit.wiring Boolean.signature (fun _ ↦ 0)
    ¬ HasMaxFanOut c 2 ∧ HasMaxFanOut (toFanOutTwo c) 2 ∧
      ∀ x, (toFanOutTwo c).eval Boolean.interpretation x = c.eval Boolean.interpretation x := by
  refine ⟨?_, hasMaxFanOut_toFanOutTwo _, eval_toFanOutTwo _⟩
  intro h
  have h0 := hasMaxFanOut_iff.mp h (.input 0)
  have hcard : circuitWireFanOut (Circuit.wiring Boolean.signature (fun _ : Fin 3 ↦ (0 : Fin 1)))
      (.input 0) = 3 := by
    rw [circuitWireFanOut_eq]
    simp
  omega

end PaperLib.Circuits
