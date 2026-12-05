module

public import PaperLib.Computability.Automata.DFAIntersection.Automata

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# History Block Representation and Framing Checker Semantics

Develops the symbolic block representation `HistBlock` and proves exact acceptance
characterization for the framing/unique-head checker `dfaFmt` in Kozen's 1977 reduction:

* `PaperLib.HistBlock`: parsed configuration block and well-formedness predicates.
* `PaperLib.accepts_dfaFmt_iff`: framing and unique-head well-formedness (`dfaFmt`).

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
-/

public section

namespace PaperLib

open Turing Turing.MultiTapeTM

/-! ### Symbol-word translation and generic automaton folding helpers -/

/-- Encode a list of history symbols into `Fin (Fintype.card (HistSym k Q))`. -/
@[expose] noncomputable def encodeWord (k : ℕ) (Q : Type) [Fintype Q]
    (w : List (HistSym k Q)) : List (Fin (Fintype.card (HistSym k Q))) :=
  w.map (symEquiv k Q)

/-- Decode a word over `Fin (Fintype.card (HistSym k Q))` back to `List (HistSym k Q)`. -/
@[expose] noncomputable def decodeWord (k : ℕ) (Q : Type) [Fintype Q]
    (w : List (Fin (Fintype.card (HistSym k Q)))) : List (HistSym k Q) :=
  w.map (symEquiv k Q).symm

@[simp]
theorem decodeWord_encodeWord (k : ℕ) (Q : Type) [Fintype Q]
    (w : List (HistSym k Q)) : decodeWord k Q (encodeWord k Q w) = w := by
  simp [decodeWord, encodeWord]

@[simp]
theorem encodeWord_decodeWord (k : ℕ) (Q : Type) [Fintype Q]
    (w : List (Fin (Fintype.card (HistSym k Q)))) : encodeWord k Q (decodeWord k Q w) = w := by
  simp [decodeWord, encodeWord]

private lemma foldl_step_decodeWord {k : ℕ} {Q : Type} [Fintype Q]
    (stepSym : ℕ → HistSym k Q → ℕ) (step : ℕ → ℕ → ℕ)
    (hstep : ∀ q c (hc : c < Fintype.card (HistSym k Q)),
      step q c = stepSym q ((symEquiv k Q).symm ⟨c, hc⟩))
    (q : ℕ) (w : List (Fin (Fintype.card (HistSym k Q)))) :
    (w.map Fin.val).foldl step q = (decodeWord k Q w).foldl stepSym q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.foldl_cons, decodeWord]
    rw [hstep q a.val a.isLt]
    exact ih (stepSym q ((symEquiv k Q).symm a))

/-- Acceptance of a symbol-defined `mkSingleAcceptDFA` reduced to `foldl` on decoded history
symbols. -/
theorem accepts_mkSymDFA_of_wf {k : ℕ} {Q : Type} [Fintype Q]
    {numStates init accept : ℕ} {stepSym : ℕ → HistSym k Q → ℕ} {step : ℕ → ℕ → ℕ}
    (hwf : (mkSingleAcceptDFA numStates init accept step (Fintype.card (HistSym k Q))).WellFormed
      (Fintype.card (HistSym k Q)))
    (hstep : ∀ q c (hc : c < Fintype.card (HistSym k Q)),
      step q c = stepSym q ((symEquiv k Q).symm ⟨c, hc⟩))
    (w : List (Fin (Fintype.card (HistSym k Q)))) :
    (mkSingleAcceptDFA numStates init accept step (Fintype.card (HistSym k Q))).Accepts
        (Fintype.card (HistSym k Q)) w ↔
      (decodeWord k Q w).foldl stepSym init = accept := by
  have hpos : 0 < numStates := hwf.1
  have hinit : init < numStates := hwf.2.1
  have hacc : accept < numStates := hwf.2.2.1
  have hstep_lt : ∀ q < numStates, ∀ c < Fintype.card (HistSym k Q), step q c < numStates := by
    intro q hq c hc
    have hr := hwf.2.2.2.2 ((List.range (Fintype.card (HistSym k Q))).map fun c' => step q c')
      (by simp only [table_mkSingleAcceptDFA, List.mem_map, List.mem_range]; exact ⟨q, hq, rfl⟩)
    exact hr.2 (step q c) (by simp only [List.mem_map, List.mem_range]; exact ⟨c, hc, rfl⟩)
  rw [accepts_mkSingleAcceptDFA_iff hpos hinit hacc hstep_lt,
    foldl_step_decodeWord stepSym step hstep]

/-- Indicator of non-delimiter block body symbols. -/
@[expose] def isBodySym {k : ℕ} {Q : Type} : HistSym k Q → Bool
  | .hash | .dollar => false
  | _ => true

@[simp]
theorem isBodySym_hash {k : ℕ} {Q : Type} : isBodySym (k := k) (Q := Q) .hash = false := rfl

@[simp]
theorem isBodySym_dollar {k : ℕ} {Q : Type} : isBodySym (k := k) (Q := Q) .dollar = false := rfl

@[simp]
theorem isBodySym_hdr {k : ℕ} {Q : Type} (h : Header k Q) : isBodySym (.hdr h) = true := rfl

@[simp]
theorem isBodySym_inBit {k : ℕ} {Q : Type} (b : Bool) :
    isBodySym (k := k) (Q := Q) (.inBit b) = true := rfl

@[simp]
theorem isBodySym_workCell {k : ℕ} {Q : Type} (s : Option Bool) (hd : Bool) :
    isBodySym (k := k) (Q := Q) (.workCell s hd) = true := rfl

theorem ne_hash_of_isBodySym {k : ℕ} {Q : Type} {sym : HistSym k Q}
    (hsym : isBodySym sym = true) : sym ≠ .hash := by
  intro h; subst h; simp at hsym

theorem ne_dollar_of_isBodySym {k : ℕ} {Q : Type} {sym : HistSym k Q}
    (hsym : isBodySym sym = true) : sym ≠ .dollar := by
  intro h; subst h; simp at hsym

/-- Folding from an absorbing sink state remains at that state. -/
theorem foldl_eq_of_sink {α : Type*} (step : ℕ → α → ℕ) (q0 : ℕ)
    (h0 : ∀ a, step q0 a = q0) (xs : List α) : xs.foldl step q0 = q0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons, h0, ih]

/-- Folding over body symbols stays in a state fixed by all body symbols. -/
theorem foldl_eq_const_of_isBody {k : ℕ} {Q : Type} (step : ℕ → HistSym k Q → ℕ) (q : ℕ)
    (hq : ∀ sym, isBodySym sym = true → step q sym = q) (xs : List (HistSym k Q))
    (hxs : ∀ sym ∈ xs, isBodySym sym = true) : xs.foldl step q = q := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.foldl_cons, hq s (hxs s List.mem_cons_self)]
    exact ih fun s' hs' => hxs s' (List.mem_cons_of_mem s hs')

/-- State-tracking indexed `foldl` lemma over contiguous state slots `mkQ (a + idx) s`. -/
theorem foldl_indexed_state {α σ : Type*} (step : ℕ → α → ℕ)
    (mkQ : ℕ → σ → ℕ) (upd : ℕ → σ → α → σ) :
    ∀ (xs : List α) (a : ℕ) (s : σ) (d : α),
      (∀ idx (hi : idx < xs.length) (s' : σ),
        step (mkQ (a + idx) s') xs[idx] = mkQ (a + idx + 1) (upd (a + idx) s' xs[idx])) →
      xs.foldl step (mkQ a s) =
        mkQ (a + xs.length)
          ((List.range xs.length).foldl (fun st i => upd (a + i) st (xs.getD i d)) s) := by
  intro xs
  induction xs with
  | nil => intro a s d _; simp
  | cons x xs ih =>
    intro a s d hstep
    have h0 := hstep 0 (by simp) s
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    simp only [List.foldl_cons, h0, List.length_cons]
    have ih' := ih (a + 1) (upd a s x) d fun idx hi s' => by
      have h := hstep (idx + 1) (by simpa using Nat.succ_lt_succ hi) s'
      have hidx : a + (idx + 1) = a + 1 + idx := by omega
      simpa [hidx, Nat.add_assoc] using h
    rw [ih']
    have hlen : a + 1 + xs.length = a + (xs.length + 1) := by omega
    rw [hlen]
    congr 1
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    have hcongr : ∀ (l : List ℕ) (st : σ), (∀ i ∈ l, i < xs.length) →
        l.foldl (fun st i => upd (a + 1 + i) st (xs[i]?.getD d)) st =
        l.foldl (fun st i => upd (a + i.succ) st ((x :: xs)[i.succ]?.getD d)) st := by
      intro l st hl
      induction l generalizing st with
      | nil => rfl
      | cons i l ihl =>
        simp only [List.foldl_cons]
        have h1 : a + 1 + i = a + i.succ := by omega
        rw [h1, List.getElem?_cons_succ]
        exact ihl _ fun j hj => hl j (List.mem_cons_of_mem _ hj)
    exact hcongr (List.range xs.length) (upd a s x) fun i hi => List.mem_range.mp hi

/-- Pure counter-advancing indexed `foldl` lemma over contiguous state slots `mkQ (a + idx)`. -/
theorem foldl_indexed_const {α : Type*} (step : ℕ → α → ℕ)
    (mkQ : ℕ → ℕ) (xs : List α) (a : ℕ)
    (hstep : ∀ idx (hi : idx < xs.length), step (mkQ (a + idx)) xs[idx] = mkQ (a + idx + 1)) :
    xs.foldl step (mkQ a) = mkQ (a + xs.length) := by
  cases xs with
  | nil => simp
  | cons d rest =>
    have h := foldl_indexed_state (σ := Unit) step (fun p _ => mkQ p) (fun _ _ _ => ())
      (d :: rest) a () d fun idx hi _ => hstep idx hi
    simpa using h

/-- Uniform-stride `flatMap` indexing helper. -/
theorem getD_flatMap_uniform {γ β : Type*} (f : γ → List β) (m : ℕ)
    (hf : ∀ x, (f x).length = m) (l : List γ) (i u : ℕ) (hi : i < l.length) (hu : u < m)
    (d : β) :
    (l.flatMap f).getD (i * m + u) d = (f l[i]).getD u d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hf]; exact hu),
        List.getD_eq_getElem?_getD]
    | succ i =>
      have hge : (f a).length ≤ (i + 1) * m + u := by
        rw [hf, Nat.succ_mul]; omega
      have hsub : (i + 1) * m + u - (f a).length = i * m + u := by
        rw [hf, Nat.succ_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub,
        ← List.getD_eq_getElem?_getD]
      exact ih i (by simpa using hi)

/-- Scan a nonempty block of symbols through contiguous state slots `mkQ (a + idx)` checking
a local predicate `P`. -/
theorem foldl_scan_block_eq {α : Type*} (step : ℕ → α → ℕ)
    (h0 : ∀ a, step 0 a = 0) (mkQ : ℕ → ℕ) (okQ : ℕ)
    (P : ℕ → α → Prop) [∀ idx a, Decidable (P idx a)] :
    ∀ (a : ℕ) (xs : List α), xs ≠ [] →
      (∀ idx (hi : idx < xs.length),
        step (mkQ (a + idx)) xs[idx] =
          if P (a + idx) xs[idx] then
            (if idx + 1 = xs.length then okQ else mkQ (a + idx + 1))
          else 0) →
      xs.foldl step (mkQ a) =
        if (∀ idx (hi : idx < xs.length), P (a + idx) xs[idx]) then okQ else 0 := by
  intro a xs hne hstep
  induction xs generalizing a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hfirst := hstep 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.length_cons] at hfirst
    simp only [List.foldl_cons, hfirst]
    cases xs with
    | nil =>
      simp only [List.length_nil, Nat.zero_add, ↓reduceIte, List.foldl_nil]
      by_cases hp : P a x
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hp (by simpa using h 0 (by simp)))]
    | cons y ys =>
      have hlen_ne : ¬((0 : ℕ) + 1 = (y :: ys).length + 1) := by simp
      simp only [hlen_ne, ↓reduceIte]
      by_cases hp : P a x
      · simp only [hp, ↓reduceIte]
        have ih' := ih (a + 1) (List.cons_ne_nil y ys) fun idx hi => by
          have h := hstep (idx + 1) (by simpa using Nat.succ_lt_succ hi)
          have hidx : a + (idx + 1) = a + 1 + idx := by omega
          simpa [hidx, Nat.add_assoc] using h
        rw [ih']
        by_cases hall : ∀ idx (hi : idx < (y :: ys).length), P (a + 1 + idx) (y :: ys)[idx]
        · have hall' : ∀ idx (hi : idx < (x :: y :: ys).length),
              P (a + idx) (x :: y :: ys)[idx] := by
            intro idx hi
            cases idx with
            | zero => exact hp
            | succ idx =>
              have hidx : a + (idx + 1) = a + 1 + idx := by omega
              simpa [hidx] using hall idx (by simpa using hi)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall),
            ite_eq_left_of_eq_true _ _ (eq_true hall')]
        · have nhall' : ¬∀ idx (hi : idx < (x :: y :: ys).length),
              P (a + idx) (x :: y :: ys)[idx] := by
            intro h
            exact hall fun idx hi => by
              have h1 := h (idx + 1) (by simpa using Nat.succ_lt_succ hi)
              have hidx : a + (idx + 1) = a + 1 + idx := by omega
              simpa [hidx] using h1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hall),
            ite_eq_right_of_eq_false _ _ (eq_false nhall')]
      · simp only [hp, ↓reduceIte, foldl_eq_of_sink _ 0 h0]
        have nhall : ¬∀ idx (hi : idx < (x :: y :: ys).length),
            P (a + idx) (x :: y :: ys)[idx] := by
          intro h
          have h0' := h 0 (Nat.zero_lt_succ _)
          exact hp (by simpa using h0')
        rw [ite_eq_right_of_eq_false _ _ (eq_false nhall)]

/-! ### Parsed configuration blocks `HistBlock` -/

/-- Parsed representation of one configuration block in a history word. -/
@[ext]
structure HistBlock (k : ℕ) (Q : Type) where
  /-- Configuration header. -/
  hdr : Header k Q
  /-- Unary input-head indicator bits (length `n + 2`). -/
  inBits : List Bool
  /-- Work-tape window cells `(sym, hd)` (length `k * (2 * S + 1)`). -/
  workCells : List (Option Bool × Bool)

/-- Serialize a `HistBlock` to symbols `HistSym k Q`. -/
@[expose] def HistBlock.toList {k : ℕ} {Q : Type} (b : HistBlock k Q) : List (HistSym k Q) :=
  [.hdr b.hdr] ++ b.inBits.map .inBit ++ b.workCells.map fun c => .workCell c.1 c.2

theorem HistBlock.toList_def {k : ℕ} {Q : Type} (b : HistBlock k Q) :
    b.toList = [.hdr b.hdr] ++ b.inBits.map .inBit ++ b.workCells.map fun c => .workCell c.1 c.2 :=
  rfl

/-- Block-level well-formedness: exact section lengths and unique `true` head markers. -/
@[expose] def HistBlock.WellFormed {k : ℕ} {Q : Type} (b : HistBlock k Q) (n S : ℕ) : Prop :=
  b.inBits.length = n + 2 ∧
    b.inBits.count true = 1 ∧
    b.workCells.length = k * (2 * S + 1) ∧
    ∀ i : Fin k,
      ((List.range (2 * S + 1)).map fun u =>
        (b.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2).count true = 1

/-- Serialize a list of blocks into the delimited history word `# B_0 # ... # B_m # $`. -/
@[expose] def blocksWord {k : ℕ} {Q : Type} (blocks : List (HistBlock k Q)) :
    List (HistSym k Q) :=
  [.hash] ++ blocks.flatMap (fun b => b.toList ++ [.hash]) ++ [.dollar]

theorem blocksWord_def {k : ℕ} {Q : Type} (blocks : List (HistBlock k Q)) :
    blocksWord blocks = [.hash] ++ blocks.flatMap (fun b => b.toList ++ [.hash]) ++ [.dollar] :=
  rfl

theorem HistBlock.isBodySym_mem_toList {k : ℕ} {Q : Type} (b : HistBlock k Q)
    {sym : HistSym k Q} (hsym : sym ∈ b.toList) : isBodySym sym = true := by
  simp only [HistBlock.toList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hsym
  rcases hsym with (rfl | ⟨_, _, rfl⟩) | ⟨⟨_, _⟩, _, rfl⟩ <;> rfl

theorem HistBlock.length_toList {k : ℕ} {Q : Type} {n S : ℕ} {b : HistBlock k Q}
    (hb : b.WellFormed n S) : b.toList.length = blockLength n k S := by
  simp only [HistBlock.toList, List.length_append, List.length_cons, List.length_nil,
    List.length_map, hb.1, hb.2.2.1, blockLength_eq]

theorem HistBlock.getD_toList_inBit {k : ℕ} {Q : Type} {n S : ℕ} {b : HistBlock k Q}
    (hb : b.WellFormed n S) {j : ℕ} (hj : j < n + 2) :
    b.toList.getD (1 + j) .hash = .inBit (b.inBits.getD j false) := by
  rw [HistBlock.toList, Nat.add_comm 1 j]
  simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ]
  have hj' : j < (b.inBits.map (HistSym.inBit (k := k) (Q := Q))).length := by
    simp [hb.1, hj]
  rw [List.getElem?_append_left hj', List.getElem?_map]
  cases h : b.inBits[j]? <;> simp_all [hb.1]

theorem HistBlock.getD_toList_workCell {k : ℕ} {Q : Type} {n S : ℕ} {b : HistBlock k Q}
    (hb : b.WellFormed n S) (i : Fin k) {u : ℕ} (hu : u < 2 * S + 1) :
    let idx := i.val * (2 * S + 1) + u
    let c := b.workCells.getD idx (none, false)
    b.toList.getD ((n + 3) + idx) .hash = .workCell c.1 c.2 := by
  intro idx c
  have h1 : n + 3 + idx = (n + 2 + idx) + 1 := by omega
  rw [HistBlock.toList, h1]
  simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ]
  have hlen : (b.inBits.map (HistSym.inBit (k := k) (Q := Q))).length = n + 2 := by simp [hb.1]
  rw [List.getElem?_append_right (by omega), hlen]
  have hsub : n + 2 + idx - (n + 2) = idx := by omega
  rw [hsub, List.getElem?_map]
  have hidx : idx < k * (2 * S + 1) := by
    have : (i.val + 1) * (2 * S + 1) ≤ k * (2 * S + 1) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at this
    omega
  have hlt : idx < b.workCells.length := by rw [hb.2.2.1]; exact hidx
  rw [List.getElem?_eq_getElem hlt]
  simp [c, List.getD_eq_getElem?_getD, hlt]

theorem HistBlock.eq_of_toList_eq {k : ℕ} {Q : Type} {n S : ℕ} {b₁ b₂ : HistBlock k Q}
    (hb₁ : b₁.WellFormed n S) (hb₂ : b₂.WellFormed n S) (h : b₁.toList = b₂.toList) :
    b₁ = b₂ := by
  ext1
  · have h0 := congrArg (fun l => l.getD 0 .hash) h
    simpa [HistBlock.toList] using h0
  · refine List.ext_getElem (hb₁.1.trans hb₂.1.symm) fun j hj1 hj2 => ?_
    have hj : j < n + 2 := hb₁.1 ▸ hj1
    have hg := congrArg (fun l => l.getD (1 + j) .hash) h
    rw [HistBlock.getD_toList_inBit hb₁ hj, HistBlock.getD_toList_inBit hb₂ hj] at hg
    simp only [HistSym.inBit.injEq] at hg
    simpa [List.getD_eq_getElem?_getD, hj1, hj2] using hg
  · refine List.ext_getElem (hb₁.2.2.1.trans hb₂.2.2.1.symm) fun idx hi1 hi2 => ?_
    have hidx : idx < k * (2 * S + 1) := by rw [← hb₁.2.2.1]; exact hi1
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hidx
      · exact hk
    have hi_lt : idx / (2 * S + 1) < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hu_lt : idx % (2 * S + 1) < 2 * S + 1 := Nat.mod_lt _ (by omega)
    let i : Fin k := ⟨idx / (2 * S + 1), hi_lt⟩
    let u := idx % (2 * S + 1)
    have hdecomp : i.val * (2 * S + 1) + u = idx := by
      dsimp [i, u]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * S + 1)
    have hg := congrArg (fun l => l.getD ((n + 3) + (i.val * (2 * S + 1) + u)) .hash) h
    rw [HistBlock.getD_toList_workCell hb₁ i hu_lt,
      HistBlock.getD_toList_workCell hb₂ i hu_lt, hdecomp] at hg
    simp only [HistSym.workCell.injEq] at hg
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] at hg
    exact Prod.ext hg.1 hg.2

/-- A Boolean list contains `true` once iff `true` appears at a unique index `p`. -/
theorem count_true_eq_one_iff (l : List Bool) :
    l.count true = 1 ↔ ∃ p < l.length, ∀ j < l.length, l.getD j false = decide (j = p) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b with
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      constructor
      · rintro ⟨p, hp, h⟩
        refine ⟨p + 1, by simpa using Nat.succ_lt_succ hp, fun j hj => ?_⟩
        cases j with
        | zero => simp
        | succ j => simpa [List.getD_cons_succ] using h j (by simpa using hj)
      · rintro ⟨p, hp, h⟩
        cases p with
        | zero =>
          have h0 := h 0 (by simp)
          simp at h0
        | succ p =>
          refine ⟨p, by simpa using hp, fun j hj => ?_⟩
          simpa [List.getD_cons_succ] using h (j + 1) (by simpa using Nat.succ_lt_succ hj)
    | true =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.add_eq_right]
      constructor
      · intro hl
        refine ⟨0, by simp, fun j hj => ?_⟩
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getD_cons_succ, Nat.succ_ne_zero, decide_false]
          have hmem : true ∉ l := by rw [← List.count_pos_iff]; omega
          by_contra hne
          have hj' : j < l.length := by simpa using hj
          have hget : l.getD j false = true := by cases h : l.getD j false <;> simp_all
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hget
          exact hmem (hget ▸ List.getElem_mem hj')
      · rintro ⟨p, _, h⟩
        cases p with
        | zero =>
          rw [List.count_eq_zero]
          intro hmem
          rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hje⟩
          have h1 := h (j + 1) (by simpa using Nat.succ_lt_succ hj)
          simp only [List.getD_cons_succ, Nat.succ_ne_zero, decide_false] at h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h1
          simp_all
        | succ p =>
          have h0 := h 0 (by simp)
          simp at h0

/-- Construct the `HistBlock` encoding a configuration `cfg`. -/
@[expose] noncomputable def HistBlock.ofCfg {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) : HistBlock k Q where
  hdr := cfgHeader cfg
  inBits := (List.range (x.length + 2)).map fun j => decide (cfg.inputPos.val = j)
  workCells := (List.finRange k).flatMap fun i =>
    (List.range (2 * S + 1)).map fun (u : ℕ) =>
      (cfg.workTapes i ((u : ℤ) - S), decide (cfg.workTapePos i = (u : ℤ) - S))

@[simp]
theorem HistBlock.ofCfg_hdr {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) : (HistBlock.ofCfg S cfg).hdr = cfgHeader cfg := rfl

theorem HistBlock.ofCfg_inBits {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) :
    (HistBlock.ofCfg S cfg).inBits =
      (List.range (x.length + 2)).map fun j => decide (cfg.inputPos.val = j) := rfl

theorem HistBlock.ofCfg_workCells {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) :
    (HistBlock.ofCfg S cfg).workCells = (List.finRange k).flatMap fun i =>
      (List.range (2 * S + 1)).map fun (u : ℕ) =>
        (cfg.workTapes i ((u : ℤ) - S), decide (cfg.workTapePos i = (u : ℤ) - S)) := rfl

theorem HistBlock.ofCfg_getD_inBits {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) {j : ℕ} (hj : j < x.length + 2) :
    (HistBlock.ofCfg S cfg).inBits.getD j false = decide (cfg.inputPos.val = j) := by
  simp [HistBlock.ofCfg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

theorem HistBlock.ofCfg_getD_workCells {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) (i : Fin k) {u : ℕ} (hu : u < 2 * S + 1) :
    (HistBlock.ofCfg S cfg).workCells.getD (i.val * (2 * S + 1) + u) (none, false) =
      (cfg.workTapes i ((u : ℤ) - S), decide (cfg.workTapePos i = (u : ℤ) - S)) := by
  rw [HistBlock.ofCfg_workCells]
  have hg := getD_flatMap_uniform (fun i' : Fin k =>
      (List.range (2 * S + 1)).map fun (u' : ℕ) =>
        (cfg.workTapes i' ((u' : ℤ) - S), decide (cfg.workTapePos i' = (u' : ℤ) - S)))
    (2 * S + 1) (fun _ => by simp) (List.finRange k) i.val u (by simp [i.isLt]) hu
    (none, false)
  simp only [List.getElem_finRange] at hg
  rw [hg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

theorem HistBlock.ofCfg_toList {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) : (HistBlock.ofCfg S cfg).toList = encBlk S cfg := by
  simp [HistBlock.toList, HistBlock.ofCfg, encBlk_eq, List.map_flatMap, Function.comp_def]

theorem hist_eq_blocksWord {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfgs : List (Cfg k Bool Q x)) :
    hist S cfgs = blocksWord (cfgs.map (HistBlock.ofCfg S)) := by
  simp [hist_eq, blocksWord, List.flatMap_map, HistBlock.ofCfg_toList]

theorem HistBlock.ofCfg_wellFormed {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfg : Cfg k Bool Q x) (hpos : ∀ i : Fin k, |cfg.workTapePos i| ≤ (S : ℤ)) :
    (HistBlock.ofCfg S cfg).WellFormed x.length S := by
  refine ⟨by simp [HistBlock.ofCfg], ?_, by simp [HistBlock.ofCfg, List.length_flatMap], ?_⟩
  · rw [count_true_eq_one_iff]
    refine ⟨cfg.inputPos.val, by simp [HistBlock.ofCfg, cfg.inputPos.isLt], fun j hj => ?_⟩
    simp only [HistBlock.ofCfg, List.length_map, List.length_range] at hj
    rw [HistBlock.ofCfg_getD_inBits S cfg hj]
    exact decide_eq_decide.mpr eq_comm
  · intro i
    have hv_nn : 0 ≤ cfg.workTapePos i + S := by
      have := (abs_le.mp (hpos i)).1; omega
    set v : ℕ := (cfg.workTapePos i + S).toNat
    have hv_lt : v < 2 * S + 1 := by
      have := (abs_le.mp (hpos i)).2
      omega
    have hv_eq : cfg.workTapePos i = (v : ℤ) - S := by
      have hcast : (v : ℤ) = cfg.workTapePos i + S := Int.toNat_of_nonneg hv_nn
      omega
    rw [count_true_eq_one_iff]
    refine ⟨v, by simpa using hv_lt, fun u hu => ?_⟩
    simp only [List.length_map, List.length_range] at hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some, HistBlock.ofCfg_getD_workCells S cfg i hu]
    dsimp only
    rw [hv_eq]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-! ### 1. Exact characterization of `dfaFmt` -/

private lemma any_finRange_tapeEnd_iff (k n S i u : ℕ) (hi : i < k) (hu : u < 2 * S + 1) :
    ((List.finRange k).any fun j : Fin k =>
      (n + 3) + i * (2 * S + 1) + u == (n + 3) + (j.val + 1) * (2 * S + 1) - 1) =
      decide (u + 1 = 2 * S + 1) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, beq_iff_eq, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have hpos : 1 ≤ (j.val + 1) * (2 * S + 1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hadd : (j.val + 1) * (2 * S + 1) = j.val * (2 * S + 1) + (2 * S + 1) := by ring
    have heq : i * (2 * S + 1) + (u + 1) = j.val * (2 * S + 1) + (2 * S + 1) := by omega
    by_contra hne
    have hlt : u + 1 < 2 * S + 1 := by omega
    rcases lt_trichotomy i j.val with hij | hij | hij
    · have : i * (2 * S + 1) + (2 * S + 1) ≤ j.val * (2 * S + 1) := by nlinarith
      omega
    · subst hij; omega
    · have : j.val * (2 * S + 1) + (2 * S + 1) ≤ i * (2 * S + 1) := by nlinarith
      omega
  · intro hu_end
    refine ⟨⟨i, hi⟩, ?_⟩
    dsimp only
    have hpos : 1 ≤ (i + 1) * (2 * S + 1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hadd : (i + 1) * (2 * S + 1) = i * (2 * S + 1) + (2 * S + 1) := by ring
    omega

private lemma dfaFmt_scanIn {k : ℕ} {Q : Type} (n S : ℕ) :
    ∀ (m pos : ℕ) (seen : Bool) (rest : List (HistSym k Q)),
      1 ≤ pos → 1 ≤ m → pos + m = n + 3 →
      rest.foldl (dfaFmtStepSym n S) (6 + seen.toNat * blockLength n k S + pos) = 1 →
      ∃ (bits : List Bool) (tail : List (HistSym k Q)),
        bits.length = m ∧
        rest = bits.map .inBit ++ tail ∧
        (seen = true → bits.count true = 0) ∧
        (seen = false → bits.count true = 1) ∧
        tail.foldl (dfaFmtStepSym n S) (if k = 0 then 4 else 6 + (n + 3)) = 1 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
    intro pos seen rest hpos _ hsum hfold
    cases rest with
    | nil => simp only [List.foldl_nil] at hfold; omega
    | cons sym tail =>
      have hposL : pos < blockLength n k S := by rw [blockLength_eq]; omega
      simp only [List.foldl_cons, dfaFmtStepSym_slot n S seen hposL] at hfold
      have hc1 : 1 ≤ pos ∧ pos < n + 3 := ⟨hpos, by omega⟩
      simp only [hc1, and_self, ↓reduceIte] at hfold
      cases sym with
      | inBit b =>
        dsimp only at hfold
        by_cases hbad : b && seen
        · simp only [hbad, ↓reduceIte] at hfold
          rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
          omega
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hfold
          cases m with
          | zero =>
            have hpeq : pos = n + 2 := by omega
            simp only [hpeq, ↓reduceIte] at hfold
            by_cases hns : !(seen || b)
            · simp only [hns, ↓reduceIte] at hfold
              rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
              omega
            · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hfold
              have hL_eq : (n + 2 + 1 = blockLength n k S) ↔ k = 0 := by
                simp only [blockLength_eq]
                have hk0 : k * (2 * S + 1) = 0 ↔ k = 0 := by simp
                omega
              have hnext : (if n + 2 + 1 = blockLength n k S then 4 else 6 + (n + 2 + 1)) =
                  (if k = 0 then 4 else 6 + (n + 3)) := by
                by_cases hk : k = 0
                · simp [hk, hL_eq.mpr hk]
                · have hne : n + 2 + 1 ≠ blockLength n k S := fun h => hk (hL_eq.mp h)
                  simp [hk, hne]
              rw [hnext] at hfold
              refine ⟨[b], tail, rfl, rfl, ?_, ?_, hfold⟩
              · intro hs; subst hs; cases b <;> simp at hbad ⊢
              · intro hs; subst hs; cases b <;> simp at hns ⊢
          | succ m =>
            have hpne : pos ≠ n + 2 := by omega
            simp only [hpne, ↓reduceIte] at hfold
            have ih' := ih (pos + 1) (seen || b) tail (by omega) (by omega) (by omega) hfold
            rcases ih' with ⟨bits, tail', hlen, hrest, htr, hfa, htail⟩
            refine ⟨b :: bits, tail', by simp [hlen], by simp [hrest], ?_, ?_, htail⟩
            · intro hs; subst hs
              cases b
              · exact htr rfl
              · exact False.elim (hbad rfl)
            · intro hs; subst hs
              cases b
              · simpa using hfa rfl
              · have h0 := htr rfl; simp [h0]
      | hash | dollar | hdr _ | workCell _ _ =>
        dsimp only at hfold
        rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
        omega

private lemma dfaFmt_scanTape {k : ℕ} {Q : Type} (n S : ℕ) (i : Fin k) :
    ∀ (m u : ℕ) (seen : Bool) (rest : List (HistSym k Q)),
      1 ≤ m → u + m = 2 * S + 1 →
      rest.foldl (dfaFmtStepSym n S)
        (6 + seen.toNat * blockLength n k S + ((n + 3) + i.val * (2 * S + 1) + u)) = 1 →
      ∃ (cells : List (Option Bool × Bool)) (tail : List (HistSym k Q)),
        cells.length = m ∧
        rest = (cells.map fun c => .workCell c.1 c.2) ++ tail ∧
        (seen = true → (cells.map Prod.snd).count true = 0) ∧
        (seen = false → (cells.map Prod.snd).count true = 1) ∧
        tail.foldl (dfaFmtStepSym n S)
          (if i.val + 1 = k then 4 else 6 + ((n + 3) + (i.val + 1) * (2 * S + 1))) = 1 := by
  intro m
  induction m with
  | zero => intro _ _ _ hm; omega
  | succ m ih =>
    intro u seen rest _ hsum hfold
    cases rest with
    | nil => simp only [List.foldl_nil] at hfold; omega
    | cons sym tail =>
      set pos := (n + 3) + i.val * (2 * S + 1) + u
      have hposL : pos < blockLength n k S := by
        rw [blockLength_eq]
        have : (i.val + 1) * (2 * S + 1) ≤ k * (2 * S + 1) := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at this
        omega
      simp only [List.foldl_cons, dfaFmtStepSym_slot n S seen hposL] at hfold
      have hnot1 : ¬(1 ≤ pos ∧ pos < n + 3) := by dsimp [pos]; omega
      have h2 : n + 3 ≤ pos ∧ pos < blockLength n k S := ⟨by dsimp [pos]; omega, hposL⟩
      simp only [hnot1, ↓reduceIte, h2, and_self] at hfold
      cases sym with
      | workCell s hd =>
        dsimp only at hfold
        by_cases hbad : hd && seen
        · simp only [hbad, ↓reduceIte] at hfold
          rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
          omega
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hfold
          have hany := any_finRange_tapeEnd_iff k n S i.val u i.isLt (by omega)
          dsimp only [pos] at hfold
          rw [hany] at hfold
          cases m with
          | zero =>
            have hu_end : u + 1 = 2 * S + 1 := by omega
            simp only [hu_end, decide_true, ↓reduceIte] at hfold
            by_cases hns : !(seen || hd)
            · simp only [hns, ↓reduceIte] at hfold
              rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
              omega
            · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hfold
              have hmul : (i.val + 1) * (2 * S + 1) = i.val * (2 * S + 1) + (2 * S + 1) := by ring
              have hpos1 : (n + 3) + i.val * (2 * S + 1) + u + 1 =
                  (n + 3) + (i.val + 1) * (2 * S + 1) := by omega
              have hL_eq : ((n + 3) + (i.val + 1) * (2 * S + 1) = blockLength n k S) ↔
                  i.val + 1 = k := by
                simp only [blockLength_eq]
                have : (i.val + 1) * (2 * S + 1) = k * (2 * S + 1) ↔ i.val + 1 = k :=
                  ⟨fun h => Nat.eq_of_mul_eq_mul_right (by omega) h, fun h => by rw [h]⟩
                omega
              have hnext : (if (n + 3) + i.val * (2 * S + 1) + u + 1 = blockLength n k S
                  then 4 else 6 + ((n + 3) + i.val * (2 * S + 1) + u + 1)) =
                  (if i.val + 1 = k then 4 else 6 + ((n + 3) + (i.val + 1) * (2 * S + 1))) := by
                rw [hpos1]
                by_cases hik : i.val + 1 = k
                · rw [hL_eq.mpr hik]
                  simp only [hik, ↓reduceIte]
                · have hne : (n + 3) + (i.val + 1) * (2 * S + 1) ≠ blockLength n k S :=
                    fun h => hik (hL_eq.mp h)
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
                    ite_eq_right_of_eq_false _ _ (eq_false hik)]
              rw [hnext] at hfold
              refine ⟨[(s, hd)], tail, rfl, rfl, ?_, ?_, hfold⟩
              · intro hs; subst hs; cases hd <;> simp at hbad ⊢
              · intro hs; subst hs; cases hd <;> simp at hns ⊢
          | succ m =>
            have hu_ne : ¬(u + 1 = 2 * S + 1) := by omega
            have hpos1_lt : (n + 3) + i.val * (2 * S + 1) + u + 1 < blockLength n k S := by
              simp only [blockLength_eq]
              have : (i.val + 1) * (2 * S + 1) ≤ k * (2 * S + 1) := Nat.mul_le_mul_right _ i.isLt
              rw [Nat.succ_mul] at this
              omega
            simp only [hu_ne, decide_false, Bool.false_eq_true, ↓reduceIte, hpos1_lt] at hfold
            have hpos_eq : (n + 3) + i.val * (2 * S + 1) + u + 1 =
                (n + 3) + i.val * (2 * S + 1) + (u + 1) := by omega
            rw [hpos_eq] at hfold
            have ih' := ih (u + 1) (seen || hd) tail (by omega) (by omega) hfold
            rcases ih' with ⟨cells, tail', hlen, hrest, htr, hfa, htail⟩
            refine ⟨(s, hd) :: cells, tail', by simp [hlen], by simp [hrest], ?_, ?_, htail⟩
            · intro hs; subst hs
              cases hd
              · exact htr rfl
              · exact False.elim (hbad rfl)
            · intro hs; subst hs
              cases hd
              · simpa using hfa rfl
              · have h0 := htr rfl; simp [h0]
      | hash | dollar | hdr _ | inBit _ =>
        dsimp only at hfold
        rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
        omega

private lemma dfaFmt_scanWork {k : ℕ} {Q : Type} (n S : ℕ) :
    ∀ (r i : ℕ) (_hir : i + r = k) (rest : List (HistSym k Q)),
      rest.foldl (dfaFmtStepSym n S)
        (if r = 0 then 4 else 6 + ((n + 3) + i * (2 * S + 1))) = 1 →
      ∃ (cells : List (Option Bool × Bool)) (tail : List (HistSym k Q)),
        cells.length = r * (2 * S + 1) ∧
        rest = (cells.map fun c => .workCell c.1 c.2) ++ tail ∧
        (∀ j < r, ((List.range (2 * S + 1)).map fun u =>
          (cells.getD (j * (2 * S + 1) + u) (none, false)).2).count true = 1) ∧
        tail.foldl (dfaFmtStepSym n S) 4 = 1 := by
  intro r
  induction r with
  | zero =>
    intro i _ rest hfold
    simp only [↓reduceIte] at hfold
    exact ⟨[], rest, by simp, rfl, fun j hj => by omega, hfold⟩
  | succ r ih =>
    intro i hir rest hfold
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hfold
    have hi : i < k := by omega
    have h0 : 6 + ((n + 3) + i * (2 * S + 1)) =
        6 + (false).toNat * blockLength n k S + ((n + 3) + i * (2 * S + 1) + 0) := by simp
    rw [h0] at hfold
    have ht := dfaFmt_scanTape n S ⟨i, hi⟩ (2 * S + 1) 0 false rest (by omega) (by omega) hfold
    rcases ht with ⟨slice, mid, hlenS, hrestS, _, hcntS, hmid⟩
    have hmid' : mid.foldl (dfaFmtStepSym n S)
        (if r = 0 then 4 else 6 + ((n + 3) + (i + 1) * (2 * S + 1))) = 1 := by
      have : (i + 1 = k) ↔ (r = 0) := by omega
      by_cases hr : r = 0
      · have hik : i + 1 = k := this.mpr hr
        simpa [hr, hik] using hmid
      · have hik : i + 1 ≠ k := fun h => hr (this.mp h)
        simpa [hr, hik] using hmid
    have ih' := ih (i + 1) (by omega) mid hmid'
    rcases ih' with ⟨restCells, tail, hlenR, hmidEq, hcntR, htail⟩
    refine ⟨slice ++ restCells, tail, ?_, ?_, ?_, htail⟩
    · simp only [List.length_append, hlenS, hlenR, Nat.succ_mul]; omega
    · simp [hrestS, hmidEq, List.map_append, List.append_assoc]
    · intro j hj
      cases j with
      | zero =>
        have hslice : ((List.range (2 * S + 1)).map fun u =>
            ((slice ++ restCells).getD (0 * (2 * S + 1) + u) (none, false)).2) =
            slice.map Prod.snd := by
          refine List.ext_getElem
            (by rw [List.length_map, List.length_map, List.length_range, hlenS])
            fun u hu1 hu2 => ?_
          simp only [List.length_map, List.length_range] at hu1
          simp only [List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
            List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [hlenS]; exact hu1),
            List.getElem?_eq_getElem (by rw [hlenS]; exact hu1)]
          rfl
        rw [hslice]
        exact hcntS rfl
      | succ j =>
        have hsub : ((List.range (2 * S + 1)).map fun u =>
            ((slice ++ restCells).getD ((j + 1) * (2 * S + 1) + u) (none, false)).2) =
            (List.range (2 * S + 1)).map fun u =>
              (restCells.getD (j * (2 * S + 1) + u) (none, false)).2 := by
          refine List.ext_getElem (by simp) fun u hu1 hu2 => ?_
          simp only [List.length_map, List.length_range] at hu1
          have hmul : (j + 1) * (2 * S + 1) = j * (2 * S + 1) + (2 * S + 1) := by ring
          have hge : slice.length ≤ (j + 1) * (2 * S + 1) + u := by omega
          have hminus : (j + 1) * (2 * S + 1) + u - slice.length = j * (2 * S + 1) + u := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hminus]
        rw [hsub]
        exact hcntR j (by omega)

private lemma dfaFmt_parseBlocks {k : ℕ} {Q : Type} (n S : ℕ) :
    ∀ (m : ℕ) (rest : List (HistSym k Q)) (isInit : Bool),
      rest.length ≤ m →
      rest.foldl (dfaFmtStepSym n S) (if isInit then 3 else 5) = 1 →
      ∃ blocks : List (HistBlock k Q),
        (isInit = true → blocks ≠ []) ∧
        (∀ b ∈ blocks, b.WellFormed n S) ∧
        rest = blocks.flatMap (fun b => b.toList ++ [.hash]) ++ [.dollar] := by
  intro m
  induction m with
  | zero =>
    intro rest isInit hm hfold
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases isInit <;> simp at hfold
  | succ m ih =>
    intro rest isInit hm hfold
    cases rest with
    | nil => cases isInit <;> simp at hfold
    | cons sym tail =>
      cases sym with
      | dollar =>
        cases isInit with
        | true =>
          change tail.foldl (dfaFmtStepSym n S) 0 = 1 at hfold
          rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
          omega
        | false =>
          change tail.foldl (dfaFmtStepSym n S) 1 = 1 at hfold
          have hnil : tail = [] := by
            cases tail with
            | nil => rfl
            | cons s tail' =>
              rw [List.foldl_cons, dfaFmtStepSym_one,
                foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
              omega
          subst hnil
          exact ⟨[], fun h => by simp at h, fun _ h => by simp at h, rfl⟩
      | hdr h =>
        have h7 : tail.foldl (dfaFmtStepSym n S)
            (6 + (false).toNat * blockLength n k S + 1) = 1 := by
          rw [List.foldl_cons, dfaFmtStepSym_hdr n S h isInit] at hfold
          simpa using hfold
        have hin := dfaFmt_scanIn n S (n + 2) 1 false tail (by omega) (by omega) (by omega) h7
        rcases hin with ⟨bits, mid1, hlenB, htail1, _, hcntB, hmid1⟩
        have hmid1' : mid1.foldl (dfaFmtStepSym n S)
            (if k = 0 then 4 else 6 + ((n + 3) + 0 * (2 * S + 1))) = 1 := by
          by_cases hk : k = 0 <;> simpa [hk] using hmid1
        have hwk := dfaFmt_scanWork n S k 0 (Nat.zero_add k) mid1 hmid1'
        rcases hwk with ⟨cells, mid2, hlenC, hmidEq, hcntC, hmid2⟩
        cases mid2 with
        | nil => simp at hmid2
        | cons delim tail2 =>
          cases delim with
          | hash =>
            rw [List.foldl_cons, dfaFmtStepSym_four_hash] at hmid2
            have hlen_tail2 : tail2.length ≤ m := by
              simp only [List.length_cons] at hm
              have hlen_t : tail.length = bits.length + cells.length + (1 + tail2.length) := by
                simp only [htail1, hmidEq, List.length_append, List.length_map, List.length_cons]
                omega
              omega
            have ih' := ih tail2 false hlen_tail2 hmid2
            rcases ih' with ⟨blocksTail, _, hwfTail, hrestTail⟩
            let blk : HistBlock k Q := ⟨h, bits, cells⟩
            have hwfBlk : blk.WellFormed n S :=
              ⟨hlenB, hcntB rfl, hlenC, fun i => hcntC i.val i.isLt⟩
            refine ⟨blk :: blocksTail, fun _ => List.cons_ne_nil _ _, fun b hb => ?_, ?_⟩
            · rcases List.mem_cons.mp hb with rfl | hb
              · exact hwfBlk
              · exact hwfTail b hb
            · simp [blk, HistBlock.toList, htail1, hmidEq, hrestTail, List.append_assoc]
          | dollar | hdr _ | inBit _ | workCell _ _ =>
            change tail2.foldl (dfaFmtStepSym n S) 0 = 1 at hmid2
            rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hmid2
            omega
      | hash | inBit _ | workCell _ _ =>
        cases isInit <;>
          · change tail.foldl (dfaFmtStepSym n S) 0 = 1 at hfold
            rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
            omega

private lemma dfaFmt_foldl_inBits {k : ℕ} {Q : Type} (n S : ℕ) :
    ∀ (m pos : ℕ) (seen : Bool) (bits : List Bool),
      1 ≤ pos → 1 ≤ m → pos + m = n + 3 → bits.length = m →
      (seen = true → bits.count true = 0) →
      (seen = false → bits.count true = 1) →
      (bits.map (HistSym.inBit (k := k) (Q := Q))).foldl (dfaFmtStepSym n S)
        (6 + seen.toNat * blockLength n k S + pos) =
          if k = 0 then 4 else 6 + (n + 3) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
    intro pos seen bits hpos _ hsum hlen htr hfa
    cases bits with
    | nil => simp at hlen
    | cons b bits =>
      have hposL : pos < blockLength n k S := by rw [blockLength_eq]; omega
      have hc1 : 1 ≤ pos ∧ pos < n + 3 := ⟨hpos, by omega⟩
      simp only [List.map_cons, List.foldl_cons, dfaFmtStepSym_slot n S seen hposL, hc1, and_self,
        ↓reduceIte]
      have hbad : (b && seen) = false := by
        cases seen <;> cases b <;> simp at htr ⊢
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases m with
      | zero =>
        have hnil : bits = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hnil
        have hpeq : pos = n + 2 := by omega
        simp only [hpeq, ↓reduceIte, List.map_nil, List.foldl_nil]
        have hns : (!(seen || b)) = false := by
          cases seen <;> cases b <;> simp at hfa ⊢
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        have hL_eq : (n + 2 + 1 = blockLength n k S) ↔ k = 0 := by
          simp only [blockLength_eq]
          have hk0 : k * (2 * S + 1) = 0 ↔ k = 0 := by simp
          omega
        by_cases hk : k = 0
        · simp [hk, hL_eq.mpr hk]
        · have hne : n + 2 + 1 ≠ blockLength n k S := fun h => hk (hL_eq.mp h)
          simp [hk, hne]
      | succ m =>
        have hpne : pos ≠ n + 2 := by omega
        simp only [hpne, ↓reduceIte]
        refine ih (pos + 1) (seen || b) bits (by omega) (by omega) (by omega)
          (by simpa using hlen) ?_ ?_
        · intro hs
          cases seen <;> cases b
          · simp at hs
          · simpa only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.add_eq_right]
              using hfa rfl
          · exact htr rfl
          · simp at htr
        · intro hs
          cases seen <;> cases b
          · exact hfa rfl
          · simp at hs
          · simp at hs
          · simp at hs

private lemma dfaFmt_foldl_tape {k : ℕ} {Q : Type} (n S : ℕ) (i : Fin k) :
    ∀ (m u : ℕ) (seen : Bool) (cells : List (Option Bool × Bool)),
      1 ≤ m → u + m = 2 * S + 1 → cells.length = m →
      (seen = true → (cells.map Prod.snd).count true = 0) →
      (seen = false → (cells.map Prod.snd).count true = 1) →
      (cells.map fun c => (HistSym.workCell c.1 c.2 : HistSym k Q)).foldl (dfaFmtStepSym n S)
        (6 + seen.toNat * blockLength n k S + ((n + 3) + i.val * (2 * S + 1) + u)) =
          if i.val + 1 = k then 4 else 6 + ((n + 3) + (i.val + 1) * (2 * S + 1)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
    intro u seen cells _ hsum hlen htr hfa
    cases cells with
    | nil => simp at hlen
    | cons c cells =>
      rcases c with ⟨s, hd⟩
      have hposL : (n + 3) + i.val * (2 * S + 1) + u < blockLength n k S := by
        rw [blockLength_eq]
        have : (i.val + 1) * (2 * S + 1) ≤ k * (2 * S + 1) := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at this
        omega
      have hnot1 : ¬(1 ≤ (n + 3) + i.val * (2 * S + 1) + u ∧
          (n + 3) + i.val * (2 * S + 1) + u < n + 3) := by omega
      have h2 : n + 3 ≤ (n + 3) + i.val * (2 * S + 1) + u ∧
          (n + 3) + i.val * (2 * S + 1) + u < blockLength n k S := ⟨by omega, hposL⟩
      simp only [List.map_cons, List.foldl_cons, dfaFmtStepSym_slot n S seen hposL, hnot1,
        ↓reduceIte, h2, and_self]
      have hbad : (hd && seen) = false := by
        cases seen <;> cases hd <;> simp at htr ⊢
      simp only [hbad, Bool.false_eq_true, ↓reduceIte,
        any_finRange_tapeEnd_iff k n S i.val u i.isLt (by omega)]
      cases m with
      | zero =>
        have hnil : cells = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hnil
        have hu_end : u + 1 = 2 * S + 1 := by omega
        simp only [hu_end, decide_true, ↓reduceIte, List.map_nil, List.foldl_nil]
        have hns : (!(seen || hd)) = false := by
          cases seen <;> cases hd <;> simp at hfa ⊢
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        have hpos1 : (n + 3) + i.val * (2 * S + 1) + u + 1 =
            (n + 3) + (i.val + 1) * (2 * S + 1) := by
          have : (i.val + 1) * (2 * S + 1) = i.val * (2 * S + 1) + (2 * S + 1) := by ring
          omega
        have hL_eq : ((n + 3) + (i.val + 1) * (2 * S + 1) = blockLength n k S) ↔
            i.val + 1 = k := by
          simp only [blockLength_eq]
          have hmul_eq : (i.val + 1) * (2 * S + 1) = k * (2 * S + 1) ↔ i.val + 1 = k :=
            ⟨fun h => Nat.eq_of_mul_eq_mul_right (by omega) h, fun h => by rw [h]⟩
          omega
        rw [hpos1]
        by_cases hik : i.val + 1 = k
        · rw [hL_eq.mpr hik]
          simp only [hik, ↓reduceIte]
        · have hne : (n + 3) + (i.val + 1) * (2 * S + 1) ≠ blockLength n k S :=
            fun h => hik (hL_eq.mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_right_of_eq_false _ _ (eq_false hik)]
      | succ m =>
        have hu_ne : ¬(u + 1 = 2 * S + 1) := by omega
        have hpos1_lt : (n + 3) + i.val * (2 * S + 1) + u + 1 < blockLength n k S := by
          rw [blockLength_eq]
          have : (i.val + 1) * (2 * S + 1) ≤ k * (2 * S + 1) := Nat.mul_le_mul_right _ i.isLt
          rw [Nat.succ_mul] at this
          omega
        simp only [hu_ne, decide_false, Bool.false_eq_true, ↓reduceIte, hpos1_lt]
        have hpos_eq : (n + 3) + i.val * (2 * S + 1) + u + 1 =
            (n + 3) + i.val * (2 * S + 1) + (u + 1) := by omega
        rw [hpos_eq]
        refine ih (u + 1) (seen || hd) cells (by omega) (by omega) (by simpa using hlen) ?_ ?_
        · intro hs
          cases seen <;> cases hd
          · simp at hs
          · simpa only [List.map_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
              Nat.add_eq_right] using hfa rfl
          · exact htr rfl
          · simp at htr
        · intro hs
          cases seen <;> cases hd
          · exact hfa rfl
          · simp at hs
          · simp at hs
          · simp at hs

private lemma dfaFmt_foldl_work {k : ℕ} {Q : Type} (n S : ℕ) :
    ∀ (r i : ℕ) (_hir : i + r = k) (cells : List (Option Bool × Bool)),
      cells.length = r * (2 * S + 1) →
      (∀ j < r, ((List.range (2 * S + 1)).map fun u =>
        (cells.getD (j * (2 * S + 1) + u) (none, false)).2).count true = 1) →
      (cells.map fun c => (HistSym.workCell c.1 c.2 : HistSym k Q)).foldl (dfaFmtStepSym n S)
        (if r = 0 then 4 else 6 + ((n + 3) + i * (2 * S + 1))) = 4 := by
  intro r
  induction r with
  | zero =>
    intro i _ cells hlen _
    have hnil : cells = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil; simp
  | succ r ih =>
    intro i hir cells hlen hcnt
    have hi : i < k := by omega
    have hsplit : cells = cells.take (2 * S + 1) ++ cells.drop (2 * S + 1) :=
      (List.take_append_drop (2 * S + 1) cells).symm
    have hmul : (r + 1) * (2 * S + 1) = r * (2 * S + 1) + (2 * S + 1) := by ring
    have hWle : 2 * S + 1 ≤ cells.length := by omega
    have hlenT : (cells.take (2 * S + 1)).length = 2 * S + 1 := by
      rw [List.length_take]; exact Nat.min_eq_left hWle
    have hlenD : (cells.drop (2 * S + 1)).length = r * (2 * S + 1) := by
      rw [List.length_drop]; omega
    have hcntT : ((cells.take (2 * S + 1)).map Prod.snd).count true = 1 := by
      have h0 := hcnt 0 (by omega)
      have heq : (cells.take (2 * S + 1)).map Prod.snd =
          (List.range (2 * S + 1)).map fun u =>
            (cells.getD (0 * (2 * S + 1) + u) (none, false)).2 := by
        refine List.ext_getElem (by rw [List.length_map, List.length_map, hlenT, List.length_range])
          fun u hu1 hu2 => ?_
        simp only [List.length_map, List.length_range] at hu2
        have hu_lt : u < cells.length := Nat.lt_of_lt_of_le hu2 hWle
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt]
      rw [heq]
      exact h0
    have hcntD : ∀ j < r, ((List.range (2 * S + 1)).map fun u =>
        ((cells.drop (2 * S + 1)).getD (j * (2 * S + 1) + u) (none, false)).2).count true = 1 := by
      intro j hj
      have hj1 := hcnt (j + 1) (by omega)
      have heq : ((List.range (2 * S + 1)).map fun u =>
          ((cells.drop (2 * S + 1)).getD (j * (2 * S + 1) + u) (none, false)).2) =
          (List.range (2 * S + 1)).map fun u =>
            (cells.getD ((j + 1) * (2 * S + 1) + u) (none, false)).2 := by
        refine List.ext_getElem (by simp) fun u hu1 hu2 => ?_
        simp only [List.length_map, List.length_range] at hu1
        have hadd : (2 * S + 1) + (j * (2 * S + 1) + u) = (j + 1) * (2 * S + 1) + u := by ring
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hadd]
      rw [heq]
      exact hj1
    rw [hsplit, List.map_append, List.foldl_append]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h0 : 6 + ((n + 3) + i * (2 * S + 1)) =
        6 + (false).toNat * blockLength n k S + ((n + 3) + i * (2 * S + 1) + 0) := by simp
    rw [h0]
    rw [dfaFmt_foldl_tape n S ⟨i, hi⟩ (2 * S + 1) 0 false (cells.take (2 * S + 1))
      (by omega) (by omega) hlenT (fun h => by simp at h) (fun _ => hcntT)]
    have hnext : (if i + 1 = k then 4 else 6 + ((n + 3) + (i + 1) * (2 * S + 1))) =
        (if r = 0 then 4 else 6 + ((n + 3) + (i + 1) * (2 * S + 1))) := by
      have : i + 1 = k ↔ r = 0 := by omega
      by_cases hr : r = 0
      · simp [hr, this.mpr hr]
      · simp [hr, show i + 1 ≠ k from fun h => hr (this.mp h)]
    rw [hnext]
    exact ih (i + 1) (by omega) (cells.drop (2 * S + 1)) hlenD hcntD

private lemma dfaFmt_foldl_block {k : ℕ} {Q : Type} (n S : ℕ) (b : HistBlock k Q)
    (hb : b.WellFormed n S) (q : ℕ) (hq : q = 3 ∨ q = 5) :
    (b.toList ++ [HistSym.hash]).foldl (dfaFmtStepSym n S) q = 5 := by
  rcases hb with ⟨hlenB, hcntB, hlenC, hcntC⟩
  have hhdr : dfaFmtStepSym n S q (.hdr b.hdr) = 7 := by
    rcases hq with rfl | rfl <;> rfl
  simp only [HistBlock.toList, List.append_assoc, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_append, hhdr]
  have h7 : (7 : ℕ) = 6 + (false).toNat * blockLength n k S + 1 := by simp
  rw [h7, dfaFmt_foldl_inBits n S (n + 2) 1 false b.inBits (by omega) (by omega) (by omega)
    hlenB (fun h => by simp at h) (fun _ => hcntB)]
  have hwk_eq : (if k = 0 then 4 else 6 + (n + 3)) =
      (if k = 0 then 4 else 6 + ((n + 3) + 0 * (2 * S + 1))) := by simp
  rw [hwk_eq, dfaFmt_foldl_work n S k 0 (Nat.zero_add k) b.workCells hlenC
    (fun j hj => hcntC ⟨j, hj⟩)]
  rfl

/-- `dfaFmt` accepts a word iff it decodes to `# B_0 # ... # B_m # $` with nonempty
well-formed blocks `B_t`. -/
theorem accepts_dfaFmt_iff {k : ℕ} {Q : Type} [Fintype Q]
    (n S : ℕ) (w : List (Fin (Fintype.card (HistSym k Q)))) :
    (dfaFmt k Q n S).Accepts (Fintype.card (HistSym k Q)) w ↔
      ∃ blocks : List (HistBlock k Q),
        blocks ≠ [] ∧ (∀ b ∈ blocks, b.WellFormed n S) ∧
        decodeWord k Q w = blocksWord blocks := by
  rw [dfaFmt_def]
  refine (accepts_mkSymDFA_of_wf (stepSym := dfaFmtStepSym n S) (dfaFmt_wellFormed k Q n S)
    (fun q c hc => dfaFmtStep_eq n S q c hc) w).trans ?_
  constructor
  · intro hfold
    cases hdec : decodeWord k Q w with
    | nil => rw [hdec] at hfold; simp at hfold
    | cons sym tail =>
      rw [hdec] at hfold
      cases sym with
      | hash =>
        have h2 : dfaFmtStepSym (k := k) (Q := Q) n S 2 .hash = 3 := rfl
        rw [List.foldl_cons, h2] at hfold
        have h3 : tail.foldl (dfaFmtStepSym n S) (if true then 3 else 5) = 1 := hfold
        rcases dfaFmt_parseBlocks n S tail.length tail true (le_refl _) h3 with
          ⟨blocks, hne, hall, htail⟩
        exact ⟨blocks, hne rfl, hall, by simp [blocksWord, htail]⟩
      | dollar | hdr _ | inBit _ | workCell _ _ =>
        change tail.foldl (dfaFmtStepSym n S) 0 = 1 at hfold
        rw [foldl_eq_of_sink _ 0 (dfaFmtStepSym_zero n S)] at hfold
        omega
  · rintro ⟨blocks, hne, hall, hdec⟩
    rw [hdec, blocksWord]
    cases blocks with
    | nil => exact absurd rfl hne
    | cons b₀ blocks =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
      have hstart : dfaFmtStepSym (k := k) (Q := Q) n S 2 .hash = 3 := rfl
      rw [hstart, List.append_assoc (b₀.toList ++ [HistSym.hash]), List.foldl_append,
        dfaFmt_foldl_block n S b₀ (hall b₀ List.mem_cons_self) 3 (Or.inl rfl)]
      have hall' : ∀ b ∈ blocks, b.WellFormed n S :=
        fun b hb => hall b (List.mem_cons_of_mem _ hb)
      have htail : (blocks.flatMap (fun b : HistBlock k Q => b.toList ++ [HistSym.hash]) ++
          [HistSym.dollar]).foldl (dfaFmtStepSym n S) 5 = 1 := by
        clear hne b₀ hall hdec w
        induction blocks with
        | nil => rfl
        | cons b rest ih =>
          simp only [List.flatMap_cons]
          rw [List.append_assoc (b.toList ++ [HistSym.hash]), List.foldl_append,
            dfaFmt_foldl_block n S b (hall' b List.mem_cons_self) 5 (Or.inr rfl)]
          exact ih fun b' hb' => hall' b' (List.mem_cons_of_mem _ hb')
      simpa [List.append_assoc] using htail

end PaperLib
