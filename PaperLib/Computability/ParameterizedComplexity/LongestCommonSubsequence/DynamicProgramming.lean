module

public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Size

/-!
# Exact Multi-String Dynamic Programming and `XP` Membership for `LCS`

Given `r` strings `T₁, …, T_r` over `ℕ` of maximum length `< B` (`B = max_i |T_i| + 1`), dynamic
programming over the `B ^ r` prefix-length tuples `(p₁, …, p_r) ∈ {0, …, B - 1}^r` computes a
maximum-length common subsequence of `T₁, …, T_r` in time `O^*(B ^ r)`. Under standard Lean axioms,
we formalize mixed-radix prefix-tuple encoding and decoding, the exact dynamic programming solver
`longestCommonSubseqFuel` parameterized by a unary state-count budget `N`, its soundness and
optimality whenever `N ≥ B ^ r`, its polynomial-time computability in `(strings, unary N)`, and
slicewise polynomial-time (`XP`) membership of `LongestCommonSubsequence` parameterized by the
number of strings `r = strings.length`.

## Main definitions

* `PaperLib.Complexity.lcsRadixBase`: mixed-radix base `max_{t ∈ strings} |t| + 1`.
* `PaperLib.Complexity.decodeRadixTuple`, `PaperLib.Complexity.encodeRadixTuple`,
  `PaperLib.Complexity.encodeRadixTupleCap`: mixed-radix tuple unpacking and packing.
* `PaperLib.Complexity.lcsDPStepEntry`, `PaperLib.Complexity.lcsDPStep`,
  `PaperLib.Complexity.lcsDPTable`, `PaperLib.Complexity.longestCommonSubseqFuel`: exact
  multi-string `LCS` dynamic program.

## Main results

* `PaperLib.Complexity.longestCommonSubseqFuel_sublist`: soundness of `longestCommonSubseqFuel`.
* `PaperLib.Complexity.length_le_longestCommonSubseqFuel`: length-maximality of
  `longestCommonSubseqFuel`.
* `PaperLib.Complexity.computableInPolyTime_longestCommonSubseqFuel`: polynomial-time computability
  given `(strings, unary N)`.
* `PaperLib.Complexity.LongestCommonSubsequence_mem_XP`: `LongestCommonSubsequence ∈ XP` for
  parameter `strings.length`.

## References

* D. Maier, *The complexity of some problems on subsequences and supersequences*, Journal of the
  ACM 25(2):322–336, 1978, `doi:10.1145/322063.322075`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Mixed-radix prefix-tuple indexing -/

/-- Radix base `max_{t ∈ strings} |t| + 1` for mixed-radix prefix-tuple indexing. -/
def lcsRadixBase (strings : List (List ℕ)) : ℕ :=
  (strings.map List.length).foldl max 0 + 1

private theorem lcsRadixBase_pos (strings : List (List ℕ)) : 0 < lcsRadixBase strings :=
  Nat.succ_pos _

private theorem foldl_max_le {l : List ℕ} {acc B : ℕ} (hacc : acc ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a ls ih =>
    exact ih (max_le hacc (hl a List.mem_cons_self)) fun x hx ↦ hl x (List.mem_cons_of_mem a hx)

/-- If every string in `strings` has length at most `M`, then `lcsRadixBase strings ≤ M + 1`. -/
theorem lcsRadixBase_le {strings : List (List ℕ)} {M : ℕ}
    (h : ∀ t ∈ strings, t.length ≤ M) : lcsRadixBase strings ≤ M + 1 := by
  unfold lcsRadixBase
  have hle : (strings.map List.length).foldl max 0 ≤ M := by
    refine foldl_max_le (Nat.zero_le _) fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact h t ht
  omega

private theorem length_encList_le_encStringList {t : List ℕ} {ss : List (List ℕ)} (ht : t ∈ ss) :
    (encList encNat t).length ≤ (encList (encList encNat) ss).length := by
  induction ss with
  | nil => simp at ht
  | cons u us ih =>
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 ht with rfl | hus
    · omega
    · have := ih hus; omega

private theorem length_lt_lcsRadixBase {strings : List (List ℕ)} {t : List ℕ} (ht : t ∈ strings) :
    t.length < lcsRadixBase strings := by
  unfold lcsRadixBase
  suffices ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x ≤ l.foldl max acc) ∧ acc ≤ l.foldl max acc by
    have hmem : t.length ∈ strings.map List.length := List.mem_map_of_mem ht
    exact Nat.lt_succ_of_le ((this (strings.map List.length) 0).1 _ hmem)
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun _ h ↦ by simp at h, le_rfl⟩
  | cons a ls ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hmem, hacc⟩ := ih (max acc a)
    refine ⟨fun x hx ↦ ?_, (le_max_left acc a).trans hacc⟩
    rcases hx with rfl | hx
    · exact (le_max_right acc x).trans hacc
    · exact hmem x hx

/-- Unpack natural number `r` into `h` base-`B` digits `[r % B, (r / B) % B, …]` (capped by `B`). -/
def decodeRadixTuple (B h r : ℕ) : List ℕ :=
  ((List.range h).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) (r, [])).2

/-- Pack base-`B` digits `q = [q₀, …, q_{h - 1}]` into `∑ m, q_m * B ^ m`, capped at `N`. -/
def encodeRadixTupleCap (N B : ℕ) (q : List ℕ) : ℕ :=
  q.reverse.foldl (fun acc d ↦ min N (acc * B + d)) 0

/-- Exact base-`B` value `∑ m, q_m * B ^ m`. -/
def encodeRadixTuple (B : ℕ) (q : List ℕ) : ℕ :=
  q.foldr (fun d acc ↦ d + B * acc) 0

private theorem encodeRadixTupleCap_eq_of_lt {N B : ℕ} (hB : 0 < B) {q : List ℕ}
    (hlt : encodeRadixTuple B q < N) : encodeRadixTupleCap N B q = encodeRadixTuple B q := by
  unfold encodeRadixTupleCap
  have hfold : ∀ l : List ℕ,
      l.reverse.foldl (fun a d ↦ a * B + d) 0 = encodeRadixTuple B l := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        encodeRadixTuple, List.foldr_cons, ih]
      ring
  suffices ∀ (rev : List ℕ) (acc : ℕ),
      rev.foldl (fun a d ↦ a * B + d) acc < N →
      rev.foldl (fun a d ↦ min N (a * B + d)) acc = rev.foldl (fun a d ↦ a * B + d) acc by
    rw [this q.reverse 0 ((hfold q).trans_lt hlt), hfold]
  intro rev
  induction rev with
  | nil => intros; rfl
  | cons d ds ih =>
    intro acc h
    simp only [List.foldl_cons] at h ⊢
    have hstep_le : acc * B + d ≤ ds.foldl (fun a d' ↦ a * B + d') (acc * B + d) := by
      clear h ih
      generalize acc * B + d = init
      induction ds generalizing init with
      | nil => exact le_rfl
      | cons d' ds' ih' =>
        simp only [List.foldl_cons]
        have h1 : init ≤ init * B + d' :=
          (Nat.le_mul_of_pos_right init hB).trans (Nat.le_add_right _ _)
        exact h1.trans (ih' (init * B + d'))
    rw [Nat.min_eq_right (hstep_le.trans h.le)]
    exact ih _ h

private theorem encodeRadixTuple_lt_pow {B : ℕ} (hB : 0 < B) {q : List ℕ}
    (hq : ∀ d ∈ q, d < B) : encodeRadixTuple B q < B ^ q.length := by
  induction q with
  | nil =>
    simp only [encodeRadixTuple, List.foldr_nil, List.length_nil, pow_zero]
    exact Nat.zero_lt_one
  | cons d ds ih =>
    simp only [encodeRadixTuple, List.foldr_cons, List.length_cons, pow_succ']
    have hd : d < B := hq d List.mem_cons_self
    have hds : encodeRadixTuple B ds < B ^ ds.length :=
      ih fun x hx ↦ hq x (List.mem_cons_of_mem d hx)
    have hle : encodeRadixTuple B ds + 1 ≤ B ^ ds.length := hds
    have _ := hB
    calc d + B * encodeRadixTuple B ds
        < B + B * encodeRadixTuple B ds := by omega
      _ = B * (encodeRadixTuple B ds + 1) := by ring
      _ ≤ B * B ^ ds.length := Nat.mul_le_mul_left B hle

private theorem decodeRadixTuple_encodeRadixTuple {B : ℕ} {q : List ℕ}
    (hq : ∀ d ∈ q, d < B) :
    decodeRadixTuple B q.length (encodeRadixTuple B q) = q := by
  unfold decodeRadixTuple
  suffices ∀ (l : List ℕ) (acc : List ℕ), (∀ d ∈ l, d < B) →
      (List.range l.length).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)]))
        (encodeRadixTuple B l, acc) = (0, acc ++ l) by
    simpa using congrArg Prod.snd (this q [] hq)
  intro l
  induction l with
  | nil => intro acc _; simp [encodeRadixTuple]
  | cons d ds ih =>
    intro acc hl
    have hd : d < B := hl d List.mem_cons_self
    have hBp : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le d) hd
    have hign : ∀ (xs : List ℕ) (st : ℕ × List ℕ),
        (xs.map (· + 1)).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) st =
          xs.foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) st := by
      intro xs
      induction xs with
      | nil => intro st; rfl
      | cons _ xs' ihx => intro st; simp [List.foldl_cons, ihx]
    have henc : encodeRadixTuple B (d :: ds) = d + B * encodeRadixTuple B ds := rfl
    have hdiv : (d + B * encodeRadixTuple B ds) / B = encodeRadixTuple B ds := by
      rw [Nat.add_mul_div_left d _ hBp, Nat.div_eq_of_lt hd, Nat.zero_add]
    have hmod : min B ((d + B * encodeRadixTuple B ds) % B) = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.min_eq_right hd.le]
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, hign, henc, hdiv, hmod,
      ih (acc ++ [d]) fun x hx ↦ hl x (List.mem_cons_of_mem d hx)]
    simp [List.append_assoc]

private theorem encodeRadixTuple_mono {B : ℕ} :
    ∀ {a b : List ℕ} (hab : a.length = b.length),
      (∀ j (hj : j < a.length), a[j] ≤ b[j]'(hab ▸ hj)) →
      encodeRadixTuple B a ≤ encodeRadixTuple B b := by
  intro a
  induction a with
  | nil =>
    intro b hab _
    cases b with
    | nil => exact le_rfl
    | cons _ _ => simp at hab
  | cons x xs ihx =>
    intro b hab hall
    cases b with
    | nil => simp at hab
    | cons y ys =>
      simp only [encodeRadixTuple, List.foldr_cons]
      exact Nat.add_le_add (hall 0 (Nat.zero_lt_succ _))
        (Nat.mul_le_mul_left B (ihx (Nat.succ.inj hab)
          fun j hj ↦ hall (j + 1) (Nat.succ_lt_succ hj)))

private theorem encodeRadixTuple_lt_of_le_of_lt {B : ℕ} (hB : 0 < B) :
    ∀ {q₁ q₂ : List ℕ} (hlen : q₁.length = q₂.length),
      (∀ i (hi : i < q₁.length), q₁[i] ≤ q₂[i]'(hlen ▸ hi)) →
      (∃ (i : ℕ) (hi : i < q₁.length), q₁[i] < q₂[i]'(hlen ▸ hi)) →
      encodeRadixTuple B q₁ < encodeRadixTuple B q₂ := by
  intro q₁
  induction q₁ with
  | nil =>
    intro q₂ _ _ ⟨i, hi, _⟩
    simp at hi
  | cons d₁ qs₁ ih =>
    intro q₂ hlen hle ⟨i, hi, hlt⟩
    cases q₂ with
    | nil => simp at hlen
    | cons d₂ qs₂ =>
      have hlen' : qs₁.length = qs₂.length := Nat.succ.inj hlen
      have hd : d₁ ≤ d₂ := hle 0 (Nat.zero_lt_succ _)
      have hle_tail : ∀ j (hj : j < qs₁.length), qs₁[j] ≤ qs₂[j]'(hlen' ▸ hj) :=
        fun j hj ↦ hle (j + 1) (Nat.succ_lt_succ hj)
      have h1 : encodeRadixTuple B (d₁ :: qs₁) = d₁ + B * encodeRadixTuple B qs₁ := rfl
      have h2 : encodeRadixTuple B (d₂ :: qs₂) = d₂ + B * encodeRadixTuple B qs₂ := rfl
      rw [h1, h2]
      rcases i with _ | j
      · simp only [List.getElem_cons_zero] at hlt
        have htail := encodeRadixTuple_mono (B := B) hlen' hle_tail
        have hmul := Nat.mul_le_mul_left B htail
        omega
      · simp only [List.getElem_cons_succ] at hlt
        have hj : j < qs₁.length := Nat.lt_of_succ_lt_succ hi
        have hstrict := ih hlen' hle_tail ⟨j, hj, hlt⟩
        have hmul : B * (encodeRadixTuple B qs₁ + 1) ≤ B * encodeRadixTuple B qs₂ :=
          Nat.mul_le_mul_left B hstrict
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have _ := hB
        omega

/-! ### Exact dynamic programming table and solver -/

/-- Choose the longer of two candidate subsequences. -/
private def longerList (a b : List ℕ) : List ℕ :=
  if decide (a.length < b.length) then b else a

/-- Compute the dynamic-programming entry `table[r]` for prefix tuple `r`. -/
def lcsDPStepEntry (strings : List (List ℕ)) (N : ℕ) (table : List (List ℕ)) (r : ℕ) :
    List ℕ :=
  let B := lcsRadixBase strings
  let h := strings.length
  let p := decodeRadixTuple B h r
  let validPos : Bool :=
    decide (0 < h) &&
    (List.range h).all fun m ↦
      decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)
  if validPos then
    let c₀ := (strings.getD 0 []).getD (p.getD 0 0 - 1) 0
    let allMatch : Bool :=
      (List.range h).all fun m ↦ (strings.getD m []).getD (p.getD m 0 - 1) 0 == c₀
    let diagIdx := encodeRadixTupleCap N B (p.map (· - 1))
    let diagCand := if allMatch then table.getD diagIdx [] ++ [c₀] else []
    let dropCands := (List.range h).map fun m ↦
      table.getD (encodeRadixTupleCap N B (p.set m (p.getD m 0 - 1))) []
    let best0 := dropCands.foldl longerList diagCand
    if isSubseqBool best0 (strings.getD 0 []) then best0 else []
  else
    []

/-- One dynamic-programming transition appending `table[r]` for prefix tuple `r`. -/
def lcsDPStep (strings : List (List ℕ)) (N : ℕ) (table : List (List ℕ)) (r : ℕ) :
    List (List ℕ) :=
  table ++ [lcsDPStepEntry strings N table r]

/-- Exact multi-string DP table for `strings` over the first `N` mixed-radix prefix tuples. -/
def lcsDPTable (strings : List (List ℕ)) (N : ℕ) : List (List ℕ) :=
  (List.range N).foldl (lcsDPStep strings N) []

/-- Exact longest common subsequence of `strings` computed when `N ≥ (lcsRadixBase strings) ^ r`. -/
def longestCommonSubseqFuel (strings : List (List ℕ)) (N : ℕ) : List ℕ :=
  if strings.isEmpty then
    []
  else
    let B := lcsRadixBase strings
    (lcsDPTable strings N).getD (encodeRadixTupleCap N B (strings.map List.length)) []

private theorem getD_append_left_of_lt {α : Type*} {a b : List α} {i : ℕ} (d : α)
    (hi : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem getD_append_singleton_self {α : Type*} (a : List α) (x d : α) :
    (a ++ [x]).getD a.length d = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem getD_eq_default_of_le {α : Type*} (a : List α) {i : ℕ} (d : α)
    (hi : a.length ≤ i) : a.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem lcsDPTable_prefix (strings : List (List ℕ)) (N : ℕ) :
    ∀ {k m : ℕ}, k ≤ m →
      (List.range k).foldl (lcsDPStep strings N) [] <+:
        (List.range m).foldl (lcsDPStep strings N) [] := by
  intro k m hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact List.prefix_refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact List.prefix_refl _
    · refine (ih (Nat.lt_succ_iff.1 hlt)).trans ?_
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact List.prefix_append _ _

private theorem foldl_lcsDPStep_length (strings : List (List ℕ)) (N k : ℕ) :
    ((List.range k).foldl (lcsDPStep strings N) []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lcsDPStep]
    simp [ih]

private theorem lcsDPTable_getD_step (strings : List (List ℕ)) {N r : ℕ} (hr : r < N) :
    let sub := (List.range r).foldl (lcsDPStep strings N) []
    (lcsDPTable strings N).getD r [] = lcsDPStepEntry strings N sub r ∧
      ∀ q < r, sub.getD q [] = (lcsDPTable strings N).getD q [] := by
  intro sub
  have hpre1 : lcsDPStep strings N sub r <+: lcsDPTable strings N := by
    have := lcsDPTable_prefix strings N (k := r + 1) (m := N) hr
    simpa [lcsDPTable, List.range_succ] using this
  have hsub_len : sub.length = r := foldl_lcsDPStep_length strings N r
  have hstep_len : (lcsDPStep strings N sub r).length = r + 1 := by
    simp [lcsDPStep, hsub_len]
  obtain ⟨rest, hrest⟩ := hpre1
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [← hrest, getD_append_left_of_lt [] (by omega), lcsDPStep, ← hsub_len,
      getD_append_singleton_self]
  · rw [← hrest, lcsDPStep, List.append_assoc, getD_append_left_of_lt [] (by omega)]

private theorem sublist_of_append_singleton_sublist {α : Type*} {s t : List α} {a : α}
    (h : s ++ [a] <+ t ++ [a]) : s <+ t := by
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.1 h
  rcases List.sublist_singleton.1 hu₂ with rfl | rfl
  · simp only [List.append_nil] at hu
    subst hu
    exact (List.sublist_append_left s [a]).trans hu₁
  · have hu₁_eq : u₁ = s := (List.append_left_inj [a]).1 hu.symm
    subst hu₁_eq
    exact hu₁

private theorem sublist_of_append_singleton_ne {α : Type*} {s t : List α} {a b : α}
    (hne : a ≠ b) (h : s ++ [a] <+ t ++ [b]) : s ++ [a] <+ t := by
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.1 h
  rcases List.sublist_singleton.1 hu₂ with rfl | rfl
  · rw [List.append_nil] at hu
    subst hu
    exact hu₁
  · exfalso
    have hlast := congrArg List.getLast? hu
    simp [hne] at hlast

private theorem foldl_longerList_mem {init : List ℕ} {cands : List (List ℕ)} :
    cands.foldl longerList init = init ∨ cands.foldl longerList init ∈ cands := by
  induction cands generalizing init with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rcases ih (init := longerList init c) with heq | hmem
    · rw [heq]
      unfold longerList
      split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem c hmem)

private theorem length_le_foldl_longerList (init : List ℕ) (cands : List (List ℕ)) :
    init.length ≤ (cands.foldl longerList init).length ∧
      ∀ c ∈ cands, c.length ≤ (cands.foldl longerList init).length := by
  induction cands generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hinit, hcs⟩ := ih (longerList init c)
    have h1 : init.length ≤ (longerList init c).length := by
      unfold longerList
      by_cases hlt : init.length < c.length
      · simp [hlt]; omega
      · simp [hlt]
    have h2 : c.length ≤ (longerList init c).length := by
      unfold longerList
      by_cases hlt : init.length < c.length
      · simp [hlt]
      · simp [hlt]; omega
    refine ⟨h1.trans hinit, fun x hx ↦ ?_⟩
    rcases hx with rfl | hx
    · exact h2.trans hinit
    · exact hcs x hx

private theorem lcsDPTable_spec {strings : List (List ℕ)} (hne : strings ≠ []) {N : ℕ} :
    let B := lcsRadixBase strings
    let h := strings.length
    ∀ r < N, ∀ p : List ℕ,
      (hp_len : p.length = h) →
      (∀ m (hm : m < h), p[m]'(hp_len ▸ hm) ≤ strings[m].length) →
      encodeRadixTuple B p = r →
      (∀ m (hm : m < h),
        (lcsDPTable strings N).getD r [] <+ strings[m].take (p[m]'(hp_len ▸ hm))) ∧
      (∀ s : List ℕ,
        (∀ m (hm : m < h), s <+ strings[m].take (p[m]'(hp_len ▸ hm))) →
        s.length ≤ ((lcsDPTable strings N).getD r []).length) := by
  intro B h r
  have hB : 0 < B := lcsRadixBase_pos strings
  have hh : 0 < h := List.length_pos_iff.2 hne
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr p hp_len hp_le hp_enc
    have hp_lt_B : ∀ d ∈ p, d < B := by
      intro d hd
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
      have hm' : m < h := hp_len ▸ hm
      exact Nat.lt_of_le_of_lt (hp_le m hm') (length_lt_lcsRadixBase (List.getElem_mem hm'))
    have hdec : decodeRadixTuple B h r = p := by
      rw [← hp_enc, ← hp_len]
      exact decodeRadixTuple_encodeRadixTuple hp_lt_B
    obtain ⟨hstep_eq, hsub_eq⟩ := lcsDPTable_getD_step strings hr
    set sub := (List.range r).foldl (lcsDPStep strings N) []
    by_cases hall_pos : ∀ m (hm : m < h), 1 ≤ p[m]'(hp_len ▸ hm)
    · have hvalid : (decide (0 < h) &&
          (List.range h).all fun m ↦
            decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)) =
              true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨hh, fun m hm ↦ ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm),
          List.getElem?_eq_getElem hm, Option.getD_some]
        exact ⟨hall_pos m hm, hp_le m hm⟩
      let pDiag := p.map (· - 1)
      have hpDiag_len : pDiag.length = h := by simp [pDiag, hp_len]
      have hpDiag_le : ∀ m (hm : m < h), pDiag[m]'(hpDiag_len ▸ hm) ≤ strings[m].length := by
        intro m hm
        simp only [pDiag, List.getElem_map]
        exact (Nat.sub_le _ _).trans (hp_le m hm)
      have hpDiag_lt_r : encodeRadixTuple B pDiag < r := by
        rw [← hp_enc]
        refine encodeRadixTuple_lt_of_le_of_lt hB (by simp [pDiag])
          (fun i hi ↦ by simp [pDiag]) ⟨0, hpDiag_len ▸ hh, ?_⟩
        simp only [pDiag, List.getElem_map]
        have := hall_pos 0 hh
        omega
      have hpDiag_cap : encodeRadixTupleCap N B pDiag = encodeRadixTuple B pDiag :=
        encodeRadixTupleCap_eq_of_lt hB (hpDiag_lt_r.trans hr)
      let pDrop (m : ℕ) := p.set m (p.getD m 0 - 1)
      have hpDrop_spec : ∀ m (hm : m < h),
          (pDrop m).length = h ∧
          (∀ j (hj : j < h),
            (pDrop m)[j]'(by simp only [pDrop, List.length_set, hp_len]; exact hj) ≤
            strings[j].length) ∧
          encodeRadixTuple B (pDrop m) < r ∧
          encodeRadixTupleCap N B (pDrop m) = encodeRadixTuple B (pDrop m) := by
        intro m hm
        have hlen_m : (pDrop m).length = h := by simp [pDrop, hp_len]
        have hle_m : ∀ j (hj : j < h), (pDrop m)[j]'(hlen_m ▸ hj) ≤ strings[j].length := by
          intro j hj
          simp only [pDrop, List.getElem_set]
          split_ifs with hmj
          · subst hmj
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm),
              Option.getD_some]
            exact (Nat.sub_le _ _).trans (hp_le m hm)
          · exact hp_le j hj
        have hlt_m : encodeRadixTuple B (pDrop m) < r := by
          rw [← hp_enc]
          refine encodeRadixTuple_lt_of_le_of_lt hB (by simp [pDrop])
            (fun j hj ↦ ?_) ⟨m, by simp only [pDrop, List.length_set, hp_len]; exact hm, ?_⟩
          · simp only [pDrop, List.getElem_set]
            split_ifs with hmj
            · subst hmj
              have hmp : m < p.length := by simpa [pDrop] using hj
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmp]
            · exact le_rfl
          · simp only [pDrop, List.getElem_set_self, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (hp_len ▸ hm), Option.getD_some]
            have := hall_pos m hm
            omega
        exact ⟨hlen_m, hle_m, hlt_m, encodeRadixTupleCap_eq_of_lt hB (hlt_m.trans hr)⟩
      let c₀ := (strings.getD 0 []).getD (p.getD 0 0 - 1) 0
      let allMatch : Bool :=
        (List.range h).all fun m ↦ (strings.getD m []).getD (p.getD m 0 - 1) 0 == c₀
      let diagIdx := encodeRadixTupleCap N B pDiag
      let diagCand := if allMatch then sub.getD diagIdx [] ++ [c₀] else []
      let dropCands := (List.range h).map fun m ↦ sub.getD (encodeRadixTupleCap N B (pDrop m)) []
      let best0 := dropCands.foldl longerList diagCand
      let best := if isSubseqBool best0 (strings.getD 0 []) then best0 else []
      have hentry : (lcsDPTable strings N).getD r [] = best := by
        rw [hstep_eq]
        unfold lcsDPStepEntry
        simp only [B, h, hdec, hvalid, ↓reduceIte, c₀, allMatch, diagIdx, pDiag, diagCand,
          dropCands, pDrop, best0, best]
      have hdiag_sub : ∀ m (hm : m < h), diagCand <+ strings[m].take (p[m]'(hp_len ▸ hm)) := by
        intro m hm
        dsimp only [diagCand, diagIdx]
        split_ifs with hmatch
        · simp only [allMatch, List.all_eq_true, List.mem_range, beq_iff_eq] at hmatch
          have rDiag := hpDiag_lt_r
          have hsub_diag := hsub_eq _ rDiag
          rw [hpDiag_cap, hsub_diag]
          obtain ⟨hih_sub, -⟩ := ih _ rDiag (rDiag.trans hr) pDiag hpDiag_len hpDiag_le rfl
          have h1 := hih_sub m hm
          simp only [pDiag, List.getElem_map] at h1
          have hpm_pos := hall_pos m hm
          have hpm_le := hp_le m hm
          have hlt_str : p[m]'(hp_len ▸ hm) - 1 < strings[m].length := by omega
          have htake : strings[m].take (p[m]'(hp_len ▸ hm)) =
              strings[m].take (p[m]'(hp_len ▸ hm) - 1) ++ [strings[m][p[m]'(hp_len ▸ hm) - 1]] := by
            have heq_succ : p[m]'(hp_len ▸ hm) - 1 + 1 = p[m]'(hp_len ▸ hm) := by omega
            have htake' := List.take_succ_eq_append_getElem hlt_str
            rwa [heq_succ] at htake'
          have hcm : strings[m][p[m]'(hp_len ▸ hm) - 1] = c₀ := by
            have hm_eq := hmatch m hm
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
              List.getElem?_eq_getElem (hp_len ▸ hm), List.getElem?_eq_getElem hlt_str] using hm_eq
          rw [htake, hcm]
          exact h1.append_right [c₀]
        · exact List.nil_sublist _
      have hdrop_sub : ∀ k (hk : k < h) m (hm : m < h),
          sub.getD (encodeRadixTupleCap N B (pDrop k)) [] <+
            strings[m].take (p[m]'(hp_len ▸ hm)) := by
        intro k hk m hm
        obtain ⟨hlen_k, hle_k, hlt_k, hcap_k⟩ := hpDrop_spec k hk
        rw [hcap_k, hsub_eq _ hlt_k]
        obtain ⟨hih_sub, -⟩ := ih _ hlt_k (hlt_k.trans hr) (pDrop k) hlen_k hle_k rfl
        have h1 := hih_sub m hm
        have hpget : (pDrop k)[m]'(hlen_k ▸ hm) =
            if k = m then p.getD k 0 - 1 else p[m]'(hp_len ▸ hm) := by
          simp [pDrop, List.getElem_set]
        rw [hpget] at h1
        split_ifs at h1 with hkm
        · subst hkm
          have hpk : p.getD k 0 = p[k]'(hp_len ▸ hk) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hk)]
          rw [hpk] at h1
          exact h1.trans (List.take_sublist_take_left (Nat.sub_le _ _))
        · exact h1
      have hbest0_sub : ∀ m (hm : m < h), best0 <+ strings[m].take (p[m]'(hp_len ▸ hm)) := by
        intro m hm
        rcases foldl_longerList_mem (init := diagCand) (cands := dropCands) with heq | hmem
        · dsimp only [best0]; rw [heq]; exact hdiag_sub m hm
        · dsimp only [best0]
          obtain ⟨k, hk, hcand_eq⟩ := List.mem_map.1 hmem
          rw [← hcand_eq]
          exact hdrop_sub k (List.mem_range.1 hk) m hm
      have hbest_eq : best = best0 := by
        have h0 : best0 <+ strings[0] :=
          (hbest0_sub 0 hh).trans (List.take_sublist _ _)
        have h0' : best0 <+ strings.getD 0 [] := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh] using h0
        have hbool := (isSubseqBool_eq_true_iff best0 (strings.getD 0 [])).2 h0'
        dsimp only [best]
        rw [hbool]
        rfl
      rw [hentry, hbest_eq]
      refine ⟨hbest0_sub, fun s hs ↦ ?_⟩
      obtain ⟨hle_diag, hle_drops⟩ := length_le_foldl_longerList diagCand dropCands
      induction s using List.reverseRecOn with
      | nil => simp
      | append_singleton s' last _ =>
        by_cases hall_last : ∀ m (hm : m < h),
            strings[m][p[m]'(hp_len ▸ hm) - 1]'(by
              have := hall_pos m hm; have := hp_le m hm; omega) = last
        · have hc₀_eq : c₀ = last := by
            have h0_lt : p[0]'(hp_len ▸ hh) - 1 < strings[0].length := by
              have := hall_pos 0 hh; have := hp_le 0 hh; omega
            simpa [c₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh,
              List.getElem?_eq_getElem (hp_len ▸ hh), List.getElem?_eq_getElem h0_lt] using
              hall_last 0 hh
          have hmatch : allMatch = true := by
            simp only [allMatch, List.all_eq_true, List.mem_range, beq_iff_eq]
            intro m hm
            have hm_lt : p[m]'(hp_len ▸ hm) - 1 < strings[m].length := by
              have := hall_pos m hm; have := hp_le m hm; omega
            rw [hc₀_eq]
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
              List.getElem?_eq_getElem (hp_len ▸ hm), List.getElem?_eq_getElem hm_lt] using
              hall_last m hm
          have hs'_sub : ∀ m (hm : m < h), s' <+ strings[m].take (pDiag[m]'(hpDiag_len ▸ hm)) := by
            intro m hm
            have hsm := hs m hm
            have hm_lt : p[m]'(hp_len ▸ hm) - 1 < strings[m].length := by
              have := hall_pos m hm; have := hp_le m hm; omega
            have heq_succ : p[m]'(hp_len ▸ hm) - 1 + 1 = p[m]'(hp_len ▸ hm) := by
              have := hall_pos m hm; omega
            have htake' := List.take_succ_eq_append_getElem hm_lt
            rw [heq_succ] at htake'
            rw [htake', hall_last m hm] at hsm
            simpa [pDiag] using sublist_of_append_singleton_sublist hsm
          obtain ⟨-, hih_opt⟩ := ih _ hpDiag_lt_r (hpDiag_lt_r.trans hr)
            pDiag hpDiag_len hpDiag_le rfl
          have hs'_le := hih_opt s' hs'_sub
          have hdiag_len : diagCand.length =
              ((lcsDPTable strings N).getD (encodeRadixTuple B pDiag) []).length + 1 := by
            simp only [diagCand, diagIdx, hmatch, ↓reduceIte]
            rw [hpDiag_cap, hsub_eq _ hpDiag_lt_r, List.length_append, List.length_singleton]
          calc (s' ++ [last]).length = s'.length + 1 := by simp
            _ ≤ diagCand.length := by omega
            _ ≤ best0.length := hle_diag
        · simp only [not_forall] at hall_last
          obtain ⟨m₀, hm₀, hne_last⟩ := hall_last
          obtain ⟨hlen_m₀, hle_m₀, hlt_m₀, hcap_m₀⟩ := hpDrop_spec m₀ hm₀
          have hs_drop : ∀ m (hm : m < h),
              s' ++ [last] <+ strings[m].take ((pDrop m₀)[m]'(hlen_m₀ ▸ hm)) := by
            intro m hm
            simp only [pDrop, List.getElem_set]
            split_ifs with hmm₀
            · subst hmm₀
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm₀),
                Option.getD_some]
              have hsm₀ := hs m₀ hm₀
              have hm₀_lt : p[m₀]'(hp_len ▸ hm₀) - 1 < strings[m₀].length := by
                have := hall_pos m₀ hm₀; have := hp_le m₀ hm₀; omega
              have heq_succ : p[m₀]'(hp_len ▸ hm₀) - 1 + 1 = p[m₀]'(hp_len ▸ hm₀) := by
                have := hall_pos m₀ hm₀; omega
              have htake' := List.take_succ_eq_append_getElem hm₀_lt
              rw [heq_succ] at htake'
              rw [htake'] at hsm₀
              exact sublist_of_append_singleton_ne (Ne.symm hne_last) hsm₀
            · exact hs m hm
          obtain ⟨-, hih_opt⟩ := ih _ hlt_m₀ (hlt_m₀.trans hr) (pDrop m₀) hlen_m₀ hle_m₀ rfl
          have hs_le := hih_opt (s' ++ [last]) hs_drop
          have hmem_cand : sub.getD (encodeRadixTupleCap N B (pDrop m₀)) [] ∈ dropCands :=
            List.mem_map.2 ⟨m₀, List.mem_range.2 hm₀, rfl⟩
          have hcand_le := hle_drops _ hmem_cand
          rw [hcap_m₀, hsub_eq _ hlt_m₀] at hcand_le
          exact hs_le.trans hcand_le
    · simp only [not_forall, not_le] at hall_pos
      obtain ⟨m₀, hm₀, hm₀_lt⟩ := hall_pos
      have hm₀_zero : p[m₀]'(hp_len ▸ hm₀) = 0 := by omega
      have hvalid_f : (decide (0 < h) &&
          (List.range h).all fun m ↦
            decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (strings.getD m []).length)) =
          false := by
        rw [Bool.and_eq_false_iff]
        refine Or.inr (List.all_eq_false.2 ⟨m₀, List.mem_range.2 hm₀, ?_⟩)
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp_len ▸ hm₀), hm₀_zero]
      have hentry_nil : (lcsDPTable strings N).getD r [] = [] := by
        rw [hstep_eq]
        unfold lcsDPStepEntry
        simp only [B, h, hdec, hvalid_f, Bool.false_eq_true, ↓reduceIte]
      rw [hentry_nil]
      refine ⟨fun _ _ ↦ List.nil_sublist _, fun s hs ↦ ?_⟩
      have hs0 := hs m₀ hm₀
      rw [hm₀_zero, List.take_zero, List.sublist_nil] at hs0
      simp [hs0]

/-- **Soundness of `longestCommonSubseqFuel`**: when `strings ≠ []` and
`N ≥ (lcsRadixBase strings) ^ strings.length`, `longestCommonSubseqFuel strings N` is a common
subsequence of every string in `strings`. -/
theorem longestCommonSubseqFuel_sublist {strings : List (List ℕ)} (hne : strings ≠ []) {N : ℕ}
    (hN : lcsRadixBase strings ^ strings.length ≤ N) {t : List ℕ} (ht : t ∈ strings) :
    longestCommonSubseqFuel strings N <+ t := by
  let B := lcsRadixBase strings
  let p := strings.map List.length
  have hB : 0 < B := lcsRadixBase_pos strings
  have hp_lt : ∀ d ∈ p, d < B := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
    exact length_lt_lcsRadixBase hu
  have hr_lt : encodeRadixTuple B p < N :=
    (encodeRadixTuple_lt_pow hB hp_lt).trans_le (by simpa [p] using hN)
  have hcap := encodeRadixTupleCap_eq_of_lt hB hr_lt
  obtain ⟨hsub, -⟩ := lcsDPTable_spec hne (encodeRadixTuple B p) hr_lt p
    (by simp [p]) (fun m hm ↦ by simp [p]) rfl
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
  have h1 := hsub m hm
  simp only [p, List.getElem_map, List.take_length] at h1
  have hemp : strings.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
  simpa [longestCommonSubseqFuel, hemp, B, p, hcap] using h1

/-- **Optimality of `longestCommonSubseqFuel`**: when `strings ≠ []` and
`N ≥ (lcsRadixBase strings) ^ strings.length`, every common subsequence `s` of `strings` has length
at most `(longestCommonSubseqFuel strings N).length`. -/
theorem length_le_longestCommonSubseqFuel {strings : List (List ℕ)} (hne : strings ≠ []) {N : ℕ}
    (hN : lcsRadixBase strings ^ strings.length ≤ N) {s : List ℕ}
    (hs : ∀ t ∈ strings, s <+ t) :
    s.length ≤ (longestCommonSubseqFuel strings N).length := by
  let B := lcsRadixBase strings
  let p := strings.map List.length
  have hB : 0 < B := lcsRadixBase_pos strings
  have hp_lt : ∀ d ∈ p, d < B := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
    exact length_lt_lcsRadixBase hu
  have hr_lt : encodeRadixTuple B p < N :=
    (encodeRadixTuple_lt_pow hB hp_lt).trans_le (by simpa [p] using hN)
  have hcap := encodeRadixTupleCap_eq_of_lt hB hr_lt
  obtain ⟨-, hopt⟩ := lcsDPTable_spec hne (encodeRadixTuple B p) hr_lt p
    (by simp [p]) (fun m hm ↦ by simp [p]) rfl
  have hemp : strings.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
  simpa [longestCommonSubseqFuel, hemp, B, p, hcap] using
    hopt s fun m hm ↦ by simpa [p] using hs strings[m] (List.getElem_mem hm)

/-! ### Polynomial-time certificate in `(strings, unary N)` and `XP` membership -/

/-- `lcsRadixBase` is computable in polynomial time with unary output. -/
@[fun_prop]
theorem computableInPolyTime_lcsRadixBase :
    ComputableInPolyTime lcsRadixBase encStringList encUnary := by
  have hmap : ComputableInPolyTime (fun strings : List (List ℕ) ↦ strings.map List.length)
      encStringList (encList encUnary) := by
    polytime
  have hfold : ComputableInPolyTime
      (fun strings : List (List ℕ) ↦ (strings.map List.length).foldl max 0)
      encStringList encUnary := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary) (encB := encUnary) (encP := encBool)
      (par := fun _ ↦ false)
      (list := fun strings : List (List ℕ) ↦ strings.map List.length)
      (init := fun _ ↦ 0)
      (step := fun _ a b ↦ max a b)
      (growth := fun strings ↦ (encStringList strings).length)
      (ComputableInPolyTime.const false)
      hmap
      (ComputableInPolyTime.const 0)
      (by polytime)
      PolyBounded.self
      fun strings state value hval ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hval
    have ht_len : t.length ≤ (encList encNat t).length :=
      SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) t
    have ht_in : (encList encNat t).length ≤ (encStringList strings).length :=
      length_encList_le_encStringList ht
    have := ht_len.trans ht_in
    omega
  exact ComputableInPolyTime.unary_add' hfold (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_decodeRadixTuple :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ decodeRadixTuple q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦
        (List.range q.1.2).foldl
          (fun st (_ : ℕ) ↦ (st.1 / q.1.1, st.2 ++ [min q.1.1 (st.1 % q.1.1)]))
          (q.2, ([] : List ℕ)))
      encQ (encPair encUnary (encList encUnary)) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary)
      (encB := encPair encUnary (encList encUnary)) (encP := encUnary)
      (par := fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
      (list := fun q : (ℕ × ℕ) × ℕ ↦ List.range q.1.2)
      (init := fun q : (ℕ × ℕ) × ℕ ↦ (q.2, ([] : List ℕ)))
      (step := fun B (st : ℕ × List ℕ) (_ : ℕ) ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)]))
      (growth := fun q ↦ 2 * (encQ q).length + 4)
      (by fun_prop)
      (by fun_prop)
      (by fun_prop)
      (by polytime)
      (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 4))
      fun q st _ _ ↦ ?_
    simp only [length_encPair, encUnary_apply, List.length_replicate, encList_append,
      List.length_append, encList_cons, encList_nil, List.append_nil, length_frame]
    have hdiv : st.1 / q.1.1 ≤ st.1 := Nat.div_le_self _ _
    have hmin : min q.1.1 (st.1 % q.1.1) ≤ q.1.1 := Nat.min_le_left _ _
    have hB_le : q.1.1 ≤ (encQ q).length := by
      have h1 : (encUnary q.1.1).length ≤ (encPair encUnary encUnary q.1).length :=
        length_le_encPair_left encUnary encUnary q.1
      have h2 : (encPair encUnary encUnary q.1).length ≤ (encQ q).length :=
        length_le_encPair_left (encPair encUnary encUnary) encUnary q
      simpa using h1.trans h2
    omega
  exact (ComputableInPolyTime.snd _ _).comp hfold

private theorem computableInPolyTime_encodeRadixTupleCap :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ ↦ encodeRadixTupleCap q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary := by
  let encQ := encPair (encPair encUnary encUnary) (encList encUnary)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encPair encUnary encUnary)
    (par := Prod.fst)
    (list := fun q : (ℕ × ℕ) × List ℕ ↦ q.2.reverse)
    (init := fun _ ↦ 0)
    (step := fun (NB : ℕ × ℕ) acc d ↦ min NB.1 (acc * NB.2 + d))
    (growth := fun q ↦ (encQ q).length)
    (ComputableInPolyTime.fst _ _)
    (by polytime)
    (ComputableInPolyTime.const 0)
    (by polytime)
    PolyBounded.self
    fun q state d _ ↦ ?_
  simp only [encUnary_apply, List.length_replicate]
  have hmin : min q.1.1 (state * q.1.2 + d) ≤ q.1.1 := Nat.min_le_left _ _
  have hN_le : q.1.1 ≤ (encQ q).length := by
    have h1 : (encUnary q.1.1).length ≤ (encPair encUnary encUnary q.1).length :=
      length_le_encPair_left encUnary encUnary q.1
    have h2 : (encPair encUnary encUnary q.1).length ≤ (encQ q).length :=
      length_le_encPair_left (encPair encUnary encUnary) (encList encUnary) q
    simpa using h1.trans h2
  omega

private theorem computableInPolyTime_longerList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ longerList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  unfold longerList
  polytime

/-- `longestCommonSubseqFuel` is computable in polynomial time given `(strings, unary N)`. -/
@[fun_prop]
theorem computableInPolyTime_longestCommonSubseqFuel :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ longestCommonSubseqFuel p.1 p.2)
      (encPair encStringList encUnary) (encList encNat) := by
  let encIn := encPair encStringList encUnary
  let encStepIn := encPair (encPair encIn encStringList) encUnary
  have hentry : ComputableInPolyTime
      (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
        lcsDPStepEntry x.1.1.1 x.1.1.2 x.1.2 x.2)
      encStepIn (encList encNat) := by
    have hstrs : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ x.1.1.1) encStepIn encStringList := by
      fun_prop
    have hN : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ x.1.1.2) encStepIn encUnary := by
      fun_prop
    have htab : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ x.1.2) encStepIn encStringList := by
      fun_prop
    have hr : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ x.2) encStepIn encUnary := by
      fun_prop
    have hB : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ lcsRadixBase x.1.1.1)
        encStepIn encUnary :=
      computableInPolyTime_lcsRadixBase.comp hstrs
    have hh : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ x.1.1.1.length)
        encStepIn encUnary := by fun_prop
    have hp : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2)
        encStepIn (encList encUnary) :=
      computableInPolyTime_decodeRadixTuple.comp ((hB.prod hh).prod hr)
    have hvalid : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
          decide (0 < x.1.1.1.length) &&
          (List.range x.1.1.1.length).all fun m ↦
            decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (x.1.1.1.getD m []).length))
        encStepIn encBool := by
      have hpos : ComputableInPolyTime
          (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ decide (0 < x.1.1.1.length))
          encStepIn encBool := by polytime
      have hall : ComputableInPolyTime
          (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
            (List.range x.1.1.1.length).all fun m ↦
              let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
              decide (1 ≤ p.getD m 0) && decide (p.getD m 0 ≤ (x.1.1.1.getD m []).length))
          encStepIn encBool := by
        refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
        have hpm := ComputableInPolyTime.listGetDWithInput (encA := encUnary)
          (hp.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) 0
        have hsm := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
          (hstrs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) []
        have hsmlen : ComputableInPolyTime
            (fun y : (((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦
              (y.1.1.1.1.getD y.2 []).length)
            (encPair encStepIn encUnary) encUnary :=
          (ComputableInPolyTime.length_list encNat).comp hsm
        dsimp only [Function.comp_def] at hpm hsm hsmlen
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hpm)
          (ComputableInPolyTime.unary_le' hpm hsmlen)
      exact ComputableInPolyTime.bool_and' hpos hall
    have hs0 := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
      hstrs (ComputableInPolyTime.const 0) []
    have hp0 := ComputableInPolyTime.listGetDWithInput (encA := encUnary)
      hp (ComputableInPolyTime.const 0) 0
    have hc0 := ComputableInPolyTime.listGetDWithInput (encA := encNat) hs0
      (ComputableInPolyTime.unary_sub' hp0 (ComputableInPolyTime.const 1)) 0
    have hallMatch : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
          let c₀ := (x.1.1.1.getD 0 []).getD (p.getD 0 0 - 1) 0
          (List.range x.1.1.1.length).all fun m ↦
            (x.1.1.1.getD m []).getD (p.getD m 0 - 1) 0 == c₀)
        encStepIn encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hpm := ComputableInPolyTime.listGetDWithInput (encA := encUnary)
        (hp.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) 0
      have hsm := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
        (hstrs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) []
      have hchar := ComputableInPolyTime.listGetDWithInput (encA := encNat) hsm
        (ComputableInPolyTime.unary_sub' hpm (ComputableInPolyTime.const 1)) 0
      have hc0_y := hc0.comp (ComputableInPolyTime.fst encStepIn encUnary)
      dsimp only [Function.comp_def] at hchar hc0_y
      exact (ComputableInPolyTime.decide_eq' hchar hc0_y).of_enc_eq fun _ ↦ by
        simp [Bool.beq_eq_decide_eq]
    have hpDiag : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          (decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2).map (· - 1))
        encStepIn (encList encUnary) := by
      polytime
    have hdiagIdx := computableInPolyTime_encodeRadixTupleCap.comp ((hN.prod hB).prod hpDiag)
    have hdiagLookup := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
      htab hdiagIdx []
    have hdiagCand : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
          let c₀ := (x.1.1.1.getD 0 []).getD (p.getD 0 0 - 1) 0
          let allMatch := (List.range x.1.1.1.length).all fun m ↦
            (x.1.1.1.getD m []).getD (p.getD m 0 - 1) 0 == c₀
          let diagIdx := encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1) (p.map (· - 1))
          if allMatch then x.1.2.getD diagIdx [] ++ [c₀] else [])
        encStepIn (encList encNat) := by
      have happ : ComputableInPolyTime
          (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
            x.1.2.getD (encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
              ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2).map (· - 1))) [] ++
            [(x.1.1.1.getD 0 []).getD
              ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2).getD 0 0 - 1) 0])
          encStepIn (encList encNat) := by
        dsimp only [Function.comp_def] at hdiagLookup hc0
        polytime
      exact hallMatch.ite happ (ComputableInPolyTime.const [])
    have hdropCands : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
          (List.range x.1.1.1.length).map fun m ↦
            x.1.2.getD (encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
              (p.set m (p.getD m 0 - 1))) [])
        encStepIn encStringList := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      let encY := encPair encStepIn encUnary
      have hpY := hp.comp (ComputableInPolyTime.fst encStepIn encUnary)
      have hmY := ComputableInPolyTime.snd encStepIn encUnary
      have hpm := ComputableInPolyTime.listGetDWithInput (encA := encUnary) hpY hmY 0
      have hset : ComputableInPolyTime
          (fun y : (((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦
            let p := decodeRadixTuple (lcsRadixBase y.1.1.1.1) y.1.1.1.1.length y.1.2
            p.set y.2 (p.getD y.2 0 - 1))
          encY (encList encUnary) := by
        have hset_eq : (fun y : (((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦
            let p := decodeRadixTuple (lcsRadixBase y.1.1.1.1) y.1.1.1.1.length y.1.2
            p.set y.2 (p.getD y.2 0 - 1)) =
          fun y ↦
            let p := decodeRadixTuple (lcsRadixBase y.1.1.1.1) y.1.1.1.1.length y.1.2
            if decide (y.2 < p.length) then
              p.take y.2 ++ [p.getD y.2 0 - 1] ++ p.drop (y.2 + 1)
            else p := by
          funext y
          dsimp only
          set p := decodeRadixTuple (lcsRadixBase y.1.1.1.1) y.1.1.1.1.length y.1.2
          rw [List.set_eq_take_append_cons_drop]
          by_cases hlt : y.2 < p.length
          · simp [hlt, List.append_assoc]
          · simp [hlt]
        rw [hset_eq]
        dsimp only [Function.comp_def] at hpY hpm
        polytime
      have hidx := computableInPolyTime_encodeRadixTupleCap.comp
        (((hN.comp (ComputableInPolyTime.fst _ _)).prod
          (hB.comp (ComputableInPolyTime.fst _ _))).prod hset)
      exact ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
        (htab.comp (ComputableInPolyTime.fst _ _)) hidx []
    have hbest0 : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
          let c₀ := (x.1.1.1.getD 0 []).getD (p.getD 0 0 - 1) 0
          let allMatch := (List.range x.1.1.1.length).all fun m ↦
            (x.1.1.1.getD m []).getD (p.getD m 0 - 1) 0 == c₀
          let diagIdx := encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1) (p.map (· - 1))
          let diagCand := if allMatch then x.1.2.getD diagIdx [] ++ [c₀] else []
          let dropCands := (List.range x.1.1.1.length).map fun m ↦
            x.1.2.getD (encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
              (p.set m (p.getD m 0 - 1))) []
          dropCands.foldl longerList diagCand)
        encStepIn (encList encNat) := by
      refine ComputableInPolyTime.foldlWith_of_bounded_growth
        (encA := encList encNat) (encL := encStringList)
        (encB := encList encNat) (encP := encBool)
        (par := fun _ ↦ false)
        (list := _)
        (init := _)
        (step := fun _ acc cand ↦ longerList acc cand)
        (growth := fun x ↦ (encStepIn x).length)
        (ComputableInPolyTime.const false)
        hdropCands
        hdiagCand
        (computableInPolyTime_longerList.comp
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _)))
        PolyBounded.self
        fun x state cand hcand ↦ ?_
      unfold longerList
      split_ifs with hlt
      · simp only [List.mem_map, List.mem_range] at hcand
        obtain ⟨m, -, rfl⟩ := hcand
        set idx := encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
          ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2).set m
            ((decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2).getD m 0 - 1))
        by_cases hidx_lt : idx < x.1.2.length
        · have hmem_tab : x.1.2.getD idx [] ∈ x.1.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            exact List.getElem_mem hidx_lt
          have h1 := length_encList_le_encStringList hmem_tab
          have h2 : (encStringList x.1.2).length ≤ (encPair encIn encStringList x.1).length :=
            length_le_encPair_right _ _ _
          have h3 : (encPair encIn encStringList x.1).length ≤ (encStepIn x).length :=
            length_le_encPair_left _ _ _
          have := h1.trans (h2.trans h3)
          omega
        · rw [getD_eq_default_of_le _ [] (by omega)]
          simp
      · omega
    have hbest : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
          let p := decodeRadixTuple (lcsRadixBase x.1.1.1) x.1.1.1.length x.2
          let c₀ := (x.1.1.1.getD 0 []).getD (p.getD 0 0 - 1) 0
          let allMatch := (List.range x.1.1.1.length).all fun m ↦
            (x.1.1.1.getD m []).getD (p.getD m 0 - 1) 0 == c₀
          let diagIdx := encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1) (p.map (· - 1))
          let diagCand := if allMatch then x.1.2.getD diagIdx [] ++ [c₀] else []
          let dropCands := (List.range x.1.1.1.length).map fun m ↦
            x.1.2.getD (encodeRadixTupleCap x.1.1.2 (lcsRadixBase x.1.1.1)
              (p.set m (p.getD m 0 - 1))) []
          let best0 := dropCands.foldl longerList diagCand
          if isSubseqBool best0 (x.1.1.1.getD 0 []) then best0 else [])
        encStepIn (encList encNat) :=
      (computableInPolyTime_isSubseqBool hbest0 hs0).ite hbest0 (ComputableInPolyTime.const [])
    exact hvalid.ite hbest (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime
      (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
        lcsDPStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      encStepIn encStringList := by
    have htab : ComputableInPolyTime
        (fun x : ((List (List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦ x.1.2) encStepIn encStringList := by
      fun_prop
    unfold lcsDPStep
    polytime
  have htable : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ lcsDPTable p.1 p.2)
      encIn encStringList := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary) (encB := encStringList) (encP := encIn)
      (par := id)
      (list := fun p : List (List ℕ) × ℕ ↦ List.range p.2)
      (init := fun _ ↦ ([] : List (List ℕ)))
      (step := fun (p : List (List ℕ) × ℕ) table r ↦ lcsDPStep p.1 p.2 table r)
      (growth := fun p ↦ 2 * (encIn p).length + 4)
      ComputableInPolyTime.id'
      (by fun_prop)
      (ComputableInPolyTime.const [])
      hstep
      (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 4))
      fun p table r _ ↦ ?_
    dsimp only [id_eq]
    change (encList (encList encNat) (lcsDPStep p.1 p.2 table r)).length ≤
      (encList (encList encNat) table).length + (2 * (encIn p).length + 4)
    rw [lcsDPStep, encList_append, List.length_append, encList_cons, encList_nil,
      List.append_nil, length_frame]
    have hentry_sub : lcsDPStepEntry p.1 p.2 table r <+ p.1.getD 0 [] := by
      have hguard : ∀ b s : List ℕ, (if isSubseqBool b s then b else []) <+ s := by
        intro b s
        by_cases hb : isSubseqBool b s = true
        · simp only [hb, ↓reduceIte]
          exact (isSubseqBool_eq_true_iff b s).1 hb
        · simp [hb]
      unfold lcsDPStepEntry
      dsimp only
      split
      · exact hguard _ _
      · exact List.nil_sublist _
    have h1 := length_encList_sublist encNat hentry_sub
    have h2 : (encList encNat (p.1.getD 0 [])).length ≤ (encList (encList encNat) p.1).length := by
      rcases hp1 : p.1 with _ | ⟨t₀, ts⟩
      · simp
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          encList_cons, List.length_append, length_frame]
        omega
    have h3 : (encStringList p.1).length ≤ (encIn p).length :=
      length_le_encPair_left _ _ _
    have := h1.trans (h2.trans h3)
    omega
  have hemp : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ p.1.isEmpty) encIn encBool := by
    have heq : (fun p : List (List ℕ) × ℕ ↦ p.1.isEmpty) =
        fun p ↦ decide (p.1.length = 0) := by
      funext p
      cases p.1 <;> rfl
    rw [heq]
    polytime
  have hgoalIdx : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ ↦
        encodeRadixTupleCap p.2 (lcsRadixBase p.1) (p.1.map List.length))
      encIn encUnary := by
    have hN : ComputableInPolyTime Prod.snd encIn encUnary := by fun_prop
    have hB : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ lcsRadixBase p.1)
        encIn encUnary := computableInPolyTime_lcsRadixBase.comp (by fun_prop)
    have hmap : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ p.1.map List.length)
        encIn (encList encUnary) := by polytime
    exact computableInPolyTime_encodeRadixTupleCap.comp ((hN.prod hB).prod hmap)
  have hlookup := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
    htable hgoalIdx []
  exact hemp.ite (ComputableInPolyTime.const []) hlookup

/-- **`LongestCommonSubsequence ∈ XP`** when parameterized by the number of strings
`strings.length`. -/
theorem LongestCommonSubsequence_mem_XP :
    LongestCommonSubsequence ∈ XP encLCSInstance (fun x ↦ x.strings.length) := by
  let searchBits (x : LCSInstance) : ℕ :=
    x.strings.length * (lcsRadixBase x.strings).size
  let decidePadded (p : LCSInstance × ℕ) : Bool :=
    p.1.strings.isEmpty ||
      decide (p.1.targetLen ≤ (longestCommonSubseqFuel p.1.strings p.2).length)
  have hf : ComputableInPolyTime decidePadded (encPair encLCSInstance encUnary) encBool := by
    let encP := encPair encLCSInstance encUnary
    have hstrs : ComputableInPolyTime (fun p : LCSInstance × ℕ ↦ p.1.strings)
        encP encStringList := by fun_prop
    have htgt : ComputableInPolyTime (fun p : LCSInstance × ℕ ↦ p.1.targetLen)
        encP encNat := by fun_prop
    have hN : ComputableInPolyTime Prod.snd encP encUnary := by fun_prop
    have hemp : ComputableInPolyTime (fun p : LCSInstance × ℕ ↦ p.1.strings.isEmpty)
        encP encBool := by
      have heq : (fun p : LCSInstance × ℕ ↦ p.1.strings.isEmpty) =
          fun p ↦ decide (p.1.strings.length = 0) := by
        funext p
        cases p.1.strings <;> rfl
      rw [heq]
      polytime
    have hlcs := computableInPolyTime_longestCommonSubseqFuel.comp (hstrs.prod hN)
    have hlen_bin : ComputableInPolyTime
        (fun p : LCSInstance × ℕ ↦ (longestCommonSubseqFuel p.1.strings p.2).length)
        encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hle : ComputableInPolyTime
        (fun p : LCSInstance × ℕ ↦
          decide (p.1.targetLen ≤ (longestCommonSubseqFuel p.1.strings p.2).length))
        encP encBool := by
      have heq : (fun p : LCSInstance × ℕ ↦
          decide (p.1.targetLen ≤ (longestCommonSubseqFuel p.1.strings p.2).length)) =
          fun p ↦ !decide ((longestCommonSubseqFuel p.1.strings p.2).length < p.1.targetLen) := by
        funext p
        by_cases h : (longestCommonSubseqFuel p.1.strings p.2).length < p.1.targetLen
        · have hle' : ¬p.1.targetLen ≤ (longestCommonSubseqFuel p.1.strings p.2).length := by omega
          simp [h, hle']
        · have hle' : p.1.targetLen ≤ (longestCommonSubseqFuel p.1.strings p.2).length := by omega
          simp [h, hle']
      rw [heq]
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hlen_bin htgt)
    exact ComputableInPolyTime.bool_or' hemp hle
  have hν : ComputableInPolyTime searchBits encLCSInstance encUnary := by
    have hr : ComputableInPolyTime (fun x : LCSInstance ↦ x.strings.length)
        encLCSInstance encUnary := by fun_prop
    have hB : ComputableInPolyTime (fun x : LCSInstance ↦ lcsRadixBase x.strings)
        encLCSInstance encUnary :=
      computableInPolyTime_lcsRadixBase.comp (by fun_prop)
    have hsize := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hB)
    exact ComputableInPolyTime.unary_mul' hr hsize
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  have hbound (x : LCSInstance) :
      C * 2 ^ (D * searchBits x) * ((encLCSInstance x).length + 1) ^ D ≤
        C * 2 ^ (D * x.strings.length) *
          ((encLCSInstance x).length + 1) ^ (D * x.strings.length + D) := by
    set L := (encLCSInstance x).length
    set B := lcsRadixBase x.strings
    have hB_pos : 0 < B := lcsRadixBase_pos x.strings
    have hB_le : B ≤ L + 1 := by
      have hpair : (encStringList x.strings).length ≤ L := by
        simpa only [L, encLCSInstance_apply] using
          length_le_encPair_left encStringList encNat (x.strings, x.targetLen)
      have hmax : (x.strings.map List.length).foldl max 0 ≤ (encStringList x.strings).length := by
        refine foldl_max_le (Nat.zero_le _) fun len hlen ↦ ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hlen
        have h1 : t.length ≤ (encList encNat t).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) t
        exact h1.trans (length_encList_le_encStringList ht)
      have : B = (x.strings.map List.length).foldl max 0 + 1 := rfl
      omega
    have h2s : 2 ^ B.size ≤ 2 * (L + 1) :=
      (two_pow_size_le_two_mul hB_pos).trans (Nat.mul_le_mul_left 2 hB_le)
    have hexp : 2 ^ (D * searchBits x) ≤ (2 * (L + 1)) ^ (D * x.strings.length) := by
      calc 2 ^ (D * (x.strings.length * B.size))
          = (2 ^ B.size) ^ (D * x.strings.length) := by rw [← pow_mul]; ring_nf
        _ ≤ (2 * (L + 1)) ^ (D * x.strings.length) := Nat.pow_le_pow_left h2s _
    calc C * 2 ^ (D * searchBits x) * (L + 1) ^ D
        ≤ C * (2 * (L + 1)) ^ (D * x.strings.length) * (L + 1) ^ D := by gcongr
      _ = C * 2 ^ (D * x.strings.length) * (L + 1) ^ (D * x.strings.length + D) := by
          rw [mul_pow, pow_add]; ring
  refine mem_XP_iff_exists_computableInO.mpr
    ⟨_, fun k ↦ C * 2 ^ (D * k), fun k ↦ D * k + D, hO.mono_le hbound hbound, fun x ↦ ?_⟩
  dsimp only [decidePadded, searchBits]
  have hN_ge : lcsRadixBase x.strings ^ x.strings.length ≤
      2 ^ (x.strings.length * (lcsRadixBase x.strings).size) := by
    calc lcsRadixBase x.strings ^ x.strings.length
        ≤ (2 ^ (lcsRadixBase x.strings).size) ^ x.strings.length :=
          Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = 2 ^ (x.strings.length * (lcsRadixBase x.strings).size) := by
          rw [← pow_mul, Nat.mul_comm]
  by_cases hemp : x.strings = []
  · rw [mem_LongestCommonSubsequence_iff]
    simp only [hemp, List.isEmpty_nil, Bool.true_or]
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ ⟨List.replicate x.targetLen 0, by simp, fun t ht ↦ by simp at ht⟩⟩
  · have hemp_f : x.strings.isEmpty = false := List.isEmpty_eq_false_iff.2 hemp
    rw [mem_LongestCommonSubsequence_iff]
    simp only [hemp_f, Bool.false_or, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hslen, hall⟩
      exact hslen.trans (length_le_longestCommonSubseqFuel hemp hN_ge hall)
    · intro hlen
      exact ⟨longestCommonSubseqFuel x.strings _, hlen,
        fun t ht ↦ longestCommonSubseqFuel_sublist hemp hN_ge ht⟩

-- Non-vacuity benchmark: exact DP computes a length-2 common subsequence of
-- `[[0, 1, 2], [1, 0, 2]]`.
example : (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length = 2 := by
  have hne : ([[0, 1, 2], [1, 0, 2]] : List (List ℕ)) ≠ [] := by simp
  have hN :
      lcsRadixBase [[0, 1, 2], [1, 0, 2]] ^ ([[0, 1, 2], [1, 0, 2]] : List (List ℕ)).length ≤
        25 := by
    decide
  have hge : 2 ≤ (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length :=
    length_le_longestCommonSubseqFuel hne hN (s := [0, 2]) fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.refl [2]))
      · exact List.Sublist.cons 1 (List.Sublist.refl [0, 2])
  have hsub0 : longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25 <+ [0, 1, 2] :=
    longestCommonSubseqFuel_sublist hne hN (by simp)
  have hsub1 : longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25 <+ [1, 0, 2] :=
    longestCommonSubseqFuel_sublist hne hN (by simp)
  have hle3 : (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length ≤ 3 := hsub0.length_le
  have hne3 : (longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25).length ≠ 3 := by
    intro h3
    have heq0 : longestCommonSubseqFuel [[0, 1, 2], [1, 0, 2]] 25 = [0, 1, 2] :=
      hsub0.eq_of_length h3
    rw [heq0] at hsub1
    have heq1 : ([0, 1, 2] : List ℕ) = [1, 0, 2] := hsub1.eq_of_length rfl
    simp at heq1
  omega

end Complexity

end PaperLib
